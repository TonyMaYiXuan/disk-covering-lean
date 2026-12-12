module

public import DiskCovering.N30.Lower.B16.LongCells.Physical
public import DiskCovering.N30.Lower.B16.LongCellPacking

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.PinRodWindow
open scoped Classical BigOperators
noncomputable section

def interval (i j : Fin 16) : Finset ℕ :=
  if i≤j then Finset.Ico i.val j.val else Finset.Ico i.val 16 ∪ Finset.range j.val

private theorem interval_card : ∀ i j : Fin 16,(interval i j).card=steps i j := by decide +kernel

private theorem interval_sub (i j : Fin 16) : interval i j⊆Finset.range 16 := by
  intro k h
  have top:=j.isLt
  by_cases cij : i≤j
  · exact Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp (by simpa [interval,cij] using h)).2 top)
  · rw [interval,ite_eq_right cij,Finset.mem_union] at h
    rcases h with left|right
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp left).2
    · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp right) top)

variable {ρ : ℝ} (M : StrictModel ρ)

def arc (k : ℕ) : ℝ :=
  let u:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary)
  Real.pi*(u (k+1)-u k)

private theorem prefix_sum (k : ℕ) :
    (∑ j∈Finset.range k,arc M j)=Real.pi*(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) k := by
  induction k with
  | zero => simp [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero M.diagram.boundary)]
  | succ k ih => rw [Finset.sum_range_succ,ih];dsimp [arc];ring

private theorem piece (a b : ℕ) (hab : a≤b) :
    (∑ j∈Finset.Ico a b,arc M j)=
      Real.pi*((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) b-(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) a) := by
  rw [Finset.sum_Ico_eq_sub _ hab,prefix_sum,prefix_sum];ring

private theorem sum_angle (hb : M.diagram.B=16) (i j : Fin 16) :
    (∑ k∈interval i j,arc M k)=halfAngle M i j := by
  let u:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary)
  have hb' : M.diagram.boundary.count=16:=hb
  have end_eq : u 16=1:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside M.diagram.boundary) (by omega)
  by_cases pos : i≤j
  · rw [interval,ite_eq_left pos,piece M _ _ pos]
    simp [halfAngle,delta,not_lt_of_ge pos]
  · have lt:=lt_of_not_ge pos
    have dis : Disjoint (Finset.Ico i.val 16) (Finset.range j.val):=by
      apply Finset.disjoint_left.mpr
      intro k hk hg
      have a:=(Finset.mem_Ico.mp hk).1
      have b:=Finset.mem_range.mp hg
      have ord : j.val < i.val:=lt
      omega
    rw [interval,ite_eq_right pos,Finset.sum_union dis,piece M _ _ (Nat.le_of_lt i.isLt),prefix_sum]
    change Real.pi*(u 16-u i.val)+Real.pi*u j.val=Real.pi*(u j.val-u i.val+(if j < i then 1 else 0))
    rw [end_eq,ite_eq_left lt];ring

def deficit (k : ℕ) : ℝ := 11/50-arc M k

private theorem nonneg (hb : M.diagram.B=16) (k : ℕ) (hk : k<16) : 0≤deficit M k := by
  let o : Fin M.diagram.B:=⟨k,by omega⟩
  have he : (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap M.diagram.boundary) o=(Energy.Analytic.RadialStrictVoronoiCover.arc M.diagram) (M.diagram.boundary.next o):=
    (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq M.diagram.boundary) o
  have h:=actual_gap M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) (M.diagram.boundary.next o)
  rw [←he] at h
  let u:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary)
  change (if k+1<M.diagram.B then u (k+1) else 1)-u k<_ at h
  have e : u (k+1)-u k≤(maxTurn:ℝ) := by
    by_cases b : k+1<M.diagram.B
    · simpa only [ite_eq_left b] using h.le
    · have hb' : M.diagram.boundary.count≤k+1:=by change M.diagram.B≤k+1;omega
      rw [show u (k+1)=1 from (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside M.diagram.boundary) hb']
      simpa only [ite_eq_right b] using h.le
  have unit : Real.pi*(maxTurn:ℝ)≤11/50 := by norm_num [maxTurn];linarith [Real.pi_lt_d4]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left e Real.pi_pos.le).trans unit)

def kind (l : LengthBand) (s : ℕ) : Fin 5 := match l with
  | .four => 0 | .six => if s=1 then 1 else 2 | .eight => if s=3 then 3 else 4

def loss (j : Fin 5) : ℕ := match j.val with
  | 0=>208 | 1=>335 | 2=>166 | 3=>350 | _=>260

theorem price_loss (l : LengthBand) (s : ℕ) (θ : ℝ) (paid : Priced l s θ) :
    (loss (kind l s):ℝ)≤1000*((s+2:ℕ)*(11/50:ℝ)-θ) := by
  rcases paid with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    norm_num [kind,loss] <;> linarith only [h]

private theorem cell_loss (hb : M.diagram.B=16) (l : LengthBand) (i j : Fin 16) (s : ℕ)
    (C : EndCell M hb l i j s) :
    (loss (kind l s):ℝ)≤1000*∑ k∈interval i j,deficit M k := by
  have paid:=physical M hb l i j s C
  simp only [deficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,interval_card,
    C.count,sum_angle M hb]
  exact price_loss l s _ paid

def census {n : ℕ} (m : Fin n→Fin 5) : DiskCovering.N30.Lower.B16.LongCellPacking.Counts :=
  let k:=fun j=>(Finset.univ.filter (m ·=j)).card
  ⟨k 0,k 1,k 2,k 3,k 4⟩

theorem census_of_deficit {n : ℕ} (g : Fin n→Fin 5)
    (pay : (∑ t,(loss (g t):ℝ))≤1000*(16*(11/50)-Real.pi)) :
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census g) := by
  let k:=fun a : Fin 5=>(Finset.univ.filter (g ·=a)).card
  have grouped:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ)
    (g:=g) (fun _ _=>Finset.mem_univ _) (fun a=>(loss a:ℝ))
  have fees : (∑ t,(loss (g t):ℝ))=(k 0:ℝ)*208+(k 1:ℝ)*335+(k 2:ℝ)*166+(k 3:ℝ)*350+(k 4:ℝ)*260 := by
    simpa [k,loss,Fin.sum_univ_succ,nsmul_eq_mul,add_assoc] using grouped.symm
  rw [fees] at pay
  apply DiskCovering.N30.Lower.B16.LongCellPacking.packing
  change Real.pi≤(k 0:ℝ)*(113/250)+(k 1:ℝ)*(13/40)+(k 2:ℝ)*(357/500)+
    (k 3:ℝ)*(3/4)+(k 4:ℝ)*(53/50)+(16-3*(k 0:ℝ)-3*(k 1:ℝ)-4*(k 2:ℝ)-5*(k 3:ℝ)-6*(k 4:ℝ))*(11/50)
  linarith only [pay]

/-- The family may have arbitrary cardinality. Each half-angle is charged on
its own original switch interval; the unused switches pay their measured gaps. -/
theorem packing (hb : M.diagram.B=16) {n : ℕ} (l : Fin n→LengthBand)
    (i j : Fin n→Fin 16) (s : Fin n→ℕ) (cells : ∀ t,EndCell M hb (l t) (i t) (j t) (s t))
    (apart : ∀ t u,t≠u → Disjoint (interval (i t) (j t)) (interval (i u) (j u))) :
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun t=>kind (l t) (s t)) := by
  let g:=fun t=>kind (l t) (s t)
  let all:=(Finset.univ:Finset (Fin n)).biUnion (fun t=>interval (i t) (j t))
  have below : all⊆Finset.range 16:=by
    intro k hk
    obtain ⟨t,_,ht⟩:=Finset.mem_biUnion.mp hk
    exact interval_sub _ _ ht
  have total:=Finset.sum_le_sum_of_subset_of_nonneg below (fun k hk _=>nonneg M hb k (Finset.mem_range.mp hk))
  have selected:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>cell_loss M hb _ _ _ _ (cells t))
  rw [←Finset.mul_sum,←Finset.sum_biUnion (fun t _ u _ ne=>apart t u ne)] at selected
  have pay : (∑ t,(loss (g t):ℝ))≤1000*(16*(11/50)-Real.pi) := by
    change (∑ t,(loss (g t):ℝ))≤1000*∑ k∈all,deficit M k at selected
    rw [show (∑ k∈Finset.range 16,deficit M k)=16*(11/50)-Real.pi by
      simp only [deficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,prefix_sum,
        (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside M.diagram.boundary) (show M.diagram.B≤16 by omega)]
      norm_num] at total
    linarith only [total,selected]
  exact census_of_deficit g pay

theorem ordered_packing (hb : M.diagram.B=16) {n : ℕ}
    (C : Fin n→B15.PositiveCells.OrderedCell M.diagram hb)
    (apart : ∀ t u,t≠u → Disjoint (interval (C t).first (C t).last) (interval (C u).first (C u).last)) :
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun t=>kind (C t).lengthBand (C t).inside) :=
  packing M hb _ _ _ _ (fun t=>of_ordered M hb (C t)) apart

end
end DiskCovering.N30.Lower.B16.LongCells
