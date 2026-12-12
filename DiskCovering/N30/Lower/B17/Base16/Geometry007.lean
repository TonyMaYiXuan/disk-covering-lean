module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandBudget
public import DiskCovering.N30.Lower.B17.Base16.Geometry000
public import DiskCovering.N30.Lower.B17.Base16.Geometry003
public import DiskCovering.N30.Lower.B17.Base16.Geometry006
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.OriginalShape

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf
open DiskCovering.N30.Lower.B16.Leaf (Collar entry entry_checked frame)
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical BigOperators
noncomputable section

theorem collar_excluded {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hn : D.m≤30) (hU : D.rho<upperRadius) (low : 1/5≤D.rho)
    {p x : Fin D.m} {k : ℕ} {t : Fin k→ℕ} (C : Collar D p x k t) (hk : 9≤k ∧ k≤11) : False:=by
  let w:=List.ofFn t
  have sum : w.sum=14:=by simpa [w,List.sum_ofFn] using C.total
  have bound : ∀d∈w,d≤3:=by
    intro d member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    exact eq ▸ C.cap i
  have sub : Subscribed w:=by
    rcases (show k=9 ∨ k=10 ∨ k=11 by omega) with eq|eq|eq
    · exact Choices9.subscribed w (by simp [w,eq]) sum bound
    · exact Choices10.subscribed w (by simp [w,eq]) sum bound
    · exact Choices11.subscribed w (by simp [w,eq]) sum bound
  obtain ⟨i,j,b,fit⟩:=sub
  let r:=entry i
  let H : Header:=⟨r.slots,r.faces⟩
  obtain ⟨A⟩:=selected D C hb hk H j b fit
  have check:=entry_checked i
  obtain ⟨checks,_⟩:=Bool.and_eq_true_iff.mp check
  obtain ⟨layout,sign,_⟩:=of_decide_eq_true checks
  obtain ⟨head,parts⟩:=of_decide_eq_true layout
  let z:=position D C hb A
  have payment:=Chart.paid D C hb r j b A fit head hn hU low sign parts
  have floors:=Price.objective_floor z (parameters D hb C.frame.start b)
    (fun u=>(pin_position D C hb A head u).trans (parameter_eq D hb C.frame.start b u))
    (parameter_bounds D hb C.frame.start b hU)
  exact excludes r check z D.rho D.radius_nonneg hU.le payment floors

/-- All genuine single leaves of a strict sixteen-owner cover with at most thirty
original disks are excluded, including the twelve-shell, one-deep stratum. -/
theorem no_annex {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    annex M=∅ := by
  by_contra nempty
  have out:=Finset.nonempty_iff_ne_empty.mpr nempty
  have outside:=Finset.card_pos.mpr out
  obtain ⟨P,S⟩:=Classification.OriginalShape.exists_shape M hn (by omega) (by omega)
  have hl:=S.small_owners hb.le
  have size:=S.total
  have deep:=S.deep_pos
  let k:=P.size-1
  have dims : 9≤k ∧ k≤11:=by dsimp [k];omega
  obtain ⟨p,x,t,⟨C⟩⟩:=collar M hb hn P out (k:=k) (by dsimp [k];omega)
  have feasible : optimalRadius M.diagram.m≤M.diagram.rho:=
    csInf_le (feasible_bddBelow _) ⟨_,M.diagram.covering⟩
  rw [M.same_count] at feasible
  exact collar_excluded M.diagram hb hn (M.diagram.rho_lt.trans radius_lt_upperRadius)
    (M.above_fifth.le.trans feasible) C dims

theorem original_block {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    originalBlock M.root=M.diagram.interiorSites := by
  have h:=no_annex M hb hn
  change M.diagram.interiorSites\originalBlock M.root=∅ at h
  exact Finset.Subset.antisymm (originalBlock_subset M.root) (Finset.sdiff_eq_empty_iff_subset.mp h)

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.Geometry.Basic (cross sqNorm)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.MinimumWeights B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

def order (a : Fin 16) : Bool→Fin 16 ≃ Fin 16
  | false => ⟨(fun i=>a+i),(fun j=>j-a),by intro i;exact add_sub_cancel_left a i,by intro i;exact add_sub_cancel a i⟩
  | true => ⟨(fun i=>a-i),(fun j=>a-j),by intro i;exact sub_sub_cancel a i,by intro i;exact sub_sub_cancel a i⟩

def reflect : Bool→Point→Point
  | false,p => p
  | true,p => (p.1,-p.2)

variable {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
    (a : Fin 16) (rev : Bool)

def idx (i : Fin 16) := Fin.cast hb.symm (order a rev i)
def edge : Fin 16 ≃ Fin (original M).val.B :=
  (order (if rev then a-1 else a) rev).trans (finCongr hb.symm)

theorem cast_next (i : Fin 16) :
    (original M).val.boundary.next (Fin.cast hb.symm i)=Fin.cast hb.symm (i+1):=by
  apply Fin.ext
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (i.val+1)%(original M).val.B=(i.val+1)%16
  rw [hb]

theorem positions (i : Fin 16) :
    let e:=edge M hb a rev i
    let f:=(original M).val.boundary.next e
    idx M hb a rev i=(if rev then f else e) ∧
      idx M hb a rev (i+1)=(if rev then e else f) := by
  cases rev
  · change Fin.cast hb.symm (a+i)=Fin.cast hb.symm (a+i) ∧
      Fin.cast hb.symm (a+(i+1))=(original M).val.boundary.next (Fin.cast hb.symm (a+i))
    rw [cast_next M hb]
    exact ⟨rfl,congrArg (Fin.cast hb.symm) (by abel)⟩
  · change Fin.cast hb.symm (a-i)=(original M).val.boundary.next (Fin.cast hb.symm (a-1-i)) ∧
      Fin.cast hb.symm (a-(i+1))=Fin.cast hb.symm (a-1-i)
    rw [cast_next M hb]
    constructor <;> apply congrArg (Fin.cast hb.symm) <;> abel

def physicalPin (i : Fin 16) : Point := reflect rev (originalPin M (idx M hb a rev i))
def physicalOwner (i : Fin 16) : Point :=
  reflect rev (originalCenter M ((original M).val.boundary.owner
    ((original M).val.boundary.next (edge M hb a rev i))))

/-- A single dihedral chart for the complete graph. All 32 boundary
coordinates are fixed by the minimum, including the two seam endpoints. -/
def circleChart (interior : Site→Point) (v : Site) : Point :=
  if h : v.val<16 then physicalPin M hb a rev ⟨v.val,h⟩
  else if g : v.val<32 then physicalOwner M hb a rev ⟨v.val-16,by omega⟩
  else reflect rev (interior v)

theorem on_pin (y : Site→Point) (i : Fin 16) :
    circleChart M hb a rev y (pin i.val)=physicalPin M hb a rev i := by
  have hv : (pin i.val).val=i.val:=by
    change (i.val%16)%96=i.val
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (by have h:=i.isLt;omega)]
  unfold circleChart
  rw [dite_eq_left (show (pin i.val).val<16 by rw [hv];exact i.isLt)]
  exact congrArg (physicalPin M hb a rev) (Fin.ext hv)

theorem on_owner (y : Site→Point) (i : Fin 16) :
    circleChart M hb a rev y (own i.val)=physicalOwner M hb a rev i := by
  have hv : (own i.val).val=16+i.val:=by
    change (16+i.val%16)%96=16+i.val
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (by have h:=i.isLt;omega)]
  have small:=i.isLt
  unfold circleChart
  rw [dite_eq_right (by omega),dite_eq_left (by omega)]
  exact congrArg (physicalOwner M hb a rev) (Fin.ext (by change (own i.val).val-16=i.val; omega))

theorem original_ring (i : Fin 16) :
    let e:=edge M hb a rev i
    let p:=physicalPin M hb a rev i
    let q:=physicalPin M hb a rev (i+1)
    let c:=physicalOwner M hb a rev i
    sqNorm p=1 ∧ sqDist p c≤(optimalRadius M.count)^2 ∧ sqDist q c≤(optimalRadius M.count)^2 ∧
    4*cross p q+sqDist p q=8*summand (2*assignedArc M e) := by
  let e:=edge M hb a rev i
  let f:=(original M).val.boundary.next e
  let u:=originalPin M e
  let v:=originalPin M f
  let c:=originalCenter M ((original M).val.boundary.owner f)
  have up : sqDist u c≤(optimalRadius M.count)^2:=pin_bound M e true
  have vp : sqDist v c≤(optimalRadius M.count)^2:=pin_bound M f false
  have ur:=pin_unit M e
  have vr:=pin_unit M f
  have row:=original_circle_row M e
  change 4*cross u v+sqDist u v=8*summand (2*assignedArc M e) at row
  obtain ⟨left,right⟩:=positions M hb a rev i
  change idx M hb a rev i=(if rev then f else e) at left
  change idx M hb a rev (i+1)=(if rev then e else f) at right
  change sqNorm (reflect rev (originalPin M (idx M hb a rev i)))=1 ∧
    sqDist (reflect rev (originalPin M (idx M hb a rev i))) (reflect rev c)≤_ ∧
    sqDist (reflect rev (originalPin M (idx M hb a rev (i+1)))) (reflect rev c)≤_ ∧
    4*cross (reflect rev (originalPin M (idx M hb a rev i)))
      (reflect rev (originalPin M (idx M hb a rev (i+1))))+
      sqDist (reflect rev (originalPin M (idx M hb a rev i)))
        (reflect rev (originalPin M (idx M hb a rev (i+1))))=_
  rw [left,right]
  cases rev
  · exact ⟨ur,up,vp,row⟩
  · change sqNorm (reflect true v)=1 ∧ sqDist (reflect true v) (reflect true c)≤_ ∧
      sqDist (reflect true u) (reflect true c)≤_ ∧
      4*cross (reflect true v) (reflect true u)+sqDist (reflect true v) (reflect true u)=_
    have norm (p : Point) : sqNorm (reflect true p)=sqNorm p:=by dsimp [reflect,sqNorm];ring
    have dist (p q : Point) : sqDist (reflect true p) (reflect true q)=sqDist p q:=by dsimp [reflect,sqDist];ring
    have turn : cross (reflect true v) (reflect true u)=cross u v:=by dsimp [reflect,cross];ring
    have swap : sqDist v u=sqDist u v:=by dsimp [sqDist];ring
    rw [norm,dist,dist,dist,turn,swap]
    exact ⟨vr,vp,up,row⟩

/-- The integer quadratic owner cycle evaluates in the same limiting
coordinates as every original face, for all rotations and both readings. -/
theorem owner_total (y : Site→Point) :
    valuation (circleChart M hb a rev y) (cycle own)=8*∑ f,B15.PositiveCells.OriginalRows.originalArea M f := by
  let D:=(original M).val
  let z:=circleChart M hb a rev y
  let O (i : Fin D.B):=originalCenter M (D.boundary.owner i)
  let cost (i : Fin D.B):=cross (O i) (O (D.boundary.next i))
  let J : Fin 16 ≃ Fin D.B:=(order (if rev then a else a+1) rev).trans (finCongr hb.symm)
  have named (i : Fin 16) : z (own i.val)=reflect rev (O (J i)):=by
    rw [show z (own i.val)=physicalOwner M hb a rev i from on_owner M hb a rev y i]
    have eq : D.boundary.next (edge M hb a rev i)=J i:=by
      cases rev
      · change D.boundary.next (Fin.cast hb.symm (a+i))=Fin.cast hb.symm ((a+1)+i)
        rw [cast_next M hb];apply congrArg (Fin.cast hb.symm);abel
      · change D.boundary.next (Fin.cast hb.symm (a-1-i))=Fin.cast hb.symm (a-i)
        rw [cast_next M hb];apply congrArg (Fin.cast hb.symm);abel
    change reflect rev (O (D.boundary.next _))=_
    rw [eq]
  have step (i : Fin 16) : if rev then D.boundary.next (J (i+1))=J i else J (i+1)=D.boundary.next (J i):=by
    cases rev
    · change Fin.cast hb.symm ((a+1)+(i+1))=D.boundary.next (Fin.cast hb.symm ((a+1)+i))
      rw [cast_next M hb];apply congrArg (Fin.cast hb.symm);abel
    · change D.boundary.next (Fin.cast hb.symm (a-(i+1)))=Fin.cast hb.symm (a-i)
      rw [cast_next M hb];apply congrArg (Fin.cast hb.symm);abel
  have all : (1/2)*∑ i,cost i=∑ f,B15.PositiveCells.OriginalRows.originalArea M f:=B15.PositiveCells.OriginalRows.all_face_area M
  have whole:=Equiv.sum_comp J cost
  rw [Leaf.SelectedArea.cycle_value]
  change 4*(∑ i : Fin 16,cross (z (own i.val)) (z (own (i+1).val)))=_
  cases rev with
  | false =>
    have turn (i : Fin 16) : cross (z (own i.val)) (z (own (i+1).val))=cost (J i):=by
      rw [named i,named (i+1),show J (i+1)=D.boundary.next (J i) from step i]
      rfl
    simp_rw [turn]
    linarith only [whole,all]
  | true =>
    have turn (i : Fin 16) : cross (z (own i.val)) (z (own (i+1).val))=cost (J (i+1)):=by
      rw [named i,named (i+1)]
      dsimp only [cost]
      rw [show D.boundary.next (J (i+1))=J i from step i]
      dsimp [reflect,cross];ring
    have shift:=Equiv.sum_comp (Equiv.addRight (1:Fin 16)) (fun j=>cost (J j))
    change (∑ i : Fin 16,cost (J (i+1)))=∑ i,cost (J i) at shift
    simp_rw [turn]
    linarith only [shift,whole,all]

theorem residual_price (y : Site→Point) (F : Finset (original M).val.Face) :
    valuation (circleChart M hb a rev y) (cycle own)-8*∑ f∈F,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((Finset.univ\F).card:ℝ)*(triCap:ℝ)*(optimalRadius M.count)^2 := by
  let r:=optimalRadius M.count
  let A:=Finset.univ\F
  have cap (f : (original M).val.Face) : B15.PositiveCells.OriginalRows.originalArea M f≤(triCap:ℝ)*r^2:=
    (B15.PositiveCells.OriginalRows.face_upper_precise M f).trans (mul_le_mul_of_nonneg_right
      (by norm_num [B15.Annulus.tri,triCap]) (sq_nonneg r))
  have rest:=Finset.sum_le_sum (s:=A) (fun f _=>cap f)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have whole:=Finset.sum_sdiff (Finset.subset_univ F) (f:=B15.PositiveCells.OriginalRows.originalArea M)
  rw [owner_total]
  change 8*(∑ f,B15.PositiveCells.OriginalRows.originalArea M f)-8*(∑ f∈F,B15.PositiveCells.OriginalRows.originalArea M f)≤8*(A.card:ℝ)*(triCap:ℝ)*r^2
  linarith only [whole,rest]

theorem chart_floor (y : Site→Point) :
    8*(floorCap:ℝ)≤valuation (circleChart M hb a rev y) objective:=by
  let z:=circleChart M hb a rev y
  let g (i : Fin 16):=2*assignedArc M (edge M hb a rev i)
  apply objective_of_rows z g
  · intro i
    have h:=common_gap_bound M (edge M hb a rev i)
    exact ⟨h.1,by dsimp only [g];linarith only [h.2,Real.pi_lt_d4]⟩
  · simp only [g,←Finset.mul_sum,(edge M hb a rev).sum_comp (assignedArc M),(assigned_budget M).1]
  · intro i
    have nxt : pin (i.val+1)=pin (i+1).val:=by
      apply Fin.ext
      change ((i.val+1)%16)%96=(((i.val+1)%16)%16)%96
      simp
    simpa only [z,g,nxt,on_pin] using (original_ring M hb a rev i).2.2.2

/-- Every physical origin and both orientations use the same checked row.
The reverse order reflects the entire actual boundary and the two rod legs together. -/
theorem chart_exit (d : Description) (y : Site→Point) :
    ¬LocalPlacement d.chart.1 d.chart.2 (circleChart M hb a rev y) (optimalRadius M.count) := by
  let z:=circleChart M hb a rev y
  have floor:=chart_floor M hb a rev y
  intro caps
  have paid:=extend_ring d z _ (fun i=>by simpa only [z,on_pin] using (original_ring M hb a rev i).1)
    (fun i=>by simpa only [z,on_pin,on_owner] using
      And.intro (original_ring M hb a rev i).2.1 (original_ring M hb a rev i).2.2.1) caps
  refine impossible (entry d.index) (entry_checked _) z _ (by linarith only [M.above_fifth]) (radius_bound M).le ?_ floor
  simpa only [d.selected.1,d.selected.2] using paid

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end
