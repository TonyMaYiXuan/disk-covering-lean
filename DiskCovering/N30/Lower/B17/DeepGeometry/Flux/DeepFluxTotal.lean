module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxLocal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Ledgers DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "D" => M.diagram
local notation "A" => areaAt M C hk two p
local notation "O" => ownerAt M C hk two p
local notation "θ" => theta M C hk two p
local notation "sq" => square M C hk two p

def turnAt (j : Deep) (t : Tile) := if deepIndex j∈t then θ t (deepIndex j) else 0
def defectAt (j : Deep) (k : K11.Star.ElevenLow.Key) (t : Tile) :=
  if deepIndex j∈t then ((K11.Star.ElevenLow.coefficient k:ℝ)/100000)*sq (deepIndex j) t-A t else 0

private theorem flatten (B : Payment) (t : Tile) :
    value M C hk two p B t =
      100000*(A t-0.54*O t)+(B.ax:ℝ)*turnAt M C hk two p 0 t+(B.ay:ℝ)*turnAt M C hk two p 1 t+
      (B.px:ℝ)*defectAt M C hk two p 0 B.kx t+(B.py:ℝ)*defectAt M C hk two p 1 B.ky t := by
  let x:=deepIndex 0;let y:=deepIndex 1
  have xy:x≠y:=by decide +kernel
  have ox:tip x=false:=by decide +kernel
  have oy:tip y=false:=by decide +kernel
  let a (i : Site):=(B.ax:ℝ)*θ t i+(B.px:ℝ)*((K11.Star.ElevenLow.coefficient B.kx:ℝ)/100000)*sq i t
  let b (i : Site):=(B.ay:ℝ)*θ t i+(B.py:ℝ)*((K11.Star.ElevenLow.coefficient B.ky:ℝ)/100000)*sq i t
  have terms (i : Site) : (corner B i:ℝ)*θ t i+(rebound B i:ℝ)*sq i t =
      (if i=x then a i else 0)+(if i=y then b i else 0)-
      54000*(if tip i then θ t i else 0) := by
    by_cases h:i=x
    · subst i;simp only [x,y] at *
      simp only [corner,rebound,xy,ox,a,ite_true,ite_false,Bool.false_eq_true,add_zero]
      push_cast;ring
    by_cases j:i=y
    · subst i;simp only [x,y] at *
      simp only [corner,rebound,xy.symm,oy,b,ite_true,ite_false,Bool.false_eq_true,zero_add]
      push_cast;ring
    cases k:tip i <;> simp [corner,rebound,x,y] at h j ⊢ <;> simp [h,j,k]
  change (areaWeight B t:ℝ)*A t+(∑i∈t,((corner B i:ℝ)*θ t i+(rebound B i:ℝ)*sq i t))=_
  simp_rw [terms]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq']
  unfold ownerAt
  by_cases hx:x∈t <;> by_cases hy:y∈t <;>
    simp only [areaWeight,turnAt,defectAt,show deepIndex 0=x from rfl,show deepIndex 1=y from rfl,
      hx,hy,ite_true,ite_false,Int.cast_sub,Int.cast_ofNat,Int.cast_zero,a,b] <;> ring

theorem turn_and_defect (T : Chart M C hk two p) (j : Deep) (k : K11.Star.ElevenLow.Key)
    (count : (incident p.model j).card=K11.Star.ElevenLow.degree k) :
    (∑t∈tiles p.model,turnAt M C hk two p j t)=2*Real.pi ∧
      0≤∑t∈tiles p.model,defectAt M C hk two p j k t := by
  obtain ⟨turn,star⟩:=accounts M C hk two p T j
  constructor
  · simpa only [incident,Finset.sum_filter,turnAt] using turn
  · change 0≤∑t∈tiles p.model,if deepIndex j∈t then _ else 0
    rw [←Finset.sum_filter,Finset.sum_sub_distrib,←Finset.mul_sum]
    exact sub_nonneg.mpr (star k count)

theorem score (T : Chart M C hk two p) (B : Payment) (model : B.model=p.model)
    (ok : check B=true) : (∑t∈tiles p.model,value M C hk two p B t)≤(totalFare B:ℝ)/1000000 := by
  obtain ⟨rules,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨hloc,transfer⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨_,_,nd,same,_,_,_,_⟩:=of_decide_eq_true rules
  rw [model] at same
  let V:=value M C hk two p B
  let L:=lengths M C hk two p
  have per (f : FacePayment) (hf:f∈B.entries) : V f.tile+foldSum f.terms (cost L)≤
      ((major B f*(quote f).fare:ℤ):ℝ)/1000000 := by
    have ht:f.tile∈tiles p.model:=same ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)
    exact local_paid M C hk two p T B f ht (List.all_eq_true.mp hloc f hf)
  have bound:=bounded_sum B.entries _ _ per
  rw [add_sum,mapped_sum B.entries FacePayment.tile ⟨nd,same⟩ V,
    ←flat_sum B.entries FacePayment.terms L,balance_sound _ L transfer,add_zero,fare_sum] at bound
  exact bound

theorem impossible (T : Chart M C hk two p) (B : Payment) (model : B.model=p.model)
    (ok : check B=true) (e : Bool) (allows : permit B e) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q D) (mark : ears D=if e then 1 else 0) : False := by
  obtain ⟨num,_⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨px,py,_,_,cx,cy,zero,one⟩:=of_decide_eq_true num
  rw [model] at cx cy
  have ⟨tx,dx⟩:=turn_and_defect M C hk two p T 0 B.kx cx
  have ⟨ty,dy⟩:=turn_and_defect M C hk two p T 1 B.ky cy
  have lower:=compulsory M C hk two p hm hb whole T e mark
  have upper:=score M C hk two p T B model ok
  simp_rw [flatten M C hk two p B] at upper
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,tx,ty] at upper
  have bill:paid B e:=by cases e <;> first | exact zero allows | exact one allows
  have bd : (totalFare B:ℝ)/1000000<100000*(floor e:ℝ)+(turnFloor B:ℝ):=by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr bill
    push_cast at h
    exact h
  let s:=B.ax+B.ay
  have gap : (turnFloor B:ℝ)≤2*Real.pi*(s:ℝ) := by
    by_cases sign:0≤s
    · have pos:(0:ℝ)≤s:=by exact_mod_cast sign
      have pi:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le pos
      simp only [turnFloor,show B.ax+B.ay=s from rfl,sign,ite_true,Rat.cast_mul,Rat.cast_intCast,
        Rat.cast_ofNat,Rat.cast_ofScientific]
      linarith
    · have neg:(s:ℝ)≤0:=by exact_mod_cast le_of_not_ge sign
      have pi:=mul_le_mul_of_nonpos_right Real.pi_lt_d6.le neg
      simp only [turnFloor,show B.ax+B.ay=s from rfl,sign,ite_false,Rat.cast_mul,Rat.cast_intCast,
        Rat.cast_ofNat,Rat.cast_ofScientific]
      linarith
  dsimp only [s] at gap
  push_cast at gap
  have xp : (0:ℝ)≤B.px:=by exact_mod_cast px
  have yp : (0:ℝ)≤B.py:=by exact_mod_cast py
  linarith only [bd,gap,upper,mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ)≤100000),
    mul_nonneg xp dx,mul_nonneg yp dy]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
