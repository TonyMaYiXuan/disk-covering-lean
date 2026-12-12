module

public import DiskCovering.N28.Lower.B17.Several.Incidence
public import DiskCovering.N28.Lower.B17.RadialArc

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.OwnerEdgeTax Minimality.TwoSideCapacity Minimality.FiveStar
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N28.Lower.B17.FanSpan
open DiskCovering.N28.Lower.B17.FourCut (row row_edge)
open B16.OwnerCaps.Radial (rad)
open Geometry.Radial.BoundaryCenterWinding
open Classification.OwnerJensen (edgeTurn)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open DiskCovering.N28.Lower.B17.OneEar (Cell r R S tangent)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def tips (M : Finset I):=M.image (·+1)
def ordinary (M : Finset I):=(M∪tips M)ᶜ
theorem is_ordinary {M : Finset I} {i : I}: i∈ordinary M ↔ i∉M ∧ i-1∉M :=by
  have e : i∈tips M ↔ i-1∈M :=by
    constructor
    · rintro mem
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp mem
      simpa using hj
    · intro hj
      exact Finset.mem_image.mpr ⟨i-1,hj,sub_add_cancel i 1⟩
  simp [ordinary,e]
theorem partition {M : Finset I} (gap : ∀ i∈M,i+1∉M) (v : I→ℝ) :
    (∑ i,v i)=(∑ i∈M,(v i+v (i+1)))+∑ i∈ordinary M,v i :=by
  have dis : Disjoint M (tips M):=by
    apply Finset.disjoint_left.mpr
    intro i hi mem
    obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp mem
    exact gap x xm hi
  rw [←Finset.sum_add_sum_compl (M∪tips M) v,Finset.sum_union dis,Finset.sum_add_distrib]
  rw [tips,Finset.sum_image (fun _ _ _ _ e=>add_right_cancel e)]
  rfl

variable (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

def angle (i : I):=delta C (rotate h a i)
def double (i : I):=angle h a i+angle h a (i+1)
def cost (i : I):=ownerCost C (rotate h a i)+A-value (row hn (rotate h a i))
def chord (i : I):=cross (point (d (site h a i))) (point (d (site h a (i+2))))/2
def cutCost (i : I):=if m:i∈marks h a then chord h a i+(A-value (seam h a hn m)) else 0

def unpaid :=Finset.univ \ Finset.univ.image (charge h a hn)
def deficit :=∑ f∈unpaid h a hn,(A-value f)

theorem remaining {f : VoronoiFace d} (small : (Classification.OuterEar.ownerSet f).card≤1) : f∈unpaid h a hn:=by
  apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro member
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp member
  rw [charged_keys h a hn,Finset.card_image_of_injective _ (labels h a)] at small
  have n : ∀ (j : I) (t : Fin 3),2≤(key j t).card:=by decide +kernel
  have :=n i (kind h a i); omega

theorem capacity :
    (∑ i∈ordinary (marks h a),cost h a hn i)+(∑ i∈marks h a,cutCost h a hn i)
      = (37-((marks h a).card:ℝ))*A-deficit h a hn :=by
  let M:=marks h a
  let v (i : I):=ownerCost C (rotate h a i)+A-value (charge h a hn i)
  have n : Fintype.card (VoronoiFace d)=37:=by
    rw [Fintype.card_coe];have b:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]);omega
  let Y:=Finset.univ.image (charge h a hn)
  let loss:=fun f : VoronoiFace d=>A-value f
  have split:=Finset.sum_sdiff (f:=loss) (Finset.subset_univ Y)
  have paid : (∑f∈Y,loss f)=∑ i,loss (charge h a hn i):=Finset.sum_image (fun _ _ _ _ eq=>charged_injective h a hn eq)
  rw [paid] at split
  change deficit h a hn+(∑i,loss (charge h a hn i))=∑ f,loss f at split
  have all : (∑f,loss f)=37*A-∑ f : VoronoiFace d,value f := by
    simp only [loss, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul, Nat.cast_ofNat]
  have tot : (∑ i,v i)=37*A-deficit h a hn:=by
    have term (i : I) : v i = ownerCost C (rotate h a i) + loss (charge h a hn i) := by
      dsimp only [v, loss]
      ring
    simp_rw [term]
    rw [Finset.sum_add_distrib,(rotate h a).sum_comp,total C hn]
    linarith only [split,all]
  have one (i : I) (hi:i∈M):v i+v (i+1)=A+cutCost h a hn i :=by
    have next:=space h a hn hi
    have back : i+1-1=i := add_sub_cancel_right i 1
    have mi : i ∈ marks h a := hi
    have two : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    dsimp only [v, charge, cutCost]
    rw [dite_eq_left mi, dite_eq_right next, back, dite_eq_left mi, dite_eq_left mi]
    have r: value (pick h a hi).val=
        ownerCost C (rotate h a i)+ownerCost C (rotate h a (i+1))-chord h a i:=by
      simp only [value,(corner h a hi).area,ownerCost,rotate_next,chord,site,scale_cross,two]
      dsimp only [cross];ring
    linarith only [r]
  have ord (i : I) (hi:i∈ordinary M):v i=cost h a hn i :=by
    obtain ⟨l,r⟩:=is_ordinary.mp hi
    have out : i ∉ marks h a := l
    have prev : i - 1 ∉ marks h a := r
    dsimp only [v, cost, charge]
    rw [dite_eq_right out, dite_eq_right prev]
  rw [partition (fun _ m=>space h a hn m) v,
    Finset.sum_congr rfl one,Finset.sum_congr rfl ord,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at tot
  change _=(37-(M.card:ℝ))*A-deficit h a hn
  linarith only [tot]

include hn in
theorem angles :
    (∑ i∈ordinary (marks h a),angle h a i)+(∑ i∈marks h a,double h a i)=2*Real.pi :=by
  unfold double
  rw [add_comm,←partition (fun _ m=>space h a hn m) (angle h a)]
  unfold angle
  rw [(rotate h a).sum_comp]
  simp only [delta, ←Finset.mul_sum]
  have winding : (∑ j, edgeTurn C j) = 1 :=
    boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
  rw [winding, mul_one]

include hn in
theorem ordinary_card :
    ((ordinary (marks h a)).card:ℝ)+2*((marks h a).card:ℝ)=17 :=by
  have q:=partition (fun _ m=>space h a hn m) (fun _=>1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at q
  linarith only [q]

def cell (i : I):=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a i)).choose
theorem regular (p : ℚ) (i : I):
    (DiskCovering.N28.Lower.B17.RadialArc.edge p (cell h a hn i) (cell h a hn (i+1)):ℝ)≤cost h a hn i-(p:ℝ)*angle h a i :=by
  let v:=cell h a hn
  obtain ⟨il,ih,ifoot⟩:=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a i)).choose_spec
  obtain ⟨jl,jh,jfoot⟩:=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a (i+1))).choose_spec
  have step:=B16.OwnerCaps.Radial.footprint_edge hn (rotate h a i)
  rw [rotate_next] at step
  have w : angle h a i ≤ (DiskCovering.N28.Lower.B17.OneEar.width (v i) (v (i+1)):ℝ) := by
    unfold angle DiskCovering.N28.Lower.B17.OneEar.width
    push_cast
    exact step.trans (add_le_add ifoot jfoot)
  obtain ⟨ip,_,_,_,is,_⟩:=DiskCovering.N28.Lower.B17.OneEar.valid_radius (v i)
  obtain ⟨jp,_,_,_,js,_⟩:=DiskCovering.N28.Lower.B17.OneEar.valid_radius (v (i+1))
  exact B18.K8.EightShell.Price.regular_box p _ _ _ _ _ _ hn _ _ (row_edge hn _) ⟨il,ih⟩
    (by rw [rotate_next];exact ⟨jl,jh⟩) w
    (by
      have rat : DiskCovering.N28.Lower.B17.OneEar.width (v i) (v (i+1)) ≤ 1/2 := by
        unfold DiskCovering.N28.Lower.B17.OneEar.width
        linarith only [is, js]
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 rat)
    (by exact_mod_cast ip) (by exact_mod_cast jp)

theorem cut_geometry (i : I) (m : i∈marks h a) :
    let v:=cell h a hn
    let u:=rotate h a i
    let w:=rotate h a (i+2)
    let θ:=double h a i
    ∃ leg : DiskCovering.N28.Lower.B17.FourCut.Leg,0≤θ ∧ θ≤5/4 ∧ θ≤(S (v i):ℝ)+S (v (i+2))+456/1000 ∧
      leg.squared=(rad C u-rad C w)^2+4*(rad C u*rad C w)*(Real.sin (θ/2))^2 ∧
      cutCost h a hn i=rad C u*rad C w*Real.sin θ/2+(A-leg.area) :=by
  let v:=cell h a hn
  let u:=rotate h a i
  let w:=rotate h a (i+2)
  let θ:=double h a i
  have ep (j : I):= (DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a j)).choose_spec
  have two : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have move : visit u 2=w := by
    change C.next (C.next (rotate h a i))=rotate h a (i+2)
    rw [rotate_next, rotate_next, two]
  have turn2 : turn u 2=θ:=by simp [turn,Finset.sum_range_succ,u,θ,double,angle,visit,rotate_next]
  obtain ⟨z,P⟩:=phase hn u
  have p0:=P 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p0
  have p2:=P 2
  rw [move,turn2] at p2
  obtain ⟨cr,sq⟩:=B16.OwnerCaps.Radial.pair_polar p0 p2
  have θ0 : 0≤θ:=add_nonneg (gap hn _).1 (gap hn _).1
  have ff (j : I): angle h a j≤(S (v j):ℝ)+S (v (j+1)):=by
    have q:=B16.OwnerCaps.Radial.footprint_edge hn (rotate h a j)
    rw [rotate_next] at q
    exact q.trans (add_le_add (ep j).2.2 (ep (j+1)).2.2)
  have lim (j : I) : (S (v j):ℝ) ≤ 228/1000 := by
    have rat := (DiskCovering.N28.Lower.B17.OneEar.valid_radius (v j)).2.2.2.2.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 rat
  have θc : θ≤(S (v i):ℝ)+S (v (i+2))+456/1000:=by
    have t := ff (i+1)
    rw [two] at t
    dsimp only [θ,double]
    linarith only [ff i,t,lim (i+1)]
  have θ1 : θ≤5/4 := by linarith only [θc, lim i, lim (i+2)]
  have side:=seam_edge h a hn m
  obtain ⟨_,_,l,r,ne,_⟩:=directed_edge_owners hn _ side
  obtain ⟨leg,len,area⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn _ l r ne
  have eq : leg.squared=(rad C u-rad C w)^2+4*(rad C u*rad C w)*(Real.sin (θ/2))^2:=by
    rw [len]
    change sqDist (point (d (C.owner u))) (point (d (C.owner w))) = _
    rw [sq]
    ring
  refine ⟨leg,θ0,θ1,θc,eq,?_⟩
  rw [cutCost,dite_eq_left m,chord,←area]
  change cross (point (d (C.owner u))) (point (d (C.owner w)))/2+_=_
  rw [cr]

theorem deficit_nonneg : 0≤deficit h a hn :=
  Finset.sum_nonneg (fun f _=>sub_nonneg.mpr (face_max hn f))

end
end DiskCovering.N28.Lower.B17.Several
