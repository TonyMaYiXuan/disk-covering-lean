module

public import DiskCovering.N30.Lower.B18.K10.Stars.Boundary
public import DiskCovering.N30.Lower.B18.K10.Stars.Inner
public import DiskCovering.N30.Lower.B18.K10.Stars.Rates

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17.FullStars B17.FullStars.FullStarRates
open scoped BigOperators

def key (S : Finset Tile) (i : Interior) : B17.FullStars.FullStarPolygon.Key:=Fin.ofNat 10 (degree S i-4)
def fees (r : Rate) (S : Finset Tile) (ds : Option (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price×DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)) (i : Interior) :=
  match i,ds with
  | .inr false,some p=>p.1
  | .inr true,some p=>p.2
  | _,_=>DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r (key S i)
def floor (a : Int) : ℚ := (a/100000:ℚ)*2*(if 0≤a then 3.14159265358979323846 else 3.14159265358979323847)
def required (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) := floor (r.flux+r.turn)+∑i,floor (q i).angle
def fails (C : Finset Tile) (W : Word) (r : Rate) (ds : Option (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price×DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price))
    (payments : B17.FullStars.FullStarPolygon.Key→ℚ) :=
  let S:=region C W
  let F:=retained S
  let q:=fees r S ds
  valid S q && DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner.covers r q F &&
    decide (upper r q F + ∑i : Fin 10,(W.width i:ℚ)*payments (key S (.inl i)) < required r q)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole

theorem lower_price (k : Int) : (floor k:ℝ)≤(k/100000:ℝ)*(2*Real.pi):=by
  by_cases sign:0≤k
  · have p : 0≤(k/100000:ℝ):=by positivity
    simp only [floor,sign,↓reduceIte,Rat.cast_intCast,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d20.le p]
  · have p : (k/100000:ℝ)≤0:=div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge sign) (by norm_num)
    simp only [floor,sign,↓reduceIte,Rat.cast_intCast,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific]
    linarith only [mul_le_mul_of_nonpos_left Real.pi_lt_d20.le p]

theorem lower_total (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) : (required r q:ℝ)≤(r.flux/100000+r.turn/100000+(∑i:Interior,((q i).angle:ℝ)/100000))*(2*Real.pi):=by
  have g:=lower_price (r.flux+r.turn)
  have v:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lower_price (q i).angle)
  simp only [required,Rat.cast_add,Rat.cast_sum,Int.cast_add,add_div,add_mul,Finset.sum_mul] at *
  linarith only [g,v]

theorem inside_using (hm : M.diagram.m=30) (C : Finset Tile) (idC : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)
    (bound : ℚ)
    (onChart : ∀A : Chart M T hb (region C W),
      (∑i : ↥(retained (region C W)),faceCost M T hb q (r.flux/100000)
        (A.face ⟨i.val,(Finset.mem_filter.mp i.property).1⟩))≤(bound:ℝ)) :
    (∑f∈layer D (Q D) 3,faceCost M T hb q (r.flux/100000) f)+(∑f∈layer D (Q D) 2,faceCost M T hb q (r.flux/100000) f)≤
      (bound:ℝ):=by
  let S:=region C W
  let F:=retained S
  let cost:=fun f : M.diagram.Face=>faceCost M T hb q (r.flux/100000) f
  obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry.original M T hb hm C idC
  have sub : F⊆S:=Finset.filter_subset _ _
  have priced:=onChart A
  let joint:=layer D (Q D) 3 ∪ layer D (Q D) 2
  let ofTile:=fun t : ↥F=>A.face ⟨t.val,sub t.property⟩
  have select : Finset.univ.image ofTile=joint:=by
    ext f
    constructor
    · intro member
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp member
      let a : ↥S:=⟨t.val,sub t.property⟩
      have rankEq:=actual_rank M T hb A a
      have lo : 2≤rank t.val:=(Finset.mem_filter.mp t.property).2
      have hi:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=(A.face a).val) (s₂:=Q D))).trans (A.face a).card.le
      have cases : ((A.face a).val∩Q D).card=3 ∨ ((A.face a).val∩Q D).card=2:=by change _=rank t.val at rankEq;omega
      rcases cases with yes|yes
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
    · intro member
      obtain ⟨t,rfl⟩:=A.face.surjective f
      have rankEq:=actual_rank M T hb A t
      have lo : 2≤DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry.rank t.val:=by
        rcases Finset.mem_union.mp member with h|h <;> have eq:=(Finset.mem_filter.mp h).2 <;> omega
      exact Finset.mem_image_of_mem ofTile (Finset.mem_univ ⟨t.val,Finset.mem_filter.mpr ⟨t.property,lo⟩⟩)
  have total : (∑i : ↥F,cost (ofTile i))=∑f∈joint,cost f:=by
    rw [←select,Finset.sum_image]
    intro i _ j _ eq;exact Subtype.ext (congrArg (fun x : ↥S=>x.val) (A.face.injective eq))
  have dis:Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
    apply Finset.disjoint_left.mpr;intro f x y
    have a:=(Finset.mem_filter.mp x).2;have b:=(Finset.mem_filter.mp y).2;omega
  change (∑i : ↥F,cost (ofTile i))≤_ at priced
  rw [total,Finset.sum_union dis] at priced
  exact priced

theorem inside (hm : M.diagram.m=30) (C : Finset Tile) (idC : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)
    (faces : DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner.covers r q (retained (region C W))=true) :
    (∑f∈layer D (Q D) 3,faceCost M T hb q (r.flux/100000) f)+(∑f∈layer D (Q D) 2,faceCost M T hb q (r.flux/100000) f)≤
      (upper r q (retained (region C W)):ℝ):=by
  apply inside_using M T hb hm C idC r q (upper r q (retained (region C W)))
  intro A
  exact DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner.original M T hb A r q _ (Finset.filter_subset _ _) (fun _ h=>(Finset.mem_filter.mp h).2) faces

include hb in
theorem physical (hm : M.diagram.m=30) (none : ears D=0) (C : Finset Tile) (idC : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (ds : Option (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price×DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)) (payments : B17.FullStars.FullStarPolygon.Key→ℚ)
    (paid : ∀k,B17.FullStars.FullStarSwitch.checkAll r k (payments k)=true) :
    fails C W r ds payments=false:=by
  let S:=region C W
  let F:=retained S
  let q:=fees r S ds
  let cost:=fun f : M.diagram.Face=>faceCost M T hb q (r.flux/100000) f
  apply Bool.eq_false_iff.mpr
  intro check
  obtain ⟨H,cmp⟩:=Bool.and_eq_true_iff.mp check
  obtain ⟨stars,faces⟩:=Bool.and_eq_true_iff.mp H
  have compare:=of_decide_eq_true cmp
  have outer:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBoundary.zero M T hb none r q (fun j=>key S (.inl j))
    (fun i=>payments (key S (.inl i))) (fun _=>rfl) (fun _=>paid _)
  have priced:=inside M T hb hm C idC r q faces
  change (∑f∈layer D (Q D) 3,cost f)+(∑f∈layer D (Q D) 2,cost f)≤_ at priced
  have split:=Classification.B17Profile.Outer.SeventeenProfile.layers D cost
  simp only [show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp none,Finset.sum_empty,zero_add] at split
  have baseline:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.budget M T hb hm C idC q stars (r.flux/100000) (r.turn/100000)
  have lower:=lower_total r q
  have strict : (upper r q F:ℝ)+(∑i:Fin 10,(((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i:ℝ)*(payments (key S (.inl i)):ℝ))<(required r q:ℝ):=by exact_mod_cast compare
  change (∑f∈layer D (Q D) 1,cost f)+_≤_ at outer
  change _≤(∑f:M.diagram.Face,cost f)+_ at baseline
  linarith only [baseline,lower,split,priced,outer,strict]
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero
