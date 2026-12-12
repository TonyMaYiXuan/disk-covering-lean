module

public import DiskCovering.N30.Lower.B18.K10.Stars.CutBoundary
public import DiskCovering.N30.Lower.B18.K10.Stars.Zero
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitchPrices
public import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighborPrices
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCutPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOne
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open Classification.ShortCaps DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarPorts
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17.FullStars B17.FullStars.FullStarRates
open scoped BigOperators

def expense (S : Finset Tile) (w : Word) (e : Fin 18) (o n c : B17.FullStars.FullStarPolygon.Key→ℚ) : ℚ :=
  let k:=fun j : Fin 10=>DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.key S (.inl j)
  ∑p : Slot w,DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutBoundary.quote w e (o ∘ k) (n ∘ k) (c ∘ k) p

def fails (C : Finset Tile) (w : Word) (e : Fin 18) (r : Rate)
    (ds : Option (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price×DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)) (o n c : B17.FullStars.FullStarPolygon.Key→ℚ) :=
  let S:=region C w
  let F:=retained S
  let q:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.fees r S ds
  regular w e && valid S q && DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarInner.covers r q F &&
    decide (upper r q F + expense S w e o n c < DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.required r q)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole

include hb in
theorem physical (hm : M.diagram.m=30) (one : ears D=1) (e : Fin 18)
    (C : Finset Tile) (idC : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (r : Rate)
    (ds : Option (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price×DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price)) (o n c : B17.FullStars.FullStarPolygon.Key→ℚ)
    (vo : ∀k,B17.FullStars.FullStarSwitch.checkAll r k (o k)=true) (vn : ∀k,B17.FullStars.FullStarNeighbor.checkAll r k (n k)=true)
    (vc : ∀k,B17.FullStars.FullStarCut.checkAll r k (c k)=true) : fails C W e r ds o n c=false:=by
  let S:=region C W
  let F:=retained S
  let q:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.fees r S ds
  let k:=fun j : Fin 10=>DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.key S (.inl j)
  let bill:=faceCost M T hb q (r.flux/100000)
  apply Bool.eq_false_iff.mpr
  intro check
  obtain ⟨h,lt⟩:=Bool.and_eq_true_iff.mp check
  obtain ⟨h,localOK⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨reg,stars⟩:=Bool.and_eq_true_iff.mp h
  have outer:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutBoundary.boundary M T hb r q k (fun _=>rfl) e one reg (o ∘ k) (n ∘ k) (c ∘ k)
    (fun _=>vo _) (fun _=>vn _) (fun _=>vc _)
  have priced:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.inside M T hb hm C idC r q localOK
  have min:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.budget M T hb hm C idC q stars (r.flux/100000) (r.turn/100000)
  have lower:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.lower_total r q
  have total:=Classification.B17Profile.Outer.SeventeenProfile.layers D bill
  have strict : (upper r q F:ℝ)+(∑p : Slot W,(DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutBoundary.quote W e (o ∘ k) (n ∘ k) (c ∘ k) p:ℝ))<
      (DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarZero.required r q:ℝ):=by exact_mod_cast (of_decide_eq_true lt)
  change (∑f∈layer D (Q D) 0,bill f)+(∑f∈layer D (Q D) 1,bill f)+_≤_ at outer
  change (∑f∈layer D (Q D) 3,bill f)+(∑f∈layer D (Q D) 2,bill f)≤_ at priced
  change _≤(∑f:M.diagram.Face,bill f)+_ at min
  linarith only [min,lower,total,priced,outer,strict]

include hb in
theorem common (hm : M.diagram.m=30) (one : ears D=1) :
    ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b,
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∧
      ∀e,fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) W e oneEar none (B17.FullStars.FullStarSwitch.cost true) B17.FullStars.FullStarNeighbor.cost B17.FullStars.FullStarCut.cost=false:=by
  obtain ⟨c,on,actual⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  exact ⟨c,on,actual,fun e=>physical M T hb hm one e _ actual oneEar Option.none _ _ _
    (B17.FullStars.FullStarSwitch.checked true) B17.FullStars.FullStarNeighbor.checked B17.FullStars.FullStarCut.checked⟩

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOne
