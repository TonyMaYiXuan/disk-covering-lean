module

public import DiskCovering.N24.Lower.B15.ZeroFans
public import DiskCovering.N24.Lower.B15.FanFootprints
public import DiskCovering.N24.Lower.B15.Rings.UniformPrice
public import DiskCovering.N24.Lower.B15.Rings.RealExit
public import DiskCovering.N24.Lower.B15.Circle.SixWheel
public import DiskCovering.N24.Lower.B15.Circle.RadialExclusion
public import DiskCovering.N24.Lower.B15.Split.Exclusion
public import DiskCovering.N24.Lower.B15.Circle.SixRoute
meta import DiskCovering.N24.Lower.B15.Rings.RealExit
meta import DiskCovering.N24.Lower.B15.Circle.SixWheel
meta import DiskCovering.N24.Lower.B15.Circle.RadialExclusion
meta import DiskCovering.N24.Lower.B15.Split.Exclusion
meta import DiskCovering.N24.Lower.B15.Circle.SixRoute

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue B14.SupportCircle

def remainingTypes : ℕ → List Core
  | 6 => []
  | 7 => [26,31,32,33,34,35,36,37,38]
  | 8 => [34,36,37,38]
  | _ => []

/-- Compare only the canonical core tag; the action on the actual family is retained. -/
private theorem listed : ∀ (k : Fin 9) (i : Core), 6 ≤ k.val →
    (k.val≠6) → (k.val=8 → i≠35) →
    (∀ m : Model, model m ≠ i) →
    (∀ m : RadiusPrice.Trial, RadiusPrice.tag m=i → k.val < RadiusPrice.required m) →
    i ∈ remainingTypes k.val := by native_decide

private theorem six_tags : ∀ i : Core,i≠38 →
    (∀ m : Model,model m≠i) →
    (∀ m : RadiusPrice.Trial,RadiusPrice.tag m=i → 6<RadiusPrice.required m) →
    i∈SixRoute.eligible := by native_decide

def Remainder {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
    (H : ActualLayer D C) (hb : D.B=15) : Prop :=
    ∃ (L : Labels D C) (i : Core) (a : Action),
      (family D C L).image vertices = pattern i a ∧
      (D.rho<radius → (∃ (b : Action) (r : Rings.Layout.LayoutRow), pattern i b=pattern i 0 ∧
        r.core=i ∧ r.profile=Rings.Wedges.profile D C H (Rings.UniformPrice.compose a b) ∧
        Rings.Layout.Scheduled r) ∨ Rings.Layout.ActualPhase (D:=D) (hb:=hb)) ∧
      (∃ e : Fin 3, (∀ j,Rings.Wedges.counts D C H a j≤4) ∧
        (∑ j,Rings.Wedges.counts D C H a j)=15-e.val ∧ (∀ j,Rings.Wedges.cuts D C H a j≤2) ∧
        (∑ j,Rings.Wedges.cuts D C H a j)=e.val ∧
        DiskCovering.N24.Lower.B15.Rings.allowed i (Rings.Wedges.counts D C H a) (Rings.Wedges.cuts D C H a)=true) ∧
      Rings.UniformPrice.Unpaid D C H i a ∧ (∃ P : DiskCovering.N24.Lower.B15.Rings.Placed D hb (Rings.OriginalMesh.codes i (Rings.ActualClock.row D C H a)),
        P.site=Rings.OriginalMesh.site D C H hb a L ∧ sqNorm (D.center (P.site 23))≤D.rho^2) ∧
      DiskCovering.N24.Lower.B15.FanFootprints.Facts D C ∧ DiskCovering.N24.Lower.B15.OuterSizes.Facts D C H ∧ DiskCovering.N24.Lower.B15.OuterPrices.AllCaps D C H ∧ DiskCovering.N24.Lower.B15.OuterPrices.Prices D C H ∧ DiskCovering.N24.Lower.B15.OriginalWord.Reading D C H ∧ (∃ V : DiskCovering.N24.Lower.B15.GuardRuns.Cut D C,DiskCovering.N24.Lower.B15.ZeroFans.Facts D C V ∧ ((used D C.rim).card=6 → SixBlock.Placement D C V)) ∧
      i ∈ remainingTypes (used D C.rim).card ∧
      (used D C.rim).card≠6

theorem actual_remaining_types {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (C : DiskCovering.N24.Lower.B14.CentralGeometry D) (H : ActualLayer D C) (hR : R≤comparisonRadius)
    (hb : D.B=15) (hm : D.m=24) :
    Remainder D C H hb := by
  classical
  obtain ⟨L,i,a,faces,mc,prices⟩ := actual_priced_remaining D C H hR hb hm
  have bound : (used D C.rim).card ≤ 8 := by
    calc (used D C.rim).card ≤ (Finset.univ : Finset (Fin C.rim.size)).card :=
           Finset.card_image_le
         _ = 8 := by simp [H.shells]
  obtain ⟨V,Vp⟩:=DiskCovering.N24.Lower.B15.ZeroFans.actual D C H hR hb
  have nonwheel (six : (used D C.rim).card=6) : i≠38 := by
    rintro rfl
    exact SixWheel.excludes D C V L H hR hb hm six a faces
  have nonsix : (used D C.rim).card≠6 := by
    intro k
    obtain valid:=six_tags i (nonwheel k) mc (fun m e=>by simpa only [k] using prices m e)
    exact SixRoute.excludes D C H V L a i faces valid hR hb k
  have nonsplit (eight : (used D C.rim).card=8) : i≠35 := by
    rintro rfl
    exact DiskCovering.N24.Lower.B15.Split.excludes D C H L a hR hb faces eight.ge
  let k : Fin 9 := ⟨(used D C.rim).card, Nat.lt_succ_of_le bound⟩
  have list := listed k i H.guards nonsix nonsplit mc prices
  have member : i∈DiskCovering.N24.Lower.B15.Rings.coreIds := by
    have all : ∀ (k : Fin 9) (g : Core),g∈remainingTypes k.val → g∈DiskCovering.N24.Lower.B15.Rings.coreIds := by native_decide
    exact all k i list
  refine ⟨L,i,a,faces,(fun below=>Rings.Layout.actual D C H hR hb hm below L i a member faces),Rings.Admissible.actual D C H hb a hm hR L i faces,Rings.UniformPrice.unpaid D C H hR hb hm L i a faces,Rings.OriginalMesh.realized D C H hb a L hR i faces,DiskCovering.N24.Lower.B15.FanFootprints.actual D C H hR hb,DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hR hb hm,DiskCovering.N24.Lower.B15.OuterPrices.caps D C H hR hb,DiskCovering.N24.Lower.B15.OuterPrices.prices D C H hR hb,DiskCovering.N24.Lower.B15.OriginalWord.read D C H hR hb,⟨V,Vp,SixBlock.placement D C V H hR hb⟩,list,nonsix⟩

end DiskCovering.N24.Lower.B15.Circle
