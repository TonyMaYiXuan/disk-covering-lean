module

public import DiskCovering.N24.Lower.B15.Rings.RealExit
public import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Rings.Layout DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue Circle.CoreLabels DiskCovering.N24.Lower.B14

theorem no_phase {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}
    (hu : D.rho≤comparisonRadius) : ¬ActualPhase (D:=D) (hb:=hb) := by
  rintro ⟨j,tags,P,_⟩
  have covered:=List.all_eq_true.mp Data.coverage j (List.mem_finRange _)
  have tag : (DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=2 ∨ (DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=3 := tags.imp And.left And.left
  have present : Data.rows.any (fun r=>r.graph==j)=true := by simpa only [recognizes,ite_eq_left tag] using covered
  obtain ⟨r,mem,id⟩:=List.any_eq_true.mp present
  have eq : r.graph=j:=beq_iff_eq.mp id
  exact excluded r (List.all_eq_true.mp Data.verified _ mem) (eq.symm ▸ P) hu

/-- Every geometry reaching the ring continuation must carry a checked original
radial or stride ticket with its physical profile in the same common frame. -/
theorem scheduled {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
    (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (below : D.rho<radius)
    (L : Labels D C) (g : Core) (a : Action) (member : g∈coreIds)
    (classified : (family D C L).image vertices=pattern g a) :
    ∃ (b : Action) (r : LayoutRow),pattern g b=pattern g 0 ∧ r.core=g ∧
      r.profile=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H (DiskCovering.N24.Lower.B15.Rings.UniformPrice.compose a b) ∧ Scheduled r :=
  (actual D C H hr hb hm below L g a member classified).resolve_right (no_phase (D.rho_lt.le.trans hr))

end DiskCovering.N24.Lower.B15.Rings.Phase
