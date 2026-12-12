module

public import DiskCovering.N24.Lower.Classification.GlobalLower
public import DiskCovering.N24.Lower.B13.Exclusion
public import DiskCovering.N24.Lower.B14.LeafClosed
public import DiskCovering.N24.Lower.B14.PositiveTerminal
public import DiskCovering.N24.Lower.B14.NormalChart
public import DiskCovering.N24.Lower.B14.CentralTerminalCover
public import DiskCovering.N24.Lower.B14.NoAttachmentClosed
public import DiskCovering.N24.Lower.B15.Rings.Remaining
public import DiskCovering.N24.Lower.B15.SharpTables
public import DiskCovering.N24.Lower.B16.FanExit
public import DiskCovering.N24.Lower.B16.OriginalBoundaryPrices
public import DiskCovering.N24.Lower.B16.CapRows
public import DiskCovering.N24.Lower.B16.FanCount

@[expose] public section

namespace DiskCovering.N24.Lower.Classification
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

/-- No strict improvement on the isolated candidate survives the classification
of the original radial Voronoi cover. -/
theorem no_strict_cover_24 : NoStrictCover 24 radius := by
  have hr : radius ≤ comparisonRadius := by
    simpa only [comparisonRadius, comparisonQ, Rat.cast_div, Rat.cast_ofNat] using Root.radius_lt_upper.le
  apply no_strict_cover_of_layers hr
  · exact DiskCovering.N24.Lower.B13.excluded hr
  · intro ρ D _ h
    have hb : D.B=14 := h.2.1
    obtain ⟨C,hm,remaining⟩:=B14.NoAttachment.remaining_layers (D:=D) hr hb
    rcases remaining with ⟨size,deep,leaf⟩|⟨shell,noLeaf,_⟩
    · exact B14.LeafGeometry.excludes_actual D C hr hb size deep leaf
    · exact B14.NoAttachmentClosed.excluded hr hb hm noLeaf (shell.imp And.left And.left)
  · intro ρ D _ h
    have hb : D.B=15 := h.2.1
    have hm := h.2.2.1
    obtain ⟨C,c⟩ := DiskCovering.N24.Lower.B15.actual_layers D hr hb hm
    exact B15.Rings.excluded D C c hr hb hm D.rho_lt
  · intro ρ D _ h
    have hb : D.B=16 := h.2.1
    exact B16.FanExit.excludes_actual D hb hr

end
end DiskCovering.N24.Lower.Classification
