module

public import DiskCovering.N25.Lower.B15.K8.Annulus.PlacementGeometry
public import DiskCovering.N25.Lower.B15.K8.Annulus.OuterChart

@[expose] public section

/-! The actual placement enters the exhaustively checked shell dispatch. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Placement

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open DiskCovering.N25.Lower.B15.DoubleFan
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (deepSites C.center).card=2)

theorem chordless_impossible (notChord : ¬DoubleFan.Central.Chord C hB hd) : False := by
  obtain ⟨U⟩ := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.actual C C.centralBoundary hB (C.b15_two_deep_full hB hd).2.1
  obtain ⟨chart,key,norm⟩ := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.spelling C hB hd U
  obtain ⟨mark⟩ := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.marks C hB hd U chart
  obtain ⟨core⟩ := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart.shorter_fan (G C hB hd notChord) chart
  apply Dispatch.EightAnnulus.impossible (actual C hB hd U chart mark notChord core) key norm _ core.small mark.eligible
  exact fun i=>U.bounded (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.jAt C hB hd chart i)

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Placement
