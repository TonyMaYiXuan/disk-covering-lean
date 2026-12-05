module

public import DiskCovering.N25.Lower.B15.K8.Annulus.PlacementGeometry
public import DiskCovering.N25.Lower.B15.K8.Annulus.OuterChart

@[expose] public section

/-! The actual placement enters the exhaustively checked shell dispatch. -/
namespace DiskCovering.N25.B15.EightAnnulus.Placement

open Classification CentralBarrier Layout
open DoubleFan
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (deepSites C.center).card=2)

theorem chordless_impossible (notChord : ¬Central.Chord C hB hd) : False := by
  obtain ⟨U⟩ := Ordered.actual C C.centralBoundary hB (C.b15_two_deep_full hB hd).2.1
  obtain ⟨chart,key,norm⟩ := OuterChart.spelling C hB hd U
  obtain ⟨mark⟩ := OuterChart.marks C hB hd U chart
  obtain ⟨core⟩ := CentralChart.shorter_fan (G C hB hd notChord) chart
  apply Dispatch.impossible (actual C hB hd U chart mark notChord core) key norm _ core.small mark.eligible
  exact fun i=>U.bounded (OuterChart.jAt C hB hd chart i)

end DiskCovering.N25.B15.EightAnnulus.Placement
