module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Complete

@[expose] public section

/-! Any actual shell chord produces a true three-shell ear with one of
the two remaining support profiles. Their common polar planes exclude both. -/

namespace DiskCovering.N25.Lower.B15.ShellChord.DoubleFan.Central
open DiskCovering.N25.Lower.B15.DoubleFan.Central (Chord)

open DiskCovering.N25.Lower.Classification

theorem no_chord {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) : ¬Chord C hB hd := by
  intro chord
  obtain ⟨P,ear,profile⟩ := DiskCovering.N25.Lower.B15.ShellChord.actual_short_remaining C hB hd chord
  exact Plane.Complete.impossible P ear profile

end DiskCovering.N25.Lower.B15.ShellChord.DoubleFan.Central
