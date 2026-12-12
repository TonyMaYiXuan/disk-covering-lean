module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block020
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block056

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Complete

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C) (he : P.Ear 0)
    (h : P.repeats=∅ ∨ P.repeats={0}) : False := by
  rcases h with h | h
  · exact DiskCovering.N25.Lower.B15.ShellChord.Plane.Block056.bound0 P ⟨fun i hi => by obtain rfl := List.mem_singleton.mp hi; exact he,h⟩
  · exact DiskCovering.N25.Lower.B15.ShellChord.Plane.Block020.bound0 P ⟨fun i hi => by obtain rfl := List.mem_singleton.mp hi; exact he,h⟩

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Complete
