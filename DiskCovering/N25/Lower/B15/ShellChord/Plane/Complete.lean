module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block020
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block056

@[expose] public section

namespace DiskCovering.N25.B15.ShellChord.Plane.Complete

open Classification Classification.B16CandidateSource UnitDiskVoronoi B15.ShellChord.Chart
open B15.ShellChord.Physical
open scoped BigOperators
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C) (he : P.Ear 0)
    (h : P.repeats=∅ ∨ P.repeats={0}) : False := by
  rcases h with h | h
  · exact Block056.bound0 P ⟨fun i hi => by obtain rfl := List.mem_singleton.mp hi; exact he,h⟩
  · exact Block020.bound0 P ⟨fun i hi => by obtain rfl := List.mem_singleton.mp hi; exact he,h⟩

end DiskCovering.N25.B15.ShellChord.Plane.Complete
