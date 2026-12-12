module

public import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.UniformEars

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase

/-- Every actual eight-spoke wheel at sixteen boundary cells has the
sixteen consecutive outside incidences required by the frozen candidate. -/
theorem actual {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (A : Ordered C hB) (T : CatalogPlacement C hB) (wheel : T.row=21) : UniformTwoSteps C hB := by
  obtain ⟨m,i,eqn⟩ := DiskCovering.N25.Lower.B16.Wheel.Dispatch.actual C hB A T wheel
  by_cases u : i.val=5
  · have equal : i=(5:Fin 6) := Fin.ext u
    exact reduce C hB A T wheel (all_flat C hB A m (equal ▸ eqn)) Block001.codes Block001.actual_check
  · let j : Fin 5 := ⟨i.val,by have := i.isLt; omega⟩
    exact (DiskCovering.N25.Lower.B16.Wheel.Refined.reject C hB A m T wheel j (by rwa [show j.castSucc=i from Fin.ext rfl])).elim

end DiskCovering.N25.Lower.B16.Wheel.UniformEars
