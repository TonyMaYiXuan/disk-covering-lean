module

public import DiskCovering.N21.Lower.Classification.B14FanGeometry
public import DiskCovering.N21.Lower.Classification.B14WheelAssembly
public import DiskCovering.N21.Lower.Classification.InnerBranchReduction

@[expose] public section

/-! The complete B14 six-cycle branch starts from the actual strict
cover.  The inner wheel, annulus word, cap geometry, original labels,
three-step faces and all twelve continuous exclusions are constructed
inside the proof. -/

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

noncomputable section

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

theorem b14_six_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) : False := by
  obtain ⟨W⟩ := C.b14_six_complete_wheel hR hB hk
  let N := C.actual_mixed_annulus hR (Or.inr (Or.inr hB))
  exact DiskCovering.N21.Lower.Classification.B14WheelAssembly.impossible (hB := hB) N hk W
    (fun i=>C.b14_actual_step_le_three hR hB hk i)
    (fun i hi t=>N.b14_three_fan_faces hB hk i hi t)

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
