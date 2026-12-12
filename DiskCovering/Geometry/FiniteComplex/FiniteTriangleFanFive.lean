module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

@[expose] public section

namespace DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

private theorem ringInput5_gate : ∀ code : Fin (3 ^ 10),
    RingInput triangles5 (finFunctionFinEquiv.symm code) →
      IsFan triangles5 (finFunctionFinEquiv.symm code) := by
  native_decide

/-- Ten triangle slots give 3^10 states.  This is independent of any
geometric radius or face identifiers; those are bound by the consumer. -/
theorem ringInput5_isFan (state : Fin 10 → Fin 3)
    (h : RingInput triangles5 state) : IsFan triangles5 state := by
  have hg : RingInput triangles5 state → IsFan triangles5 state := by
    simpa only [Equiv.symm_apply_apply] using ringInput5_gate (finFunctionFinEquiv state)
  exact hg h

end DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
