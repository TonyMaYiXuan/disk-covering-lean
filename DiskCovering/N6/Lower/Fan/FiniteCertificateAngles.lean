module

public import DiskCovering.N6.Lower.Fan.FiniteCertificateData

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Interval FiniteIntervals FourierData

noncomputable section

def center (m : Mode) : ℝ := AngleSimplex.phaseCenter (frequency m)
def vertex (m : Mode) (j : Anchor) : ℝ :=
  AngleSimplex.phaseVertex (cap : ℝ) (frequency m) j

theorem center_eq (m : Mode) : center m=(phaseIndex m : ℝ)*Real.pi/3 := by
  simp [center,phaseIndex,AngleSimplex.phaseCenter,AngleSimplex.phaseIndex,
    Int.cast_sum,Int.cast_mul]

theorem surplusBox_contains : Contains surplusBox (6*(cap : ℝ)-2*Real.pi) := by
  simpa [surplusBox,mul_comm] using subBounds_contains
    (pointBounds_contains (6*cap)) (scaleBounds_contains ScalarTrigInterval.pi_contains 2)

theorem phaseScaleBox_contains : Contains phaseScaleBox ((6*(cap : ℝ)-2*Real.pi)/6) := by
  have h := scaleBounds_contains surplusBox_contains (1/6)
  simpa [phaseScaleBox, div_eq_mul_inv] using h

theorem vertex_scaled_integer (m : Mode) (j : Anchor) :
    vertex m j = ((6*(cap : ℝ)-2*Real.pi)/6) * (phaseNumerator m j : ℝ) := by
  simp [vertex, phaseNumerator, phaseIndex, AngleSimplex.phaseVertex,
    AngleSimplex.surplus, AngleSimplex.phaseIndex, AngleSimplex.suffix,
    Int.cast_sum, Int.cast_mul, apply_ite]
  ring

theorem vertexBox_contains (m : Mode) (j : Anchor) :
    Contains (vertexBox m j) (vertex m j) := by
  simpa only [vertexBox, vertex_scaled_integer, Rat.cast_intCast] using
    scaleBounds_contains phaseScaleBox_contains (phaseNumerator m j : ℚ)

theorem R_nonneg (m : Mode) : 0 ≤ R m := by
  have h : 0 ≤ (Finset.univ : Finset Anchor).sup' Finset.univ_nonempty
      (fun j => absUpper (vertexBox m j)) :=
    (absUpper_nonneg (vertexBox m 0)).trans
      (Finset.le_sup' (fun j : Anchor => absUpper (vertexBox m j))
        (Finset.mem_univ (0 : Anchor)))
  exact h.trans (le_roundUp _)

theorem vertex_abs (m : Mode) (j : Anchor) : |vertex m j| ≤ (R m : ℝ) := by
  have h : absUpper (vertexBox m j) ≤ R m :=
    (Finset.le_sup' _ (Finset.mem_univ j)).trans (le_roundUp _)
  exact (absUpper_sound (vertexBox_contains m j)).trans (by exact_mod_cast h)

theorem cosineBox_contains (m : Mode) : Contains (cosineBox m) (Real.cos (center m)) := by
  rw [center_eq]
  exact PhaseTrig.cos_contains (phaseIndex m)

theorem sineBox_contains (m : Mode) : Contains (sineBox m) (Real.sin (center m)) := by
  rw [center_eq]
  exact PhaseTrig.sin_contains (phaseIndex m)

end
end DiskCovering.N6.Lower.Fan.FiniteCertificate
