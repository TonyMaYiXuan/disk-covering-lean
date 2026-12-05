module

public import DiskCovering.N21.Root.Data
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-! The designated object is selected from the actual 36-equation root
predicate.  Selection itself makes no existence assertion.  Existence and
uniqueness must be supplied by `Root.Actual`, and only that theorem may be
used to discharge `RootSpec exactRoot`. -/

namespace DiskCovering.N21.Root

noncomputable def seedReal : Vector := fun i => (seed i : ℝ)

def RootSpec (z : Vector) : Prop :=
  z ∈ Metric.closedBall seedReal (boxRadius : ℝ) ∧ system z = 0

noncomputable def exactRoot : Vector := Classical.epsilon RootSpec

noncomputable def radius : ℝ := exactRoot 20

theorem radius_eq_coordinate : radius = exactRoot 20 := rfl

theorem coordinate_bound {z : Vector} (hz : RootSpec z) (i : Fin 36) :
    |z i - (seed i : ℝ)| ≤ (boxRadius : ℝ) := by
  have hbox : ‖z - seedReal‖ ≤ (boxRadius : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.1
  have hi := norm_le_pi_norm (z - seedReal) i
  simpa only [Real.norm_eq_abs, Pi.sub_apply, seedReal] using hi.trans hbox

theorem radius_bounds_of_spec {z : Vector} (hz : RootSpec z) :
    (radiusLower : ℝ) < z 20 ∧ z 20 < (radiusUpper : ℝ) := by
  have hi := abs_le.mp (coordinate_bound hz 20)
  have hlow : (radiusLower : ℝ) < (seed 20 : ℝ) - (boxRadius : ℝ) := by
    exact_mod_cast seed_bounds.2.2.2.1
  have hupp : (seed 20 : ℝ) + (boxRadius : ℝ) < (radiusUpper : ℝ) := by
    exact_mod_cast seed_bounds.2.2.2.2
  constructor <;> linarith

end DiskCovering.N21.Root
