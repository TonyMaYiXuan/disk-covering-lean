module

public import DiskCovering.N12.Root.KKTExistence
public import DiskCovering.N12.Root.Elimination
public import DiskCovering.N12.Root.Radius

@[expose] public section

/-! The actual KKT zero and the canonical 37-degree zero have exactly the
same radius.  The implication from KKT to the scalar polynomial is algebraic:
original stress equations → singular incidence Jacobian → `(F,F_a)=0` →
nine checked pseudo-remainder identities → the literal reciprocal polynomial.
The canonical root theorem then identifies the real root.  No agreement of
decimal approximations or overlap of root boxes is used as an equality. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root

open DiskCovering.N12.Root.RootBridge

theorem kkt_radius_polynomial {x : Params} (hx : KKT x) (hb : RootBox x) :
    Exact.Interval.IntervalHorner.eval radiusCoeffs (x 0) = 0 := by
  have hr : x 0 ≠ 0 := (rootBox_positive hb 0).ne'
  have hi := RootBridge.Elimination.inverse_polynomial_of_kkt hx hb
  rw [RootBridge.Elimination.evalRPoly_eq_horner, RootBridge.Elimination.inverseRadiusCoeffs_binding] at hi
  change Exact.Interval.IntervalHorner.eval radiusCoeffs.reverse (1/x 0) = 0 at hi
  have he := Exact.Root.IntervalHorner.eval_reverse_mul_pow radiusCoeffs (x 0) hr
  rw [hi, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hr

theorem kkt_radius_eq_radius {x : Params} (hx : KKT x) (hb : RootBox x) :
    x 0 = radius :=
  radius_unique (rootBox_positive hb 0) (rootBox_radius_bounds hb).2
    (kkt_radius_polynomial hx hb)

theorem kktRoot_radius : kktRoot 0 = radius :=
  kkt_radius_eq_radius kktRoot_equations kktRoot_in_box

/-- Exact positive-branch recovery, for the actual zero, at the same scalar
root.  `q` denotes `sqrt(3)*y`, and is distinct from the stress coordinate Q. -/
theorem kktRoot_recovery :
    parameterB kktRoot =
      -M (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) /
        L (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) ∧
    parameterQ kktRoot =
      -H0 (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) /
        H1 (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) :=
  forward_recovery kktRoot_equations kktRoot_in_box

theorem kktRoot_parameter_branches :
    0 < parameterA kktRoot ∧ 0 < parameterB kktRoot ∧
    0 < parameterQ kktRoot ∧ 0 < parameterR kktRoot :=
  forward_parameters_positive kktRoot_in_box

theorem kktRoot_recovery_denominators :
    L (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) < 0 ∧
    0 < H1 (parameterA kktRoot) (parameterB kktRoot) (parameterQ kktRoot) (parameterR kktRoot) :=
  ⟨forward_L_negative kktRoot_in_box, forward_H1_positive kktRoot_in_box⟩

end DiskCovering.N12.Root
