module

public import DiskCovering.N14.Upper.GeometryInput
public import DiskCovering.N14.Configuration
meta import DiskCovering.N14.Upper.GeometryInput
meta import DiskCovering.N14.Configuration

@[expose] public section
namespace DiskCovering.N14.Upper
open Root (chartVariable)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)
open Root.PolynomialSemantics
open Geometry.Rod.MeshCertificate

 theorem mesh_positive_check : checkLower 0 meshPositive = true := by native_decide
 theorem mesh_zero_check :
    checkIdentities Root.Input.chartPolynomial meshZero Input.meshZeroQuotients = true := by
  native_decide

 theorem orientation_actual (a b c : ℕ) :
    orient (Root.Realization.actualPoint a) (Root.Realization.actualPoint b)
      (Root.Realization.actualPoint c) =
      radius^2 * Real.sqrt chartVariable * (orientationExpr a b c).eval chartVariable := by
  dsimp [orient, cross, vsub, Root.Realization.actualPoint, Root.Realization.framePoint,
    Root.Realization.coefficientPoint, vsmul, orientationExpr, Expr.eval]
  simp only [Expr.eval_sub, Expr.eval_mul]
  ring

 theorem orientation_positive {a b c : ℕ}
    (h : 0 < (orientationExpr a b c).eval chartVariable) :
    0 < orient (Root.Realization.actualPoint a) (Root.Realization.actualPoint b)
      (Root.Realization.actualPoint c) := by
  rw [orientation_actual]
  exact mul_pos (mul_pos (sq_pos_of_pos Root.radius_pos) Root.chartVariable_sqrt_pos) h

 theorem orientation_zero {a b c : ℕ}
    (h : (orientationExpr a b c).eval chartVariable = 0) :
    orient (Root.Realization.actualPoint a) (Root.Realization.actualPoint b)
      (Root.Realization.actualPoint c) = 0 := by
  rw [orientation_actual, h, mul_zero]

 theorem steps_valid : ∀ s ∈ Input.steps, s.Valid Root.Realization.actualPoint := by
  intro s hs
  have hp (e : Expr) (he : e ∈ positiveExpressions s) : 0 < e.eval chartVariable := by
    have hm : e ∈ meshPositive := List.mem_flatMap.mpr ⟨s, hs, he⟩
    simpa only [Rat.cast_zero] using checkLower_sound 0 meshPositive mesh_positive_check e hm
  have hz (e : Expr) (he : e ∈ zeroExpressions s) : e.eval chartVariable = 0 := by
    have hm : e ∈ meshZero := List.mem_flatMap.mpr ⟨s, hs, he⟩
    exact checkIdentities_sound Root.chartPolynomial_zero _ _ mesh_zero_check e hm
  cases s with
  | insert a b c u =>
    exact ⟨orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions]))⟩
  | flip a b c d =>
    exact ⟨orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions]))⟩
  | edge a b c u =>
    exact ⟨orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_zero (hz _ (by simp [zeroExpressions]))⟩
  | merge a b c u =>
    exact ⟨orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_positive (hp _ (by simp [positiveExpressions])),
      orientation_zero (hz _ (by simp [zeroExpressions]))⟩

 theorem run_eq_terminal : run Input.steps Input.initialFaces = Input.terminalFaces := by
  decide +kernel

 theorem initial_to_terminal {p : Point}
    (hp : Contains Root.Realization.actualPoint Input.initialFaces p) :
    Contains Root.Realization.actualPoint Input.terminalFaces p := by
  rw [← run_eq_terminal]
  exact run_sound Input.steps Root.Realization.actualPoint steps_valid Input.initialFaces hp

end DiskCovering.N14.Upper
