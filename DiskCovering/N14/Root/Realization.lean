module

public import DiskCovering.N14.Root.Identities
public import DiskCovering.N14.Root.IntervalSemantics
public import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.N14.Root.Identities
meta import DiskCovering.N14.Root.IntervalSemantics
meta import DiskCovering.Geometry.Basic.Planar

@[expose] public section
/-! Real Euclidean meaning of the root16 program. The horizontal polynomial
coordinates are multiplied by sqrt(z) before the common scaling by radius. -/
namespace DiskCovering.N14.Root.Realization
open Geometry.Basic (cross sqNorm vsmul)
open PolynomialSemantics

noncomputable def coefficientPoint (i : ℕ) : Point :=
  ((Program.point i).1.eval chartVariable, (Program.point i).2.eval chartVariable)

noncomputable def framePoint (i : ℕ) : Point :=
  (Real.sqrt chartVariable * (coefficientPoint i).1, (coefficientPoint i).2)

noncomputable def actualPoint (i : ℕ) : Point := vsmul radius (framePoint i)
noncomputable def weight (i : ℕ) : ℝ := (Program.weight i).eval chartVariable
noncomputable def weights : List ℝ := Program.weights.map (Expr.eval chartVariable)

private theorem sum_evaluate (expressions : List Expr) (x : ℝ) :
    (expressions.foldr (fun a b => a+b) 0).eval x =
      (expressions.map (Expr.eval x)).sum := by
  induction expressions with
  | nil => simp [Expr.eval]
  | cons a as ih =>
      simpa only [List.foldr_cons, List.map_cons, List.sum_cons, Expr.eval_add] using
        congrArg (fun v : ℝ => a.eval x+v) ih

/-- The inverse-radius polynomial is bound to the one public radius. -/
theorem inverseRadius_mul_radius :
    Program.inverseRadius.eval chartVariable * radius = 1 := by
  have he := Program.radiusBinding_zero
    (Program.inverseRadius*(1-Program.z)-(1+Program.z)) (by simp [Program.radiusBinding])
  have hd : 1+radius ≠ 0 := by have := radius_pos; linarith
  replace he : Program.inverseRadius.eval chartVariable * (1-chartVariable) -
      (1+chartVariable) = 0 := by
    simpa [Program.z, Expr.eval, evaluate] using he
  unfold chartVariable at he ⊢
  field_simp [hd] at he
  nlinarith only [he]

theorem weights_sum : weights.sum = 1 := by
  have h := Program.normalization_zero (Program.weights.foldr (fun a b => a+b) 0-1)
    (by simp [Program.normalization])
  replace h : (Program.weights.foldr (fun a b => a+b) 0).eval chartVariable - 1 = 0 := by
    simpa [Expr.eval] using h
  rw [sum_evaluate] at h
  exact sub_eq_zero.mp h

theorem positive_weights_check : checkLower (1/200) Program.weights = true := by
  native_decide

theorem weight_positive (i : Fin 44) : (1 : ℝ)/200 < weight i := by
  have he : Program.weight i.val ∈ Program.weights := by
    apply List.mem_map.mpr
    exact ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  simpa only [weight, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    checkLower_sound (1/200) Program.weights positive_weights_check _ he

/-- The division-free program uses the same coordinates as Configuration. -/
theorem actualPoint_node (i : Fin 32) : actualPoint i.val = node i := by
  fin_cases i <;>
    apply Prod.ext <;>
    norm_num [actualPoint, framePoint, coefficientPoint, Program.point, Program.points,
      Program.a, Program.b, Program.d, Program.inverseRadius, Program.u, Program.v,
      Program.c, Program.h, Expr.eval, node, frameNodes, coordinateValue, vsmul] <;>
    ring_nf <;> simp

theorem squaredDistance_frame (p q : Expr × Expr) :
    sqDist (Real.sqrt chartVariable*p.1.eval chartVariable,p.2.eval chartVariable)
      (Real.sqrt chartVariable*q.1.eval chartVariable,q.2.eval chartVariable) =
      (Program.squaredDistance p q).eval chartVariable := by
  have hw := chartVariable_sqrt_sq
  change (Real.sqrt chartVariable*p.1.eval chartVariable-
      Real.sqrt chartVariable*q.1.eval chartVariable)^2 +
      (p.2.eval chartVariable-q.2.eval chartVariable)^2 =
    (Program.z.eval chartVariable)*(p.1.eval chartVariable-q.1.eval chartVariable)*
      (p.1.eval chartVariable-q.1.eval chartVariable) +
      (p.2.eval chartVariable-q.2.eval chartVariable)*
      (p.2.eval chartVariable-q.2.eval chartVariable)
  have hz : Program.z.eval chartVariable = chartVariable := by
    simp [Program.z, Expr.eval, evaluate]
  rw [hz]
  calc
    _ = (Real.sqrt chartVariable)^2*
        (p.1.eval chartVariable-q.1.eval chartVariable)^2 +
        (p.2.eval chartVariable-q.2.eval chartVariable)^2 := by ring
    _ = _ := by rw [hw]; ring

theorem sqDist_actual (i j : ℕ) :
    sqDist (actualPoint i) (actualPoint j) =
      radius^2 * (Program.squaredDistance (Program.point i) (Program.point j)).eval chartVariable := by
  calc
    _ = radius^2 * sqDist (framePoint i) (framePoint j) := by
      dsimp [actualPoint, vsmul, sqDist]
      ring
    _ = _ := by rw [show sqDist (framePoint i) (framePoint j) =
        (Program.squaredDistance (Program.point i) (Program.point j)).eval chartVariable from
      squaredDistance_frame _ _]

theorem active_rods_sq (e : ℕ × ℕ) (he : e ∈ Input.activeEdges) :
    sqDist (actualPoint e.1) (actualPoint e.2) = radius^2 := by
  have hz := Program.rods_zero (Program.rod e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  replace hz : (Program.squaredDistance (Program.point e.1) (Program.point e.2)).eval chartVariable - 1 = 0 := by
    simpa [Program.rod, Expr.eval] using hz
  rw [sqDist_actual, sub_eq_zero.mp hz, mul_one]

theorem frame_anchor_norm (i : Fin 10) :
    sqNorm (framePoint i.val) = (Program.inverseRadius.eval chartVariable)^2 := by
  have hm : (Program.z*(Program.point i.val).1*(Program.point i.val).1+
      (Program.point i.val).2*(Program.point i.val).2-
      Program.inverseRadius*Program.inverseRadius) ∈ Program.anchors := by
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have hz := Program.anchors_zero _ hm
  have hzv : Program.z.eval chartVariable = chartVariable := by
    simp [Program.z, Expr.eval, evaluate]
  simp only [Expr.eval_sub, Expr.eval_add, Expr.eval_mul] at hz
  change Program.z.eval chartVariable * (coefficientPoint i.val).1 * (coefficientPoint i.val).1 +
      (coefficientPoint i.val).2 * (coefficientPoint i.val).2 -
      Program.inverseRadius.eval chartVariable * Program.inverseRadius.eval chartVariable = 0 at hz
  rw [hzv] at hz
  have hw := chartVariable_sqrt_sq
  calc
    _ = (Real.sqrt chartVariable)^2*(coefficientPoint i.val).1^2 +
        (coefficientPoint i.val).2^2 := by dsimp [sqNorm, framePoint]; ring
    _ = _ := by rw [hw]; nlinarith only [hz]

theorem anchor_sqNorm (i : Fin 10) : sqNorm (actualPoint i.val) = 1 := by
  calc
    _ = radius^2 * sqNorm (framePoint i.val) := by dsimp [sqNorm, actualPoint, vsmul]; ring
    _ = radius^2 * (Program.inverseRadius.eval chartVariable)^2 := by rw [frame_anchor_norm]
    _ = (Program.inverseRadius.eval chartVariable * radius)^2 := by ring
    _ = 1 := by rw [inverseRadius_mul_radius]; norm_num

/-- Coefficient forces are genuine weighted edge displacements in the original
row order, as used to construct Program.forceCoordinate. -/
noncomputable def coefficientForce (i : ℕ) : Point :=
  ((Program.forceCoordinate i false).eval chartVariable,
   (Program.forceCoordinate i true).eval chartVariable)

noncomputable def frameForce (i : ℕ) : Point :=
  (Real.sqrt chartVariable*(coefficientForce i).1, (coefficientForce i).2)

noncomputable def actualForce (i : ℕ) : Point := vsmul radius (frameForce i)

theorem free_coefficient_force_zero (i : Fin 22) : coefficientForce (10+i.val) = (0,0) := by
  have hx : Program.forceCoordinate (10+i.val) false ∈ Program.freeStationarity := by
    apply List.mem_flatMap.mpr
    exact ⟨i.val, List.mem_range.mpr i.isLt, by simp⟩
  have hy : Program.forceCoordinate (10+i.val) true ∈ Program.freeStationarity := by
    apply List.mem_flatMap.mpr
    exact ⟨i.val, List.mem_range.mpr i.isLt, by simp⟩
  exact Prod.ext (Program.freeStationarity_zero _ hx) (Program.freeStationarity_zero _ hy)

theorem free_force_zero (i : Fin 22) : actualForce (10+i.val) = (0,0) := by
  simp [actualForce, frameForce, free_coefficient_force_zero, vsmul]

theorem anchor_tangency (i : Fin 10) :
    cross (actualPoint i.val) (actualForce i.val) = 0 := by
  have he : (Program.point i.val).1 * Program.forceCoordinate i.val true -
      (Program.point i.val).2 * Program.forceCoordinate i.val false ∈ Program.anchorTangency := by
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have hz := Program.anchorTangency_zero _ he
  have hzero : (coefficientPoint i.val).1*(coefficientForce i.val).2 -
      (coefficientPoint i.val).2*(coefficientForce i.val).1 = 0 := hz
  calc
    _ = radius^2 * Real.sqrt chartVariable *
        ((coefficientPoint i.val).1*(coefficientForce i.val).2-
        (coefficientPoint i.val).2*(coefficientForce i.val).1) := by
      dsimp [actualPoint, actualForce, framePoint, frameForce, vsmul, cross]
      ring
    _ = 0 := by rw [hzero, mul_zero]

end DiskCovering.N14.Root.Realization

namespace DiskCovering.N14.Root.Realization
open scoped BigOperators

private theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem weights_sum_fin : (∑ e : Fin 44, weight e.val) = 1 := by
  have hlist : weights = (List.range 44).map weight := by
    unfold weights Program.weights
    rw [List.map_map]
    rfl
  have hs := weights_sum
  rw [hlist, sum_map_range] at hs
  rw [Fin.sum_univ_eq_sum_range weight 44]
  exact hs

end DiskCovering.N14.Root.Realization
