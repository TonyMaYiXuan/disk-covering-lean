module

public import DiskCovering.N15.Root.CertificateFast
public import DiskCovering.Exact.Root.RootIsolation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-!
Analytical soundness of the actual 148-variable root certificate.

The finite checker supplies only rational residual, row-sum, and quadratic
coefficient bounds.  This file interprets them for the actual polynomial
table.  Its Taylor and difference identities are algebraic: no numerical
derivative, approximate zero, or root-existence premise is used.

The supremum norm on `Fin 148 → ℝ` is the norm used by both the certificate
and the Banach theorem.  Invertibility of the rational preconditioner is
derived from the strict `I - YJ` row bound, rather than assumed.
-/

namespace DiskCovering.N15.Root
open Exact.Root (exists_unique_zero_of_contraction preconditioned)
set_option maxRecDepth 10000

open scoped BigOperators NNReal

noncomputable section

private theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_mul_right {α : Type*}
    (l : List α) (f : α → ℝ) (a : ℝ) :
    (l.map (fun t => f t * a)).sum = (l.map f).sum * a := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_mul_left {α : Type*}
    (l : List α) (f : α → ℝ) (a : ℝ) :
    (l.map (fun t => a * f t)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem rat_list_sum_cast {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map (fun a => (f a : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]

private theorem list_abs_sum_le {α : Type*} (l : List α) (f b : α → ℝ)
    (h : ∀ a ∈ l, |f a| ≤ b a) :
    |(l.map f).sum| ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans
        (add_le_add (h a (by simp))
          (ih (fun t ht => h t (by simp [ht]))))

private theorem list_sum_nonneg_of_terms {α : Type*}
    (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a (by simp))
        (ih (fun t ht => h t (by simp [ht])))

@[simp] theorem extend_add (x y : Vector) (n : ℕ) :
    extend (x + y) n = extend x n + extend y n := by
  by_cases hn : n < 148 <;> simp [extend, hn]

@[simp] theorem extend_sub (x y : Vector) (n : ℕ) :
    extend (x - y) n = extend x n - extend y n := by
  by_cases hn : n < 148 <;> simp [extend, hn]

theorem extend_abs_le_norm (v : Vector) (n : ℕ) : |extend v n| ≤ ‖v‖ := by
  by_cases hn : n < 148
  · simpa only [extend, dite_eq_left hn, Real.norm_eq_abs] using
      (norm_le_pi_norm (f := v) (⟨n, hn⟩ : Fin 148))
  · simp only [extend, dite_eq_right hn, abs_zero]
    exact norm_nonneg v

private theorem getD_zero_of_length_le (l : List ℤ) (n : ℕ)
    (hn : l.length ≤ n) : l.getD n 0 = 0 := by
  induction l generalizing n with
  | nil => simp [List.getD]
  | cons a l ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
          have hn' : l.length ≤ n := by simp only [List.length_cons] at hn; omega
          simpa [List.getD] using ih n hn'

/-- The rational midpoint used by the checker is exactly the real midpoint
used by `system`, including the zero extension of its file-format indices. -/
theorem actual_center_cast (n : ℕ) :
    (actual.center n : ℝ) = extend midpoint n := by
  by_cases hn : n < 148
  · simp [Certificate.center, actual, extend, midpoint, hn]
  · have hlen : centerNumerators.length ≤ n := by
      rw [centerNumerators_length]
      omega
    have hz := getD_zero_of_length_le centerNumerators n hlen
    simp only [extend, dite_eq_right hn]
    change (((((centerNumerators.getD n 0 : ℤ) : ℚ) / centerDenominator : ℚ) : ℝ)) = 0
    rw [hz]
    simp

namespace Quadratic

def partialReal (p : Quadratic) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p.linear.map (fun t => if t.2 = j then (t.1 : ℝ) else 0)).sum +
    (p.quadratic.map (fun t =>
      (t.1 : ℝ) * ((if t.2.1 = j then z t.2.2 else 0) +
        (if t.2.2 = j then z t.2.1 else 0)))).sum

theorem eval_cast (p : Quadratic) (z : ℕ → ℚ) :
    ((p.eval z : ℚ) : ℝ) = p.eval (fun n => (z n : ℝ)) := by
  unfold eval
  rw [Rat.cast_add, Rat.cast_add, rat_list_sum_cast, rat_list_sum_cast]
  push_cast; rfl

theorem partial_cast (p : Quadratic) (z : ℕ → ℚ) (j : ℕ) :
    (p.partial z j : ℝ) = p.partialReal (fun n => (z n : ℝ)) j := by
  unfold Quadratic.partial partialReal
  rw [Rat.cast_add, rat_list_sum_cast, rat_list_sum_cast]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    split_ifs <;> simp
  · apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    split_ifs <;> push_cast <;> ring

theorem curvature_cast (p : Quadratic) :
    (p.curvature : ℝ) =
      2 * (p.quadratic.map (fun t => |(t.1 : ℝ)|)).sum := by
  unfold curvature
  rw [Rat.cast_mul, rat_list_sum_cast]
  push_cast; rfl

theorem curvature_nonneg (p : Quadratic) : 0 ≤ (p.curvature : ℝ) := by
  rw [curvature_cast]
  exact mul_nonneg (by norm_num)
    (list_sum_nonneg_of_terms _ _ (fun t ht => abs_nonneg _))

end Quadratic

private theorem finite_coordinate_sum (n : ℕ) (a : ℝ) (v : Vector) :
    (∑ j : Fin 148, (if n = j.val then a else 0) * v j) = a * extend v n := by
  by_cases hn : n < 148
  · let i : Fin 148 := ⟨n, hn⟩
    rw [Finset.sum_eq_single i]
    · simp [i, extend, hn]
    · intro j hj hji
      have hne : n ≠ j.val := by
        intro he
        apply hji
        apply Fin.ext
        exact he.symm
      simp [hne]
    · simp
  · have hne (j : Fin 148) : n ≠ j.val := by
      intro he
      exact hn (he.symm ▸ j.isLt)
    simp [hne, extend, hn]

private theorem linear_partial_sum (l : List (ℤ × ℕ)) (v : Vector) :
    (∑ j : Fin 148,
      (l.map (fun t => if t.2 = j.val then (t.1 : ℝ) else 0)).sum * v j) =
      (l.map (fun t => (t.1 : ℝ) * extend v t.2)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [finite_coordinate_sum, ih]

private theorem quadratic_partial_term_sum (t : ℤ × ℕ × ℕ)
    (z : ℕ → ℝ) (v : Vector) :
    (∑ j : Fin 148,
      (t.1 : ℝ) * ((if t.2.1 = j.val then z t.2.2 else 0) +
        (if t.2.2 = j.val then z t.2.1 else 0)) * v j) =
      (t.1 : ℝ) * (extend v t.2.1 * z t.2.2 + z t.2.1 * extend v t.2.2) := by
  have he (j : Fin 148) :
      (t.1 : ℝ) * ((if t.2.1 = j.val then z t.2.2 else 0) +
        (if t.2.2 = j.val then z t.2.1 else 0)) * v j =
      (if t.2.1 = j.val then (t.1 : ℝ) * z t.2.2 else 0) * v j +
      (if t.2.2 = j.val then (t.1 : ℝ) * z t.2.1 else 0) * v j := by
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, finite_coordinate_sum, finite_coordinate_sum]
  ring

private theorem quadratic_partial_sum (l : List (ℤ × ℕ × ℕ))
    (z : ℕ → ℝ) (v : Vector) :
    (∑ j : Fin 148,
      (l.map (fun t => (t.1 : ℝ) *
        ((if t.2.1 = j.val then z t.2.2 else 0) +
          (if t.2.2 = j.val then z t.2.1 else 0)))).sum * v j) =
      (l.map (fun t => (t.1 : ℝ) *
        (extend v t.2.1 * z t.2.2 + z t.2.1 * extend v t.2.2))).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [quadratic_partial_term_sum, ih]

/-- The sparse directional derivative is exactly multiplication by the
148-column Jacobian.  Out-of-range directional coordinates are zero. -/
theorem Quadratic.directional_eq_partial_sum (p : Quadratic)
    (z : ℕ → ℝ) (v : Vector) :
    p.directional z (extend v) =
      ∑ j : Fin 148, p.partialReal z j.val * v j := by
  simp only [Quadratic.directional, Quadratic.partialReal,
    add_mul, Finset.sum_add_distrib, linear_partial_sum, quadratic_partial_sum]

def matrixLinear (M : Fin 148 → Fin 148 → ℝ) : Vector →ₗ[ℝ] Vector where
  toFun v i := ∑ j : Fin 148, M i j * v j
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

def preconditioner : Vector →ₗ[ℝ] Vector :=
  matrixLinear (fun i j => (actual.inverse i j : ℝ))

def midpointJacobian : Vector →ₗ[ℝ] Vector :=
  matrixLinear (fun i j => (actual.jacobian i j : ℝ))

def quadraticRemainder (v : Vector) (i : Fin 148) : ℝ :=
  (polynomials.getD i.val ⟨0, [], []⟩).second (extend v)

def rootMap : Vector → Vector := preconditioned system preconditioner

@[simp] theorem preconditioner_apply (v : Vector) (i : Fin 148) :
    preconditioner v i = ∑ j : Fin 148, (actual.inverse i j : ℝ) * v j := rfl

@[simp] theorem midpointJacobian_apply (v : Vector) (i : Fin 148) :
    midpointJacobian v i = ∑ j : Fin 148, (actual.jacobian i j : ℝ) * v j := rfl

theorem system_midpoint (i : Fin 148) :
    system midpoint i = (actual.value i : ℝ) := by
  unfold system Certificate.value
  rw [Quadratic.eval_cast]
  simp only [actual_center_cast]

theorem partial_at_midpoint (i j : Fin 148) :
    (polynomials.getD i.val ⟨0, [], []⟩).partialReal
      (extend midpoint) j.val = (actual.jacobian i j : ℝ) := by
  unfold Certificate.jacobian
  rw [Quadratic.partial_cast]
  simp only [actual_center_cast]

/-- Exact second-order identity for the actual complete system. -/
theorem system_taylor (x : Vector) :
    system x = system midpoint + midpointJacobian (x - midpoint) +
      quadraticRemainder (x - midpoint) := by
  funext i
  have h := (polynomials.getD i.val ⟨0, [], []⟩).eval_add
    (extend midpoint) (extend (x - midpoint))
  have he : (fun n => extend midpoint n + extend (x - midpoint) n) = extend x := by
    funext n
    rw [extend_sub]
    ring
  rw [he, Quadratic.directional_eq_partial_sum] at h
  simp only [partial_at_midpoint] at h
  exact h

def boxRadius (e : ℕ) : ℝ := 1 / (10 : ℝ) ^ e

theorem boxRadius_pos (e : ℕ) : 0 < boxRadius e := by
  unfold boxRadius
  positivity

theorem boxRadius_cast (e : ℕ) :
    ((1 / 10 ^ e : ℚ) : ℝ) = boxRadius e := by
  unfold boxRadius
  push_cast; rfl

theorem box_contains_iff_norm (e : ℕ) (x : Vector) :
    (box e).Contains x ↔ ‖x - midpoint‖ ≤ boxRadius e := by
  rw [pi_norm_le_iff_of_nonneg (boxRadius_pos e).le]
  constructor
  · intro hx i
    have hi := hx i
    change midpoint i - boxRadius e ≤ x i ∧ x i ≤ midpoint i + boxRadius e at hi
    change ‖x i - midpoint i‖ ≤ boxRadius e
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro hx i
    have hi := hx i
    change ‖x i - midpoint i‖ ≤ boxRadius e at hi
    rw [Real.norm_eq_abs, abs_le] at hi
    change midpoint i - boxRadius e ≤ x i ∧ x i ≤ midpoint i + boxRadius e
    constructor <;> linarith [hi.1, hi.2]

theorem midpoint_mem_box (e : ℕ) : (box e).Contains midpoint := by
  rw [box_contains_iff_norm]
  simpa using (boxRadius_pos e).le

theorem box_complete (e : ℕ) : IsComplete {x : Vector | (box e).Contains x} := by
  have he : {x : Vector | (box e).Contains x} = Metric.closedBall midpoint (boxRadius e) := by
    ext x
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, box_contains_iff_norm]
  rw [he]
  exact Metric.isClosed_closedBall.isComplete

/-- An exact quadratic remainder has a Lipschitz constant given by twice
its absolute coefficient mass times the radius of the displacement box. -/
theorem Quadratic.second_difference_bound (p : Quadratic)
    (u v : ℕ → ℝ) {ρ D : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hu : ∀ n, |u n| ≤ ρ) (hv : ∀ n, |v n| ≤ ρ)
    (huv : ∀ n, |u n - v n| ≤ D) :
    |p.second u - p.second v| ≤ (p.curvature : ℝ) * ρ * D := by
  have hterm (t : ℤ × ℕ × ℕ) :
      |(t.1 : ℝ) * u t.2.1 * u t.2.2 - (t.1 : ℝ) * v t.2.1 * v t.2.2| ≤
        2 * |(t.1 : ℝ)| * ρ * D := by
    have he : (t.1 : ℝ) * u t.2.1 * u t.2.2 - (t.1 : ℝ) * v t.2.1 * v t.2.2 =
        (t.1 : ℝ) *
          (u t.2.1 * (u t.2.2 - v t.2.2) + (u t.2.1 - v t.2.1) * v t.2.2) := by
      ring
    rw [he, abs_mul]
    have hfirst : |u t.2.1 * (u t.2.2 - v t.2.2)| ≤ ρ * D := by
      rw [abs_mul]
      exact mul_le_mul (hu _) (huv _) (abs_nonneg _) hρ
    have hsecond : |(u t.2.1 - v t.2.1) * v t.2.2| ≤ D * ρ := by
      rw [abs_mul]
      exact mul_le_mul (huv _) (hv _) (abs_nonneg _) hD
    calc
      _ ≤ |(t.1 : ℝ)| * (ρ * D + D * ρ) :=
        mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) (abs_nonneg _)
      _ = _ := by ring
  unfold Quadratic.second
  rw [← list_sum_map_sub]
  calc
    _ ≤ (p.quadratic.map (fun t => 2 * |(t.1 : ℝ)| * ρ * D)).sum :=
      list_abs_sum_le _ _ _ (fun t ht => hterm t)
    _ = (p.curvature : ℝ) * ρ * D := by
      rw [Quadratic.curvature_cast, list_sum_map_mul_right,
        list_sum_map_mul_right, list_sum_map_mul_left]

theorem quadraticRemainder_difference_bound (e : ℕ) {x y : Vector}
    (hx : (box e).Contains x) (hy : (box e).Contains y) (i : Fin 148) :
    |quadraticRemainder (x - midpoint) i - quadraticRemainder (y - midpoint) i| ≤
      ((polynomials.getD i.val ⟨0, [], []⟩).curvature : ℝ) *
        boxRadius e * ‖x - y‖ := by
  have hxnorm := (box_contains_iff_norm e x).mp hx
  have hynorm := (box_contains_iff_norm e y).mp hy
  apply Quadratic.second_difference_bound _ _ _ (boxRadius_pos e).le (norm_nonneg _)
  · intro n
    exact (extend_abs_le_norm _ n).trans hxnorm
  · intro n
    exact (extend_abs_le_norm _ n).trans hynorm
  · intro n
    have he : extend (x - midpoint) n - extend (y - midpoint) n = extend (x - y) n := by
      simp only [extend_sub]
      ring
    rw [he]
    exact extend_abs_le_norm _ n

theorem residual_cast (i : Fin 148) :
    (actual.residual i : ℝ) = |preconditioner (system midpoint) i| := by
  unfold Certificate.residual
  rw [Rat.cast_abs]
  push_cast
  simp only [preconditioner_apply, system_midpoint]

theorem linearError_cast (i : Fin 148) :
    (actual.linearError i : ℝ) =
      ∑ j : Fin 148,
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin 148, (actual.inverse i k : ℝ) * (actual.jacobian k j : ℝ)| := by
  unfold Certificate.linearError
  push_cast
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero]

theorem curvature_cast (i : Fin 148) :
    (actual.curvature i : ℝ) =
      ∑ k : Fin 148, |(actual.inverse i k : ℝ)| *
        ((polynomials.getD k.val ⟨0, [], []⟩).curvature : ℝ) := by
  unfold Certificate.curvature
  push_cast; rfl

theorem linearError_nonneg (i : Fin 148) : 0 ≤ (actual.linearError i : ℝ) := by
  rw [linearError_cast]
  exact Finset.sum_nonneg (fun j hj => abs_nonneg _)

theorem curvature_nonneg (i : Fin 148) : 0 ≤ (actual.curvature i : ℝ) := by
  rw [curvature_cast]
  exact Finset.sum_nonneg (fun k hk =>
    mul_nonneg (abs_nonneg _) (Quadratic.curvature_nonneg _))

theorem rowBounds_real (e : ℕ) (hrows : actual.RowBounds e) (i : Fin 148) :
    (actual.linearError i : ℝ) + boxRadius e * (actual.curvature i : ℝ) < 1 ∧
      (actual.residual i : ℝ) + boxRadius e * (actual.linearError i : ℝ) +
        boxRadius e ^ 2 * (actual.curvature i : ℝ) < boxRadius e := by
  have h := hrows i
  have hcast := boxRadius_cast e
  rw [← hcast]
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

private theorem linear_error_identity (v : Vector) (i : Fin 148) :
    v i - preconditioner (midpointJacobian v) i =
      ∑ j : Fin 148,
        ((if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin 148, (actual.inverse i k : ℝ) * (actual.jacobian k j : ℝ)) * v j := by
  have hidentity : (∑ j : Fin 148, (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    simp
  have hprod : preconditioner (midpointJacobian v) i =
      ∑ j : Fin 148,
        (∑ k : Fin 148, (actual.inverse i k : ℝ) * (actual.jacobian k j : ℝ)) * v j := by
    simp only [preconditioner_apply, midpointJacobian_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hprod, ← hidentity, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem linear_error_bound (v : Vector) (i : Fin 148) :
    |v i - preconditioner (midpointJacobian v) i| ≤
      (actual.linearError i : ℝ) * ‖v‖ := by
  rw [linear_error_identity, linearError_cast, Finset.sum_mul]
  calc
    _ ≤ ∑ j : Fin 148,
        |((if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin 148, (actual.inverse i k : ℝ) * (actual.jacobian k j : ℝ)) * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f := v) j))
        (abs_nonneg _)

theorem preconditioned_remainder_bound (e : ℕ) {x y : Vector}
    (hx : (box e).Contains x) (hy : (box e).Contains y) (i : Fin 148) :
    |preconditioner
      (quadraticRemainder (x - midpoint) - quadraticRemainder (y - midpoint)) i| ≤
      (actual.curvature i : ℝ) * boxRadius e * ‖x - y‖ := by
  rw [preconditioner_apply, curvature_cast]
  calc
    _ ≤ ∑ k : Fin 148,
        |(actual.inverse i k : ℝ) *
          (quadraticRemainder (x - midpoint) k - quadraticRemainder (y - midpoint) k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 148,
        |(actual.inverse i k : ℝ)| *
          (((polynomials.getD k.val ⟨0, [], []⟩).curvature : ℝ) *
            boxRadius e * ‖x - y‖) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (quadraticRemainder_difference_bound e hx hy k) (abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring

private theorem rootMap_difference (x y : Vector) :
    rootMap x - rootMap y =
      (x - y) - preconditioner (midpointJacobian (x - y)) -
        preconditioner
          (quadraticRemainder (x - midpoint) - quadraticRemainder (y - midpoint)) := by
  have hs : system x - system y = midpointJacobian (x - y) +
      (quadraticRemainder (x - midpoint) - quadraticRemainder (y - midpoint)) := by
    rw [system_taylor x, system_taylor y]
    have hj : midpointJacobian (x - midpoint) - midpointJacobian (y - midpoint) =
        midpointJacobian (x - y) := by
      rw [← map_sub]
      congr 1
      abel
    rw [← hj]
    abel
  unfold rootMap preconditioned
  rw [show x - preconditioner (system x) - (y - preconditioner (system y)) =
      (x - y) - preconditioner (system x - system y) by rw [map_sub]; abel]
  rw [hs, map_add]
  abel

/-- This is the coordinatewise Lipschitz estimate actually certified by
`linearError + ρ * curvature < 1`. -/
theorem rootMap_coordinate_lipschitz (e : ℕ) {x y : Vector}
    (hx : (box e).Contains x) (hy : (box e).Contains y) (i : Fin 148) :
    |rootMap x i - rootMap y i| ≤
      ((actual.linearError i : ℝ) + boxRadius e * (actual.curvature i : ℝ)) *
        ‖x - y‖ := by
  have he := congrFun (rootMap_difference x y) i
  change rootMap x i - rootMap y i =
      ((x i - y i) - preconditioner (midpointJacobian (x - y)) i) -
        preconditioner
          (quadraticRemainder (x - midpoint) - quadraticRemainder (y - midpoint)) i at he
  rw [he]
  have ha := linear_error_bound (x - y) i
  have hb := preconditioned_remainder_bound e hx hy i
  calc
    _ ≤ |(x i - y i) - preconditioner (midpointJacobian (x - y)) i| +
        |preconditioner
          (quadraticRemainder (x - midpoint) - quadraticRemainder (y - midpoint)) i| :=
      abs_sub _ _
    _ ≤ (actual.linearError i : ℝ) * ‖x - y‖ +
        (actual.curvature i : ℝ) * boxRadius e * ‖x - y‖ := add_le_add ha hb
    _ = _ := by ring

theorem rootMap_midpoint_residual (i : Fin 148) :
    |rootMap midpoint i - midpoint i| = (actual.residual i : ℝ) := by
  change |(midpoint i - preconditioner (system midpoint) i) - midpoint i| = _
  rw [show (midpoint i - preconditioner (system midpoint) i) - midpoint i =
      -preconditioner (system midpoint) i by ring, abs_neg, residual_cast]

theorem rootMap_maps_box (e : ℕ) (hrows : actual.RowBounds e) :
    Set.MapsTo rootMap {x : Vector | (box e).Contains x}
      {x : Vector | (box e).Contains x} := by
  intro x hx i
  have hρ := (boxRadius_pos e).le
  have hl0 : 0 ≤ (actual.linearError i : ℝ) + boxRadius e * (actual.curvature i : ℝ) :=
    add_nonneg (linearError_nonneg i) (mul_nonneg hρ (curvature_nonneg i))
  have hdist := (box_contains_iff_norm e x).mp hx
  have hl := rootMap_coordinate_lipschitz e hx (midpoint_mem_box e) i
  have hmul := mul_le_mul_of_nonneg_left hdist hl0
  have hr := (rowBounds_real e hrows i).2
  have habs : |rootMap x i - midpoint i| < boxRadius e := by
    have ht := abs_sub_le (rootMap x i) (rootMap midpoint i) (midpoint i)
    rw [rootMap_midpoint_residual] at ht
    nlinarith [hl, hmul]
  have hi := abs_lt.mp habs
  change midpoint i - boxRadius e ≤ rootMap x i ∧
    rootMap x i ≤ midpoint i + boxRadius e
  constructor <;> linarith [hi.1, hi.2]

private theorem composition_injective_of_linearError
    (hrow : ∀ i : Fin 148, (actual.linearError i : ℝ) < 1) :
    Function.Injective (preconditioner.comp midpointJacobian) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 148 => (actual.linearError i : ℝ)) Finset.univ_nonempty
  intro u v huv
  have hz : preconditioner (midpointJacobian (u - v)) = 0 := by
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr huv
  have hb : ‖u - v‖ ≤ (actual.linearError i : ℝ) * ‖u - v‖ := by
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (linearError_nonneg i) (norm_nonneg _))).mpr
    intro j
    have hj := linear_error_bound (u - v) j
    rw [hz, Pi.zero_apply, sub_zero] at hj
    change ‖u j - v j‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hj.trans (mul_le_mul_of_nonneg_right (hmax j (Finset.mem_univ j))
      (norm_nonneg _))
  have hn : ‖u - v‖ = 0 := by
    by_contra hn
    have hnpos : 0 < ‖u - v‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hp := mul_pos (sub_pos.mpr (hrow i)) hnpos
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- `YJ` being within distance less than one of the identity makes `J`
injective.  Finite dimensionality then makes `J` surjective, which forces
`Y` itself to be injective.  No independent inverse claim is assumed. -/
theorem preconditioner_injective (e : ℕ) (hrows : actual.RowBounds e) :
    Function.Injective preconditioner := by
  have he : ∀ i : Fin 148, (actual.linearError i : ℝ) < 1 := by
    intro i
    have h := (rowBounds_real e hrows i).1
    have hd := mul_nonneg (boxRadius_pos e).le (curvature_nonneg i)
    linarith
  have hcomp := composition_injective_of_linearError he
  have hJinj : Function.Injective midpointJacobian := by
    intro x y hxy
    apply hcomp
    exact congrArg preconditioner hxy
  have hJsurj : Function.Surjective midpointJacobian :=
    (LinearMap.injective_iff_surjective).mp hJinj
  intro u v huv
  obtain ⟨x, hx⟩ := hJsurj u
  obtain ⟨y, hy⟩ := hJsurj v
  have hxy : x = y := hcomp (by simpa only [LinearMap.comp_apply, hx, hy] using huv)
  exact hx.symm.trans ((congrArg midpointJacobian hxy).trans hy)

/-- The actual row certificate implies existence and uniqueness in its
specified box, for either supplied exponent. -/
theorem exists_unique_root_box (e : ℕ) (hrows : actual.RowBounds e) :
    ∃! z : Vector, system z = 0 ∧ (box e).Contains z := by
  let L : Fin 148 → ℝ := fun i =>
    (actual.linearError i : ℝ) + boxRadius e * (actual.curvature i : ℝ)
  have hL0 (i : Fin 148) : 0 ≤ L i :=
    add_nonneg (linearError_nonneg i)
      (mul_nonneg (boxRadius_pos e).le (curvature_nonneg i))
  have hL1 (i : Fin 148) : L i < 1 := (rowBounds_real e hrows i).1
  obtain ⟨imax, himax, hmax⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  let K : ℝ≥0 := ⟨L imax, hL0 imax⟩
  have hmap := rootMap_maps_box e hrows
  have hlipschitz {x y : Vector} (hx : (box e).Contains x) (hy : (box e).Contains y) :
      ‖rootMap x - rootMap y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr
    intro i
    change ‖rootMap x i - rootMap y i‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (rootMap_coordinate_lipschitz e hx hy i).trans
      (mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (norm_nonneg _))
  have hcontract : ContractingWith K
      (hmap.restrict rootMap {x : Vector | (box e).Contains x}
        {x : Vector | (box e).Contains x}) := by
    refine ⟨hL1 imax, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (rootMap x.val) (rootMap y.val) ≤ (K : ℝ) * dist x.val y.val
    simpa only [dist_eq_norm] using hlipschitz x.property y.property
  obtain ⟨z, hz, huniq⟩ := exists_unique_zero_of_contraction system preconditioner
    (preconditioner_injective e hrows) {x : Vector | (box e).Contains x} K
    (box_complete e) hmap hcontract ⟨midpoint, midpoint_mem_box e⟩
  refine ⟨z.val, ⟨hz, z.property⟩, ?_⟩
  intro y hy
  exact congrArg Subtype.val (huniq ⟨y, hy.2⟩ hy.1)

/-- The requested root obligation is discharged by the actual finite
148-dimensional certificate and the analytical argument above. -/
theorem actual_root_exists_unique : RootGoal := by
  exact exists_unique_root_box 80 actual_tight_rowBounds_fast

theorem actual_outer_root_exists_unique :
    ∃! z : Vector, system z = 0 ∧ outerBox.Contains z := by
  exact exists_unique_root_box 60 actual_outer_rowBounds_fast

/-- The outer and tight certificates isolate the same zero of the same
148 equations.  This is the link needed when an upper certificate is
evaluated on the outer box and the public radius is chosen in the tight box. -/
theorem outer_root_eq_tight_root {z w : Vector}
    (hz : system z = 0 ∧ outerBox.Contains z) (hw : RootSpec w) : z = w := by
  obtain ⟨u, hu, huniq⟩ := actual_outer_root_exists_unique
  exact (huniq z hz).trans (huniq w ⟨hw.1, tightBox_subset_outerBox w hw.2⟩).symm

end
end DiskCovering.N15.Root
