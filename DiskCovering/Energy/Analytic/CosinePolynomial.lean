module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! A finite cosine polynomial and its actual first and second derivatives
along arbitrary affine lines. This supplies the calculus connection that a
matrix convex-combination lemma alone does not provide. -/

namespace DiskCovering.Energy.Analytic.CosinePolynomial
open scoped BigOperators
open Set
noncomputable section

variable {I M : Type*} [Fintype I] [Fintype M]

def phase (a θ : I → ℝ) : ℝ := ∑ i, a i * θ i

def evaluate (a : M → I → ℝ) (c : M → ℝ) (θ : I → ℝ) : ℝ :=
  ∑ m, c m * Real.cos (phase (a m) θ)

def first (a : M → I → ℝ) (c : M → ℝ) (θ h : I → ℝ) : ℝ :=
  ∑ m, -c m * Real.sin (phase (a m) θ) * phase (a m) h

def second (a : M → I → ℝ) (c : M → ℝ) (θ h : I → ℝ) : ℝ :=
  ∑ m, -c m * Real.cos (phase (a m) θ) * (phase (a m) h)^2

def line (θ h : I → ℝ) (t : ℝ) : I → ℝ := fun i => θ i + t * h i

omit [Fintype I] in
@[simp] theorem line_zero (θ h : I → ℝ) : line θ h 0 = θ := by
  funext i
  simp [line]

theorem phase_line_deriv (a θ h : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => phase a (line θ h s)) (phase a h) t := by
  simpa [phase, line] using HasDerivAt.fun_sum
    (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
      (((hasDerivAt_id t).mul_const (h i)).const_add (θ i)).const_mul (a i))

theorem evaluate_line_deriv (a : M → I → ℝ) (c : M → ℝ) (θ h : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => evaluate a c (line θ h s)) (first a c (line θ h t) h) t := by
  unfold evaluate first
  convert HasDerivAt.fun_sum (fun m (_ : m ∈ (Finset.univ : Finset M)) =>
    ((phase_line_deriv (a m) θ h t).cos).const_mul (c m)) using 1
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem first_line_deriv (a : M → I → ℝ) (c : M → ℝ) (θ h : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => first a c (line θ h s) h) (second a c (line θ h t) h) t := by
  unfold first second
  convert HasDerivAt.fun_sum (fun m (_ : m ∈ (Finset.univ : Finset M)) =>
    (((phase_line_deriv (a m) θ h t).sin).const_mul (-c m)).mul_const (phase (a m) h)) using 1
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Finite coefficient and signed frequency identities prove the represented
real function; merging opposite modes needs no continuous premise. -/
theorem evaluate_grouped {T : Type*} [Fintype T] [DecidableEq M]
    (a : M → I → ℤ) (raw : T → I → ℤ) (index : T → M)
    (c : M → ℚ) (d : T → ℚ)
    (hcoeff : ∀ m, c m = ∑ t, if index t = m then d t else 0)
    (hfreq : ∀ t, raw t = a (index t) ∨ raw t = -a (index t))
    (θ : I → ℝ) :
    evaluate (fun m i => (a m i : ℝ)) (fun m => (c m : ℝ)) θ =
      ∑ t, (d t : ℝ) * Real.cos (phase (fun i => (raw t i : ℝ)) θ) := by
  unfold evaluate
  simp_rw [hcoeff, Rat.cast_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hcos : Real.cos (phase (fun i => (raw t i : ℝ)) θ) =
      Real.cos (phase (fun i => (a (index t) i : ℝ)) θ) := by
    rcases hfreq t with hp | hn
    · rw [hp]
    · simp [hn, phase, Finset.sum_neg_distrib]
  rw [hcos]
  simp [apply_ite, ite_mul]

/-- Curvature on the *closed* line segment and the actual zero derivative
at its initial endpoint imply the required minimum, without assuming the
initial point is interior to that segment. -/
theorem line_minimum (a : M → I → ℝ) (c : M → ℝ) (θ h : I → ℝ)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ second a c (line θ h t) h)
    (hfirst : first a c θ h = 0) :
    evaluate a c θ ≤ evaluate a c (line θ h 1) := by
  let f : ℝ → ℝ := fun t => evaluate a c (line θ h t)
  let f' : ℝ → ℝ := fun t => first a c (line θ h t) h
  let f'' : ℝ → ℝ := fun t => second a c (line θ h t) h
  have hdf t : HasDerivAt f (f' t) t := evaluate_line_deriv a c θ h t
  have hddf t : HasDerivAt f' (f'' t) t := first_line_deriv a c θ h t
  have hcont : ContinuousOn f (Icc 0 1) :=
    (show Differentiable ℝ f from fun t => (hdf t).differentiableAt).continuous.continuousOn
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t _ => (hddf t).hasDerivWithinAt)
      (fun t ht => hsecond t (interior_subset ht))
  have hf0 : HasDerivAt f 0 0 := by
    simpa only [f', line_zero, hfirst] using hdf 0
  have hs := hconv.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (by norm_num : (0 : ℝ) < 1) hf0
  simpa [slope_def_field, f] using hs

end
end DiskCovering.Energy.Analytic.CosinePolynomial
