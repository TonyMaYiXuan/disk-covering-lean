module

public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Energy.Graph.RodBudget
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.Energy.Harmonic
open DiskCovering.Energy.Graph (divergence force_work_identity weightedEnergy weightedForce weighted_rod_budget)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq sqNorm sqNorm_pos vsmul vsub)
open scoped BigOperators

noncomputable def weightedRodLength {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) : ℝ :=
  ∑ e, w e * length (vsub (a (edges e).1) (a (edges e).2))

noncomputable def targetVarianceGap {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) (r c : ℝ) : ℝ :=
  weightedEnergy edges w a - r^2 + c/r^2 *
    ∑ e, w e * (sqDist (a (edges e).1) (a (edges e).2) - r^2)^2

theorem weightedRodLength_nonneg {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point)
    (hw : ∀ e, 0 ≤ w e) :
    0 ≤ weightedRodLength edges w a := by
  unfold weightedRodLength
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (hw e) (length_nonneg _)

theorem weightedRodLength_pos_of_edge {E V : Type*} [Fintype E] [DecidableEq E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) (e₀ : E)
    (hw : ∀ e, 0 ≤ w e) (hweight : 0 < w e₀)
    (hdistinct : a (edges e₀).1 ≠ a (edges e₀).2) :
    0 < weightedRodLength edges w a := by
  unfold weightedRodLength
  apply Finset.sum_pos' (fun e _ => mul_nonneg (hw e) (length_nonneg _))
  refine ⟨e₀, Finset.mem_univ _, ?_⟩
  apply mul_pos hweight
  have hv : vsub (a (edges e₀).1) (a (edges e₀).2) ≠ (0,0) := by
    intro hz
    apply hdistinct
    apply Prod.ext
    · exact sub_eq_zero.mp (congrArg Prod.fst hz)
    · exact sub_eq_zero.mp (congrArg Prod.snd hz)
  exact Real.sqrt_pos.2 (sqNorm_pos _ hv)

/-- A harmonic test realization supplies a balanced flow for every actual
realization with the same anchors. The actual free points are unrestricted. -/
theorem harmonic_flow_work {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) (anchors : Finset V)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0)) :
    weightedEnergy edges w a =
      ∑ e, dot (weightedForce edges w a e)
        (vsub (z (edges e).1) (z (edges e).2)) := by
  have he : weightedEnergy edges w a =
      ∑ e, dot (weightedForce edges w a e)
        (vsub (a (edges e).1) (a (edges e).2)) := by
    apply Finset.sum_congr rfl
    intro e _
    dsimp [weightedForce, dot, vsmul, vsub, sqDist]
    ring
  rw [he, ← force_work_identity, ← force_work_identity]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : v ∈ anchors
  · rw [hanchors v ha]
  · simp [hfree v ha, dot]

theorem harmonic_flow_upper {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) (anchors : Finset V)
    (hw : ∀ e, 0 ≤ w e)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0))
    {ρ : ℝ} (hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) :
    weightedEnergy edges w a ≤ ρ * weightedRodLength edges w a := by
  rw [harmonic_flow_work edges w a z anchors hanchors hfree]
  unfold weightedRodLength
  let testRod (e : E) := vsub (a (edges e).1) (a (edges e).2)
  let actualRod (e : E) := vsub (z (edges e).1) (z (edges e).2)
  have hwork :
      (∑ e, dot (weightedForce edges w a e) (actualRod e)) =
      ∑ e, w e * dot (testRod e) (actualRod e) := by
    apply Finset.sum_congr rfl
    intro e _
    dsimp [weightedForce, testRod, dot, vsmul]
    ring
  change (∑ e, dot (weightedForce edges w a e) (actualRod e)) ≤
    ρ * ∑ e, w e * length (testRod e)
  rw [hwork]
  apply weighted_rod_budget _ _ _ _ hw
  intro e
  calc
    dot (testRod e) (actualRod e) ≤ length (testRod e) * length (actualRod e) :=
      dot_le_length_mul _ _
    _ ≤ length (testRod e) * ρ :=
      mul_le_mul_of_nonneg_left (hrods e) (length_nonneg _)
    _ = ρ * length (testRod e) := mul_comm _ _

/-- The square-root deficit identity, in a form with no untrusted equality or
division by a possibly zero rod length. Only the target radius is positive. -/
theorem target_variance_term {x r c : ℝ} (hr : 0 < r)
    (hc : c*(x+r)^2 ≤ r^2) :
    c/r^2*(x^2-r^2)^2 ≤ x^2+r^2-2*r*x := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hp := mul_le_mul_of_nonneg_right hc (sq_nonneg (x-r))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hr2).mpr
  nlinarith only [hp]

/-- A coefficient bound for rods with squared length at most twice the squared radius. -/
theorem variance_three_twentieths_condition {x r : ℝ}
    (hx : 0 ≤ x) (hr : 0 < r) (hrod : x^2 ≤ 2*r^2) :
    (3/20:ℝ)*(x+r)^2 ≤ r^2 := by
  have hb : x ≤ 3/2*r := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hb (le_of_lt hr)
  nlinarith [sq_nonneg r]

theorem target_variance_flow_gap {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) {r c : ℝ}
    (hr : 0 < r) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hc : ∀ e, c*(length (vsub (a (edges e).1) (a (edges e).2))+r)^2 ≤ r^2) :
    targetVarianceGap edges w a r c ≤
      2*(weightedEnergy edges w a-r*weightedRodLength edges w a) := by
  have hs (e : E) : length (vsub (a (edges e).1) (a (edges e).2))^2 =
      sqDist (a (edges e).1) (a (edges e).2) := by
    simpa [sqNorm, vsub, sqDist] using
      length_sq (vsub (a (edges e).1) (a (edges e).2))
  have ht e := target_variance_term hr (hc e)
  simp_rw [hs] at ht
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => mul_le_mul_of_nonneg_left (ht e) (hw e))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hb
  simp_rw [← mul_assoc, mul_comm (w _) (c/r^2)] at hb
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul] at hb
  have hlength : (∑ e, w e*(2*(r*length (vsub (a (edges e).1) (a (edges e).2))))) =
      2*r*(∑ e, w e*length (vsub (a (edges e).1) (a (edges e).2))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hlength] at hb
  unfold targetVarianceGap weightedEnergy weightedRodLength
  linarith

theorem targetVarianceGap_nonneg_of_energy_lower {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point)
    {r c : ℝ} (_hr : 0 < r) (hc : 0 ≤ c) (hw : ∀ e, 0 ≤ w e)
    (henergy : r^2 ≤ weightedEnergy edges w a) :
    0 ≤ targetVarianceGap edges w a r c := by
  have hcoef : 0 ≤ c/r^2 := div_nonneg hc (sq_nonneg r)
  have hsum : 0 ≤ ∑ e, w e *
      (sqDist (a (edges e).1) (a (edges e).2) - r^2)^2 := by
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (hw e) (sq_nonneg _)
  unfold targetVarianceGap
  nlinarith [mul_nonneg hcoef hsum]

/-- Full lower-bound semantics of the harmonic-flow/target-variance method.
The nonnegativity premise must be supplied by a proved continuous reduction
such as the complete Bernstein/Hessian certificate, not a program PASS flag. -/
theorem harmonic_variance_lower_bound {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) (anchors : Finset V)
    {r c ρ : ℝ} (hr : 0 < r) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0))
    (hc : ∀ e, c*(length (vsub (a (edges e).1) (a (edges e).2))+r)^2 ≤ r^2)
    (hgap : 0 ≤ targetVarianceGap edges w a r c)
    (hpositive : 0 < weightedRodLength edges w a)
    (hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) : r ≤ ρ := by
  have hu := harmonic_flow_upper edges w a z anchors hw hanchors hfree hrods
  have hg := target_variance_flow_gap edges w a hr hw hsum hc
  nlinarith

end DiskCovering.Energy.Harmonic
