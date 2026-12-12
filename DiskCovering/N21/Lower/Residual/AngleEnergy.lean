module

public import DiskCovering.N21.Lower.Residual.AngleTaylor
public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.AngleEnergy
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Analytic.QuadraticSimplex

structure Data (n a e : ℕ) where
  pairs : Fin e → Fin a × Fin a
  weights : Fin e → ℚ
  terms : Fin e → DiskCovering.N21.Lower.Residual.AngleTaylor.Term n
  base : Fin a → ℚ
  displacement : Fin a → Fin n → ℚ
  target : ℚ
  margin : ℚ

def lowerMatrix {n a e : ℕ} (d : Data n a e) (i j : Fin n) : ℚ :=
  ∑ k, d.weights k * (d.terms k).lower i j

def check {n a e : ℕ} (d : Data n a e) : Bool :=
  let entries := Energy.Graph.IntervalMatrixPositive.matrixData (lowerMatrix d)
  let M : Fin n → Fin n → ℚ := Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries
  decide ((0 < d.margin) ∧
    (∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.AngleTaylor.check (d.terms k) = true) ∧
    (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
    (∀ k i, (d.terms k).phase i =
      d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i) ∧
    (∀ i j, d.target + d.margin ≤ M i j))

/-- The analytic part of the check is separate from the choice of
positivity certificate for the homogeneous quadratic. -/
def checkTaylor {n a e : ℕ} (d : Data n a e) : Bool :=
  decide ((∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.AngleTaylor.check (d.terms k) = true) ∧
    (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
    (∀ k i, (d.terms k).phase i =
      d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i))

/-- The whole closed angle domain, Taylor remainders and phase identities
do not depend on the network conductances.  Check this once for each
distinct expansion, then use the theorem below for every original key. -/
def checkShape {n a e : ℕ} (d : Data n a e) : Bool :=
  decide ((∀ k, DiskCovering.N21.Lower.Residual.AngleTaylor.check (d.terms k) = true) ∧
    (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
    (∀ k i, (d.terms k).phase i =
      d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i))

/-- Only the arithmetic depending on a response is repeated.  The matrix
is materialized once; analytic Taylor checks are supplied by `checkShape`. -/
def checkCoefficients {n a e : ℕ} (d : Data n a e) : Bool :=
  let entries := Energy.Graph.IntervalMatrixPositive.matrixData (lowerMatrix d)
  let M : Fin n → Fin n → ℚ := Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries
  decide ((0 < d.margin) ∧ (∀ k, 0 ≤ d.weights k) ∧
    (∀ i j, d.target + d.margin ≤ M i j))

theorem checkTaylor_of_shape {n a e : ℕ} (d : Data n a e)
    (hshape : checkShape d = true) (hw : ∀ k, 0 ≤ d.weights k) :
    checkTaylor d = true := by
  simp only [checkShape, decide_eq_true_eq] at hshape
  simp only [checkTaylor, decide_eq_true_eq]
  exact ⟨fun k => ⟨hw k, hshape.1 k⟩, hshape.2.1, hshape.2.2⟩

theorem check_of_parts {n a e : ℕ} (d : Data n a e)
    (hshape : checkShape d = true) (hcoeff : checkCoefficients d = true) :
    check d = true := by
  simp only [checkShape, decide_eq_true_eq] at hshape
  simp only [checkCoefficients, Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData,
    decide_eq_true_eq] at hcoeff
  simp only [check, Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData, decide_eq_true_eq]
  exact ⟨hcoeff.1, fun k => ⟨hcoeff.2.1 k, hshape.1 k⟩,
    hshape.2.1, hshape.2.2, hcoeff.2.2⟩

noncomputable def angle {n a e : ℕ} (d : Data n a e)
    (x : Fin n → ℝ) (i : Fin a) : ℝ :=
  2 * Real.pi * ((d.base i : ℝ) + ∑ j, x j * (d.displacement i j : ℝ))

noncomputable def point {n a e : ℕ} (d : Data n a e)
    (x : Fin n → ℝ) (i : Fin a) : Point :=
  (Real.cos (angle d x i), Real.sin (angle d x i))

theorem circle_distance (s t : ℝ) :
    sqDist (Real.cos s, Real.sin s) (Real.cos t, Real.sin t) =
      2 * (1 - Real.cos (t - s)) := by
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

theorem average_sum {n e : ℕ} (x : Fin n → ℝ)
    (f : Fin e → Fin n → Fin n → ℝ) :
    average x (fun i j => ∑ k, f k i j) = ∑ k, average x (f k) := by
  unfold average
  simp_rw [Finset.mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, x i * x j * f k i j) =
      ∑ k, ∑ i, ∑ j, x i * x j * f k i j by
    calc
      _ = ∑ i, ∑ k, ∑ j, x i * x j * f k i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm]

theorem lower_bound {n a e : ℕ} (d : Data n a e)
    (hd : checkTaylor d = true) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    average x (fun i j => (lowerMatrix d i j : ℝ)) ≤
      weightedEnergy d.pairs (fun k => (d.weights k : ℝ)) (point d x) := by
  have h : (∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.AngleTaylor.check (d.terms k) = true) ∧
      (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
      (∀ k i, (d.terms k).phase i =
        d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i) := by
    simpa only [checkTaylor, decide_eq_true_eq] using hd
  rcases h with ⟨hw, href, hphase⟩
  have hterm (k : Fin e) :
      average x (fun i j => ((d.terms k).lower i j : ℝ)) ≤
        sqDist (point d x (d.pairs k).1) (point d x (d.pairs k).2) := by
    have ht := DiskCovering.N21.Lower.Residual.AngleTaylor.sound (d.terms k) (hw k).2 x hx hs
    have hangle : angle d x (d.pairs k).2 - angle d x (d.pairs k).1 =
        2 * Real.pi * (((d.terms k).reference : ℝ) +
          ∑ i, x i * ((d.terms k).phase i : ℝ)) := by
      simp only [angle, href k, hphase k, Rat.cast_sub, mul_sub,
        Finset.sum_sub_distrib]
      ring
    simpa only [point, circle_distance, hangle] using ht
  have hmatrix : average x (fun i j => (lowerMatrix d i j : ℝ)) =
      ∑ k, (d.weights k : ℝ) *
        average x (fun i j => ((d.terms k).lower i j : ℝ)) := by
    simp only [lowerMatrix, Rat.cast_sum, Rat.cast_mul]
    rw [average_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact average_smul x _ _
  rw [hmatrix]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k)
    (by exact_mod_cast (hw k).1))

/-- A finite check proves the strict energy inequality on the entire
simplex, with the same phase vector in every term. -/
theorem sound {n a e : ℕ} (d : Data n a e) (hd : check d = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    (d.target : ℝ) <
      weightedEnergy d.pairs (fun k => (d.weights k : ℝ)) (point d x) := by
  have h : (0 < d.margin) ∧
      (∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.AngleTaylor.check (d.terms k) = true) ∧
      (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
      (∀ k i, (d.terms k).phase i =
        d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i) ∧
      (∀ i j, d.target + d.margin ≤ lowerMatrix d i j) := by
    simpa only [check, Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData,
      decide_eq_true_eq] using hd
  rcases h with ⟨hmargin, hw, href, hphase, hM⟩
  have hterm (k : Fin e) :
      average x (fun i j => ((d.terms k).lower i j : ℝ)) ≤
        sqDist (point d x (d.pairs k).1) (point d x (d.pairs k).2) := by
    have ht := DiskCovering.N21.Lower.Residual.AngleTaylor.sound (d.terms k) (hw k).2 x hx hs
    have hangle : angle d x (d.pairs k).2 - angle d x (d.pairs k).1 =
        2 * Real.pi * (((d.terms k).reference : ℝ) +
          ∑ i, x i * ((d.terms k).phase i : ℝ)) := by
      simp only [angle, href k, hphase k, Rat.cast_sub, mul_sub,
        Finset.sum_sub_distrib]
      ring
    simpa only [point, circle_distance, hangle] using ht
  have hmatrix : average x (fun i j => (lowerMatrix d i j : ℝ)) =
      ∑ k, (d.weights k : ℝ) *
        average x (fun i j => ((d.terms k).lower i j : ℝ)) := by
    simp only [lowerMatrix, Rat.cast_sum, Rat.cast_mul]
    rw [average_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact average_smul x _ _
  have hlower : ((d.target + d.margin : ℚ) : ℝ) ≤
      average x (fun i j => (lowerMatrix d i j : ℝ)) := by
    rw [← average_const x hs (((d.target + d.margin : ℚ) : ℝ))]
    exact average_mono x hx _ _ (fun i j => by exact_mod_cast hM i j)
  have hupper : average x (fun i j => (lowerMatrix d i j : ℝ)) ≤
      weightedEnergy d.pairs (fun k => (d.weights k : ℝ)) (point d x) := by
    rw [hmatrix]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k)
      (by exact_mod_cast (hw k).1))
  have hmR : (0 : ℝ) < d.margin := by exact_mod_cast hmargin
  push_cast at hlower
  exact (by linarith : (d.target : ℝ) < d.target + d.margin).trans_le
    (hlower.trans hupper)

end DiskCovering.N21.Lower.Residual.AngleEnergy
