module

public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! Strict diagonal dominance and an invertible congruence prove positivity
of the actual real quadratic form. No eigenvalue or numerical factorization
is trusted. The numerical certificate supplies only rational interval bounds.
-/

namespace DiskCovering.N18.Lower.Candidate.DiagonalPositive

open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def qform (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

def offAbs (M : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else |M i j|

def rowMargin (M : Matrix ι ι ℝ) (i : ι) : ℝ :=
  M i i - ∑ j, offAbs M i j

omit [Fintype ι] in
theorem offAbs_symm {M : Matrix ι ι ℝ}
    (hs : ∀ i j, M i j = M j i) (i j : ι) : offAbs M i j = offAbs M j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [offAbs, h, Ne.symm h, hs i j]

private theorem mixed_term_lower (a x y : ℝ) :
    -( |a| * (x ^ 2 + y ^ 2) / 2) ≤ x * a * y := by
  have hxy : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hscale := mul_le_mul_of_nonneg_left hxy (abs_nonneg a)
  have habs := neg_abs_le (x * a * y)
  rw [abs_mul, abs_mul] at habs
  nlinarith

theorem qform_ge_margins (M : Matrix ι ι ℝ)
    (hs : ∀ i j, M i j = M j i) (x : ι → ℝ) :
    (∑ i, rowMargin M i * (x i) ^ 2) ≤ qform M x := by
  have hterm (i j : ι) :
      (if i = j then M i i * (x i) ^ 2 else 0) -
        offAbs M i j * ((x i) ^ 2 + (x j) ^ 2) / 2 ≤ x i * M i j * x j := by
    by_cases hij : i = j
    · subst j
      simp [offAbs]
      ring_nf
      exact le_rfl
    · simpa only [ite_eq_right hij, offAbs, zero_sub] using mixed_term_lower (M i j) (x i) (x j)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  have hfirst : (∑ i, ∑ j, offAbs M i j * (x i) ^ 2) =
      ∑ i, (∑ j, offAbs M i j) * (x i) ^ 2 := by
    simp only [Finset.sum_mul]
  have hsecond : (∑ i, ∑ j, offAbs M i j * (x j) ^ 2) =
      ∑ i, (∑ j, offAbs M i j) * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [offAbs_symm hs j i]
  have hcontrol : (∑ i, ∑ j,
        offAbs M i j * ((x i) ^ 2 + (x j) ^ 2) / 2) =
      ∑ i, (∑ j, offAbs M i j) * (x i) ^ 2 := by
    calc
      _ = ((∑ i, ∑ j, offAbs M i j * (x i) ^ 2) +
          (∑ i, ∑ j, offAbs M i j * (x j) ^ 2)) / 2 := by
        simp only [mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = _ := by rw [hfirst, hsecond]; ring
  have hdiag : (∑ i : ι, ∑ j : ι, if i = j then M i i * (x i) ^ 2 else 0) =
      ∑ i, M i i * (x i) ^ 2 := by simp
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hdiag, hcontrol] at hsum
  simpa only [rowMargin, sub_mul, Finset.sum_sub_distrib, qform] using hsum

theorem row_strict_positive (M : Matrix ι ι ℝ)
    (hs : ∀ i j, M i j = M j i)
    (hdom : ∀ i, (∑ j, offAbs M i j) < M i i)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < qform M x := by
  have hw : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i, hi⟩ := hw
  have hm : ∀ j, 0 < rowMargin M j := fun j => sub_pos.mpr (hdom j)
  have hpos : 0 < ∑ j, rowMargin M j * (x j) ^ 2 := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hm j).le (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ i, mul_pos (hm i) (sq_pos_of_ne_zero hi)⟩
  exact hpos.trans_le (qform_ge_margins M hs x)

omit [DecidableEq ι] in
theorem qform_eq_dot (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    qform M x = dotProduct x (M.mulVec x) := by
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  rfl

omit [DecidableEq ι] in
theorem qform_congruence (H R : Matrix ι ι ℝ) (x : ι → ℝ) :
    qform (R.transpose * H * R) x = qform H (R.mulVec x) := by
  rw [qform_eq_dot, qform_eq_dot,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

theorem congruence_positive (H R : Matrix ι ι ℝ) (hR : IsUnit R)
    (hs : ∀ i j, (R.transpose * H * R) i j = (R.transpose * H * R) j i)
    (hdom : ∀ i, (∑ j, offAbs (R.transpose * H * R) i j) <
      (R.transpose * H * R) i i)
    (d : ι → ℝ) (hd : d ≠ 0) : 0 < qform H d := by
  obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hR) d
  have hx0 : x ≠ 0 := by
    intro hz
    subst x
    exact hd (by simpa using hx.symm)
  have hp := row_strict_positive (R.transpose * H * R) hs hdom x hx0
  rwa [qform_congruence, hx] at hp

/-- Triangularity is checked literally, including every zero below the
diagonal; nonzero diagonal entries prove invertibility over the reals. -/
theorem upperTriangular_isUnit {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hu : ∀ i j, j < i → R i j = 0) (hd : ∀ i, R i i ≠ 0) : IsUnit R := by
  apply R.isUnit_iff_isUnit_det.mpr
  apply isUnit_iff_ne_zero.mpr
  have hupper : R.IsUpperTriangular := by
    intro i j hij
    exact hu i j hij
  rw [Matrix.det_of_isUpperTriangular hupper]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact hd i

end
end DiskCovering.N18.Lower.Candidate.DiagonalPositive
