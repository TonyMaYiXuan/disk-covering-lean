module

public import Mathlib.Tactic

@[expose] public section

/-! # Linear lower bounds on a box intersected with a slab

For a point in a coordinate box with a known bound on its coordinate sum,
`boxSlabDualBound` is the elementary Lagrange-dual lower bound for an affine
function.  The proof uses only order and ring arithmetic, so it applies to
both rational and real instances of the theorem.  In geometric applications,
rational certificate data can be cast to `ℝ` before applying it.
-/

namespace DiskCovering.Exact.Interval

/-- The lower bound obtained from a scalar multiplier for the sum constraint.
For each coordinate, the minimum is the exact minimum of the residual linear
term over its closed interval. -/
def boxSlabDualBound {K : Type*} [LinearOrder K] [Ring K] [IsOrderedRing K] {n : ℕ}
    (b lam sumLo sumHi : K) (lo hi coeff : Fin n → K) : K :=
  b + lam * (if 0 ≤ lam then sumLo else sumHi) +
    ∑ i, min ((coeff i - lam) * lo i) ((coeff i - lam) * hi i)

/-- A scalar-multiplier lower bound for every point in a box and slab.

The interval inequalities are coordinatewise, while `hsumLo` and `hsumHi`
give the supplied lower and upper bounds on `∑ x`.  No independence between
coordinates is assumed after the sum constraint is added: the single shared
multiplier `λ` prices that constraint. -/
theorem boxSlabLinearLower {K : Type*} [LinearOrder K] [Ring K] [IsOrderedRing K] {n : ℕ}
    (b lam sumLo sumHi : K) (lo hi coeff x : Fin n → K)
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i)
    (hsumLo : sumLo ≤ ∑ i, x i) (hsumHi : ∑ i, x i ≤ sumHi) :
    boxSlabDualBound b lam sumLo sumHi lo hi coeff ≤
      b + ∑ i, coeff i * x i := by
  have hterm (i : Fin n) :
      min ((coeff i - lam) * lo i) ((coeff i - lam) * hi i) ≤
        (coeff i - lam) * x i := by
    by_cases hcoeff : 0 ≤ coeff i - lam
    · exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (hlo i) hcoeff)
    · have hcoeff' : coeff i - lam ≤ 0 := le_of_not_ge hcoeff
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonpos_left (hhi i) hcoeff')
  have hterms :
      (∑ i, min ((coeff i - lam) * lo i) ((coeff i - lam) * hi i)) ≤
        ∑ i, (coeff i - lam) * x i :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hlam : lam * (if 0 ≤ lam then sumLo else sumHi) ≤ lam * (∑ i, x i) := by
    by_cases hlam0 : 0 ≤ lam
    · simp only [ite_eq_left hlam0]
      exact mul_le_mul_of_nonneg_left hsumLo hlam0
    · simp only [ite_eq_right hlam0]
      exact mul_le_mul_of_nonpos_left hsumHi (le_of_not_ge hlam0)
  have hdecomp :
      lam * (∑ i, x i) + ∑ i, (coeff i - lam) * x i =
        ∑ i, coeff i * x i := by
    calc
      lam * (∑ i, x i) + ∑ i, (coeff i - lam) * x i =
          ∑ i, (lam * x i + (coeff i - lam) * x i) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ i, coeff i * x i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [sub_mul]
            abel
  unfold boxSlabDualBound
  calc
    b + lam * (if 0 ≤ lam then sumLo else sumHi) +
        ∑ i, min ((coeff i - lam) * lo i) ((coeff i - lam) * hi i) =
      b + (lam * (if 0 ≤ lam then sumLo else sumHi) +
        ∑ i, min ((coeff i - lam) * lo i) ((coeff i - lam) * hi i)) := by
          rw [add_assoc]
    _ ≤ b + (lam * (∑ i, x i) + ∑ i, (coeff i - lam) * x i) :=
          add_le_add (le_refl b) (add_le_add hlam hterms)
    _ = b + ∑ i, coeff i * x i := by rw [hdecomp]

/-- The finite set of breakpoints for the scalar multiplier: zero and the
coordinate coefficients.  The definition is noncomputable only because real
equality is not decidable in Lean's kernel. -/
noncomputable def boxSlabDualCandidates {n : ℕ} (coeff : Fin n → ℝ) :
    Finset ℝ := by
  classical
  exact insert 0 (Finset.univ.image coeff)

/-- Soundness of taking the maximum over any finite set of candidate
multiplier lower bounds.  In particular this applies to
`boxSlabDualCandidates`, without requiring an optimizer or a continuous
argument about the multiplier. -/
theorem finiteImageMax_le_of_forall {α β : Type*} [LinearOrder β]
    [DecidableEq β] (candidates : Finset α) (hcandidates : candidates.Nonempty)
    (f : α → β) (rhs : β) (hcandidate : ∀ a ∈ candidates, f a ≤ rhs) :
    (candidates.image f).max' (hcandidates.image f) ≤ rhs := by
  classical
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
  exact hcandidate a ha

/-- Specialized finite-max soundness for the natural breakpoint set
`{0} ∪ {coeff i}`. -/
theorem boxSlabDualBreakpointsMax_sound {n : ℕ}
    (b sumLo sumHi : ℝ) (lo hi coeff x : Fin n → ℝ)
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i)
    (hsumLo : sumLo ≤ ∑ i, x i) (hsumHi : ∑ i, x i ≤ sumHi) :
    ((boxSlabDualCandidates coeff).image
      (fun lam => boxSlabDualBound b lam sumLo sumHi lo hi coeff)).max'
        (by
          classical
          exact ⟨boxSlabDualBound b 0 sumLo sumHi lo hi coeff,
            Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 _, rfl⟩⟩) ≤
      b + ∑ i, coeff i * x i := by
  classical
  apply finiteImageMax_le_of_forall (boxSlabDualCandidates coeff)
    (by exact ⟨0, Finset.mem_insert_self 0 _⟩)
    (fun lam => boxSlabDualBound b lam sumLo sumHi lo hi coeff)
    (b + ∑ i, coeff i * x i)
  intro lam hlam
  exact boxSlabLinearLower b lam sumLo sumHi lo hi coeff x
    hlo hhi hsumLo hsumHi


end DiskCovering.Exact.Interval
