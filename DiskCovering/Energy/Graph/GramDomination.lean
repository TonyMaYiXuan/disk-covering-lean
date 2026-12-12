module

public import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Tactic

@[expose] public section

/-!
Gram square-sum identities for direct energy certificates.

Zero pivots and rectangular factors
are allowed.  No inverse, triangularity or strict positivity is required.
-/

namespace DiskCovering.Energy.Graph.GramDomination

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def quad (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

theorem quad_gram_identity
    (A : ι → ι → ℝ) (factor : κ → ι → ℝ) (pivot : κ → ℝ)
    (hfactor : ∀ i j, A i j = ∑ k, pivot k * factor k i * factor k j)
    (x : ι → ℝ) :
    quad A x = ∑ k, pivot k * (∑ i, factor k i * x i)^2 := by
  unfold quad
  simp_rw [hfactor, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, pivot k * factor k i * factor k j * x i * x j) =
        ∑ i, ∑ k, ∑ j, pivot k * factor k i * factor k j * x i * x j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, pivot k * factor k i * factor k j * x i * x j :=
      Finset.sum_comm
    _ = ∑ k, pivot k * (∑ i, factor k i * x i)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem quad_nonneg_of_gram
    (A : ι → ι → ℝ) (factor : κ → ι → ℝ) (pivot : κ → ℝ)
    (hfactor : ∀ i j, A i j = ∑ k, pivot k * factor k i * factor k j)
    (hpivot : ∀ k, 0 ≤ pivot k) (x : ι → ℝ) :
    0 ≤ quad A x := by
  rw [quad_gram_identity A factor pivot hfactor x]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hpivot k) (sq_nonneg _))

theorem quad_sub (A B : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => A i j - B i j) x = quad A x - quad B x := by
  simp only [quad, sub_mul, Finset.sum_sub_distrib]

theorem quad_lower_of_gram_difference
    (A B : ι → ι → ℝ) (factor : κ → ι → ℝ) (pivot : κ → ℝ)
    (hfactor : ∀ i j, A i j - B i j =
      ∑ k, pivot k * factor k i * factor k j)
    (hpivot : ∀ k, 0 ≤ pivot k) (x : ι → ℝ) :
    quad B x ≤ quad A x := by
  have h := quad_nonneg_of_gram (fun i j => A i j - B i j)
    factor pivot hfactor hpivot x
  rw [quad_sub] at h
  exact sub_nonneg.mp h

end

structure Certificate (n rank : ℕ) where
  factor : Fin rank → Fin n → ℚ
  pivot : Fin rank → ℚ

/-- Only the factor identity and nonnegative weights are checked. -/
def check {n rank : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Certificate n rank) : Bool :=
  decide (∀ i j, A i j = ∑ k, cert.pivot k * cert.factor k i * cert.factor k j) &&
  decide (∀ k, 0 ≤ cert.pivot k)

theorem check_sound {n rank : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Certificate n rank) (h : check A cert = true)
    (x : Fin n → ℝ) : 0 ≤ quad (fun i j => (A i j : ℝ)) x := by
  have hf : (∀ i j, A i j =
      ∑ k, cert.pivot k * cert.factor k i * cert.factor k j) ∧
      (∀ k, 0 ≤ cert.pivot k) := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
  apply quad_nonneg_of_gram (fun i j => (A i j : ℝ))
    (fun k i => (cert.factor k i : ℝ)) (fun k => (cert.pivot k : ℝ))
  · intro i j
    have he := congrArg ((↑) : ℚ → ℝ) (hf.1 i j)
    simpa only [Rat.cast_sum, Rat.cast_mul] using he
  · intro k
    exact Rat.cast_nonneg.mpr (hf.2 k)

open Exact.Certificate.FiniteTable

@[noinline] def cacheCertificate {n rank : ℕ} (cert : Certificate n rank) :
    Certificate n rank :=
  let factor := materialize cert.factor
  let pivot := Vector.ofFn cert.pivot
  ⟨factor.get, pivot.get⟩

theorem cacheCertificate_eq {n rank : ℕ} (cert : Certificate n rank) :
    cacheCertificate cert = cert := by
  cases cert with
  | mk factor pivot =>
    have hf : (materialize factor).get = factor := materialize_get factor
    simp only [cacheCertificate, hf, vector_get_ofFn]

private def gramTerm {n rank : ℕ} (cert : Certificate n rank)
    (i j : Fin n) (k : Fin rank) : ℚ :=
  let fki := cert.factor k i
  if fki = 0 then 0
  else
    let fkj := cert.factor k j
    if fkj = 0 then 0
    else cert.pivot k * fki * fkj

private theorem gramTerm_eq {n rank : ℕ} (cert : Certificate n rank)
    (i j : Fin n) (k : Fin rank) :
    gramTerm cert i j k = cert.pivot k * cert.factor k i * cert.factor k j := by
  by_cases h1 : cert.factor k i = 0 <;> by_cases h2 : cert.factor k j = 0 <;>
    simp [gramTerm, h1, h2]

@[no_expose] def checkCached {n rank : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Certificate n rank) : Bool :=
  let matrix := materialize A
  let cached := cacheCertificate cert
  decide (∀ p : Fin n × Fin n,
    matrix.get p.1 p.2 = ((List.finRange rank).map (gramTerm cached p.1 p.2)).sum) &&
  decide (∀ k, 0 ≤ cached.pivot k)

theorem checkCached_eq {n rank : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Certificate n rank) : checkCached A cert = check A cert := by
  have hm : (materialize A).get = A := materialize_get A
  unfold checkCached check
  dsimp only
  simp only [hm, cacheCertificate_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hmat, hpiv⟩
    refine ⟨fun i j => ?_, hpiv⟩
    simpa only [← Fin.sum_univ_def, gramTerm_eq] using hmat (i, j)
  · rintro ⟨hmat, hpiv⟩
    refine ⟨fun ⟨i, j⟩ => ?_, hpiv⟩
    simpa only [← Fin.sum_univ_def, gramTerm_eq] using hmat i j

@[csimp] theorem check_eq_cached : @check = @checkCached := by
  funext n rank A cert
  exact (checkCached_eq A cert).symm

end DiskCovering.Energy.Graph.GramDomination
