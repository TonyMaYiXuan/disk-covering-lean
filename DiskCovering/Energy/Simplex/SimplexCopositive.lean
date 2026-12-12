module

public import DiskCovering.Energy.Graph.RationalGramRemainder

@[expose] public section

/-! A shared, witness-free positive-orthant certificate.  Positive
off-diagonal entries need no payment.  The negative off-diagonal part is
scaled by one strictly positive vector and checked for diagonal dominance.
The matrix need not be positive semidefinite on arbitrary signed vectors.
No numerical spectrum, eigenvector or per-instance Gram is used. -/

namespace DiskCovering.Energy.Simplex.SimplexCopositive

open scoped BigOperators
open Graph.JointQuadraticForm

def negativePart {n : Nat} (A : QMatrix n) : QMatrix n :=
  fun i j => if i=j then A i i else min (A i j) 0

def scaled {n : Nat} (A : QMatrix n) (w : Fin n → ℚ) : QMatrix n :=
  fun i j => w i * negativePart A i j * w j

def Conditions {n : Nat} (A : QMatrix n) (w : Fin n → ℚ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i j, A i j=A j i) ∧
    ∀ i, (∑ j, if i=j then 0 else |scaled A w i j|) ≤ scaled A w i i

instance {n : Nat} (A : QMatrix n) (w : Fin n → ℚ) :
    Decidable (Conditions A w) := by
  unfold Conditions
  infer_instance

def check {n : Nat} (A : QMatrix n) (w : Fin n → ℚ) : Bool :=
  decide (Conditions A w)

noncomputable section

theorem check_sound {n : Nat} (A : QMatrix n) (w : Fin n → ℚ)
    (hc : check A w=true) (x : Fin n → ℝ) (hx : ∀ i, 0≤x i) :
    0≤qEval A x := by
  obtain ⟨hw,hs,hd⟩ : Conditions A w := of_decide_eq_true hc
  have ht (i j : Fin n) : negativePart A i j=negativePart A j i := by
    by_cases hij : i=j
    · subst j
      rfl
    · simp only [negativePart,hij,Ne.symm hij,ite_false,hs i j]
  have hs' (i j : Fin n) : scaled A w i j=scaled A w j i := by
    rw [scaled,scaled,ht i j]
    ring
  have hp := Graph.RationalGramRemainder.rational_dd_nonneg (scaled A w) hs' hd
    (fun i => x i/(w i : ℝ))
  have hwR (i : Fin n) : (w i : ℝ)≠0 := by
    exact ne_of_gt (by exact_mod_cast hw i)
  have he : qEval (scaled A w) (fun i => x i/(w i : ℝ))=
      qEval (negativePart A) x := by
    unfold qEval
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaled,Rat.cast_mul]
    field_simp [hwR i,hwR j]
  change 0 ≤ qEval (scaled A w) (fun i => x i/(w i : ℝ)) at hp
  rw [he] at hp
  apply hp.trans
  unfold qEval
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hm : negativePart A i j≤A i j := by
    by_cases hij : i=j
    · subst j
      simp [negativePart]
    · simpa only [negativePart,hij,ite_false] using min_le_left (A i j) 0
  have hmR : (negativePart A i j : ℝ)≤(A i j : ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmR (hx i)) (hx j)

/-- Entrywise lower coefficients are valid on the same nonnegative
barycentric vector.  This is the only sign restriction in the theorem. -/
theorem entrywise_lower {n : Nat} (A : QMatrix n)
    (B : Fin n → Fin n → ℝ) (hAB : ∀ i j, (A i j : ℝ)≤B i j)
    (x : Fin n → ℝ) (hx : ∀ i, 0≤x i) :
    qEval A x≤Graph.RationalGramRemainder.realQuad B x := by
  unfold qEval Graph.RationalGramRemainder.realQuad
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hAB i j) (hx i)) (hx j)

end
end DiskCovering.Energy.Simplex.SimplexCopositive
