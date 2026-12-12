module

public import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarBudget

@[expose] public section

/-!
# Exact B/k/K census and the four parent count domains

The finite checker proves exactly the numerical consequence of the scalar
inequality.  Actual owner counts, the cycle inequality, and the marked-origin
geometric exclusions are explicit inputs; no geometric claim is hidden in
the checker.
-/

namespace DiskCovering.N22.Lower.Residual.CountClassification

def price (B : ℕ) : ℚ := if B = 13 then 7 / 5 else if B = 14 then 4 / 5 else 3 / 5
def singleIntercept (B : ℕ) : ℚ :=
  if B = 13 then 2387681 / 10000000
  else if B = 14 then 494403 / 2500000 else 1868873 / 10000000
def repeatedIntercept (B : ℕ) : ℚ :=
  if B = 13 then 1510523 / 5000000
  else if B = 14 then 656359 / 2500000 else 1260657 / 5000000

def budget (B k K : ℕ) : ℚ :=
  (K : ℚ) * singleIntercept B + ((k - K : ℕ) : ℚ) *
    (repeatedIntercept B - singleIntercept B) -
    price B * (1 - ((B - K : ℕ) : ℚ) * (20375001 / 250000000))

def Survives (B k K : ℕ) : Prop :=
  (B = 13 ∧ ((k = 8 ∧ 7 ≤ K ∧ K ≤ 8) ∨ (k = 9 ∧ 6 ≤ K ∧ K ≤ 9))) ∨
  (B = 14 ∧ ((k = 7 ∧ K = 7) ∨ (k = 8 ∧ 6 ≤ K ∧ K ≤ 8))) ∨
  (B = 15 ∧ k = 7 ∧ 6 ≤ K ∧ K ≤ 7)

instance (B k K : ℕ) : Decidable (Survives B k K) := inferInstanceAs
  (Decidable ((B = 13 ∧ ((k = 8 ∧ 7 ≤ K ∧ K ≤ 8) ∨ (k = 9 ∧ 6 ≤ K ∧ K ≤ 9))) ∨
  (B = 14 ∧ ((k = 7 ∧ K = 7) ∨ (k = 8 ∧ 6 ≤ K ∧ K ≤ 8))) ∨
  (B = 15 ∧ k = 7 ∧ 6 ≤ K ∧ K ≤ 7)))

def check : Bool := decide (∀ B k K : Fin 23,
  13 ≤ B.val → B.val ≤ 15 → K.val ≤ k.val → k.val ≤ 22 - B.val →
  1 ≤ budget B.val k.val K.val → Survives B.val k.val K.val)

theorem check_eq_true : check = true := by native_decide

theorem check_sound (hcheck : check = true) (B k K : ℕ)
    (hB : 13 ≤ B) (hB' : B ≤ 15) (hK : K ≤ k) (hk : k ≤ 22 - B)
    (hbudget : 1 ≤ budget B k K) : Survives B k K := by
  unfold check at hcheck
  have hall := of_decide_eq_true hcheck
  have hB23 : B < 23 := by omega
  have hk23 : k < 23 := by omega
  have hK23 : K < 23 := by omega
  exact hall ⟨B, hB23⟩ ⟨k, hk23⟩ ⟨K, hK23⟩ hB hB' hK hk hbudget

theorem budget_cast (B k K : ℕ) :
    (budget B k K : ℝ) = ordinaryBudget B k K
      (price B : ℝ) (singleIntercept B : ℝ) (repeatedIntercept B : ℝ) := by
  simp [budget, ordinaryBudget, arcCap]

theorem survives_of_real_budget (B k K : ℕ)
    (hB : 13 ≤ B) (hB' : B ≤ 15) (hK : K ≤ k) (hk : k ≤ 22 - B)
    (hbudget : 1 ≤ ordinaryBudget B k K
      (price B : ℝ) (singleIntercept B : ℝ) (repeatedIntercept B : ℝ)) :
    Survives B k K := by
  apply check_sound check_eq_true B k K hB hB' hK hk
  have hreal : (1 : ℝ) ≤ (budget B k K : ℝ) := by rwa [budget_cast]
  exact_mod_cast hreal

/-- The counts and marked-origin facts defining D1--D4 in PROOF section 6. -/
def ParentDomain (B I k K : ℕ) (originOn sameIncidentOwner : Bool) : Prop :=
  (B = 13 ∧ I = 9 ∧ k = 8 ∧ 7 ≤ K ∧ K ≤ 8 ∧ originOn = false) ∨
  (B = 13 ∧ I = 9 ∧ k = 9 ∧ 6 ≤ K ∧ K ≤ 8 ∧
    originOn = true ∧ sameIncidentOwner = true) ∨
  (B = 14 ∧ I = 8 ∧ k = 7 ∧ K = 7 ∧ originOn = false) ∨
  (B = 14 ∧ I = 8 ∧ k = 8 ∧ 6 ≤ K ∧ K ≤ 7 ∧ originOn = true)

/-- Arithmetic assembly of the four parents.  Each marked premise is named
separately so that a missing actual geometric exclusion remains visible. -/
theorem parents_of_marked_exclusions (B I k K : ℕ) (originOn sameIncidentOwner : Bool)
    (hsurvive : Survives B k K) (htotal : B + I ≤ 22) (hkI : k ≤ I)
    (hoff : originOn = false → k < I)
    (h15 : B ≠ 15)
    (h13eight : B = 13 → k = 8 → originOn = false)
    (h14seven : B = 14 → k = 7 → originOn = false)
    (h13same : B = 13 → originOn = true → sameIncidentOwner = true)
    (h13nine : B = 13 → k = 9 → K ≤ 8)
    (h14eight : B = 14 → k = 8 → K ≤ 7) :
    ParentDomain B I k K originOn sameIncidentOwner := by
  rcases hsurvive with ⟨hB, hcases⟩ | ⟨hB, hcases⟩ | ⟨hB, _⟩
  · rcases hcases with ⟨hk, hK, hK'⟩ | ⟨hk, hK, hK'⟩
    · have ho := h13eight hB hk
      have hI : I = 9 := by have := hoff ho; omega
      exact Or.inl ⟨hB, hI, hk, hK, hK', ho⟩
    · have hI : I = 9 := by omega
      have ho : originOn = true := by
        cases hor : originOn
        · have := hoff hor
          omega
        · rfl
      exact Or.inr (Or.inl ⟨hB, hI, hk, hK, h13nine hB hk,
        ho, h13same hB ho⟩)
  · rcases hcases with ⟨hk, hK⟩ | ⟨hk, hK, hK'⟩
    · have ho := h14seven hB hk
      have hI : I = 8 := by have := hoff ho; omega
      exact Or.inr (Or.inr (Or.inl ⟨hB, hI, hk, hK, ho⟩))
    · have hI : I = 8 := by omega
      have ho : originOn = true := by
        cases hor : originOn
        · have := hoff hor
          omega
        · rfl
      exact Or.inr (Or.inr (Or.inr ⟨hB, hI, hk, hK, h14eight hB hk, ho⟩))
  · exact False.elim (h15 hB)

theorem parent_has_twenty_two {B I k K : ℕ} {originOn sameIncidentOwner : Bool}
    (h : ParentDomain B I k K originOn sameIncidentOwner) : B + I = 22 := by
  rcases h with h | h | h | h <;> rcases h with ⟨rfl, rfl, _⟩ <;> rfl

end DiskCovering.N22.Lower.Residual.CountClassification
