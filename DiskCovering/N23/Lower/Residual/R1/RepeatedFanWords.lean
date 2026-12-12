module

public import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
meta import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

@[expose] public section

/-! Exact owner windows of the uncapped eight-fan word. A long window
contains its two endpoints. The finite test records when three actual
windows would cover twelve of the fourteen original owners. -/
namespace DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords

open DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
open scoped BigOperators

def owners (f : Fan) (i : Fin 8) : Finset (Fin 14) :=
  (Finset.range (f i + 1)).image
    (fun k => ⟨(«prefix» f i + k) % 14, Nat.mod_lt _ (by decide)⟩)

def NoThreeCover (f : Fan) : Prop :=
  ∀ i j k : Fin 8, ((owners f i ∪ owners f j) ∪ owners f k).card < 12

instance (f : Fan) : Decidable (NoThreeCover f) := by
  unfold NoThreeCover
  infer_instance

def ZeroAdmissible (f : Fan) : Prop :=
  (∑ i, f i) = 14 ∧ (∀ i, f i ≤ 3) ∧
    ((Finset.univ : Finset (Fin 8)).filter (fun i => f i = 0)).card = 1 ∧
    (∀ i, f i + f (finRotate 8 i) ≤ 5) ∧ NoThreeCover f

instance (f : Fan) : Decidable (ZeroAdmissible f) := by
  unfold ZeroAdmissible
  infer_instance

def Result (f : Fan) : Prop :=
  threeCount f ≤ 3 ∧ (threeCount f = 3 → ∀ z : Fin 8, f z = 0 →
    f ((finRotate 8).symm z) = 3 ∧ f (finRotate 8 z) = 3)

instance (f : Fan) : Decidable (Result f) := by
  unfold Result
  infer_instance

def RepeatedComplete : Prop := ∀ a : Fin 7 → Fin 4,
  ZeroAdmissible (complete 0 4 a) → Result (complete 0 4 a)

instance repeatedDecidable : Decidable RepeatedComplete := by
  unfold RepeatedComplete
  infer_instance

def repeatedCheck : Bool := decide RepeatedComplete

private theorem repeated_checked : decide RepeatedComplete = true := by native_decide

theorem repeated_word (f : Fan) (hf : ZeroAdmissible f) : Result f := by
  obtain ⟨a, ha⟩ := complete_of_sum 0 4 f hf.1 (by
    intro i
    have h := hf.2.1 i
    omega)
  have exhaustive : RepeatedComplete := @of_decide_eq_true RepeatedComplete repeatedDecidable repeated_checked
  have h := exhaustive a
  rw [ha] at h
  exact h hf

end DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords
