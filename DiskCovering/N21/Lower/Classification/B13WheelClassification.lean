module

public import DiskCovering.N21.Lower.Classification.CompleteWheel
meta import DiskCovering.N21.Lower.Classification.CompleteWheel
public import DiskCovering.N21.Lower.Residual.B13WheelExclusion
meta import DiskCovering.N21.Lower.Residual.B13WheelExclusion

@[expose] public section

/-! Finite step words and their binding to the actual B13 wheel certificates. -/

namespace DiskCovering.N21.Lower.Classification

open scoped BigOperators

namespace B13WheelClassification

abbrev Word := Fin 7 → Fin 4

def positiveCount (s : Word) : ℕ :=
  (Finset.univ.filter (fun i => 0 < (s i).val)).card

def Admissible (s : Word) : Prop :=
  (∑ i, (s i).val)=13 ∧ 6 ≤ positiveCount s

instance (s : Word) : Decidable (Admissible s) := by
  unfold Admissible positiveCount
  infer_instance

def rotate (s : Word) (o : Fin 7) (i : Fin 7) : Fin 4 := s (o+i)

def regular (i : Fin 7) : Fin 4 := if i=0 then 1 else 2

private def StepSpec (s : Word) : Prop := Admissible s →
    (∃ o : Fin 7, (s o).val=3) ∨ (∃ o : Fin 7, rotate s o=regular)

private instance (s : Word) : Decidable (StepSpec s) := by
  unfold StepSpec
  infer_instance

private def allWordsCheck {α : Type} (p : α → Prop) [Decidable (∀ s, p s)] : Bool :=
  decide (∀ s, p s)

private theorem allWordsCheck_sound {α : Type} (p : α → Prop)
    [Decidable (∀ s, p s)] (h : allWordsCheck p = true) (s : α) : p s :=
  (@of_decide_eq_true (∀ t, p t) _ h) s

/-- This is the whole finite domain: zero steps are retained and six-support
words are tested with their original thirteen-owner budget. -/
@[no_expose] def stepCheck : Bool := allWordsCheck StepSpec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_stepCheck : stepCheck=true := by native_decide

theorem steps_three_or_regular (s : Word) (hs : Admissible s) :
    (∃ o : Fin 7, (s o).val=3) ∨
    (∃ o : Fin 7, rotate s o=regular) :=
  (allWordsCheck_sound StepSpec actual_stepCheck s) hs

theorem rotate_admissible (s : Word) (hs : Admissible s) (o : Fin 7) :
    Admissible (rotate s o) := by
  have h : ∀ (s : Word) (o : Fin 7), Admissible s → Admissible (rotate s o) := by
    native_decide
  exact h s o hs

/-- Selecting a physical three-step fan gives an actual member of the
396-entry source array, with the exact same seven ordered step values. -/
theorem bigfan_source (s : Word) (hs : Admissible s)
    (o : Fin 7) (ho : (s o).val=3) :
    ∃ j : Fin 396, ∀ i : Fin 7,
      Residual.B13WheelExclusion.bigSteps j i = (s (o+i)).val := by
  have hr := rotate_admissible s hs o
  apply Residual.B13WheelExclusion.bigfan_maps_complete (rotate s o)
  · simpa [rotate] using ho
  · exact hr.1
  · exact hr.2

/-- The no-three-step case has seven different support positions. -/
theorem regular_positive (s : Word) (hs : Admissible s)
    (hthree : ∀ i, (s i).val≠3) : positiveCount s=7 := by
  have h : ∀ s : Word, Admissible s → (∀ i, (s i).val≠3) → positiveCount s=7 := by
    native_decide
  exact h s hs hthree

/-- A regular two-step ear and its reflected role have the same source
orbit; the reflection is later applied to every physical label and pin. -/
theorem regular_ear_orbit (e : Fin 7) (he : e≠0) :
    ∃ j : Fin 3, ∃ reversed : Bool,
      Residual.B13WheelData.OuterEar.positions.getD j.val 0 =
        (if reversed then (-e).val else e.val) := by
  have h : ∀ e : Fin 7, e≠0 → ∃ j : Fin 3, ∃ reversed : Bool,
      Residual.B13WheelData.OuterEar.positions.getD j.val 0 =
        (if reversed then (-e).val else e.val) := by native_decide
  exact h e he

/-- Exact step values in all three actual outer-ear certificates. -/
theorem ear_source_regular : ∀ (j : Fin 3) (i : Fin 7),
    Residual.B13WheelExclusion.earSteps j i = (regular i).val := by native_decide

end B13WheelClassification
end DiskCovering.N21.Lower.Classification
