module

public import DiskCovering.N12.Lower.Classification.InteriorCardinality
public import DiskCovering.N12.Lower.Classification.BoundaryCardinality
public import DiskCovering.N12.Lower.Classification.BadGlueRecovery

@[expose] public section

/-! Strong induction for the actual finite state cardinalities.  The
arithmetic uses the checked small-family lower witnesses exactly at the
subtracted bad-state term.  The structural maps are isolated in the first
lemma so that their later concrete providers can be substituted directly. -/

namespace DiskCovering.N12.Lower.Classification
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Complete numerical induction from actual structural embeddings.  No
numerical equality of a child count is assumed: upper induction and the
independent small-family lower witnesses have their respective directions. -/
theorem bounded_card_upper_of_maps
    (smallLower : ∀ {B I : ℕ}, I ≤ 2 → B+I ≤ 11 →
      rootedCount B I ≤ Fintype.card (CountedState B I))
    (boundaryMap : ∀ B I, 3 ≤ B → I ≤ 3 → B+I ≤ 12 →
      Nonempty (BoundaryStates B I ↪ SplitChildren B I))
    (badMap : ∀ B I, 3 ≤ B → 0 < I → I ≤ 3 → B+I ≤ 12 →
      Nonempty (BadChildren B I ↪ BadChildStates B I))
    {B I : ℕ} (hI : I ≤ 3) (hN : B+I ≤ 12) :
    Fintype.card (CountedState B I) ≤ rootedCount B I := by
  suffices ∀ w B I : ℕ, 2*I+B=w → I ≤ 3 → B+I ≤ 12 →
      Fintype.card (CountedState B I) ≤ rootedCount B I by
    exact this (2*I+B) B I rfl hI hN
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro B I hw hI hN
      by_cases hbase : B ≤ 2
      · exact (CountedState.card_base hbase).le
      have hB : 3 ≤ B := by omega
      let bd : BoundaryStates B I ↪ SplitChildren B I :=
        Classical.choice (boundaryMap B I hB hI hN)
      have hstructure := legal_card_le_of_boundary_injection bd bd.injective
      have hsplit : Fintype.card (SplitChildren B I) ≤
          ∑ k : Fin (B-2), ∑ j : Fin (I+1), Nat.choose I j.val *
            rootedCount (k.val+2) j.val * rootedCount (B-(k.val+1)) (I-j.val) := by
        apply split_card_upper
        · intro k j
          have hk := k.isLt
          have hj := j.isLt
          apply ih (2*j.val+(k.val+2)) (by omega) (k.val+2) j.val rfl
          · omega
          · omega
        · intro k j
          have hk := k.isLt
          have hj := j.isLt
          apply ih (2*(I-j.val)+(B-(k.val+1))) (by omega)
            (B-(k.val+1)) (I-j.val) rfl
          · omega
          · omega
      rw [CountedState.card_of_ge_three hB]
      by_cases hzero : I = 0
      · subst I
        have hbound : Fintype.card (LegalState B 0) ≤
            ∑ k : Fin (B-2), ∑ j : Fin (0+1), Nat.choose 0 j.val *
              rootedCount (k.val+2) j.val * rootedCount (B-(k.val+1)) (0-j.val) := by
          have hstart : Fintype.card (LegalState B 0) ≤ Fintype.card (SplitChildren B 0) := by
            simpa only [zero_mul,add_zero] using hstructure
          exact hstart.trans hsplit
        calc
          _ ≤ _ := hbound
          _ = rootedCount B 0 := by
            conv_rhs => rw [rootedCount]
            simp only [dite_eq_right hbase, dite_true]
      · have hpos : 0 < I := by omega
        let zg : BadChildren B I ↪ BadChildStates B I :=
          Classical.choice (badMap B I hB hpos hI hN)
        have hchild : Fintype.card (LegalState (B+1) (I-1)) ≤
            rootedCount (B+1) (I-1) := by
          apply (CountedState.legal_card_le (B+1) (I-1)).trans
          apply ih (2*(I-1)+(B+1)) (by omega) (B+1) (I-1) rfl
          · omega
          · omega
        have hbad : (∑ j : Fin I, Nat.choose (I-1) j.val * rootedCount 3 j.val *
            rootedCount B (I-1-j.val)) ≤ Fintype.card (BadChildStates B I) := by
          apply (bad_card_lower ?_ ?_).trans (Fintype.card_le_of_embedding zg)
          · intro j
            have hj := j.isLt
            exact smallLower (by omega) (by omega)
          · intro j
            have hj := j.isLt
            exact smallLower (by omega) (by omega)
        have hgood : Fintype.card (LegalState (B+1) (I-1))-
            Fintype.card (BadChildStates B I) ≤
            rootedCount (B+1) (I-1)-
              ∑ j : Fin I, Nat.choose (I-1) j.val * rootedCount 3 j.val *
                rootedCount B (I-1-j.val) := by omega
        calc
          _ ≤ Fintype.card (SplitChildren B I)+
              I*(Fintype.card (LegalState (B+1) (I-1))-
                Fintype.card (BadChildStates B I)) := hstructure
          _ ≤ (∑ k : Fin (B-2), ∑ j : Fin (I+1), Nat.choose I j.val *
              rootedCount (k.val+2) j.val * rootedCount (B-(k.val+1)) (I-j.val)) +
              I*(rootedCount (B+1) (I-1)-
                ∑ j : Fin I, Nat.choose (I-1) j.val * rootedCount 3 j.val *
                  rootedCount B (I-1-j.val)) :=
            Nat.add_le_add hsplit (Nat.mul_le_mul_left I hgood)
          _ = rootedCount B I := by
            conv_rhs => rw [rootedCount]
            simp only [dite_eq_right hbase, dite_eq_right hzero]

/-- Actual bounded completeness count.  Both structural embeddings are
the proved root-face constructions on complete face systems.  The only
arguments are the numerical range in which the independently checked
small-family witnesses supply the subtraction lower bound. -/
theorem bounded_card_upper_of_small_lower
    (smallLower : ∀ {B I : ℕ}, I ≤ 2 → B+I ≤ 11 →
      rootedCount B I ≤ Fintype.card (CountedState B I))
    {B I : ℕ} (hI : I ≤ 3) (hN : B+I ≤ 12) :
    Fintype.card (CountedState B I) ≤ rootedCount B I := by
  exact bounded_card_upper_of_maps smallLower
    (fun B I hB _ _ => ⟨⟨boundaryDelete hB,boundaryDelete_injective hB⟩⟩)
    (fun B I hB hpos _ _ => ⟨⟨badGlue hB hpos,badGlue_injective hB hpos⟩⟩)
    hI hN


end
end DiskCovering.N12.Lower.Classification
