module

public import DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency

@[expose] public section

/-! The scalar sign records use the original 67-mode input.  Disjointness is
checked only on their 12 anchor bits; ordered five-tuples need no new gate. -/

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarMaskFacts

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency

def scalarMaskDisjointCheck : Bool :=
  allFin (fun p : ScalarIndex × AnchorIndex =>
    ¬ (((scalarModes p.1).positive / 2^p.2.val) % 2 = 1 ∧
      ((scalarModes p.1).negative / 2^p.2.val) % 2 = 1))

theorem scalarMaskDisjointCheck_true : scalarMaskDisjointCheck = true := by
  native_decide

theorem scalarMaskDisjointCheck_sound (hcheck : scalarMaskDisjointCheck = true)
    (m : ScalarIndex) (i : AnchorIndex) :
    ¬ (((scalarModes m).positive / 2^i.val) % 2 = 1 ∧
      ((scalarModes m).negative / 2^i.val) % 2 = 1) := by
  exact (allFin_eq_true_iff (fun p : ScalarIndex × AnchorIndex =>
    ¬ (((scalarModes p.1).positive / 2^p.2.val) % 2 = 1 ∧
      ((scalarModes p.1).negative / 2^p.2.val) % 2 = 1))).mp hcheck (m, i)

theorem scalar_masks_disjoint (m : ScalarIndex) (i : AnchorIndex) :
    ¬ (((scalarModes m).positive / 2^i.val) % 2 = 1 ∧
      ((scalarModes m).negative / 2^i.val) % 2 = 1) :=
  scalarMaskDisjointCheck_sound scalarMaskDisjointCheck_true m i

theorem positive_bit_cases (m : ScalarIndex) (i : AnchorIndex) :
    ((scalarModes m).positive / 2^i.val) % 2 = 0 ∨
      ((scalarModes m).positive / 2^i.val) % 2 = 1 := by
  have h := Nat.mod_lt ((scalarModes m).positive / 2^i.val) (by decide : 0 < 2)
  omega

theorem negative_bit_cases (m : ScalarIndex) (i : AnchorIndex) :
    ((scalarModes m).negative / 2^i.val) % 2 = 0 ∨
      ((scalarModes m).negative / 2^i.val) % 2 = 1 := by
  have h := Nat.mod_lt ((scalarModes m).negative / 2^i.val) (by decide : 0 < 2)
  omega

theorem scalarSign_pos (m : ScalarIndex) (i : AnchorIndex) :
    scalarSign m i = 1 ↔ ((scalarModes m).positive / 2^i.val) % 2 = 1 := by
  simp only [scalarSign]
  split <;> simp_all
  split <;> simp_all

theorem scalarSign_neg (m : ScalarIndex) (i : AnchorIndex) :
    scalarSign m i = -1 ↔ ((scalarModes m).negative / 2^i.val) % 2 = 1 := by
  have hd := scalar_masks_disjoint m i
  unfold scalarSign
  split <;> simp_all

theorem scalarSign_cases (m : ScalarIndex) (i : AnchorIndex) :
    scalarSign m i = -1 ∨ scalarSign m i = 0 ∨ scalarSign m i = 1 := by
  unfold scalarSign
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

end DiskCovering.N16.Lower.Candidate.QuinticScalarMaskFacts
