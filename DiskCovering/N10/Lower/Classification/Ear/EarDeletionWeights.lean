module

public import DiskCovering.N10.Lower.Classification.Ear.EarDeletion
public import DiskCovering.Geometry.Radial.RadialWheelTransport

@[expose] public section

/-!
Weighted deletion and actual clockwise index transport.
The weights are arbitrary real values, so the identities apply to the
actual unequal boundary half-arcs. No equal-arc or length-budget premise is
introduced when passing from the original nine owners to the survivors.
-/

namespace DiskCovering.N10.Lower.Classification.Ear.EarDeletionWeights
open Geometry.Basic (length)

open DiskCovering.N10.Lower.Classification.Ear.EarDeletion DiskCovering.N10.Lower.Classification.OuterFaceClassification Geometry.Wheel.FiniteWheelArea
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open scoped BigOperators

theorem sum_labels (ears : Finset (Fin 9)) (f : Fin 9 → ℝ) :
    (∑ i, f (label ears i)) = ∑ j ∈ survivors ears, f j := by
  classical
  rw [← label_image_univ ears, Finset.sum_image]
  intro i hi j hj heq
  exact label_injective ears heq

theorem earIndices_image_skipped {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) :
    (earIndices ears).image (fun i => next (label ears i)) = ears := by
  change (earIndices ears).image (next ∘ label ears) = ears
  rw [← Finset.image_image, earIndices_image_label, gapStarts_image_next hsep]

theorem sum_skipped {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) (f : Fin 9 → ℝ) :
    (∑ i, if i ∈ earIndices ears then f (next (label ears i)) else 0) =
      ∑ j ∈ ears, f j := by
  classical
  calc
    _ = ∑ i ∈ earIndices ears, f (next (label ears i)) := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ j ∈ (earIndices ears).image (fun i => next (label ears i)), f j := by
      rw [Finset.sum_image]
      intro i hi j hj heq
      exact label_injective ears (next_injective heq)
    _ = _ := by rw [earIndices_image_skipped hsep]

theorem sum_survivors_add_ears (ears : Finset (Fin 9)) (f : Fin 9 → ℝ) :
    (∑ j ∈ survivors ears, f j) + (∑ j ∈ ears, f j) = ∑ j : Fin 9, f j := by
  classical
  have hd : Disjoint (survivors ears) ears := by
    apply Finset.disjoint_left.mpr
    intro j hj he
    exact (Finset.mem_sdiff.mp hj).2 he
  have hu : survivors ears ∪ ears = Finset.univ := by
    ext j
    simp only [survivors, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [← Finset.sum_union hd, hu]

def previousReversal {q : ℕ} (hq : 0 < q) (i : Fin q) : Fin q :=
  reverseIndex (nextIndex hq i)

theorem previousReversal_bijective {q : ℕ} (hq : 0 < q) :
    Function.Bijective (previousReversal hq) :=
  reverseIndex_bijective.comp (nextIndex_bijective hq)

theorem next_previousReversal {q : ℕ} (hq : 0 < q) (i : Fin q) :
    nextIndex hq (previousReversal hq i) = reverseIndex i := by
  apply Fin.ext
  change ((q - 1 - ((i.val + 1) % q)) + 1) % q = q - 1 - i.val
  have hi := i.isLt
  by_cases hnext : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt hnext]
    rw [Nat.mod_eq_of_lt (by omega : q - 1 - (i.val + 1) + 1 < q)]
    omega
  · have hlast : i.val + 1 = q := by omega
    rw [hlast, Nat.mod_self, Nat.sub_zero,
      show q - 1 + 1 = q by omega, Nat.mod_self]
    omega

theorem sum_reverse {q : ℕ} (f : Fin q → ℝ) :
    (∑ i, f (reverseIndex i)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.ofBijective (@reverseIndex q) reverseIndex_bijective) f

theorem sum_previousReversal {q : ℕ} (hq : 0 < q) (f : Fin q → ℝ) :
    (∑ i, f (previousReversal hq i)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.ofBijective (previousReversal hq) (previousReversal_bijective hq)) f

def clockwiseEars (ears : Finset (Fin 9)) (hq : 0 < (survivorOrder ears).length) :
    Finset (Fin (survivorOrder ears).length) :=
  Finset.univ.filter (fun i => previousReversal hq i ∈ earIndices ears)

theorem mem_clockwiseEars (ears : Finset (Fin 9)) (hq : 0 < (survivorOrder ears).length)
    (i : Fin (survivorOrder ears).length) :
    i ∈ clockwiseEars ears hq ↔ previousReversal hq i ∈ earIndices ears := by
  simp [clockwiseEars]

theorem clockwiseEars_image (ears : Finset (Fin 9)) (hq : 0 < (survivorOrder ears).length) :
    (clockwiseEars ears hq).image (previousReversal hq) = earIndices ears := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (mem_clockwiseEars ears hq i).1 hi
  · intro hj
    obtain ⟨i, hi⟩ := (previousReversal_bijective hq).2 j
    exact Finset.mem_image.mpr ⟨i,
      (mem_clockwiseEars ears hq i).2 (by simpa only [hi] using hj), hi⟩

theorem clockwiseEars_card {ears : Finset (Fin 9)} (hsep : NoAdjacent ears)
    (hq : 0 < (survivorOrder ears).length) : (clockwiseEars ears hq).card = ears.card := by
  have hc := congrArg Finset.card (clockwiseEars_image ears hq)
  rw [Finset.card_image_of_injective _ (previousReversal_bijective hq).1,
    earIndices_card hsep] at hc
  exact hc

theorem clockwise_arc_sum {ears : Finset (Fin 9)} (hsep : NoAdjacent ears)
    (hq : 0 < (survivorOrder ears).length) (f : Fin 9 → ℝ) :
    (∑ i, f (label ears (reverseIndex i))) +
      (∑ i, if i ∈ clockwiseEars ears hq then
        f (next (label ears (previousReversal hq i))) else 0) = ∑ j : Fin 9, f j := by
  classical
  have hown := sum_reverse (fun i => f (label ears i))
  have hgap := sum_previousReversal hq
    (fun i => if i ∈ earIndices ears then f (next (label ears i)) else 0)
  simp only [← mem_clockwiseEars] at hgap
  rw [hown, hgap, sum_labels, sum_skipped hsep, sum_survivors_add_ears]

end DiskCovering.N10.Lower.Classification.Ear.EarDeletionWeights
