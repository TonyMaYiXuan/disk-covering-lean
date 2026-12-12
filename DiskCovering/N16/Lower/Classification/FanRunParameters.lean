module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord
public import DiskCovering.N16.Lower.Classification.FanDomainSound

@[expose] public section

/-! Ordered boundary words give the same prefix sums used by `fanFaces`. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteDirectedCycles

def fanRunLengths {m n : ℕ} (word : Fin m → Fin n) : List ℕ :=
  (List.range n).map fun j => orderedWordPrefix word (j+1) - orderedWordPrefix word j

theorem fanRunLengths_length {m n : ℕ} (word : Fin m → Fin n) :
    (fanRunLengths word).length = n := by
  simp [fanRunLengths]

theorem fanRunLengths_take_sum {m n : ℕ} (word : Fin m → Fin n) (j : ℕ)
    (hj : j ≤ n) : ((fanRunLengths word).take j).sum = orderedWordPrefix word j := by
  rw [fanRunLengths,← List.map_take,List.take_range,min_eq_left hj,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Finset.sum_range_tsub (orderedWordPrefix_mono word), (orderedWordPrefix_ends word).1,
    Nat.sub_zero]

theorem fanRunLengths_sum {m n : ℕ} (word : Fin m → Fin n) :
    (fanRunLengths word).sum = m := by
  have h := fanRunLengths_take_sum word n le_rfl
  rw [List.take_of_length_le (by simp [fanRunLengths_length]),
    (orderedWordPrefix_ends word).2] at h
  exact h

theorem fanRunLengths_at {m n : ℕ} (word : Fin m → Fin n) (j : Fin n) :
    fanGet (fanRunLengths word) j.val =
      orderedWordPrefix word (j.val+1) - orderedWordPrefix word j.val := by
  unfold fanGet fanRunLengths
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simp)]
  simp

theorem fanRunLengths_positive {m n : ℕ} {word : Fin m → Fin n}
    (hword : Monotone word) (hsurj : Function.Surjective word) (j : Fin n) :
    1 ≤ fanGet (fanRunLengths word) j.val := by
  obtain ⟨i,hi⟩ := hsurj j
  obtain ⟨h₀,h₁⟩ := (orderedWord_at_run hword i j).mp hi
  rw [fanRunLengths_at]
  omega

end DiskCovering.N16.Lower.Classification
