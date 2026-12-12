module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
public import DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding
public import DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier

@[expose] public section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixSemanticBinding

open DiskCovering.N16.Root

open scoped BigOperators Matrix
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier

abbrev BlockIndex := Fin 4368
abbrev ModeIndex := Fin 2278
abbrev FreeIndex := Fin 11

/- The actual data stay opaque. Only one recursive loop equation is opened
at each induction step; no concrete mode or matrix is enumerated here. -/
attribute [local irreducible] fastCoefficient fastFrequency

def modeEntry (b : BlockIndex) (m : ModeIndex) (i j : FreeIndex) : Int :=
  fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
    fastFrequency m.val (j.val+1)

def modeContributions (b : BlockIndex) (m : ModeIndex) : List (Nat × Int) :=
  (List.range 11).flatMap (fun i =>
    (List.range 11).map (fun j =>
      (i*11+j, fastCoefficient b.val m.val *
        fastFrequency m.val (i+1) * fastFrequency m.val (j+1))))

theorem modeContributions_bound (b : BlockIndex) (m : ModeIndex) :
    ∀ x ∈ modeContributions b m, x.1 < 121 := by
  intro x hx
  simp only [modeContributions, List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨i, hi, j, hj, rfl⟩ := hx
  simp only
  omega

def addModeSpec (b : BlockIndex) (m : ModeIndex) (acc : Array Int) : Array Int :=
  foldArray (modeContributions b m) acc

theorem foldArray_append (xs ys : List (Nat × Int)) (acc : Array Int) :
    foldArray (xs ++ ys) acc = foldArray ys (foldArray xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (addContribution acc x)

theorem foldArray_size (xs : List (Nat × Int)) (acc : Array Int) :
    (foldArray xs acc).size = acc.size := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      rw [foldArray, ih]
      exact Array.size_set! _ _ _

theorem addContribution_zero (acc : Array Int) (i : Nat) :
    addContribution acc (i, 0) = acc := by
  simp only [addContribution, Int.add_zero, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds]
  split
  · rename_i hi
    simp [getElem!_pos acc i hi]
  · rfl

def rowContributions (m : Nat) (coefficient : Int) (i : Nat) (fi : Int)
    (j : Nat) : List (Nat × Int) :=
  (List.range' j (11-j)).map (fun k =>
    (i*11+k, coefficient * fi * fastFrequency m (k+1)))

theorem addModeLoopJ_eq_fold (m : Nat) (coefficient : Int) (i : Nat) (fi : Int)
    (j : Nat) (acc : Array Int) :
    addMode.loopI.loopJ m coefficient i fi j acc =
      foldArray (rowContributions m coefficient i fi j) acc := by
  generalize hn : 11-j = n
  induction n generalizing j acc with
  | zero =>
      have hj : ¬ j < 11 := by omega
      rw [addMode.loopI.loopJ, dite_eq_right hj]
      simp only [rowContributions, hn, List.range'_zero, List.map_nil, foldArray]
  | succ n ih =>
      have hj : j < 11 := by omega
      have htail : 11-(j+1) = n := by omega
      have hlen : 11-j = (11-(j+1))+1 := by omega
      rw [show rowContributions m coefficient i fi j =
          (i*11+j, coefficient * fi * fastFrequency m (j+1)) ::
            rowContributions m coefficient i fi (j+1) by
        simp only [rowContributions, hlen, List.range'_succ, List.map_cons]]
      rw [addMode.loopI.loopJ, dite_eq_left hj, foldArray]
      by_cases hz : fi = 0 ∨ fastFrequency m (j+1) = 0
      · have hd : coefficient * fi * fastFrequency m (j+1) = 0 := by
          rcases hz with h | h <;> simp only [h, mul_zero, zero_mul]
        rw [ite_eq_left hz, hd, addContribution_zero]
        exact ih (j+1) acc htail
      · rw [ite_eq_right hz]
        exact ih (j+1) _ htail

def remainingContributions (m : Nat) (coefficient : Int) (i : Nat) :
    List (Nat × Int) :=
  (List.range' i (11-i)).flatMap (fun k =>
    rowContributions m coefficient k (fastFrequency m (k+1)) 0)

theorem addModeLoopI_eq_fold (m : Nat) (coefficient : Int) (i : Nat)
    (acc : Array Int) :
    addMode.loopI m coefficient i acc =
      foldArray (remainingContributions m coefficient i) acc := by
  generalize hn : 11-i = n
  induction n generalizing i acc with
  | zero =>
      have hi : ¬ i < 11 := by omega
      rw [addMode.loopI, dite_eq_right hi]
      simp only [remainingContributions, hn, List.range'_zero,
        List.flatMap_nil, foldArray]
  | succ n ih =>
      have hi : i < 11 := by omega
      have htail : 11-(i+1) = n := by omega
      have hlen : 11-i = (11-(i+1))+1 := by omega
      rw [show remainingContributions m coefficient i =
          rowContributions m coefficient i (fastFrequency m (i+1)) 0 ++
            remainingContributions m coefficient (i+1) by
        simp only [remainingContributions, hlen, List.range'_succ,
          List.flatMap_cons]]
      rw [foldArray_append, addMode.loopI, dite_eq_left hi,
        ih (i+1) _ htail, addModeLoopJ_eq_fold]

theorem addMode_eq_spec (b : BlockIndex) (m : ModeIndex) (acc : Array Int) :
    addMode b.val m.val acc = addModeSpec b m acc := by
  rw [addMode, addModeLoopI_eq_fold]
  simp only [remainingContributions, rowContributions, Nat.sub_zero,
    addModeSpec, modeContributions, List.range_eq_range']

theorem addMode_size (b : BlockIndex) (m : ModeIndex) (acc : Array Int) :
    (addMode b.val m.val acc).size = acc.size := by
  rw [addMode_eq_spec]
  exact foldArray_size _ _

theorem addMode_entry (b : BlockIndex) (m : ModeIndex) (acc : Array Int)
    (hacc : 121 ≤ acc.size) (k : Nat) (hk : k < acc.size) :
    (addMode b.val m.val acc)[k]! =
      acc[k]! + foldSum (modeContributions b m) k := by
  rw [addMode_eq_spec]
  exact foldArray_get (modeContributions b m) acc
    (fun x hx => (modeContributions_bound b m x hx).trans_le hacc) k hk

end DiskCovering.N16.Lower.Candidate.QuinticMatrixSemanticBinding
