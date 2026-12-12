module

public import DiskCovering.N29.Lower.B15.K11.CensusDenseBits
public import DiskCovering.N29.Lower.B15.K11.CensusPackedBranches
public import DiskCovering.N29.Lower.Classification.CensusBitCount
meta import DiskCovering.N29.Lower.B15.K11.CensusDenseBits
meta import DiskCovering.N29.Lower.B15.K11.CensusPackedBranches
meta import DiskCovering.N29.Lower.Classification.CensusBitCount

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits
open Exact.Certificate.FiniteBitset

set_option maxRecDepth 4096
set_option maxHeartbeats 24000

attribute [local irreducible] encodedAt edgesFor poolShapes selected availableMasks
  allowedMask blockedMask neighborBook canUse selectRows adjacent debts

def decodeOptions (word : Nat) := (addressesFin 166 word).map encodedAt

private theorem available_eq (s : Complex) (filled : Nat) :
    decodeOptions (allowedMask (selected s) (blockedMask filled)) = availableMasks s filled := by
  have order : availableMasks s filled =
      ((List.finRange 166).filter (fun i => canUse s filled (encodedAt i))).map encodedAt := by
    unfold availableMasks
    rw [←poolShapeOrder,List.filter_map]
    rfl
  rw [order,decodeOptions,addressesFin_eq]
  apply congrArg (List.map encodedAt)
  apply List.filter_congr
  intro i _
  exact allowed_test s filled i

private theorem neighborBit_test (e : EdgeIndex) (i : FaceIndex) :
    (neighborBook.get e).testBit i.val = (encodedAt i).2.testBit e.val := by
  rw [neighborBit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,edgesFor,mem_members,mem]

private theorem filteredOptions (word mask : Nat) (p : FaceMask → Bool)
    (matchBit : ∀ i : FaceIndex, mask.testBit i.val = p (encodedAt i)) :
    decodeOptions (word &&& mask) = (decodeOptions word).filter p := by
  simp only [decodeOptions,addressesFin_eq,Nat.testBit_and,List.filter_map,List.filter_filter]
  apply congrArg (List.map encodedAt)
  apply List.filter_congr
  intro i _
  change (word.testBit i.val && mask.testBit i.val) =
    (p (encodedAt i) && word.testBit i.val)
  rw [matchBit,Bool.and_comm]

private theorem incident_eq (s : Complex) (filled : Nat) (e : EdgeIndex) :
    decodeOptions (allowedMask (selected s) (blockedMask filled) &&& neighborBook.get e) =
      (adjacent.get e).filter (canUse s filled) :=
  (filteredOptions _ _ _ (neighborBit_test e)).trans
    ((congrArg (fun rows => rows.filter (fun f : FaceMask => f.2.testBit e.val))
      (available_eq s filled)).trans (adjacent_available s filled e).symm)

def denseDebts (seen filled : Nat) :=
  addressesFin 69 (remainingBits (boundaryBits ||| seen) filled)

theorem denseDebts_eq (seen filled : Nat) : denseDebts seen filled = debts seen filled := by
  simp only [denseDebts,debts,addressesFin_eq,remainingBits_test,Nat.testBit_or]

def optionsByMask (available : Nat) (owed : List EdgeIndex) : List FaceMask :=
  match owed with
  | [] => decodeOptions available
  | e::rest =>
    let row := fun i => available &&& neighborBook.get i
    let first := row e
    decodeOptions (shortestBits row first (countBits first) rest)

private theorem optionsByMask_eq (available : Nat) (owed : List EdgeIndex)
    (high : ∀ j, 166 ≤ j → available.testBit j = false) :
    optionsByMask available owed = selectRows ⟨fun _ => decodeOptions available⟩
      (fun e => decodeOptions (available &&& neighborBook.get e)) owed := by
  cases owed with
  | nil => simp only [optionsByMask,selectRows,Thunk.get]
  | cons e rest =>
    let row := fun i : EdgeIndex => available &&& neighborBook.get i
    let valid := fun bits : Nat => ∀ j, 166 ≤ j → bits.testBit j = false
    have rowValid (i : EdgeIndex) : valid (row i) := by
      intro j large
      simp only [row,Nat.testBit_and,high j large,Bool.false_and]
    have exactSize (bits : Nat) (bounds : valid bits) :
        (decodeOptions bits).length = countBits bits := by
      rw [decodeOptions,List.length_map,countBits_eq_fin 166 bits bounds]
    simpa only [optionsByMask,selectRows,row,Function.comp_def] using
      shortestBits_eq row decodeOptions valid exactSize rowValid (row e) rest (rowValid e)

private theorem allowed_high (picked blocked : Nat) (j : Nat) (large : 166 ≤ j) :
    (allowedMask picked blocked).testBit j = false := by
  unfold allowedMask
  rw [remainingBits_test,Nat.testBit_two_pow_sub_one,decide_eq_false (not_lt_of_ge large)]
  rfl

def branchDense (visible filled : Nat) (forcing : List FaceMask) (picked blocked : Nat) :
    List FaceMask :=
  match forcing.head? with
  | some f => if f.2 &&& filled = 0 then [f] else []
  | none => optionsByMask (allowedMask picked blocked) (denseDebts visible filled)

theorem branchDense_eq (s : Complex) (visible filled : Nat) (forcing : List FaceMask)
    (fresh : ∀ f ∈ forcing, f.1 ∉ s) :
    branchDense visible filled forcing (selected s) (blockedMask filled) =
      branchingFast s visible filled forcing := by
  unfold branchDense branchingFast
  cases head : forcing.head? with
  | some f =>
    have newFace := fresh f (List.mem_of_head? head)
    simp [canUse,newFace]
  | none =>
    dsimp only
    rw [optionsByMask_eq _ _ (allowed_high _ _),denseDebts_eq]
    rw [available_eq]
    have exactRows : (fun e => decodeOptions
          (allowedMask (selected s) (blockedMask filled) &&& neighborBook.get e)) =
        (fun e => (adjacent.get e).filter (canUse s filled)) := by
      funext e
      exact incident_eq s filled e
    rw [exactRows]

theorem forcedFresh (s : Complex) (visible : Nat) :
    ∀ f ∈ forcedMasks s visible, f.1 ∉ s := by
  intro f hf
  have test : isForced s visible f = true := (List.mem_filter.mp hf).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp test).2

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
