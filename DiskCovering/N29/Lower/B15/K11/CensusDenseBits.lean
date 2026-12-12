module

public import DiskCovering.N29.Lower.B15.K11.CensusIncidence
public import DiskCovering.N29.Lower.B15.K11.CensusPackedModel
meta import DiskCovering.N29.Lower.B15.K11.CensusIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits
open Exact.Certificate.FiniteBitset

set_option maxRecDepth 4096
set_option maxHeartbeats 70000

attribute [local irreducible] encodedAt edgesFor poolShapes selected

def blockedMask (filled : Nat) :=
  pack (fun i : FaceIndex => decide (∃ e ∈ edgesFor i, filled.testBit e.val = true))

def addBlockedList (blocked : Nat) (newEdges : List EdgeIndex) : Nat :=
  newEdges.foldl (fun b e => b ||| neighborBook.get e) blocked

def addBlocked (blocked edges : Nat) :=
  addBlockedList blocked (addressesFin 69 edges)

theorem neighborBit (e : EdgeIndex) (i : FaceIndex) :
    (neighborBook.get e).testBit i.val = decide (e ∈ edgesFor i) := by
  rw [neighborBook_get, neighborMask, bit_pack_fin]

private theorem blockedList_bit (blocked : Nat) (newEdges : List EdgeIndex) (i : FaceIndex) :
    (addBlockedList blocked newEdges).testBit i.val = true ↔
      blocked.testBit i.val = true ∨ ∃ e ∈ newEdges, e ∈ edgesFor i := by
  induction newEdges generalizing blocked with
  | nil => simp [addBlockedList]
  | cons e rest ih =>
    rw [addBlockedList, List.foldl_cons, ←addBlockedList, ih]
    simp only [Nat.testBit_or, neighborBit, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hit | near) | ⟨f,hf,member⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨e,Or.inl rfl,near⟩
      · exact Or.inr ⟨f,Or.inr hf,member⟩
    · rintro (hit | ⟨f,same | member,near⟩)
      · exact Or.inl (Or.inl hit)
      · exact Or.inl (Or.inr (same ▸ near))
      · exact Or.inr ⟨f,member,near⟩

theorem addBlocked_eq (filled marks : Nat) :
    addBlocked (blockedMask filled) marks = blockedMask (filled ||| marks) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases bound : j < 166
  · let i : FaceIndex := ⟨j,bound⟩
    change (addBlocked (blockedMask filled) marks).testBit i.val =
      (blockedMask (filled ||| marks)).testBit i.val
    apply Bool.eq_iff_iff.mpr
    simp only [addBlocked, blockedList_bit, blockedMask, bit_pack_fin, decide_eq_true_eq,
      mem_addressesFin, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro (⟨e, has, used⟩ | ⟨e, used, has⟩)
      · exact ⟨e,has,Or.inl used⟩
      · exact ⟨e,has,Or.inr used⟩
    · rintro ⟨e,has,used | used⟩
      · exact Or.inl ⟨e,has,used⟩
      · exact Or.inr ⟨e,used,has⟩
  · have zero (v : Nat) : (blockedMask v).testBit j = false := by
      simp only [blockedMask,bit_pack,dite_eq_right bound]
    rw [zero]
    unfold addBlocked
    generalize eq : addressesFin 69 marks = todo
    have knownEmpty : (blockedMask filled).testBit j = false := zero filled
    generalize eqBase : blockedMask filled = start at knownEmpty ⊢
    clear eq eqBase
    induction todo generalizing start with
    | nil => exact knownEmpty
    | cons e more ih =>
      rw [addBlockedList, List.foldl_cons, ←addBlockedList]
      apply ih
      rw [Nat.testBit_or, knownEmpty, neighborBook_get, neighborMask, bit_pack,
        dite_eq_right bound, Bool.false_or]

def remainingBits (all blocked : Nat) := all ^^^ (all &&& blocked)

theorem remainingBits_test (all blocked j : Nat) :
    (remainingBits all blocked).testBit j = (all.testBit j && !blocked.testBit j) := by
  unfold remainingBits
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases all.testBit j <;> cases blocked.testBit j <;> rfl

def allowedMask (picked blocked : Nat) :=
  remainingBits (2^166-1) (picked ||| blocked)

private theorem blocked_iff (filled : Nat) (i : FaceIndex) :
    ((encodedAt i).2 &&& filled ≠ 0) ↔ ∃ e ∈ edgesFor i, filled.testBit e.val = true := by
  constructor
  · intro nonzero
    let word := (encodedAt i).2 &&& filled
    have hit : word.testBit word.log2 = true := Nat.testBit_log2 nonzero
    rw [show word = (encodedAt i).2 &&& filled from rfl, Nat.testBit_and, Bool.and_eq_true] at hit
    have below : word.log2 < 69 := by
      by_contra! beyond
      have same := congrArg (fun bits : Nat => bits.testBit word.log2) (shapeAt i)
      have on : (shape (encodedAt i).1).testBit word.log2 = true := same.symm.trans hit.1
      rw [shape_tail _ _ beyond] at on
      contradiction
    refine ⟨⟨word.log2,below⟩,?_,hit.2⟩
    unfold edgesFor
    exact mem_members.mpr hit.1
  · rintro ⟨e, near, on⟩ zero
    have hit := congrArg (fun v : Nat => v.testBit e.val) zero
    unfold edgesFor at near
    have belongs : (encodedAt i).2.testBit e.val = true := mem_members.mp near
    simp only [Nat.testBit_and, belongs, on, Bool.true_and, Nat.zero_testBit,
      Bool.true_eq_false] at hit

theorem allowed_test (s : Complex) (filled : Nat) (i : FaceIndex) :
    (allowedMask (selected s) (blockedMask filled)).testBit i.val = canUse s filled (encodedAt i) := by
  unfold allowedMask canUse
  have block : decide (∃ e ∈ edgesFor i, filled.testBit e.val = true) =
      decide ((encodedAt i).2 &&& filled ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (blocked_iff filled i).symm
  simp only [remainingBits_test, Nat.testBit_two_pow_sub_one, i.isLt, decide_true, Bool.true_and,
    Nat.testBit_or, selected, blockedMask, bit_pack_fin, block]
  by_cases avail : (encodedAt i).2 &&& filled = 0 <;>
    by_cases picked : (encodedAt i).1 ∈ s <;> simp [avail,picked]


end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
