module

public import DiskCovering.N29.Lower.B15.K11.CensusPackedModel
public import DiskCovering.N29.Lower.Classification.CensusIncidence
meta import DiskCovering.N29.Lower.B15.K11.CensusPackedModel
meta import DiskCovering.N29.Lower.Classification.CensusIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits
open Exact.Certificate.FiniteBitset

abbrev FaceIndex := Fin 166

@[noinline] def poolVector : Array FaceMask := poolShapes.toArray

def encodedAt (i : FaceIndex) : FaceMask := poolVector[i.val]?.getD (∅,0)

theorem poolShapeOrder : (List.finRange 166).map encodedAt = poolShapes := by native_decide

private theorem fromPool (f : Face) (hit : f ∈ pool) : ∃ i : FaceIndex, (encodedAt i).1 = f := by
  have probe : encoded f ∈ poolShapes := List.mem_map.mpr ⟨f,hit,rfl⟩
  rw [←poolShapeOrder] at probe
  obtain ⟨i,_,read⟩ := List.mem_map.mp probe
  exact ⟨i,congrArg Prod.fst read⟩

theorem shapeAt (i : FaceIndex) : (encodedAt i).2 = shape (encodedAt i).1 := by
  have hit : encodedAt i ∈ poolShapes := poolShapeOrder ▸ List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  obtain ⟨f,_,eq⟩ := List.mem_map.mp hit
  rw [←eq]
  rfl

theorem shape_tail (f : Face) (j : Nat) (bound : 69 ≤ j) : (shape f).testBit j = false := by
  simp only [shape, bit_pack, dite_eq_right (not_lt_of_ge bound)]

def edgesFor (i : FaceIndex) := members 69 (encodedAt i).2

theorem edgesFor_card : ∀ i : FaceIndex, (edgesFor i).card = 3 := by native_decide

@[noinline] def neighborBook : Vector Nat 69 :=
  Vector.ofFn (neighborMask edgesFor)

theorem neighborBook_get (e : EdgeIndex) :
    neighborBook.get e = neighborMask edgesFor e := by
  simp only [neighborBook, Vector.get, Vector.ofFn, Array.getElem_ofFn]
  rfl

def selected (s : Complex) : Nat :=
  pack (fun i : FaceIndex => decide ((encodedAt i).1 ∈ s))

@[noinline] def maskBook : Array Nat :=
  (List.finRange 166).foldl (fun table i =>
    table.setIfInBounds (mask (encodedAt i).1) (2^i.val)) (Array.replicate 16384 0)

def markFace (f : Face) := maskBook[mask f]?.getD 0

private theorem markFace_at : ∀ i : FaceIndex, markFace (encodedAt i).1 = 2^i.val := by native_decide

private theorem encodedAt_distinct : ∀ i j : FaceIndex, (encodedAt i).1 = (encodedAt j).1 → i = j := by
  native_decide

theorem selected_insert (s : Complex) {f : Face} (hit : f ∈ pool) :
    selected s ||| markFace f = selected (insert f s) := by
  obtain ⟨i,read⟩ := fromPool f hit
  subst f
  rw [markFace_at]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [selected, Nat.testBit_or, Nat.testBit_two_pow, bit_pack]
  by_cases bound : j < 166
  · simp only [dite_eq_left bound, Finset.mem_insert]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    have agrees : (encodedAt ⟨j,bound⟩).1 = (encodedAt i).1 ↔ i.val = j := by
      exact ⟨fun h => congrArg Fin.val (encodedAt_distinct _ _ h).symm,
        fun eq => congrArg (fun u : FaceIndex => (encodedAt u).1) (Fin.ext eq.symm)⟩
    rw [agrees, or_comm]
  · simp only [dite_eq_right bound, Bool.false_or]
    exact decide_eq_false (by omega : i.val ≠ j)


end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
