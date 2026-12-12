module

public import DiskCovering.N16.Lower.Candidate.QuinticData
meta import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
meta import DiskCovering.Exact.Matrix.FiniteMatrixCertificate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticBernsteinIndex

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData

abbrev AnchorIndex := Fin 12
abbrev BlockIndex := Fin 4368
abbrev TupleIndex := Fin 5

def indexKey (row : TupleIndex → Nat) : Nat :=
  ∑ t : TupleIndex, row t * 12^t.val

def blockRank (row : TupleIndex → AnchorIndex) : Nat :=
  (∑ x ∈ Finset.range (row 0).val, Nat.choose (15 - x) 4) +
  (∑ x ∈ Finset.Ico (row 0).val (row 1).val,
    Nat.choose (14-x) 3) +
  (∑ x ∈ Finset.Ico (row 1).val (row 2).val,
    Nat.choose (13-x) 2) +
  (∑ x ∈ Finset.Ico (row 2).val (row 3).val, (12 - x)) +
  ((row 4).val - (row 3).val)

def blockIndex (row : TupleIndex → AnchorIndex) : BlockIndex :=
  Fin.ofNat 4368 (blockRank row)

def actualRow (b : BlockIndex) : TupleIndex → AnchorIndex :=
  fun k => Fin.ofNat 12 (indexAt b k)

def actualIndexRangeCheck : Bool :=
  (List.finRange 4368).all (fun b =>
    (List.finRange 5).all (fun k => decide (indexAt b k < 12)))

def actualIndexSortedCheck : Bool :=
  (List.finRange 4368).all (fun b =>
    (List.finRange 5).all (fun i =>
      (List.finRange 5).all (fun j => decide (i.val < j.val →
        indexAt b i ≤ indexAt b j))))

theorem actualIndexRangeCheck_true : actualIndexRangeCheck = true := by
  native_decide

theorem actualIndexSortedCheck_true : actualIndexSortedCheck = true := by
  native_decide

theorem actual_index_lt (b : BlockIndex) (k : TupleIndex) :
    indexAt b k < 12 := by
  have hb := (List.all_eq_true.mp actualIndexRangeCheck_true) b
    (by simp)
  have hk := (List.all_eq_true.mp hb) k (by simp)
  exact of_decide_eq_true hk

theorem actual_index_mono (b : BlockIndex) (i j : TupleIndex)
    (hij : i.val < j.val) : indexAt b i ≤ indexAt b j := by
  have hb := (List.all_eq_true.mp actualIndexSortedCheck_true) b
    (by simp)
  have hi := (List.all_eq_true.mp hb) i (by simp)
  have hj := (List.all_eq_true.mp hi) j (by simp)
  exact (of_decide_eq_true hj) hij

def indexBindingCheck : Bool :=
  allFin (fun b : BlockIndex =>
    decide (blockRank (actualRow b) = b.val))

theorem indexBindingCheck_true : indexBindingCheck = true := by
  native_decide

theorem actual_index_binding (b : BlockIndex) :
    blockIndex (actualRow b) = b := by
  have hcheck : allFin (fun b : BlockIndex =>
      blockRank (actualRow b) = b.val) = true := by
    simpa [indexBindingCheck] using indexBindingCheck_true
  have h := (allFin_eq_true_iff (P :=
    fun b : BlockIndex => blockRank (actualRow b) = b.val)).mp hcheck b
  apply Fin.ext
  simp [blockIndex, h]

end DiskCovering.N16.Lower.Candidate.QuinticBernsteinIndex
