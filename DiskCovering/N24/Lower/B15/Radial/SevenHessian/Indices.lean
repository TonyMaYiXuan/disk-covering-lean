module

public import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Checker
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.GetD
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenHessian
open Geometry.Basic (length)

def tuple (a b c d e : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) : Index := ![a,b,c,d,e]

def sorted (v : Index) : Index := fun i =>
  ((List.ofFn v).mergeSort (fun a b => decide (a ≤ b))).getD i.val 0

private theorem sorted_perm : ∀ v : Index, (List.ofFn v).Perm (List.ofFn (sorted v)) := by
  intro v
  let L := (List.ofFn v).mergeSort (fun a b => decide (a ≤ b))
  have hh : L.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have len : L.length=5 := hh.length_eq.trans (by simp)
  have heq : List.ofFn (sorted v)=L := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro n h₁ h₂
      rw [List.getElem_ofFn]
      change L.getD n 0 = L[n]
      exact List.getD_eq_getElem L 0 h₂
  rw [heq]
  exact hh.symm

theorem sorted_order (v : Index) :
    sorted v 0 ≤ sorted v 1 ∧ sorted v 1 ≤ sorted v 2 ∧
    sorted v 2 ≤ sorted v 3 ∧ sorted v 3 ≤ sorted v 4 := by
  let L := (List.ofFn v).mergeSort (fun a b => decide (a≤b))
  have len : L.length=5 := (List.mergeSort_perm _ _).length_eq.trans (by simp)
  have hL : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have inc (a b : Fin 5) (hab : a<b) : sorted v a ≤ sorted v b := by
    have ha : a.val<L.length := by omega
    have hb : b.val<L.length := by omega
    change L.getD a.val 0 ≤ L.getD b.val 0
    simpa [List.getD_eq_getElem?_getD,ha,hb] using (List.pairwise_iff_getElem.mp hL _ _ ha hb hab)
  exact ⟨inc 0 1 (by decide),inc 1 2 (by decide),inc 2 3 (by decide),inc 3 4 (by decide)⟩

theorem trig_sorted (v : Index) (m : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Pair) : trig (sorted v) m=trig v m := by
  have h : multiplicity (sorted v) m=multiplicity v m :=
    ((sorted_perm v).filter _).length_eq.symm
  simp only [trig,h]

theorem check_sorted (s : Corner) (v : Index) : check s (sorted v)=check s v := by
  have ht : trig (sorted v) = trig v := funext (trig_sorted v)
  simp only [check, checkCached, angular, ht]

def preparedRow (bins : Array (Array Entry)) (i : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) : Bool :=
  (List.finRange 7).all fun j => decide (i>j) || (List.finRange 7).all fun k => decide (j>k) ||
    (List.finRange 7).all fun l => decide (k>l) || (List.finRange 7).all fun m =>
      decide (l>m) || checkCached bins (tuple i j k l m)

def row (s : Corner) (i : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) : Bool :=
  preparedRow (prepare s) i

/-- Compute the prepared matrix entries once for all seven row checks. -/
def cornerCheck (s : Corner) : Bool :=
  let bins := prepare s
  (List.finRange 7).all (preparedRow bins)

def cornerBucket (s : Corner) : Fin 16 :=
  ⟨s.val / 8, by have := s.isLt; omega⟩

@[no_expose] def cornerBlockCheck (block : Fin 16) : Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 128) cornerBucket cornerCheck block

/-- Consume the exhaustive blocks without unfolding the closed matrices at the call site. -/
theorem corner_of_blocks (checked : ∀ b, cornerBlockCheck b = true) (s : Corner) :
    cornerCheck s = true := by
  have blocks (b : Fin 16) :
      Exact.Certificate.FiniteBucketCheck.check (List.finRange 128) cornerBucket cornerCheck b = true :=
    checked b
  exact Exact.Certificate.FiniteBucketCheck.item_of_blocks blocks (List.mem_finRange s)

theorem corner_rows (s : Corner) (checked : cornerCheck s = true) (i : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) :
    row s i = true := by
  unfold cornerCheck at checked
  exact List.all_eq_true.mp checked i (List.mem_finRange i)

theorem row_sound (s : Corner) (i : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) (ok : row s i=true)
    (j k l m : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port) (h₁ : i≤j) (h₂ : j≤k) (h₃ : k≤l) (h₄ : l≤m) :
    check s (tuple i j k l m)=true := by
  have hz : ∀ j : DiskCovering.N24.Lower.B15.Radial.SevenResponseData.Port, j ∈ List.finRange 7 := fun j => List.mem_finRange j
  unfold row preparedRow at ok
  have b := List.all_eq_true.mp ok j (hz j)
  simp only [decide_eq_false (not_lt_of_ge h₁),Bool.false_or] at b
  have c := List.all_eq_true.mp b k (hz k)
  simp only [decide_eq_false (not_lt_of_ge h₂),Bool.false_or] at c
  have d := List.all_eq_true.mp c l (hz l)
  simp only [decide_eq_false (not_lt_of_ge h₃),Bool.false_or] at d
  have e := List.all_eq_true.mp d m (hz m)
  simpa [not_lt_of_ge h₄,check] using e

theorem all_of_rows {s : Corner} (hs : ∀ i, row s i=true) (v : Index) : check s v=true := by
  have h := sorted_order v
  have e := row_sound s _ (hs _) _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have heq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4) = sorted v := by
    funext i
    fin_cases i <;> rfl
  rwa [heq,check_sorted] at e

end DiskCovering.N24.Lower.B15.Radial.SevenHessian

