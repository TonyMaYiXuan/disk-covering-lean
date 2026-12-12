module

public import DiskCovering.N24.Lower.B14.LeafEarBill
meta import DiskCovering.N24.Lower.B14.LeafEarBill

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafEarFrame
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafDomain DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafEarBill

def before (w : List ℕ) (j : ℕ) := (w.take j).sum
def shrink (mid k : ℕ) := k-(if mid≤k then 1 else 0)
def count (w : List ℕ) (mid j : ℕ) := shrink mid (before w (j+1))-shrink mid (before w j)

def regular (r : Fin 8) (w : List ℕ) (mid : ℕ) := List.ofFn (fun j : Fin 7=>count w mid (r.succAbove j).val)

def code (r : Fin 8) (w : List ℕ) (rr leaf mid : ℕ) := fanCode r.val (regular r w mid) rr leaf

def cap (r : Fin 8) (w : List ℕ) (rr leaf left mid : ℕ) :=
  specialSlot r.val (signature (code r w rr leaf mid) 0) left mid+1

def key (r : Fin 8) (w : List ℕ) (rr leaf left mid : ℕ) :=
  signature (code r w rr leaf mid) (cap r w rr leaf left mid)

def avoiding (w : List ℕ) (mid : ℕ) := (List.range 8).all (fun j=>decide (before w j≠mid))

def accepted (r : Fin 8) (w : List ℕ) (rr leaf left mid : ℕ) :=
  let sig:=key r w rr leaf left mid
  let c:=cap r w rr leaf left mid
  let v:=regular r w mid
  decide (0<c ∧ c≤10 ∧ left≤fan sig r.val ∧ fan sig 9=leaf ∧
    specialSlot r.val sig left mid+1=sig%16) &&
  v.all (fun x=>decide (1≤x ∧ x≤3)) && allowed r.val 1 v rr leaf c &&
  (List.range 8).all (fun j=>decide (widthAt r.val sig j=count w mid j ∧
    prefixAt r.val sig j=shrink mid (before w j) ∧ prefixAt r.val sig j+widthAt r.val sig j≤13))

private def checkWord (w : List ℕ) :=
  decide (w.sum≠14) || (List.range 13).all (fun k=>
    let mid:=k+1
    !avoiding w mid || (List.finRange 8).all (fun r=>[0,1].all (fun rr=>[2,3].all (fun leaf=>
      decide (count w mid r.val≠rr+leaf) || (List.range (rr+1)).all (fun left=>accepted r w rr leaf left mid)))))

set_option maxRecDepth 16000 in
private theorem checked : (words 8).all checkWord=true := by native_decide

/-- The input word is the eight uncontracted spans on the actual circle.
A physical ear is removed from the interior of exactly one span. -/
theorem read (r : Fin 8) (w : List ℕ) (rr leaf left mid : ℕ) (length : w.length=8)
    (bounded : ∀ x∈w,1≤x ∧ x≤3) (total : w.sum=14) (lo : 0<mid) (hi : mid<14)
    (guards : ∀ j : Fin 8,before w j.val≠mid) (root : count w mid r.val=rr+leaf)
    (small : rr≤1) (ls : leaf=2 ∨ leaf=3) (front : left≤rr) :
    accepted r w rr leaf left mid=true := by
  have word:=mem_words bounded
  rw [length] at word
  have h:=List.all_eq_true.mp checked w word
  simp only [checkWord,total,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at h
  have z:=List.all_eq_true.mp h (mid-1) (List.mem_range.mpr (by omega))
  have av : avoiding w mid=true := List.all_eq_true.mpr (fun j hj=>decide_eq_true (guards ⟨j,List.mem_range.mp hj⟩))
  simp only [show mid-1+1=mid by omega,av,Bool.not_true,Bool.false_or] at z
  have a:=List.all_eq_true.mp z r (List.mem_finRange _)
  have b:=List.all_eq_true.mp a rr (by simp;omega)
  have d:=List.all_eq_true.mp b leaf (by simpa using ls)
  simp only [root,not_true_eq_false,decide_false,Bool.false_or] at d
  exact List.all_eq_true.mp d left (List.mem_range.mpr (by omega))

end DiskCovering.N24.Lower.B14.LeafEarFrame
