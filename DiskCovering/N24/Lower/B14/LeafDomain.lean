module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD
public import DiskCovering.N24.Lower.B14.LeafPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafDomain
open Geometry.Basic (length)

/-- Counts of the seven ordinary fans in increasing shell-label order. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [1,2,3].flatMap (fun i => (words n).map (i :: ·))

theorem mem_words {w : List ℕ} (bounded : ∀ c∈w,1≤c ∧ c≤3) : w∈words w.length := by
  induction w with
  | nil => simp [words]
  | cons c cs ih =>
    have h := bounded c List.mem_cons_self
    have key : c∈([1,2,3] : List ℕ) := by simp; omega
    apply List.mem_flatMap.mpr
    exact ⟨c,key,List.mem_map.mpr ⟨cs,ih (fun v hv => bounded v (List.mem_cons_of_mem _ hv)),rfl⟩⟩

def digits (root : ℕ) (w : List ℕ) (rr leaf i : ℕ) : ℕ :=
  if i=root then rr else if i=9 then leaf else if i < 8 then
    w.getD (if root < i then i-1 else i) 0 else 0

def fanCode (root : ℕ) (w : List ℕ) (rr leaf : ℕ) : ℕ :=
  Nat.ofDigits 4 (List.ofFn (fun i : Fin 10 => digits root w rr leaf i.val))

theorem fan_digit (root : ℕ) (w : List ℕ) (rr leaf : ℕ)
    (bound : ∀ i : Fin 10,digits root w rr leaf i.val<4) (j : Fin 10) :
    fanCode root w rr leaf/4^j.val%4=digits root w rr leaf j.val := by
  let ds := List.ofFn (fun i : Fin 10=>digits root w rr leaf i.val)
  have h : ∀ x∈ds,x<4 := by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact bound i
  have hj : j.val < ds.length := by simp [ds]
  change Nat.ofDigits 4 ds/4^j.val%4=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j.val (by decide) ds h,
    Nat.ofDigits_mod_eq_head!,List.drop_eq_getElem_cons hj]
  have value : ds[j.val] = digits root w rr leaf j.val := by
    simp only [ds, List.getElem_ofFn]
  change ds[j.val] % 4 = _
  rw [value, Nat.mod_eq_of_lt (bound j)]

theorem omitted_digit (r : Fin 8) (v : Fin 7→ℕ) (rr leaf : ℕ) (j : Fin 7) :
    digits r.val (List.ofFn v) rr leaf (r.succAbove j).val=v j := by
  fin_cases r <;> fin_cases j <;> simp [digits, Fin.succAbove, List.getD]

def signature (code cap : ℕ) := 16*code+cap

def allowed (root ear : ℕ) (w : List ℕ) (rr leaf cap : ℕ) : Bool :=
  decide (rr+leaf≤3 ∧ w.sum+rr+leaf+ear=14 ∧
    (if ear=0 then cap=0 else 0<cap ∧ cap≤10 ∧
      0<digits root w rr leaf (cap-1) ∧ digits root w rr leaf (cap-1)<3 ∧
      ((cap=root+1 ∨ cap=10) → rr+leaf+1≤3)))

def keys (root ear : ℕ) : List ℕ :=
  (words 7).flatMap fun w => [0,1].flatMap fun rr => [2,3].flatMap fun leaf =>
    ((List.range 11).filter (allowed root ear w rr leaf)).map
      (fun cap => signature (fanCode root w rr leaf) cap)

/-- The local constraints on the ordinary fans, the common root, and the
unique optional cut enter the enumeration independently of the price search. -/
theorem covers (root ear : ℕ) (w : List ℕ) (rr leaf cap : ℕ)
    (len : w.length=7) (bounded : ∀ c∈w,1≤c ∧ c≤3) (rsmall : rr≤1)
    (leaves : leaf=2 ∨ leaf=3) (caps : cap≤10) (admissible : allowed root ear w rr leaf cap=true) :
    signature (fanCode root w rr leaf) cap∈keys root ear := by
  have mem := mem_words bounded
  rw [len] at mem
  apply List.mem_flatMap.mpr
  refine ⟨w,mem,List.mem_flatMap.mpr ⟨rr,by simp; omega,
    List.mem_flatMap.mpr ⟨leaf,by simpa using leaves,
      List.mem_map.mpr ⟨cap,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),admissible⟩,rfl⟩⟩⟩⟩

def rowKey (p : PackedPrice) := signature p.fanCode p.capId
def sorted (xs : List ℕ) := xs.mergeSort (·≤·)

/-- The sorted equality also retains multiplicity; membership gives the
original price row at its original checked index, or one explicit residual. -/
theorem dispatch {root ear : ℕ} {t : Exact.Certificate.IndexedBlocks.Block PackedPrice} {miss : List ℕ}
    (eq : sorted (keys root ear)=sorted ((List.ofFn fun i=>rowKey (t.get i))++miss))
    {k : ℕ} (member : k∈keys root ear) : (∃ i,rowKey (t.get i)=k) ∨ k∈miss := by
  have h : k∈sorted (keys root ear) := List.mem_mergeSort.mpr member
  rw [eq] at h
  obtain p|m := List.mem_append.mp (List.mem_mergeSort.mp h)
  · exact Or.inl (List.mem_ofFn.mp p)
  · exact Or.inr m

end DiskCovering.N24.Lower.B14.LeafDomain
