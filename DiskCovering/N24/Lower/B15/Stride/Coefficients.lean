module

public import DiskCovering.N24.Lower.B15.Stride.CostCoefficients
meta import DiskCovering.N24.Lower.B15.Stride.CostCoefficients

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Stride.Cells

def pointer (c : Cell) (p : Pair) := Bank.bank.2.getD (28*c.val+p.val) 0
def template (c : Cell) (p : Pair) := Bank.bank.1.getD (pointer c p/8^8) default
def classOf (c : Cell) (p : Pair) (h : ℕ) := pointer c p/8^h%8
def sampleValue (c : Cell) (p : Pair) (h : ℕ) := (template c p).knots.getD (classOf c p h) 0
def co (c : Cell) (β : List ℕ) (p : Pair) := (template c p).upper (β.map (classOf c p))

def bound (c : Cell) (p : Pair) := let t:=template c p
  decide (pointer c p/8^8<Bank.bank.1.size ∧ t.degree=degree c ∧
    ∀ h : Fin (m c),classOf c p h.val<t.knots.size ∧
      sampleValue c p h.val=vertex c h.val (ports c p).2-vertex c h.val (ports c p).1)
theorem all_bound : ∀ (c : Cell) (p : Pair),bound c p=true := by native_decide

theorem sample_eq (c : Cell) (p : Pair) (h : Fin (m c)) :
    sampleValue c p h.val=vertex c h.val (ports c p).2-vertex c h.val (ports c p).1 :=
  ((of_decide_eq_true (all_bound c p)).2.2 h).2

def allChecked (test : Template→List ℕ→Bool) := Bank.bank.1.all (templateTest test)

theorem applied {test : Template→List ℕ→Bool} (ok : allChecked test=true)
    (c : Cell) (p : Pair) (β : List ℕ) (len : β.length=degree c) (cap : ∀ i∈β,i<m c) :
    test (template c p) (sorted (β.map (classOf c p)))=true := by
  obtain ⟨id,deg,valid⟩:=of_decide_eq_true (all_bound c p)
  have good:=Array.all_eq_true.mp ok (pointer c p/8^8) id
  have same : template c p=Bank.bank.1[pointer c p/8^8] := (Array.getElem_eq_getD default).symm
  rw [←same] at good
  apply List.all_eq_true.mp good
  apply sorted_mem
  · simp [deg,len]
  · intro i h
    obtain ⟨j,jb,rfl⟩:=List.mem_map.mp h
    exact (valid ⟨j,cap j jb⟩).1

theorem co_perm (c : Cell) {u v : List ℕ} (h : u.Perm v) (p : Pair) : co c u p=co c v p := by
  simp only [co,Template.upper,rank,sorted_perm_eq (h.map (classOf c p))]

end DiskCovering.N24.Lower.B15.Stride.RadialCost
