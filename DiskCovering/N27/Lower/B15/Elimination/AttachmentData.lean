module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
meta import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! Complete local five-label enumeration for the unique B15 attachment.
Four consecutive original owner labels are the already proved common
window; the fifth label is the possible common block neighbor.  The only
OO chord is the optional original owner ear.  Exact degree two in the
attachment link forces a genuine four- or five-face star, on one interval
of the owner window with that same ear removed. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data

open Geometry.FiniteComplex.FiniteLinkOrder

def owner (start : Fin 15) (i : Fin 4) : Fin 15 := (finRotate 15)^[i.val] start
def slot (i : Fin 4) : Fin 5 := ⟨i.val,by have := i.isLt;omega⟩

def ownerEdge (ear : Option (Fin 15)) (a b : Fin 15) : Prop :=
  a≠b ∧ (finRotate 15 a=b ∨ finRotate 15 b=a ∨
    ∃ e : Fin 15,ear=some e ∧
      ((a=(finRotate 15).symm e ∧ b=finRotate 15 e) ∨
       (b=(finRotate 15).symm e ∧ a=finRotate 15 e)))

instance (ear : Option (Fin 15)) (a b : Fin 15) : Decidable (ownerEdge ear a b) := by
  unfold ownerEdge
  infer_instance

def adjacent (start : Fin 15) (ear : Option (Fin 15)) (rootEdge : Fin 4 → Bool)
    (a b : Fin 5) : Prop :=
  if ha : a.val<4 then
    if hb : b.val<4 then ownerEdge ear (owner start ⟨a.val,ha⟩) (owner start ⟨b.val,hb⟩)
      else rootEdge ⟨a.val,ha⟩=true
  else if hb : b.val<4 then rootEdge ⟨b.val,hb⟩=true else False

instance (start : Fin 15) (ear : Option (Fin 15)) (rootEdge : Fin 4 → Bool)
    (a b : Fin 5) : Decidable (adjacent start ear rootEdge a b) := by
  unfold adjacent
  split_ifs <;> infer_instance

def live (alive : Fin 5 → Bool) : Finset (Fin 5) := Finset.univ.filter (fun a => alive a=true)

def Valid (start : Fin 15) (ear : Option (Fin 15))
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) : Prop :=
  4≤(live alive).card ∧
  (∀ i : Fin 4,alive (slot i)=true → ear≠some (owner start i)) ∧
  ∀ a∈live alive,((live alive).filter (adjacent start ear rootEdge a)).card=2

instance (start : Fin 15) (ear : Option (Fin 15))
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) : Decidable (Valid start ear alive rootEdge) := by
  unfold Valid
  infer_instance

def chainSlots (alive : Fin 5 → Bool) : List (Fin 4) :=
  (List.finRange 4).filter (fun i => alive (slot i))

def boundarySlots (alive : Fin 5 → Bool) : List (Fin 5) :=
  4::(chainSlots alive).map slot

def Star (start : Fin 15) (ear : Option (Fin 15))
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) : Prop :=
  alive 4=true ∧
  ((chainSlots alive).length=3 ∨ (chainSlots alive).length=4) ∧
  (∃ lo hi : Fin 4,lo<hi ∧
    ∀ i : Fin 4,alive (slot i)=true ↔
      lo≤ i ∧ i≤hi ∧ ear≠some (owner start i)) ∧
  (∀ a b : Fin 5,a∈live alive → b∈live alive →
    (adjacent start ear rootEdge a b ↔
      s(a,b)∈(cyclePairs (boundarySlots alive)).map (fun p => s(p.1,p.2)))) ∧
  (boundarySlots alive).Nodup ∧
  ∀ a : Fin 5,a∈boundarySlots alive ↔ a∈live alive

instance (start : Fin 15) (ear : Option (Fin 15))
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) : Decidable (Star start ear alive rootEdge) := by
  unfold Star
  infer_instance

def completeCheck : Bool :=
  (Finset.univ : Finset (Fin 15)).checkAll fun start =>
    (Finset.univ : Finset (Option (Fin 15))).checkAll fun ear =>
      (Finset.univ : Finset (Fin 5 → Bool)).checkAll fun alive =>
        (Finset.univ : Finset (Fin 4 → Bool)).checkAll fun rootEdge =>
          if Valid start ear alive rootEdge then decide (Star start ear alive rootEdge)
          else true

theorem completeCheck_iff : completeCheck = true ↔
    ∀ start ear alive rootEdge, Valid start ear alive rootEdge → Star start ear alive rootEdge := by
  simp only [completeCheck, Finset.checkAll_eq_true, Finset.mem_univ, true_implies]
  constructor
  · intro h start ear alive rootEdge hv
    simpa only [ite_eq_left hv, decide_eq_true_eq] using h start ear alive rootEdge
  · intro h start ear alive rootEdge
    split
    · rename_i hv
      exact decide_eq_true (h start ear alive rootEdge hv)
    · rfl

set_option maxHeartbeats 0 in
theorem complete_checked : completeCheck=true := by native_decide

theorem complete (start : Fin 15) (ear : Option (Fin 15))
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool)
    (hv : Valid start ear alive rootEdge) : Star start ear alive rootEdge :=
  completeCheck_iff.mp complete_checked start ear alive rootEdge hv

def windowCheck : Bool := decide (∀ start a : Fin 15,
  Geometry.FiniteComplex.FiniteCyclicWindow.forward start a≤3 → ∃ i : Fin 4,owner start i=a)

theorem window_checked : windowCheck=true := by native_decide

theorem window (start a : Fin 15) (ha : Geometry.FiniteComplex.FiniteCyclicWindow.forward start a≤3) :
    ∃ i : Fin 4,owner start i=a := (of_decide_eq_true window_checked) start a ha

end DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data
