module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic

@[expose] public section

/-! Finite bitsets with explicit range and coverage semantics.
Masks are only a representation of subsets of the ORIGINAL `Fin count`.
Every partition gate checks the whole bounded domain. -/
namespace DiskCovering.Exact.Certificate.FiniteBitset

def mem (mask index : Nat) : Bool := mask.testBit index

def members (count mask : Nat) : Finset (Fin count) :=
  Finset.univ.filter fun i => mem mask i.val=true

@[simp] theorem mem_members {count mask : Nat} {i : Fin count} :
    i ∈ members count mask ↔ mem mask i.val=true := by
  simp only [members,Finset.mem_filter,Finset.mem_univ,true_and]

def bounded (count mask : Nat) : Bool := decide (mask < 2^count)

def checkSubset (count a b : Nat) : Bool :=
  (List.finRange count).all fun i => !mem a i.val || mem b i.val

theorem checkSubset_sound {count a b : Nat} (h : checkSubset count a b=true) :
    members count a ⊆ members count b := by
  intro i hi
  apply mem_members.mpr
  have h := List.all_eq_true.mp h i (List.mem_finRange i)
  have hi := mem_members.mp hi
  simpa only [hi,Bool.not_true,Bool.false_or] using h

theorem checkSubset_complete {count a b : Nat}
    (h : members count a ⊆ members count b) : checkSubset count a b=true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hi : mem a i.val=true
  · have hj := mem_members.mp (h (mem_members.mpr hi))
    simp only [hi,hj,Bool.not_true,Bool.false_or]
  · have hf : mem a i.val=false := Bool.eq_false_iff.mpr hi
    simp only [hf,Bool.not_false,Bool.true_or]

def union (masks : List Nat) : Nat := masks.foldr (· ||| ·) 0

theorem mem_union (masks : List Nat) (i : Nat) :
    mem (union masks) i=true ↔ ∃ m ∈ masks, mem m i=true := by
  induction masks with
  | nil => simp [union,mem]
  | cons a masks ih =>
    simp only [union,List.foldr_cons,mem,Nat.testBit_or,Bool.or_eq_true]
    change (mem a i=true ∨ mem (union masks) i=true) ↔ _
    rw [ih]
    constructor
    · rintro (ha | ⟨m,hm,hi⟩)
      · exact ⟨a,List.mem_cons_self,ha⟩
      · exact ⟨m,List.mem_cons_of_mem _ hm,hi⟩
    · rintro ⟨m,hm,hi⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl hi
      · exact Or.inr ⟨m,hm,hi⟩

instance : Std.Associative (α := Nat) (· ||| ·) := ⟨Nat.lor_assoc⟩
instance : Std.Commutative (α := Nat) (· ||| ·) := ⟨Nat.lor_comm⟩

def foldUnion {α : Type*} (s : Finset α) (f : α → Nat) : Nat :=
  s.fold (· ||| ·) 0 f

theorem testBit_fold_lor {α : Type*} (s : Finset α) (f : α → Nat) (i : Nat) :
    (s.fold (β := Nat) (· ||| ·) 0 f).testBit i = true ↔ ∃ x ∈ s, (f x).testBit i = true := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Finset.mem_insert]
    rw [ih]
    constructor
    · rintro (h | ⟨x, hx, hxi⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hxi⟩
    · rintro ⟨x, rfl | hx, hxi⟩
      · exact Or.inl hxi
      · exact Or.inr ⟨x, hx, hxi⟩

theorem mem_foldUnion {α : Type*} (s : Finset α) (f : α → Nat) (i : Nat) :
    mem (foldUnion s f) i = true ↔ ∃ x ∈ s, mem (f x) i = true :=
  testBit_fold_lor s f i

theorem members_or (count a b : Nat) :
    members count (a ||| b)=members count a ∪ members count b := by
  ext i
  simp only [mem_members,mem,Nat.testBit_or,Bool.or_eq_true,Finset.mem_union]

theorem members_and (count a b : Nat) :
    members count (a &&& b)=members count a ∩ members count b := by
  ext i
  simp only [mem_members,mem,Nat.testBit_and,Bool.and_eq_true,Finset.mem_inter]

/-- Equality of a represented parent to the union of all child pieces.
In particular a zero-width boundary or an end bit cannot be dropped. -/
def checkCover (count parent : Nat) (children : List Nat) : Bool :=
  (List.finRange count).all fun i =>
    decide (mem parent i.val = children.any (fun m => mem m i.val))

theorem checkCover_sound {count parent : Nat} {children : List Nat}
    (h : checkCover count parent children=true) (i : Fin count)
    (hi : i ∈ members count parent) :
    ∃ child ∈ children, i ∈ members count child := by
  have he : mem parent i.val=children.any (fun m => mem m i.val) :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have ht : children.any (fun m => mem m i.val)=true := he.symm.trans (mem_members.mp hi)
  obtain ⟨child,hchild,hbit⟩ := List.any_eq_true.mp ht
  exact ⟨child,hchild,mem_members.mpr hbit⟩

def checkMatches (count mask : Nat) (predicate : Fin count → Bool) : Bool :=
  (List.finRange count).all fun i => decide (mem mask i.val=predicate i)

theorem checkMatches_sound {count mask : Nat} {predicate : Fin count → Bool}
    (h : checkMatches count mask predicate=true) (i : Fin count) :
    mem mask i.val=predicate i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

def checkFull (count mask : Nat) : Bool :=
  (List.finRange count).all fun i => mem mask i.val

theorem checkFull_sound {count mask : Nat} (h : checkFull count mask=true)
    (i : Fin count) : i ∈ members count mask :=
  mem_members.mpr (List.all_eq_true.mp h i (List.mem_finRange i))

end DiskCovering.Exact.Certificate.FiniteBitset
