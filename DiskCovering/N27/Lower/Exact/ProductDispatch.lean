module

public import DiskCovering.Exact.Certificate.FiniteBitset

@[expose] public section

/-! A complete finite Cartesian-product dispatcher, shared by all parents.

A node stores a subset of every factor. A branch changes one factor;
its children cover every selected option of that factor. Children have
smaller indices, so arbitrary sharing forms a finite DAG with a kernel
induction proof. A leaf is accepted only by the caller's pure leaf check.

The theorem produces an actual checked leaf containing the SAME complete
choice. It never replaces coverage of a Cartesian product by counts,
samples, hashes, or a postulated selector on the full product.
-/
namespace DiskCovering.Exact.ProductDispatch

inductive Action where
  | leaf (key : Nat)
  | split (factor : Nat) (children : List Nat)
  deriving DecidableEq, Repr

structure Node where
  selections : Array Nat
  action : Action
  deriving DecidableEq, Repr

def emptyNode : Node := ⟨#[],.leaf 0⟩
def node (nodes : Array Node) (i : Nat) : Node := nodes[i]?.getD emptyNode
def mask (q : Node) (j : Nat) : Nat := q.selections[j]?.getD 0

abbrev Choice (arity : Array Nat) := Fin arity.size → Nat

def Allowed (arity : Array Nat) (q : Node) (choice : Choice arity) : Prop :=
  ∀ j, choice j < arity[j.val] ∧ (mask q j.val).testBit (choice j)=true

def Node.Valid (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) : Prop :=
  match q.action with
  | .leaf e => leaf q.selections e=true
  | .split factor children =>
      factor < arity.size ∧
      (∀ c ∈ children, c < i ∧
        ∀ j : Fin arity.size, j.val ≠ factor →
          mask (node nodes c) j.val=mask q j.val) ∧
      (∀ v : Fin (arity[factor]?.getD 0),
        (mask q factor).testBit v.val=true →
          ∃ c ∈ children, (mask (node nodes c) factor).testBit v.val=true)

instance (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) :
    Decidable (q.Valid arity leaf nodes i) := by
  unfold Node.Valid
  split <;> infer_instance

def check (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) : Bool :=
  (List.finRange nodes.size).all fun i =>
    decide ((node nodes i.val).Valid arity leaf nodes i.val)

theorem node_valid (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (h : check arity leaf nodes=true)
    (i : Nat) (hi : i < nodes.size) :
    (node nodes i).Valid arity leaf nodes i := by
  exact of_decide_eq_true
    (List.all_eq_true.mp h ⟨i,hi⟩ (List.mem_finRange ⟨i,hi⟩))

theorem descend (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (checked : check arity leaf nodes=true)
    (choice : Choice arity) (root : Nat) (hroot : root<nodes.size)
    (hchoice : Allowed arity (node nodes root) choice) :
    ∃ i e, i<nodes.size ∧ (node nodes i).action=.leaf e ∧
      leaf (node nodes i).selections e=true ∧
      Allowed arity (node nodes i) choice := by
  have visit : ∀ i : Nat, i<nodes.size → Allowed arity (node nodes i) choice →
      ∃ j e, j<nodes.size ∧ (node nodes j).action=.leaf e ∧
        leaf (node nodes j).selections e=true ∧ Allowed arity (node nodes j) choice := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hc
      have hv := node_valid arity leaf nodes checked i hi
      cases ha : (node nodes i).action with
      | leaf e =>
          exact ⟨i,e,hi,ha,by simpa only [Node.Valid,ha] using hv,hc⟩
      | split factor children =>
          have hb : factor < arity.size ∧
              (∀ c ∈ children, c < i ∧ ∀ j : Fin arity.size, j.val ≠ factor →
                mask (node nodes c) j.val=mask (node nodes i) j.val) ∧
              (∀ v : Fin (arity[factor]?.getD 0),
                (mask (node nodes i) factor).testBit v.val=true →
                  ∃ c ∈ children, (mask (node nodes c) factor).testBit v.val=true) := by
            simpa only [Node.Valid,ha] using hv
          let f : Fin arity.size := ⟨factor,hb.1⟩
          have hvf : choice f < arity[factor]?.getD 0 := by
            simpa only [Array.getElem?_eq_getElem hb.1,Option.getD_some,f] using (hc f).1
          obtain ⟨c,hcchildren,hbit⟩ := hb.2.2 ⟨choice f,hvf⟩ (hc f).2
          have hci := (hb.2.1 c hcchildren).1
          apply ih c hci (lt_trans hci hi)
          intro j
          refine ⟨(hc j).1,?_⟩
          by_cases hj : j.val=factor
          · have hjf : j=f := Fin.ext hj
            subst j
            exact hbit
          · rw [(hb.2.1 c hcchildren).2 j hj]
            exact (hc j).2
  exact visit root hroot hchoice

def checkRoot (arity : Array Nat) (nodes : Array Node) (root : Nat) : Bool :=
  decide (root<nodes.size ∧ ∀ j : Fin arity.size, ∀ v : Fin (arity[j.val]),
    (mask (node nodes root) j.val).testBit v.val=true)

theorem complete (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (checked : check arity leaf nodes=true)
    (root : Nat) (hr : checkRoot arity nodes root=true)
    (choice : Choice arity) (hchoice : ∀ j, choice j < arity[j.val]) :
    ∃ i e, i<nodes.size ∧ (node nodes i).action=.leaf e ∧
      leaf (node nodes i).selections e=true ∧
      Allowed arity (node nodes i) choice := by
  have h := of_decide_eq_true hr
  exact descend arity leaf nodes checked choice root h.1
    (fun j => ⟨hchoice j,h.2 j ⟨choice j,hchoice j⟩⟩)

/-- Whole-mask branch coverage is evaluated once per node. It proves the
same bounded-option proposition as Node.Valid without scanning the entire
core catalogue at every split. Extra high bits cannot weaken the check. -/
def fastNodeCheck (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) : Bool :=
  match q.action with
  | .leaf e => leaf q.selections e
  | .split factor children =>
      decide (factor<arity.size ∧ ∀ c ∈ children, c< i ∧
        ∀ j : Fin arity.size, j.val≠factor →
          mask (node nodes c) j.val=mask q j.val) &&
      decide (mask q factor &&& FiniteBitset.union
        (children.map fun c => mask (node nodes c) factor) = mask q factor)

theorem fastNodeCheck_sound (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node)
    (hc : fastNodeCheck arity leaf nodes i q=true) : q.Valid arity leaf nodes i := by
  cases ha : q.action with
  | leaf e => simpa only [Node.Valid,fastNodeCheck,ha] using hc
  | split factor children =>
      have hh : (decide (factor<arity.size ∧ ∀ c ∈ children, c< i ∧
          ∀ j : Fin arity.size, j.val≠factor →
            mask (node nodes c) j.val=mask q j.val) &&
        decide (mask q factor &&& FiniteBitset.union
          (children.map fun c => mask (node nodes c) factor)=mask q factor))=true := by
        simpa only [fastNodeCheck,ha] using hc
      have h := Bool.and_eq_true_iff.mp hh
      have hs := of_decide_eq_true h.1
      have he := of_decide_eq_true h.2
      rw [Node.Valid,ha]
      refine ⟨hs.1,hs.2,?_⟩
      intro v hv
      have hb := congrArg (fun m : Nat => m.testBit v.val) he
      rw [Nat.testBit_and,hv] at hb
      have hu : FiniteBitset.mem (FiniteBitset.union
          (children.map fun c => mask (node nodes c) factor)) v.val=true := by
        simpa only [Bool.true_and,FiniteBitset.mem] using hb
      obtain ⟨m,hm,hmv⟩ := (FiniteBitset.mem_union _ v.val).mp hu
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
      exact ⟨c,hc,hmv⟩

def fastCheck (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) : Bool :=
  (List.finRange nodes.size).all fun i => fastNodeCheck arity leaf nodes i.val (node nodes i.val)

theorem fastCheck_sound (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (hc : fastCheck arity leaf nodes=true) :
    check arity leaf nodes=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact decide_eq_true (fastNodeCheck_sound arity leaf nodes i.val (node nodes i.val)
    (List.all_eq_true.mp hc i hi))





end DiskCovering.Exact.ProductDispatch
