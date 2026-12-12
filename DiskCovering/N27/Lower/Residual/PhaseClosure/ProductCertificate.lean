module

public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds

@[expose] public section

/-! The one finite product rule used by all four phase parents.
Every terminal is either an already interpreted original source/path,
or a necessary geometric obstruction.  The complete unfiltered factors
are preserved; a selected option is never deleted on geometric intuition.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Classification
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds

abbrev Faces := Finset (Finset (Fin 27))

structure Domain extends DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.Domain where
  baseFaces : Faces
  optionFaces : (j : Fin arity.size) → Fin (arity[j.val]) → Faces

abbrev Choice (d : Domain) := DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.Choice d.toDomain

def fullFaces (d : Domain) (q : Choice d) : Faces :=
  d.baseFaces ∪ (Finset.univ : Finset (Fin d.arity.size)).biUnion fun j => d.optionFaces j (q j)

def possibleFaces (d : Domain) (selections : Array Nat) : Faces :=
  d.baseFaces ∪ (Finset.univ : Finset (Fin d.arity.size)).biUnion fun j =>
    ((selected d.toDomain selections j).toFinset).biUnion fun i => d.optionFaces j i

theorem fullFaces_subset {d : Domain} {node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node} {q : Choice d}
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q)) :
    fullFaces d q ⊆ possibleFaces d node.selections := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · exact Finset.mem_union_left _ hf
  · obtain ⟨j, _, hf⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨q j, List.mem_toFinset.mpr (selected_choice hq j), hf⟩⟩)

def neighbors (mask : Nat) (a : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter fun b => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask a b=true

def degree (mask : Nat) (a : Fin 27) : Nat := (neighbors mask a).card

theorem degree_mono {left right : Nat}
    (h : ∀ a b, DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge left a b=true → DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge right a b=true)
    (a : Fin 27) : degree left a ≤ degree right a := by
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a b (Finset.mem_filter.mp hb).2⟩

/-- These four conditions are proved from the original actual physical
network.  They are not assumptions of any final parent theorem. -/
structure Admissible (B mask : Nat) (faces : Faces) : Prop where
  short_owner : ∀ a b : Fin B,
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label a.val) (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label b.val)=true →
      Classification.ShortPaths.cyclicSpan a b ≤ B-13
  clique_face : ∀ a b c : Fin 27,
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask a b=true → DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask a c=true →
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask b c=true → {a,b,c} ∈ faces
  degree_four : ∀ a : Fin 27, B ≤ a.val → 4 ≤ degree mask a
  no_four_four : ∀ a b : Fin 27, B ≤ a.val → B ≤ b.val →
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask a b=true → degree mask a=4 → degree mask b=4 → False

inductive Leaf (B : Nat) where
  | source (key : Nat)
  | longOwner (a b : Fin B)
  | missingFace (a b c : Fin 27)
  | smallDegree (a : Fin 27)
  | fourFour (a b : Fin 27)
  deriving DecidableEq, Repr

/-- Whole integer inclusion replaces 729 repeated bit tests.  Its proof
uses the very same unordered-edge convention as every source table. -/
def subsetBits (a b : Nat) : Bool := decide (a &&& b=a)

theorem subsetBits_edge {a b : Nat} (h : subsetBits a b=true)
    (u v : Fin 27) (he : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge a u v=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge b u v=true := by
  have hh : a &&& b=a := of_decide_eq_true h
  have hx := congrArg (fun m : Nat => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge m u v) hh
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_and,he] at hx
  simpa only [Bool.true_and] using hx

def leafCheckBounds {B : Nat} (exits : Array Nat)
    (low high : Unit → Nat) (possible : Unit → Faces) (leaf : Leaf B) : Bool :=
  match leaf with
  | .source key => if h : key < exits.size then subsetBits (exits[key]'h) (low ()) else false
  | .longOwner a b => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (low ()) (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label a.val)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label b.val) && decide (B-13 < Classification.ShortPaths.cyclicSpan a b)
  | .missingFace a b c => ((DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (low ()) a b && DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (low ()) a c) &&
      DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (low ()) b c) && decide ({a,b,c} ∉ possible ())
  | .smallDegree a => decide (B ≤ a.val ∧ degree (high ()) a < 4)
  | .fourFour a b => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (low ()) a b &&
      decide (B ≤ a.val ∧ B ≤ b.val ∧ degree (high ()) a=4 ∧ degree (high ()) b=4)

def leafCheck {B : Nat} (exits : Array Nat) (d : Domain)
    (selections : Array Nat) (leaf : Leaf B) : Bool :=
  leafCheckBounds exits (fun _ => lower d.toDomain selections)
    (fun _ => upper d.toDomain selections) (fun _ => possibleFaces d selections) leaf

/-- A checked terminal closes the same complete choice that entered the
DAG. Source and path exits retain the caller's physical relabeling. -/
theorem leaf_sound {n : Nat} (exits : Array Nat) (d : Domain)
    (node : DiskCovering.N27.Lower.Exact.ProductDispatch.Node) (q : Choice d)
    (hq : DiskCovering.N27.Lower.Exact.ProductDispatch.Allowed d.arity node (choiceValues q))
    (leaf : Leaf (n+1)) (hc : leafCheck exits d node.selections leaf=true)
    (he : ∀ i : Fin exits.size, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) exits[i.val]))
    (ha : Admissible (n+1) (full d.toDomain q) (fullFaces d q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target
      (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) (full d.toDomain q)) := by
  intro R C hcount l actual outer reverse mapping realization
  cases leaf with
  | source key =>
      change (if h : key < exits.size then
        subsetBits (exits[key]'h) (lower d.toDomain node.selections) else false) = true at hc
      by_cases hk : key < exits.size
      · simp only [dite_eq_left hk] at hc
        refine DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.mono ?_ (he ⟨key,hk⟩) C hcount actual outer reverse
          mapping realization
        refine ⟨rfl,?_⟩
        intro a b hab
        exact lower_edge hq a b (subsetBits_edge hc a b hab)
      · simp [hk] at hc
  | longOwner a b =>
      have h := Bool.and_eq_true_iff.mp hc
      have hl := ha.short_owner a b (lower_edge hq _ _ h.1)
      exact (Nat.not_lt_of_ge hl) (of_decide_eq_true h.2)
  | missingFace a b c =>
      have h := Bool.and_eq_true_iff.mp hc
      have hab := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1
      have hbc := (Bool.and_eq_true_iff.mp h.1).2
      have hm := ha.clique_face a b c (lower_edge hq _ _ hab.1)
        (lower_edge hq _ _ hab.2) (lower_edge hq _ _ hbc)
      exact (of_decide_eq_true h.2) (fullFaces_subset hq hm)
  | smallDegree a =>
      have h : n+1 ≤ a.val ∧ degree (upper d.toDomain node.selections) a<4 :=
        of_decide_eq_true hc
      have hu := degree_mono (upper_edge hq) a
      have hd := ha.degree_four a h.1
      omega
  | fourFour a b =>
      have h := Bool.and_eq_true_iff.mp hc
      have hv : n+1 ≤ a.val ∧ n+1 ≤ b.val ∧
          degree (upper d.toDomain node.selections) a=4 ∧
          degree (upper d.toDomain node.selections) b=4 := of_decide_eq_true h.2
      have hla := ha.degree_four a hv.1
      have hlb := ha.degree_four b hv.2.1
      have hua := degree_mono (upper_edge hq) a
      have hub := degree_mono (upper_edge hq) b
      exact ha.no_four_four a b hv.1 hv.2.1 (lower_edge hq _ _ h.1)
        (by omega) (by omega)

def checkedLeaf {B : Nat} (exits : Array Nat) (d : Domain) (leaves : Array (Leaf B))
    (selections : Array Nat) (key : Nat) : Bool :=
  if h : key < leaves.size then leafCheck exits d selections (leaves[key]'h) else false

theorem closed {n : Nat} (exits : Array Nat) (d : Domain)
    (leaves : Array (Leaf (n+1))) (nodes : Array DiskCovering.N27.Lower.Exact.ProductDispatch.Node) (root : Nat)
    (hc : DiskCovering.N27.Lower.Exact.ProductDispatch.check d.arity (checkedLeaf exits d leaves) nodes=true)
    (hr : DiskCovering.N27.Lower.Exact.ProductDispatch.checkRoot d.arity nodes root=true)
    (he : ∀ i : Fin exits.size, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) exits[i.val]))
    (q : Choice d) (ha : Admissible (n+1) (full d.toDomain q) (fullFaces d q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target
      (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) (full d.toDomain q)) := by
  intro R C hcount l actual outer reverse mapping realization
  obtain ⟨i,e,hi,hia,hcheck,hallowed⟩ := DiskCovering.N27.Lower.Exact.ProductDispatch.complete d.arity
    (checkedLeaf exits d leaves) nodes hc root hr (choiceValues q) (fun j => (q j).isLt)
  unfold checkedLeaf at hcheck
  split at hcheck
  next hl =>
    exact leaf_sound exits d (DiskCovering.N27.Lower.Exact.ProductDispatch.node nodes i) q hallowed
      (leaves[e]'hl) hcheck he ha C hcount actual outer reverse mapping realization
  next hl => simp at hcheck



end DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate
