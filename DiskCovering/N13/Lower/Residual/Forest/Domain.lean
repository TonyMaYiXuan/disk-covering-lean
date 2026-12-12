module

public import DiskCovering.N13.Lower.Residual.Forest.Checker
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest

open DiskCovering.Exact.Certificate
open Exact.Certificate.CompactStream

deriving instance BEq, DecidableEq for IntBox

abbrev Face := Nat × Nat × Nat
abbrev GridBox (b : Nat) := Vector IntBox b
abbrev DistanceMatrix (b : Nat) := Exact.Certificate.FiniteTable.FiniteMatrix Int b b

inductive Instruction where
  | split (axis : Nat) (cut : Int) (left right : Nat)
  | force
  | localLeaf

structure Tree where
  residual : Nat
  boundary : Nat
  faces : List Face
  segments : List (Nat × Nat)
  nodes : Array Instruction

structure LeafKey where
  residual : Nat
  node : Nat
  localLeaf : Bool
  arcs : List IntBox
  edgeList : List (Nat × Nat)
  deriving BEq, DecidableEq

def Leaf.key : Leaf → LeafKey
  | .dual k i caps rods => ⟨k,i,false,caps.map CapRow.arc,rods.map fun e => (e.src,e.dst)⟩
  | .localLeaf k i rows => ⟨k,i,true,rows.map LocalRow.arc,[]⟩

def readEdge : Reader (Nat × Nat) := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  return ((a,b),c)

def readFace : Reader Face := fun c => do
  let (a,c) ← readNat c
  let ((b,d),c) ← readEdge c
  return ((a,b,d),c)

def readInstruction : Reader Instruction := fun c => do
  let (tag,c) ← readNat c
  match tag with
  | 0 =>
    let (axis,c) ← readNat c
    let (cut,c) ← readInt c
    let ((l,r),c) ← readEdge c
    return (.split axis cut l r,c)
  | 1 => return (.force,c)
  | 2 => return (.localLeaf,c)
  | _ => none

def readTree : Reader Tree := fun c => do
  let (k,c) ← readNat c
  let (b,c) ← readNat c
  let (fs,c) ← readList readFace c
  let (ss,c) ← readList readEdge c
  let (ns,c) ← readArray readInstruction c
  return (⟨k,b,fs,ss,ns⟩,c)

def Tree.rods (t : Tree) : List (Nat × Nat) :=
  let b := t.boundary
  let boundaryNodes := List.range b
  (boundaryNodes.map fun i => (i,b+i)) ++
  (boundaryNodes.map fun i => (i,b+(i+1)%b)) ++
  (t.faces.zipIdx.flatMap fun (f,i) => [f.1,f.2.1,f.2.2].map fun v => (b+13+i,b+v))

def Tree.programValid (t : Tree) : Bool := Id.run do
  let mut parents := Array.replicate t.nodes.size (0 : Nat)
  for i in [:t.nodes.size] do
    match t.nodes[i]? with
    | some (.split _ _ l r) =>
      if !(decide (i < l ∧ l < t.nodes.size ∧ i < r ∧ r < t.nodes.size ∧ l ≠ r)) then
        return false
      parents := parents.modify l (·+1)
      parents := parents.modify r (·+1)
    | _ => pure ()
  return 0 < t.nodes.size && (Array.range t.nodes.size).all fun i =>
    parents[i]! == (if i = 0 then 0 else 1)

open Exact.Certificate.FiniteTable

/-- Input angular constraints before any shortest-path or tree propagation.
Positions and right-hand sides use ticks of one 160000th of a turn. -/
def Tree.initialBound (t : Tree) (i j : Fin t.boundary) : Int :=
  let step := if i = j then 0 else
    if j.val = (i.val+1)%t.boundary then 18032 - (if j.val = 0 then 160000 else 0) else
    if i.val = (j.val+1)%t.boundary then (if i.val = 0 then 160000 else 0) else 1600000
  if (i.val,j.val) ∈ t.segments then min step (39040-(if j.val < i.val then 160000 else 0))
  else step

def Tree.Feasible (t : Tree) (x : Nat → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ i j : Fin t.boundary, x j.val - x i.val ≤ (t.initialBound i j : ℝ)

def Holds {b : Nat} (m : DistanceMatrix b) (x : Nat → ℝ) : Prop :=
  ∀ i j : Fin b, x j.val-x i.val ≤ (m.get i j : ℝ)

def through {b : Nat} (m : DistanceMatrix b) (k : Fin b) : DistanceMatrix b :=
  materialize fun i j => min (m.get i j) (m.get i k + m.get k j)

theorem through_sound {b : Nat} {m : DistanceMatrix b} {x : Nat → ℝ} (h : Holds m x)
    (k : Fin b) : Holds (through m k) x := by
  intro i j
  rw [through,materialize_get]
  have h₁ := h i j
  have h₂ := h i k
  have h₃ := h k j
  have hrel : (x j.val-x i.val) ≤ (m.get i k : ℝ)+(m.get k j : ℝ) := by linarith
  rw [Int.cast_min,Int.cast_add]
  exact le_min h₁ hrel

def Tree.closedDistances (t : Tree) : DistanceMatrix t.boundary :=
  (List.finRange t.boundary).foldl through (materialize t.initialBound)

theorem Tree.closedDistances_sound {t : Tree} {x : Nat → ℝ} (h : t.Feasible x) :
    Holds t.closedDistances x := by
  have step (ks : List (Fin t.boundary)) (d : DistanceMatrix t.boundary) (hd : Holds d x) :
      Holds (ks.foldl through d) x := by
    induction ks generalizing d with
    | nil => exact hd
    | cons k ks ih => exact ih (through d k) (through_sound hd k)
  apply step
  intro i j
  rw [materialize_get]
  exact h.2 i j

def IntBox.Contains (r : IntBox) (x : ℝ) : Prop := (r.lo : ℝ) ≤ x ∧ x ≤ (r.hi : ℝ)

def BoxContains {b : Nat} (v : GridBox b) (x : Nat → ℝ) : Prop :=
  ∀ i : Fin b, (v.get i).Contains (x i.val)

def restrictCoord {b : Nat} (m : DistanceMatrix b) (v : GridBox b) (j : Fin b)
    (curr : IntBox) (i : Fin b) : IntBox :=
  ⟨max curr.lo ((v.get i).lo - m.get j i), min curr.hi ((v.get i).hi + m.get i j)⟩

def narrow {b : Nat} (m : DistanceMatrix b) (v : GridBox b) : GridBox b :=
  Vector.ofFn fun j => (List.finRange b).foldl (restrictCoord m v j) (v.get j)

theorem narrow_sound {b : Nat} {m : DistanceMatrix b} {x : Nat → ℝ} {v : GridBox b}
    (hd : Holds m x) (hv : BoxContains v x) : BoxContains (narrow m v) x := by
  intro j
  have step (is : List (Fin b)) (r : IntBox) (hr : r.Contains (x j.val)) :
      (is.foldl (restrictCoord m v j) r).Contains (x j.val) := by
    induction is generalizing r with
    | nil => exact hr
    | cons i is ih =>
      apply ih
      have hji := hd j i
      have hij := hd i j
      have h := hv i
      change ((max _ _ : Int) : ℝ) ≤ x j.val ∧ x j.val ≤ ((min _ _ : Int) : ℝ)
      rw [Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_add]
      exact ⟨max_le hr.1 (by linarith [h.1]), le_min hr.2 (by linarith [h.2])⟩
  unfold narrow
  rw [vector_get_ofFn]
  exact step _ _ (hv j)

def cutBox {b : Nat} (box : GridBox b) (axis : Fin b) (cut : Int) (right : Bool) : GridBox b :=
  Vector.ofFn fun i =>
    if i = axis then
      if right then ⟨cut,(box.get i).hi⟩ else ⟨(box.get i).lo,cut⟩
    else box.get i

theorem cutBox_covers {b : Nat} {box : GridBox b} {x : Nat → ℝ} (h : BoxContains box x)
    (axis : Fin b) (cut : Int) :
    BoxContains (cutBox box axis cut false) x ∨ BoxContains (cutBox box axis cut true) x := by
  by_cases hc : x axis.val ≤ (cut : ℝ)
  · left
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [cutBox,vector_get_ofFn,IntBox.Contains] using And.intro (h axis).1 hc
    · simpa [cutBox,vector_get_ofFn,hi] using h i
  · right
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [cutBox,vector_get_ofFn,IntBox.Contains] using And.intro (le_of_not_ge hc) (h axis).2
    · simpa [cutBox,vector_get_ofFn,hi] using h i

def movingArcs {b : Nat} (v : GridBox b) : List IntBox :=
  (List.range (b-1)).map fun j => if h : j+1 < b then v.get ⟨j+1,h⟩ else default

def LeafKey.Covers (key : LeafKey) (x : Nat → ℝ) : Prop :=
  ∀ (j : Nat) (p : IntBox), key.arcs[j]? = some p → p.Contains (x (j+1))

theorem movingArcs_sound {b : Nat} {v : GridBox b} {x : Nat → ℝ} (h : BoxContains v x)
    {j : Nat} {p : IntBox} (hj : (movingArcs v)[j]? = some p) : p.Contains (x (j+1)) := by
  obtain ⟨hlt,he⟩ := List.getElem?_eq_some_iff.mp hj
  have hbound : j+1 < b := by
    simp [movingArcs] at hlt
    omega
  have hp : v.get ⟨j+1,hbound⟩ = p := by simpa [movingArcs,hbound] using he
  rw [← hp]
  exact h ⟨j+1,hbound⟩

def LeafKey.Belongs (k : LeafKey) (idx b : Nat) (edges : List (Nat × Nat)) : Prop :=
  k.residual = idx ∧ k.arcs.length = b-1 ∧ (k.localLeaf = false → k.edgeList = edges)

structure VisitResult {b : Nat} (m : DistanceMatrix b) (input : GridBox b)
    (idx : Nat) (edges : List (Nat × Nat)) where
  keys : List LeafKey
  covers : ∀ x, Holds m x → BoxContains input x → ∃ k ∈ keys, k.Belongs idx b edges ∧ k.Covers x

def singletonResult {b : Nat} (m : DistanceMatrix b) (input : GridBox b)
    (idx node : Nat) (isLocal : Bool) (edges : List (Nat × Nat)) : VisitResult m input idx edges where
  keys := [⟨idx,node,isLocal,movingArcs (narrow m input),if isLocal then [] else edges⟩]
  covers := by
    intro x hm hx
    refine ⟨_,List.mem_singleton_self _,?_,?_⟩
    · cases isLocal <;> simp [LeafKey.Belongs,movingArcs]
    intro j p hp
    exact movingArcs_sound (narrow_sound hm hx) hp

def joinResults {b idx : Nat} {edges : List (Nat × Nat)} (m : DistanceMatrix b) (v : GridBox b) (axis : Fin b) (cut : Int)
    (l : VisitResult m (cutBox (narrow m v) axis cut false) idx edges)
    (r : VisitResult m (cutBox (narrow m v) axis cut true) idx edges) : VisitResult m v idx edges where
  keys := r.keys ++ l.keys
  covers := by
    intro x hd hv
    rcases cutBox_covers (narrow_sound hd hv) axis cut with hl | hr
    · obtain ⟨k,hk,hx⟩ := l.covers x hd hl
      exact ⟨k,List.mem_append.mpr (Or.inr hk),hx⟩
    · obtain ⟨k,hk,hx⟩ := r.covers x hd hr
      exact ⟨k,List.mem_append.mpr (Or.inl hk),hx⟩

def Tree.visit (t : Tree) (d : DistanceMatrix t.boundary) (edges : List (Nat × Nat)) :
    Nat → Nat → (v : GridBox t.boundary) → Option (VisitResult d v t.residual edges)
  | 0, _, _ => none
  | fuel+1, i, input => do
    let node ← t.nodes[i]?
    let box := narrow d input
    guard ((List.finRange t.boundary).all fun j => decide ((box.get j).lo ≤ (box.get j).hi))
    match node with
    | .force => return singletonResult d input t.residual i false edges
    | .localLeaf =>
      guard (t.residual == 1138)
      return singletonResult d input t.residual i true edges
    | .split axis cut left right =>
      if ha : axis < t.boundary then
        let ax : Fin t.boundary := ⟨axis,ha⟩
        let p := box.get ax
        guard (decide (0 < axis ∧ p.lo < cut ∧ cut < p.hi ∧ i < left ∧ i < right ∧ left ≠ right))
        let lhs ← t.visit d edges fuel left (cutBox box ax cut false)
        let rhs ← t.visit d edges fuel right (cutBox box ax cut true)
        return joinResults d input ax cut lhs rhs
      else none

structure TreeResult (t : Tree) where
  keys : List LeafKey
  covers : ∀ x, t.Feasible x → ∃ k ∈ keys, k.Belongs t.residual t.boundary t.rods ∧ k.Covers x

def Tree.certify (t : Tree) : Option (TreeResult t) := do
  if hpos : 0 < t.boundary then
    guard (decide (9 ≤ t.boundary ∧ t.boundary ≤ 12 ∧ t.residual < 1761 ∧
      t.faces.length + t.boundary = 24))
    guard (t.segments.all fun x => decide (x.1 < t.boundary ∧ x.2 < t.boundary ∧ x.1 ≠ x.2))
    guard t.programValid
    let d := t.closedDistances
    guard ((List.finRange t.boundary).all fun i => d.get i i == 0)
    let z : Fin t.boundary := ⟨0,hpos⟩
    let init : GridBox t.boundary :=
      Vector.ofFn fun i => (⟨-d.get i z,d.get z i⟩ : IntBox)
    let record ← t.visit d t.rods t.nodes.size 0 init
    return ⟨record.keys,by
      intro x hx
      have hm := t.closedDistances_sound hx
      apply record.covers x hm
      intro i
      have hl := hm i z
      have hh := hm z i
      change x 0-x i.val ≤ (d.get i z : ℝ) at hl
      change x i.val-x 0 ≤ (d.get z i : ℝ) at hh
      rw [hx.1] at hl hh
      simp only [init,vector_get_ofFn,IntBox.Contains,Int.cast_neg]
      constructor <;> linarith⟩
  else none

def Tree.expected (t : Tree) : Option (List LeafKey) := t.certify.map TreeResult.keys

theorem Tree.expected_covers {t : Tree} {keys : List LeafKey} (ha : t.expected = some keys)
    (x : Nat → ℝ) (hx : t.Feasible x) : ∃ k ∈ keys, k.Belongs t.residual t.boundary t.rods ∧ k.Covers x := by
  cases hc : t.certify with
  | none => simp [Tree.expected,hc] at ha
  | some cert =>
    have hkeys : cert.keys = keys := by simpa [Tree.expected,hc] using ha
    rw [← hkeys]
    exact cert.covers x hx

end DiskCovering.N13.Lower.Residual.Forest
