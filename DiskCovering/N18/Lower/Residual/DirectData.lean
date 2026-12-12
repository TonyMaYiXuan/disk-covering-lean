module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N18.Lower.Residual.CheckRuntime
public import DiskCovering.N18.Lower.Residual.TreeData

@[expose] public section

/-! A single interpreter connects discrete closed-tree data to the original
`DirectRecord.check` and its soundness theorem. Every reference and finite
index is checked before constructing the corresponding mathematical object. -/
namespace DiskCovering.N18.Lower.Residual.Forest

open DiskCovering.N18.Lower.Exact.RationalBoxTree

def rat (p : RatData) : ℚ := p.1 / (p.2 : ℚ)

structure DirectDomains where
  matrices : Array (Array (Array ℚ))
  boxes : Array (Array ℚ × Array ℚ)
  sources : Array SourceData

def DomainData.materialize (d : DomainData) : DirectDomains where
  matrices := d.matrices.map (fun rows => rows.map (fun row => row.map rat))
  boxes := d.boxes.map (fun b => (b.lo.map rat, b.hi.map rat))
  sources := d.sources

def DirectDomains.matrix (d : DirectDomains) (n index : Nat) : Option (QDBM n) := do
  let rows ← d.matrices[index]?
  if rows.size = n && rows.all (fun row => row.size == n) then
    return fun i j => (rows.getD i.val #[]).getD j.val 0
  else none

def DirectDomains.box (d : DirectDomains) (n index : Nat) : Option (QBox n) := do
  let (lo, hi) ← d.boxes[index]?
  if lo.size = n && hi.size = n then
    return ⟨fun i => lo.getD i.val 0, fun i => hi.getD i.val 0⟩
  else none

def DirectDomains.source {a : Nat} (d : DirectDomains) (index : Nat) :
    Option (ContractionSources (a + 1)) := do
  let s ← d.sources[index]?
  if s.lower.size ≠ a + 1 || s.upper.size ≠ a + 1 then none else
    let bounded := fun v => if h : v < a + 1 then some (⟨v, h⟩ : Fin (a+1)) else none
    let lo ← s.lower.mapM bounded
    let hi ← s.upper.mapM bounded
    return ⟨fun i => lo.getD i.val 0, fun i => hi.getD i.val 0⟩

def TreeData.materialize {a : Nat} {Leaf : Type} (d : DirectDomains)
    (force : Nat → Option Leaf) : TreeData → Option (ClosedTree (a+1) Leaf)
  | .leaf box sources f => do
      return .leaf (← d.box (a+1) box) (← d.source sources) (← force f)
  | .split box sources axis cut left right => do
      if h : axis < a + 1 then
        return .split (← d.box (a+1) box) (← d.source sources) ⟨axis, h⟩ (rat cut)
          (← left.materialize d force) (← right.materialize d force)
      else none
  | .empty box sources axis => do
      if h : axis < a + 1 then
        return .empty (← d.box (a+1) box) (← d.source sources) ⟨axis, h⟩
      else none

def DirectData.materialize (d : DirectDomains) (force : Nat → Option RawForce)
    (r : DirectData) : Option (Nat × DirectRecord) := do
  let matrix ← d.matrix (r.anchors+1) r.matrix
  let root ← d.box (r.anchors+1) r.root
  let tree ← r.tree.materialize (a := r.anchors) d force
  return (r.index, ⟨r.anchors, ⟨r.faces⟩, matrix, root, tree⟩)

def materializeDirects (d : DirectDomains) (force : Nat → Option RawForce)
    (raw : Option (Array DirectData)) : Option (Array (Nat × DirectRecord)) := do
  let raw ← raw
  raw.mapM (DirectData.materialize d force)

abbrev directBlockCheck (rows : Option (Array (Nat × DirectRecord))) (size : Nat) : Bool :=
  DiskCovering.Exact.Certificate.IndexedBlocks.checkArrayBlock (fun row => row.2.check) size rows

abbrev CheckedDirectBlock (size : Nat) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock (fun row : Nat × DirectRecord => row.2.check) size

def checkedDirectBlock {size : Nat} (rows : Option (Array (Nat × DirectRecord)))
    (checked : directBlockCheck rows size = true) : CheckedDirectBlock size :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded rows checked

end DiskCovering.N18.Lower.Residual.Forest
