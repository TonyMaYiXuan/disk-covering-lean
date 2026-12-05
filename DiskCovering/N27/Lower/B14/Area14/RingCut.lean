module

public import DiskCovering.N27.Lower.B14.Area14.Ring

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

structure Cut where
  offset : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def Cut.apply (c : Cut) (w : List Nat) : List Nat :=
  let v := if c.reverse then w.reverse else w
  v.drop c.offset ++ v.take c.offset

def Cut.shell (c : Cut) (k i : Nat) : Nat :=
  if c.reverse then (2*k+1-c.offset-i)%k else (c.offset+i)%k

def Cut.shellEdge (c : Cut) (k i : Nat) : Nat :=
  c.shell k (if c.reverse then i+1 else i)

def Cut.frame (c : Cut) (w : List Nat) : Pullback :=
  let k := w.length
  let offset := (w.take (c.shellEdge k 0)).sum % 14
  let slots := (List.range (28+k)).map fun i =>
    if i < 14 then
      if c.reverse then (offset+13-i)%14 else (offset+i)%14
    else if i < 28 then
      if c.reverse then 14+(offset+28-i)%14 else 14+(offset+i-14)%14
    else 28+c.shell k (i-28)
  ⟨c.reverse, slots.toArray⟩

/-- For each original fan, test just the two target sectors sharing the
mapped shell vertex. No scan of a rod graph or global face list occurs. -/
def Cut.Binds (c : Cut) (w : List Nat) : Prop :=
  let f := c.frame w
  let v := c.apply w
  v.length = w.length ∧
  (∀ i ∈ List.range 14, f.label i < 14 ∧
    ∀ e ∈ anchors i, f.edge e ∈ anchors (f.label i)) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  ((cycleEdges v.length 28).map f.oriented).Perm (cycleEdges w.length 28) ∧
  ∀ i ∈ List.range v.length, ∀ a ∈ fan v i,
    ∃ j ∈ ([c.shellEdge w.length i,c.shellEdge w.length (i+1)] : List Nat),
      j < w.length ∧ ∃ b ∈ fan w j, (a.map f.label).Perm b

instance (c : Cut) (w : List Nat) : Decidable (c.Binds w) := by
  unfold Cut.Binds
  infer_instance

end DiskCovering.N27.Classification.Area14
