module

public import DiskCovering.N27.Lower.B14.Area.Geometry

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

structure Pullback where
  reverse : Bool
  image : Array Nat
  deriving DecidableEq, Repr

def Pullback.label (f : Pullback) (i : Nat) : Nat := f.image[i]?.getD 0

def Pullback.edge (f : Pullback) (e : Nat × Nat) : Nat × Nat :=
  (f.label e.1, f.label e.2)

def Pullback.oriented (f : Pullback) (e : Nat × Nat) : Nat × Nat :=
  if f.reverse then (f.edge e).swap else f.edge e

/-- All rods are checked in their printed physical order. Each
polygon also carries its full directed edge multiset. -/
def Pullback.Binds (f : Pullback) (strip : Bool) (source target : List Nat) : Prop :=
  (∀ i ∈ List.range 14, f.label i < 14) ∧
  (∀ e ∈ rods strip source, e.1 < f.image.size ∧ e.2 < f.image.size ∧
    f.edge e ∈ rods false target) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  (strip = true ∨ (source.length = target.length ∧
    ((cycleEdges source.length 28).map f.oriented).Perm (cycleEdges target.length 28)))

instance (f : Pullback) (strip : Bool) (s t : List Nat) : Decidable (f.Binds strip s t) := by
  unfold Pullback.Binds
  infer_instance

structure AreaMap where
  key : Fin 1463
  strip : Bool
  source : List Nat
  target : List Nat
  frame : Pullback
  deriving DecidableEq, Repr

end DiskCovering.N27.Classification.Area14
