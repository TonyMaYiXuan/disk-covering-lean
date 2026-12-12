module

public import DiskCovering.Exact.Matrix.SparseAccum
public import DiskCovering.Energy.Graph.RationalGramRemainder

@[expose] public section

namespace DiskCovering.Energy.Graph.IntegerGram

open scoped BigOperators

abbrev Entry (d : Nat) := Fin d × Int
abbrev Monomial (d : Nat) := (Fin d × Fin d) × Int
abbrev Vector (d : Nat) := List (Entry d)
abbrev Form (d : Nat) := List (Monomial d)

def scale {d : Nat} (a : Int) (s : Form d) : Form d :=
  s.map fun t => (t.1, a*t.2)

def outer {d : Nat} (a b : Vector d) : Form d :=
  a.flatMap fun u => b.map fun v => ((u.1,v.1),u.2*v.2)

def slack {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d)) : Form d :=
  scale scaleSq s ++ cols.flatMap fun v => scale (-1) (outer v v)

def address {d : Nat} (ij : Fin d × Fin d) : Nat := ij.1.val*d + ij.2.val

def table {d : Nat} (s : Form d) : Array Int :=
  Exact.Matrix.SparseAccum.sparseFold (Array.replicate (d*d) 0) (s.map fun t => (address t.1,t.2))

def conditions (d : Nat) (a : Array Int) : Bool :=
  let read := fun i j : Fin d => a.getD (address (i,j)) 0
  decide ((∀ i j, read i j = read j i) ∧
    ∀ i, (∑ j, if i = j then 0 else |read i j|) ≤ read i i)

def check {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d)) : Bool :=
  decide (0 < scaleSq) && conditions d (table (slack scaleSq s cols))

end DiskCovering.Energy.Graph.IntegerGram
