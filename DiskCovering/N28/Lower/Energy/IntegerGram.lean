module

public import DiskCovering.Exact.Matrix.SparseAccum
public import DiskCovering.Energy.Graph.RationalGramRemainder

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.IntegerGram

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

def entry {d : Nat} (a : Array Int) (i j : Fin d) : Int :=
  a.getD (address (i,j)) 0

/-- Full-matrix specification for a symmetric diagonally dominant remainder. -/
def Conditions (d : Nat) (a : Array Int) : Prop :=
  (∀ i j : Fin d, entry a i j = entry a j i) ∧
    ∀ i : Fin d, (∑ j : Fin d, if i = j then 0 else |entry a i j|) ≤ entry a i i

def sourceIndices {d : Nat} (s : Form d) (cols : List (Vector d)) : List (Fin d) :=
  s.flatMap (fun t => [t.1.1, t.1.2]) ++ cols.flatMap (List.map Prod.fst)

/-- Mark the indices before expanding the Gram column outer products. -/
def activeIndices {d : Nat} (s : Form d) (cols : List (Vector d)) : List (Fin d) :=
  let marks := Exact.Matrix.SparseAccum.sparseFold (Array.replicate d 0)
    ((sourceIndices s cols).map (fun j => (j.val, 1)))
  (List.finRange d).filter fun i => decide (0 < marks.getD i.val 0)

def checkConditions {d : Nat} (active : List (Fin d)) (a : Array Int) : Bool :=
  active.all fun i =>
    active.all (fun j => entry a i j == entry a j i) &&
      decide ((active.map fun j => if i = j then 0 else |entry a i j|).sum ≤ entry a i i)

def check {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d)) : Bool :=
  decide (0 < scaleSq) && checkConditions (activeIndices s cols) (table (slack scaleSq s cols))

/-- Real coordinate columns of a stored complex Gram column. -/
def realColumns {n : Nat} (column : List (Fin n × Int × Int)) :
    List (Vector (n+n)) := Id.run do
  let mut realColumn := []
  let mut imaginaryColumn := []
  for (i, x, y) in column do
    if x != 0 then
      realColumn := (Fin.castAdd n i, x) :: realColumn
      imaginaryColumn := (Fin.natAdd n i, x) :: imaginaryColumn
    if y != 0 then
      realColumn := (Fin.natAdd n i, y) :: realColumn
      imaginaryColumn := (Fin.castAdd n i, -y) :: imaginaryColumn
  return [realColumn, imaginaryColumn]

end DiskCovering.N28.Lower.Energy.Area.IntegerGram
