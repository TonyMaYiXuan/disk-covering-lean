module

public import DiskCovering.Energy.Graph.PhysicalGram

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Area.Hermitian

open Energy.Graph.IntegerGram

structure Incidence (n : Nat) where
  id : Nat
  nodes : Energy.Graph.IntegerGram.Vector n
  weight : Nat
  deriving DecidableEq, Repr

structure Atom (n : Nat) where
  i : Fin n
  j : Fin n
  re : Int
  im : Int
  deriving DecidableEq, Repr

structure System (n : Nat) where
  lengths : List (Incidence n)
  atoms : List (Atom n)
  deriving DecidableEq, Repr

def xRow {n : Nat} (v : Energy.Graph.IntegerGram.Vector n) : Energy.Graph.IntegerGram.Vector (n+n) :=
  v.map fun e => (Fin.castAdd n e.1,e.2)

def yRow {n : Nat} (v : Energy.Graph.IntegerGram.Vector n) : Energy.Graph.IntegerGram.Vector (n+n) :=
  v.map fun e => (Fin.natAdd n e.1,e.2)

def Incidence.form {n : Nat} (e : Incidence n) : Form (n+n) :=
  scale (e.weight : Int) (outer (xRow e.nodes) (xRow e.nodes) ++ outer (yRow e.nodes) (yRow e.nodes))

def Atom.form {n : Nat} (a : Atom n) : Form (n+n) :=
  let x := Fin.castAdd n
  let y := Fin.natAdd n
  let i := a.i
  let j := a.j
  if i = j then [((x i,x i),a.re),((y i,y i),a.re)]
  else [((x i,x j),a.re),((x j,x i),a.re),((y i,y j),a.re),((y j,y i),a.re),
        ((x i,y j),-a.im),((y j,x i),-a.im),((y i,x j),a.im),((x j,y i),a.im)]

def System.form {n : Nat} (s : System n) : Form (n+n) :=
  s.lengths.flatMap Incidence.form ++ s.atoms.flatMap Atom.form

end DiskCovering.N27.Lower.Residual.Area.Hermitian
