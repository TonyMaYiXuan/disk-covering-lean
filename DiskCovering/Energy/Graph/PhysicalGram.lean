module

public import DiskCovering.Energy.Graph.IntegerGram

@[expose] public section

namespace DiskCovering.Energy.Graph.Physical

open DiskCovering.Energy.Graph.IntegerGram

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Rod (n : Nat) := Edge n × Nat
abbrev Price (n : Nat) := Fin n × Int

structure System (n : Nat) where
  rods : List (Rod n)
  prices : List (Price n)
  anchors : List (Edge n)
  shell : List (Edge n)
  anchorPrice : Nat
  shellPrice : Nat
  deriving DecidableEq, Repr

def vx {n : Nat} (i : Fin n) : Vector (n+n) := [(Fin.castAdd n i, 1)]
def vy {n : Nat} (i : Fin n) : Vector (n+n) := [(Fin.natAdd n i, 1)]

def dx {n : Nat} (e : Edge n) : Vector (n+n) :=
  [(Fin.castAdd n e.1, 1), (Fin.castAdd n e.2, -1)]

def dy {n : Nat} (e : Edge n) : Vector (n+n) :=
  [(Fin.natAdd n e.1, 1), (Fin.natAdd n e.2, -1)]

def rod {n : Nat} (r : Rod n) : Form (n+n) :=
  scale (4*(r.2 : Int)) (outer (dx r.1) (dx r.1) ++ outer (dy r.1) (dy r.1))

def diagonal {n : Nat} (r : Price n) : Form (n+n) :=
  scale (4*r.2) (outer (vx r.1) (vx r.1) ++ outer (vy r.1) (vy r.1))

def turn {n : Nat} (e : Edge n) : Form (n+n) :=
  (outer (vx e.1) (vy e.2) ++ outer (vy e.2) (vx e.1)) ++
  scale (-1) (outer (vy e.1) (vx e.2) ++ outer (vx e.2) (vy e.1))

def System.form {n : Nat} (s : System n) : Form (n+n) :=
  (s.rods.flatMap rod ++ s.prices.flatMap diagonal) ++
    (scale (-(s.anchorPrice : Int)) (s.anchors.flatMap turn) ++
     scale (s.shellPrice : Int) (s.shell.flatMap turn))

end DiskCovering.Energy.Graph.Physical
