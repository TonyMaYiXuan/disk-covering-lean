module

public import DiskCovering.N27.Lower.Residual.Area.Hermitian
public import DiskCovering.N27.Root.Constants

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Root (upperRadiusQ)
open Geometry.Basic (length)

open Residual.Area.Hermitian

def site (i : Nat) : Fin 80 := ⟨i % 80, Nat.mod_lt _ (by decide)⟩
def slot (i : Nat) : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
def own (i : Nat) : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
def successor (i : Fin 16) : Fin 16 := own (i.val+1)

structure Shape where
  strip : Bool
  increments : List Nat
  deriving DecidableEq, Repr

def Shape.centers (s : Shape) := s.increments.length + (if s.strip then 2 else 0)
def Shape.faces (s : Shape) := s.increments.length + (if s.strip then 1 else 0)
def Shape.support (s : Shape) (j : Nat) := own ((s.increments.take j).sum)

abbrev Rod := Fin 80 × Fin 80
def Shape.arm₀ (_ : Shape) (i : Fin 16) : Rod := (site i.val,site (16+i.val))
def Shape.arm₁ (_ : Shape) (i : Fin 16) : Rod := (site i.val,site (16+(successor i).val))
def Shape.faceRods (s : Shape) (j : Fin s.faces) : List Rod :=
  let hub := site (32+s.centers+j.val)
  [(hub,site (32+j.val)),(hub,site (32+(j.val+1)%s.centers)),
   (hub,site (16+(s.support j.val).val))]
def Shape.rods (s : Shape) : List Rod :=
  (List.finRange 16).flatMap (fun i => [s.arm₀ i,s.arm₁ i]) ++
    (List.finRange s.faces).flatMap s.faceRods

def units (s : System 80) := s.atoms.filter fun a => decide (a.i=a.j)
def cyclic (s : System 80) := s.atoms.filter fun a => decide (a.i≠a.j)
def edgeAtom (i : Fin 16) : Atom 80 :=
  if i.val=15 then ⟨site 0,site 15,0,-1000000000⟩
  else ⟨site i.val,site (successor i).val,0,1000000000⟩

def CheapRods (rods : List Rod) (s : System 80) : Prop :=
  (∀ e ∈ s.lengths, ∃ a ∈ rods, e.nodes = [(a.1,1),(a.2,-1)]) ∧
  (∀ a ∈ units s, a.i.val<16) ∧
  (cyclic s).Perm ((List.finRange 16).map edgeAtom) ∧
  ((s.lengths.map Residual.Area.Hermitian.Incidence.weight).sum : ℚ)*upperRadiusQ^2 +
    ((units s).map Residual.Area.Hermitian.Atom.re).sum < (4000000000 : ℚ)*(30323/10000)
instance (rs : List Rod) (s : System 80) : Decidable (CheapRods rs s) := by
  unfold CheapRods
  infer_instance

abbrev Cheap (p : Shape) (s : System 80) := CheapRods p.rods s

def eightValues (xs : List (Nat × System 80)) :=
  xs.filter (fun s => decide (s.1<158))

def bindValues (xs : List (Nat × System 80)) (rs : List (Nat × Shape)) : Bool :=
  decide (xs.length=rs.length) &&
  (xs.zip rs).all (fun t => decide (t.1.1=t.2.1 ∧ Cheap t.2.2 t.1.2))

end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
