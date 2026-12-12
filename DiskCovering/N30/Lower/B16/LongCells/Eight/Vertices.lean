module

public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.Eight

open scoped BigOperators

abbrev Atom := Option (Fin 4×Fin 4)

def left (i : Fin 4) : Fin 8 := ![0,1,2,4] i
def right (i : Fin 4) : Fin 8 := ![3,5,6,7] i

def cut (j : ℕ) (i : Fin 8) : ℚ:=if i.val<j then -1 else 1
def mix (a b : Fin 4) (f : ℕ→ℚ) : ℚ :=
  ((4-b.val:ℚ)*f a.val+(4-a.val:ℚ)*f (8-b.val))/((4-b.val:ℚ)+(4-a.val:ℚ))
def value (h : Atom) (i : Fin 8) : ℚ :=
  match h with | none=>cut 4 i | some (a,b)=>mix a b (fun j=>cut j i)
def tangent (h : Atom) (i j : Fin 8) : ℚ :=
  if (value h i)^2=1 ∨ (value h j)^2=1 then 0 else 1-(value h i)^2

/-- At each vertex the non-endpoint entries all have the same value, so
the product of the two vertical unit components is rational. -/
theorem table : (∀ h : Atom,∀ i : Fin 8, (value h i)^2≤1) ∧
    (∀ h : Atom,∀ i j : Fin 8,0≤tangent h i j ∧
      (tangent h i j)^2=(1-(value h i)^2)*(1-(value h j)^2)) ∧
    (∀ h : Atom, 16≤(∑ i : Fin 4,∑ j : Fin 4,tangent h (left i) (right j))-
      8*∑ i : Fin 4,value h (left i)) := by
  native_decide

end DiskCovering.N30.Lower.B16.LongCells.Eight
