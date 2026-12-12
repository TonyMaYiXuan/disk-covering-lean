module

public import DiskCovering.N11.Lower.Exact.DualNormClosure
public import DiskCovering.N11.Lower.Exact.QuadraticContact
public import DiskCovering.N11.Root.ImportAdapter
public import DiskCovering.N11.Lower.Candidate.Geometry

@[expose] public section

/-!
Fixed algebraic first-order target for N11.  This chart is the literal
reflection recipe of Root.ImportAdapter, evaluated in the dual-number ring.
It creates no new root and imports no large historical KKT data.

Scalar and first-order closure are the two outputs.  The short
commutative-ring contact identities and these closures give ContactJetGoal.
RootJetBinding11 supplies the scalar binding and conditional contact proofs.
The Prop names are explicit interfaces, never assumed theorems or axioms.
-/

namespace DiskCovering.N11.Root.RootJet11
open Geometry.Basic (vsmul vsub)

open Lower.Exact.DualNormClosure
noncomputable section

abbrev JPoint := Jet × Jet

abbrev sub := Lower.Exact.QuadraticContact.sub (K := Jet)
abbrev scale := Lower.Exact.QuadraticContact.scale (K := Jet)
abbrev mirror := Lower.Exact.QuadraticContact.mirror (K := Jet)
abbrev dot := Lower.Exact.QuadraticContact.dot (K := Jet)
abbrev sqNorm := Lower.Exact.QuadraticContact.sqNorm (K := Jet)
abbrev sqDist := Lower.Exact.QuadraticContact.sqDist (K := Jet)

def value (p : JPoint) : Point := (p.1.fst, p.2.fst)
def velocity (p : JPoint) : Point := (p.1.snd, p.2.snd)

def otherCirclePoint (R : Jet) (q u : JPoint) : JPoint :=
  sub (scale ((R^2-1)*(R^2+1-2*dot q u)⁻¹) (sub q u)) u

structure Chart where
  x : Jet
  b : Jet
  R : Jet

namespace Chart
open Geometry.Circle (mirror otherCirclePoint)

def y (z : Chart) : Jet := sqrtJet (1-z.x^2)
def e (z : Chart) : Jet := (z.R^2-z.b^2-1)*(2*z.b)⁻¹
def f (z : Chart) : Jet := sqrtJet (1-z.e^2)
def uMinus (z : Chart) : JPoint := (z.x, -z.y)
def uPlus (z : Chart) : JPoint := (z.x, z.y)
def q0 (z : Chart) : JPoint := (z.b+z.e, z.f)
def c3 (z : Chart) : JPoint := sub z.q0 z.uMinus
def q1 (z : Chart) : JPoint := otherCirclePoint z.R z.q0 z.uMinus
def h (z : Chart) : Jet := z.c3.1-z.q1.1
def d (z : Chart) : Jet := z.q1.2-z.c3.2
def uLast (z : Chart) : JPoint := (z.h, z.d)
def c5 (z : Chart) : JPoint := sub z.q1 z.uPlus
def q2 (z : Chart) : JPoint := otherCirclePoint z.R z.q1 z.uPlus
def c7 (z : Chart) : JPoint := sub z.q2 z.uLast
def q3 (z : Chart) : JPoint := otherCirclePoint z.R z.q2 z.uLast
def a (z : Chart) : Jet := z.b-2*z.x
def c (z : Chart) : Jet := z.a-2*z.h
def left (z : Chart) : Jet := z.c-1
def g (z : Chart) : Jet := (z.left-z.R)*(2 : Jet)⁻¹
def v (z : Chart) : Jet := -z.g*(z.q3.1+z.R)*(z.q3.2)⁻¹
def c0 (z : Chart) : JPoint := (z.a, 0)
def c1 (z : Chart) : JPoint := (z.b, 0)
def c2 (z : Chart) : JPoint := (z.c, 0)
def c9 (z : Chart) : JPoint := (z.g, z.v)
def p0 (z : Chart) : JPoint := (z.a+z.x, z.y)
def p2 (z : Chart) : JPoint := (z.a-z.h, z.d)
def p4 (z : Chart) : JPoint := (z.a+z.e, z.f)
def p6 (z : Chart) : JPoint := (z.c+z.e, z.f)
def p8 (z : Chart) : JPoint := (z.left, 0)
def closure (z : Chart) : Jet :=
  2*(1-z.R*z.left)*z.q3.1+z.R*(z.left^2+z.R^2-2)

def nodes (z : Chart) : Fin 29 → JPoint :=
  (fun (i : Fin 29) => match i.val with | 0 => z.q0 | 1 => z.q1 | 2 => z.q2 | 3 => z.q3 | 4 => (-z.R,0) | 5 => mirror z.q3 | 6 => mirror z.q2 | 7 => mirror z.q1 | 8 => mirror z.q0 | 9 => z.c0 | 10 => z.c1 | 11 => z.c2 | 12 => z.c3 | 13 => mirror z.c3 | 14 => z.c5 | 15 => mirror z.c5 | 16 => z.c7 | 17 => mirror z.c7 | 18 => z.c9 | 19 => mirror z.c9 | 20 => z.p0 | 21 => mirror z.p0 | 22 => z.p2 | 23 => mirror z.p2 | 24 => z.p4 | 25 => mirror z.p4 | 26 => z.p6 | 27 => mirror z.p6 | _ => z.p8)

def normalizedNodes (z : Chart) : Fin 29 → JPoint :=
  fun v => scale z.R⁻¹ (z.nodes v)

end Chart

/-- Proportional seeds make the two N-jets exactly (N,x*N_x),(N,b*N_b). -/
def actual (direction : Fin 2) : Chart where
  x := seed candidateParameters.x (if direction = 0 then candidateParameters.x else 0)
  b := seed candidateParameters.b (if direction = 0 then 0 else candidateParameters.b)
  R := seed candidateParameters.R 0

def scalarSourceNodes (v : Lower.Candidate.Node) : Point :=
  vsmul (1/candidateParameters.R) (candidateParameters.nodes v)

/-- A1 scalar endpoint consumed by the actual upper coverage. -/
def ScalarClosureGoal : Prop := candidateParameters.closure = 0

/-- A1 first-order endpoint, on the fixed actual chart and both fixed seeds. -/
def DualClosureGoal : Prop := ∀ direction : Fin 2, (actual direction).closure = 0

/-- A2 proves this structural recipe identity once; no numerical closeness
is accepted as identity of the two configurations. -/
def ScalarNodeBindingGoal : Prop :=
  ∀ (direction : Fin 2) (v : Lower.Candidate.Node),
    value ((actual direction).normalizedNodes v) = scalarSourceNodes v

/-- A2 contact endpoint supplied by the short universal contact identities,
evaluated in the dual ring after A1 supplies the zero closure. -/
def ContactJetGoal : Prop :=
  (∀ (direction : Fin 2) (e : Lower.Candidate.Edge),
    sqDist ((actual direction).normalizedNodes (Lower.Candidate.edges e).1)
      ((actual direction).normalizedNodes (Lower.Candidate.edges e).2) =
        TrivSqZeroExt.inl (radius^2)) ∧
  (∀ (direction : Fin 2) (i : Lower.Candidate.Anchor),
    sqNorm ((actual direction).normalizedNodes (Lower.Candidate.anchorNode i)) = 1)

def sourceVelocity (direction : Fin 2) (v : Lower.Candidate.Node) : Point :=
  velocity ((actual direction).normalizedNodes v)

theorem rods_virtual_work_of_contacts
    (hcontact : ContactJetGoal) (hbinding : ScalarNodeBindingGoal)
    (direction : Fin 2) (e : Lower.Candidate.Edge) :
    Geometry.Basic.dot
      (vsub (scalarSourceNodes (Lower.Candidate.edges e).1) (scalarSourceNodes (Lower.Candidate.edges e).2))
      (vsub (sourceVelocity direction (Lower.Candidate.edges e).1)
        (sourceVelocity direction (Lower.Candidate.edges e).2)) = 0 := by
  have h := Lower.Exact.DualNormClosure.rod_virtual_work
    ((actual direction).normalizedNodes (Lower.Candidate.edges e).1)
    ((actual direction).normalizedNodes (Lower.Candidate.edges e).2) (radius^2)
    (hcontact.1 direction e)
  rw [← hbinding direction (Lower.Candidate.edges e).1, ← hbinding direction (Lower.Candidate.edges e).2]
  simpa only [Geometry.Basic.dot, vsub, value, sourceVelocity, velocity] using h

theorem anchors_virtual_work_of_contacts
    (hcontact : ContactJetGoal) (hbinding : ScalarNodeBindingGoal)
    (direction : Fin 2) (i : Lower.Candidate.Anchor) :
    Geometry.Basic.dot (scalarSourceNodes (Lower.Candidate.anchorNode i))
      (sourceVelocity direction (Lower.Candidate.anchorNode i)) = 0 := by
  have h := Lower.Exact.DualNormClosure.anchor_virtual_work
    ((actual direction).normalizedNodes (Lower.Candidate.anchorNode i)) (hcontact.2 direction i)
  rw [← hbinding direction (Lower.Candidate.anchorNode i)]
  simpa only [Geometry.Basic.dot, value, sourceVelocity, velocity] using h

end
end DiskCovering.N11.Root.RootJet11
