module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers

inductive Role where | owner | shell | deep
  deriving DecidableEq, Repr

structure Face where
  a : Fin 30
  b : Fin 30
  c : Fin 30
  deriving DecidableEq, Repr

def Face.pureRole (f : Face) (kind : Role) (role : Fin 30→Role) : Bool :=
  decide (role f.a=kind ∧ role f.b=kind ∧ role f.c=kind)

/-- Face counts are taken on the same labelled triangulation as the marked
outer shell word. A retained outer ear contributes its original two steps. -/
structure Marking where
  role : Fin 30→Role
  triangles : List Face
  word : List Nat

def Marking.ears (m : Marking) := (m.triangles.filter fun f => f.pureRole .owner m.role).length
def Marking.caps (m : Marking) := (m.triangles.filter fun f => f.pureRole .shell m.role).length
def Marking.span (m : Marking) := m.word.foldl max 0

inductive Branch where
  | fourStep | bareCollar | capEar
  | tenTwoEar | tenBalancedMulti | tenBalancedOne | tenZeroThree | tenOneThree
  | tenBareZero | tenCapOne | tenBareOne
  | elevenTwoEar | elevenBalancedOne | elevenBalancedMulti | elevenBareZero
  | elevenCapOne | elevenBareOne | elevenFiveSix | elevenZeroOne | elevenTwoFour | elevenOneThree
  deriving DecidableEq, Repr

def prerequisites : List Branch := [.bareCollar,.capEar]

def primary (k ears span caps : Nat) : Branch :=
  if ears=2 then if k=10 then .tenTwoEar else .elevenTwoEar
  else if span=4 then .fourStep
  else if span=3 then
    if k=10 then if ears=0 then .tenZeroThree else .tenOneThree
    else if ears=1 then .elevenOneThree
    else if caps≤1 then .elevenZeroOne else if caps≤4 then .elevenTwoFour else .elevenFiveSix
  else if k=10 then
    if ears=1 then if caps=0 then .tenBareOne else .tenCapOne
    else if caps=0 then .tenBareZero else if caps=1 then .tenBalancedOne else .tenBalancedMulti
  else if ears=1 then if caps=0 then .elevenBareOne else .elevenCapOne
  else if caps=0 then .elevenBareZero else if caps=1 then .elevenBalancedOne else .elevenBalancedMulti

def Applies (k e s u : Nat) : Branch→Prop
  | .bareCollar | .capEar => k=10 ∨ k=11
  | .fourStep => e≤1 ∧ s=4
  | .tenTwoEar => k=10 ∧ e=2
  | .tenBalancedMulti => k=10 ∧ e=0 ∧ s≤2 ∧ 2≤u
  | .tenBalancedOne => k=10 ∧ e=0 ∧ s≤2 ∧ u=1
  | .tenZeroThree => k=10 ∧ e=0 ∧ s=3
  | .tenOneThree => k=10 ∧ e=1 ∧ s=3
  | .tenBareZero => k=10 ∧ e=0 ∧ s≤2 ∧ u=0
  | .tenCapOne => k=10 ∧ e=1 ∧ s≤2 ∧ 1≤u
  | .tenBareOne => k=10 ∧ e=1 ∧ s≤2 ∧ u=0
  | .elevenTwoEar => k=11 ∧ e=2
  | .elevenBalancedOne => k=11 ∧ e=0 ∧ s≤2 ∧ u=1
  | .elevenBalancedMulti => k=11 ∧ e=0 ∧ s≤2 ∧ 2≤u
  | .elevenBareZero => k=11 ∧ e=0 ∧ s≤2 ∧ u=0
  | .elevenCapOne => k=11 ∧ e=1 ∧ s≤2 ∧ 1≤u
  | .elevenBareOne => k=11 ∧ e=1 ∧ s≤2 ∧ u=0
  | .elevenFiveSix => k=11 ∧ e=0 ∧ s=3 ∧ 5≤u ∧ u≤6
  | .elevenZeroOne => k=11 ∧ e=0 ∧ s=3 ∧ u≤1
  | .elevenTwoFour => k=11 ∧ e=0 ∧ s=3 ∧ 2≤u ∧ u≤4
  | .elevenOneThree => k=11 ∧ e=1 ∧ s=3

theorem primary_applies (k e s u : Nat) (hk : k=10 ∨ k=11) (he : e≤2)
    (hs : s≤4) (hu : k=11 → e=0 → s=3 → u≤6) :
    Applies k e s u (primary k e s u) := by
  unfold primary
  split_ifs <;> simp only [Applies] <;> omega

theorem resolve (m : Marking) (hk : m.word.length=10 ∨ m.word.length=11)
    (he : m.ears≤2) (hs : m.span≤4)
    (hu : m.word.length=11 → m.ears=0 → m.span=3 → m.caps≤6) :
    Applies m.word.length m.ears m.span m.caps (primary m.word.length m.ears m.span m.caps) :=
  primary_applies _ _ _ _ hk he hs hu

end DiskCovering.N30.Lower.B17.Mothers
