module

public import DiskCovering.N30.Lower.B15.HighDeep.Seeds
public import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
open PositiveCells.FourCensus Fin.NatCast

inductive Mode where
  | paw | diamond | ear
  deriving DecidableEq, Repr
def Mode.n : Mode→ℕ
  | .ear => 10
  | _ => 11
def Mode.maximum : Mode→ℕ
  | .diamond => 7
  | _ => 6
instance (m : Mode) : NeZero m.n:=⟨by cases m <;> decide⟩
abbrev Mask := Fin 16
abbrev Word (m : Mode) := Fin m.n→Mask

def bit (a : Mask) (d : Fin 4) := a.val.testBit d.val
def dd (m : Mode) := mother (decide (m≠.paw))
def degree (m : Mode) (d : Fin 4) := (Finset.univ.filter fun e=>dd m d e=true).card
def shared (a b : Mask) := (Finset.univ.filter fun d=>bit a d && bit b d).card
def neighborsIn (m : Mode) (a : Mask) (d : Fin 4) := (Finset.univ.filter fun z=>dd m d z && bit a z).card
def commonDD (m : Mode) (u v : Fin 4) := (Finset.univ.filter fun z=>dd m u z && dd m v z).card
def link (m : Mode) (a b c : Mask) : Prop :=
  ∀ d : Fin 4,bit b d=true → neighborsIn m b d+(bit a d).toNat+(bit c d).toNat=2
instance (m : Mode) (a b c : Mask) : Decidable (link m a b c) := by unfold link;infer_instance

/-- Incidence counts on the original compressed ring. The ear tip has no
deep neighbor and is inserted after checking these constraints. -/
structure Valid (m : Mode) (w : Word m) : Prop where
  common : ∀ i,shared (w i) (w (finRotate m.n i))=1
  star : ∀ i,link m (w ((finRotate m.n).symm i)) (w i) (w (finRotate m.n i))
  edge : ∀ u v,dd m u v=true →
    (Finset.univ.filter (fun i=>bit (w i) u && bit (w i) v)).card+commonDD m u v=2
  degrees : ∀ d,6≤degree m d+(Finset.univ.filter fun i=>bit (w i) d).card ∧
    degree m d+(Finset.univ.filter fun i=>bit (w i) d).card≤m.maximum

def readAt (m : Mode) (l : List Mask) (i : Fin m.n) : Mask := l.getD i.val 0
def ring (m : Mode) (a b : ℕ) := (a+1)%m.n=b ∨ (b+1)%m.n=a
instance (m : Mode) (a b : ℕ) : Decidable (ring m a b) := by unfold ring; infer_instance
def compress (tip : Fin 11) (j : ℕ) := if j<tip.val then j else j-1

/-- The seed's four labels map to the caller's four original deep centers.
The shell labels retain the numbering of the actual eleven-shell collar. -/
def adjacent (m : Mode) (w : Word m) (tip : Fin 11) (rename : Fin 4→Fin 4) (a b : ℕ) : Bool :=
  let shellPair (x y : ℕ) := decide ((x+1)%11=y ∨ (y+1)%11=x ∨
    m=.ear ∧ x≠tip.val ∧ y≠tip.val ∧ ring m (compress tip x) (compress tip y))
  let attached (x y : ℕ) :=
    if m=.ear ∧ x=tip.val then false else
    bit (w ((↑(if m=.ear then compress tip x else x) : Fin m.n))) (rename ((↑(y-11) : Fin 4)))
  if a<11 then if b<11 then shellPair a b else attached a b
  else if b<11 then attached b a else dd m (rename ((↑(a-11) : Fin 4))) (rename ((↑(b-11) : Fin 4)))

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
