module

public import DiskCovering.N28.Lower.B17.OrientedPorts
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords
open ClippedNinePorts.PortLinks (cap)
open scoped BigOperators

abbrev Word := List Nat

def original : Nat → Nat | 4=>2 | 5=>3 | 6=>3 | k=>k
def offset (v : Nat) := if v=6 then 1 else 0
def digit (w : Word) (i : Fin 9) := w.getD i.val 0
def start (w : Word) (i : Fin 9) := ((w.map original).take i.val).sum
def position (w : Word) (i : Fin 9) (l : Nat) : Fin 17 :=
  let v:=digit w i
  Fin.ofNat 17 (start w i+l+if 4≤v ∧ offset v<l then 1 else 0)

def tip (w : Word) : Fin 17 := Fin.ofNat 17 (∑ i : Fin 9,
  if 4≤digit w i then start w i+offset (digit w i)+1 else 0)

def keep (cut : Fin 17) (i : Fin 16) : Fin 17 := ⟨if i.val<cut.val then i.val else i.val+1,by split <;> omega⟩
def owner (i : Fin 17) := 17+i.val
def shell (i : Fin 9) := 34+i.val

def retained (cut : Fin 17) : List Arc := List.ofFn (fun i : Fin 16=>
  ⟨siteAt (owner (keep cut i)),siteAt (owner (keep cut (finRotate 16 i))),1⟩)

inductive Face
  | middle (i : Fin 9) (l : Nat)
  | rim (i : Fin 9)
  | ear
  deriving DecidableEq

def faces (w : Word) := ((List.finRange 9).flatMap (fun i =>
  ((List.range (DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (digit w i))).map (Face.middle i))++[Face.rim i]))++[Face.ear]

def vertices (w : Word) : Face → List Nat
  | .middle i l => [owner (position w i l),owner (position w i (l+1)),shell i]
  | .rim i => [owner (Fin.ofNat 17 (start w i+original (digit w i))),shell (finRotate 9 i),shell i]
  | .ear => [owner (tip w-1),owner (tip w),owner (tip w+1)]

def leg (w : Word) (a b : Nat) : Bool :=
  if a<17 then decide (b=17+a ∨ b=17+(a+1)%17)
  else if 43≤a then
    match (faces w)[a-43]? with | some f => decide (b∈vertices w f) | none => false
  else false

def capAt (r : Row) (j : Nat) := (r.charges.filterMap cap).getD j 0

def shape (w : Word) (r : Row) : Charge → Bool
  | .rod a b _ l => decide (l=1) && leg w a.val b.val
  | .diagonal a _ => decide (a.val<17)
  | .upperArea as _ c => decide ((as=retained (tip w) ∧ c=capAt r 0) ∨ (as=cycle 34 9 ∧ c=capAt r 1))
  | .lowerArea as _ _ => decide (as=cycle 0 17)
  | _ => false

def source (r : Row) (base : Bool) : Word :=
  DiskCovering.N28.Lower.B17.OrientedPorts.unpack 9 (if base then r.key/256^5 else r.key)

def checked (base : Bool) (r : Row) : Bool :=
  let w:=source r base
  let key:=appendDigits "" w
  let valid:=r.charges.all (shape w r)
  if base then if r.key=ClippedNinePorts.MarkedWords.residualKey key then valid else true
  else decide (r.key=key ∧ 36*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 0 ∧ 11*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 1) && valid

theorem read_direct (r : Row) (ok : checked false r=true) (w : Word) (len : w.length=9)
    (digits : ∀ a∈w,a≤6) (key : r.key=appendDigits "" w) :
    36*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 0 ∧ 11*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 1 ∧
      r.charges.all (shape w r)=true := by
  have word:source r false=w := by
    simp only [source,Bool.false_eq_true,ite_false,key,←len,DiskCovering.N28.Lower.B17.OrientedPorts.recover w digits]
  have h:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,p,s⟩:=of_decide_eq_true h.1
  exact ⟨p,s,by simpa only [word] using h.2⟩

private theorem suffix (k : Nat) : ClippedNinePorts.MarkedWords.residualKey k/256^5=k := by
  change (256*(256*(256*(256*(256*k+58)+98)+97)+115)+101)/256^5=k
  omega

theorem read_base (r : Row) (ok : checked true r=true) (w : Word) (len : w.length=9)
    (digits : ∀ a∈w,a≤6) (key : r.key=ClippedNinePorts.MarkedWords.residualKey (appendDigits "" w)) :
    r.charges.all (shape w r)=true := by
  have eq:source r true=w := by
    simp only [source,ite_true,key,suffix,←len,DiskCovering.N28.Lower.B17.OrientedPorts.recover w digits]
  simpa [checked,eq,key] using ok

end DiskCovering.N28.Lower.B17.MarkedBase
