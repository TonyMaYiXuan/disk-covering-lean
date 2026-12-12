module

public import DiskCovering.N24.Lower.B14.LeafRoutes
public import DiskCovering.N24.Lower.B14.PositiveTerminal

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLayouts
open Exact.Certificate.CompactStream

def tri (a b c : ℕ) : ℕ :=
  let first := min a (min b c)
  let last := max a (max b c)
  (first*24+(a+b+c-first-last))*24+last

def walk (root : ℕ) : List ℕ :=
  (List.range 8).flatMap fun i=> if i=root then [i,9,i] else [i]

def fan (sig i : ℕ) := sig/16/4^i%4

def outer (root sig left : ℕ) : List ℕ := Id.run do
  let mut pos := 0
  let mut prior := 7
  let mut initial := true
  let mut fs := []
  for v in walk root do
    fs := tri (pos%14) (14+prior) (14+v)::fs
    let n := if v=root then (if initial then left else fan sig v-left) else fan sig v
    if v=root then initial := false
    for _i in [:n] do
      fs := tri (14+v) (pos%14) ((pos+1)%14)::fs
      pos := pos+1
    prior := v
  return fs

def widthAt (root sig j : ℕ) := fan sig j + if j=root then fan sig 9 else 0

def prefixAt (root sig j : ℕ) := ((List.range j).map (widthAt root sig)).sum

def strip (root sig left j : ℕ) : List ℕ :=
  let b := prefixAt root sig j
  let owner (h : ℕ) := (b+h)%14
  let edges := (List.range (widthAt root sig j)).map fun h=>
    let center := if j=root ∧ left≤h ∧ h<left+fan sig 9 then 23 else 14+j
    tri center (owner h) (owner (h+1))
  let bridges := if j=root then [tri (owner left) (14+j) 23,tri (owner (left+fan sig 9)) (14+j) 23] else []
  tri (owner 0) (14+(j+7)%8) (14+j)::(edges++bridges)

def strips (root sig left : ℕ) := (List.range 8).flatMap (strip root sig left)

def translate (rev : Bool) (offset shell v : ℕ) : ℕ :=
  if v < 14 then (offset+(if rev then 14-v else v))%14 else
  if v < 22 then 14+(shell+(if rev then 8-(v-14) else v-14))%8 else v

def move (rev : Bool) (offset shell t : ℕ) :=
  tri (translate rev offset shell (t/576)) (translate rev offset shell (t/24%24))
    (translate rev offset shell (t%24))

def has (t v : ℕ) : Bool := decide (v=t/576 ∨ v=t/24%24 ∨ v=t%24)

def adjacent (fs : List ℕ) (a b : ℕ) := decide (a≠b) && fs.any (fun t => has t a && has t b)

/-- A marked original site pays for an owner at a chosen offset of an
at-most-three-step owner interval with two original site incidences. -/
structure Mark where
  site : ℕ
  start : ℕ
  width : ℕ
  offset : ℕ

def Mark.owner (m : Mark) := (m.start+m.offset)%14

def Mark.check (fs : List ℕ) (m : Mark) : Bool :=
  decide (m.site<24 ∧ m.start<14 ∧ m.width≤3 ∧ m.offset≤m.width) &&
  (if m.site<14 then decide (m.start=m.site ∧ m.width=0)
   else adjacent fs m.site m.start && adjacent fs m.site ((m.start+m.width)%14))

inductive Result where
  | twoCenters (siteA startA siteB startB : ℕ)
  | face (t : ℕ) (marks : List Mark)
  | terminal (index : ℕ) (rev : Bool) (offset shell : ℕ)

structure Layout where
  group : Fin 40
  sig : ℕ
  left : ℕ
  result : Result

def readMark : Reader Mark := fun cur=>do
  let (n,c) ← readNat cur
  return (⟨n/1024,n/64%16,n/8%8,n%8⟩,c)

def readLayout : Reader Layout := fun cur=>do
  let (group,c) ← readNat cur
  if hg : group<40 then
    let (sig,c) ← readNat c
    let (left,c) ← readNat c
    let (kind,c) ← readNat c
    match kind with
    | 0 =>
      let (a,c) ← readNat c
      let (b,c) ← readNat c
      return (⟨⟨group,hg⟩,sig,left,.twoCenters (a/16) (a%16) (b/16) (b%16)⟩,c)
    | 1 =>
      let (t,c) ← readNat c
      let (marks,c) ← readList readMark c
      return (⟨⟨group,hg⟩,sig,left,.face t marks⟩,c)
    | 2 =>
      let (index,c) ← readNat c
      let (m,c) ← readNat c
      return (⟨⟨group,hg⟩,sig,left,.terminal index (decide (m/112=1)) (m/8%14) (m%8)⟩,c)
    | _ => none
  else none

def ringLabel (k : ℕ) : Fin 14 := ⟨k%14,by omega⟩
def siteLabel (k : ℕ) : Fin 24 := ⟨k%24,by omega⟩
def chunk (s : ℕ) := (Finset.range 4).image fun k=>ringLabel (s+k)
def markSet (ms : List Mark) := (ms.map (fun m=>ringLabel m.owner)).toFinset

def check (core : Fin 40 → List ℕ) (rows : Array (List ℕ)) (l : Layout) : Bool :=
  let fs := core l.group ++ outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left
  decide (l.sig<16777216 ∧ l.left<2) && (match l.result with
  | .twoCenters a i b j =>
    (Mark.mk a i 3 0).check fs && (Mark.mk b j 3 0).check fs &&
      decide (Disjoint (chunk i) (chunk j))
  | .face t ms =>
    fs.contains t && ms.all (fun m=>has t m.site && m.check fs) &&
      decide (7≤(markSet ms).card)
  | .terminal i rev offset shell =>
    decide (i<573 ∧ offset<14 ∧ shell<8) &&
    (rows[i]? == some ((fs.map (move rev offset shell)).mergeSort (·≤·))))

def key (g : Fin 40) (sig left : ℕ) := (g.val*16777216+sig)*2+left

def layoutKeys (g : Fin 40) := (DiskCovering.N24.Lower.B14.LeafRoutes.missed g).flatMap fun sig =>
  (List.range (fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)+1)).map (key g sig)

def actualKeys (rows : List Layout) := rows.map (fun l=>key l.group l.sig l.left)

def refFaces : Array (List ℕ) :=
  Array.ofFn fun i : Fin 573 =>
    if h : i.val<DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size then (DiskCovering.N24.Lower.B14.Positive.checkedRows.val.get ⟨i,h⟩).faces else []

theorem refFaces_get (i : Fin 573) (h : i.val<DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size) :
    refFaces[i.val]?=some (DiskCovering.N24.Lower.B14.Positive.checkedRows.val.get ⟨i.val,h⟩).faces := by
  simp only [refFaces,Array.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left h]

attribute [irreducible] refFaces

end DiskCovering.N24.Lower.B14.LeafLayouts
