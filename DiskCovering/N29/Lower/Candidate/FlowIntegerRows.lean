module

public import DiskCovering.N29.Lower.Candidate.FlowBlockReplay
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-! Integer assembly in the original colex order of the seventeen physical anchors.
The proof-facing modules identify these addresses and weights with the sextic
change of basis. This module uses only the original integer modal replay. -/
namespace DiskCovering.N29.Lower.Candidate.FlowIntegerRows

open DiskCovering.N29.Lower.Candidate.FlowBlock DiskCovering.N29.Lower.Candidate.FlowBlockData

def choices : Array (Array Nat) :=
  (Array.range 22).map fun n => (Array.range 7).map (n.choose ·)

def choose (n k : Nat) : Nat := (choices.getD n #[]).getD k 0

def digit (last count residual : Nat) : Nat :=
  (List.range (last+1)).foldl (fun best n => if choose n count ≤ residual then n else best) 0

def digits : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, last, residual =>
    let n := digit last (k+1) residual
    digits k (n-1) (residual - choose n (k+1)) ++ [n-k]

def anchorRows : Array (Array Nat) :=
  (Array.range 74613).map fun i => (digits 6 21 i).toArray

def rank (row : List Nat) : Nat :=
  (row.zipIdx.map fun (a,i) => choose (a+i) (i+1)).sum

def digitWeights : Array Int :=
  (Array.range 136).map fun k => (2 : Int) ^ (160*k)

def packProjected (frequency : Array Int) : Int := Id.run do
  let support := (Array.range 16).filter fun i => frequency.getD (i+1) 0 != 0
  let mut packed := 0
  for i in support do
    let x := frequency.getD (i+1) 0
    for j in support do
      if i ≤ j then
        let y := frequency.getD (j+1) 0
        packed := packed + x*y*digitWeights.getD (upperSlot i j) 0
  return packed

def codes (frequency : Array Int) : Array Nat := Id.run do
  let mut tail : Int := 0
  let mut tails := #[]
  for i in [:17] do
    tail := tail - frequency.getD i 0
    tails := tails.push tail
  let twiceMiddle := tails.foldl max 0 + tails.foldl min 0
  return tails.map fun t =>
    if twiceMiddle > 2*t then 1 else if twiceMiddle < 2*t then 7 else 0

structure Mode where
  codes : Array Nat
  scalars : Array Int
  packed : Int
  deriving Inhabited

def modeRows : Array Mode :=
  let polar := polarWords.decode.getD #[]
  groupedIntegerRows.map fun (key,num) =>
    let frequency := groupedVector key
    let parts := (groupedParts key num).getD default
    ⟨codes frequency, (Array.range 43).map (parts.scalar polar), packProjected frequency⟩

def mode (i : Nat) : Mode := modeRows.getD (i+1) default

abbrev Factor := Nat × Option Nat

def factor (codes : Array Nat) (j : Nat) : Factor :=
  (codes.getD j 0, if j = 0 then none else some (codes.getD (j-1) 0))

def knots (codes : Array Nat) : List Nat :=
  (List.range 17).filter fun j => j == 0 || codes.getD j 0 != codes.getD (j-1) 0

def combinations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::rest => ((combinations n (a::rest)).map (a::·)) ++ combinations (n+1) rest

def seedAddresses (codes : Array Nat) : List (Nat × List Factor) :=
  (combinations 6 (knots codes)).map fun tuple => (rank tuple, tuple.map (factor codes))

def multiply (row : Array Int) (factor : Factor) : Array Int :=
  Array.ofFn fun a : Fin 43 =>
    (if factor.1 ≤ a.val then row.getD (a.val-factor.1) 0 else 0) -
    factor.2.elim 0 (fun b => if b ≤ a.val then row.getD (a.val-b) 0 else 0)

def one : Array Int := Array.ofFn fun a : Fin 43 => if a.val = 0 then 1 else 0

def polynomial (key : List Factor) : Array Int := key.foldl multiply one

def terms (p : Array Int) : List (Nat × Int) :=
  (List.finRange 43).filterMap fun a =>
    let c := p.getD a.val 0
    if c = 0 then none else some (a.val,c)

def value (m : Mode) (ts : List (Nat × Int)) : Int :=
  (ts.foldl (fun acc (a,c) => acc + c*m.scalars.getD a 0) 0)*m.packed

def addSeed (m : Mode) (rows : Array Int) (entry : Nat × List Factor) : Array Int :=
  rows.modify entry.1 (· + value m (terms (polynomial entry.2)))

def addMode (rows : Array Int) (i : Nat) : Array Int :=
  (seedAddresses (mode i).codes).foldl (addSeed (mode i)) rows

def seed (modes : List Nat) : Array Int := modes.foldl addMode (Array.replicate 74613 0)

abbrev Products := Std.HashMap (List Factor) (List (Nat × Int))
abbrev Increments := Std.HashMap (List Factor) Int
abbrev Assembly := Array Int × Products × Increments

private def valid (m : Mode) (state : Assembly) : Prop :=
  (∀ key ts, state.2.1[key]? = some ts → ts = terms (polynomial key)) ∧
  ∀ key inc, state.2.2[key]? = some inc → inc = value m (terms (polynomial key))

def addCachedSeed (m : Mode) (state : Assembly) (entry : Nat × List Factor) : Assembly :=
  let (rows, products, increments) := state
  let (address,key) := entry
  match increments[key]? with
  | some inc => (rows.modify address (· + inc), products, increments)
  | none =>
    let (ts,products) := match products[key]? with
      | some ts => (ts,products)
      | none => let ts := terms (polynomial key); (ts, products.insert key ts)
    let inc := value m ts
    (rows.modify address (· + inc), products, increments.insert key inc)

private theorem addCachedSeed_spec (m : Mode) (state : Assembly) (entry : Nat × List Factor)
    (ok : valid m state) :
    (addCachedSeed m state entry).1 = addSeed m state.1 entry ∧
        valid m (addCachedSeed m state entry) := by
  rcases state with ⟨rows, products, increments⟩
  rcases entry with ⟨address,key⟩
  obtain ⟨hp,hi⟩ := ok
  cases found : increments[key]? with
  | some inc =>
    have same := hi key inc found
    exact ⟨by simp [addCachedSeed, addSeed, found, same],
      by simpa only [addCachedSeed, found, valid] using And.intro hp hi⟩
  | none =>
    cases lookup : products[key]? with
    | some ts =>
      have same := hp key ts lookup
      refine ⟨by simp [addCachedSeed, addSeed, found, lookup, same], ?_⟩
      refine ⟨by simpa [addCachedSeed, found, lookup] using hp, ?_⟩
      intro other inc
      simp only [addCachedSeed, found, lookup, Std.HashMap.getElem?_insert]
      split
      · intro h
        exact (Option.some.inj h).symm.trans
          ((congrArg (value m) same).trans
            (congrArg (fun k => value m (terms (polynomial k))) (eq_of_beq ‹_›)))
      · exact hi other inc
    | none =>
      refine ⟨by simp [addCachedSeed, addSeed, found, lookup], ?_⟩
      constructor
      · intro other ts
        simp only [addCachedSeed, found, lookup, Std.HashMap.getElem?_insert]
        split
        · intro h
          exact (Option.some.inj h).symm.trans (congrArg (terms ∘ polynomial) (eq_of_beq ‹_›))
        · exact hp other ts
      · intro other inc
        simp only [addCachedSeed, found, lookup, Std.HashMap.getElem?_insert]
        split
        · intro h
          exact (Option.some.inj h).symm.trans
            (congrArg (fun k => value m (terms (polynomial k))) (eq_of_beq ‹_›))
        · exact hi other inc

private theorem foldCachedSeed_spec (m : Mode) (entries : List (Nat × List Factor))
    (state : Assembly) (ok : valid m state) :
    (entries.foldl (addCachedSeed m) state).1 = entries.foldl (addSeed m) state.1 ∧
        valid m (entries.foldl (addCachedSeed m) state) := by
  induction entries generalizing state with
  | nil => exact ⟨rfl, ok⟩
  | cons entry rest ih =>
    obtain ⟨same,next⟩ := addCachedSeed_spec m state entry ok
    simpa only [List.foldl_cons, same] using ih _ next

def addCachedMode (state : Array Int × Products) (i : Nat) : Array Int × Products :=
  let m := mode i
  let finished := (seedAddresses m.codes).foldl (addCachedSeed m) (state.1, state.2, ∅)
  (finished.1, finished.2.1)

private theorem foldCachedMode_spec (modes : List Nat) (state : Array Int × Products)
    (ok : ∀ key ts, state.2[key]? = some ts → ts = terms (polynomial key)) :
    (modes.foldl addCachedMode state).1 = modes.foldl addMode state.1 := by
  induction modes generalizing state with
  | nil => rfl
  | cons i rest ih =>
    have first : valid (mode i) (state.1, state.2, ∅) := ⟨ok, by simp⟩
    obtain ⟨same,next⟩ := foldCachedSeed_spec (mode i) (seedAddresses (mode i).codes) _ first
    have nextOK : ∀ key ts, (addCachedMode state i).2[key]? = some ts →
        ts = terms (polynomial key) := next.1
    simp only [List.foldl_cons]
    rw [ih _ nextOK]
    simp only [addCachedMode, same, addMode]

def seedCached (modes : List Nat) : Array Int :=
  (modes.foldl addCachedMode (Array.replicate 74613 0, ∅)).1

@[csimp] theorem seed_eq_cached : seed = seedCached := by
  funext modes
  symm
  apply foldCachedMode_spec
  simp

def restoreTerms (anchors : Array Nat) (j : Nat) : List (Nat × Nat) :=
  let count := anchors.foldl (fun c a => if a = j then c+1 else c) 0
  let first := anchors.toList.idxOf j
  let tuple := anchors.toList
  (List.range count).map fun k =>
    (rank (tuple.take first ++ List.replicate (k+1) (j-1) ++ tuple.drop (first+k+1)),
      choose count (k+1))

def restoreRow (anchors : Array Nat) (rows : Array Int) (j s : Nat) : Int :=
  (restoreTerms anchors j).foldl (fun sum (rank,weight) =>
    sum + weight * rows.getD rank 0) (rows.getD s 0)

def restore (rows : Array Int) (j : Nat) : Array Int :=
  (Array.range 74613).map fun s => restoreRow (anchorRows.getD s #[]) rows j s

def restoreStages (initial : Array Int) : Nat → Array Int
  | 0 => initial
  | j+1 =>
    let previous := restoreStages initial j
    if j+1 < 17 then restore previous (j+1) else previous

def assemble (modes : List Nat) : Array Int :=
  restoreStages (seed modes) 16

end DiskCovering.N29.Lower.Candidate.FlowIntegerRows
