module

public import DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

@[expose] public section

/-! The ordered support catalogue stores only the original numbered target
words. All route witnesses and sorted search keys are cheap consequences of
those words and the same global owner/shell dihedral action. They are built
once as an actual `Table` value, then consumed by the unchanged complete
bounded-composition checker and its actual-label soundness theorem.

The constructor is not itself an acceptance theorem. Every actual instance
still proves `OrderedSupportCatalogue.Table.check = true` over the original
complete finite domain. No source label is renumbered and no scalar or
geometric filter is weakened.
-/

namespace DiskCovering.N27.Lower.Classification.CompactOrderedSupport
open DiskCovering.Geometry.Basic (length)
open Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue

def targetDocument (count length cap : Nat) : Parser (Array Nat) := do
  let version ← nat
  if version ≠ 1 then reject else
    let deltas ← list int
    if deltas.length ≠ count then reject else
      let mut current : Int := 0
      let mut result : Array Nat := #[]
      for d in deltas do
        current := current+d
        if 0 ≤ current ∧ current < (((cap+1)^length : Nat) : Int) then
          result := result.push current.toNat
        else reject
      pure result

def decodeTargets (count length cap : Nat) (code : String) : Option (Array Nat) :=
  parseCompressed (targetDocument count length cap) code

def physical (b k cap code : Nat) : Array Nat :=
  ((List.range k).foldl (fun (s : Nat × Array Nat) j =>
    ((s.1 + (code/(cap+1)^j)%(cap+1))%b, s.2.push s.1)) (0,#[])).2

def flag (x : Bool) : Nat := if x then 1 else 0

structure Row where
  key : Nat
  ordinal : Nat
  packed : Nat

def transform (b k cap source : Nat) (support : Array Nat)
    (ownerReverse shellReverse : Bool) (shellBase : Nat) : Option Row :=
  let inverseZero := if shellReverse then (shellBase+k-1)%k else (k-shellBase)%k
  let pzero := support[inverseZero]!
  let ownerBase := if ownerReverse then pzero else (b-pzero)%b
  let actual := ((List.range k).map fun i =>
    let j := if shellReverse then (shellBase+k-i-1)%k else (i+k-shellBase)%k
    let p := support[j]!
    if ownerReverse then (ownerBase+b-p)%b else (ownerBase+p)%b).toArray
  let increments := (List.range k).map fun j =>
    (actual[(j+1)%k]!+b-actual[j]!)%b
  if increments.sum = b ∧ increments.all (fun v => decide (v ≤ cap)) = true then
    let key := (increments.foldl (fun (s : Nat × Nat) v =>
      (s.1+v*s.2,s.2*(cap+1))) (0,1)).1
    some {
      key := key
      ordinal := ((source*2+flag ownerReverse)*2+flag shellReverse)*k+shellBase
      packed := (((source*2+flag ownerReverse)*b+ownerBase)*2+flag shellReverse)*k+shellBase }
  else none

/-- Reproduce the original first-hit route for every encoded key. Sorting
by the explicit original enumeration ordinal avoids any dependence on a
sort implementation's treatment of equal keys. -/
def rebuild (b k cap : Nat) (targets : Array Nat) : Table :=
  let supports := targets.map (physical b k cap)
  let rows := (List.range targets.size).flatMap fun source =>
    [false,true].flatMap fun ownerReverse =>
      [false,true].flatMap fun shellReverse =>
        (List.range k).filterMap fun shellBase =>
          transform b k cap source supports[source]! ownerReverse shellReverse shellBase
  let sorted := rows.mergeSort (fun a c =>
    decide (a.key < c.key ∨ (a.key = c.key ∧ a.ordinal ≤ c.ordinal)))
  let result := sorted.foldl (fun (s : Option Nat × Array Nat × Array Nat) row =>
    if s.1 = some row.key then s else
      (some row.key,s.2.1.push row.key,s.2.2.push row.packed)) (none,#[],#[])
  { targets := targets, keys := result.2.1, routes := result.2.2 }

/-- The only stored words keep their original numbering exactly. -/
theorem rebuild_targets (b k cap : Nat) (targets : Array Nat) :
    (rebuild b k cap targets).targets = targets := rfl

end DiskCovering.N27.Lower.Classification.CompactOrderedSupport
