module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Analytic.CosineBoxCertificate

@[expose] public section

/-! The six-disk payload has one sorted trigonometric pool and one shared
postorder DAG.  Neither decoder has a fallback value.  The data provider
uses `Option.get` only after its actual successful-decode theorem.

The table format is version, argument denominator, trigonometric denominator,
row count, then triples of integer numerators.  The denominators are part of
the format and must be 400 and 10^12.  Arguments are strictly increasing.
The DAG format is version, node count, triples (tag,left,right), then exactly
three (original key,root) pairs.  A leaf is (0,0,0); a split tag is axis+1.
Every child must already exist.  The keys are 0=fan, 1=path, 2=ears.
`Exact.Certificate.CompactStream.parse` rejects any unconsumed word. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Compact

open Exact.Certificate.CompactStream
open Energy.Analytic.Exact.CosineBoxCertificate

def readRows : Nat → Option Nat → Cursor → Array TrigRow →
    Option (Array TrigRow × Cursor)
  | 0, _, c, rows => some (rows,c)
  | count+1, previous, c, rows => do
      let (argument,c) ← readNat c
      let (sine,c) ← readInt c
      let (cosine,c) ← readInt c
      if 2400 < argument then none else do
        if previous.any (fun p => argument ≤ p) then none else do
          let row : TrigRow := ⟨(argument : ℚ)/400,
            (sine : ℚ)/10^12,(cosine : ℚ)/10^12⟩
          readRows count (some argument) c (rows.push row)

def tableReader : Reader (Array TrigRow) := fun c => do
  let (version,c) ← readNat c
  let (argumentDenominator,c) ← readNat c
  let (trigDenominator,c) ← readNat c
  let (count,c) ← readNat c
  if version ≠ 1 ∨ argumentDenominator ≠ 400 ∨ trigDenominator ≠ 10^12 ∨
      count = 0 ∨ 2401 < count then none
  else readRows count none c #[]

def decodeTable (payload : Payload) : Option (Array TrigRow) :=
  parse payload tableReader

structure Trees where
  fan : Tree 5
  path : Tree 5
  ears : Tree 5

def readNodes : Nat → Cursor → Array (Tree 5) →
    Option (Array (Tree 5) × Cursor)
  | 0, c, nodes => some (nodes,c)
  | count+1, c, nodes => do
      let (tag,c) ← readNat c
      let (left,c) ← readNat c
      let (right,c) ← readNat c
      if tag = 0 then
        if left = 0 ∧ right = 0 then
          readNodes count c (nodes.push .leaf)
        else none
      else if h : 1 ≤ tag ∧ tag ≤ 5 then do
        let l ← nodes[left]?
        let r ← nodes[right]?
        readNodes count c (nodes.push (.split ⟨tag-1,by omega⟩ l r))
      else none

def readRoot (key : Nat) (nodes : Array (Tree 5)) : Reader (Tree 5) :=
  fun c => do
    let (actualKey,c) ← readNat c
    let (root,c) ← readNat c
    if actualKey = key then return (← nodes[root]?,c) else none

def treesReader : Reader Trees := fun c => do
  let (version,c) ← readNat c
  let (count,c) ← readNat c
  if version ≠ 1 ∨ count = 0 ∨ c.data.size-c.offset < 3*count then none else do
    let (nodes,c) ← readNodes count c #[]
    let (fan,c) ← readRoot 0 nodes c
    let (path,c) ← readRoot 1 nodes c
    let (ears,c) ← readRoot 2 nodes c
    return (⟨fan,path,ears⟩,c)

def decodeTrees (payload : Payload) : Option Trees := parse payload treesReader

end DiskCovering.N21.Lower.Classification.SixDisk.Compact
