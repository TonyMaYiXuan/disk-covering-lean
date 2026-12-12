module

public import Std

@[expose] public section

/-! Shared decoder for the existing unsigned base-36 bucket payloads.
Decode the table once and pass its entries into a search. Decoding inside
`acceptMask` would parse the same bucket again at every matching leaf.
Malformed lengths, digits and trailing words reject the table.
-/
namespace DiskCovering.N11.Lower.Classification.Frontier.Frontier11.BucketCodec

def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
  else none

def natural (s : String) : Option Nat := do
  if s.isEmpty then none else
    s.toList.foldlM (fun n c => do return n * 36 + (← digit c)) 0

def parsePairs : Nat → List String → Option (List (Nat × Nat) × List String)
  | 0, words => some ([], words)
  | n + 1, a :: b :: rest => do
      let x ← natural a
      let y ← natural b
      let (tail, rest') ← parsePairs n rest
      return ((x, y) :: tail, rest')
  | _, _ => none

def parseBucketWords : List String → Option (List (Nat × Nat))
  | count :: rest => do
      let n ← natural count
      let (pairs, tail) ← parsePairs n rest
      if tail.isEmpty then some pairs else none
  | [] => none

def decodeBucket (encoded : String) : Option (List (Nat × Nat)) :=
  parseBucketWords (encoded.splitOn " ")

def decodeTable (encoded : Array String) : Option (Array (List (Nat × Nat))) :=
  encoded.mapM decodeBucket

end DiskCovering.N11.Lower.Classification.Frontier.Frontier11.BucketCodec
