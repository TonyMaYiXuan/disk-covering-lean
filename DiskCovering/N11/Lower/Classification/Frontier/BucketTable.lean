module

public import DiskCovering.N11.Lower.Classification.CensusCertificate
public import DiskCovering.N11.Lower.Classification.Frontier.BucketCodec

@[expose] public section

/-! Build the frontier index from the original census and its relabellings.
This is only a lookup accelerator: `boundCodeCheck` still checks the complete
transformed face list on every hit. No second census or mask/code table is
stored, and the builder need not be trusted for the search soundness theorem.
-/
namespace DiskCovering.N11.Lower.Classification.Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

def faceKey (f : Face) : Nat := f.1 * 121 + f.2.1 * 11 + f.2.2

def faceBits : Array Nat := Id.run do
  let mut out := Array.replicate (11^3) 0
  let mut index := 0
  for a in [:11] do
    for b in [a+1:11] do
      for c in [b+1:11] do
        out := out.set! (faceKey (a,b,c)) (2^index)
        index := index + 1
  return out

def faceMask (faces : List Face) : Nat :=
  faces.foldl (fun mask f => Nat.lor mask (faceBits[faceKey f]?.getD 0)) 0

def base36Digits : Nat → Nat → List Char → List Char
  | 0, _, digits => digits
  | fuel+1, n, digits =>
    let d := n % 36
    let digits := Char.ofNat (if d < 10 then 48+d else 87+d) :: digits
    if n < 36 then digits else base36Digits fuel (n / 36) digits

def base36 (n : Nat) : String :=
  String.ofList (base36Digits (n.log2+1) n [])

def encodeBucket (items : Array (Nat × Nat)) : String :=
  String.intercalate " " (base36 items.size ::
    items.toList.flatMap (fun (mask,code) => [base36 mask, base36 code]))

/-- Enumerate all allowed relabellings once; the frontier search reuses them.
Duplicate masks with different witnesses are harmless: every hit is rechecked.
-/
def censusBuckets (B I : Nat) (rows : Array CensusState11) : Array String := Id.run do
  let mut buckets : Array (Array (Nat × Nat)) := Array.replicate 4093 #[]
  for h : rowIndex in [:rows.size] do
    let row := rows[rowIndex]
    for shift in [:B] do
      for reflect in [false,true] do
        for swap in (if I == 2 then [false,true] else [false]) do
          let mask := faceMask (transformState row shift reflect swap).faces
          let code := rowIndex * 64 + shift * 4 +
            (if reflect then 2 else 0) + (if swap then 1 else 0)
          let bucket := mask % 4093
          buckets := buckets.modify bucket (·.push (mask,code))
  return buckets.map encodeBucket

end DiskCovering.N11.Lower.Classification.Frontier.Frontier11
