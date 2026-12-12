module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N28.Lower.NativeKernel

@[expose] public section

/-! Separate the small repeated incidence patterns from large exact prices
in the stored source. Reassemble the ordinary payload accepted by Network;
all row keys and geometric checks still run on that ordinary payload. -/

namespace DiskCovering.N28.Lower.Energy.Area.CompactLedger

open DiskCovering.Exact.Certificate
open DiskCovering.N28.Lower.NativeKernel

/-- The previous original key plus a signed exact difference. The empty list
on malformed input is rejected by the block's independent key comparison. -/
def keys (count : Nat) (stream : String) : List Nat :=
  compactKeys count stream

def digits (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | k+1 =>
    let r := n % 36
    let d := Char.ofNat (if r < 10 then 48+r else 87+r)
    let rest := d :: acc
    if n < 36 then rest else digits k (n/36) rest

def literal (v : Int) : String :=
  literal36 v

def smallLiterals : Array String :=
  ((List.range 255).map fun (i : Nat) => literal ((i : Int) - 127)).toArray

def assemble (slots values palette : Array Int) (factor : Nat) : Option Exact.Certificate.CompactData.Payload :=
  (compactAssemble slots values palette factor).map fun (n, s) => ⟨n, s⟩

def unpack (shape amounts : Exact.Certificate.CompactData.Payload) (palette : Array Int) (factor : Nat) : Option Exact.Certificate.CompactData.Payload := do
  let slots ← decodeCompact shape.size shape.encoded
  let values ← decodeCompact amounts.size amounts.encoded
  assemble slots values palette factor

/-- The frequently occurring positive prices use fifteen unsigned base 2^24
digits per stored integer. The maximal digit escapes to a signed price of
arbitrary size. Both streams are exact CompactData payloads. -/
def packed24 (factor total : Nat) (palette shape packed extra : Exact.Certificate.CompactData.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := compactPacked24 factor total
    palette.size palette.encoded shape.size shape.encoded
    packed.size packed.encoded extra.size extra.encoded
  ⟨res.1, res.2⟩

/-- Malformed split streams yield a payload rejected by the original decoder. -/
def payload (shape amounts : Exact.Certificate.CompactData.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := compactPayload shape.size shape.encoded amounts.size amounts.encoded
  ⟨res.1, res.2⟩

/-- An incidence marker can also select a repeated amount, or a price
expressed in units of the common positive integer factor. -/
def priced (factor : Nat) (palette shape amounts : Exact.Certificate.CompactData.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := compactPriced factor
    palette.size palette.encoded shape.size shape.encoded amounts.size amounts.encoded
  ⟨res.1, res.2⟩

/-- CompactStream-backed sorted/streamed block keys (`List Nat`). -/
@[no_expose] def keysStream (count : Nat) (stream : String) : List Nat :=
  match CompactStream.decode count stream with
  | none => []
  | some arr => arr.toList.map Int.toNat

/-- Reassemble a `CompactData.Payload` from CompactStream shape and amount streams. -/
@[no_expose] def streamPayload (shape amounts : CompactStream.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := (do
    let shp ← shape.decode
    let vals ← amounts.decode
    compactAssemble shp vals #[] 1).getD (0, "")
  ⟨res.1, res.2⟩

/-- Reassemble a `CompactData.Payload` from CompactStream palette, shape, and amount streams. -/
@[no_expose] def streamPriced (factor : Nat) (palette shape amounts : CompactStream.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := (do
    let pal ← palette.decode
    let shp ← shape.decode
    let vals ← amounts.decode
    compactAssemble shp vals pal factor).getD (0, "")
  ⟨res.1, res.2⟩

/-- Reassemble a `CompactData.Payload` while substituting `-130` markers directly from `keys`. -/
@[no_expose] def streamPricedKeys (factor : Nat) (keys : List Nat) (palette shape amounts : CompactStream.Payload) :
    Exact.Certificate.CompactData.Payload :=
  let res := (do
    let pal ← palette.decode
    let shp ← shape.decode
    let vals ← amounts.decode
    compactAssembleKeys shp vals pal (keys.toArray.map Int.ofNat) factor).getD (0, "")
  ⟨res.1, res.2⟩

/-- Convert any raw `CompactStream.Payload` integer stream directly to `CompactData.Payload`. -/
@[no_expose] def streamArrayPayload (stream : CompactStream.Payload) : Exact.Certificate.CompactData.Payload :=
  let res := match stream.decode with
    | none => (0, "")
    | some arr => compactPayloadOfArray arr
  ⟨res.1, res.2⟩

end DiskCovering.N28.Lower.Energy.Area.CompactLedger
