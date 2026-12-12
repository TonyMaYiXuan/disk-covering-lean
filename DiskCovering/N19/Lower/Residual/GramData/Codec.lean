module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Compact integer-stream decoder for Gram-dual certificates and source geometry. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

open Exact.Certificate.CompactStream DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.SourceModel

structure DecodedHalf where
  boxLower : Fin 3 → ℚ
  boxUpper : Fin 3 → ℚ
  leWeight : Array ℚ
  eqWeight : Array ℚ
  lower : Array ℚ
  pivots : Fin 9 → ℚ
  geometry : GeometryData

private def emptyGeom : GeometryData where
  coordinateLower := fun _ _ => 0
  coordinateUpper := fun _ _ => 0
  normLower := fun _ => 0
  normUpper := fun _ => 0
  uwLower := 0
  uwUpper := 0
  normal := fun _ => 0
  cosineLower := 0
  projectionLower := 0
  projectionUpper := 0
  tangentUpper := 0
  vNormUpper := 0
  rUpper := 0
  sUpper := 0

@[no_expose] def defaultHalf : DecodedHalf where
  boxLower := fun _ => 0
  boxUpper := fun _ => 0
  leWeight := #[]
  eqWeight := #[]
  lower := #[]
  pivots := fun _ => 0
  geometry := emptyGeom

def mkInput (leaf : Fin 217) (role : Fin 3) (kind : Kind) (upper : ℚ)
    (rows : Rows) (h : DecodedHalf) : Input where
  leaf := leaf
  role := role
  boxLower := h.boxLower
  boxUpper := h.boxUpper
  kind := kind
  rows := rows
  certificate := {
    leWeight := fun i => h.leWeight.getD i.val 0
    eqWeight := fun i => h.eqWeight.getD i.val 0
    lower := fun i j => h.lower.getD (i.val * 9 + j.val) 0
    pivots := h.pivots
    upper := upper }

private def readRatPrev (prevDen : Nat) (c : Cursor) : Option (ℚ × Nat × Cursor) := do
  let (num, c) ← readInt c
  let (d, c) ← readNat c
  let den := if d = 0 then prevDen else d
  if den = 0 then none
  else
    let q : ℚ := if den = 1 then (num : ℚ) else mkRat num den
    return (q, den, c)

private def readRatArrayAux : Nat → Nat → Cursor → Array ℚ → Option (Array ℚ × Nat × Cursor)
  | 0, prevDen, c, acc => some (acc, prevDen, c)
  | n + 1, prevDen, c, acc => do
      let (q, den, c) ← readRatPrev prevDen c
      readRatArrayAux n den c (acc.push q)

private def readRatArray (n : Nat) (prevDen : Nat) (c : Cursor) :
    Option (Array ℚ × Nat × Cursor) :=
  readRatArrayAux n prevDen c (Array.mkEmpty n)

private def readSparseAux (useDelta : Bool) :
    Nat → Nat → Nat → Cursor → Array ℚ → Option (Array ℚ × Cursor)
  | 0, _, _, c, arr => some (arr, c)
  | n + 1, prevIdx, prevDen, c, arr => do
      let (step, c) ← readNat c
      let idx := if useDelta then prevIdx + step else step
      let (q, den, c) ← readRatPrev prevDen c
      if h : idx < arr.size then
        readSparseAux useDelta n idx den c (arr.set idx q h)
      else none

private def initLower : Array ℚ := Id.run do
  let mut a := Array.replicate 81 (0 : ℚ)
  for i in List.finRange 9 do
    a := a.set! (i.val * 9 + i.val) 1
  return a

private def readHalf (c : Cursor) : Option (DecodedHalf × Cursor) := do
  let (boxLo, d, c) ← readRatArray 3 1 c
  let (boxHi, _, c) ← readRatArray 3 d c
  let (leCnt, c) ← readNat c
  let (leW, c) ← readSparseAux true leCnt 0 1 c (Array.replicate 181 0)
  let (eqW, _, c) ← readRatArray 7 1 c
  let (lowCnt, c) ← readNat c
  let (low, c) ← readSparseAux false lowCnt 0 1 c initLower
  let (piv, _, c) ← readRatArray 9 1 c
  let (g, _, c) ← readRatArray 29 1 c
  let geom : GeometryData := {
    coordinateLower := fun j a => g.getD (j.val * 2 + a.val) 0
    coordinateUpper := fun j a => g.getD (6 + j.val * 2 + a.val) 0
    normLower := fun j => g.getD (12 + j.val) 0
    normUpper := fun j => g.getD (15 + j.val) 0
    uwLower := g.getD 18 0
    uwUpper := g.getD 19 0
    normal := fun a => g.getD (20 + a.val) 0
    cosineLower := g.getD 22 0
    projectionLower := g.getD 23 0
    projectionUpper := g.getD 24 0
    tangentUpper := g.getD 25 0
    vNormUpper := g.getD 26 0
    rUpper := g.getD 27 0
    sUpper := g.getD 28 0 }
  return ({
    boxLower := fun i => boxLo.getD i.val 0
    boxUpper := fun i => boxHi.getD i.val 0
    leWeight := leW
    eqWeight := eqW
    lower := low
    pivots := fun i => piv.getD i.val 0
    geometry := geom }, c)

@[no_expose] def decodeBlock (p : Payload) : Array DecodedHalf :=
  (parse p (readArray readHalf)).getD #[]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec
