module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Model

@[expose] public section

/-! CompactData decoder for `B16.EdgeEnvelope` planes and strips. -/

namespace DiskCovering.N25.Lower.B16.EdgeEnvelope.Codec

open _root_.DiskCovering

private def readRat : Exact.Certificate.CompactStream.Reader ℚ := fun c => do
  let (n, c) ← Exact.Certificate.CompactStream.readInt c
  if n = 0 then return (0, c)
  else
    let (d, c) ← Exact.Certificate.CompactStream.readNat c
    if d = 0 then none else return ((n : ℚ) / (d : ℚ), c)

private def readBounds : Exact.Certificate.CompactStream.Reader Exact.Interval.Bounds := fun c => do
  let (lo, c) ← readRat c
  let (hi, c) ← readRat c
  return (⟨lo, hi⟩, c)

private def readTangent : Exact.Certificate.CompactStream.Reader DiskCovering.N25.Lower.Energy.RadialPlane.Certificate := fun c => do
  let (anchor, c) ← readRat c
  let (turnAnchor, c) ← readRat c
  let (intercept, c) ← readRat c
  let (arcPrice, c) ← readRat c
  let (turnPrice, c) ← readRat c
  let (sinAnchor, c) ← readBounds c
  let (cosAnchor, c) ← readBounds c
  let (radialRoot, c) ← readBounds c
  let (sinTurn, c) ← readBounds c
  let (cosTurn, c) ← readBounds c
  let (lensRoot, c) ← readBounds c
  return (⟨anchor, turnAnchor, intercept, arcPrice, turnPrice,
    sinAnchor, cosAnchor, radialRoot, sinTurn, cosTurn, lensRoot⟩, c)

private def readStrip : Exact.Certificate.CompactStream.Reader Strip := fun c => do
  let (right, c) ← readRat c
  let (mult, c) ← readRat c
  let (tan, c) ← readTangent c
  let (sinA, c) ← readBounds c
  let (cosA, c) ← readBounds c
  let (cotB, c) ← readRat c
  return (⟨right, mult, tan, sinA, cosA, cotB⟩, c)

private def readPlane : Exact.Certificate.CompactStream.Reader Plane := fun c => do
  let (p, c) ← readRat c
  let (m, c) ← readRat c
  let (b, c) ← readRat c
  let (strips, c) ← Exact.Certificate.CompactStream.readList readStrip c
  return (⟨p, m, b, strips⟩, c)

@[no_expose] def decodePlanes (p : Exact.Certificate.CompactStream.Payload) : Array Plane :=
  ((Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readPlane)).getD []).toArray

def defaultPlane : Plane := ⟨0, 0, 0, []⟩

end DiskCovering.N25.Lower.B16.EdgeEnvelope.Codec
