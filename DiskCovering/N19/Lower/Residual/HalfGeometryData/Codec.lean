module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry

@[expose] public section

/-! Shared row-semantics plan and compact integer-stream decoder for half-geometry certificates. -/
namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec

open Exact.Certificate.CompactStream DiskCovering.Exact.Interval DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate

private def zeroBounds : Bounds := ⟨0, 0⟩
private def zeroPoint : TrigPoint := ⟨zeroBounds, zeroBounds⟩

@[no_expose] def defaultCertificate : Certificate where
  trig := ⟨zeroPoint, zeroPoint, zeroBounds, zeroBounds⟩
  offset := zeroBounds
  sectorFirst := zeroPoint
  sectorLast := zeroPoint

def defaultPlan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan where
  leTags := #[
    .coordinateUpper 0 0, .coordinateLower 0 0, .coordinateNorm 0, .normUpper 0, .normLower 0,
    .coordinateUpper 1 0, .coordinateLower 1 0, .coordinateUpper 1 1, .coordinateLower 1 1,
    .coordinateNorm 1, .normUpper 1, .normLower 1,
    .coordinateUpper 2 0, .coordinateLower 2 0, .coordinateUpper 2 1, .coordinateLower 2 1,
    .coordinateNorm 2, .normUpper 2, .normLower 2,
    .uwUpper, .uwLower, .rod 0, .rod 1, .rod 2, .rod 3, .rod 4, .rod 5, .opposite, .vLower,
    .projectionLower, .projectionUpper, .sideUpper, .sideLower, .sectorNorm,
    .supportLower 0, .supportLower 1, .supportLower 2,
    .trace 0, .trace 1, .trace 2, .trace 3, .trace 4, .trace 5, .trace 6, .trace 7, .trace 8] ++
    (Array.ofFn (fun i : Fin 45 => DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.LeTag.capacity 0 i.val)) ++
    (Array.ofFn (fun i : Fin 45 => DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.LeTag.capacity 1 i.val)) ++
    (Array.ofFn (fun i : Fin 45 => DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.LeTag.capacity 2 i.val))
  eqTags := #[
    .basis0, .basis1, .orthogonal, .coordinate 0 1, .unitFirst, .unitSecond, .equalDistance]

private def rat9 (n : Int) : ℚ :=
  if n = 0 then 0 else mkRat n 1000000000

private def readBounds9 : Reader Bounds := fun c => do
  let (lo, c) ← readInt c
  let (d, c) ← readInt c
  return (⟨rat9 lo, rat9 (lo + d)⟩, c)

private def readPoint9 : Reader TrigPoint := fun c => do
  let (cosB, c) ← readBounds9 c
  let (sinB, c) ← readBounds9 c
  return (⟨cosB, sinB⟩, c)

private def readCert : Reader Certificate := fun c => do
  let (first, c) ← readPoint9 c
  let (last, c) ← readPoint9 c
  let (cosB, c) ← readBounds9 c
  let (sinB, c) ← readBounds9 c
  let (off, c) ← readBounds9 c
  let (secF, c) ← readPoint9 c
  let (secL, c) ← readPoint9 c
  return ({
    trig := ⟨first, last, cosB, sinB⟩
    offset := off
    sectorFirst := secF
    sectorLast := secL }, c)

@[no_expose] def decodeBlock (p : Payload) : Array Certificate :=
  (parse p (readArray readCert)).getD #[]

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon.Codec
