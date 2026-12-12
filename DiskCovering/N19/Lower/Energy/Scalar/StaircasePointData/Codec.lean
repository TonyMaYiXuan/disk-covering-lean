module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows

@[expose] public section

/-! Compact integer-stream decoder for staircase point-row certificates. -/
namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.Codec

open Exact.Certificate.CompactStream DiskCovering.Exact.Interval
open DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows

private def scale18 : Nat := 1000000000000000000

private def rat18 (n : Int) : ℚ :=
  if n = 0 then 0 else mkRat n scale18

private def readBounds18 : Reader Bounds := fun c => do
  let (lo, c) ← readInt c
  let (d, c) ← readInt c
  return (⟨rat18 lo, rat18 (lo + d)⟩, c)

private def readAngle18 : Reader AngleCertificate := fun c => do
  let (u, c) ← readInt c
  let (trig, c) ← readBounds18 c
  return (⟨rat18 u, trig⟩, c)

private def readExtra18 : Reader AngleCertificate := fun c => do
  let (tag, c) ← readNat c
  if tag = 0 then
    return (⟨0, ⟨0, 0⟩⟩, c)
  else
    readAngle18 c

private def readCircle18 : Reader CircleCertificate := fun c => do
  let (tag, c) ← readNat c
  if tag = 0 then
    return (⟨1, ⟨0, ⟨0, 0⟩⟩⟩, c)
  else if tag = 1 then
    let (u, c) ← readInt c
    let (trig, c) ← readBounds18 c
    let q := rat18 u
    return (⟨q, ⟨q, trig⟩⟩, c)
  else
    let (u, c) ← readInt c
    let (ang, c) ← readAngle18 c
    return (⟨rat18 u, ang⟩, c)

private def readCore18 : Reader CoreCertificate := fun c => do
  let (sine, c) ← readBounds18 c
  let (cosine, c) ← readBounds18 c
  let (root, c) ← readBounds18 c
  let (invRoot, c) ← readBounds18 c
  let (radial, c) ← readBounds18 c
  let (velocity, c) ← readBounds18 c
  return (⟨sine, cosine, root, invRoot, radial, velocity⟩, c)

private def readTerm18 : Reader TermCertificate := fun c => do
  let (argument, c) ← readBounds18 c
  let (invArgument, c) ← readBounds18 c
  let (root, c) ← readBounds18 c
  let (invRoot, c) ← readBounds18 c
  let (ratio, c) ← readBounds18 c
  let (sl, c) ← readBounds18 c
  let (value, c) ← readAngle18 c
  return (⟨argument, invArgument, root, invRoot, ratio, sl, value⟩, c)

private def readRat : Reader ℚ := fun c => do
  let (num, c) ← readInt c
  let (den, c) ← readNat c
  if den = 0 then none
  else some (if den = 1 then (num : ℚ) else mkRat num den, c)

private def readRow : Reader RowCertificate := fun c => do
  let (core, c) ← readCore18 c
  let (term, c) ← readTerm18 c
  let (extra, c) ← readExtra18 c
  let (left, c) ← readList readCircle18 c
  let (right, c) ← readList readCircle18 c
  let (err, c) ← readRat c
  return (⟨⟨core, term, extra⟩, left, right, err⟩, c)

@[no_expose] def decodeRows (p : Payload) : List RowCertificate :=
  (parse p (readList readRow)).getD []

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.Codec
