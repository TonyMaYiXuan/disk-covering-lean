module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

/-! Pure source identities for the supplied N23 residual records.  `faces`
is reconstructed from the original fan and central-face fields before rods
or weights are consumed.  This module does not assert a topology census. -/

namespace DiskCovering.N23.Lower.Residual
open Root (gapCap)
open Geometry.Basic (length)

abbrev Face := ℕ × ℕ × ℕ

def normalizeFace (t : Face) : Face :=
  let lo := min t.1 (min t.2.1 t.2.2)
  let hi := max t.1 (max t.2.1 t.2.2)
  (lo, t.1 + t.2.1 + t.2.2 - lo - hi, hi)

def faceKey (base : ℕ) (t : Face) : ℕ :=
  (t.1 * base + t.2.1) * base + t.2.2

def canonicalFaces (base : ℕ) (faces : List Face) : List Face :=
  ((faces.map normalizeFace).eraseDups).mergeSort
    (fun a b => faceKey base a ≤ faceKey base b)

structure Source where
  /-- 0,1,2 are the three B14 sections; 3,4,5,6 the four B15 sections. -/
  «section» : ℕ
  sourceIndex : ℕ
  boundary : ℕ
  centers : ℕ
  fans : List ℕ
  offset : ℕ
  centralFaces : List Face
  deriving DecidableEq, Repr

def Source.hasOuterEar (s : Source) : Bool := s.section == 2

def Source.outerIndex (s : Source) (j : ℕ) : ℕ :=
  if s.hasOuterEar then
    let k := (j + 13 - s.offset) % 13
    if k = 0 then 0 else k + 1
  else j % s.boundary

def Source.faces (s : Source) : List Face :=
  let annulus := (List.range 7).flatMap fun i =>
    let start := (s.fans.take i).sum
    let count := s.fans.getD i 0
    let fan := (List.range count).map fun j =>
      (s.boundary + i, s.outerIndex (start + j), s.outerIndex (start + j + 1))
    fan ++ [(s.boundary + i, s.boundary + (i + 1) % 7,
      s.outerIndex (start + count))]
  let central := s.centralFaces.map fun t =>
    (s.boundary + t.1, s.boundary + t.2.1, s.boundary + t.2.2)
  canonicalFaces s.centers
    (annulus ++ central ++ if s.hasOuterEar then [(0, 1, 2)] else [])

/-- Anchors occupy `0..boundary-1`, followed by the actual centers and one
shared witness per normalized source face.  This is the JSON rod order. -/
def Source.rods (s : Source) : List (ℕ × ℕ) :=
  ((List.range s.boundary).flatMap fun i =>
    [(i, s.boundary + i), (i, s.boundary + (i + 1) % s.boundary)]) ++
  ((s.faces.zipIdx).flatMap fun p =>
    let v := s.boundary + s.centers + p.2
    [(v, s.boundary + p.1.1), (v, s.boundary + p.1.2.1),
      (v, s.boundary + p.1.2.2)])

def Source.nodeCount (s : Source) : ℕ :=
  s.boundary + s.centers + s.faces.length

def Source.check (s : Source) : Bool :=
  decide (s.section < 7 ∧ (s.boundary = 14 ∨ s.boundary = 15) ∧
    s.boundary + 7 ≤ s.centers ∧ s.centers ≤ 23 ∧
    s.fans.length = 7 ∧ s.fans.sum = s.boundary - (if s.hasOuterEar then 1 else 0)) &&
  (s.fans.all fun f => decide (f ≤ 4)) &&
  (s.centralFaces.all fun t => decide
    (t.1 < s.centers - s.boundary ∧ t.2.1 < s.centers - s.boundary ∧
      t.2.2 < s.centers - s.boundary ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) &&
  decide ((!s.hasOuterEar = true ∧ s.offset = 0) ∨
    (s.hasOuterEar = true ∧ s.boundary = 14 ∧
      s.offset < s.fans.getD 0 0 ∧ s.fans.getD 0 0 ≤ 2)) &&
  (s.rods.all fun e => decide (e.1 < s.nodeCount ∧ e.2 < s.nodeCount ∧ e.1 ≠ e.2))

structure AreaData where
  grid : ℕ
  rodUnits : List ℕ
  anchorUnits : List ℤ
  claimedMargin : ℚ
  deriving DecidableEq, Repr

/-- One physical short-window witness. `wrap` records the original cut.
The safe-window check, rather than cyclic index distance alone, decides
whether the short-arc implication is available. -/
structure WindowData where
  source : ℕ
  target : ℕ
  span : ℕ
  steps : ℕ
  path : List ℕ
  capNumerator : ℕ
  wrap : ℕ
  deriving DecidableEq, Repr

def angleDenominator : ℕ := 10^10

def capNumerator (steps : ℕ) : ℕ :=
  if steps = 2 then 804154286 else
  if steps = 4 then 1666326900 else
  if steps = 6 then 2698798198 else
  if steps = 8 then 4938788813 else 0

def WindowData.toWindow (w : WindowData) : Geometry.Rod.RodAngleCertificate.Window where
  start := (w.source : ℤ)
  span := w.span
  steps := w.steps
  path := w.path
  cap := (w.capNumerator : ℚ) / angleDenominator

def WindowData.toEdge (w : WindowData) : Exact.Root.IntegerDifferenceClosure.Edge where
  source := w.source
  target := w.target
  weight := (w.capNumerator : ℤ) - (w.wrap : ℤ) * angleDenominator

def WindowData.check (s : Source) (w : WindowData) : Bool :=
  decide (w.source < s.boundary ∧ w.target < s.boundary ∧
    0 < w.span ∧ w.span < s.boundary ∧ w.wrap ≤ 1 ∧
    w.source + w.span = w.target + w.wrap * s.boundary ∧
    (w.steps = 2 ∨ w.steps = 4 ∨ w.steps = 6 ∨ w.steps = 8) ∧
    w.capNumerator = Residual.capNumerator w.steps) &&
  Geometry.Rod.RodAngleCertificate.pathCheck s.rods w.steps w.source w.target w.path &&
  decide ((w.span : ℚ) * gapCap < 1 - (w.capNumerator : ℚ) / angleDenominator)

structure Record where
  source : Source
  /-- `true` selects the area payload; `false` selects the guarded DBM. -/
  isArea : Bool
  area : AreaData
  windows : List WindowData
  deriving DecidableEq, Repr

namespace Decode

open Exact.Certificate.CompactData

def face : Reader Face := fun c => do
  let (a, c) ← readNat c
  let (b, c) ← readNat c
  let (d, c) ← readNat c
  return ((a, b, d), c)

def rat : Reader ℚ := fun c => do
  let (a, c) ← readInt c
  let (b, c) ← readNat c
  if b = 0 then none else return ((a : ℚ) / b, c)

def source : Reader Source := fun c => do
  let (sectionId, c) ← readNat c
  let (sourceIndex, c) ← readNat c
  let (boundary, c) ← readNat c
  let (centers, c) ← readNat c
  let (fans, c) ← readList readNat c
  let (offset, c) ← readNat c
  let (centralFaces, c) ← readList face c
  return (⟨sectionId, sourceIndex, boundary, centers, fans, offset, centralFaces⟩, c)

def area : Reader AreaData := fun c => do
  let (grid, c) ← readNat c
  let (rodUnits, c) ← readList readNat c
  let (anchorUnits, c) ← readList readInt c
  let (margin, c) ← rat c
  return (⟨grid, rodUnits, anchorUnits, margin⟩, c)

def window : Reader WindowData := fun c => do
  let (source, c) ← readNat c
  let (target, c) ← readNat c
  let (span, c) ← readNat c
  let (steps, c) ← readNat c
  let (path, c) ← readList readNat c
  let (cap, c) ← readNat c
  let (wrap, c) ← readNat c
  return (⟨source, target, span, steps, path, cap, wrap⟩, c)

def record : Reader Record := fun c => do
  let (s, c) ← source c
  let (tag, c) ← readNat c
  if tag = 1 then
    let (a, c) ← area c
    return (⟨s, true, a, []⟩, c)
  else if tag = 0 then
    let (ws, c) ← readList window c
    return (⟨s, false, ⟨1, [], [], 0⟩, ws⟩, c)
  else none

def rows (p : Exact.Certificate.CompactData.Payload) : Option (List Record) :=
  Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList record)

end Decode
end DiskCovering.N23.Lower.Residual
