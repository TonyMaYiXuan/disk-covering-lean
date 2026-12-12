module

public import DiskCovering.N23.Root.Constants

@[expose] public section

/-! Literal terminal-area sources.  A face is one common witness for its
three center labels.  The source stores the actual (possibly partial) face
list, so a common subnet never silently acquires omitted central faces. -/

namespace DiskCovering.N23.Lower.Certificates.AreaCertificate
open Root (areaLowerFloor)

abbrev Face := ℕ × ℕ × ℕ

structure Source where
  boundary : ℕ
  centers : ℕ
  faces : List Face
  deriving DecidableEq, Repr

/-- Original JSON order: two owner rods per anchor, then three rods per
face, with one shared node for the whole face. -/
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
  decide ((s.boundary = 14 ∨ s.boundary = 15) ∧
    s.boundary ≤ s.centers ∧ s.centers ≤ 23 ∧ s.faces.Nodup) &&
  (s.faces.all fun t => decide
    (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < s.centers)) &&
  (s.rods.all fun e => decide
    (e.1 < s.nodeCount ∧ e.2 < s.nodeCount ∧ e.1 ≠ e.2))

structure AreaData where
  grid : ℕ
  rodUnits : List ℕ
  anchorUnits : List ℤ
  /-- Coefficient c in A + (c/4) sum of squared cycle edges. -/
  chordPrice : ℚ
  claimedMargin : ℚ
  /-- Exact elimination order; isolated free nodes are skipped. -/
  pivots : List ℕ
  deriving DecidableEq, Repr

structure Record where
  key : String
  source : Source
  area : AreaData
  deriving DecidableEq, Repr

def next {b : ℕ} (i : Fin b) : Fin b :=
  ⟨(i.val + 1) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def anchorIndex (s : Source) : Fin s.boundary ↪ Fin s.nodeCount where
  toFun i := ⟨i.val, i.isLt.trans_le (by unfold Source.nodeCount; omega)⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin s.nodeCount => k.val) h)

def lowerBound (a : AreaData) : ℚ :=
  if a.chordPrice = 0 then areaLowerFloor else 3425388 / 10^6

end DiskCovering.N23.Lower.Certificates.AreaCertificate
