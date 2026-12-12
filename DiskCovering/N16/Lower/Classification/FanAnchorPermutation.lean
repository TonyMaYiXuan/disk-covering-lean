module

public import DiskCovering.N16.Lower.Classification.FanRodMapData
meta import DiskCovering.N16.Lower.Classification.FanRodMapData
public import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
meta import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Checked inverse anchor numbering and composition of the two boundary
dihedral maps. The check uses the existing fan rows, not another case table. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

def fanAnchorPreimage (B rotation : ℕ) (reverse : Bool) (i : ℕ) : ℕ :=
  if reverse then (rotation+B-1-i)%B else (i+B-rotation)%B

def fanReverseCompose (a b : Bool) : Bool := if a then !b else b

def fanRowAnchorCheck (row : FanRow) : Bool :=
  match row.witness with
  | .negative _ => true
  | .model m =>
      decide (m.rotation < row.key.boundary) &&
      (List.range row.key.boundary).all fun i =>
        decide (fanInverseNode row.key m i =
          fanAnchorPreimage row.key.boundary m.rotation m.reverse i)

private def runtimeFanRows := compiledBody% fanCertificateRows

theorem fanAnchorRows_checked : fanCertificateRows.all fanRowAnchorCheck = true := by
  change runtimeFanRows.all fanRowAnchorCheck = true
  native_decide

theorem fanAnchorPreimage_of_row (row : FanRow) (m : FanMap)
    (hrow : row ∈ fanCertificateRows) (hmodel : row.witness = .model m) :
    m.rotation < row.key.boundary ∧
      ∀ i < row.key.boundary, fanInverseNode row.key m i =
        fanAnchorPreimage row.key.boundary m.rotation m.reverse i := by
  have h := (List.all_eq_true.mp fanAnchorRows_checked) row hrow
  simp only [fanRowAnchorCheck, hmodel, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  exact h

/-- All 11/12-point rotations and reflections compose to one such map. -/
def fanAnchorCompositionCheck (B : ℕ) : Bool :=
  (List.range B).all fun start => (List.range B).all fun rotation =>
    (List.range B).all fun i => [false, true].all fun sourceReverse =>
      [false, true].all fun mapReverse =>
        let r := fanAnchorPreimage B rotation mapReverse
        let newStart := cyclicTurnIndex B start (r 0) sourceReverse
        decide (cyclicTurnIndex B start (r i) sourceReverse =
          cyclicTurnIndex B newStart i (fanReverseCompose sourceReverse mapReverse))

theorem fanAnchorComposition11 : fanAnchorCompositionCheck 11 = true := by
  native_decide

theorem fanAnchorComposition12 : fanAnchorCompositionCheck 12 = true := by
  native_decide

theorem fanAnchorComposition (B start rotation i : ℕ) (sourceReverse mapReverse : Bool)
    (hB : B = 11 ∨ B = 12) (hs : start < B) (hr : rotation < B) (hi : i < B) :
    cyclicTurnIndex B start (fanAnchorPreimage B rotation mapReverse i) sourceReverse =
      cyclicTurnIndex B
        (cyclicTurnIndex B start (fanAnchorPreimage B rotation mapReverse 0) sourceReverse)
        i (fanReverseCompose sourceReverse mapReverse) := by
  have h : fanAnchorCompositionCheck B = true := by
    rcases hB with rfl | rfl
    · exact fanAnchorComposition11
    · exact fanAnchorComposition12
  simp only [fanAnchorCompositionCheck, List.all_eq_true, List.mem_range] at h
  have hsource : sourceReverse ∈ [false,true] := by cases sourceReverse <;> simp
  have hmap : mapReverse ∈ [false,true] := by cases mapReverse <;> simp
  exact of_decide_eq_true (h start hs rotation hr i hi sourceReverse hsource mapReverse hmap)

end DiskCovering.N16.Lower.Classification
