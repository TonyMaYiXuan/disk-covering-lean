module

public import DiskCovering.N10.Lower.Classification.ActualCentralGaps
public import DiskCovering.N10.Lower.Classification.Ear.EarDeletionWeights
public import DiskCovering.N10.Lower.Geometry.EarAngleTransport

@[expose] public section

/-!
The actual nine-owner ear branch.

Every surviving label is the explicit filtered original boundary label.
The inner point between two survivors is selected from the proved actual
central-gap vertex theorem. The clockwise table uses the same actual own
arcs and, exactly when an ear is skipped, the omitted label's actual arc.
The weighted deletion identity preserves the full unequal half-arc sum.
All EarGeometry fields are derived; no angle, area, gap, fan, or ears-count
assumption is added to the actual normalized cover and its boundary cycle.
-/

namespace DiskCovering.N10.Lower.Classification.ActualEarGeometry
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.Basic (length vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialFanAngles
open DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Wheel.FiniteWheelArea
open DiskCovering.N10.Lower.Geometry.EarAngleTransport DiskCovering.N10.Lower.Energy.FiniteEarArea
open DiskCovering.N10.Lower.Classification.ActualOuterFaces DiskCovering.N10.Lower.Classification.ActualCentralGaps DiskCovering.N10.Lower.Classification.OuterFaceClassification Ear.EarDeletion Ear.EarDeletionWeights
open scoped BigOperators
noncomputable section

def ears {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9) :=
  earMiddles (outerFaces C hcount)

abbrev count {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9) : ℕ :=
  (survivorOrder (ears C hcount)).length

theorem count_pos {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) : 0 < count C hcount :=
  family_survivor_count_positive (actual_outer_faces_geometry C hcount h)

theorem count_ge_five {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) : 5 ≤ count C hcount := by
  have hc := (family_deletion_counts (actual_outer_faces_geometry C hcount h)).1
  have he := outer_face_count_le_four (actual_outer_faces_geometry C hcount h)
  change 5 ≤ (survivorOrder (earMiddles (outerFaces C hcount))).length
  omega

theorem no_adjacent {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) : NoAdjacent (ears C hcount) :=
  earMiddles_no_adjacent (actual_outer_faces_geometry C hcount h)

def gapPoint {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (i : Fin (count C hcount)) : Point :=
  Classical.choose (central_gap_vertex_exists C hcount h central hlabels
    (label (ears C hcount) i) (label_not_ear (ears C hcount) i))

theorem gapPoint_cells {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (i : Fin (count C hcount)) :
    VoronoiCell centers central (gapPoint C hcount h central hlabels i) ∧
      VoronoiCell centers (outerLabel C hcount (label (ears C hcount) i))
        (gapPoint C hcount h central hlabels i) ∧
      VoronoiCell centers (outerLabel C hcount (label (ears C hcount) (orderNext i)))
        (gapPoint C hcount h central hlabels i) := by
  have hp := Classical.choose_spec (central_gap_vertex_exists C hcount h central hlabels
    (label (ears C hcount) i) (label_not_ear (ears C hcount) i))
  rw [label_orderNext (ears C hcount) (no_adjacent C hcount h)]
  exact hp

def centralFan {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central) :
    CentralFan centers central (count C hcount) (count_pos C hcount h) where
  ring i := outerLabel C hcount (label (ears C hcount) (reverseIndex i))
  ring_injective := (outerLabel_injective C hcount).comp
    ((label_injective (ears C hcount)).comp reverseIndex_bijective.1)
  ring_ne_central i := (hlabels _).1 (C.owner_boundary _)
  vertex i := gapPoint C hcount h central hlabels (previousReversal (count_pos C hcount h) i)
  vertex_cells i := by
    have hp := gapPoint_cells C hcount h central hlabels
      (previousReversal (count_pos C hcount h) i)
    have hnext : orderNext (previousReversal (count_pos C hcount h) i) = reverseIndex i :=
      next_previousReversal (count_pos C hcount h) i
    rw [hnext] at hp
    exact ⟨hp.1, hp.2.2, hp.2.1⟩

def arcStart {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : Point := boundaryPoint (C.turns (cycleIndex C hcount l).castSucc)

def arcEnd {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : Point := C.switch (cycleIndex C hcount l)

def arcMiddle {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : Point := arcMidpoint C (cycleIndex C hcount l)

def arcHalf {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : ℝ := C.halfArc (cycleIndex C hcount l)

theorem arcStart_next {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : arcStart C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next l) = arcEnd C hcount l := by
  unfold arcStart arcEnd
  rw [cycleIndex_next]
  exact (C.switch_eq_next_start (cycleIndex C hcount l)).symm

theorem arcEnd_plus {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : arcEnd C hcount l = arcPlus (arcMiddle C hcount l) (arcHalf C hcount l) :=
  arc_plus_midpoint _ _

theorem arcStart_minus {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (l : Fin 9) : arcStart C hcount l = arcMinus (arcMiddle C hcount l) (arcHalf C hcount l) :=
  arc_minus_midpoint _ _

theorem arcHalf_mem {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) (l : Fin 9) :
    arcHalf C hcount l ∈ Set.Icc (0 : ℝ) (Real.arcsin radius) :=
  ⟨(C.halfArc_pos _).le, C.halfArc_le_arcsin h radius_coarse_bounds.2 _⟩

theorem arcHalf_sum {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9) :
    (∑ l : Fin 9, arcHalf C hcount l) = Real.pi := by
  have hbij : Function.Bijective (cycleIndex C hcount) := by
    constructor
    · intro i j hij
      apply Fin.ext
      have hval : (cycleIndex C hcount i).val = (cycleIndex C hcount j).val :=
        congrArg Fin.val hij
      exact hval
    · intro i
      refine ⟨⟨i.val, by have hi := i.isLt; omega⟩, ?_⟩
      apply Fin.ext
      rfl
  have hs := Equiv.sum_comp (Equiv.ofBijective (cycleIndex C hcount) hbij) C.halfArc
  exact hs.trans C.halfArc_sum

def boundaryData {centers : Fin 10 → Point} (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius) : EarBoundaryData (count C hcount) := by
  classical
  exact {
    left := fun i => arcEnd C hcount (label (ears C hcount) (reverseIndex i))
    right := fun i => arcStart C hcount (label (ears C hcount) (reverseIndex i))
    arcMid := fun i => arcMiddle C hcount (label (ears C hcount) (reverseIndex i))
    halfArc := fun i => arcHalf C hcount (label (ears C hcount) (reverseIndex i))
    gapMid := fun i => if i ∈ clockwiseEars (ears C hcount) (count_pos C hcount h) then
      arcMiddle C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next
        (label (ears C hcount) (previousReversal (count_pos C hcount h) i))) else
      arcStart C hcount (label (ears C hcount) (reverseIndex i))
    gapHalfArc := fun i => if i ∈ clockwiseEars (ears C hcount) (count_pos C hcount h) then
      arcHalf C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next
        (label (ears C hcount) (previousReversal (count_pos C hcount h) i))) else 0
    ears := clockwiseEars (ears C hcount) (count_pos C hcount h) }

theorem clockwise_successor_label {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 9) (h : NormalizedCover centers radius)
    (i : Fin (count C hcount)) :
    label (ears C hcount) (reverseIndex i) =
      skipNext (ears C hcount)
        (label (ears C hcount) (previousReversal (count_pos C hcount h) i)) := by
  have hs := label_orderNext (ears C hcount) (no_adjacent C hcount h)
    (previousReversal (count_pos C hcount h) i)
  have hnext : orderNext (previousReversal (count_pos C hcount h) i) = reverseIndex i :=
    next_previousReversal (count_pos C hcount h) i
  rwa [hnext] at hs

theorem boundaryData_geometry {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 9) (h : NormalizedCover centers radius)
    (central : Fin 10) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central) :
    BoundaryGeometry (centralFan C hcount h central hlabels) (boundaryData C hcount h)
      radius (outerFaces C hcount).card := by
  classical
  have G := actual_outer_faces_geometry C hcount h
  have hsep := no_adjacent C hcount h
  have hq := count_pos C hcount h
  have hzero : (0 : ℝ) ≤ Real.arcsin radius :=
    Real.arcsin_nonneg.mpr (by linarith [radius_coarse_bounds.1])
  have hgaplabels (i : Fin (count C hcount)) :
      label (ears C hcount) (reverseIndex i) =
        if i ∈ clockwiseEars (ears C hcount) hq then
          DiskCovering.N10.Lower.Classification.OuterFaceClassification.next (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next
            (label (ears C hcount) (previousReversal hq i))) else
          DiskCovering.N10.Lower.Classification.OuterFaceClassification.next (label (ears C hcount) (previousReversal hq i)) := by
    rw [clockwise_successor_label C hcount h]
    unfold skipNext
    have hm : i ∈ clockwiseEars (ears C hcount) hq ↔
        DiskCovering.N10.Lower.Classification.OuterFaceClassification.next (label (ears C hcount) (previousReversal hq i)) ∈ ears C hcount := by
      simpa [earIndices] using mem_clockwiseEars (ears C hcount) hq i
    simp only [hm]
  refine {
    ear_count := ?_
    arcMid_unit := ?_
    gapMid_unit := ?_
    own_left := ?_
    own_right := ?_
    gap_left := ?_
    gap_right := ?_
    halfArc_mem := ?_
    gapHalfArc_mem := ?_
    gap_zero := ?_
    arc_sum := ?_
    left_ring := ?_
    right_ring := ?_ }
  · change (clockwiseEars (ears C hcount) hq).card = (outerFaces C hcount).card
    rw [clockwiseEars_card hsep]
    exact (faces_card_eq_earMiddles_card G).symm
  · intro i
    exact boundaryPoint_sqNorm _
  · intro i
    dsimp [boundaryData]
    split_ifs <;> exact boundaryPoint_sqNorm _
  · intro i
    exact arcEnd_plus C hcount _
  · intro i
    exact arcStart_minus C hcount _
  · intro i
    have hl := hgaplabels i
    by_cases hi : i ∈ clockwiseEars (ears C hcount) hq
    · rw [ite_eq_left hi] at hl
      change arcStart C hcount (label (ears C hcount) (reverseIndex i)) = _
      dsimp [boundaryData]
      rw [ite_eq_left hi, ite_eq_left hi, hl, arcStart_next]
      exact arcEnd_plus C hcount _
    · dsimp [boundaryData]
      rw [ite_eq_right hi, ite_eq_right hi]
      simp [arcPlus, vadd, vsmul]
  · intro i
    have hl := hgaplabels i
    by_cases hi : i ∈ clockwiseEars (ears C hcount) hq
    · change arcEnd C hcount
        (label (ears C hcount) (previousReversal hq i)) = _
      dsimp [boundaryData]
      rw [ite_eq_left hi, ite_eq_left hi, ← arcStart_next]
      exact arcStart_minus C hcount _
    · rw [ite_eq_right hi] at hl
      change arcEnd C hcount
        (label (ears C hcount) (previousReversal hq i)) = _
      dsimp [boundaryData]
      rw [ite_eq_right hi, ite_eq_right hi]
      simp only [arcMinus, Real.cos_zero, Real.sin_zero, vsmul, one_mul, zero_mul,
        vsub, sub_zero]
      rw [hl, arcStart_next]
  · intro i
    exact arcHalf_mem C hcount h _
  · intro i
    dsimp [boundaryData]
    split_ifs
    · exact arcHalf_mem C hcount h _
    · exact ⟨le_rfl, hzero⟩
  · intro i hi
    change i ∉ clockwiseEars (ears C hcount) hq at hi
    simp only [boundaryData, ite_eq_right hi]
  · change (∑ i, arcHalf C hcount (label (ears C hcount) (reverseIndex i))) +
        (∑ i, if i ∈ clockwiseEars (ears C hcount) hq then
          arcHalf C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next
            (label (ears C hcount) (previousReversal hq i))) else 0) = Real.pi
    exact (clockwise_arc_sum hsep hq (arcHalf C hcount)).trans (arcHalf_sum C hcount)
  · intro i
    exact cell_distance_le h.covering
      (C.arc_endpoints (cycleIndex C hcount (label (ears C hcount) (reverseIndex i)))).2
  · intro i
    exact cell_distance_le h.covering
      (C.arc_endpoints (cycleIndex C hcount (label (ears C hcount) (reverseIndex i)))).1

/-- Complete actual extraction for every possible nonempty ear branch.
It also constructs a table in the zero-ear case, although that case uses
the sharper strict wheel estimate in the final theorem. -/
theorem exists_ear_geometry {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 9) (h : NormalizedCover centers radius)
    (central : Fin 10) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central) :
    ∃ (q : ℕ) (hq : 0 < q) (D : EarData q), q + (outerFaces C hcount).card = 9 ∧
      EarGeometry D hq radius (outerFaces C hcount).card := by
  let F := centralFan C hcount h central hlabels
  let B := boundaryData C hcount h
  refine ⟨count C hcount, count_pos C hcount h, toEarData F B, ?_, ?_⟩
  · have hc := (family_deletion_counts (actual_outer_faces_geometry C hcount h)).1
    have he := outer_face_count_le_four (actual_outer_faces_geometry C hcount h)
    change (survivorOrder (earMiddles (outerFaces C hcount))).length +
      (outerFaces C hcount).card = 9
    omega
  · exact toEarGeometry F B h (by have hq := count_ge_five C hcount h; omega)
      (boundaryData_geometry C hcount h central hlabels)

end
end DiskCovering.N10.Lower.Classification.ActualEarGeometry
