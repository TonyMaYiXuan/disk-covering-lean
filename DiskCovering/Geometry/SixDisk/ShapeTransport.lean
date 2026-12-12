module

public import DiskCovering.Geometry.SixDisk.RodModel
public import DiskCovering.Geometry.SixDisk.BoundaryRods
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

/-! Canonical cyclic transport of the centers, lifted angles, and witnesses
of one actual six-owner boundary and its face family. -/
namespace DiskCovering.Geometry.SixDisk
open DiskCovering.Geometry.Circle (mirror sqDist_mirror)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.SixDisk.FiniteShapes
noncomputable section

private def oriented (reversed : Bool) (p : Point) : Point :=
  if reversed then mirror p else p

private theorem oriented_sqDist (reversed : Bool) (p q : Point) :
    sqDist (oriented reversed p) (oriented reversed q) = sqDist p q := by
  cases reversed
  · rfl
  · exact sqDist_mirror p q

private theorem boundaryPoint_neg (u : ℝ) :
    boundaryPoint (-u) = mirror (boundaryPoint u) := by
  simp [boundaryPoint, mirror, mul_neg, Real.cos_neg, Real.sin_neg]

private def liftedTurns (t : Fin 7 → ℝ) (offset : Fin 6)
    (reversed : Bool) : Fin 7 → ℝ :=
  if reversed then
    match offset.val with
    | 0 => ![-t 0, -t 5 + 1, -t 4 + 1, -t 3 + 1, -t 2 + 1, -t 1 + 1, -t 0 + 1]
    | 1 => ![-t 1, -t 0, -t 5 + 1, -t 4 + 1, -t 3 + 1, -t 2 + 1, -t 1 + 1]
    | 2 => ![-t 2, -t 1, -t 0, -t 5 + 1, -t 4 + 1, -t 3 + 1, -t 2 + 1]
    | 3 => ![-t 3, -t 2, -t 1, -t 0, -t 5 + 1, -t 4 + 1, -t 3 + 1]
    | 4 => ![-t 4, -t 3, -t 2, -t 1, -t 0, -t 5 + 1, -t 4 + 1]
    | _ => ![-t 5, -t 4, -t 3, -t 2, -t 1, -t 0, -t 5 + 1]
  else
    match offset.val with
    | 0 => ![t 1, t 2, t 3, t 4, t 5, t 6, t 1 + 1]
    | 1 => ![t 2, t 3, t 4, t 5, t 6, t 1 + 1, t 2 + 1]
    | 2 => ![t 3, t 4, t 5, t 6, t 1 + 1, t 2 + 1, t 3 + 1]
    | 3 => ![t 4, t 5, t 6, t 1 + 1, t 2 + 1, t 3 + 1, t 4 + 1]
    | 4 => ![t 5, t 6, t 1 + 1, t 2 + 1, t 3 + 1, t 4 + 1, t 5 + 1]
    | _ => ![t 6, t 1 + 1, t 2 + 1, t 3 + 1, t 4 + 1, t 5 + 1, t 6 + 1]

private def edgeIndex (offset : Fin 6) (reversed : Bool) (i : Fin 6) : Fin 6 :=
  if reversed then relabel offset reversed (i+1) else relabel offset reversed i

private theorem edge_next_forward (offset i : Fin 6) :
    edgeIndex offset false i + 1 = relabel offset false (i+1) := by
  fin_cases offset <;> fin_cases i <;> decide +kernel

private theorem edge_next_reverse (offset i : Fin 6) :
    edgeIndex offset true i + 1 = relabel offset true i := by
  fin_cases offset <;> fin_cases i <;> decide +kernel

private theorem liftedTurns_period (t : Fin 7 → ℝ) (offset : Fin 6)
    (reversed : Bool) (_hperiod : t 6 = t 0 + 1) :
    liftedTurns t offset reversed 6 = liftedTurns t offset reversed 0 + 1 := by
  fin_cases offset <;> cases reversed <;>
    norm_num [liftedTurns]

private theorem liftedTurns_gap (t : Fin 7 → ℝ) (offset : Fin 6)
    (reversed : Bool) (hperiod : t 6 = t 0 + 1) (i : Fin 6) :
    liftedTurns t offset reversed i.succ - liftedTurns t offset reversed i.castSucc =
      t (relabel offset reversed (i+1)).succ -
        t (relabel offset reversed (i+1)).castSucc := by
  fin_cases offset <;> cases reversed <;> fin_cases i <;>
    norm_num [liftedTurns, relabel, Matrix.cons_val, Fin.add_def, Fin.sub_def,
      Fin.neg_def, Fin.val_neg', Fin.ofNat, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;>
    linarith

private theorem liftedTurns_point (t : Fin 7 → ℝ) (offset : Fin 6)
    (reversed : Bool) (hperiod : t 6 = t 0 + 1) (i : Fin 6) :
    boundaryPoint (liftedTurns t offset reversed i.castSucc) =
      oriented reversed (boundaryPoint (t (edgeIndex offset reversed i).succ)) := by
  fin_cases offset <;> cases reversed <;> fin_cases i <;>
    simp [liftedTurns, edgeIndex, relabel, oriented, hperiod,
      boundaryPoint_period_one, boundaryPoint_neg, Matrix.cons_val, Fin.add_def,
      Fin.sub_def, Fin.neg_def, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]

private def canonicalCenter {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (offset : Fin 6) (reversed : Bool) (i : Fin 6) : Point :=
  oriented reversed (centers (cycleLabelEquiv C hcount (relabel offset reversed i)))

private def canonicalAngle {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (offset : Fin 6) (reversed : Bool) (i : Fin 7) : ℝ :=
  2 * Real.pi * liftedTurns (cut C hcount) offset reversed i

private theorem switch_eq_cut {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6) (i : Fin 6) :
    C.switch (index C hcount i) = boundaryPoint (cut C hcount i.succ) := by
  have hs : (index C hcount i).succ =
      Fin.cast (by omega : 7 = C.count+1) i.succ := by
    apply Fin.ext
    simp [index]
  simp only [Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch, cut, ← hs]

private theorem canonicalAngle_point {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (offset : Fin 6) (reversed : Bool) (i : Fin 6) :
    anglePoint (canonicalAngle C hcount offset reversed i.castSucc) =
      oriented reversed (C.switch (index C hcount (edgeIndex offset reversed i))) := by
  rw [switch_eq_cut]
  change boundaryPoint (liftedTurns (cut C hcount) offset reversed i.castSucc) = _
  exact liftedTurns_point (cut C hcount) offset reversed (cut_period C hcount) i

private theorem canonicalAngle_gap {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (offset : Fin 6) (reversed : Bool) (i : Fin 6) :
    canonicalAngle C hcount offset reversed i.succ -
        canonicalAngle C hcount offset reversed i.castSucc =
      2 * arc C hcount (relabel offset reversed (i+1)) := by
  dsimp only [canonicalAngle]
  rw [← mul_sub, liftedTurns_gap _ _ _ (cut_period C hcount), arc_eq_cut]
  ring

private theorem switch_rods {centers : Fin 6 → Point} {σ : ℝ}
    (hc : covers 6 centers σ) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) :
    sqDist (C.switch (index C hcount i)) (centers (cycleLabelEquiv C hcount i)) ≤ σ^2 ∧
    sqDist (C.switch (index C hcount i)) (centers (cycleLabelEquiv C hcount (i+1))) ≤ σ^2 := by
  have hleft := cell_distance_le hc (C.switch_cells (index C hcount i)).1
  have hright := cell_distance_le hc (C.switch_cells (index C hcount i)).2
  have hnext : C.next (index C hcount i) = index C hcount (i+1) :=
    (cast_next C hcount i).symm
  rw [hnext] at hright
  exact ⟨by simpa [cycleLabelEquiv_apply, index] using hleft,
    by simpa [cycleLabelEquiv_apply, index] using hright⟩

private def canonicalBoundaryRods {centers : Fin 6 → Point} {R σ : ℝ}
    (hc : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (hcap : ∀ i, C.halfArc i ≤ Real.arcsin R)
    (offset : Fin 6) (reversed : Bool) : BoundaryRods R σ where
  center := canonicalCenter C hcount offset reversed
  angle := canonicalAngle C hcount offset reversed
  radius_nonneg := hc.1
  cycle := by
    have hp := liftedTurns_period (cut C hcount) offset reversed (cut_period C hcount)
    dsimp only [canonicalAngle]
    rw [hp]
    ring
  gap_pos := by
    intro i
    rw [canonicalAngle_gap]
    exact mul_pos (by norm_num) (C.halfArc_pos _)
  gap_le := by
    intro i
    rw [canonicalAngle_gap]
    exact mul_le_mul_of_nonneg_left (hcap _) (by norm_num)
  rod_left := by
    intro i
    rw [canonicalAngle_point]
    dsimp only [canonicalCenter]
    rw [oriented_sqDist]
    have hs := switch_rods hc C hcount (edgeIndex offset reversed i)
    cases reversed
    · exact hs.1
    · rw [edge_next_reverse] at hs
      exact hs.2
  rod_right := by
    intro i
    rw [canonicalAngle_point]
    dsimp only [canonicalCenter]
    rw [oriented_sqDist]
    have hs := switch_rods hc C hcount (edgeIndex offset reversed i)
    cases reversed
    · rw [edge_next_forward] at hs
      exact hs.2
    · exact hs.1

/-- A canonical face still has one actual common point for the same
canonical physical centers.  The only transformation is a simultaneous
reflection when the cyclic labels have been reversed. -/
private theorem canonical_face_rods {centers : Fin 6 → Point} {R σ : ℝ}
    (h : NormalizedCover centers R) (hc : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (offset : Fin 6) (reversed : Bool) (shape : Family)
    (hshape : cycleFaces C hcount = relabelFamily shape offset reversed)
    (f : Face) (hf : f ∈ shape) :
    ∃ q : Point, ∀ i ∈ f,
      sqDist q (canonicalCenter C hcount offset reversed i) ≤ σ^2 := by
  classical
  let imageFace := f.image (relabel offset reversed)
  have himage : imageFace ∈ cycleFaces C hcount := by
    rw [hshape]
    exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  obtain ⟨q, hq⟩ := face_rods h hc C hcount imageFace himage
  refine ⟨oriented reversed q, ?_⟩
  intro i hi
  dsimp only [canonicalCenter]
  rw [oriented_sqDist]
  apply hq (relabel offset reversed i)
  exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem fan_rods_of_actual_shape {centers : Fin 6 → Point} {R σ : ℝ}
    (h : NormalizedCover centers R) (hc : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (hcap : ∀ i, C.halfArc i ≤ Real.arcsin R)
    (offset : Fin 6) (reversed : Bool)
    (hshape : cycleFaces C hcount = relabelFamily fan offset reversed) :
    Nonempty (FanRods R σ) := by
  obtain ⟨q023, h023⟩ := canonical_face_rods h hc C hcount offset reversed fan hshape
    {0,2,3} (by decide +kernel)
  obtain ⟨q034, h034⟩ := canonical_face_rods h hc C hcount offset reversed fan hshape
    {0,3,4} (by decide +kernel)
  refine ⟨{
    toBoundaryRods := canonicalBoundaryRods hc C hcount hcap offset reversed
    q023 := q023
    q034 := q034
    q023_rods := ?_
    q034_rods := ?_
  }⟩
  · exact ⟨h023 0 (by decide +kernel), h023 2 (by decide +kernel),
      h023 3 (by decide +kernel)⟩
  · exact ⟨h034 0 (by decide +kernel), h034 3 (by decide +kernel),
      h034 4 (by decide +kernel)⟩

theorem path_rods_of_actual_shape {centers : Fin 6 → Point} {R σ : ℝ}
    (h : NormalizedCover centers R) (hc : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (hcap : ∀ i, C.halfArc i ≤ Real.arcsin R)
    (offset : Fin 6) (reversed : Bool)
    (hshape : cycleFaces C hcount = relabelFamily path offset reversed) :
    Nonempty (PathRods R σ) := by
  obtain ⟨q023, h023⟩ := canonical_face_rods h hc C hcount offset reversed path hshape
    {0,2,3} (by decide +kernel)
  obtain ⟨q035, h035⟩ := canonical_face_rods h hc C hcount offset reversed path hshape
    {0,3,5} (by decide +kernel)
  refine ⟨{
    toBoundaryRods := canonicalBoundaryRods hc C hcount hcap offset reversed
    q023 := q023
    q035 := q035
    q023_rods := ?_
    q035_rods := ?_
  }⟩
  · exact ⟨h023 0 (by decide +kernel), h023 2 (by decide +kernel),
      h023 3 (by decide +kernel)⟩
  · exact ⟨h035 0 (by decide +kernel), h035 3 (by decide +kernel),
      h035 5 (by decide +kernel)⟩

/-- The third class retains its one actual central face, with the same
canonical centers and the same simultaneous reflection. -/
theorem ears_rods_of_actual_shape {centers : Fin 6 → Point} {R σ : ℝ}
    (h : NormalizedCover centers R) (hc : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (hcap : ∀ i, C.halfArc i ≤ Real.arcsin R)
    (offset : Fin 6) (reversed : Bool)
    (hshape : cycleFaces C hcount = relabelFamily star offset reversed) :
    Nonempty (EarsRods R σ) := by
  obtain ⟨q024, h024⟩ := canonical_face_rods h hc C hcount offset reversed star hshape
    {0,2,4} (by decide +kernel)
  exact ⟨{
    toBoundaryRods := canonicalBoundaryRods hc C hcount hcap offset reversed
    q024 := q024
    q024_rods := ⟨h024 0 (by decide +kernel), h024 2 (by decide +kernel),
      h024 4 (by decide +kernel)⟩
  }⟩

end
end DiskCovering.Geometry.SixDisk
