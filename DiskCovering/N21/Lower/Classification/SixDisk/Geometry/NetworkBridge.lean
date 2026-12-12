module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ShapeTransport
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual

@[expose] public section

/-!
The network anchors are q_i, where q_i lies between centers i-1 and i.
The actual cycle's switch p_i lies between centers i and i+1.  The seam
change below is therefore mandatory: q_i = p_(i-1).  It moves the lifted
angles and all twelve boundary rods together, while every retained face
point continues to serve its original three physical centers.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge

open DiskCovering.Geometry.SixDisk

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ArcCoordinates
noncomputable section

/-- Put the canonical q₀ at the final actual switch, then unwrap one turn. -/
def seamAngle {σ : ℝ} (B : BoundaryRods threshold σ) : Fin 7 → ℝ :=
  ![B.angle 5, B.angle 6, B.angle 1 + 2 * Real.pi,
    B.angle 2 + 2 * Real.pi, B.angle 3 + 2 * Real.pi,
    B.angle 4 + 2 * Real.pi, B.angle 5 + 2 * Real.pi]

def seamPoint {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) : Point :=
  B.point (i - 1)

def seamGap {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) : ℝ :=
  seamAngle B i.succ - seamAngle B i.castSucc

theorem seam_period {σ : ℝ} (B : BoundaryRods threshold σ) :
    seamAngle B 6 = seamAngle B 0 + 2 * Real.pi := rfl

theorem seam_point_eq {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    seamPoint B i = anglePoint (seamAngle B i.castSucc) := by
  fin_cases i
  · rfl
  · change anglePoint (B.angle 0) = anglePoint (B.angle 6)
    rw [B.cycle]
    simp only [anglePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
  all_goals
    change anglePoint _ = anglePoint (_ + 2 * Real.pi)
    simp only [anglePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rfl

theorem seam_gap_eq {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    seamGap B i = B.angle (i-1).succ - B.angle (i-1).castSucc := by
  fin_cases i
  · rfl
  · change B.angle 1 + 2 * Real.pi - B.angle 6 = B.angle 1 - B.angle 0
    rw [B.cycle]
    ring
  all_goals
    change (_ + 2 * Real.pi) - (_ + 2 * Real.pi) = _
    rw [add_sub_add_right_eq_sub]
    rfl

theorem seam_gap_le {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    seamGap B i ≤ (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) := by
  rw [seam_gap_eq]
  exact (B.gap_le (i-1)).trans (by
    norm_num [DiskCovering.N21.Lower.Classification.SixDisk.Data.cap]
    exact two_arcsin_threshold_lt_cap.le)

/-- Every network boundary rod comes from the same actual Voronoi owner. -/
theorem seam_rod_left {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    sqDist (seamPoint B i) (B.center i) ≤ σ^2 := by
  simpa [seamPoint,DiskCovering.Geometry.SixDisk.BoundaryRods.point,sub_add_cancel] using B.rod_right (i-1)

theorem seam_rod_right {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    sqDist (seamPoint B (i+1)) (B.center i) ≤ σ^2 := by
  simpa [seamPoint,DiskCovering.Geometry.SixDisk.BoundaryRods.point,add_sub_cancel_right] using B.rod_left i

/-- The first five deficits; the sixth gap is retained in the sum bound. -/
def deficit {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 5) : ℝ :=
  (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) - seamGap B i.castSucc

theorem deficit_nonneg {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 5) :
    0 ≤ deficit B i := sub_nonneg.mpr (seam_gap_le B i.castSucc)

theorem deficit_sum {σ : ℝ} (B : BoundaryRods threshold σ) :
    ∑ i : Fin 5, deficit B i ≤ (DiskCovering.N21.Lower.Classification.SixDisk.Data.budget : ℝ) := by
  have htel : (∑ i : Fin 5, deficit B i) =
      5 * (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) - (seamAngle B 5 - seamAngle B 0) := by
    simp [deficit,seamGap,Fin.sum_univ_succ]
    ring
  have hlast := seam_gap_le B 5
  have hperiod := seam_period B
  change seamAngle B 6 - seamAngle B 5 ≤ (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) at hlast
  rw [htel]
  calc
    5 * (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) - (seamAngle B 5 - seamAngle B 0)
        ≤ 6 * (DiskCovering.N21.Lower.Classification.SixDisk.Data.cap : ℝ) - 2 * Real.pi := by linarith
    _ ≤ (DiskCovering.N21.Lower.Classification.SixDisk.Data.budget : ℝ) := by
      norm_num [DiskCovering.N21.Lower.Classification.SixDisk.Data.cap,DiskCovering.N21.Lower.Classification.SixDisk.Data.budget]
      linarith [Real.pi_gt_d2]

theorem model_angle_eq {σ : ℝ} (B : BoundaryRods threshold σ) (i : Fin 6) :
    DiskCovering.N21.Lower.Classification.SixDisk.angle (deficit B) i =
      seamAngle B i.castSucc - seamAngle B 0 := by
  fin_cases i <;>
    norm_num [DiskCovering.N21.Lower.Classification.SixDisk.angle, deficit, seamGap, Fin.sum_univ_succ, Fin.castSucc, Fin.castAdd,
      Fin.succ, Fin.castLE, seamAngle] <;> ring

/-- A common rotation disappears from every certified anchor distance. -/
theorem anchor_distances {σ : ℝ} (B : BoundaryRods threshold σ) (i j : Fin 6) :
    sqDist (seamPoint B i) (seamPoint B j) =
      sqDist (DiskCovering.N21.Lower.Classification.SixDisk.point (deficit B) i) (DiskCovering.N21.Lower.Classification.SixDisk.point (deficit B) j) := by
  rw [seam_point_eq,seam_point_eq]
  simp only [anglePoint,DiskCovering.N21.Lower.Classification.SixDisk.point,Residual.AngleEnergy.circle_distance,
    model_angle_eq]
  congr 3
  ring

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def fanRealization {σ : ℝ} (F : FanRods threshold σ) : Fin 14 → Point :=
  ![seamPoint F.toBoundaryRods 0, seamPoint F.toBoundaryRods 1, seamPoint F.toBoundaryRods 2, seamPoint F.toBoundaryRods 3, seamPoint F.toBoundaryRods 4, seamPoint F.toBoundaryRods 5, F.center 0, F.center 1, F.center 2, F.center 3, F.center 4, F.center 5, F.q023, F.q034]

theorem fan_anchor {σ : ℝ} (F : FanRods threshold σ) (i : Fin 6) :
    fanRealization F (Data.Fan.anchor i) = seamPoint F.toBoundaryRods i := by
  fin_cases i <;> rfl

theorem fan_rods {σ : ℝ} (F : FanRods threshold σ) (k : Fin 18) :
    sqDist (fanRealization F (Data.Fan.rods k).1)
      (fanRealization F (Data.Fan.rods k).2) ≤ σ^2 := by
  fin_cases k
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 0
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 1
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 2
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 3
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 4
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_left F.toBoundaryRods 5
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 0
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 1
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 2
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 3
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 4
  · simpa [fanRealization,Data.Fan.rods] using seam_rod_right F.toBoundaryRods 5
  · change sqDist (F.center 0) F.q023 ≤ σ^2
    rw [distance_swap]
    exact F.q023_rods.1
  · change sqDist (F.center 2) F.q023 ≤ σ^2
    rw [distance_swap]
    exact F.q023_rods.2.1
  · change sqDist (F.center 3) F.q023 ≤ σ^2
    rw [distance_swap]
    exact F.q023_rods.2.2
  · change sqDist (F.center 0) F.q034 ≤ σ^2
    rw [distance_swap]
    exact F.q034_rods.1
  · change sqDist (F.center 3) F.q034 ≤ σ^2
    rw [distance_swap]
    exact F.q034_rods.2.1
  · change sqDist (F.center 4) F.q034 ≤ σ^2
    rw [distance_swap]
    exact F.q034_rods.2.2

theorem fan_impossible {σ : ℝ} (F : FanRods threshold σ)
    (hσ : σ ≤ threshold) : False := by
  apply fan_not_realizable (deficit F.toBoundaryRods)
    (deficit_nonneg F.toBoundaryRods) (deficit_sum F.toBoundaryRods)
    (fanRealization F) σ F.radius_nonneg hσ
  · intro k
    rw [fan_anchor,fan_anchor]
    exact anchor_distances F.toBoundaryRods (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).1 (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).2
  · exact fan_rods F

def pathRealization {σ : ℝ} (P : PathRods threshold σ) : Fin 14 → Point :=
  ![seamPoint P.toBoundaryRods 0, seamPoint P.toBoundaryRods 1, seamPoint P.toBoundaryRods 2, seamPoint P.toBoundaryRods 3, seamPoint P.toBoundaryRods 4, seamPoint P.toBoundaryRods 5, P.center 0, P.center 1, P.center 2, P.center 3, P.center 4, P.center 5, P.q023, P.q035]

theorem path_anchor {σ : ℝ} (P : PathRods threshold σ) (i : Fin 6) :
    pathRealization P (Data.Path.anchor i) = seamPoint P.toBoundaryRods i := by
  fin_cases i <;> rfl

theorem path_rods {σ : ℝ} (P : PathRods threshold σ) (k : Fin 18) :
    sqDist (pathRealization P (Data.Path.rods k).1)
      (pathRealization P (Data.Path.rods k).2) ≤ σ^2 := by
  fin_cases k
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 0
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 1
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 2
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 3
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 4
  · simpa [pathRealization,Data.Path.rods] using seam_rod_left P.toBoundaryRods 5
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 0
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 1
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 2
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 3
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 4
  · simpa [pathRealization,Data.Path.rods] using seam_rod_right P.toBoundaryRods 5
  · change sqDist (P.center 0) P.q023 ≤ σ^2
    rw [distance_swap]
    exact P.q023_rods.1
  · change sqDist (P.center 2) P.q023 ≤ σ^2
    rw [distance_swap]
    exact P.q023_rods.2.1
  · change sqDist (P.center 3) P.q023 ≤ σ^2
    rw [distance_swap]
    exact P.q023_rods.2.2
  · change sqDist (P.center 0) P.q035 ≤ σ^2
    rw [distance_swap]
    exact P.q035_rods.1
  · change sqDist (P.center 3) P.q035 ≤ σ^2
    rw [distance_swap]
    exact P.q035_rods.2.1
  · change sqDist (P.center 5) P.q035 ≤ σ^2
    rw [distance_swap]
    exact P.q035_rods.2.2

theorem path_impossible {σ : ℝ} (P : PathRods threshold σ)
    (hσ : σ ≤ threshold) : False := by
  apply path_not_realizable (deficit P.toBoundaryRods)
    (deficit_nonneg P.toBoundaryRods) (deficit_sum P.toBoundaryRods)
    (pathRealization P) σ P.radius_nonneg hσ
  · intro k
    rw [path_anchor,path_anchor]
    exact anchor_distances P.toBoundaryRods (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).1 (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).2
  · exact path_rods P

def earsRealization {σ : ℝ} (E : EarsRods threshold σ) : Fin 13 → Point :=
  ![seamPoint E.toBoundaryRods 0, seamPoint E.toBoundaryRods 1, seamPoint E.toBoundaryRods 2, seamPoint E.toBoundaryRods 3, seamPoint E.toBoundaryRods 4, seamPoint E.toBoundaryRods 5, E.center 0, E.center 1, E.center 2, E.center 3, E.center 4, E.center 5, E.q024]

theorem ears_anchor {σ : ℝ} (E : EarsRods threshold σ) (i : Fin 6) :
    earsRealization E (Data.Ears.anchor i) = seamPoint E.toBoundaryRods i := by
  fin_cases i <;> rfl

theorem ears_rods {σ : ℝ} (E : EarsRods threshold σ) (k : Fin 15) :
    sqDist (earsRealization E (Data.Ears.rods k).1)
      (earsRealization E (Data.Ears.rods k).2) ≤ σ^2 := by
  fin_cases k
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 0
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 1
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 2
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 3
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 4
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_left E.toBoundaryRods 5
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 0
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 1
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 2
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 3
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 4
  · simpa [earsRealization,Data.Ears.rods] using seam_rod_right E.toBoundaryRods 5
  · change sqDist (E.center 0) E.q024 ≤ σ^2
    rw [distance_swap]
    exact E.q024_rods.1
  · change sqDist (E.center 2) E.q024 ≤ σ^2
    rw [distance_swap]
    exact E.q024_rods.2.1
  · change sqDist (E.center 4) E.q024 ≤ σ^2
    rw [distance_swap]
    exact E.q024_rods.2.2

theorem ears_impossible {σ : ℝ} (E : EarsRods threshold σ)
    (hσ : σ ≤ threshold) : False := by
  apply ears_not_realizable (deficit E.toBoundaryRods)
    (deficit_nonneg E.toBoundaryRods) (deficit_sum E.toBoundaryRods)
    (earsRealization E) σ E.radius_nonneg hσ
  · intro k
    rw [ears_anchor,ears_anchor]
    exact anchor_distances E.toBoundaryRods (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).1 (DiskCovering.N21.Lower.Classification.SixDisk.Data.pairs k).2
  · exact ears_rods E

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge
