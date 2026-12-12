module

public import DiskCovering.N6.Lower.Classification.Fan.Model
public import DiskCovering.N6.Lower.Classification.Path.AngleCap
public import DiskCovering.Geometry.Circle.CircleArcConvexity

@[expose] public section

/-!
The lifted angle coordinates of the same actual candidate used by the fan
stress.  The root intervals select the upper semicircle and the ordering
of its three anchors.  All six gap bounds then follow from the actual
contact rods by the public short-arc theorem.  The two ear equalities use
the exact rotation in the formulas for `point5`, not a numerical angle.
-/

namespace DiskCovering.N6.Lower.Classification.Fan
open DiskCovering.N6.Lower.Classification.Path (two_arcsin_radius_lt_59_50)
open Root (a actual_contacts b exactRoot exactRoot_mem point1 point2 point5 radius radius_lt_one radius_pos x1 x2 x5 y1 y2 y5)

open Geometry.SixDisk

noncomputable section
set_option maxHeartbeats 2000000

def t1 : ℝ := Real.arccos (x1 a radius)
def t2 : ℝ := Real.arccos (x2 b radius)
def t5 : ℝ := Real.arccos (x5 a radius)

def candidateAngle : Fin 7 → ℝ :=
  ![0, t1-t5, t1-t2, t1+t2, t1+t5, 2*t1, 2*Real.pi]

private theorem coordinate_order :
    (-1 < x1 a radius ∧ x1 a radius < -(9/10 : ℝ)) ∧
    (0 < x2 b radius ∧ x2 b radius < 1) ∧
    (-(1/1000 : ℝ) < x5 a radius ∧ x5 a radius < 0) ∧
    0 < y5 a radius := by
  obtain ⟨hx1, _, hx2, _, _, _, hx5, hy5⟩ :=
    Root.RootCircuit.coordinate_bindings exactRoot
  have h1 := Root.Ranges.RootCircuit.range13 exactRoot exactRoot_mem
  have h2 := Root.Ranges.RootCircuit.range23 exactRoot exactRoot_mem
  have h5 := Root.Ranges.RootCircuit.range52 exactRoot exactRoot_mem
  have hy := Root.Ranges.RootCircuit.range56 exactRoot exactRoot_mem
  rw [hx1] at h1
  rw [hx2] at h2
  rw [hx5] at h5
  rw [hy5] at hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (by norm_num [Root.RootCircuit.b13]) h1.1
  · exact lt_of_le_of_lt h1.2 (by norm_num [Root.RootCircuit.b13])
  · exact lt_of_lt_of_le (by norm_num [Root.RootCircuit.b23]) h2.1
  · exact lt_of_le_of_lt h2.2 (by norm_num [Root.RootCircuit.b23])
  · exact lt_of_lt_of_le (by norm_num [Root.RootCircuit.b52]) h5.1
  · exact lt_of_le_of_lt h5.2 (by norm_num [Root.RootCircuit.b52])
  · exact lt_of_lt_of_le (by norm_num [Root.RootCircuit.b56]) hy.1

private theorem base_angle_order :
    0 < t2 ∧ t2 < Real.pi/2 ∧ Real.pi/2 < t5 ∧
      t5 < t1 ∧ t1 < Real.pi := by
  obtain ⟨h1, h2, h5, _⟩ := coordinate_order
  refine ⟨Real.arccos_pos.mpr h2.2,
    Real.arccos_lt_pi_div_two.mpr h2.1,
    ?_, ?_,
    Real.arccos_lt_pi.mpr h1.1⟩
  · apply lt_of_not_ge
    intro hh
    have hx := Real.arccos_le_pi_div_two.mp hh
    linarith [h5.2]
  · exact Real.arccos_lt_arccos h1.1.le (by linarith [h1.2, h5.1])
      (by linarith [h5.2])

private theorem cos_t1 : Real.cos t1 = x1 a radius := by
  obtain ⟨h1, _, _, _⟩ := coordinate_order
  exact Real.cos_arccos h1.1.le (by linarith [h1.2])

private theorem cos_t2 : Real.cos t2 = x2 b radius := by
  obtain ⟨_, h2, _, _⟩ := coordinate_order
  exact Real.cos_arccos (by linarith [h2.1]) h2.2.le

private theorem cos_t5 : Real.cos t5 = x5 a radius := by
  obtain ⟨_, _, h5, _⟩ := coordinate_order
  exact Real.cos_arccos (by linarith [h5.1]) (by linarith [h5.2])

private theorem sin_t1 : Real.sin t1 = y1 a radius :=
  Real.sin_arccos _

private theorem sin_t2 : Real.sin t2 = y2 b radius :=
  Real.sin_arccos _

private theorem sin_t5 : Real.sin t5 = y5 a radius := by
  have hunit : (x5 a radius)^2 + (y5 a radius)^2 = 1 := by
    simpa [sqDist, point5] using actual_contacts.2.2.1
  have hrad : 0 ≤ 1-(x5 a radius)^2 := by nlinarith [sq_nonneg (y5 a radius)]
  have hs := Real.sq_sqrt hrad
  have hs0 := Real.sqrt_nonneg (1-(x5 a radius)^2)
  have hy := coordinate_order.2.2.2
  change Real.sin (Real.arccos (x5 a radius)) = _
  rw [Real.sin_arccos]
  nlinarith

private theorem anglePoint_t1 : anglePoint t1 = point1 a radius :=
  Prod.ext cos_t1 sin_t1

private theorem anglePoint_t2 : anglePoint t2 = point2 b radius :=
  Prod.ext cos_t2 sin_t2

private theorem anglePoint_t5 : anglePoint t5 = point5 a radius :=
  Prod.ext cos_t5 sin_t5

private theorem mirror_anglePoint (t : ℝ) :
    mirror (anglePoint t) = anglePoint (-t) := by
  simp [mirror, anglePoint]

private theorem normalizePoint_anglePoint (t : ℝ) :
    normalizePoint (anglePoint t) = anglePoint (t1-t) := by
  apply Prod.ext <;>
    simp [normalizePoint, anglePoint, Real.cos_sub, Real.sin_sub, cos_t1, sin_t1]

/-- Every lifted anchor is the actual reflected and normalized candidate
point.  In particular, no separate symmetric configuration is substituted. -/
theorem candidateAngle_point (i : Fin 6) :
    anglePoint (candidateAngle i.castSucc) = candidatePoint (i.castAdd 8) := by
  fin_cases i
  · change anglePoint 0 = normalizePoint (point1 a radius)
    rw [← anglePoint_t1, normalizePoint_anglePoint]
    simp
  · change anglePoint (t1-t5) = normalizePoint (point5 a radius)
    rw [← anglePoint_t5, normalizePoint_anglePoint]
  · change anglePoint (t1-t2) = normalizePoint (point2 b radius)
    rw [← anglePoint_t2, normalizePoint_anglePoint]
  · change anglePoint (t1+t2) = normalizePoint (mirror (point2 b radius))
    rw [← anglePoint_t2, mirror_anglePoint, normalizePoint_anglePoint, sub_neg_eq_add]
  · change anglePoint (t1+t5) = normalizePoint (mirror (point5 a radius))
    rw [← anglePoint_t5, mirror_anglePoint, normalizePoint_anglePoint, sub_neg_eq_add]
  · change anglePoint (2*t1) = normalizePoint (mirror (point1 a radius))
    rw [← anglePoint_t1, mirror_anglePoint, normalizePoint_anglePoint]
    congr 1
    ring

@[simp] theorem candidateAngle_zero : candidateAngle 0 = 0 := rfl

theorem candidateAngle_cycle : candidateAngle 6 = candidateAngle 0 + 2*Real.pi := by
  simp [candidateAngle]

theorem candidateAngle_gap_pos (i : Fin 6) :
    0 < candidateAngle i.succ - candidateAngle i.castSucc := by
  obtain ⟨h20, h2half, hhalf5, h51, h1pi⟩ := base_angle_order
  fin_cases i
  · change 0 < (t1-t5)-0
    linarith
  · change 0 < (t1-t2)-(t1-t5)
    linarith
  · change 0 < (t1+t2)-(t1-t2)
    linarith
  · change 0 < (t1+t5)-(t1+t2)
    linarith
  · change 0 < 2*t1-(t1+t5)
    linarith
  · change 0 < 2*Real.pi-2*t1
    linarith

private theorem candidateAngle_gap_lt_pi (i : Fin 6) :
    candidateAngle i.succ - candidateAngle i.castSucc < Real.pi := by
  obtain ⟨h20, h2half, hhalf5, h51, h1pi⟩ := base_angle_order
  fin_cases i
  · change (t1-t5)-0 < Real.pi
    linarith [Real.pi_pos]
  · change (t1-t2)-(t1-t5) < Real.pi
    linarith
  · change (t1+t2)-(t1-t2) < Real.pi
    linarith
  · change (t1+t5)-(t1+t2) < Real.pi
    linarith
  · change 2*t1-(t1+t5) < Real.pi
    linarith [Real.pi_pos]
  · change 2*Real.pi-2*t1 < Real.pi
    linarith

private theorem candidateAngle_point_next (i : Fin 6) :
    anglePoint (candidateAngle i.succ) = candidatePoint ((i+1).castAdd 8) := by
  fin_cases i
  · exact candidateAngle_point 1
  · exact candidateAngle_point 2
  · exact candidateAngle_point 3
  · exact candidateAngle_point 4
  · exact candidateAngle_point 5
  · simpa [candidateAngle, anglePoint, Real.cos_two_pi, Real.sin_two_pi] using
      candidateAngle_point 0

private def boundaryCenter (i : Fin 6) : Point :=
  candidatePoint (Fin.natAdd 6 (i.castAdd 2))

private theorem candidateAngle_endpoint_rods (i : Fin 6) :
    sqDist (anglePoint (candidateAngle i.castSucc)) (boundaryCenter (i+1)) = radius^2 ∧
    sqDist (anglePoint (candidateAngle i.succ)) (boundaryCenter (i+1)) = radius^2 := by
  rw [candidateAngle_point, candidateAngle_point_next]
  fin_cases i
  · exact ⟨candidate_contacts 1, candidate_contacts 2⟩
  · exact ⟨candidate_contacts 3, candidate_contacts 4⟩
  · exact ⟨candidate_contacts 5, candidate_contacts 6⟩
  · exact ⟨candidate_contacts 7, candidate_contacts 8⟩
  · exact ⟨candidate_contacts 9, candidate_contacts 10⟩
  · exact ⟨candidate_contacts 11, candidate_contacts 0⟩

/-- The sharp physical arc bound comes from the same two contact rods at
their shared center.  It does not require a separate estimate of arccos. -/
theorem candidateAngle_gap_le (i : Fin 6) :
    candidateAngle i.succ - candidateAngle i.castSucc ≤ 2*Real.arcsin radius := by
  obtain ⟨hp, hq⟩ := candidateAngle_endpoint_rods i
  apply Geometry.Circle.CircleArcConvexity.short_arc_length_le (c := boundaryCenter (i+1))
    radius_pos.le radius_lt_one.le
    (by linarith [candidateAngle_gap_pos i]) (candidateAngle_gap_lt_pi i).le
  · simpa only [Geometry.Wheel.RelativeBoundaryAngle.unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint,
      one_mul, anglePoint] using hp.le
  · simpa only [Geometry.Wheel.RelativeBoundaryAngle.unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint,
      one_mul, anglePoint] using hq.le

theorem candidateAngle_gap_lt_59_50 (i : Fin 6) :
    candidateAngle i.succ - candidateAngle i.castSucc < (59/50 : ℝ) :=
  (candidateAngle_gap_le i).trans_lt two_arcsin_radius_lt_59_50

private theorem ear_angle_eq : t1-t5 = 2*Real.arcsin radius := by
  have hunit : (x1 a radius)^2 + (y1 a radius)^2 = 1 := by
    simpa [sqDist, point1] using actual_contacts.1
  have hcos : Real.cos (t1-t5) = 1-2*radius^2 := by
    rw [Real.cos_sub, cos_t1, cos_t5, sin_t1, sin_t5]
    dsimp only [x5, y5]
    linear_combination (1-2*radius^2)*hunit
  have hsin : Real.sin (Real.arcsin radius) = radius :=
    Real.sin_arcsin (by linarith [radius_pos]) radius_lt_one.le
  have hdouble : Real.cos (2*Real.arcsin radius) = 1-2*radius^2 := by
    have hc := Real.sin_sq_add_cos_sq (Real.arcsin radius)
    rw [hsin] at hc
    rw [Real.cos_two_mul]
    nlinarith only [hc]
  have heq := congrArg Real.arccos (hcos.trans hdouble.symm)
  obtain ⟨h20, h2half, hhalf5, h51, h1pi⟩ := base_angle_order
  have hβ0 : 0 ≤ Real.arcsin radius := Real.arcsin_nonneg.mpr radius_pos.le
  have hβpi := Real.arcsin_le_pi_div_two radius
  have hgap0 : 0 ≤ t1-t5 := by linarith
  have hgappi : t1-t5 ≤ Real.pi := by linarith [Real.pi_pos]
  have htwo0 : 0 ≤ 2*Real.arcsin radius := by linarith
  have htwopi : 2*Real.arcsin radius ≤ Real.pi := by linarith
  rw [Real.arccos_cos hgap0 hgappi, Real.arccos_cos htwo0 htwopi] at heq
  exact heq

/-- The first and fifth gaps are the two saturated ears. -/
theorem candidateAngle_ear0 :
    candidateAngle 1 - candidateAngle 0 = 2*Real.arcsin radius := by
  simpa [candidateAngle] using ear_angle_eq

theorem candidateAngle_ear4 :
    candidateAngle 5 - candidateAngle 4 = 2*Real.arcsin radius := by
  change 2*t1-(t1+t5) = 2*Real.arcsin radius
  linarith [ear_angle_eq]

end
end DiskCovering.N6.Lower.Classification.Fan
