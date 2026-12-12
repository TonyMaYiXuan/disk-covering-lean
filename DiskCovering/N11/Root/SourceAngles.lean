module

public import DiskCovering.N11.Root.Gap
import DiskCovering.N11.Upper.Certificate

@[expose] public section

/-!
The fixed nine source angles are derived directly from arccos on the four
upper anchors and reflection. Existing positive fan crosses give their
order; the first anchor's positive x gives the last cyclic gap at most pi.
No nine-angle interval table is required.
-/
namespace DiskCovering.N11.Root.RootSourceAngles11
open Geometry.Basic (cross)
open DiskCovering.N11.Root (anchors anchors_reflection anchors_unit vertices)

open Lower.Candidate DiskCovering.N11.Root.RootGap11 DiskCovering.N11.Root.RootJet11
noncomputable section

def upperPoint (k : Fin 4) : Point := scalarSourceNodes ⟨k.val,by omega⟩

theorem source_as_anchor (i : Anchor) :
    scalarSourceNodes (anchorNode i) = anchors i := by
  simp only [scalarSourceNodes,anchors,vertices,anchorNode,
    dite_eq_left (show i.val < 29 by omega),candidate_small_radius]

theorem upper_as_anchor (k : Fin 4) :
    upperPoint k = anchors ⟨k.val,by omega⟩ :=
  source_as_anchor ⟨k.val,by omega⟩

theorem upper_norm (k : Fin 4) : Geometry.Basic.sqNorm (upperPoint k) = 1 := by
  rw [upper_as_anchor]
  exact anchors_unit (DiskCovering.N11.Root.RootCertificate11.candidateParameters_regular_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check) _

theorem upper_height_positive (k : Fin 4) : 0 < (upperPoint k).2 := by
  have hp := DiskCovering.N11.Root.RootCertificate11.primaryEnclosures_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have h1 := DiskCovering.N11.Root.RootCertificate11.q1AndULastBounds_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have h2 := DiskCovering.N11.Root.RootCertificate11.q2AndD2Bounds_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have h3 := DiskCovering.N11.Root.RootCertificate11.q3HeightPositive_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hf : 0 < candidateParameters.f := by linarith [hp.f_bounds.1]
  have hq1 : 0 < candidateParameters.q1.2 := by linarith [h1.2.2.1]
  have hq2 : 0 < candidateParameters.q2.2 := by linarith [h2.2.2.1]
  have hq3 : 0 < candidateParameters.q3.2 := by linarith
  fin_cases k
  · change 0 < (1/candidateParameters.R)*candidateParameters.f
    rw [candidate_small_radius]
    exact mul_pos radius_positive hf
  · change 0 < (1/candidateParameters.R)*candidateParameters.q1.2
    rw [candidate_small_radius]
    exact mul_pos radius_positive hq1
  · change 0 < (1/candidateParameters.R)*candidateParameters.q2.2
    rw [candidate_small_radius]
    exact mul_pos radius_positive hq2
  · change 0 < (1/candidateParameters.R)*candidateParameters.q3.2
    rw [candidate_small_radius]
    exact mul_pos radius_positive hq3

theorem upper_first_x_positive : 0 < (upperPoint 0).1 := by
  rw [upper_as_anchor]
  exact (Upper.UpperCertificate11.first_of_root_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check).1

theorem point_arccos (p : Point) (hn : Geometry.Basic.sqNorm p = 1) (hy : 0 ≤ p.2) :
    p = (Real.cos (Real.arccos p.1),Real.sin (Real.arccos p.1)) := by
  have hx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    dsimp [Geometry.Basic.sqNorm] at hn
    constructor <;> nlinarith [sq_nonneg p.2]
  have hs : 1-p.1^2 = p.2^2 := by
    dsimp [Geometry.Basic.sqNorm] at hn
    linarith
  apply Prod.ext
  · exact (Real.cos_arccos hx.1 hx.2).symm
  · rw [Real.sin_arccos,hs,Real.sqrt_sq_eq_abs,abs_of_nonneg hy]

theorem upper_coordinates (k : Fin 4) :
    upperPoint k = (Real.cos (upperAngle k),Real.sin (upperAngle k)) :=
  point_arccos _ (upper_norm k) (upper_height_positive k).le

theorem upper_fan (k : Fin 3) :
    0 < cross (upperPoint ⟨k.val,by omega⟩) (upperPoint ⟨k.val+1,by omega⟩) := by
  rw [upper_as_anchor,upper_as_anchor]
  have h := Upper.UpperCertificate11.fan_of_root_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check ⟨k.val,by omega⟩
  have hn : Upper.UpperInput.next ⟨k.val,by omega⟩ = (⟨k.val+1,by omega⟩ : Fin 9) := by
    fin_cases k <;> rfl
  rw [hn] at h
  exact h

theorem angle_lt_of_sin_pos (a b : ℝ)
    (ha : 0 ≤ a ∧ a ≤ Real.pi) (hb : 0 ≤ b ∧ b ≤ Real.pi)
    (hs : 0 < Real.sin (b-a)) : a < b := by
  by_contra hnot
  have hba : b ≤ a := le_of_not_gt hnot
  have hn := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (sub_nonpos.mpr hba) (show -Real.pi ≤ b-a by linarith [ha.2,hb.1])
  exact (not_lt_of_ge hn) hs

theorem upper_angle_order (k : Fin 3) :
    upperAngle ⟨k.val,by omega⟩ < upperAngle ⟨k.val+1,by omega⟩ := by
  have h := upper_fan k
  rw [upper_coordinates,upper_coordinates] at h
  have hs : 0 < Real.sin
      (upperAngle ⟨k.val+1,by omega⟩-upperAngle ⟨k.val,by omega⟩) := by
    simpa [Real.sin_sub,cross,mul_comm] using h
  exact angle_lt_of_sin_pos _ _
    ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩ hs

theorem upper_first_half : upperAngle 0 < Real.pi/2 :=
  Real.arccos_lt_pi_div_two.mpr upper_first_x_positive

theorem source_reflected (k : Fin 4) :
    scalarSourceNodes (anchorNode ⟨8-k.val,by omega⟩) = Geometry.Circle.mirror (upperPoint k) := by
  rw [source_as_anchor,upper_as_anchor]
  exact (anchors_reflection ⟨k.val,by omega⟩).symm

theorem source_axis : scalarSourceNodes (anchorNode 4) = (-1,0) := by
  have hR : candidateParameters.R ≠ 0 := by
    have h := DiskCovering.N11.Root.RootCertificate11.primaryEnclosures_of_check
      DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
    linarith [h.R_bounds.1]
  have hunit : (1/candidateParameters.R)*candidateParameters.R = 1 :=
    one_div_mul_cancel hR
  apply Prod.ext
  · change (1/candidateParameters.R)*(-candidateParameters.R) = -1
    rw [mul_neg,hunit]
  · change (1/candidateParameters.R)*0 = 0
    simp

theorem mirror_circle (a : ℝ) :
    Geometry.Circle.mirror (Real.cos a,Real.sin a) =
      (Real.cos (2*Real.pi-a),Real.sin (2*Real.pi-a)) := by
  simp [Geometry.Circle.mirror,Real.cos_sub,Real.sin_sub]

theorem all_source_coordinates (i : Anchor) :
    scalarSourceNodes (anchorNode i) = circlePoint sourceAngle i := by
  fin_cases i
  · exact upper_coordinates 0
  · exact upper_coordinates 1
  · exact upper_coordinates 2
  · exact upper_coordinates 3
  · simpa [sourceAngle,circlePoint] using source_axis
  · change scalarSourceNodes (anchorNode 5) =
      (Real.cos (2*Real.pi-upperAngle 3),Real.sin (2*Real.pi-upperAngle 3))
    have hr : scalarSourceNodes (anchorNode 5) = Geometry.Circle.mirror (upperPoint 3) := by
      simpa [anchorNode] using source_reflected (3 : Fin 4)
    rw [upper_coordinates 3] at hr
    rw [hr,mirror_circle]
  · change scalarSourceNodes (anchorNode 6) =
      (Real.cos (2*Real.pi-upperAngle 2),Real.sin (2*Real.pi-upperAngle 2))
    have hr : scalarSourceNodes (anchorNode 6) = Geometry.Circle.mirror (upperPoint 2) := by
      simpa [anchorNode] using source_reflected (2 : Fin 4)
    rw [upper_coordinates 2] at hr
    rw [hr,mirror_circle]
  · change scalarSourceNodes (anchorNode 7) =
      (Real.cos (2*Real.pi-upperAngle 1),Real.sin (2*Real.pi-upperAngle 1))
    have hr : scalarSourceNodes (anchorNode 7) = Geometry.Circle.mirror (upperPoint 1) := by
      simpa [anchorNode] using source_reflected (1 : Fin 4)
    rw [upper_coordinates 1] at hr
    rw [hr,mirror_circle]
  · change scalarSourceNodes (anchorNode 8) =
      (Real.cos (2*Real.pi-upperAngle 0),Real.sin (2*Real.pi-upperAngle 0))
    have hr : scalarSourceNodes (anchorNode 8) = Geometry.Circle.mirror (upperPoint 0) := by
      simpa [anchorNode] using source_reflected (0 : Fin 4)
    rw [upper_coordinates 0] at hr
    rw [hr,mirror_circle]

theorem all_cyclic_gaps_in_pi (i : Anchor) :
    0 ≤ DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ∧
      DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ≤ Real.pi := by
  have h01 := upper_angle_order 0
  have h12 := upper_angle_order 1
  have h23 := upper_angle_order 2
  have h01' : upperAngle 0 < upperAngle 1 := by simpa using h01
  have h12' : upperAngle 1 < upperAngle 2 := by simpa using h12
  have h23' : upperAngle 2 < upperAngle 3 := by simpa using h23
  have h0 : 0 ≤ upperAngle 0 := Real.arccos_nonneg _
  have h1 : 0 ≤ upperAngle 1 := Real.arccos_nonneg _
  have h2 : 0 ≤ upperAngle 2 := Real.arccos_nonneg _
  have h3 : 0 ≤ upperAngle 3 := Real.arccos_nonneg _
  have h3pi : upperAngle 3 ≤ Real.pi := Real.arccos_le_pi _
  have hh := upper_first_half
  fin_cases i <;> simp [DiskCovering.N11.Root.RootFacts11.cyclicGap,sourceAngle]
  all_goals constructor <;> nlinarith only [h01',h12',h23',h0,h1,h2,h3,h3pi,hh,Real.pi_pos]

/-- This discharges the previous explicit arccos/source-order goal from
existing root/mesh finite checks alone. No closure premise is needed. -/
theorem sourceAngleGeometry : SourceAngleGeometryGoal :=
  ⟨all_source_coordinates,all_cyclic_gaps_in_pi⟩


end
end DiskCovering.N11.Root.RootSourceAngles11
