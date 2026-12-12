module

public import DiskCovering.N21.Lower.Classification.MarkedCalculus
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-! The marked single-edge footprint is obtained from the actual common
face witness and the particular endpoint whose disk contains the origin.
The cap's center is computed once from the two actual endpoint lifts.
-/

namespace DiskCovering.N21.Lower.Classification.MarkedSingleGeometry
open Geometry.Basic (blend dot length length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul)

open Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.RelativeLiftAngle
open Geometry.CentralPatch.DiskRayCone Geometry.Rod.AngularSegment
noncomputable section

private theorem dist_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

theorem segment_cap_of_angle {p q : Point} {a u scale t W : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hscale : 0 < scale)
    (hray : blend t p q = vsmul scale (boundaryPoint u))
    (hangle : angle p q ≤ 2*Real.pi*W) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (segmentCapCenter p q a) W u := by
  have hpw := lift_open_window hp
  have hqw := lift_open_window hq
  have hdelta : angleLift q a-angleLift p a ∈ Set.Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [hpw.1, hpw.2, hqw.1, hqw.2]
  have hvalue := Geometry.Basic.SignedAngle.value_of_polar_lifts
    (length_pos_of_projection hp) (length_pos_of_projection hq)
    (angleLift_represents hp) (angleLift_represents hq) hdelta
  have habs : |angleLift p a-angleLift q a|=angle p q := by
    rw [abs_sub_comm]
    rw [← hvalue, Geometry.Basic.SignedAngle.abs_value]
  have hwindow := lift_blend_midpoint_window hp hq ht.1 ht.2
  rw [habs] at hwindow
  apply periodicCap_of_phase_normalized
    (angleLift_represents (blend_projection_pos hp hq ht.1 ht.2)) hray hscale
  linarith

theorem witness_length_upper {w p : Point} {r : ℝ}
    (hr : 0 ≤ r) (hp : length p ≤ r) (hwp : sqDist w p ≤ r^2) :
    length w ≤ 2*r := by
  have hd := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr hwp
  have ht := length_vsub_triangle w p (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

/-- The same common witness forces the marked owner's domain T≤3. -/
theorem owner_three {O w p : Point} {r T : ℝ}
    (hr : 0 < r) (hTO : r*T ≤ length O) (hp : length p ≤ r)
    (hwp : sqDist w p ≤ r^2) (hwO : sqDist w O ≤ r^2) : T ≤ 3 := by
  have hw := witness_length_upper hr.le hp hwp
  have hd := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr.le hwO
  have ht := length_vsub_triangle O w (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, length_vsub_swap O w] at ht
  have hm : r*T ≤ 3*r := by linarith
  apply (mul_le_mul_iff_of_pos_left hr).mp
  nlinarith

theorem physical_single_angle {O w p q : Point} {r T : ℝ}
    (hr : 0 < r) (hT : 11/4 ≤ T) (hTO : r*T ≤ length O)
    (hp : length p ≤ r) (hwp : sqDist w p ≤ r^2)
    (hwq : sqDist w q ≤ r^2) (hwO : sqDist w O ≤ r^2) :
    angle p q ≤ Real.arcsin (1/(T-1))+Real.arccos ((T-1)/2) := by
  have hw2 := witness_length_upper hr.le hp hwp
  have hdO := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr.le hwO
  have ht := length_vsub_triangle O w (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, length_vsub_swap O w] at ht
  have hlower : r*(T-1) ≤ length w := by nlinarith
  have hTmul := mul_le_mul_of_nonneg_left hT hr.le
  have hT1 : 0 < T-1 := by linarith
  have hw : r < length w := by nlinarith
  have hw0 : 0 < length w := hr.trans hw
  have hdeep : 2*r^2 ≤ sqNorm w := by
    rw [← length_sq w]
    have hlow : 7*r/4 ≤ length w := by nlinarith
    have hproduct : 0 ≤ (length w-7*r/4)*(length w+7*r/4) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg r]
  have hpw : sqDist p w ≤ r^2 := by rwa [dist_swap]
  have hqw : sqDist q w ≤ r^2 := by rwa [dist_swap]
  have ha := Geometry.Rod.AngularWitness.origin_witness_angle hr hw hw2 hdeep hp hpw hqw
  have hacos : Real.arccos (length w/(2*r)) ≤ Real.arccos ((T-1)/2) := by
    apply Real.arccos_le_arccos
    apply (le_div_iff₀ (by positivity : 0 < 2*r)).mpr
    nlinarith
  have hasin : Real.arcsin (r/length w) ≤ Real.arcsin (1/(T-1)) := by
    apply Real.arcsin_le_arcsin
    apply (div_le_div_iff₀ hw0 hT1).mpr
    nlinarith
  linarith

/-- Both orientations are allowed; `marked` says which original endpoint
is the actual disk covering the origin. -/
theorem physical_single_cap {O w p q : Point} {r T scale t u : ℝ}
    (hr : 0 < r) (hT : 11/4 ≤ T) (hTO : r*T ≤ length O)
    (marked : length p ≤ r ∨ length q ≤ r)
    (hwp : sqDist w p ≤ r^2) (hwq : sqDist w q ≤ r^2)
    (hwO : sqDist w O ≤ r^2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < scale)
    (hray : blend t p q = vsmul scale (boundaryPoint u)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (segmentCapCenter p q (phase w))
      ((Real.arcsin (1/(T-1))+Real.arccos ((T-1)/2))/(2*Real.pi)) u := by
  have hdO := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr.le hwO
  have htriangle := length_vsub_triangle O w (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, length_vsub_swap O w] at htriangle
  have hTmul := mul_le_mul_of_nonneg_left hT hr.le
  have hw : r < length w := by nlinarith
  have hpw : sqDist p w ≤ r^2 := by rwa [dist_swap]
  have hqw : sqDist q w ≤ r^2 := by rwa [dist_swap]
  have hp := projection_pos_of_disk hr.le hw hpw
  have hq := projection_pos_of_disk hr.le hw hqw
  apply segment_cap_of_angle hp hq ht hs hray
  have ha : angle p q ≤ Real.arcsin (1/(T-1))+Real.arccos ((T-1)/2) := by
    rcases marked with hm | hm
    · exact physical_single_angle hr hT hTO hm hwp hwq hwO
    · have hh := physical_single_angle hr hT hTO hm hwq hwp hwO
      rwa [angle_symm] at hh
  have he : 2*Real.pi*((Real.arcsin (1/(T-1))+
      Real.arccos ((T-1)/2))/(2*Real.pi)) =
      Real.arcsin (1/(T-1))+Real.arccos ((T-1)/2) := by
    field_simp [Real.pi_ne_zero]
  rwa [he]

end
end DiskCovering.N21.Lower.Classification.MarkedSingleGeometry
