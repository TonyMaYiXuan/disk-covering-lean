module

public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-!
The directional footprint of a physical segment in an open half-plane.
Its explicit polar lift lies between the two endpoint lifts.  This permits
one endpoint to use a sharper marked estimate without charging a second
full disk cap.  Negative traversal and zero angular increment are included.
-/

namespace DiskCovering.Geometry.Rod.AngularSegment
open DiskCovering.Geometry.Basic (blend blend_linear cross dot length length_nonneg vsmul)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle CentralPatch.DiskRayCone DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

theorem lift_open_window {p : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p) :
    angleLift p a-a ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have hb := angleLift_mem p a
  have hc := relative_cos hp
  have hpos : 0 < Real.cos (angleLift p a-a) := by
    have hd : angleLift p a-a=Real.arcsin (relativeSine p a) := by
      dsimp [angleLift]
      ring
    rw [hd, hc]
    exact div_pos hp (length_pos_of_projection hp)
  constructor
  · apply lt_of_le_of_ne hb.1
    intro he
    rw [← he, Real.cos_neg, Real.cos_pi_div_two] at hpos
    exact lt_irrefl _ hpos
  · apply lt_of_le_of_ne hb.2
    intro he
    rw [he, Real.cos_pi_div_two] at hpos
    exact lt_irrefl _ hpos

theorem cross_nonneg_of_lift_le {p q : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (horder : angleLift p a ≤ angleLift q a) : 0 ≤ cross p q := by
  have hpw := lift_open_window hp
  have hqw := lift_open_window hq
  have ht : angleLift q a-angleLift p a ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨sub_nonneg.mpr horder, by linarith [hpw.1,hqw.2]⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  rw [angleLift_represents hp, angleLift_represents hq, FiniteComplex.FiniteSectorPacking.cross_polar]
  exact mul_nonneg (mul_nonneg (length_nonneg p) (length_nonneg q)) hs

theorem lift_le_of_cross_nonneg {p q : Point} {a : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (hcross : 0 ≤ cross p q) : angleLift p a ≤ angleLift q a := by
  by_contra! hbad
  have hpw := lift_open_window hp
  have hqw := lift_open_window hq
  have hdelta0 : 0 < angleLift p a-angleLift q a := sub_pos.mpr hbad
  have hdeltaPi : angleLift p a-angleLift q a < Real.pi := by
    linarith [hpw.2,hqw.1]
  have hs := Real.sin_pos_of_pos_of_lt_pi hdelta0 hdeltaPi
  have hsinneg : Real.sin (angleLift q a-angleLift p a) < 0 := by
    rw [show angleLift q a-angleLift p a=-(angleLift p a-angleLift q a) by ring,
      Real.sin_neg]
    linarith
  have hformula : cross p q=length p*length q*
      Real.sin (angleLift q a-angleLift p a) := by
    conv_lhs => rw [angleLift_represents hp, angleLift_represents hq,
      FiniteComplex.FiniteSectorPacking.cross_polar]
  have hprod : 0 < length p*length q :=
    mul_pos (length_pos_of_projection hp) (length_pos_of_projection hq)
  have hnegative := mul_neg_of_pos_of_neg hprod hsinneg
  rw [← hformula] at hnegative
  exact not_lt_of_ge hcross hnegative

theorem blend_projection_pos {p q : Point} {a t : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < dot (unitPoint a) (blend t p q) := by
  rw [blend_linear]
  have hlow := min_le_left (dot (unitPoint a) p) (dot (unitPoint a) q)
  have hhigh := min_le_right (dot (unitPoint a) p) (dot (unitPoint a) q)
  have h1 := mul_le_mul_of_nonneg_left hlow ht0
  have h2 := mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr ht1)
  have hm := lt_min hp hq
  nlinarith

theorem lift_blend_between {p q : Point} {a t : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (angleLift p a) (angleLift q a) ≤ angleLift (blend t p q) a ∧
      angleLift (blend t p q) a ≤ max (angleLift p a) (angleLift q a) := by
  have hb := blend_projection_pos hp hq ht0 ht1
  rcases le_total (angleLift p a) (angleLift q a) with horder | horder
  · have hc := cross_nonneg_of_lift_le hp hq horder
    have hpb : 0 ≤ cross p (blend t p q) := by
      have he : cross p (blend t p q)=(1-t)*cross p q := by
        dsimp [cross,blend]
        ring
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr ht1) hc
    have hbq : 0 ≤ cross (blend t p q) q := by
      have he : cross (blend t p q) q=t*cross p q := by
        dsimp [cross,blend]
        ring
      rw [he]
      exact mul_nonneg ht0 hc
    simpa only [min_eq_left horder,max_eq_right horder] using
      And.intro (lift_le_of_cross_nonneg hp hb hpb) (lift_le_of_cross_nonneg hb hq hbq)
  · have hc := cross_nonneg_of_lift_le hq hp horder
    have hqb : 0 ≤ cross q (blend t p q) := by
      have he : cross q (blend t p q)=t*cross q p := by
        dsimp [cross,blend]
        ring
      rw [he]
      exact mul_nonneg ht0 hc
    have hbp : 0 ≤ cross (blend t p q) p := by
      have he : cross (blend t p q) p=(1-t)*cross q p := by
        dsimp [cross,blend]
        ring
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr ht1) hc
    simpa only [min_eq_right horder,max_eq_left horder] using
      And.intro (lift_le_of_cross_nonneg hq hb hqb) (lift_le_of_cross_nonneg hb hp hbp)

theorem lift_blend_midpoint_window {p q : Point} {a t : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |angleLift (blend t p q) a-(angleLift p a+angleLift q a)/2| ≤
      |angleLift p a-angleLift q a|/2 := by
  have hb := lift_blend_between hp hq ht0 ht1
  rcases le_total (angleLift p a) (angleLift q a) with horder | horder
  · rw [min_eq_left horder,max_eq_right horder] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  · rw [min_eq_right horder,max_eq_left horder] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr horder)]
    exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩

def segmentCapCenter (p q : Point) (a : ℝ) : ℝ :=
  normalizeCenter (((angleLift p a+angleLift q a)/2)/(2*Real.pi))

theorem segmentCapCenter_mem (p q : Point) (a : ℝ) :
    segmentCapCenter p q a ∈ Set.Icc (0 : ℝ) 1 := normalizeCenter_mem _

/-- Different endpoint estimates share one actual phase center.  The sum
A+B is the full angular width of the physical segment, not a half-width. -/
theorem segment_cap {p q : Point} {a t scale u A B W : ℝ}
    (hp : 0 < dot (unitPoint a) p) (hq : 0 < dot (unitPoint a) q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hscale : 0 < scale)
    (hray : blend t p q=vsmul scale (boundaryPoint u))
    (hpA : |angleLift p a-a| ≤ A) (hqB : |angleLift q a-a| ≤ B)
    (hwidth : A+B ≤ 2*Real.pi*W) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (segmentCapCenter p q a) W u := by
  have hdiff : |angleLift p a-angleLift q a| ≤ A+B := by
    calc
      _ = |(angleLift p a-a)+(a-angleLift q a)| := by congr 1; ring
      _ ≤ |angleLift p a-a|+|a-angleLift q a| := abs_add_le _ _
      _ = |angleLift p a-a|+|angleLift q a-a| := by rw [abs_sub_comm a]
      _ ≤ A+B := add_le_add hpA hqB
  have hb := lift_blend_midpoint_window hp hq ht0 ht1
  have hwindow : |angleLift (blend t p q) a-(angleLift p a+angleLift q a)/2| ≤
      Real.pi*W := by linarith
  exact periodicCap_of_phase_normalized
    (angleLift_represents (blend_projection_pos hp hq ht0 ht1)) hray hscale hwindow

end
end DiskCovering.Geometry.Rod.AngularSegment
