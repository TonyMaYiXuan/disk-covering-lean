module

public import DiskCovering.N5.Configuration
public import DiskCovering.N5.Root.Contacts
import DiskCovering.Geometry.Circle.CircleArcConvexity
import DiskCovering.Geometry.Circle.CirclePairInnerPoint
import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N5.Upper
open Root.Construction (a b coordinates_bounds join2_unit join3_unit left left_inner left_join3 points q reflect residual right right_first right_inner right_join2 shoulder shoulder_contacts x2 x3 y2 y3)
open Geometry.Basic (blend sqDist_pos sqNorm sqNorm_nonneg unitDisk_iff vadd vsub)

open Geometry.Wheel.RelativeBoundaryAngle

private theorem blend_distance_le {p q c : Point} {t R : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : sqDist p c ≤ R) (hq : sqDist q c ≤ R) :
    sqDist (blend t p q) c ≤ R := by
  rw [Geometry.Circle.CirclePairInnerPoint.blend_sqDist]
  have h1 := mul_le_mul_of_nonneg_left hp ht0
  have h2 := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht1)
  have h3 := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sqNorm_nonneg (vsub p q))
  change 0 ≤ t*(1-t)*sqDist p q at h3
  linarith

private theorem upper_unitPoint {p : Point} (h : sqNorm p = 1) (hy : 0 ≤ p.2) :
    unitPoint (Real.arccos p.1) = p := by
  have hp0 : -1 ≤ p.1 := by
    unfold sqNorm at h
    nlinarith [sq_nonneg p.2]
  have hp1 : p.1 ≤ 1 := by
    unfold sqNorm at h
    nlinarith [sq_nonneg p.2]
  apply Prod.ext <;> simp only [unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint, one_mul]
  · exact Real.cos_arccos hp0 hp1
  · rw [Real.sin_arccos, show 1-p.1^2 = p.2^2 by unfold sqNorm at h; linarith]
    exact Real.sqrt_sq hy

private theorem upper_arc_distance_le {a b p c : Point} {r : ℝ}
    (hr : r^2 < 1) (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hp : sqNorm p = 1)
    (ha0 : 0 ≤ a.2) (hb0 : 0 ≤ b.2) (hp0 : 0 ≤ p.2)
    (hap : p.1 ≤ a.1) (hpb : b.1 ≤ p.1)
    (hca : sqDist a c ≤ r^2) (hcb : sqDist b c ≤ r^2) :
    sqDist p c ≤ r^2 := by
  rw [← upper_unitPoint hp hp0]
  apply Geometry.Circle.CircleArcConvexity.unit_arc_mem_disk hr (Real.arccos_le_arccos hap)
    (Real.arccos_le_arccos hpb)
  · linarith [Real.arccos_nonneg a.1, Real.arccos_le_pi b.1]
  · rwa [upper_unitPoint ha ha0]
  · rwa [upper_unitPoint hb hb0]

private theorem axis_distance_le {a b c : ℝ} {p center : Point} {R : ℝ}
    (ha : a ≤ p.1) (hb : p.1 ≤ b) (hp : p.2 = c)
    (hl : sqDist (a,c) center ≤ R) (hr : sqDist (b,c) center ≤ R) :
    sqDist p center ≤ R := by
  by_cases h : a = b
  · have he : p = (a,c) := Prod.ext (le_antisymm (h ▸ hb) ha) hp
    rwa [he]
  · have hab : a < b := lt_of_le_of_ne (ha.trans hb) h
    let t := (p.1-a)/(b-a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hab).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).2 (by linarith)
    have he : p = blend t (b,c) (a,c) := by
      apply Prod.ext
      · dsimp [blend, t]
        field_simp [sub_ne_zero.mpr (ne_of_gt hab)]
        ring
      · dsimp [blend]
        rw [hp]
        ring
    rw [he]
    exact blend_distance_le ht0 ht1 hr hl

/-- A ray from an interior point meets the boundary of the upper half-disk
after passing its specified point in that half-disk. -/
private theorem upper_half_disk_ray {p Q : Point} (hp : sqNorm p ≤ 1) (hpy : 0 ≤ p.2)
    (hQ : sqNorm Q < 1) (hne : p ≠ Q) :
    ∃ x : Point, sqNorm x ≤ 1 ∧ 0 ≤ x.2 ∧ (sqNorm x = 1 ∨ x.2 = 0) ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t x Q := by
  let m := sqDist p Q
  have hm : 0 < m := sqDist_pos hne
  let T := 1 + 4/m
  have hT : 1 ≤ T := by dsimp [T]; linarith [show 0 ≤ 4/m by positivity]
  let line (s : ℝ) := blend s p Q
  let f (s : ℝ) := max (sqNorm (line s)) (1-(line s).2)
  have hf : Continuous f := by unfold f line blend sqNorm; fun_prop
  have hbase : f 1 ≤ 1 := by
    simpa [f, line, blend, max_le_iff] using And.intro hp (show 1-p.2 ≤ 1 by linarith)
  have hnorm : 1 < sqNorm (line T) := by
    have hdist : sqDist (line T) Q = T^2*m := by unfold line blend m sqDist; ring
    have hpar : 2*(sqNorm (line T)+sqNorm Q)-sqDist (line T) Q =
        sqNorm (vadd (line T) Q) := by unfold sqNorm sqDist vadd; ring
    have hTm : T*m = 4+m := by
      unfold T
      field_simp [ne_of_gt hm]
      ring
    have hbig := mul_le_mul_of_nonneg_right hT (show 0 ≤ T*m by positivity)
    have hreassoc : T*(T*m) = T^2*m := by ring
    rw [one_mul, hreassoc, hTm] at hbig
    have hnon := sqNorm_nonneg (vadd (line T) Q)
    linarith
  have hfar : 1 ≤ f T := le_trans hnorm.le (le_max_left _ _)
  obtain ⟨s, hs, hsval⟩ := intermediate_value_Icc hT hf.continuousOn ⟨hbase, hfar⟩
  have hb : sqNorm (line s) ≤ 1 ∧ 1-(line s).2 ≤ 1 := max_le_iff.mp hsval.le
  have hx0 : 0 ≤ (line s).2 := by linarith [hb.2]
  have hxedge : sqNorm (line s) = 1 ∨ (line s).2 = 0 := by
    rcases le_total (sqNorm (line s)) (1-(line s).2) with h | h
    · right
      change max (sqNorm (line s)) (1-(line s).2) = 1 at hsval
      rw [max_eq_right h] at hsval
      linarith
    · left
      exact (max_eq_left h).symm.trans hsval
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  refine ⟨line s, hb.1, hx0, hxedge, 1/s, by positivity, (div_le_one hs0).2 hs.1, ?_⟩
  apply Prod.ext <;> dsimp [line, blend] <;> field_simp [ne_of_gt hs0] <;> ring

private def common : Point := (-0.04, 0.24)

private theorem common_all {r u : ℝ} (hr : 0.6093 < r ∧ r < 0.6095)
    (hu : 0.4856 < u ∧ u < 0.4859) :
    sqDist common (right r u) ≤ r^2 ∧ sqDist common (shoulder r u) ≤ r^2 ∧
      sqDist common (left r u) ≤ r^2 := by
  obtain ⟨ha, hb, hq, hx2, hy2, hx3, hy3⟩ := coordinates_bounds hr hu
  have hr2 : 0.6093^2 < r^2 := by gcongr; exact hr.1
  have sq_bound {x M : ℝ} (hl : -M ≤ x) (hh : x ≤ M) : x^2 ≤ M^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ M+x by linarith only [hl])]
  constructor
  · change (-0.04-a u)^2 + (0.24-b r u)^2 ≤ r^2
    have hx : (-0.04-a u)^2 ≤ 0.555^2 := sq_bound (by linarith [ha.2]) (by linarith [ha.1])
    have hy : (0.24-b r u)^2 ≤ 0.129^2 := sq_bound (by linarith [hb.2]) (by linarith [hb.1])
    linarith
  constructor
  · change (-0.04-(1/2*x2 r u+(1-1/2)*x3 r u))^2 +
      (0.24-(1/2*y2 r u+(1-1/2)*y3 r u))^2 ≤ r^2
    have hx : (-0.04-(1/2*x2 r u+(1-1/2)*x3 r u))^2 ≤ 0.235^2 :=
      sq_bound (by linarith [hx2.2, hx3.2]) (by linarith [hx2.1, hx3.1])
    have hy : (0.24-(1/2*y2 r u+(1-1/2)*y3 r u))^2 ≤ 0.535^2 :=
      sq_bound (by linarith [hy2.2, hy3.2]) (by linarith [hy2.1, hy3.1])
    linarith
  · change (-0.04- -q r u)^2 + (0.24-0)^2 ≤ r^2
    rw [sub_neg_eq_add]
    have hx : (-0.04+q r u)^2 ≤ 0.542^2 := sq_bound (by linarith [hq.1]) (by linarith [hq.2])
    linarith

private theorem upper_boundary_cover {r u : ℝ} (hr : 0.6093 < r ∧ r < 0.6095)
    (hu : 0.4856 < u ∧ u < 0.4859) (hres : residual r u = 0) {p : Point}
    (hp : sqNorm p ≤ 1) (hy : 0 ≤ p.2) (hbd : sqNorm p = 1 ∨ p.2 = 0) :
    sqDist p (right r u) ≤ r^2 ∨ sqDist p (shoulder r u) ≤ r^2 ∨
      sqDist p (left r u) ≤ r^2 := by
  obtain ⟨_, _, hq, hx2, hy2, hx3, hy3⟩ := coordinates_bounds hr hu
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hur : u ≤ r := by linarith [hu.2, hr.1]
  have hu1 : u < 1 := by linarith [hu.2]
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have hrs : r^2 < 1 := by nlinarith [hr.2]
  have h2 := join2_unit hu0 hur hu1
  have h3 := join3_unit hu0 hur hu1 hr1
  have hR1 := (right_first hu0 hur).le
  have hR2 := (right_join2 hu0 hur hu1).le
  have hS := shoulder_contacts hu0 hur hu1 hr1
  have hL3 := (left_join3 hu0 hur hu1 hr1 hres).le
  have hL4 : sqDist (-1,0) (left r u) ≤ r^2 := by
    change (-1- -q r u)^2 + (0-0)^2 ≤ r^2
    rw [sub_neg_eq_add]
    have h0 : 0 ≤ 1-q r u := by linarith [hq.2]
    have h1 : 1-q r u ≤ r := by linarith [hq.1, hr.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg hr0 h0)]
  have hpx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    unfold sqNorm at hp
    constructor <;> nlinarith [sq_nonneg p.2]
  rcases hbd with hunit | haxis
  · by_cases hp2 : x2 r u ≤ p.1
    · exact Or.inl (upper_arc_distance_le hrs (by norm_num [sqNorm]) h2 hunit
        (by norm_num) (by change 0 ≤ y2 r u; linarith [hy2.1]) hy hpx.2 hp2 hR1 hR2)
    · by_cases hp3 : x3 r u ≤ p.1
      · exact Or.inr (Or.inl (upper_arc_distance_le hrs h2 h3 hunit
          (by change 0 ≤ y2 r u; linarith [hy2.1]) (by change 0 ≤ y3 r u; linarith [hy3.1])
          hy (le_of_not_ge hp2) hp3 hS.1.le hS.2.le))
      · exact Or.inr (Or.inr (upper_arc_distance_le hrs h3 (by norm_num [sqNorm]) hunit
          (by change 0 ≤ y3 r u; linarith [hy3.1]) (by norm_num) hy
          (le_of_not_ge hp3) hpx.1 hL3 hL4))
  · by_cases hx : 1-2*u ≤ p.1
    · exact Or.inl (axis_distance_le hx hpx.2 haxis (right_inner hu0 hur).le hR1)
    · exact Or.inr (Or.inr (axis_distance_le hpx.1 (le_of_not_ge hx) haxis hL4 (left_inner r u).le))

private theorem upper_half_cover {r u : ℝ} (hr : 0.6093 < r ∧ r < 0.6095)
    (hu : 0.4856 < u ∧ u < 0.4859) (hres : residual r u = 0)
    {p : Point} (hp : sqNorm p ≤ 1) (hy : 0 ≤ p.2) :
    sqDist p (right r u) ≤ r^2 ∨ sqDist p (shoulder r u) ≤ r^2 ∨
      sqDist p (left r u) ≤ r^2 := by
  obtain ⟨hCr, hCs, hCl⟩ := common_all hr hu
  by_cases he : p = common
  · exact Or.inl (he ▸ hCr)
  obtain ⟨x, hx, hxy, hbd, t, ht0, ht1, hpEq⟩ :=
    upper_half_disk_ray hp hy (by norm_num [common, sqNorm]) he
  rw [hpEq]
  rcases upper_boundary_cover hr hu hres hx hxy hbd with hR | hS | hL
  · exact Or.inl (blend_distance_le ht0 ht1 hR hCr)
  · exact Or.inr (Or.inl (blend_distance_le ht0 ht1 hS hCs))
  · exact Or.inr (Or.inr (blend_distance_le ht0 ht1 hL hCl))

private theorem reflect_distance (p c : Point) : sqDist (reflect p) c = sqDist p (reflect c) := by
  unfold reflect sqDist
  dsimp only []
  ring

/-- The atlas configuration covers the whole disk at a contact root in its
rational branch box. -/
theorem covers_points {r u : ℝ} (hr : 0.6093 < r ∧ r < 0.6095)
    (hu : 0.4856 < u ∧ u < 0.4859) (hres : residual r u = 0) :
    covers 5 (points r u) r := by
  refine ⟨by linarith [hr.1], fun p hp => ?_⟩
  have hnorm := (unitDisk_iff p).mp hp
  by_cases hy : 0 ≤ p.2
  · rcases upper_half_cover hr hu hres hnorm hy with hR | hS | hL
    · exact ⟨0, hR⟩
    · exact ⟨1, hS⟩
    · exact ⟨2, hL⟩
  · have hunit : sqNorm (reflect p) ≤ 1 := by simpa [sqNorm, reflect] using hnorm
    rcases upper_half_cover hr hu hres hunit (show 0 ≤ -p.2 by linarith) with hR | hS | hL
    · exact ⟨4, (reflect_distance _ _).symm ▸ hR⟩
    · exact ⟨3, (reflect_distance _ _).symm ▸ hS⟩
    · refine ⟨2, ?_⟩
      change sqDist p (left r u) ≤ r^2
      rw [reflect_distance] at hL
      simpa only [reflect, left, neg_zero] using hL

end DiskCovering.N5.Upper
