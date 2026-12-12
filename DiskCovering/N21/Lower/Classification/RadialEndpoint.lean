module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Continuous endpoint geometry consumed by the B14 nonwheel rational grid.
A grid cell pays for the same actual endpoint radius in its outer support
and in its inner ear.  The two algebraic gates below bound the true vector
angle directly; no derivative or concavity hypothesis for an optimized
angle function is required.
-/

namespace DiskCovering.N21.Lower.Classification.RadialEndpoint
open Geometry.Radial (sqDist_vsmul)
open Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsmul)

open Geometry.Basic.VectorAngle Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

private theorem distance_gram (x w : Point) :
    sqDist x w = (length x)^2 + (length w)^2 -
      2 * (length x * length w * Real.cos (angle x w)) := by
  rw [sqDist_eq,← length_sq x,← length_sq w,gram]

/-- A unit rod reaching a point outside the unit disk has a positive Gram
product, a nonzero near endpoint, and a strictly acute polar angle. -/
theorem rod_acute {x w : Point} (hw : 1 < length w)
    (hrod : sqDist x w ≤ 1) :
    0 < length x ∧ 0 < Real.cos (angle x w) ∧ angle x w < Real.pi/2 := by
  have hw0 : 0 < length w := by linarith
  have hx0 := length_nonneg x
  have hd : 0 < dot x w := by
    have hid := sqDist_eq x w
    rw [← length_sq x,← length_sq w] at hid
    nlinarith [sq_nonneg (length x),sq_nonneg (length w-1)]
  have hprod : 0 < length x * length w :=
    hd.trans_le (dot_le_length_mul x w)
  have hx : 0 < length x := by
    by_contra! hnot
    have he : length x = 0 := le_antisymm hnot hx0
    rw [he,zero_mul] at hprod
    linarith
  have hc : 0 < Real.cos (angle x w) := by
    by_contra! hnot
    have hm := mul_nonpos_of_nonneg_of_nonpos hprod.le hnot
    rw [← gram] at hm
    linarith
  have ha := angle_mem_Icc x w
  have hh : angle x w < Real.pi/2 := by
    by_contra! hnot
    have hm := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : 0 ≤ Real.pi/2) ha.2 hnot
    rw [Real.cos_pi_div_two] at hm
    linarith
  exact ⟨hx,hc,hh⟩

/-- A direct radial cap on an actual unit rod.  Each alternative is exactly
one rational-interval gate used by the full (arc, endpoint-radius) grid. -/
theorem rod_angle_cap {x w : Point} {R D e : ℝ}
    (hR : 1 < R) (_hD : 0 < D) (hE : 0 ≤ e ∧ e ≤ 1/2)
    (hw : R ≤ length w) (hx : length x ≤ D) (hrod : sqDist x w ≤ 1)
    (hgate : 1 ≤ R^2 * Real.sin (Real.pi*e)^2 ∨
      (D ≤ R*Real.cos (Real.pi*e) ∧
        1 ≤ R^2+D^2-2*R*D*Real.cos (Real.pi*e))) :
    angle x w / Real.pi ≤ e := by
  have hw1 : 1 < length w := hR.trans_le hw
  obtain ⟨hx0,hcos0,hacute⟩ := rod_acute hw1 hrod
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < length w := by linarith
  have he0 : 0 ≤ Real.pi*e := mul_nonneg Real.pi_pos.le hE.1
  have hehi : Real.pi*e ≤ Real.pi/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hE.2 Real.pi_pos.le]
  have hepi : Real.pi*e ≤ Real.pi := by linarith [Real.pi_pos]
  have hcosE0 : 0 ≤ Real.cos (Real.pi*e) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hehi⟩
  have hcosE1 := Real.cos_le_one (Real.pi*e)
  have hsinE0 := Real.sin_nonneg_of_nonneg_of_le_pi he0 hepi
  have hdist := distance_gram x w
  have hangle : angle x w ≤ Real.pi*e := by
    by_contra! hnot
    have hcoslt := Real.cos_lt_cos_of_nonneg_of_le_pi he0
      (angle_mem_Icc x w).2 hnot
    rcases hgate with hsin | ⟨hDcos,hquad⟩
    · have hsinlt : Real.sin (Real.pi*e) < Real.sin (angle x w) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hacute.le hnot
      have hsinPos : 0 < Real.sin (angle x w) := hsinE0.trans_lt hsinlt
      have hsinSquare : Real.sin (Real.pi*e)^2 < Real.sin (angle x w)^2 := by
        have hp := mul_pos (sub_pos.mpr hsinlt)
          (show 0 < Real.sin (angle x w)+Real.sin (Real.pi*e) by linarith)
        nlinarith
      have hR2 : R^2 ≤ (length w)^2 := by
        have h := mul_le_mul hw hw hR0.le (hR0.le.trans hw)
        nlinarith
      have hscale := mul_le_mul_of_nonneg_right hR2
        (sq_nonneg (Real.sin (angle x w)))
      have hstrict := mul_lt_mul_of_pos_left hsinSquare (sq_pos_of_pos hR0)
      have hcircle := congrArg (fun t : ℝ => (length w)^2*t)
        (Real.sin_sq_add_cos_sq (angle x w))
      have hprojection : (length w)^2 * Real.sin (angle x w)^2 ≤ 1 := by
        nlinarith [sq_nonneg (length x-length w*Real.cos (angle x w))]
      linarith
    · have hDleR : D ≤ R := by
        have hh := mul_le_mul_of_nonneg_left hcosE1 hR0.le
        nlinarith
      have hxc : length x * Real.cos (Real.pi*e) ≤ length x := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hcosE1 hx0.le
      have hfirst : 0 ≤ length w+R-2*length x*Real.cos (Real.pi*e) := by
        nlinarith
      have hsecond : 0 ≤ 2*R*Real.cos (Real.pi*e)-D-length x := by
        linarith
      have hprod₁ := mul_nonneg (sub_nonneg.mpr hw) hfirst
      have hprod₂ := mul_nonneg (sub_nonneg.mpr hx) hsecond
      have hcompare : R^2+D^2-2*R*D*Real.cos (Real.pi*e) ≤
          (length w)^2+(length x)^2-
            2*length w*length x*Real.cos (Real.pi*e) := by
        nlinarith
      have hstrict := mul_pos
        (show 0 < 2*length x*length w by positivity)
        (sub_pos.mpr hcoslt)
      nlinarith
  exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith)

/-- The complete tangency shadow of one unit rod, including its tangential
endpoint.  This is the analytic tail bound for arbitrarily large radii. -/
theorem rod_angle_shadow {x w : Point} (hwr : 1 < length w)
    (hrod : sqDist x w ≤ 1) :
    angle x w / Real.pi ≤ Real.arcsin (1/length w) / Real.pi := by
  have hw0 : 0 < length w := by linarith
  obtain ⟨hx0,_,_⟩ := rod_acute hwr hrod
  have hratio0 : 0 ≤ 1/length w := by positivity
  have hratio1 : 1/length w ≤ 1 := (div_le_one hw0).2 hwr.le
  have hasin0 : 0 ≤ Real.arcsin (1/length w) := by
    have h := Real.arcsin_le_arcsin hratio0
    simpa only [Real.arcsin_zero] using h
  have he : 0 ≤ Real.arcsin (1/length w)/Real.pi ∧
      Real.arcsin (1/length w)/Real.pi ≤ 1/2 := by
    refine ⟨div_nonneg hasin0 Real.pi_pos.le,?_⟩
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.arcsin_le_pi_div_two (1/length w)]
  have hphase : Real.pi*(Real.arcsin (1/length w)/Real.pi) =
      Real.arcsin (1/length w) := by field_simp [Real.pi_ne_zero]
  have hsin := Real.sin_arcsin (by linarith : -1 ≤ 1/length w) hratio1
  apply rod_angle_cap hwr hx0 he le_rfl le_rfl hrod
  left
  rw [hphase,hsin]
  have heq : (length w)^2*(1/length w)^2=1 := by field_simp [hw0.ne']
  exact heq.ge

theorem rod_angle_shadow_of_lower {x w : Point} {R : ℝ}
    (hR : 1 < R) (hw : R ≤ length w) (hrod : sqDist x w ≤ 1) :
    angle x w / Real.pi ≤ Real.arcsin (1/R)/Real.pi := by
  have hR0 : 0 < R := by linarith
  have hw0 := hR0.trans_le hw
  have hratio : 1/length w ≤ 1/R := by
    apply (div_le_div_iff₀ hw0 hR0).2
    simpa using hw
  have ha := Real.arcsin_le_arcsin hratio
  exact (rod_angle_shadow (hR.trans_le hw) hrod).trans
    (div_le_div_of_nonneg_right ha Real.pi_pos.le)

private theorem abs_cross (u v : Point) :
    |cross u v| = length u*length v*Real.sin (angle u v) := by
  by_cases hc : 0 ≤ cross u v
  · rw [abs_of_nonneg hc]
    exact cross_eq_of_nonneg hc
  · have hn := (lt_of_not_ge hc).le
    rw [abs_of_nonpos hn,cross_eq_of_nonpos hn,neg_neg]

/-- The unoriented vector angle satisfies the triangle inequality on three
actual nonzero vectors.  The proof uses the exact two-dimensional Gram
composition and keeps both possible signs of each cross product. -/
theorem angle_triangle {u v w : Point}
    (hu : 0 < length u) (hv : 0 < length v) (hw : 0 < length w) :
    angle u w ≤ angle u v + angle v w := by
  have hsum0 : 0 ≤ angle u v+angle v w :=
    add_nonneg (angle_mem_Icc u v).1 (angle_mem_Icc v w).1
  by_cases hsum : angle u v+angle v w ≤ Real.pi
  · have hid : dot u v*dot v w-cross u v*cross v w =
        (length v)^2*dot u w := by
      rw [length_sq]
      dsimp [dot,cross,sqNorm]
      ring
    have hcross : cross u v*cross v w ≤
        |cross u v| * |cross v w| := by
      simpa only [abs_mul] using le_abs_self (cross u v*cross v w)
    rw [abs_cross,abs_cross] at hcross
    rw [gram u v,gram v w,gram u w] at hid
    have hcos : Real.cos (angle u v+angle v w) ≤ Real.cos (angle u w) := by
      apply le_of_mul_le_mul_left ?_
        (show 0 < (length v)^2*(length u*length w) by positivity)
      rw [Real.cos_add]
      nlinarith
    have h := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (angle_mem_Icc u w).1 (angle_mem_Icc u w).2,
      Real.arccos_cos hsum0 hsum] at h
    exact h
  · exact (angle_mem_Icc u w).2.trans (le_of_not_ge hsum)

/-- Scale one physical radius-ρ rod to the unit-rod theorem without
changing either actual ray. -/
theorem rod_angle_shadow_scaled {x w : Point} {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ρ < length w) (hrod : sqDist x w ≤ ρ^2) :
    angle x w / Real.pi ≤ Real.arcsin (ρ/length w)/Real.pi := by
  have hw0 := hρ.trans hw
  have hx0 := Geometry.Wheel.RelativeBoundaryAngle.length_pos_of_projection
    (Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hρ.le hw hrod)
  have hscale : 0 < 1/ρ := by positivity
  have hlen : length (vsmul (1/ρ) w)=(1/ρ)*length w :=
    Geometry.Wheel.RelativeLiftAngle.length_smul hscale.le w
  have hfar : 1 < length (vsmul (1/ρ) w) := by
    rw [hlen]
    have hq : 1 < length w/ρ := (one_lt_div hρ).2 hw
    simpa only [one_div, mul_comm, div_eq_mul_inv, mul_one] using hq
  have hunit : sqDist (vsmul (1/ρ) x) (vsmul (1/ρ) w) ≤ 1 := by
    rw [sqDist_vsmul]
    calc
      (1/ρ)^2*sqDist x w ≤ (1/ρ)^2*ρ^2 :=
        mul_le_mul_of_nonneg_left hrod (sq_nonneg _)
      _ = 1 := by field_simp [hρ.ne']
  have h := rod_angle_shadow hfar hunit
  rw [Geometry.Wheel.RelativeLiftAngle.angle_smul hscale hscale hx0 hw0,hlen] at h
  have hr : 1/((1/ρ)*length w)=ρ/length w := by field_simp [hρ.ne',hw0.ne']
  rwa [hr] at h

/-- Both actual endpoints in one disk avoiding the origin fit in its full
polar width.  This supplies one F cap for each positive support edge. -/
theorem disk_pair_angle_le_width {u v q : Point} {ρ : ℝ}
    (hρ : 0 < ρ) (hq : ρ < length q)
    (hu : sqDist u q ≤ ρ^2) (hv : sqDist v q ≤ ρ^2) :
    angle u v/(2*Real.pi) ≤ Geometry.CentralPatch.DiskRayCone.width q ρ := by
  have hu0 := Geometry.Wheel.RelativeBoundaryAngle.length_pos_of_projection
    (Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hρ.le hq hu)
  have hv0 := Geometry.Wheel.RelativeBoundaryAngle.length_pos_of_projection
    (Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hρ.le hq hv)
  have hq0 := hρ.trans hq
  have htri := angle_triangle hu0 hq0 hv0
  have ha := (div_le_iff₀ Real.pi_pos).1 (rod_angle_shadow_scaled hρ hq hu)
  have hb := (div_le_iff₀ Real.pi_pos).1 (rod_angle_shadow_scaled hρ hq hv)
  rw [angle_symm v q] at hb
  unfold Geometry.CentralPatch.DiskRayCone.width Geometry.CentralPatch.DiskRayCone.aperture
  apply (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).2
  have he : (Real.arcsin (ρ/length q)/Real.pi)*(2*Real.pi) =
      2*((Real.arcsin (ρ/length q)/Real.pi)*Real.pi) := by ring
  rw [he]
  linarith

/-- The same common face witness gives a bound using both actual endpoint
radii.  No three independent pair witnesses are substituted for the face. -/
theorem common_face_angle_cap {u w q : Point} {ρ : ℝ}
    (hρ : 0 < ρ) (hu : ρ ≤ length u) (hw : ρ ≤ length w)
    (hqu : sqDist q u ≤ ρ^2) (hqw : sqDist q w ≤ ρ^2) :
    angle u w ≤ Real.arcsin (ρ/length u)+Real.arcsin (ρ/length w) := by
  have hu0 := hρ.trans_le hu
  have hw0 := hρ.trans_le hw
  have hlen := edgeLength_le_of_common_disk hρ.le hqu hqw
  have hhalf : edgeLength u w/2 ≤ ρ := by linarith
  have ha := angle_le_arcsin_endpoints hu0 hw0 (hhalf.trans hu) (hhalf.trans hw)
  have ha₁ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_right hhalf hu0.le)
  have ha₂ := Real.arcsin_le_arcsin
    (div_le_div_of_nonneg_right hhalf hw0.le)
  linarith

/-- Three points in the same radius-ρ disk, none of whose own radius-ρ
 disks covers the origin, cannot have positive sectors wrapping a half-turn.
The determinant weights give an exact convex-combination contradiction. -/
theorem outside_common_face_cross_pos {u v w q : Point} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hu : ρ < length u) (hv : ρ < length v) (hw : ρ < length w)
    (hqu : sqDist q u ≤ ρ^2) (hqv : sqDist q v ≤ ρ^2)
    (hqw : sqDist q w ≤ ρ^2)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) : 0 < cross u w := by
  by_contra! hnot
  have hwu : 0 ≤ cross w u := by
    have hs : cross w u = -cross u w := by dsimp [cross]; ring
    rw [hs]
    linarith
  have hsum : 0 < cross v w+cross w u+cross u v := by linarith
  have huSq : ρ^2 < sqNorm u := by
    have hp := mul_pos (sub_pos.mpr hu)
      (show 0 < length u+ρ by linarith)
    nlinarith [length_sq u]
  have hvSq : ρ^2 < sqNorm v := by
    have hp := mul_pos (sub_pos.mpr hv)
      (show 0 < length v+ρ by linarith)
    nlinarith [length_sq v]
  have hwSq : ρ^2 < sqNorm w := by
    have hp := mul_pos (sub_pos.mpr hw)
      (show 0 < length w+ρ by linarith)
    nlinarith [length_sq w]
  have hweighted :
      cross v w*sqDist q u + cross w u*sqDist q v + cross u v*sqDist q w =
        (cross v w+cross w u+cross u v)*sqNorm q +
          cross v w*sqNorm u + cross w u*sqNorm v + cross u v*sqNorm w := by
    dsimp [cross,sqDist,sqNorm]
    ring
  have hrod₁ := mul_le_mul_of_nonneg_left hqu hvw.le
  have hrod₂ := mul_le_mul_of_nonneg_left hqv hwu
  have hrod₃ := mul_le_mul_of_nonneg_left hqw huv.le
  have hfar₁ := mul_pos hvw (sub_pos.mpr huSq)
  have hfar₂ := mul_nonneg hwu (sub_nonneg.mpr hvSq.le)
  have hfar₃ := mul_nonneg huv.le (sub_nonneg.mpr hwSq.le)
  have hq0 := mul_nonneg hsum.le (sqNorm_nonneg q)
  nlinarith

/-- The ear's two actual positive edge angles are precisely its short
endpoint angle; the half-turn exclusion is proved from the common face. -/
theorem common_face_angle_add {u v w q : Point} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hu : ρ < length u) (hv : ρ < length v) (hw : ρ < length w)
    (hqu : sqDist q u ≤ ρ^2) (hqv : sqDist q v ≤ ρ^2)
    (hqw : sqDist q w ≤ ρ^2)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) :
    angle u v + angle v w = angle u w :=
  angle_add_of_cross_pos huv hvw
    (outside_common_face_cross_pos hρ hu hv hw hqu hqv hqw huv hvw)

end
end DiskCovering.N21.Lower.Classification.RadialEndpoint
