module

public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Root.ChartBounds
public import DiskCovering.N16.Root.GeometrySemantics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Actual geometry facts for the fixed N=16 root.  The estimates below use
the verified root-box circuits; the short-gap comparison is proved with the
real sine inequality, not supplied as an external premise. -/

namespace DiskCovering.N16.Root
open Geometry.Basic (cross dot vsmul)

open DiskCovering.N16.Root


set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem geometryFiniteFacts_actual : GeometryFiniteFacts := by
  have hrads := Root.Balance.root_box_radicands_positive
    (exactRoot.t, exactRoot.R) exactRoot.inBox
  have hchart := Root.Balance.chart_regular_of_box
    (exactRoot.t, exactRoot.R) exactRoot.inBox
  have haux := Root.Balance.root_auxiliary_coordinate_ranges
  rcases haux with ⟨hwx0, hwx1, hwy0, hwy1,
    hvx0, hvx1, hvy0, hvy1, _, _, _, _⟩
  have hregular : ImportRegular exactRoot := by
    refine ⟨hrads.1.le, hrads.2.le, hchart.b_norm, hchart.c_norm, hchart.delta⟩
  have hVx : 0 < (pointV exactRoot).1 := by
    simpa [pointV] using (show (0 : ℝ) < 18/10 by norm_num).trans hvx0
  have hVy0 : 0 < (pointV exactRoot).2 := by
    simpa [pointV] using (show (0 : ℝ) < 26/10 by norm_num).trans hvy0
  have hWx : 0 < (pointW exactRoot).1 := by
    simpa [pointW] using (show (0 : ℝ) < 27/10 by norm_num).trans hwx0
  have hWy : 0 < (pointW exactRoot).2 := by
    simpa [pointW] using (show (0 : ℝ) < 17/10 by norm_num).trans hwy0
  have hRupper : exactRoot.R < (13 : ℝ) / 4 := by
    have hbox : ((RCenter + boxRadius : ℚ) : ℝ) < (13 : ℝ) / 4 := by
      norm_num [RCenter, boxRadius]
    exact exactRoot.inBox.2.2.2.trans_lt hbox
  have hradius_lower : (4 : ℝ) / 13 < radius := by
    change (4 : ℝ) / 13 < 1 / exactRoot.R
    apply (div_lt_div_iff₀ (by norm_num) exactRoot.R_positive).2
    nlinarith [hRupper]
  have hVy : (2679 : ℝ) / 1000 < (pointV exactRoot).2 := by
    have hrange := Ranges.Circuit.range61 (exactRoot.t, exactRoot.R) exactRoot.inBox
    have hlo : (2679 : ℝ) / 1000 < (Root.Circuit.b61.lo : ℚ) := by
      norm_num [Root.Circuit.b61]
    have hvalue : (2679 : ℝ) / 1000 < Root.Circuit.n61 (exactRoot.t, exactRoot.R) :=
      hlo.trans_le hrange.1
    have hidentity : Root.Circuit.n61 (exactRoot.t, exactRoot.R) =
        (pointV exactRoot).2 := by
      simpa [pointV] using
        (Root.Balance.circuit_vy (exactRoot.t, exactRoot.R))
    simpa only [hidentity] using hvalue
  have hcrossVW : 0 <
      (pointV exactRoot).2 * (pointW exactRoot).1 -
        (pointV exactRoot).1 * (pointW exactRoot).2 := by
    have hprodLo : (26 : ℝ) / 10 * (27 / 10) <
        (pointV exactRoot).2 * (pointW exactRoot).1 := by
      calc
        (26 : ℝ) / 10 * (27 / 10) <
            (pointV exactRoot).2 * (27 / 10) :=
          mul_lt_mul_of_pos_right hvy0 (by norm_num)
        _ < (pointV exactRoot).2 * (pointW exactRoot).1 :=
          mul_lt_mul_of_pos_left hwx0 (by positivity)
    have hprodHi : (pointV exactRoot).1 * (pointW exactRoot).2 <
        (19 : ℝ) / 10 * (18 / 10) := by
      calc
        (pointV exactRoot).1 * (pointW exactRoot).2 <
            (19 : ℝ) / 10 * (pointW exactRoot).2 :=
          mul_lt_mul_of_pos_right hvx1 (by positivity)
        _ < (19 : ℝ) / 10 * (18 / 10) :=
          mul_lt_mul_of_pos_left hwy1 (by norm_num)
    nlinarith
  have hcrossVWscaled : 0 < radius ^ 2 *
      ((pointV exactRoot).2 * (pointW exactRoot).1 -
        (pointV exactRoot).1 * (pointW exactRoot).2) :=
    mul_pos (sq_pos_of_pos radius_positive) hcrossVW
  have hVxScaled : 0 < radius * (pointV exactRoot).1 :=
    mul_pos radius_positive hVx
  have hWyScaled : 0 < radius * (pointW exactRoot).2 :=
    mul_pos radius_positive hWy
  have hcosCap : Real.cos (Lower.Candidate.Input.cap : ℝ) < (41 : ℝ) / 50 := by
    let x : ℝ := (Lower.Candidate.Input.cap : ℝ) / 2
    have hx : 0 ≤ x := by norm_num [x, Lower.Candidate.Input.cap]
    have hpoly : (3 : ℝ) / 10 < x - x ^ 3 / 6 := by
      norm_num [x, Lower.Candidate.Input.cap]
    have hsin : (3 : ℝ) / 10 < Real.sin x :=
      hpoly.trans_le (Real.sin_ge_sub_cube hx)
    have hsq : (3 : ℝ) / 10 ^ 2 < (Real.sin x) ^ 2 := by
      have hprod : 0 < (Real.sin x - (3 : ℝ) / 10) *
          (Real.sin x + (3 : ℝ) / 10) :=
        mul_pos (sub_pos.mpr hsin) (by positivity)
      nlinarith
    have hdouble : Real.cos (Lower.Candidate.Input.cap : ℝ) =
        1 - 2 * (Real.sin x) ^ 2 := by
      calc
        Real.cos (Lower.Candidate.Input.cap : ℝ) =
            Real.cos (2 * ((Lower.Candidate.Input.cap : ℝ) / 2)) := by
          congr 1
          ring
        _ = 1 - 2 * (Real.sin x) ^ 2 := by
          simpa [x] using
            (Real.cos_two_mul_eq_one_sub ((Lower.Candidate.Input.cap : ℝ) / 2))
    rw [hdouble]
    nlinarith
  have hdotV : Real.cos (Lower.Candidate.Input.cap : ℝ) <
      radius * (pointV exactRoot).2 := by
    have h1 : (41 : ℝ) / 50 < (4 / 13) * (2679 / 1000) := by norm_num
    have h2 : (4 : ℝ) / 13 * (2679 / 1000) <
        radius * (2679 / 1000) :=
      mul_lt_mul_of_pos_right hradius_lower (by norm_num)
    have h3 : radius * (2679 / 1000) < radius * (pointV exactRoot).2 :=
      mul_lt_mul_of_pos_left hVy radius_positive
    exact hcosCap.trans (h1.trans (h2.trans h3))
  have hdotW : Real.cos (Lower.Candidate.Input.cap : ℝ) <
      radius * (pointW exactRoot).1 := by
    have h1 : (41 : ℝ) / 50 < (4 / 13) * (27 / 10) := by norm_num
    have h2 : (4 : ℝ) / 13 * (27 / 10) < radius * (27 / 10) :=
      mul_lt_mul_of_pos_right hradius_lower (by norm_num)
    have h3 : radius * (27 / 10) < radius * (pointW exactRoot).1 :=
      mul_lt_mul_of_pos_left hwx0 radius_positive
    exact hcosCap.trans (h1.trans (h2.trans h3))
  have hrad2 : ((4 : ℝ) / 13) ^ 2 < radius ^ 2 := by
    have hprod : 0 < (radius - (4 : ℝ) / 13) *
        (radius + (4 : ℝ) / 13) :=
      mul_pos (sub_pos.mpr hradius_lower) (by positivity)
    nlinarith
  have hsumLower :
      (2679 : ℝ) / 1000 * (17 / 10) + (18 / 10) * (27 / 10) <
        (pointV exactRoot).2 * (pointW exactRoot).2 +
          (pointV exactRoot).1 * (pointW exactRoot).1 := by
    have hprod1 : (2679 : ℝ) / 1000 * (17 / 10) <
        (pointV exactRoot).2 * (pointW exactRoot).2 := by
      calc
        (2679 : ℝ) / 1000 * (17 / 10) <
            (pointV exactRoot).2 * (17 / 10) :=
          mul_lt_mul_of_pos_right hVy (by norm_num)
        _ < (pointV exactRoot).2 * (pointW exactRoot).2 :=
          mul_lt_mul_of_pos_left hwy0 (by positivity)
    have hprod2 : (18 : ℝ) / 10 * (27 / 10) <
        (pointV exactRoot).1 * (pointW exactRoot).1 := by
      calc
        (18 : ℝ) / 10 * (27 / 10) <
            (pointV exactRoot).1 * (27 / 10) :=
          mul_lt_mul_of_pos_right hvx0 (by norm_num)
        _ < (pointV exactRoot).1 * (pointW exactRoot).1 :=
          mul_lt_mul_of_pos_left hwx0 (by positivity)
    linarith
  have hdotInner : Real.cos (Lower.Candidate.Input.cap : ℝ) < radius ^ 2 *
      ((pointV exactRoot).2 * (pointW exactRoot).2 +
        (pointV exactRoot).1 * (pointW exactRoot).1) := by
    have hnumeric : (41 : ℝ) / 50 < ((4 : ℝ) / 13) ^ 2 *
        ((2679 / 1000) * (17 / 10) + (18 / 10) * (27 / 10)) := by norm_num
    have h1 : ((4 : ℝ) / 13) ^ 2 *
        ((2679 / 1000) * (17 / 10) + (18 / 10) * (27 / 10)) <
        radius ^ 2 * ((2679 / 1000) * (17 / 10) + (18 / 10) * (27 / 10)) :=
      mul_lt_mul_of_pos_right hrad2 (by positivity)
    have h2 : radius ^ 2 * ((2679 / 1000) * (17 / 10) + (18 / 10) * (27 / 10)) <
        radius ^ 2 * ((pointV exactRoot).2 * (pointW exactRoot).2 +
          (pointV exactRoot).1 * (pointW exactRoot).1) :=
      mul_lt_mul_of_pos_left hsumLower (by positivity)
    exact hcosCap.trans (hnumeric.trans (h1.trans h2))
  have hdotInnerExpanded : Real.cos (Lower.Candidate.Input.cap : ℝ) <
      radius * (V exactRoot.t exactRoot.R).2 *
          (radius * (W exactRoot.t exactRoot.R).2) +
        radius * (V exactRoot.t exactRoot.R).1 *
          (radius * (W exactRoot.t exactRoot.R).1) := by
    have hdotInnerRoot : Real.cos (Lower.Candidate.Input.cap : ℝ) <
        radius ^ 2 * ((V exactRoot.t exactRoot.R).2 *
          (W exactRoot.t exactRoot.R).2 + (V exactRoot.t exactRoot.R).1 *
          (W exactRoot.t exactRoot.R).1) := by
      simpa [pointV, pointW] using hdotInner
    calc
      _ < radius ^ 2 * ((V exactRoot.t exactRoot.R).2 *
          (W exactRoot.t exactRoot.R).2 + (V exactRoot.t exactRoot.R).1 *
          (W exactRoot.t exactRoot.R).1) := hdotInnerRoot
      _ = _ := by ring
  refine ⟨hregular, ?_, ?_, ?_, ?_⟩
  · simpa [pointV, pointW] using ⟨hVx, hVy0, hWx, hWy⟩
  · intro i
    fin_cases i <;> simp [Lower.Candidate.starAnchor, cross, vsmul] <;>
      first | positivity | nlinarith [hcrossVWscaled, hVxScaled, hWyScaled]
  · intro i
    fin_cases i <;> simp [Lower.Candidate.starAnchor, dot, vsmul] <;>
      first | exact hdotV | exact hdotW | nlinarith [hdotInnerExpanded]
  · constructor
    · norm_num [Lower.Candidate.Input.cap]
    · have hp : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      have hc : (Lower.Candidate.Input.cap : ℝ) < 1 := by norm_num [Lower.Candidate.Input.cap]
      exact hc.trans_le hp

theorem ordered_candidate_domain_actual :
    Lower.Candidate.OrderedDomain Lower.Candidate.starAngles :=
  Root.ordered_star_angles geometryFiniteFacts_actual

theorem star_geometry_actual : Root.StarGeometryGoal :=
  Root.star_geometry_of_facts geometryFiniteFacts_actual

theorem root_curve_regular_actual :
    0 < deriv (fun x => F exactRoot.t x) exactRoot.R := by
  have hd : HasDerivAt (fun x => F exactRoot.t x)
      (Root.Circuit.n772 (exactRoot.t, exactRoot.R)) exactRoot.R := by
    simpa only [Root.Circuit.F_binding] using
      Derivatives.Circuit.d93_1 (exactRoot.t, exactRoot.R) exactRoot.inBox
  have hrange := Ranges.Circuit.range772 (exactRoot.t, exactRoot.R) exactRoot.inBox
  have hlo : 0 < (Root.Circuit.b772.lo : ℚ) := by
    norm_num [Root.Circuit.b772]
  have hloR : 0 < (Root.Circuit.b772.lo : ℝ) := by exact_mod_cast hlo
  have hvalue : 0 < Root.Circuit.n772 (exactRoot.t, exactRoot.R) :=
    hloR.trans_le hrange.1
  rw [hd.deriv]
  exact hvalue

theorem target_enclosure_actual :
    |radius ^ 2 - (Lower.Candidate.Input.proposedRadiusSquared : ℝ)| ≤
      (Lower.Candidate.Input.targetDelta : ℝ) := by
  let lower : ℝ := ((RCenter - boxRadius : ℚ) : ℝ)
  let upper : ℝ := ((RCenter + boxRadius : ℚ) : ℝ)
  let target : ℝ := Lower.Candidate.Input.proposedRadiusSquared
  let delta : ℝ := Lower.Candidate.Input.targetDelta
  have hRlower : lower ≤ exactRoot.R := exactRoot.inBox.2.2.1
  have hRupper : exactRoot.R ≤ upper := exactRoot.inBox.2.2.2
  have hR2lower : lower ^ 2 ≤ exactRoot.R ^ 2 := by
    have hnonneg : 0 ≤ exactRoot.R - lower := sub_nonneg.mpr hRlower
    have hsum : 0 ≤ exactRoot.R + lower := by
      have hlowerPos : 0 ≤ lower := by
        dsimp [lower]
        norm_num [RCenter, boxRadius]
      exact add_nonneg exactRoot.R_positive.le hlowerPos
    nlinarith [mul_nonneg hnonneg hsum]
  have hR2upper : exactRoot.R ^ 2 ≤ upper ^ 2 := by
    have hnonneg : 0 ≤ upper - exactRoot.R := sub_nonneg.mpr hRupper
    have hsum : 0 ≤ upper + exactRoot.R := by
      have hupperPos : 0 ≤ upper := by
        dsimp [upper]
        norm_num [RCenter, boxRadius]
      exact add_nonneg hupperPos exactRoot.R_positive.le
    nlinarith [mul_nonneg hnonneg hsum]
  have htargetLo : 0 < target - delta := by
    norm_num [target, delta, Lower.Candidate.Input.proposedRadiusSquared,
      Lower.Candidate.Input.targetDelta]
  have htargetHi : 0 < target + delta := by
    norm_num [target, delta, Lower.Candidate.Input.proposedRadiusSquared,
      Lower.Candidate.Input.targetDelta]
  have hupperAtLower : 1 < (target + delta) * lower ^ 2 := by
    norm_num [target, delta, lower, Lower.Candidate.Input.proposedRadiusSquared,
      Lower.Candidate.Input.targetDelta, RCenter, boxRadius]
  have hlowerAtUpper : (target - delta) * upper ^ 2 < 1 := by
    norm_num [target, delta, upper, Lower.Candidate.Input.proposedRadiusSquared,
      Lower.Candidate.Input.targetDelta, RCenter, boxRadius]
  have hupperProduct : 1 < (target + delta) * exactRoot.R ^ 2 :=
    hupperAtLower.trans_le
      (mul_le_mul_of_nonneg_left hR2lower htargetHi.le)
  have hlowerProduct : (target - delta) * exactRoot.R ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_left hR2upper htargetLo.le).trans_lt hlowerAtUpper
  have hR2pos : 0 < exactRoot.R ^ 2 := sq_pos_of_pos exactRoot.R_positive
  have hupper : (1 : ℝ) / exactRoot.R ^ 2 < target + delta := by
    exact (div_lt_iff₀ hR2pos).2 hupperProduct
  have hlower : target - delta < (1 : ℝ) / exactRoot.R ^ 2 := by
    exact (lt_div_iff₀ hR2pos).2 hlowerProduct
  have hradiusSq : radius ^ 2 = (1 : ℝ) / exactRoot.R ^ 2 := by
    simp [radius, DiskCovering.N16.Root.radius, ExactRoot.radius]
  rw [hradiusSq]
  rw [abs_le]
  constructor <;> linarith [hlower, hupper]


end DiskCovering.N16.Root
