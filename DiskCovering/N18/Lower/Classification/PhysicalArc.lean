module

public import DiskCovering.N18.Lower.Classification.Prepared
public import DiskCovering.N18.Lower.Classification.CapacityMonotone

@[expose] public section

/-! The capacities use the actual responsibility arc of an actual owner.
This module derives the radial lower root from its two physical endpoints,
and derives J's T≤3 condition from the SAME origin disk and face witness. -/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA arcCapA_lt_sixth thresholdU thresholdU_pos)
open Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N18.Lower.Classification.Capacity Geometry.UnitDiskVoronoi

noncomputable section

theorem scaledRadius_gt_two {a : ℝ}
    (ha0 : 0 ≤ a) (haA : a ≤ (arcCapA : ℝ))
    (hsU : Real.sin (Real.pi * a) ≤ (thresholdU : ℝ)) :
    2 < scaledRadius a := by
  let U : ℝ := (thresholdU : ℝ)
  let c : ℝ := Real.cos (Real.pi * a)
  let s : ℝ := Real.sin (Real.pi * a)
  let q : ℝ := Real.sqrt (U ^ 2 - s ^ 2)
  have hU : 0 < U := thresholdU_pos
  have ht0 : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha0
  have ht1 : Real.pi * a < Real.pi / 2 := by
    have h := mul_lt_mul_of_pos_left (haA.trans_lt arcCapA_lt_sixth) Real.pi_pos
    nlinarith [Real.pi_pos]
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi ht0
    (by linarith [Real.pi_pos])
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], ht1⟩
  have hrad : 0 ≤ U ^ 2 - s ^ 2 := by
    change s ≤ U at hsU
    nlinarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = U ^ 2 - s ^ 2 := Real.sq_sqrt hrad
  have hqU : q ≤ U := by nlinarith [sq_nonneg s]
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hcircle : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hprod : (c - q) * (c + q) = 1 - U ^ 2 := by nlinarith
  have hpositive : 0 < 1 - U ^ 2 := by norm_num [U, thresholdU]
  have htpos : 0 ≤ c - q := by nlinarith
  have hstrict : 2 * U * (1 + U) < 1 - U ^ 2 := by norm_num [U, thresholdU]
  have hgap : 2 * U < c - q := by
    by_contra hn
    have hle : c - q ≤ 2 * U := le_of_not_gt hn
    have hm := mul_le_mul hle (show c + q ≤ 1 + U by linarith)
      (show 0 ≤ c + q by linarith) (show 0 ≤ 2 * U by linarith)
    nlinarith
  change 2 < (c - q) / U
  exact (lt_div_iff₀ hU).2 hgap

namespace StrictInput

variable {R : ℝ} (P : StrictInput R)

theorem arc_in_F_domain (i : Fin P.boundary.count) : P.arc i ∈ domain .F := by
  have hs : Real.sin (Real.pi * P.arc i) ≤ P.rho :=
    P.boundary.halfArc_sine_le P.diagram.normalizedCover P.rho_lt_half P.diagram.cover i
  have hU := hs.trans P.below_threshold.le
  exact ⟨(P.arc_pos i).le, (P.arc_lt_cap i).le, hU,
    scaledRadius_gt_two (P.arc_pos i).le (P.arc_lt_cap i).le hU,
    by intro h; cases h⟩

/-- The smaller root of the endpoint-distance quadratic is a lower bound for
the norm of the actual owner center. The derivation uses the midpoint of the
same two boundary endpoints and a Euclidean triangle inequality. -/
theorem owner_radial_lower (i : Fin P.boundary.count) :
    (thresholdU : ℝ) * scaledRadius (P.arc i) ≤
      length (P.diagram.center (P.boundary.owner i)) := by
  let u := P.boundary.turns i.castSucc
  let v := P.boundary.turns i.succ
  let a := boundaryPoint u
  let b := boundaryPoint v
  let c := P.diagram.center (P.boundary.owner i)
  let mid : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let theta := Real.pi * P.arc i
  have ha : sqDist a c ≤ P.rho ^ 2 :=
    cell_distance_le P.diagram.cover (P.boundary.arc_endpoints i).1
  have hb : sqDist b c ≤ P.rho ^ 2 :=
    cell_distance_le P.diagram.cover (P.boundary.arc_endpoints i).2
  have hau : sqNorm a = 1 := boundaryPoint_sqNorm u
  have hbu : sqNorm b = 1 := boundaryPoint_sqNorm v
  have hchord : sqDist a b = 4 * Real.sin theta ^ 2 := by
    have hc := boundaryPoint_chord_sq u v
    have he : Real.pi * (u - v) = -theta := by
      dsimp [theta, arc, u, v]
      ring
    change sqDist a b = _ at hc
    rw [he, Real.sin_neg, neg_sq] at hc
    exact hc
  have hmid : sqDist mid c + sqDist a b / 4 =
      (sqDist a c + sqDist b c) / 2 := by
    dsimp [mid, sqDist]
    ring
  have hnorm : sqNorm mid + sqDist a b / 4 = 1 := by
    have hid : sqNorm mid + sqDist a b / 4 = (sqNorm a + sqNorm b) / 2 := by
      dsimp [mid, sqNorm, sqDist]
      ring
    rw [hid, hau, hbu]
    norm_num
  have htheta := P.boundary.halfArc_lt_pi_div_six P.diagram.normalizedCover P.rho_lt_half i
  have htheta0 : 0 ≤ theta := mul_nonneg Real.pi_pos.le (P.arc_pos i).le
  have hcos : 0 ≤ Real.cos theta := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by change theta < Real.pi / 6 at htheta; linarith [Real.pi_pos]⟩
  have hmidnorm : sqNorm mid = Real.cos theta ^ 2 := by
    rw [hchord] at hnorm
    nlinarith [Real.sin_sq_add_cos_sq theta]
  have hmidlen : length mid = Real.cos theta := by
    rw [length, hmidnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg hcos]
  have hU2 : P.rho ^ 2 ≤ (thresholdU : ℝ) ^ 2 := by
    nlinarith [P.rho_nonneg, P.below_threshold, thresholdU_pos]
  have hmd : sqDist mid c ≤ (thresholdU : ℝ) ^ 2 - Real.sin theta ^ 2 := by
    rw [hchord] at hmid
    linarith
  have hd : length (vsub mid c) ≤
      Real.sqrt ((thresholdU : ℝ) ^ 2 - Real.sin theta ^ 2) :=
    Real.sqrt_le_sqrt hmd
  have htri := length_vsub_triangle mid c (0, 0)
  have hm0 : vsub mid (0, 0) = mid := by ext <;> simp [vsub]
  have hc0 : vsub c (0, 0) = c := by ext <;> simp [vsub]
  rw [hm0, hc0, hmidlen] at htri
  have hdef : (thresholdU : ℝ) * scaledRadius (P.arc i) =
      Real.cos theta - Real.sqrt ((thresholdU : ℝ) ^ 2 - Real.sin theta ^ 2) := by
    dsimp [scaledRadius, theta]
    field_simp [ne_of_gt thresholdU_pos]
  rw [hdef]
  linarith

/-- A face containing an origin-covering center and an outer owner certifies
that owner's actual responsibility arc lies in J's physical domain. -/
theorem arc_in_J_domain_of_origin_face (i : Fin P.boundary.count)
    (f : P.Face) (x : Fin P.diagram.m)
    (howner : P.boundary.owner i ∈ f.val) (hx : x ∈ f.val)
    (horigin : sqNorm (P.diagram.center x) ≤ P.rho ^ 2) :
    P.arc i ∈ domain .J := by
  have hF := P.arc_in_F_domain i
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, ?_⟩
  intro _hkind
  let w := P.facePoint f
  let c := P.diagram.center (P.boundary.owner i)
  let z := P.diagram.center x
  have hwz : length (vsub w z) ≤ P.rho :=
    length_le_of_sq_le P.rho_nonneg (P.face_rods f hx)
  have hzc : length z ≤ P.rho := length_le_of_sq_le P.rho_nonneg horigin
  have hcw : length (vsub c w) ≤ P.rho := by
    rw [length_vsub_swap c w]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods f howner)
  have htw := length_vsub_triangle w z (0, 0)
  have htc := length_vsub_triangle c w (0, 0)
  have hzero (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hzero w, hzero z] at htw
  rw [hzero c, hzero w] at htc
  have hrad := P.owner_radial_lower i
  change (thresholdU : ℝ) * scaledRadius (P.arc i) ≤ length c at hrad
  have hscaled : (thresholdU : ℝ) * scaledRadius (P.arc i) ≤ 3 * (thresholdU : ℝ) := by
    linarith [P.below_threshold]
  nlinarith [thresholdU_pos]

end StrictInput
end
end DiskCovering.N18.Lower.Classification
