module

public import DiskCovering.N27.Lower.B14.OwnerArea.Gate
public meta import DiskCovering.N27.Lower.B14.OwnerArea.Gate
public import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

/-!
Exact real geometric inequalities and degree-4 nonowner elimination for
14-owner unit-disk covers (`B14`). Connects normalized Voronoi geometry to the
verified 192-leaf dyadic rational gate.
-/
namespace DiskCovering.N27.Lower.B14.OwnerArea.RealBounds
open DiskCovering.Geometry.Basic (cross dot dot_comm length sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Rod (orient)

open _root_.DiskCovering
open DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N27.Lower.B14.OwnerArea.Gate
open scoped Classical BigOperators

noncomputable section

private theorem voronoiFace_card {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) :
    f.val.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp f.property).1).2

private theorem sqDist_symm (p q : Point) : sqDist p q = sqDist q p := by
  dsimp [sqDist, vsub, sqNorm]
  ring

private theorem sqDist_zero (p : Point) : sqDist p (0, 0) = sqNorm p := by
  dsimp [sqDist, vsub, sqNorm]
  ring

private theorem sqNorm_nonneg_pt (p : Point) : 0 ≤ sqNorm p := by
  dsimp [sqNorm]
  positivity

private theorem sqNorm_vsub_eq (p q : Point) :
    sqDist q p = sqNorm q + sqNorm p - 2 * dot q p := by
  dsimp [sqDist, vsub, sqNorm, dot]
  ring

private theorem sqNorm_cross_id (q p p' : Point) :
    sqNorm q * cross p p' = dot q p * cross q p' - dot q p' * cross q p := by
  dsimp [sqNorm, dot, cross]
  ring

private theorem sqNorm_cross_sq (q p : Point) :
    sqNorm q * sqNorm p = dot q p ^ 2 + cross q p ^ 2 := by
  dsimp [sqNorm, dot, cross]
  ring

private theorem cross_vsub_q (p p' q : Point) :
    cross (vsub p' p) q = cross q p - cross q p' := by
  dsimp [vsub, cross]
  ring

private theorem abs_cross_le_mul_length (u v : Point) :
    |cross u v| ≤ length u * length v := by
  have hid : cross u v ^ 2 + dot u v ^ 2 = sqNorm u * sqNorm v := by
    dsimp [cross, dot, sqNorm]
    ring
  have hsq : cross u v ^ 2 ≤ (length u * length v) ^ 2 := by
    rw [mul_pow]
    change cross u v ^ 2 ≤ (Real.sqrt (sqNorm u)) ^ 2 * (Real.sqrt (sqNorm v)) ^ 2
    rw [Real.sq_sqrt (sqNorm_nonneg_pt u), Real.sq_sqrt (sqNorm_nonneg_pt v)]
    linarith only [hid, sq_nonneg (dot u v)]
  have hm : 0 ≤ length u * length v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hab : |cross u v| ^ 2 ≤ (length u * length v) ^ 2 := by
    rwa [sq_abs]
  nlinarith only [hab, hm, abs_nonneg (cross u v)]

theorem sin_half_angleCap_gt :
    (DiskCovering.N27.Root.upperRadiusQ : ℝ) < Real.sin ((Gate.angleCapQ / 2 : ℚ) : ℝ) := by
  let θ : ℚ := Gate.angleCapQ / 2
  have hsin : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian θ (2307958 / 10000000) 1 = true := by
    native_decide
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound θ (2307958 / 10000000) 1 hsin).1
  norm_num at hs
  have hlt : (DiskCovering.N27.Root.upperRadiusQ : ℝ) < (1153979 / 5000000 : ℝ) := by
    norm_num [DiskCovering.N27.Root.upperRadiusQ]
  exact hlt.trans_le hs

theorem arcsin_upperRadius_lt : Real.arcsin DiskCovering.N27.Root.upperRadius < angleCapR / 2 := by
  have hu0 : (0 : ℝ) ≤ DiskCovering.N27.Root.upperRadius := by
    norm_num [DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]
  have hu1 : DiskCovering.N27.Root.upperRadius ≤ 1 := by
    norm_num [DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]
  have ha0 : -(Real.pi / 2) ≤ angleCapR / 2 := by
    have h0 : 0 ≤ angleCapR := by norm_num [angleCapR, angleCapQ]
    linarith only [h0, Real.pi_pos]
  have haπ : angleCapR / 2 ≤ Real.pi / 2 := by
    linarith only [angleCap_lt_pi_div_four, Real.pi_pos]
  refine (Real.arcsin_lt_iff_lt_sin ⟨by linarith only [hu0], hu1⟩ ⟨ha0, haπ⟩).mpr ?_
  have h := sin_half_angleCap_gt
  simpa [DiskCovering.N27.Root.upperRadius, angleCapR] using h

theorem fInward_mid_sq_le {Q t₁ t₂ : ℝ} (hQ : 1 < Q)
    (ht₁0 : 0 ≤ t₁) (ht₁cap : t₁ ≤ Real.pi / 4) (hq₁ : Q * Real.sin t₁ ≤ 1)
    (ht₂0 : 0 ≤ t₂) (ht₂cap : t₂ ≤ Real.pi / 4) (hq₂ : Q * Real.sin t₂ ≤ 1) :
    fInward Q ((t₁ + t₂) / 2) ^ 2 ≤ fInward Q t₁ * fInward Q t₂ := by
  let u := (t₁ + t₂) / 2
  let v := (t₁ - t₂) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [ht₁0, ht₂0]
  have huπ4 : u ≤ Real.pi / 4 := by dsimp [u]; linarith only [ht₁cap, ht₂cap]
  have hsin1_0 : 0 ≤ Real.sin t₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht₁0 (by linarith only [ht₁cap, Real.pi_pos])
  have hsin2_0 : 0 ≤ Real.sin t₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht₂0 (by linarith only [ht₂cap, Real.pi_pos])
  have hA0 : 0 ≤ 1 - (Q * Real.sin t₁) ^ 2 := by
    have h0 : 0 ≤ Q * Real.sin t₁ := mul_nonneg (by linarith only [hQ]) hsin1_0
    nlinarith only [hq₁, h0]
  have hB0 : 0 ≤ 1 - (Q * Real.sin t₂) ^ 2 := by
    have h0 : 0 ≤ Q * Real.sin t₂ := mul_nonneg (by linarith only [hQ]) hsin2_0
    nlinarith only [hq₂, h0]
  have hcos2u_nonneg : 0 ≤ Real.cos (2 * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hu0, Real.pi_pos], by linarith only [huπ4]⟩
  have hcos2 : Real.cos (2 * t₁) + Real.cos (2 * t₂) ≤ 2 * Real.cos (2 * u) := by
    have hadd := Real.cos_add_cos (2 * t₁) (2 * t₂)
    have heq1 : (2 * t₁ + 2 * t₂) / 2 = 2 * u := by dsimp [u]; ring
    have heq2 : Real.cos ((2 * t₁ - 2 * t₂) / 2) ≤ 1 := Real.cos_le_one _
    rw [heq1] at hadd
    have hmul : 2 * Real.cos (2 * u) * Real.cos ((2 * t₁ - 2 * t₂) / 2) ≤ 2 * Real.cos (2 * u) * 1 :=
      mul_le_mul_of_nonneg_left heq2 (by linarith only [hcos2u_nonneg])
    linarith only [hadd, hmul]
  have hsin_sq_id (x : ℝ) : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  have hsin_sq_conv : 2 * Real.sin u ^ 2 ≤ Real.sin t₁ ^ 2 + Real.sin t₂ ^ 2 := by
    rw [hsin_sq_id u, hsin_sq_id t₁, hsin_sq_id t₂]
    linarith only [hcos2]
  have hAB_sum : (1 - (Q * Real.sin t₁) ^ 2) + (1 - (Q * Real.sin t₂) ^ 2) ≤
      2 * (1 - (Q * Real.sin u) ^ 2) := by
    have hq2 : 0 ≤ Q ^ 2 := sq_nonneg Q
    have hmul : Q ^ 2 * (2 * Real.sin u ^ 2) ≤ Q ^ 2 * (Real.sin t₁ ^ 2 + Real.sin t₂ ^ 2) :=
      mul_le_mul_of_nonneg_left hsin_sq_conv hq2
    linarith only [hmul, show (Q * Real.sin u) ^ 2 = Q ^ 2 * Real.sin u ^ 2 by ring,
      show (Q * Real.sin t₁) ^ 2 = Q ^ 2 * Real.sin t₁ ^ 2 by ring,
      show (Q * Real.sin t₂) ^ 2 = Q ^ 2 * Real.sin t₂ ^ 2 by ring]
  have hC0 : 0 ≤ 1 - (Q * Real.sin u) ^ 2 := by linarith only [hA0, hB0, hAB_sum]
  let g1 := Real.sqrt (1 - (Q * Real.sin t₁) ^ 2)
  let g2 := Real.sqrt (1 - (Q * Real.sin t₂) ^ 2)
  let gU := Real.sqrt (1 - (Q * Real.sin u) ^ 2)
  have hsqrt_conc : g1 + g2 ≤ 2 * gU := by
    have hsq1 : g1 ^ 2 = 1 - (Q * Real.sin t₁) ^ 2 := Real.sq_sqrt hA0
    have hsq2 : g2 ^ 2 = 1 - (Q * Real.sin t₂) ^ 2 := Real.sq_sqrt hB0
    have hsqU : gU ^ 2 = 1 - (Q * Real.sin u) ^ 2 := Real.sq_sqrt hC0
    have hnon : 0 ≤ (g1 - g2) ^ 2 := sq_nonneg (g1 - g2)
    have hbound : (g1 + g2) ^ 2 ≤ (2 * gU) ^ 2 := by
      have : (g1 + g2) ^ 2 = 2 * (g1 ^ 2 + g2 ^ 2) - (g1 - g2) ^ 2 := by ring
      linarith only [this, hnon, hsq1, hsq2, hsqU, hAB_sum]
    have hg12 : 0 ≤ g1 + g2 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hgU : 0 ≤ 2 * gU := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    nlinarith only [hbound, hg12, hgU]
  have hcos_conc : Real.cos t₁ + Real.cos t₂ ≤ 2 * Real.cos u := by
    have hadd := Real.cos_add_cos t₁ t₂
    have hcosu_0 : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hu0, Real.pi_pos], by linarith only [huπ4, Real.pi_pos]⟩
    have hmul : 2 * Real.cos u * Real.cos ((t₁ - t₂) / 2) ≤ 2 * Real.cos u * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by linarith only [hcosu_0])
    change Real.cos t₁ + Real.cos t₂ = 2 * Real.cos u * Real.cos ((t₁ - t₂) / 2) at hadd
    linarith only [hadd, hmul]
  let D := fun x : ℝ => Q * Real.cos x + Real.sqrt (max 0 (1 - (Q * Real.sin x) ^ 2))
  have hD1 : D t₁ = Q * Real.cos t₁ + g1 := by dsimp [D, g1]; rw [max_eq_right hA0]
  have hD2 : D t₂ = Q * Real.cos t₂ + g2 := by dsimp [D, g2]; rw [max_eq_right hB0]
  have hDu : D u = Q * Real.cos u + gU := by dsimp [D, gU]; rw [max_eq_right hC0]
  have hDsum : D t₁ + D t₂ ≤ 2 * D u := by
    rw [hD1, hD2, hDu]
    have hqc : Q * Real.cos t₁ + Q * Real.cos t₂ ≤ Q * (2 * Real.cos u) := by
      have : Q * (Real.cos t₁ + Real.cos t₂) ≤ Q * (2 * Real.cos u) :=
        mul_le_mul_of_nonneg_left hcos_conc (by linarith only [hQ])
      linarith only [this]
    linarith only [hqc, hsqrt_conc]
  have hDpos (x : ℝ) (hx0 : 0 ≤ x) (hx4 : x ≤ Real.pi / 4) (hr : 0 ≤ 1 - (Q * Real.sin x) ^ 2) :
      0 < D x ∧ fInward Q x * D x = Q ^ 2 - 1 := by
    have hcosx : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx0, Real.pi_pos], by linarith only [hx4, Real.pi_pos]⟩
    have hsr : 0 ≤ Real.sqrt (max 0 (1 - (Q * Real.sin x) ^ 2)) := Real.sqrt_nonneg _
    have hDp : 0 < D x := by dsimp [D]; nlinarith only [hQ, hcosx, hsr]
    have hid : fInward Q x * D x = Q ^ 2 - 1 := by
      dsimp [fInward, D]
      rw [max_eq_right hr]
      have hsq : Real.sqrt (1 - (Q * Real.sin x) ^ 2) ^ 2 = 1 - (Q * Real.sin x) ^ 2 :=
        Real.sq_sqrt hr
      have hsc := Real.sin_sq_add_cos_sq x
      calc
        (Q * Real.cos x - Real.sqrt (1 - (Q * Real.sin x) ^ 2)) *
            (Q * Real.cos x + Real.sqrt (1 - (Q * Real.sin x) ^ 2))
            = (Q * Real.cos x) ^ 2 - Real.sqrt (1 - (Q * Real.sin x) ^ 2) ^ 2 := by ring
        _ = Q ^ 2 * Real.cos x ^ 2 - (1 - Q ^ 2 * Real.sin x ^ 2) := by rw [hsq]; ring
        _ = Q ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) - 1 := by ring
        _ = Q ^ 2 - 1 := by rw [hsc]; ring
    exact ⟨hDp, hid⟩
  have hqu : Q * Real.sin u ≤ 1 := by
    have hsinu0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith only [huπ4, Real.pi_pos])
    have hqu0 : 0 ≤ Q * Real.sin u := mul_nonneg (by linarith only [hQ]) hsinu0
    nlinarith only [hC0, hqu0]
  have hd1 := hDpos t₁ ht₁0 ht₁cap hA0
  have hd2 := hDpos t₂ ht₂0 ht₂cap hB0
  have hdu := hDpos u hu0 huπ4 hC0
  have hDprod : D t₁ * D t₂ ≤ D u ^ 2 := by
    have h1 : 4 * (D t₁ * D t₂) ≤ (D t₁ + D t₂) ^ 2 := by
      have : (D t₁ - D t₂) ^ 2 ≥ 0 := sq_nonneg _
      linarith only [this]
    have h2 : (D t₁ + D t₂) ^ 2 ≤ (2 * D u) ^ 2 := by
      have hs : 0 ≤ D t₁ + D t₂ := by linarith only [hd1.1, hd2.1]
      nlinarith only [hDsum, hs, hdu.1]
    linarith only [h1, h2]
  have hQ2m : 0 < Q ^ 2 - 1 := by nlinarith only [hQ]
  rw [eq_div_of_mul_eq hdu.1.ne' hdu.2, eq_div_of_mul_eq hd1.1.ne' hd1.2,
    eq_div_of_mul_eq hd2.1.ne' hd2.2, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hd1.1 hd2.1) hDprod

theorem coveringRadius_bounds_of_fourteen {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card = 14) :
    (2 / 9 : ℝ) < C.coveringRadius ∧ 0 < C.coveringRadius ∧
      q0R < 1 / C.coveringRadius ∧ 1 / C.coveringRadius < qMaxR ∧
      2 * Real.arcsin C.coveringRadius < angleCapR := by
  have hcount : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  have hsum : ∑ _i : Fin C.ownerCycle.count, (2 * Real.arcsin C.coveringRadius) ≥
      2 * Real.pi := by
    have h1 := C.responsibilityAngle_sum
    have h2 : ∑ i : Fin C.ownerCycle.count, C.responsibilityAngle i ≤
        ∑ _i : Fin C.ownerCycle.count, (2 * Real.arcsin C.coveringRadius) :=
      Finset.sum_le_sum (fun i _ => C.responsibilityAngle_le i)
    linarith only [h1, h2]
  have hsum_val : ∑ _i : Fin C.ownerCycle.count, (2 * Real.arcsin C.coveringRadius) =
      (14 : ℝ) * (2 * Real.arcsin C.coveringRadius) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcount, nsmul_eq_mul]
    norm_num
  have harc : Real.pi / 14 ≤ Real.arcsin C.coveringRadius := by
    linarith only [hsum, hsum_val]
  have hsin_le : Real.sin (Real.pi / 14) ≤ Real.sin (Real.arcsin C.coveringRadius) :=
    sin_le_sin_Icc (by positivity) harc (Real.arcsin_le_pi_div_two _)
  have hrad_neg : -1 ≤ C.coveringRadius := by linarith only [C.radius_nonneg]
  have hrad_le1 : C.coveringRadius ≤ 1 := by linarith only [C.radius_lt_half]
  rw [Real.sin_arcsin hrad_neg hrad_le1] at hsin_le
  have hgt29 : (2 / 9 : ℝ) < C.coveringRadius := lt_of_lt_of_le sin_pi_div_fourteen_gt hsin_le
  have hrpos : 0 < C.coveringRadius := lt_trans (by norm_num) hgt29
  have hq0 : q0R < 1 / C.coveringRadius := by
    have hub : C.coveringRadius < DiskCovering.N27.Root.upperRadius := C.below_upper
    have hu_eq : q0R = 1 / DiskCovering.N27.Root.upperRadius := by
      dsimp [q0R, q0Q, DiskCovering.N27.Root.upperRadius]
      rw [Rat.cast_div, Rat.cast_one]
    rw [hu_eq, one_div_lt_one_div (by norm_num [DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ]) hrpos]
    exact hub
  have hqmax : 1 / C.coveringRadius < qMaxR := by
    have hq_eq : qMaxR = 1 / (2 / 9 : ℝ) := by norm_num [qMaxR, qMaxQ]
    rw [hq_eq, one_div_lt_one_div hrpos (by norm_num)]
    exact hgt29
  have h2arc : 2 * Real.arcsin C.coveringRadius < angleCapR := by
    have harc_lt : Real.arcsin C.coveringRadius < Real.arcsin DiskCovering.N27.Root.upperRadius :=
      Real.arcsin_lt_arcsin hrad_neg C.below_upper (by norm_num [DiskCovering.N27.Root.upperRadius, DiskCovering.N27.Root.upperRadiusQ])
    linarith only [harc_lt, arcsin_upperRadius_lt]
  exact ⟨hgt29, hrpos, hq0, hqmax, h2arc⟩

theorem switch_sqDist_le {R : ℝ} (C : ActualCompetitor R) (i : Fin C.ownerCycle.count) :
    sqDist (C.ownerCycle.switch i) (C.centers (C.ownerCycle.owner i)) ≤ C.coveringRadius ^ 2 ∧
      sqDist (C.ownerCycle.switch i) (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) ≤
        C.coveringRadius ^ 2 := by
  let q := C.ownerCycle.switch i
  have hunit : inUnitDisk q := by
    dsimp [inUnitDisk]
    rw [sqDist_zero]
    exact (C.ownerCycle.switch_unit i).le
  obtain ⟨j, hj⟩ := C.covers_actual.2 q hunit
  have hcells := C.ownerCycle.switch_cells i
  exact ⟨(hcells.1.2 j).trans hj, (hcells.2.2 j).trans hj⟩

theorem inward_of_unit_disk {R : ℝ} (C : ActualCompetitor R) (hr : 0 < C.coveringRadius)
    {o : Fin C.siteCount} {q : Point} (hq : sqNorm q = 1)
    (hdist : sqDist q (C.centers o) ≤ C.coveringRadius ^ 2) :
    let Q := 1 / C.coveringRadius
    let ρ := Q * length (C.centers o)
    let θ := DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers o) q
    0 ≤ θ ∧ θ ≤ Real.arcsin (1 / Q) ∧
      fInward Q θ ≤ ρ ∧ ρ ≤ Real.sqrt (Q ^ 2 - 1) := by
  let p := C.centers o
  let Q := 1 / C.coveringRadius
  let ρ := Q * length p
  let θ := DiskCovering.Geometry.Basic.VectorAngle.angle p q
  have h1Q : 1 / Q = C.coveringRadius := one_div_one_div C.coveringRadius
  have hQ1 : 1 < Q := by
    rw [show Q = 1 / C.coveringRadius from rfl]
    exact one_lt_one_div hr (by linarith only [C.radius_lt_half])
  have hwall : sqNorm p < 1 - C.coveringRadius ^ 2 := C.prepared.normalizedCover.radial_wall o
  have hQpos : 0 < Q := by linarith only [hQ1]
  have hρ_ub : ρ ≤ Real.sqrt (Q ^ 2 - 1) := by
    have hsq : ρ ^ 2 ≤ Q ^ 2 - 1 := by
      have hl : length p ^ 2 = sqNorm p := Real.sq_sqrt (sqNorm_nonneg_pt p)
      have h1 : Q ^ 2 * sqNorm p ≤ Q ^ 2 * (1 - C.coveringRadius ^ 2) :=
        mul_le_mul_of_nonneg_left hwall.le (sq_nonneg Q)
      have hid : Q ^ 2 * (1 - C.coveringRadius ^ 2) = Q ^ 2 - 1 := by
        dsimp [Q]; field_simp [hr.ne']
      have hp : ρ ^ 2 = Q ^ 2 * sqNorm p := by
        dsimp [ρ]; rw [mul_pow, hl]
      linarith only [hp, h1, hid]
    exact Real.le_sqrt_of_sq_le hsq
  have hdot_pos : 0 < dot p q := by
    have hpos := DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos C.radius_nonneg
      (by linarith only [C.radius_lt_half]) hq hdist
    rwa [dot_comm] at hpos
  have hlenq : length q = 1 := by
    dsimp [length]; rw [hq, Real.sqrt_one]
  have hgram : dot p q = length p * Real.cos θ := by
    have hg := DiskCovering.Geometry.Basic.VectorAngle.gram p q
    rw [hlenq, mul_one] at hg
    exact hg
  have hcos_pos : 0 < Real.cos θ := by
    have hl : 0 ≤ length p := Real.sqrt_nonneg _
    by_contra! hle
    have : length p * Real.cos θ ≤ 0 := by nlinarith only [hl, hle]
    linarith only [hdot_pos, hgram, this]
  have hθ_mem := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
  have hθ_lt_pi2 : θ < Real.pi / 2 := by
    by_contra! hge
    have hc : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith only [hθ_mem.2, Real.pi_pos])
    linarith only [hcos_pos, hc]
  have hquad : (ρ - Q * Real.cos θ) ^ 2 + (Q * Real.sin θ) ^ 2 ≤ 1 := by
    have hqsq : Q ^ 2 * sqDist q p ≤ 1 := by
      have h1 : Q ^ 2 * sqDist q p ≤ Q ^ 2 * C.coveringRadius ^ 2 :=
        mul_le_mul_of_nonneg_left hdist (sq_nonneg Q)
      have h2 : Q ^ 2 * C.coveringRadius ^ 2 = 1 := by dsimp [Q]; field_simp [hr.ne']
      linarith only [h1, h2]
    have hvs := sqNorm_vsub_eq q p
    rw [hq, sqDist_symm p q, hgram] at hvs
    have hmul : Q ^ 2 * sqDist q p = Q ^ 2 * (1 + sqNorm p - 2 * (length p * Real.cos θ)) := by
      rw [hvs]; ring
    have hl2 : length p ^ 2 = sqNorm p := Real.sq_sqrt (sqNorm_nonneg_pt p)
    have hsc := Real.sin_sq_add_cos_sq θ
    have hid : (ρ - Q * Real.cos θ) ^ 2 + (Q * Real.sin θ) ^ 2 =
        Q ^ 2 * (1 + sqNorm p - 2 * (length p * Real.cos θ)) := by
      have : Q ^ 2 * sqNorm p = ρ ^ 2 := by dsimp [ρ]; rw [mul_pow, hl2]
      calc
        (ρ - Q * Real.cos θ) ^ 2 + (Q * Real.sin θ) ^ 2
            = ρ ^ 2 - 2 * Q * ρ * Real.cos θ + Q ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = Q ^ 2 * sqNorm p - 2 * Q * (Q * length p) * Real.cos θ + Q ^ 2 * 1 := by
            rw [this, hsc]
        _ = Q ^ 2 * (1 + sqNorm p - 2 * (length p * Real.cos θ)) := by ring
    linarith only [hqsq, hmul, hid]
  have hQsin : Q * Real.sin θ ≤ 1 := by
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 (by linarith only [hθ_lt_pi2, Real.pi_pos])
    have h0 : 0 ≤ Q * Real.sin θ := mul_nonneg hQpos.le hsin0
    nlinarith only [hquad, h0, sq_nonneg (ρ - Q * Real.cos θ)]
  have harc : θ ≤ Real.arcsin (1 / Q) := by
    have hs : Real.sin θ ≤ 1 / Q := (le_div_iff₀ hQpos).mpr (by linarith only [hQsin])
    have h := Real.arcsin_le_arcsin hs
    rwa [Real.arcsin_sin (by linarith only [hθ_mem.1, Real.pi_pos]) hθ_lt_pi2.le] at h
  have hf_le : fInward Q θ ≤ ρ := by
    have hdiff : (Q * Real.cos θ - ρ) ^ 2 ≤ max 0 (1 - (Q * Real.sin θ) ^ 2) := by
      refine le_max_of_le_right ?_
      linarith only [hquad, show (Q * Real.cos θ - ρ) ^ 2 = (ρ - Q * Real.cos θ) ^ 2 by ring]
    have hab : Q * Real.cos θ - ρ ≤ Real.sqrt (max 0 (1 - (Q * Real.sin θ) ^ 2)) :=
      (le_abs_self _).trans (Real.abs_le_sqrt hdiff)
    dsimp [fInward]
    linarith only [hab]
  exact ⟨hθ_mem.1, harc, hf_le, hρ_ub⟩

theorem consecutive_owner_cross_pos {R : ℝ} (C : ActualCompetitor R)
    (i : Fin C.ownerCycle.count) :
    0 < cross (C.centers (C.ownerCycle.owner i))
      (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) := by
  let o₀ := C.ownerCycle.owner i
  let o₁ := C.ownerCycle.owner (C.ownerCycle.next i)
  let p := C.centers o₀
  let p' := C.centers o₁
  let q := C.ownerCycle.switch i
  have hq : sqNorm q = 1 := C.ownerCycle.switch_unit i
  have hcells := C.ownerCycle.switch_cells i
  have hS_eq : sqDist q p = sqDist q p' :=
    le_antisymm (hcells.1.2 o₁) (hcells.2.2 o₀)
  have hS_le : sqDist q p ≤ C.coveringRadius ^ 2 := (switch_sqDist_le C i).1
  let S := sqDist q p
  have hw0 : sqNorm p < 1 - S := lt_of_lt_of_le (C.prepared.normalizedCover.radial_wall o₀)
    (by linarith only [hS_le])
  have hw1 : sqNorm p' < 1 - S := lt_of_lt_of_le (C.prepared.normalizedCover.radial_wall o₁)
    (by linarith only [hS_le])
  have hcross_neg : cross (vsub p' p) q < 0 :=
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative C.ownerCycle C.prepared.normalizedCover C.radius_lt_half i
  let y := cross q p
  let y' := cross q p'
  have hy_lt : y < y' := by
    have he := cross_vsub_q p p' q
    change cross (vsub p' p) q = y - y' at he
    linarith only [hcross_neg, he]
  let a := 1 - dot q p
  let a' := 1 - dot q p'
  have ha_sq : a ^ 2 + y ^ 2 = S := by
    have h1 := sqNorm_vsub_eq q p
    have h2 := sqNorm_cross_sq q p
    rw [hq, one_mul] at h2
    rw [hq] at h1
    dsimp [a, y, S]
    linarith only [h1, h2, sqDist_symm q p, dot_comm q p,
      show (1 - dot q p) ^ 2 = 1 - 2 * dot q p + dot q p ^ 2 by ring]
  have ha'_sq : a' ^ 2 + y' ^ 2 = S := by
    have h1 := sqNorm_vsub_eq q p'
    have h2 := sqNorm_cross_sq q p'
    rw [hq, one_mul] at h2
    rw [hq] at h1
    dsimp [a', y', S]
    linarith only [h1, h2, hS_eq, sqDist_symm q p', dot_comm q p',
      show (1 - dot q p') ^ 2 = 1 - 2 * dot q p' + dot q p' ^ 2 by ring]
  have hSa : S < a := by
    have h1 := sqNorm_vsub_eq q p
    rw [hq] at h1
    dsimp [a, S]
    linarith only [hw0, h1, sqDist_symm q p, dot_comm q p]
  have hSa' : S < a' := by
    have h1 := sqNorm_vsub_eq q p'
    rw [hq] at h1
    dsimp [a', S]
    linarith only [hw1, h1, hS_eq, sqDist_symm q p', dot_comm q p']
  have ha_lt1 : a < 1 := by
    have hdot := DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos C.radius_nonneg
      (by linarith only [C.radius_lt_half]) hq hS_le
    dsimp [a]; linarith only [hdot]
  have ha'_lt1 : a' < 1 := by
    have hdot := DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos C.radius_nonneg
      (by linarith only [C.radius_lt_half]) hq (hS_eq ▸ hS_le)
    dsimp [a']; linarith only [hdot]
  have hS0 : 0 ≤ S := sqNorm_nonneg_pt (vsub q p)
  have ha0 : 0 < a := lt_of_le_of_lt hS0 hSa
  have ha'0 : 0 < a' := lt_of_le_of_lt hS0 hSa'
  have htarget : cross p p' = (1 - a) * y' - (1 - a') * y := by
    have hid := sqNorm_cross_id q p p'
    rw [hq, one_mul] at hid
    dsimp [a, a', y, y']
    linarith only [hid]
  rw [htarget]
  by_cases hy0 : y ≤ 0
  · by_cases hy'0 : 0 ≤ y'
    · by_cases hboth : y = 0 ∧ y' = 0
      · exfalso; linarith only [hy_lt, hboth.1, hboth.2]
      · have h1 : 0 ≤ (1 - a) * y' := mul_nonneg (by linarith only [ha_lt1]) hy'0
        rcases lt_or_eq_of_le hy0 with hylt | hyeq
        · have h2p : 0 < (1 - a') * (-y) := mul_pos (by linarith only [ha'_lt1]) (by linarith only [hylt])
          linarith only [h1, h2p]
        · have hy'gt : 0 < y' := lt_of_le_of_ne hy'0 (fun h => hboth ⟨hyeq, h.symm⟩)
          have h1p : 0 < (1 - a) * y' := mul_pos (by linarith only [ha_lt1]) hy'gt
          rw [hyeq, mul_zero, sub_zero]
          exact h1p
    · have hy'neg : y' < 0 := lt_of_not_ge hy'0
      have haa' : a < a' := by
        have hysq : y' ^ 2 < y ^ 2 := by nlinarith only [hy_lt, hy'neg]
        have hasq : a ^ 2 < a' ^ 2 := by linarith only [ha_sq, ha'_sq, hysq]
        nlinarith only [hasq, ha0, ha'0]
      have hid : ((1 - a') * (-y)) ^ 2 - ((1 - a) * (-y')) ^ 2 =
          (a' - a) * ((a' - S) * (1 - a) + (a - S) * (1 - a')) := by
        have hy2 : y ^ 2 = S - a ^ 2 := by linarith only [ha_sq]
        have hy'2 : y' ^ 2 = S - a' ^ 2 := by linarith only [ha'_sq]
        rw [mul_pow, mul_pow, show (-y) ^ 2 = y ^ 2 by ring, show (-y') ^ 2 = y' ^ 2 by ring,
          hy2, hy'2]
        ring
      have hpos_rhs : 0 < (a' - a) * ((a' - S) * (1 - a) + (a - S) * (1 - a')) := by
        have h1 : 0 < (a' - S) * (1 - a) := mul_pos (by linarith only [hSa']) (by linarith only [ha_lt1])
        have h2 : 0 < (a - S) * (1 - a') := mul_pos (by linarith only [hSa]) (by linarith only [ha'_lt1])
        exact mul_pos (by linarith only [haa']) (add_pos h1 h2)
      have hp1 : 0 < (1 - a') * (-y) := mul_pos (by linarith only [ha'_lt1]) (by linarith only [hy_lt, hy'neg])
      have hp2 : 0 < (1 - a) * (-y') := mul_pos (by linarith only [ha_lt1]) (by linarith only [hy'neg])
      nlinarith only [hid, hpos_rhs, hp1, hp2]
  · have hypos : 0 < y := lt_of_not_ge hy0
    have ha'a : a' < a := by
      have hysq : y ^ 2 < y' ^ 2 := by nlinarith only [hypos, hy_lt]
      have hasq : a' ^ 2 < a ^ 2 := by linarith only [ha_sq, ha'_sq, hysq]
      nlinarith only [hasq, ha0, ha'0]
    have hid : ((1 - a) * y') ^ 2 - ((1 - a') * y) ^ 2 =
        (a - a') * ((a - S) * (1 - a') + (a' - S) * (1 - a)) := by
      have hy2 : y ^ 2 = S - a ^ 2 := by linarith only [ha_sq]
      have hy'2 : y' ^ 2 = S - a' ^ 2 := by linarith only [ha'_sq]
      rw [mul_pow, mul_pow, hy'2, hy2]
      ring
    have hpos_rhs : 0 < (a - a') * ((a - S) * (1 - a') + (a' - S) * (1 - a)) := by
      have h1 : 0 < (a - S) * (1 - a') := mul_pos (by linarith only [hSa]) (by linarith only [ha'_lt1])
      have h2 : 0 < (a' - S) * (1 - a) := mul_pos (by linarith only [hSa']) (by linarith only [ha_lt1])
      exact mul_pos (by linarith only [ha'a]) (add_pos h1 h2)
    have hp1 : 0 < (1 - a) * y' := mul_pos (by linarith only [ha_lt1]) (by linarith only [hypos, hy_lt])
    have hp2 : 0 < (1 - a') * y := mul_pos (by linarith only [ha'_lt1]) hypos
    nlinarith only [hid, hpos_rhs, hp1, hp2]

theorem consecutive_owner_step {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (i : Fin C.ownerCycle.count) :
    let o₀ := C.ownerCycle.owner i
    let o₁ := C.ownerCycle.owner (C.ownerCycle.next i)
    let p₀ := C.centers o₀
    let p₁ := C.centers o₁
    let Q := 1 / C.coveringRadius
    let δ := DiskCovering.Geometry.Basic.VectorAngle.angle p₀ p₁
    0 < cross p₀ p₁ ∧ δ = DiskCovering.Geometry.Basic.SignedAngle.value p₀ p₁ ∧
      slopeR * δ + interceptHR ≤ Q ^ 2 * Classification.Area14.edgeArea C (o₀, o₁) ∧
      slopeR * δ + interceptGR ≤
        Q ^ 2 * Classification.Area14.edgeArea C (o₀, o₁) - Q ^ 2 * sqDist p₀ p₁ / 4 := by
  have hb := coveringRadius_bounds_of_fourteen C hB
  rcases hb with ⟨_, hrpos, hq0, hqmax, _⟩
  let o₀ := C.ownerCycle.owner i
  let o₁ := C.ownerCycle.owner (C.ownerCycle.next i)
  let p₀ := C.centers o₀
  let p₁ := C.centers o₁
  let q := C.ownerCycle.switch i
  let Q := 1 / C.coveringRadius
  let δ := DiskCovering.Geometry.Basic.VectorAngle.angle p₀ p₁
  have hcross : 0 < cross p₀ p₁ := consecutive_owner_cross_pos C i
  have hval_eq : δ = DiskCovering.Geometry.Basic.SignedAngle.value p₀ p₁ := by
    dsimp [δ, DiskCovering.Geometry.Basic.SignedAngle.value]
    exact (ite_eq_left hcross.le).symm
  have hq : sqNorm q = 1 := C.ownerCycle.switch_unit i
  have hsw := switch_sqDist_le C i
  have hi0 := inward_of_unit_disk C hrpos hq hsw.1
  have hi1 := inward_of_unit_disk C hrpos hq hsw.2
  have hθ1_sym : DiskCovering.Geometry.Basic.VectorAngle.angle p₁ q = DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ := DiskCovering.Geometry.Basic.VectorAngle.angle_symm p₁ q
  have hturn := DiskCovering.Geometry.Radial.BoundaryCenterWinding.center_edge_turn C.ownerCycle
    C.prepared.normalizedCover C.radius_lt_half i
  have hval_sum : DiskCovering.Geometry.Basic.SignedAngle.value p₀ p₁ =
      DiskCovering.Geometry.Basic.SignedAngle.value p₀ q + DiskCovering.Geometry.Basic.SignedAngle.value q p₁ := by
    dsimp [DiskCovering.Geometry.Basic.SignedAngle.turn] at hturn
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h1 := congrArg (· * (2 * Real.pi)) hturn
    field_simp [hpi] at h1
    linarith only [h1]
  have hδsum : δ ≤ DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ := by
    have habs := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.value p₀ q) (DiskCovering.Geometry.Basic.SignedAngle.value q p₁)
    rw [← hval_sum, ← hval_eq] at habs
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value, DiskCovering.Geometry.Basic.SignedAngle.abs_value] at habs
    exact (le_abs_self δ).trans habs
  have harc_cap : Real.arcsin (1 / Q) ≤ angleCapR / 2 := by
    rw [show 1 / Q = C.coveringRadius from one_div_one_div _]
    have h1 := Real.arcsin_le_arcsin C.below_upper.le
    exact h1.trans arcsin_upperRadius_lt.le
  have hδ_lt_arc : δ ≤ 2 * Real.arcsin (1 / Q) := by
    have ha0 : DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q ≤ Real.arcsin (1 / Q) := hi0.2.1
    have ha1 : DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ ≤ Real.arcsin (1 / Q) := hθ1_sym ▸ hi1.2.1
    linarith only [hδsum, ha0, ha1]
  have hδ_cap : δ ≤ angleCapR := hδ_lt_arc.trans (by linarith only [harc_cap])
  have hδ0 : 0 ≤ δ := (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p₀ p₁).1
  have hpi4 : angleCapR ≤ Real.pi / 4 := angleCap_lt_pi_div_four.le
  have hQ1 : 1 < Q := one_lt_one_div hrpos (by linarith only [C.radius_lt_half])
  have hinv_le1 : 1 / Q ≤ 1 := (div_le_one (by linarith only [hQ1])).mpr hQ1.le
  have hinv_neg1 : -1 ≤ 1 / Q := by linarith only [show (0 : ℝ) < 1 / Q by positivity]
  have harcsin_lt : Real.arcsin (1 / Q) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith only [hQ1])).mpr hQ1)
  have hQsin (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ Real.arcsin (1 / Q)) : Q * Real.sin t ≤ 1 := by
    have hs := sin_le_sin_Icc ht0 ht harcsin_lt.le
    rw [Real.sin_arcsin hinv_neg1 hinv_le1] at hs
    calc
      Q * Real.sin t ≤ Q * (1 / Q) := mul_le_mul_of_nonneg_left hs (by linarith only [hQ1])
      _ = 1 := by field_simp [(by linarith only [hQ1] : Q ≠ 0)]
  have hmid_le : fInward Q (δ / 2) ^ 2 ≤
      fInward Q ((DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) / 2) ^ 2 := by
    have ht0 : 0 ≤ δ / 2 := by linarith only [hδ0]
    have htle : δ / 2 ≤ (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) / 2 := by
      linarith only [hδsum]
    have ha0 : DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q ≤ Real.arcsin (1 / Q) := hi0.2.1
    have ha1 : DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ ≤ Real.arcsin (1 / Q) := hθ1_sym ▸ hi1.2.1
    have ha0_non : 0 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q := hi0.1
    have ha1_non : 0 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ := hθ1_sym ▸ hi1.1
    have ht2arc : (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) / 2 ≤ Real.arcsin (1 / Q) := by
      linarith only [ha0, ha1]
    have ht2pi2 : (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) / 2 ≤ Real.pi / 2 :=
      ht2arc.trans harcsin_lt.le
    have hq_mid : Q * Real.sin ((DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q + DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) / 2) ≤ 1 :=
      hQsin _ (by linarith only [ha0_non, ha1_non]) ht2arc
    have hm := fInward_mono_t hQ1 ht0 htle ht2pi2 hq_mid
    have hf0 : 0 ≤ fInward Q (δ / 2) := by
      have h0 := fInward_mono_t hQ1 le_rfl ht0 (by linarith only [hδ_cap, hpi4, Real.pi_pos])
        (hQsin _ ht0 (by linarith only [hδ_lt_arc]))
      have hzero : fInward Q 0 = Q - 1 := by
        dsimp [fInward]
        norm_num
      linarith only [h0, hzero, hQ1]
    exact pow_le_pow_left₀ hf0 hm 2
  have hprod : fInward Q (δ / 2) ^ 2 ≤ (Q * length p₀) * (Q * length p₁) := by
    have ha0_non : 0 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q := hi0.1
    have ha1_non : 0 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ := hθ1_sym ▸ hi1.1
    have ha0_arc : DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q ≤ Real.arcsin (1 / Q) := hi0.2.1
    have ha1_arc : DiskCovering.Geometry.Basic.VectorAngle.angle q p₁ ≤ Real.arcsin (1 / Q) := hθ1_sym ▸ hi1.2.1
    have hpi4_half : Real.arcsin (1 / Q) ≤ Real.pi / 4 := harc_cap.trans (by linarith only [hpi4, Real.pi_pos])
    have hm := fInward_mid_sq_le hQ1 ha0_non (ha0_arc.trans hpi4_half)
      (hQsin _ ha0_non ha0_arc) ha1_non (ha1_arc.trans hpi4_half)
      (hQsin _ ha1_non ha1_arc)
    have hf1_0 : 0 ≤ fInward Q (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q) := by
      have h0 := fInward_mono_t hQ1 le_rfl ha0_non (ha0_arc.trans harcsin_lt.le) (hQsin _ ha0_non ha0_arc)
      have hz : fInward Q 0 = Q - 1 := by dsimp [fInward]; norm_num
      linarith only [h0, hz, hQ1]
    have hf2_0 : 0 ≤ fInward Q (DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) := by
      have h0 := fInward_mono_t hQ1 le_rfl ha1_non (ha1_arc.trans harcsin_lt.le) (hQsin _ ha1_non ha1_arc)
      have hz : fInward Q 0 = Q - 1 := by dsimp [fInward]; norm_num
      linarith only [h0, hz, hQ1]
    have hle1 : fInward Q (DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) ≤ Q * length p₁ := hθ1_sym ▸ hi1.2.2.1
    have hmul : fInward Q (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ q) * fInward Q (DiskCovering.Geometry.Basic.VectorAngle.angle q p₁) ≤
        (Q * length p₀) * (Q * length p₁) :=
      mul_le_mul hi0.2.2.1 hle1 hf2_0 (hf1_0.trans hi0.2.2.1)
    exact (hmid_le.trans hm).trans hmul
  have htree := tree192_sound hq0.le hqmax.le hδ0 hδ_cap hδ_lt_arc
    hi0.1 (hi0.2.1.trans harc_cap) hi0.2.1
    (hθ1_sym ▸ hi1.1) ((hθ1_sym ▸ hi1.2.1).trans harc_cap) (hθ1_sym ▸ hi1.2.1)
    hδsum hprod hi0.2.2 (hθ1_sym ▸ hi1.2.2)
  have hsin_id : ((Q * length p₀) * (Q * length p₁) / 2) * Real.sin δ =
      Q ^ 2 * Classification.Area14.edgeArea C (o₀, o₁) := by
    have hce := DiskCovering.Geometry.Basic.VectorAngle.cross_eq_of_nonneg hcross.le
    dsimp [Classification.Area14.edgeArea]
    change ((Q * length p₀) * (Q * length p₁) / 2) * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ p₁) =
      Q ^ 2 * (cross p₀ p₁ / 2)
    rw [hce]
    ring
  have hcos_id : ((Q * length p₀) * (Q * length p₁) / 2) * (Real.sin δ + Real.cos δ - 1) -
      (Q * length p₀ - Q * length p₁) ^ 2 / 4 =
      Q ^ 2 * Classification.Area14.edgeArea C (o₀, o₁) - Q ^ 2 * sqDist p₀ p₁ / 4 := by
    have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram p₀ p₁
    have hce := DiskCovering.Geometry.Basic.VectorAngle.cross_eq_of_nonneg hcross.le
    have hvs : sqDist p₀ p₁ = sqNorm p₀ + sqNorm p₁ - 2 * dot p₀ p₁ := by
      dsimp [sqDist, vsub, sqNorm, dot]; ring
    have hl0 : length p₀ ^ 2 = sqNorm p₀ := Real.sq_sqrt (sqNorm_nonneg_pt p₀)
    have hl1 : length p₁ ^ 2 = sqNorm p₁ := Real.sq_sqrt (sqNorm_nonneg_pt p₁)
    dsimp [Classification.Area14.edgeArea, δ]
    rw [hvs, hgram, ← hl0, ← hl1]
    have hcr2 : Q ^ 2 * (cross p₀ p₁ / 2) = ((Q * length p₀) * (Q * length p₁) / 2) * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p₀ p₁) := by
      rw [hce]; ring
    rw [hcr2]
    ring
  rw [hsin_id] at htree
  rw [hcos_id] at htree
  exact ⟨hcross, hval_eq, htree.1, htree.2⟩

theorem owner_lower_and_site_count {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card = 14) :
    C.siteCount = 27 ∧ Fintype.card C.Face = 38 := by
  let Q := 1 / C.coveringRadius
  have hcount : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  have hstep := fun i => consecutive_owner_step C hB i
  have hsum_δ : (∑ i : Fin C.ownerCycle.count,
      DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
        (C.centers (C.ownerCycle.owner (C.ownerCycle.next i)))) = 2 * Real.pi := by
    have h1 := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C.ownerCycle
      C.prepared.normalizedCover C.radius_lt_half
    have h2 : ∀ i, DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
        (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) =
        2 * Real.pi * DiskCovering.Geometry.Basic.SignedAngle.turn (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) := by
      intro i
      dsimp [DiskCovering.Geometry.Basic.SignedAngle.turn]
      rw [← (hstep i).2.1]
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi]
    simp_rw [h2, ← Finset.mul_sum, h1, mul_one]
  have hlow : 2 * Real.pi * slopeR + 14 * interceptHR ≤
      Q ^ 2 * ∑ f : C.Face, Classification.Area14.faceArea C f := by
    have hle : ∑ i : Fin C.ownerCycle.count,
        (slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) + interceptHR) ≤
        ∑ i : Fin C.ownerCycle.count,
          Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) :=
      Finset.sum_le_sum (fun i _ => (hstep i).2.2.1)
    have hcountR : (C.ownerCycle.count : ℝ) = 14 := by exact_mod_cast hcount
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcountR, ← Finset.mul_sum,
      ← Classification.Area14.sum_owner_area C] at hle
    linarith only [hle]
  have hup : Q ^ 2 * ∑ f : C.Face, Classification.Area14.faceArea C f ≤
      (Fintype.card C.Face : ℝ) * Classification.Area14.faceCap := by
    have hr := (coveringRadius_bounds_of_fourteen C hB).2.1
    have hq2 : Q ^ 2 * C.coveringRadius ^ 2 = 1 := by
      dsimp [Q]; field_simp [hr.ne']
    have hface (f : C.Face) : Q ^ 2 * Classification.Area14.faceArea C f ≤ Classification.Area14.faceCap := by
      have h1 := mul_le_mul_of_nonneg_left (Classification.Area14.faceArea_le C f) (sq_nonneg Q)
      calc
        Q ^ 2 * Classification.Area14.faceArea C f ≤ Q ^ 2 * (Classification.Area14.faceCap * C.coveringRadius ^ 2) := h1
        _ = Classification.Area14.faceCap * (Q ^ 2 * C.coveringRadius ^ 2) := by ring
        _ = Classification.Area14.faceCap := by rw [hq2, mul_one]
    rw [Finset.mul_sum]
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hface f)
  have hgt36 : (36 : ℝ) < (Fintype.card C.Face : ℝ) := by
    have hmargin := lt_of_lt_of_le polygon_margin_gt_36 (hlow.trans hup)
    have hcap : (0 : ℝ) < Classification.Area14.faceCap := by norm_num [Classification.Area14.faceCap]
    nlinarith only [hmargin, hcap]
  have hF_ge37 : 37 ≤ Fintype.card C.Face := by
    exact_mod_cast (show (36 : ℕ) < Fintype.card C.Face from by exact_mod_cast hgt36)
  have hbound := Classification.ActualFaceBound.original_face_count_bound C
  have hbudget : C.siteCount ≤ 27 := C.prepared.within_budget
  have hfc : Fintype.card (VoronoiFace C.centers) + C.ownerCycle.count + 2 = 2 * C.siteCount :=
    Classification.Area14.owner_face_count C
  have hfeq : Fintype.card C.Face = Fintype.card (VoronoiFace C.centers) := rfl
  have hsite27 : C.siteCount = 27 := by omega
  have hF38 : Fintype.card C.Face = 38 := by omega
  exact ⟨hsite27, hF38⟩

private theorem quad_cycle_telescoping {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r) (y : Fin n) (u : Fin 4 → Fin n)
    (hunq : Function.Injective u) (hyu : ∀ m : Fin 4, y ≠ u m)
    (f : Fin 4 → VoronoiFace c)
    (hfval : ∀ m : Fin 4, (f m).val = {y, u m, u (finRotate 4 m)}) :
    (∑ m : Fin 4, orient (c (positiveTriangle (f m)).a) (c (positiveTriangle (f m)).b)
      (c (positiveTriangle (f m)).c)) =
      |∑ m : Fin 4, cross (c (u m)) (c (u (finRotate 4 m)))| := by
  let t := fun m => positiveTriangle (f m)
  have htri_sum (m : Fin 4) :
      (∑ e ∈ directedEdges (t m), cross (c e.1) (c e.2)) =
        orient (c (t m).a) (c (t m).b) (c (t m).c) := by
    have ht := positiveTriangle_valid h (f m)
    have hAB : ((t m).a, (t m).b) ≠ ((t m).b, (t m).c) := fun he => ht.1.1 (congrArg Prod.fst he)
    have hAC : ((t m).a, (t m).b) ≠ ((t m).c, (t m).a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
    have hBC : ((t m).b, (t m).c) ≠ ((t m).c, (t m).a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    dsimp [orient, cross, vsub]
    ring
  have hno_both (m : Fin 4) (a b : Fin n) :
      ¬((a, b) ∈ directedEdges (t m) ∧ (b, a) ∈ directedEdges (t m)) := by
    have ht := positiveTriangle_valid h (f m)
    have hab := ht.1.ne
    have hbc := ht.2.1.ne
    have hca := ht.2.2.ne
    rintro ⟨h1, h2⟩
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals solve
      | exact hab h3
      | exact hbc h3
      | exact hca h3
      | exact hab h3.symm
      | exact hbc h3.symm
      | exact hca h3.symm
      | exact hab h4.symm
      | exact hbc h4.symm
      | exact hca h4.symm
  have hf_ne (m : Fin 4) : f m ≠ f (finRotate 4 m) := by
    intro he
    have hv := congrArg Subtype.val he
    rw [hfval m, hfval (finRotate 4 m)] at hv
    have hmem : u (finRotate 4 (finRotate 4 m)) ∈ ({y, u m, u (finRotate 4 m)} : Finset (Fin n)) := by
      rw [hv]; simp
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hyu _ h1.symm
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · have heq := hunq h2
        fin_cases m <;> revert heq <;> decide
      · have h3 := hunq (Finset.mem_singleton.mp h2)
        fin_cases m <;> revert h3 <;> decide
  have hedge_trichotomy (m : Fin 4) :
      ((y, u m) ∈ directedEdges (t m) ∧ (u (finRotate 4 m), y) ∈ directedEdges (t m) ∧
        directedEdges (t m) = {(y, u m), (u m, u (finRotate 4 m)), (u (finRotate 4 m), y)}) ∨
      ((u m, y) ∈ directedEdges (t m) ∧ (y, u (finRotate 4 m)) ∈ directedEdges (t m) ∧
        directedEdges (t m) = {(u m, y), (y, u (finRotate 4 m)), (u (finRotate 4 m), u m)}) := by
    have ht := positiveTriangle_valid h (f m)
    have hmem : (t m).vertices = {y, u m, u (finRotate 4 m)} :=
      (positiveTriangle_vertices (f m)).trans (hfval m)
    have ha : (t m).a ∈ (t m).vertices := by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hb : (t m).b ∈ (t m).vertices := by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hc : (t m).c ∈ (t m).vertices := by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    rw [hmem] at ha hb hc
    have hne01 : y ≠ u m := hyu m
    have hne12 : u m ≠ u (finRotate 4 m) := fun he => by
      have h' := hunq he; fin_cases m <;> revert h' <;> decide
    have hne02 : y ≠ u (finRotate 4 m) := hyu _
    have hab := ht.1.ne
    have hbc := ht.2.1.ne
    have hca := ht.2.2.ne
    have hdeq : directedEdges (t m) =
        {((t m).a, (t m).b), ((t m).b, (t m).c), ((t m).c, (t m).a)} := rfl
    have cyc : ∀ α β γ : Fin n × Fin n, ({α, β, γ} : Finset _) = {β, γ, α} := by
      intro α β γ
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have mkL :
        directedEdges (t m) = {(y, u m), (u m, u (finRotate 4 m)), (u (finRotate 4 m), y)} →
        ((y, u m) ∈ directedEdges (t m) ∧ (u (finRotate 4 m), y) ∈ directedEdges (t m) ∧
          directedEdges (t m) = {(y, u m), (u m, u (finRotate 4 m)), (u (finRotate 4 m), y)}) ∨
        ((u m, y) ∈ directedEdges (t m) ∧ (y, u (finRotate 4 m)) ∈ directedEdges (t m) ∧
          directedEdges (t m) = {(u m, y), (y, u (finRotate 4 m)), (u (finRotate 4 m), u m)}) :=
      fun h => Or.inl ⟨by rw [h]; simp, by rw [h]; simp, h⟩
    have mkR :
        directedEdges (t m) = {(u m, y), (y, u (finRotate 4 m)), (u (finRotate 4 m), u m)} →
        ((y, u m) ∈ directedEdges (t m) ∧ (u (finRotate 4 m), y) ∈ directedEdges (t m) ∧
          directedEdges (t m) = {(y, u m), (u m, u (finRotate 4 m)), (u (finRotate 4 m), y)}) ∨
        ((u m, y) ∈ directedEdges (t m) ∧ (y, u (finRotate 4 m)) ∈ directedEdges (t m) ∧
          directedEdges (t m) = {(u m, y), (y, u (finRotate 4 m)), (u (finRotate 4 m), u m)}) :=
      fun h => Or.inr ⟨by rw [h]; simp, by rw [h]; simp, h⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with hta | hta | hta <;>
      rcases hb with htb | htb | htb <;>
      rcases hc with htc | htc | htc
    all_goals solve
      | exact False.elim (hab (hta.trans htb.symm))
      | exact False.elim (hbc (htb.trans htc.symm))
      | exact False.elim (hca (htc.trans hta.symm))
      | (apply mkL; rw [hdeq, hta, htb, htc])
      | (apply mkL; rw [hdeq, hta, htb, htc, cyc])
      | (apply mkL; rw [hdeq, hta, htb, htc, cyc, cyc])
      | (apply mkR; rw [hdeq, hta, htb, htc])
      | (apply mkR; rw [hdeq, hta, htb, htc, cyc])
      | (apply mkR; rw [hdeq, hta, htb, htc, cyc, cyc])
  have hfwd_step (m : Fin 4) : (y, u m) ∈ directedEdges (t m) →
      (y, u (finRotate 4 m)) ∈ directedEdges (t (finRotate 4 m)) := by
    intro hm
    rcases hedge_trichotomy m with ⟨_, hnext, _⟩ | ⟨hbad, _, _⟩
    · rcases hedge_trichotomy (finRotate 4 m) with ⟨hn, _, _⟩ | ⟨hdup, _, _⟩
      · exact hn
      · exfalso
        dsimp only [t] at hnext hdup
        exact hf_ne m (directed_edge_unique h (f m) (f (finRotate 4 m)) (u (finRotate 4 m), y) hnext hdup)
    · exact False.elim (hno_both m y (u m) ⟨hm, hbad⟩)
  have hrev_step (m : Fin 4) : (u m, y) ∈ directedEdges (t m) →
      (u (finRotate 4 m), y) ∈ directedEdges (t (finRotate 4 m)) := by
    intro hm
    rcases hedge_trichotomy m with ⟨hbad, _, _⟩ | ⟨_, hnext, _⟩
    · exact False.elim (hno_both m y (u m) ⟨hbad, hm⟩)
    · rcases hedge_trichotomy (finRotate 4 m) with ⟨hdup, _, _⟩ | ⟨hn, _, _⟩
      · exfalso
        dsimp only [t] at hnext hdup
        exact hf_ne m (directed_edge_unique h (f m) (f (finRotate 4 m)) (y, u (finRotate 4 m)) hnext hdup)
      · exact hn
  have hsum_pos (m : Fin 4) : 0 < orient (c (t m).a) (c (t m).b) (c (t m).c) :=
    positiveTriangle_positive h (f m)
  have hlhs_pos : 0 < ∑ m : Fin 4, orient (c (t m).a) (c (t m).b) (c (t m).c) :=
    Finset.sum_pos (fun m _ => hsum_pos m) Finset.univ_nonempty
  have hr0 : finRotate 4 0 = 1 := by decide
  have hr1 : finRotate 4 1 = 2 := by decide
  have hr2 : finRotate 4 2 = 3 := by decide
  have hr3 : finRotate 4 3 = 0 := by decide
  have sum_triple : ∀ (s : Finset (Fin n × Fin n)) (e₁ e₂ e₃ : Fin n × Fin n),
      s = {e₁, e₂, e₃} → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      (∑ e ∈ s, cross (c e.1) (c e.2)) =
        cross (c e₁.1) (c e₁.2) + cross (c e₂.1) (c e₂.2) + cross (c e₃.1) (c e₃.2) := by
    intro s e₁ e₂ e₃ hs h12 h13 h23
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, h12, h13,
      or_self, not_false_eq_true]),
      Finset.sum_insert (by simp only [Finset.mem_singleton, h23, not_false_eq_true]),
      Finset.sum_singleton]
    ring
  rcases hedge_trichotomy 0 with ⟨h0, _, _⟩ | ⟨h0, _, _⟩
  · have h1 := hfwd_step 0 h0
    have h2 := hfwd_step 1 h1
    have h3 := hfwd_step 2 h2
    have hm (m : Fin 4) : (∑ e ∈ directedEdges (t m), cross (c e.1) (c e.2)) =
        cross (c y) (c (u m)) + cross (c (u m)) (c (u (finRotate 4 m))) +
          cross (c (u (finRotate 4 m))) (c y) := by
      have hall : (y, u m) ∈ directedEdges (t m) := by
        fin_cases m
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      rcases hedge_trichotomy m with ⟨_, _, hset⟩ | ⟨hbad, _, _⟩
      · have hne12 : (y, u m) ≠ (u m, u (finRotate 4 m)) := fun he => hyu m (Prod.mk.inj he).1
        have hne13 : (y, u m) ≠ (u (finRotate 4 m), y) := fun he => hyu (finRotate 4 m) (Prod.mk.inj he).1
        have hne23 : (u m, u (finRotate 4 m)) ≠ (u (finRotate 4 m), y) :=
          fun he => hyu (finRotate 4 m) (Prod.mk.inj he).2.symm
        exact sum_triple _ _ _ _ hset hne12 hne13 hne23
      · exact False.elim (hno_both m y (u m) ⟨hall, hbad⟩)
    have htotal : (∑ m : Fin 4, orient (c (t m).a) (c (t m).b) (c (t m).c)) =
        ∑ m : Fin 4, cross (c (u m)) (c (u (finRotate 4 m))) := by
      simp_rw [← htri_sum, hm, Fin.sum_univ_four, hr0, hr1, hr2, hr3]
      have ha (p q : Point) : cross p q + cross q p = 0 := by dsimp [cross]; ring
      linarith only [ha (c y) (c (u 0)), ha (c y) (c (u 1)),
        ha (c y) (c (u 2)), ha (c y) (c (u 3))]
    rw [htotal, abs_of_pos (htotal ▸ hlhs_pos)]
  · have h1 := hrev_step 0 h0
    have h2 := hrev_step 1 h1
    have h3 := hrev_step 2 h2
    have hm (m : Fin 4) : (∑ e ∈ directedEdges (t m), cross (c e.1) (c e.2)) =
        cross (c (u m)) (c y) + cross (c y) (c (u (finRotate 4 m))) +
          cross (c (u (finRotate 4 m))) (c (u m)) := by
      have hall : (u m, y) ∈ directedEdges (t m) := by
        fin_cases m
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      rcases hedge_trichotomy m with ⟨hbad, _, _⟩ | ⟨_, _, hset⟩
      · exact False.elim (hno_both m y (u m) ⟨hbad, hall⟩)
      · have hne12 : (u m, y) ≠ (y, u (finRotate 4 m)) := fun he => hyu m (Prod.mk.inj he).1.symm
        have hne13 : (u m, y) ≠ (u (finRotate 4 m), u m) := fun he => hyu m (Prod.mk.inj he).2
        have hne23 : (y, u (finRotate 4 m)) ≠ (u (finRotate 4 m), u m) :=
          fun he => hyu (finRotate 4 m) (Prod.mk.inj he).1
        exact sum_triple _ _ _ _ hset hne12 hne13 hne23
    have htotal : (∑ m : Fin 4, orient (c (t m).a) (c (t m).b) (c (t m).c)) =
        -(∑ m : Fin 4, cross (c (u m)) (c (u (finRotate 4 m)))) := by
      simp_rw [← htri_sum, hm, Fin.sum_univ_four, hr0, hr1, hr2, hr3]
      have ha (p q : Point) : cross p q + cross q p = 0 := by dsimp [cross]; ring
      linarith only [ha (c y) (c (u 0)), ha (c y) (c (u 1)),
        ha (c y) (c (u 2)), ha (c y) (c (u 3)),
        ha (c (u 0)) (c (u 1)), ha (c (u 1)) (c (u 2)),
        ha (c (u 2)) (c (u 3)), ha (c (u 3)) (c (u 0))]
    rw [htotal, abs_of_neg (by linarith only [htotal, hlhs_pos])]

theorem quad_area_le_edges {R : ℝ} (C : ActualCompetitor R) (y : Fin C.siteCount)
    (u : Fin 4 → Fin C.siteCount) (hunq : Function.Injective u)
    (hyu : ∀ m : Fin 4, y ≠ u m)
    (f : Fin 4 → C.Face)
    (hfval : ∀ m : Fin 4, (f m).val = {y, u m, u (finRotate 4 m)}) :
    ∑ m : Fin 4, Classification.Area14.faceArea C (f m) ≤
      (∑ m : Fin 4, sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m)))) / 4 := by
  have hsum : (∑ m : Fin 4, 2 * Classification.Area14.faceArea C (f m)) =
      |∑ m : Fin 4, cross (C.centers (u m)) (C.centers (u (finRotate 4 m)))| := by
    have hf (m : Fin 4) : 2 * Classification.Area14.faceArea C (f m) =
        orient (C.centers (positiveTriangle (f m)).a) (C.centers (positiveTriangle (f m)).b)
          (C.centers (positiveTriangle (f m)).c) := by
      rw [Classification.Area14.faceArea_eq C (f m)]; ring
    simp_rw [hf]
    exact quad_cycle_telescoping C.prepared.normalizedCover y u hunq hyu f hfval
  let d1 := vsub (C.centers (u 2)) (C.centers (u 0))
  let d2 := vsub (C.centers (u 3)) (C.centers (u 1))
  have hr0 : finRotate 4 0 = 1 := by decide
  have hr1 : finRotate 4 1 = 2 := by decide
  have hr2 : finRotate 4 2 = 3 := by decide
  have hr3 : finRotate 4 3 = 0 := by decide
  have hid : (∑ m : Fin 4, cross (C.centers (u m)) (C.centers (u (finRotate 4 m)))) =
      cross d1 d2 := by
    rw [Fin.sum_univ_four, hr0, hr1, hr2, hr3]
    dsimp [d1, d2, vsub, cross]
    ring
  have hcr : |cross d1 d2| ≤ (sqNorm d1 + sqNorm d2) / 2 := by
    have h1 := abs_cross_le_mul_length d1 d2
    have h2 : length d1 * length d2 ≤ (length d1 ^ 2 + length d2 ^ 2) / 2 := by
      have : (length d1 - length d2) ^ 2 ≥ 0 := sq_nonneg _
      linarith only [this]
    have hl1 : length d1 ^ 2 = sqNorm d1 := Real.sq_sqrt (sqNorm_nonneg_pt d1)
    have hl2 : length d2 ^ 2 = sqNorm d2 := Real.sq_sqrt (sqNorm_nonneg_pt d2)
    linarith only [h1, h2, hl1, hl2]
  have hdiag : sqNorm d1 + sqNorm d2 ≤
      ∑ m : Fin 4, sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) := by
    rw [Fin.sum_univ_four, hr0, hr1, hr2, hr3]
    have hs : 0 ≤ sqNorm (vsub (vsub (C.centers (u 0)) (C.centers (u 1)))
        (vsub (C.centers (u 3)) (C.centers (u 2)))) := sqNorm_nonneg_pt _
    dsimp [d1, d2, sqDist, vsub, sqNorm] at *
    linarith only [hs, show
      ((C.centers (u 0)).1 - (C.centers (u 1)).1) ^ 2 + ((C.centers (u 0)).2 - (C.centers (u 1)).2) ^ 2 +
      (((C.centers (u 1)).1 - (C.centers (u 2)).1) ^ 2 + ((C.centers (u 1)).2 - (C.centers (u 2)).2) ^ 2) +
      (((C.centers (u 2)).1 - (C.centers (u 3)).1) ^ 2 + ((C.centers (u 2)).2 - (C.centers (u 3)).2) ^ 2) +
      (((C.centers (u 3)).1 - (C.centers (u 0)).1) ^ 2 + ((C.centers (u 3)).2 - (C.centers (u 0)).2) ^ 2) -
      ((((C.centers (u 2)).1 - (C.centers (u 0)).1) ^ 2 + ((C.centers (u 2)).2 - (C.centers (u 0)).2) ^ 2) +
       (((C.centers (u 3)).1 - (C.centers (u 1)).1) ^ 2 + ((C.centers (u 3)).2 - (C.centers (u 1)).2) ^ 2)) =
      (((C.centers (u 0)).1 - (C.centers (u 1)).1) - ((C.centers (u 3)).1 - (C.centers (u 2)).1)) ^ 2 +
      (((C.centers (u 0)).2 - (C.centers (u 1)).2) - ((C.centers (u 3)).2 - (C.centers (u 2)).2)) ^ 2 by ring]
  rw [← Finset.mul_sum] at hsum
  rw [hid] at hsum
  linarith only [hsum, hcr, hdiag]

theorem nonowner_edge_cstar_bound {R : ℝ} (C : ActualCompetitor R) (hr : 0 < C.coveringRadius)
    (g : C.Face) {a b : Fin C.siteCount} (ha : a ∈ g.val) (hb : b ∈ g.val) (hab : a ≠ b) :
    let Q := 1 / C.coveringRadius
    Q ^ 2 * sqDist (C.centers a) (C.centers b) / 4 + Q ^ 2 * Classification.Area14.faceArea C g ≤ cStarR := by
  let Q := 1 / C.coveringRadius
  have hnoThree := C.prepared.normalizedCover.no_three_collinear
  have hca := g.witness_mem hnoThree a ha
  have hcb := g.witness_mem hnoThree b hb
  obtain ⟨j, hj⟩ := C.covers_actual.2 g.witness hca.1
  have hda : sqDist g.witness (C.centers a) ≤ C.coveringRadius ^ 2 := (hca.2 j).trans hj
  have hdb : sqDist g.witness (C.centers b) ≤ C.coveringRadius ^ 2 := (hcb.2 j).trans hj
  have hd3 : ∃ d ∈ g.val, d ≠ a ∧ d ≠ b ∧ g.val = {a, b, d} := by
    have hm := fun x => g.mem_iff_labels x
    have hcover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
      decide
    have step : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        g.labels i = a → g.labels j = b →
        ∃ d ∈ g.val, d ≠ a ∧ d ≠ b ∧ g.val = {a, b, d} := by
      intro i j k hij hik hjk hia hjb
      refine ⟨g.labels k, g.labels_mem k,
        fun h => hik.symm (g.labels.injective (h.trans hia.symm)),
        fun h => hjk.symm (g.labels.injective (h.trans hjb.symm)), ?_⟩
      ext x
      rw [hm x, ← hia, ← hjb]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have go : ∀ m : Fin 3, x = g.labels m → x = g.labels i ∨ x = g.labels j ∨ x = g.labels k := by
          intro m hm'
          rcases hcover i j k hij hik hjk m with rfl | rfl | rfl
          · exact Or.inl hm'
          · exact Or.inr (Or.inl hm')
          · exact Or.inr (Or.inr hm')
        rcases hx with h | h | h
        · exact go 0 h
        · exact go 1 h
        · exact go 2 h
      · intro hx
        have go : ∀ m : Fin 3, x = g.labels m → x = g.labels 0 ∨ x = g.labels 1 ∨ x = g.labels 2 := by
          intro m hm'
          fin_cases m
          · exact Or.inl hm'
          · exact Or.inr (Or.inl hm')
          · exact Or.inr (Or.inr hm')
        rcases hx with h | h | h
        · exact go i h
        · exact go j h
        · exact go k h
    rcases (hm a).mp ha with ha0 | ha1 | ha2 <;> rcases (hm b).mp hb with hb0 | hb1 | hb2
    · exact False.elim (hab (ha0.trans hb0.symm))
    · exact step 0 1 2 (by decide) (by decide) (by decide) ha0.symm hb1.symm
    · exact step 0 2 1 (by decide) (by decide) (by decide) ha0.symm hb2.symm
    · exact step 1 0 2 (by decide) (by decide) (by decide) ha1.symm hb0.symm
    · exact False.elim (hab (ha1.trans hb1.symm))
    · exact step 1 2 0 (by decide) (by decide) (by decide) ha1.symm hb2.symm
    · exact step 2 0 1 (by decide) (by decide) (by decide) ha2.symm hb0.symm
    · exact step 2 1 0 (by decide) (by decide) (by decide) ha2.symm hb1.symm
    · exact False.elim (hab (ha2.trans hb2.symm))
  rcases hd3 with ⟨d, hdmem, hda_ne, hdb_ne, hgval⟩
  have hcd := g.witness_mem hnoThree d hdmem
  have hdd : sqDist g.witness (C.centers d) ≤ C.coveringRadius ^ 2 := (hcd.2 j).trans hj
  let shift := fun p : Point => (Q * (p.1 - g.witness.1), Q * (p.2 - g.witness.2))
  let p₁ := shift (C.centers a)
  let p₂ := shift (C.centers b)
  let p₃ := shift (C.centers d)
  have hq2 : Q ^ 2 * C.coveringRadius ^ 2 = 1 := by dsimp [Q]; field_simp [hr.ne']
  have hsq_le1 (x : Fin C.siteCount) (hx : sqDist g.witness (C.centers x) ≤ C.coveringRadius ^ 2) :
      sqNorm (shift (C.centers x)) ≤ 1 := by
    have heq : sqNorm (shift (C.centers x)) = Q ^ 2 * sqDist g.witness (C.centers x) := by
      dsimp [shift, sqNorm, sqDist, vsub]; ring
    rw [heq]
    nlinarith only [hx, hq2, sq_nonneg Q]
  have hp1 := hsq_le1 a hda
  have hp2 := hsq_le1 b hdb
  have hp3 := hsq_le1 d hdd
  let mid : Point := ((p₁.1 + p₂.1) / 2, (p₁.2 + p₂.2) / 2)
  let v : Point := ((p₂.1 - p₁.1) / 2, (p₂.2 - p₁.2) / 2)
  have hpara : sqNorm mid + sqNorm v = (sqNorm p₁ + sqNorm p₂) / 2 := by
    dsimp [mid, v, sqNorm]; ring
  have hparale1 : sqNorm mid + sqNorm v ≤ 1 := by linarith only [hpara, hp1, hp2]
  have hv_sq : 4 * sqNorm v = Q ^ 2 * sqDist (C.centers a) (C.centers b) := by
    dsimp [v, p₁, p₂, shift, sqNorm, sqDist, vsub]; ring
  let lenA := 2 * length v
  have hA0 : 0 ≤ lenA := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hA2 : lenA ^ 2 = 4 * sqNorm v := by
    dsimp [lenA]
    rw [mul_pow, show length v ^ 2 = sqNorm v from Real.sq_sqrt (sqNorm_nonneg_pt v)]
    ring
  have hA_le : lenA ^ 2 ≤ 4 := by
    have : 0 ≤ sqNorm mid := sqNorm_nonneg_pt mid
    linarith only [hA2, hparale1, this]
  let lenB := Real.sqrt (4 - lenA ^ 2)
  have hB0 : 0 ≤ lenB := Real.sqrt_nonneg _
  have hAB : lenA ^ 2 + lenB ^ 2 = 4 := by
    dsimp [lenB]; rw [Real.sq_sqrt (by linarith only [hA_le])]; ring
  have hmid_le : length mid ≤ lenB / 2 := by
    have h4 : (2 * length mid) ^ 2 ≤ lenB ^ 2 := by
      rw [mul_pow, show length mid ^ 2 = sqNorm mid from Real.sq_sqrt (sqNorm_nonneg_pt mid)]
      linarith only [hparale1, hA2, hAB]
    have hm2 : 0 ≤ 2 * length mid := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h2 : 2 * length mid ≤ lenB := by nlinarith only [h4, hm2, hB0]
    linarith only [h2]
  have hp3_le : length p₃ ≤ 1 := by
    have : length p₃ ^ 2 ≤ 1 ^ 2 := by
      rw [show length p₃ ^ 2 = sqNorm p₃ from Real.sq_sqrt (sqNorm_nonneg_pt p₃)]
      linarith only [hp3]
    have hl : 0 ≤ length p₃ := Real.sqrt_nonneg _
    nlinarith only [this, hl]
  have harea_eq : 2 * Q ^ 2 * Classification.Area14.faceArea C g = |cross (vsub p₂ p₁) (vsub p₃ p₁)| := by
    have hf := Classification.Area14.faceArea_eq C g
    have hpos := positiveTriangle_positive C.prepared.normalizedCover g
    have habs : orient (C.centers (positiveTriangle g).a) (C.centers (positiveTriangle g).b)
        (C.centers (positiveTriangle g).c) =
        |orient (C.centers a) (C.centers b) (C.centers d)| := by
      have hmem : (positiveTriangle g).vertices = {a, b, d} :=
        (positiveTriangle_vertices g).trans hgval
      have ht := positiveTriangle_valid C.prepared.normalizedCover g
      have ha' := (positiveTriangle g).a
      have hc' : ∀ x y z : Fin C.siteCount, ({x, y, z} : Finset _) = {a, b, d} →
          x ≠ y → y ≠ z → z ≠ x →
          |orient (C.centers x) (C.centers y) (C.centers z)| =
            |orient (C.centers a) (C.centers b) (C.centers d)| := by
        intro x y z hset hxy hyz hzx
        have hx : x ∈ ({a, b, d} : Finset _) := by rw [← hset]; simp
        have hy : y ∈ ({a, b, d} : Finset _) := by rw [← hset]; simp
        have hz : z ∈ ({a, b, d} : Finset _) := by rw [← hset]; simp
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl
        all_goals solve
          | exact False.elim (hxy rfl)
          | exact False.elim (hyz rfl)
          | exact False.elim (hzx rfl)
          | rfl
          | rw [orient_rotate]
          | rw [orient_rotate, orient_rotate]
          | rw [orient_swap, abs_neg]
          | rw [orient_rotate, orient_swap, abs_neg]
          | rw [orient_rotate, orient_rotate, orient_swap, abs_neg]
      have hsub := hc' _ _ _ hmem ht.1.ne ht.2.1.ne ht.2.2.ne
      rw [← abs_of_pos hpos, hsub]
    have hshift : Q ^ 2 * |orient (C.centers a) (C.centers b) (C.centers d)| =
        |cross (vsub p₂ p₁) (vsub p₃ p₁)| := by
      have heq : cross (vsub p₂ p₁) (vsub p₃ p₁) = Q ^ 2 * orient (C.centers a) (C.centers b) (C.centers d) := by
        dsimp [p₁, p₂, p₃, shift, orient, vsub, cross]; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg Q)]
    rw [hf, ← hshift, habs]
    ring
  have hcross_eq : cross (vsub p₂ p₁) (vsub p₃ p₁) = 2 * cross v (vsub p₃ mid) := by
    dsimp [v, mid, vsub, cross]; ring
  have hdiff_len : length (vsub p₃ mid) ≤ length p₃ + length mid := by
    have hid : sqNorm (vsub p₃ mid) = sqNorm p₃ + sqNorm mid - 2 * dot p₃ mid := by
      dsimp [vsub, sqNorm, dot]; ring
    have hdot : -dot p₃ mid ≤ length p₃ * length mid := by
      have hg := DiskCovering.Geometry.Basic.VectorAngle.gram p₃ mid
      have hneg1 : -1 ≤ Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p₃ mid) := Real.neg_one_le_cos _
      have hm : 0 ≤ length p₃ * length mid := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (show -Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p₃ mid) ≤ 1 by linarith only [hneg1]) hm
      linarith only [hg, hmul]
    have hsq : length (vsub p₃ mid) ^ 2 ≤ (length p₃ + length mid) ^ 2 := by
      have hlv : length (vsub p₃ mid) ^ 2 = sqNorm (vsub p₃ mid) := Real.sq_sqrt (sqNorm_nonneg_pt _)
      have hl0 : length p₃ ^ 2 = sqNorm p₃ := Real.sq_sqrt (sqNorm_nonneg_pt p₃)
      have hl1 : length mid ^ 2 = sqNorm mid := Real.sq_sqrt (sqNorm_nonneg_pt mid)
      nlinarith only [hid, hdot, hlv, hl0, hl1]
    have h0v : 0 ≤ length (vsub p₃ mid) := Real.sqrt_nonneg _
    have h0p : 0 ≤ length p₃ := Real.sqrt_nonneg _
    have h0m : 0 ≤ length mid := Real.sqrt_nonneg _
    nlinarith only [hsq, h0v, h0p, h0m]
  have harea_ub : Q ^ 2 * Classification.Area14.faceArea C g ≤ lenA / 2 + lenA * lenB / 4 := by
    rw [hcross_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at harea_eq
    have hc := abs_cross_le_mul_length v (vsub p₃ mid)
    have hlen_ub : length v * length (vsub p₃ mid) ≤ (lenA / 2) * (1 + lenB / 2) :=
      mul_le_mul (by dsimp [lenA]; linarith only) (hdiff_len.trans (add_le_add hp3_le hmid_le))
        (Real.sqrt_nonneg _) (by dsimp [lenA]; linarith only [hA0])
    linarith only [harea_eq, hc, hlen_ub]
  have hz_eq : Q ^ 2 * sqDist (C.centers a) (C.centers b) / 4 = lenA ^ 2 / 4 := by
    rw [← hv_sq, hA2]
  dsimp only [Q] at hz_eq harea_ub ⊢
  rw [hz_eq]
  linarith only [harea_ub, cstar_quad_bound hA0 hB0 hAB]

theorem no_deg4_nonowner {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14)
    {y : Fin C.siteCount} (hy : y ∉ C.owners)
    (hdeg : (neighbors C.centers y).card = 4) : False := by
  have hy_not_bd : y ∉ unitBoundaryCells C.centers := by
    intro hbd
    exact hy ((C.ownerCycle_exact y).mpr ((C.ownerCycle.owner_range y).mp hbd))
  have hnorm := C.prepared.normalizedCover
  have hpriv := C.prepared.toPreparedCover.private_points
  have hbounds := coveringRadius_bounds_of_fourteen C hB
  have hrpos : 0 < C.coveringRadius := hbounds.2.1
  have hF38 : Fintype.card C.Face = 38 := (owner_lower_and_site_count C hB).2
  let Q := 1 / C.coveringRadius
  have hq2r2 : Q ^ 2 * C.coveringRadius ^ 2 = 1 := by dsimp [Q]; field_simp [hrpos.ne']
  obtain ⟨xs, hnodup, _, hmem, _, hfaces_eq⟩ := exists_ordered_internal_link hnorm hy_not_bd
  have hxs_len : xs.length = 4 := by
    have hle : xs.length ≤ Fintype.card (Neighbor C.centers y) := hnodup.length_le_card
    have hge : Fintype.card (Neighbor C.centers y) ≤ xs.length := by
      have hsub : (Finset.univ : Finset (Neighbor C.centers y)) ⊆ xs.toFinset :=
        fun x _ => List.mem_toFinset.mpr (hmem x)
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le xs)
    have hcard : Fintype.card (Neighbor C.centers y) = 4 := by
      rw [← hdeg]
      refine Finset.card_bij (fun (a : Neighbor C.centers y) _ => a.val)
        (fun a _ => mem_neighbors.mpr a.property)
        (fun a b _ _ hab => Subtype.ext hab)
        (fun j hj => ⟨⟨j, mem_neighbors.mp hj⟩, Finset.mem_univ _, rfl⟩)
    omega
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, xs'⟩⟩⟩⟩
  · exfalso; simp only [List.length_nil] at hxs_len; omega
  · exfalso; simp only [List.length_cons, List.length_nil] at hxs_len; omega
  · exfalso; simp only [List.length_cons, List.length_nil] at hxs_len; omega
  · exfalso; simp only [List.length_cons, List.length_nil] at hxs_len; omega
  have hxs'_empty : xs' = [] := by
    rw [← List.length_eq_zero_iff]
    simp only [List.length_cons] at hxs_len
    omega
  subst xs'
  let v : Fin 4 → Neighbor C.centers y := fun m => match m with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  have hv_inj : Function.Injective v := by
    intro m₁ m₂ heq
    have hnd : ([x0, x1, x2, x3] : List _).Nodup := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨hx01, hx02, hx03⟩, ⟨hx12, hx13⟩, hx23, _⟩
    fin_cases m₁ <;> fin_cases m₂ <;> dsimp [v] at heq
    all_goals first
      | rfl
      | exact False.elim (hx01 heq) | exact False.elim (hx01 heq.symm)
      | exact False.elim (hx02 heq) | exact False.elim (hx02 heq.symm)
      | exact False.elim (hx03 heq) | exact False.elim (hx03 heq.symm)
      | exact False.elim (hx12 heq) | exact False.elim (hx12 heq.symm)
      | exact False.elim (hx13 heq) | exact False.elim (hx13 heq.symm)
      | exact False.elim (hx23 heq) | exact False.elim (hx23 heq.symm)
  let u : Fin 4 → Fin C.siteCount := fun m => (v m).val
  have hunq : Function.Injective u := fun m₁ m₂ heq => hv_inj (Subtype.ext heq)
  have hyu : ∀ m : Fin 4, y ≠ u m := fun m he => (v m).property.1 he
  have hpair_mem (m : Fin 4) : {y, u m, u (finRotate 4 m)} ∈
      Finset.image Subtype.val {f : VoronoiFace C.centers | y ∈ f.val} := by
    rw [hfaces_eq, List.mem_toFinset]
    change _ ∈ List.map (fun ab : Neighbor C.centers y × Neighbor C.centers y =>
        ({y, ab.1.val, ab.2.val} : Finset (Fin C.siteCount)))
      [(x0, x1), (x1, x2), (x2, x3), (x3, x0)]
    have hr0 : finRotate 4 0 = 1 := by decide
    have hr1 : finRotate 4 1 = 2 := by decide
    have hr2 : finRotate 4 2 = 3 := by decide
    have hr3 : finRotate 4 3 = 0 := by decide
    fin_cases m
    · change {y, u 0, u (finRotate 4 0)} ∈ _; rw [hr0]; exact List.mem_cons_self
    · change {y, u 1, u (finRotate 4 1)} ∈ _; rw [hr1]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · change {y, u 2, u (finRotate 4 2)} ∈ _; rw [hr2]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · change {y, u 3, u (finRotate 4 3)} ∈ _; rw [hr3]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  choose f hf_prop using fun m => Finset.mem_image.mp (hpair_mem m)
  have hf_val (m : Fin 4) : (f m).val = {y, u m, u (finRotate 4 m)} := (hf_prop m).2
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ he
    have hv := congrArg Subtype.val he
    rw [hf_val m₁, hf_val m₂] at hv
    have hm1 : u m₁ ∈ ({y, u m₂, u (finRotate 4 m₂)} : Finset (Fin C.siteCount)) := by rw [← hv]; simp
    have hm1' : u (finRotate 4 m₁) ∈ ({y, u m₂, u (finRotate 4 m₂)} : Finset (Fin C.siteCount)) := by rw [← hv]; simp
    rcases Finset.mem_insert.mp hm1 with h | h
    · exact False.elim (hyu m₁ h.symm)
    · rcases Finset.mem_insert.mp hm1' with h' | h'
      · exact False.elim (hyu _ h'.symm)
      · rcases Finset.mem_insert.mp h with h1 | h1 <;> rcases Finset.mem_insert.mp h' with h2 | h2
        · exfalso
          have a1 := hunq h1; have a2 := hunq h2
          fin_cases m₁ <;> fin_cases m₂ <;> revert a1 a2 <;> decide
        · exact hunq h1
        · exfalso
          have a1 := hunq (Finset.mem_singleton.mp h1)
          have a2 := hunq h2
          fin_cases m₁ <;> fin_cases m₂ <;> revert a1 a2 <;> decide
        · exfalso
          have a1 := hunq (Finset.mem_singleton.mp h1)
          have a2 := hunq (Finset.mem_singleton.mp h2)
          fin_cases m₁ <;> fin_cases m₂ <;> revert a1 a2 <;> decide
  let isOwnEdge : Fin 4 → Bool := fun m => decide (u m ∈ C.owners ∧ u (finRotate 4 m) ∈ C.owners)
  have hcount : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  have hne_rot : ∀ a : Fin 4, a ≠ finRotate 4 a := by decide
  have hne_rot2 : ∀ a b : Fin 4, a = finRotate 4 b → finRotate 4 a = b → False := by decide
  have hne_rot3 : ∀ a b : Fin 4, a = finRotate 4 b → finRotate 4 a = finRotate 4 b → False := by decide
  have hne_rot4 : ∀ a : Fin 4, a ≠ finRotate 4 (finRotate 4 a) := by decide
  have hne_rot5 : ∀ a : Fin 4, a ≠ finRotate 4 (finRotate 4 (finRotate 4 a)) := by decide
  have hne_rot6 : ∀ a : Fin 4, finRotate 4 a ≠ finRotate 4 (finRotate 4 a) := by decide
  have hne_rot7 : ∀ a : Fin 4, finRotate 4 a ≠ finRotate 4 (finRotate 4 (finRotate 4 a)) := by decide
  have hne_rot8 : ∀ a : Fin 4, finRotate 4 (finRotate 4 a) ≠ finRotate 4 (finRotate 4 (finRotate 4 a)) := by decide
  have h4_adj : ∀ a b : Fin 4, a ≠ b → b ≠ finRotate 4 (finRotate 4 a) →
      b = finRotate 4 a ∨ a = finRotate 4 b := by decide
  have hown_edge (m : Fin 4) (hm : isOwnEdge m = true) :
      ∃ idx : Fin C.ownerCycle.count,
        ({u m, u (finRotate 4 m)} : Finset (Fin C.siteCount)) =
          {C.ownerCycle.owner idx, C.ownerCycle.owner (C.ownerCycle.next idx)} := by
    have ho := of_decide_eq_true hm
    obtain ⟨a, ha⟩ := (C.ownerCycle_exact (u m)).mp ho.1
    obtain ⟨b, hb⟩ := (C.ownerCycle_exact (u (finRotate 4 m))).mp ho.2
    have hadj : VoronoiAdjacent C.centers (u m) (u (finRotate 4 m)) :=
      C.face_adjacency (f m) (by rw [hf_val m]; simp) (by rw [hf_val m]; simp)
        (fun he => hne_rot m (hunq he))
    have hpath : ∃ p : (siteGraph C.centers).Walk (C.ownerCycle.owner a) (C.ownerCycle.owner b),
        p.length ≤ 1 := by
      rw [ha, hb]
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, le_rfl⟩
    obtain ⟨p, hp⟩ := hpath
    have hspan := C.owner_one_edge_span p hp
    have hle1 : Classification.ShortPaths.cyclicSpan a b ≤ 1 := by omega
    have hne : a ≠ b := fun he => by
      have h1 : u m = u (finRotate 4 m) := by rw [← ha, ← hb, he]
      exact hne_rot m (hunq h1)
    have hstep : b = C.ownerCycle.next a ∨ a = C.ownerCycle.next b := by
      have hcy : ∀ (N : ℕ) (x y' : Fin N), N = 14 → x ≠ y' →
          Classification.ShortPaths.cyclicSpan x y' ≤ 1 →
          y'.val = (x.val + 1) % N ∨ x.val = (y'.val + 1) % N := by
        rintro _ x y' rfl
        revert x y'
        decide
      rcases hcy C.ownerCycle.count a b hcount hne hle1 with h1 | h1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h1)
    rcases hstep with hnext | hprev
    · refine ⟨a, ?_⟩
      rw [← hnext, ha, hb]
    · refine ⟨b, ?_⟩
      rw [← hprev, ha, hb, Finset.pair_comm]
  choose ownIdx hownIdx using fun m : {m : Fin 4 // isOwnEdge m = true} => hown_edge m.1 m.2
  have hownIdx_inj : Function.Injective ownIdx := by
    intro m₁ m₂ heq
    have h1 : ({u m₁.1, u (finRotate 4 m₁.1)} : Finset (Fin C.siteCount)) =
        {u m₂.1, u (finRotate 4 m₂.1)} := by
      have e1 := hownIdx m₁
      have e2 := hownIdx m₂
      rw [heq] at e1
      exact e1.trans e2.symm
    have hmem1 : u m₁.1 ∈ ({u m₂.1, u (finRotate 4 m₂.1)} : Finset (Fin C.siteCount)) := by rw [← h1]; simp
    have hmem2 : u (finRotate 4 m₁.1) ∈ ({u m₂.1, u (finRotate 4 m₂.1)} : Finset (Fin C.siteCount)) := by rw [← h1]; simp
    apply Subtype.ext
    rcases Finset.mem_insert.mp hmem1 with ha | ha <;> rcases Finset.mem_insert.mp hmem2 with hb | hb
    · exact False.elim (hne_rot m₁.1 ((hunq ha).trans (hunq hb).symm))
    · exact hunq ha
    · exact False.elim (hne_rot2 m₁.1 m₂.1 (hunq (Finset.mem_singleton.mp ha)) (hunq hb))
    · exact False.elim (hne_rot3 m₁.1 m₂.1 (hunq (Finset.mem_singleton.mp ha)) (hunq (Finset.mem_singleton.mp hb)))
  have hnon_outer (m : Fin 4) (hm : isOwnEdge m = false) :
      ∃ g : C.Face, g ≠ f m ∧ u m ∈ g.val ∧ u (finRotate 4 m) ∈ g.val := by
    have hnot : ¬(u m ∈ C.owners ∧ u (finRotate 4 m) ∈ C.owners) := by
      simpa [isOwnEdge] using hm
    have hne : u m ≠ u (finRotate 4 m) := fun he => hne_rot m (hunq he)
    by_cases h1 : u m ∈ C.owners
    · have h2 : u (finRotate 4 m) ∉ C.owners := fun h => hnot ⟨h1, h⟩
      have hnb : u (finRotate 4 m) ∉ unitBoundaryCells C.centers := fun hb =>
        h2 ((C.ownerCycle_exact _).mpr ((C.ownerCycle.owner_range _).mp hb))
      obtain ⟨g, hgf, hg1, hg2⟩ := interior_edge_second_face hnorm hnb (f m)
        (by rw [hf_val m]; simp) (by rw [hf_val m]; simp) hne.symm
      exact ⟨g, hgf, hg2, hg1⟩
    · have hnb : u m ∉ unitBoundaryCells C.centers := fun hb =>
        h1 ((C.ownerCycle_exact _).mpr ((C.ownerCycle.owner_range _).mp hb))
      exact interior_edge_second_face hnorm hnb (f m)
        (by rw [hf_val m]; simp) (by rw [hf_val m]; simp) hne
  choose outFace houtFace using fun m : {m : Fin 4 // isOwnEdge m = false} => hnon_outer m.1 m.2
  have hout_no_y (m : {m : Fin 4 // isOwnEdge m = false}) : y ∉ (outFace m).val := by
    intro hy_mem
    have hfsub : (f m.1).val ⊆ (outFace m).val := by
      intro z hz
      rw [hf_val m.1] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy_mem
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (houtFace m).2.1
        · rw [Finset.mem_singleton.mp hz]; exact (houtFace m).2.2
    have heq := Finset.eq_of_subset_of_card_le hfsub (by rw [voronoiFace_card (f m.1), voronoiFace_card (outFace m)])
    exact (houtFace m).1 (Subtype.ext heq.symm)
  have hout_inj : Function.Injective outFace := by
    intro m₁ m₂ heq
    by_contra hne
    have hmne : m₁.1 ≠ m₂.1 := fun h => hne (Subtype.ext h)
    have h4ne : m₂.1 ≠ finRotate 4 (finRotate 4 m₁.1) := by
      intro hrot
      have hsub : {u m₁.1, u (finRotate 4 m₁.1), u m₂.1, u (finRotate 4 m₂.1)} ⊆ (outFace m₁).val := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (houtFace m₁).2.1
        · exact (houtFace m₁).2.2
        · rw [heq]; exact (houtFace m₂).2.1
        · rw [heq]; exact (houtFace m₂).2.2
      have hcard4 : ({u m₁.1, u (finRotate 4 m₁.1), u m₂.1, u (finRotate 4 m₂.1)} : Finset (Fin C.siteCount)).card = 4 := by
        rw [hrot]
        have h1 : u m₁.1 ≠ u (finRotate 4 m₁.1) := fun h => hne_rot _ (hunq h)
        have h2 : u m₁.1 ≠ u (finRotate 4 (finRotate 4 m₁.1)) := fun h => hne_rot4 _ (hunq h)
        have h3 : u m₁.1 ≠ u (finRotate 4 (finRotate 4 (finRotate 4 m₁.1))) := fun h => hne_rot5 _ (hunq h)
        have h4 : u (finRotate 4 m₁.1) ≠ u (finRotate 4 (finRotate 4 m₁.1)) := fun h => hne_rot6 _ (hunq h)
        have h5 : u (finRotate 4 m₁.1) ≠ u (finRotate 4 (finRotate 4 (finRotate 4 m₁.1))) := fun h => hne_rot7 _ (hunq h)
        have h6 : u (finRotate 4 (finRotate 4 m₁.1)) ≠ u (finRotate 4 (finRotate 4 (finRotate 4 m₁.1))) :=
          fun h => hne_rot8 _ (hunq h)
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, or_self, not_false_eq_true]),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, h4, h5, or_self, not_false_eq_true]),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, h6, not_false_eq_true]),
          Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard4, voronoiFace_card (outFace m₁)] at hle
      omega
    have hadj_pair : m₂.1 = finRotate 4 m₁.1 ∨ m₁.1 = finRotate 4 m₂.1 :=
      h4_adj m₁.1 m₂.1 hmne h4ne
    have hfour (a b d : Fin 4)
        (h_adj : VoronoiAdjacent C.centers (u a) (u d))
        (hab_adj : VoronoiAdjacent C.centers (u a) (u b))
        (hbd_adj : VoronoiAdjacent C.centers (u b) (u d)) : False := by
      have ha_y : VoronoiAdjacent C.prepared.center y (u a) := ⟨(v a).property.1, (v a).property.2⟩
      have hb_y : VoronoiAdjacent C.prepared.center y (u b) := ⟨(v b).property.1, (v b).property.2⟩
      have hd_y : VoronoiAdjacent C.prepared.center y (u d) := ⟨(v d).property.1, (v d).property.2⟩
      dsimp only [Classification.ActualCompetitor.centers] at hab_adj h_adj hbd_adj
      exact not_four_adjacent hnorm hpriv ha_y hb_y hd_y hab_adj h_adj hbd_adj
    rcases hadj_pair with hrot | hrot
    · have hu02 : VoronoiAdjacent C.centers (u m₁.1) (u (finRotate 4 (finRotate 4 m₁.1))) := by
        refine C.face_adjacency (outFace m₁) (houtFace m₁).2.1 ?_ (fun he => hne_rot4 m₁.1 (hunq he))
        rw [heq, ← hrot]; exact (houtFace m₂).2.2
      exact hfour m₁.1 (finRotate 4 m₁.1) (finRotate 4 (finRotate 4 m₁.1))
        hu02
        (C.face_adjacency (f m₁.1) (by rw [hf_val]; simp) (by rw [hf_val]; simp)
          (fun he => hne_rot m₁.1 (hunq he)))
        (C.face_adjacency (f (finRotate 4 m₁.1)) (by rw [hf_val]; simp) (by rw [hf_val]; simp)
          (fun he => hne_rot6 m₁.1 (hunq he)))
    · have hu02 : VoronoiAdjacent C.centers (u m₂.1) (u (finRotate 4 (finRotate 4 m₂.1))) := by
        refine C.face_adjacency (outFace m₂) (houtFace m₂).2.1 ?_ (fun he => hne_rot4 m₂.1 (hunq he))
        rw [← heq, ← hrot]; exact (houtFace m₁).2.2
      exact hfour m₂.1 (finRotate 4 m₂.1) (finRotate 4 (finRotate 4 m₂.1))
        hu02
        (C.face_adjacency (f m₂.1) (by rw [hf_val]; simp) (by rw [hf_val]; simp)
          (fun he => hne_rot m₂.1 (hunq he)))
        (C.face_adjacency (f (finRotate 4 m₂.1)) (by rw [hf_val]; simp) (by rw [hf_val]; simp)
          (fun he => hne_rot6 m₂.1 (hunq he)))
  let S_own : Finset {m : Fin 4 // isOwnEdge m = true} := Finset.univ
  let S_non : Finset {m : Fin 4 // isOwnEdge m = false} := Finset.univ
  let b : ℕ := S_own.card
  have hb_add : b + S_non.card = 4 := by
    have hsplit := Finset.card_filter_add_card_filter_not (fun m : Fin 4 => isOwnEdge m = true)
      (s := Finset.univ)
    have h1 : b = (Finset.univ.filter (fun m : Fin 4 => isOwnEdge m = true)).card := by
      change (Finset.univ : Finset {m : Fin 4 // isOwnEdge m = true}).card = _
      rw [Finset.card_univ, Fintype.card_subtype]
    have h2 : S_non.card = (Finset.univ.filter (fun m : Fin 4 => ¬(isOwnEdge m = true))).card := by
      have h2a : S_non.card = (Finset.univ.filter (fun m : Fin 4 => isOwnEdge m = false)).card := by
        change (Finset.univ : Finset {m : Fin 4 // isOwnEdge m = false}).card = _
        rw [Finset.card_univ, Fintype.card_subtype]
      rw [h2a]
      exact congrArg Finset.card (Finset.ext fun m => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true])
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  have hb_le4 : b ≤ 4 := by omega
  let F_in : Finset C.Face := Finset.univ.image f
  let F_out : Finset C.Face := S_non.image outFace
  let F_rem : Finset C.Face := Finset.univ \ (F_in ∪ F_out)
  have hdisj_in_out : Disjoint F_in F_out := by
    rw [Finset.disjoint_left]
    intro g hgin hgout
    obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp hgin
    obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp hgout
    exact hout_no_y m₂ (by rw [hm₂, ← hm₁, hf_val m₁]; simp)
  have hFin_card : F_in.card = 4 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hFout_card : F_out.card = 4 - b := by
    rw [Finset.card_image_of_injective _ hout_inj]; omega
  have hFrem_card : F_rem.card = 30 + b := by
    have hsub : F_in ∪ F_out ⊆ Finset.univ := Finset.subset_univ _
    have huc := Finset.card_union_of_disjoint hdisj_in_out
    have hrc := Finset.card_sdiff_of_subset hsub
    change F_rem.card = Finset.univ.card - (F_in ∪ F_out).card at hrc
    rw [Finset.card_univ, hF38, huc, hFin_card, hFout_card] at hrc
    omega
  have hIown_card : (S_own.image ownIdx).card = b :=
    Finset.card_image_of_injective _ hownIdx_inj
  have hstep := fun i => consecutive_owner_step C hB i
  let I_own := S_own.image ownIdx
  let I_rest := (Finset.univ : Finset (Fin C.ownerCycle.count)) \ I_own
  have hIrest_card : I_rest.card = 14 - b := by
    have hrc := Finset.card_sdiff_of_subset (Finset.subset_univ I_own)
    have hfc : (Finset.univ : Finset (Fin C.ownerCycle.count)).card = 14 := by
      rw [Finset.card_univ, Fintype.card_fin, hcount]
    have hic : I_own.card = b := hIown_card
    change I_rest.card = (Finset.univ : Finset (Fin C.ownerCycle.count)).card - I_own.card at hrc
    omega
  have hlow_sum :
      2 * Real.pi * slopeR + ((14 - b : ℕ) : ℝ) * interceptHR + (b : ℝ) * interceptGR ≤
        Q ^ 2 * ∑ F : C.Face, Classification.Area14.faceArea C F -
          ∑ m : {m : Fin 4 // isOwnEdge m = true},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 := by
    have hδsum : (∑ i : Fin C.ownerCycle.count,
        DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i)))) = 2 * Real.pi := by
      have h1 := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C.ownerCycle hnorm C.radius_lt_half
      have h2 : ∀ i, DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) =
          2 * Real.pi * DiskCovering.Geometry.Basic.SignedAngle.turn (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) := by
        intro i
        dsimp [DiskCovering.Geometry.Basic.SignedAngle.turn]; rw [← (hstep i).2.1]
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        exact (mul_div_cancel₀ _ hpi).symm
      simp_rw [h2, ← Finset.mul_sum, h1, mul_one]
    have hpart_lhs :
        ∑ i ∈ I_rest, (slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) + interceptHR) +
          ∑ i ∈ I_own, (slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) + interceptGR) =
          2 * Real.pi * slopeR + ((14 - b : ℕ) : ℝ) * interceptHR + (b : ℝ) * interceptGR := by
      have hIrestR : (I_rest.card : ℝ) = ((14 - b : ℕ) : ℝ) := by exact_mod_cast hIrest_card
      have hIownR : (I_own.card : ℝ) = (b : ℝ) := by exact_mod_cast hIown_card
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hIrestR, hIownR]
      have hsplit : ∑ i ∈ I_rest, slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) +
          ∑ i ∈ I_own, slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) =
          ∑ i : Fin C.ownerCycle.count, slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) :=
        Finset.sum_sdiff (Finset.subset_univ I_own)
      simp_rw [← Finset.mul_sum] at hsplit
      rw [hδsum] at hsplit
      rw [Finset.mul_sum, Finset.mul_sum] at hsplit
      linarith only [hsplit]
    have hle_rest : ∑ i ∈ I_rest, (slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) + interceptHR) ≤
        ∑ i ∈ I_rest, Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) :=
      Finset.sum_le_sum (fun i _ => (hstep i).2.2.1)
    have hle_own : ∑ i ∈ I_own, (slopeR * DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerCycle.owner i))
          (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) + interceptGR) ≤
        ∑ i ∈ I_own, (Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) -
          Q ^ 2 * sqDist (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) / 4) :=
      Finset.sum_le_sum (fun i _ => (hstep i).2.2.2)
    have hsum_edge :
        ∑ i ∈ I_rest, Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) +
          ∑ i ∈ I_own, Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) =
          Q ^ 2 * ∑ F : C.Face, Classification.Area14.faceArea C F := by
      calc
        ∑ i ∈ I_rest, Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) +
            ∑ i ∈ I_own, Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i))
            = ∑ i : Fin C.ownerCycle.count,
                Q ^ 2 * Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) :=
              Finset.sum_sdiff (Finset.subset_univ I_own)
        _ = Q ^ 2 * ∑ i : Fin C.ownerCycle.count,
              Classification.Area14.edgeArea C (C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) := by
            rw [← Finset.mul_sum]
        _ = Q ^ 2 * ∑ F : C.Face, Classification.Area14.faceArea C F := by
            rw [Classification.Area14.sum_owner_area C]
    have hsum_z :
        ∑ i ∈ I_own, Q ^ 2 * sqDist (C.centers (C.ownerCycle.owner i))
            (C.centers (C.ownerCycle.owner (C.ownerCycle.next i))) / 4 =
          ∑ m : {m : Fin 4 // isOwnEdge m = true},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 := by
      dsimp [I_own]
      rw [Finset.sum_image (fun x _ y _ h => hownIdx_inj h)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hm := hownIdx m
      have hne1 : u m.1 ≠ u (finRotate 4 m.1) := fun he => hne_rot m.1 (hunq he)
      have hm_sub : C.ownerCycle.owner (ownIdx m) ∈ ({u m.1, u (finRotate 4 m.1)} : Finset _) := by
        rw [hm]; simp
      have hm_sub2 : C.ownerCycle.owner (C.ownerCycle.next (ownIdx m)) ∈ ({u m.1, u (finRotate 4 m.1)} : Finset _) := by
        rw [hm]; simp
      have hne2 : C.ownerCycle.owner (ownIdx m) ≠ C.ownerCycle.owner (C.ownerCycle.next (ownIdx m)) :=
        C.ownerCycle.neighbor_labels_ne (by omega) _
      rcases Finset.mem_insert.mp hm_sub with ha | ha <;> rcases Finset.mem_insert.mp hm_sub2 with hb | hb
      · exact False.elim (hne2 (ha.trans hb.symm))
      · rw [ha, Finset.mem_singleton.mp hb]
      · rw [Finset.mem_singleton.mp ha, hb, sqDist_symm]
      · exact False.elim (hne2 ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
    rw [Finset.sum_sub_distrib] at hle_own
    linarith only [hpart_lhs, hle_rest, hle_own, hsum_edge, hsum_z]
  have hup_sum :
      Q ^ 2 * ∑ F : C.Face, Classification.Area14.faceArea C F -
        ∑ m : {m : Fin 4 // isOwnEdge m = true},
          Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 ≤
        ((30 + b : ℕ) : ℝ) * Classification.Area14.faceCap + ((4 - b : ℕ) : ℝ) * cStarR := by
    have hsplit_F : ∑ F : C.Face, Q ^ 2 * Classification.Area14.faceArea C F =
        ∑ F ∈ F_in, Q ^ 2 * Classification.Area14.faceArea C F +
        ∑ F ∈ F_out, Q ^ 2 * Classification.Area14.faceArea C F +
        ∑ F ∈ F_rem, Q ^ 2 * Classification.Area14.faceArea C F := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ (F_in ∪ F_out))
        (f := fun F : C.Face => Q ^ 2 * Classification.Area14.faceArea C F)
      have h2 := Finset.sum_union hdisj_in_out (f := fun F : C.Face => Q ^ 2 * Classification.Area14.faceArea C F)
      linarith only [h1, h2]
    have hFin_eq : ∑ F ∈ F_in, Q ^ 2 * Classification.Area14.faceArea C F =
        Q ^ 2 * ∑ m : Fin 4, Classification.Area14.faceArea C (f m) := by
      dsimp [F_in]
      rw [Finset.sum_image (fun x _ y _ h => hf_inj h), Finset.mul_sum]
    have hFin_ub : Q ^ 2 * ∑ m : Fin 4, Classification.Area14.faceArea C (f m) ≤
        ∑ m : Fin 4, Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4 := by
      have hq := mul_le_mul_of_nonneg_left (quad_area_le_edges C y u hunq hyu f hf_val) (sq_nonneg Q)
      calc
        Q ^ 2 * ∑ m : Fin 4, Classification.Area14.faceArea C (f m)
            ≤ Q ^ 2 * ((∑ m : Fin 4, sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m)))) / 4) := hq
        _ = ∑ m : Fin 4, Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4 := by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    have hsplit_m :
        (∑ m : Fin 4, Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4) =
          (∑ m : {m : Fin 4 // isOwnEdge m = true},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4) +
          (∑ m : {m : Fin 4 // isOwnEdge m = false},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun m => isOwnEdge m = true)
        (f := fun m => Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4)
      have h1 : (Finset.univ.filter (fun m : Fin 4 => isOwnEdge m = true)).sum
          (fun m => Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4) =
          ∑ m : {m : Fin 4 // isOwnEdge m = true},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 :=
        Finset.sum_subtype (Finset.univ.filter (fun m : Fin 4 => isOwnEdge m = true))
          (fun m => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun m => Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4)
      have h2 : (Finset.univ.filter (fun m : Fin 4 => ¬(isOwnEdge m = true))).sum
          (fun m => Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4) =
          ∑ m : {m : Fin 4 // isOwnEdge m = false},
            Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 :=
        Finset.sum_subtype (Finset.univ.filter (fun m : Fin 4 => ¬(isOwnEdge m = true)))
          (fun m => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true])
          (fun m => Q ^ 2 * sqDist (C.centers (u m)) (C.centers (u (finRotate 4 m))) / 4)
      linarith only [h, h1, h2]
    have hFout_eq : ∑ F ∈ F_out, Q ^ 2 * Classification.Area14.faceArea C F =
        ∑ m : {m : Fin 4 // isOwnEdge m = false}, Q ^ 2 * Classification.Area14.faceArea C (outFace m) := by
      dsimp [F_out]
      rw [Finset.sum_image (fun x _ y _ h => hout_inj h)]
    have hcstar_sum :
        (∑ m : {m : Fin 4 // isOwnEdge m = false},
          Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4) +
        (∑ m : {m : Fin 4 // isOwnEdge m = false}, Q ^ 2 * Classification.Area14.faceArea C (outFace m)) ≤
          ((4 - b : ℕ) : ℝ) * cStarR := by
      rw [← Finset.sum_add_distrib]
      have hterm (m : {m : Fin 4 // isOwnEdge m = false}) :
          Q ^ 2 * sqDist (C.centers (u m.1)) (C.centers (u (finRotate 4 m.1))) / 4 +
            Q ^ 2 * Classification.Area14.faceArea C (outFace m) ≤ cStarR :=
        nonowner_edge_cstar_bound C hrpos (outFace m) (houtFace m).2.1 (houtFace m).2.2
          (fun he => hne_rot m.1 (hunq he))
      have hSnonR : (S_non.card : ℝ) = ((4 - b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : S_non.card = 4 - b)
      exact (Finset.sum_le_sum (fun m _ => hterm m)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hSnonR])
    have hFrem_ub : ∑ F ∈ F_rem, Q ^ 2 * Classification.Area14.faceArea C F ≤
        ((30 + b : ℕ) : ℝ) * Classification.Area14.faceCap := by
      have hface (F : C.Face) : Q ^ 2 * Classification.Area14.faceArea C F ≤ Classification.Area14.faceCap := by
        have h1 := mul_le_mul_of_nonneg_left (Classification.Area14.faceArea_le C F) (sq_nonneg Q)
        calc
          Q ^ 2 * Classification.Area14.faceArea C F ≤ Q ^ 2 * (Classification.Area14.faceCap * C.coveringRadius ^ 2) := h1
          _ = Classification.Area14.faceCap * (Q ^ 2 * C.coveringRadius ^ 2) := by ring
          _ = Classification.Area14.faceCap := by rw [hq2r2, mul_one]
      have hfr : (F_rem.card : ℝ) = ((30 + b : ℕ) : ℝ) := by exact_mod_cast hFrem_card
      calc
        ∑ F ∈ F_rem, Q ^ 2 * Classification.Area14.faceArea C F ≤ ∑ _F ∈ F_rem, Classification.Area14.faceCap :=
          Finset.sum_le_sum (fun F _ => hface F)
        _ = (F_rem.card : ℝ) * Classification.Area14.faceCap := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((30 + b : ℕ) : ℝ) * Classification.Area14.faceCap := by rw [hfr]
    rw [Finset.mul_sum]
    linarith only [hsplit_F, hFin_eq, hFin_ub, hsplit_m, hFout_eq, hcstar_sum, hFrem_ub]
  have hm := deg4_margin ⟨b, by omega⟩
  dsimp at hm
  linarith only [hm, hlow_sum, hup_sum]

end

end DiskCovering.N27.Lower.B14.OwnerArea.RealBounds
