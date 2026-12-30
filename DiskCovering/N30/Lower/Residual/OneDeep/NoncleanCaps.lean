module

public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine
public meta import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Convex.Deriv


@[expose] public section

/-!
Part 2 of `OneDeep.NoncleanExclusion`: general `d = 1` weighted open-chain realization,
extra mid/tail cap certs, Green's theorem, concrete `OCCap` builders, `OOOCapDecomposition`,
star-fan telescoping, `StarChordChain`, single-pocket (`c1_*`), and dual-ear (`a4`) caps.
Re-exported verbatim through `OneDeep.NoncleanExclusion`.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps

open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 S0 ResidualTarget rho_pos upperRadius_pos upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount site_decomposition face_count_euler mem_interiorSites_iff interior_degree_ge_four deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S fdivPos cdivPos)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (fdivPos_le_real real_le_cdivPos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (radialRho radialRho_eq_Q strictMonoOn_radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (starDeficit starDeficitLo starDeficitLo_sound a0Iv a0Iv_contains residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (q30Iv m30Iv alpha30Iv beta30Iv alpha30Iv_contains beta30Iv_contains q30Iv_contains m30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (Q0_eq_u30_frac Q0_pos Q0_gt_one alphaMax_Q0_eq scaledFootprintHalfAngle_mem scaled_voronoiAdjacent_sqDist_lt ownerStep chainPolarSpan chain_polar_span_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount attachedLeafSites attachedLeafCount pureShellSites deepShellSites singlePocketSites doublePocketEdges singlePocketCount doublePocketCount boundaryEdgeFace oooBoundaryEdges RegimeD1Nonclean one_deep_site_degree_ge_five)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (CellApplies)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (D1NoncleanRowKey d1NoncleanAll54 d1NoncleanOpenChain17)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (capFn face_deficit_div_rho_sq_lt_scaled scaledFaceArea_div_U_sq_le_capFn scaledNormRadius_eq_radialRho innerAreaDeficit two_mul_deep_star_deficit_le_innerAreaDeficit innerAreaDeficit_le_of_singleTangentRow outerDeficitSingleTangentRows raw_ear_sector_telescope quadCap_sector_telescope_and_bound)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (ooo_whitelist_all_B_of_cover cleanSingleEarLayout_of_cover quadCap_implies_b18_e1_zero deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover b18_e2_1_a_1_closed)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases (b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover b19_attachedLeafCount_eq_zero_of_cover b19_doublePocketCount_eq_zero_of_cover doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30 disjoint_attachedLeaf_doublePocket_excluded_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (ocK ocQLoK ocMLoK ocM2LoK ocAlphaLoK ocAlphaHiK ocBetaHiK ocA0LoK ocFastSinLo ocFastCosLo ocFastCosHi)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting (m30_b17_d1_kStar_ge_six_of_a0_c2_0_clean m30_b18_d1_kStar_ge_six_of_a0_c2_0_clean m30_b17_d1_kStar_ge_six_of_a0_c2_le_one_clean_of_noCut deepCoreRing_R_eq_siteDegree_of_d1 deepCoreRing_R_add_pureShell_card singlePocketCount_le_deepCoreRing_R)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (d1Nonclean_mem_all54_of_bounds)
open scoped BigOperators Classical
open DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine

/-! ## Section 2: General `d = 1` Weighted Open-Chain Realization on `D` -/

section Realization

/-- Scaled equilateral-face area deficit of a face `f: D.Face` normalized by `upperRadius²`. -/
noncomputable def faceDef (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) : ℝ :=
  A0 - scaledFaceArea D f / upperRadius ^ 2

lemma faceDef_pos (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (f : D.Face) :
    0 < faceDef D f :=
  sub_pos.mpr (DiskCovering.N30.Lower.Residual.Frontend.Realization.scaledFaceArea_div_U_sq_lt_A0 D hU f)

/-- Weighted boundary-edge net contribution at regime `(ln / ld, bh / ocK)`. -/
noncomputable def edgeNet (D : RadialStrictVoronoiCover 30 radius) (ln ld bh : Int) (k : Fin D.B) : ℝ :=
  (bh : ℝ) / ocK + scaledSectorArea D k / upperRadius ^ 2 -
    (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * scaledPolarGap D k

/-- Global telescoping upper bound: `∑ faceDef + ∑ edgeNet ≤ bgK D.B ln ld bh / ocK`. -/
lemma global_potential_le_bgK (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {ln ld bh : Int} (hld : 0 < ld) :
    (∑ f : D.Face, faceDef D f) + (∑ k : Fin D.B, edgeNet D ln ld bh k) ≤
      (bgK D.B ln ld bh : ℝ) / ocK := by
  have hB_le : D.B ≤ 58 := by
    have := (residual_graph_conservation D hT).1; omega
  have hF_eq : D.faces.card = 58 - D.B := by
    have he := face_count_euler D; omega
  have htel := lemma_B5_area_telescoping D
  have hturn := (lemma_B4_ccw_order D hT.1).2.2.2
  have hF_card : Fintype.card D.Face = 58 - D.B := by rw [Fintype.card_coe]; exact hF_eq
  have hsum_f : (∑ f : D.Face, faceDef D f) =
      ((58 - (D.B : Int) : Int) : ℝ) * A0 - (∑ f : D.Face, scaledFaceArea D f) / upperRadius ^ 2 := by
    unfold faceDef
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hF_card, nsmul_eq_mul, ← Finset.sum_div]
    have hB_cast : ((58 - D.B : ℕ) : ℝ) = ((58 - (D.B : Int) : Int) : ℝ) := by
      rw [Nat.cast_sub hB_le, Int.cast_sub]; norm_num
    rw [hB_cast]
  have hsum_e : (∑ k : Fin D.B, edgeNet D ln ld bh k) =
      (D.B : ℝ) * ((bh : ℝ) / ocK) + (∑ k : Fin D.B, scaledSectorArea D k) / upperRadius ^ 2 -
        (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * (2 * Real.pi) := by
    unfold edgeNet
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, hturn]
  rw [hsum_f, hsum_e, htel]
  have hbg := bgK_sound (B := D.B) (ln := ln) (ld := ld) (bh := bh) hB_le hld
  linarith only [hbg]

/-- Exact `k = 5` star deficit lower bound directly on `D` from `VoronoiStarArea.sum_affine`. -/
lemma star_deficit_lower_eq5 (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites)
    (hdeg : (neighbors D.center z).card = 5) :
    starDeficit 5 * D.rho ^ 2 ≤
      ∑ f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center z,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) := by
  let a : ℝ := 2 * Real.pi / 5
  have hcos_a : Real.cos a = (Real.sqrt 5 - 1) / 4 := by
    dsimp [a]
    have h1 : Real.cos (2 * Real.pi / 5) = Real.sin (Real.pi / 10) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have hs5 : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
      have h5 : Real.sin (5 * (Real.pi / 10)) = 1 := by
        rw [show 5 * (Real.pi / 10) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have h32 : Real.sin (2 * (Real.pi / 10)) = Real.cos (3 * (Real.pi / 10)) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      set s := Real.sin (Real.pi / 10)
      have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [Real.pi_pos])
      have hs_lt : s < 1 := by
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [Real.pi_pos]) le_rfl
          (show Real.pi / 10 < Real.pi / 2 by linarith only [Real.pi_pos])
        rwa [Real.sin_pi_div_two] at this
      have hc3 : Real.cos (3 * (Real.pi / 10)) = Real.cos (Real.pi / 10) * (1 - 4 * s ^ 2) := by
        rw [Real.cos_three_mul]
        have hcs : Real.cos (Real.pi / 10) ^ 2 = 1 - s ^ 2 := by
          linarith only [Real.sin_sq_add_cos_sq (Real.pi / 10)]
        linear_combination 4 * Real.cos (Real.pi / 10) * hcs
      have hc2 : Real.sin (2 * (Real.pi / 10)) = 2 * s * Real.cos (Real.pi / 10) := Real.sin_two_mul _
      have hc_pos : 0 < Real.cos (Real.pi / 10) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      have hquad : 4 * s ^ 2 + 2 * s - 1 = 0 := by
        rw [hc2, hc3] at h32; nlinarith only [h32, hc_pos]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith only [hquad, hs_pos, hsq5, Real.sqrt_nonneg 5]
    rw [h1, hs5]
  have hslope_eq : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a = -(1 / 2 : ℝ) := by
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.slope
    rw [hcos_a]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq5]
  have hcos_b : Real.cos (2 * a) = -(Real.sqrt 5 + 1) / 4 := by
    rw [Real.cos_two_mul, hcos_a]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq5]
  let p : ℝ := -(1 / 2 : ℝ)
  let b : ℝ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height a - p * a
  have hderiv (x : ℝ) : HasDerivAt (fun t => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height t - p * t)
      ((Real.cos x - Real.cos a) * (1 + 2 * (Real.cos x + Real.cos a))) x := by
    have h := ((Real.hasDerivAt_sin x).mul ((Real.hasDerivAt_cos x).const_add 1)).sub
      ((hasDerivAt_id x).const_mul p)
    have he : Real.cos x * (1 + Real.cos x) + Real.sin x * (-Real.sin x) - p * 1 =
        (Real.cos x - Real.cos a) * (1 + 2 * (Real.cos x + Real.cos a)) := by
      have hs := Real.sin_sq_add_cos_sq x
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      dsimp only [p]; rw [hcos_a]; nlinarith only [hs, hsq5]
    exact h.congr_deriv he
  have hfac_eq (x : ℝ) : 1 + 2 * (Real.cos x + Real.cos a) = 2 * (Real.cos x - Real.cos (2 * a)) := by
    rw [hcos_a, hcos_b]; ring
  have hsup : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height t ≤ b + p * t := by
    intro t ht
    set f : ℝ → ℝ := fun x => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height x - p * x
    have hf_cont : Continuous f := by
      dsimp only [f, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height]; fun_prop
    have ha_mem : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by dsimp [a]; positivity, by dsimp [a]; linarith only [Real.pi_pos]⟩
    have h2a_mem : 2 * a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by dsimp [a]; positivity, by dsimp [a]; linarith only [Real.pi_pos]⟩
    have hpeak : f t ≤ f a := by
      by_cases h1 : t ≤ a
      · have hmono : MonotoneOn f (Set.Icc 0 a) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf_cont.continuousOn
            (fun x _ => (hderiv x).hasDerivWithinAt) fun x hx => by
              have hx' := interior_subset hx
              rw [hfac_eq]
              have hc1 : Real.cos a ≤ Real.cos x := Real.antitoneOn_cos ⟨hx'.1, hx'.2.trans ha_mem.2⟩ ha_mem hx'.2
              have hc2 : Real.cos (2 * a) ≤ Real.cos x := Real.antitoneOn_cos ⟨hx'.1, hx'.2.trans ha_mem.2⟩ h2a_mem (by linarith only [hx'.2, ha_mem.1])
              exact mul_nonneg (by linarith only [hc1]) (by linarith only [hc2])
        exact hmono ⟨ht.1, h1⟩ ⟨ha_mem.1, le_rfl⟩ h1
      · by_cases h2 : t ≤ 2 * a
        · have hanti : AntitoneOn f (Set.Icc a (2 * a)) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hf_cont.continuousOn
              (fun x _ => (hderiv x).hasDerivWithinAt) fun x hx => by
                have hx' := interior_subset hx
                rw [hfac_eq]
                have hc1 : Real.cos x ≤ Real.cos a := Real.antitoneOn_cos ha_mem ⟨ha_mem.1.trans hx'.1, hx'.2.trans h2a_mem.2⟩ hx'.1
                have hc2 : Real.cos (2 * a) ≤ Real.cos x := Real.antitoneOn_cos ⟨ha_mem.1.trans hx'.1, hx'.2.trans h2a_mem.2⟩ h2a_mem hx'.2
                exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc1]) (by linarith only [hc2])
          exact hanti ⟨le_rfl, by linarith only [ha_mem.1]⟩ ⟨le_of_not_ge h1, h2⟩ (le_of_not_ge h1)
        · have hmono2 : MonotoneOn f (Set.Icc (2 * a) Real.pi) :=
            monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf_cont.continuousOn
              (fun x _ => (hderiv x).hasDerivWithinAt) fun x hx => by
                have hx' := interior_subset hx
                rw [hfac_eq]
                have hc1 : Real.cos x ≤ Real.cos a := Real.antitoneOn_cos ha_mem ⟨h2a_mem.1.trans hx'.1, hx'.2⟩ (by linarith only [hx'.1, ha_mem.1])
                have hc2 : Real.cos x ≤ Real.cos (2 * a) := Real.antitoneOn_cos h2a_mem ⟨h2a_mem.1.trans hx'.1, hx'.2⟩ hx'.1
                exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hc1]) (by linarith only [hc2])
          have hle_pi : f t ≤ f Real.pi := hmono2 ⟨le_of_not_ge h2, ht.2⟩ ⟨h2a_mem.2, le_rfl⟩ ht.2
          have hpi_le_a : f Real.pi ≤ f a := by
            have hfpi : f Real.pi = Real.pi / 2 := by
              dsimp only [f, p, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height]
              rw [Real.sin_pi]; ring
            have hsin_a : 95 / 100 ≤ Real.sin a := by
              have hs := Real.sin_sq_add_cos_sq a; rw [hcos_a] at hs
              have hsq5_hi : Real.sqrt 5 ≤ 22361 / 10000 := by
                rw [Real.sqrt_le_iff]; constructor <;> norm_num
              have hsin_nn : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha_mem.1 ha_mem.2
              nlinarith only [hs, hsq5_hi, hsin_nn, Real.sqrt_nonneg 5]
            have hsq5_lo : 2236 / 1000 ≤ Real.sqrt 5 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hha : 124 / 100 ≤ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height a := by
              unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.height
              rw [hcos_a]; nlinarith only [hsin_a, hsq5_lo]
            have hpi_hi : Real.pi ≤ 3142 / 1000 := by
              have := ncConsts_sound.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hnum : (ncPiHiK : ℝ) / ocK ≤ 3142 / 1000 := by norm_num [ncPiHiK, ocK]
              exact this.trans hnum
            have hpi_lo : 3141 / 1000 ≤ Real.pi := by
              have := ncConsts_sound.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hnum : (3141 / 1000 : ℝ) ≤ (ncPiLoK : ℝ) / ocK := by norm_num [ncPiLoK, ocK]
              exact hnum.trans this
            dsimp only [f, p, a] at hfpi hha ⊢
            linarith only [hfpi, hha, hpi_hi, hpi_lo]
          exact hle_pi.trans hpi_le_a
    dsimp only [f, b] at hpeak ⊢; linarith only [hpeak]
  have hbud : starDeficit 5 = (5 : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
    unfold starDeficit; dsimp only [b, a, p]; norm_num; ring
  have haff := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.sum_affine
    D.normalizedCover ((mem_interiorSites_iff D z).mp hz) p b hsup
  rw [hdeg] at haff
  rw [show (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A : ℝ) = A0 from rfl,
    Nat.cast_ofNat] at haff
  rw [hbud]
  exact haff

/-- For any deep site `v₀` with `5 ≤ siteDegree D v₀`, `starDeficitK k / ocK < ∑_{f ∈ star v₀} faceDef D f`. -/
lemma starDeficitK_lt_sum_faceDef (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D)
    (hk5 : 5 ≤ siteDegree D v₀) :
    (starDeficitK (siteDegree D v₀) : ℝ) / ocK <
      ∑ f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀, faceDef D f := by
  have hvI : v₀ ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have hlo_inc : starDeficit (siteDegree D v₀) * D.rho ^ 2 ≤
      ∑ f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center v₀,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) := by
    by_cases h5 : siteDegree D v₀ = 5
    · rw [h5]; exact star_deficit_lower_eq5 D hvI h5
    · exact DiskCovering.N30.Lower.Geometry.DeepGraphClassification.interior_star_deficit_lower D hvI (by omega) le_rfl
  have hsum_eq :
      (∑ f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center v₀,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)) / D.rho ^ 2 =
      ∑ f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) / D.rho ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun f _ => f.val) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩
    · intro f₁ _ f₂ _ h; exact Subtype.ext h
    · intro f hf; exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hne : (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀).Nonempty := by
    rw [← Finset.card_pos, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces_card_eq_degree_of_interior D hvI]
    omega
  have hlt : ∑ f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) / D.rho ^ 2 <
      ∑ f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀, faceDef D f :=
    Finset.sum_lt_sum_of_nonempty hne fun f _ => face_deficit_div_rho_sq_lt_scaled D hU f
  have hdiv : starDeficit (siteDegree D v₀) ≤
      (∑ f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center v₀,
        (A0 * D.rho ^ 2 - DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)) / D.rho ^ 2 :=
    (le_div_iff₀ hρ2).mpr hlo_inc
  exact (starDeficitK_le hk5).trans_lt (hdiv.trans_lt (hsum_eq.trans_lt hlt))

/-- Normalized polar-law-of-cosines identity for any two points `p, q: Point`. -/
lemma sqNorm_vsub_eq_polar {p q : Point} :
    sqNorm (vsub q p) = length p ^ 2 + length q ^ 2 -
      2 * length p * length q * Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) := by
  have hg := DiskCovering.Geometry.Basic.VectorAngle.gram p q
  rw [length_sq, length_sq]
  dsimp [sqNorm, vsub, dot] at hg ⊢; linarith only [hg]

/-- Scaled chord length squared divided by `4 U²` equals `(s_a² + s_b² - 2 s_a s_b cos θ)/4`. -/
lemma scaled_sqDist_div_four_U_sq (D : RadialStrictVoronoiCover 30 radius)
    (a b : Fin D.m) :
    sqDist (scaledCenter D a) (scaledCenter D b) / (4 * upperRadius ^ 2) =
      (scaledNormRadius D a ^ 2 + scaledNormRadius D b ^ 2 -
        2 * scaledNormRadius D a * scaledNormRadius D b *
          Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle (scaledCenter D a) (scaledCenter D b))) / 4 := by
  have hu : 0 < upperRadius := upperRadius_pos
  have heq : sqDist (scaledCenter D a) (scaledCenter D b) = sqNorm (vsub (scaledCenter D b) (scaledCenter D a)) := by
    dsimp [sqDist, sqNorm, vsub]; ring
  rw [heq, sqNorm_vsub_eq_polar]
  unfold scaledNormRadius
  field_simp [hu.ne']

/-- Exact angular cap `angle (c' a) (c' b) ≤ 2 arcsin(m / M0)` for any `m`-step Voronoi chain
between boundary owners `a, b` (when `m ≤ M0`). -/
lemma owner_angle_le_two_arcsin_of_dist (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {ka kb : Fin D.B} {m : ℕ}
    (hdist : length (vsub (scaledCenter D (D.boundary.owner kb)) (scaledCenter D (D.boundary.owner ka))) ≤
      2 * (m : ℝ) * upperRadius)
    (_hm_le : (m : ℝ) ≤ M0) :
    DiskCovering.Geometry.Basic.VectorAngle.angle
      (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) ≤
      2 * Real.arcsin ((m : ℝ) / M0) := by
  have hu := upperRadius_pos
  have hM_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  set sa := scaledNormRadius D (D.boundary.owner ka)
  set sb := scaledNormRadius D (D.boundary.owner kb)
  set θ := DiskCovering.Geometry.Basic.VectorAngle.angle
    (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb))
  have hba := (lemma_B1_radial_band D hU ka).1
  have hbb := (lemma_B1_radial_band D hU kb).1
  have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc
    (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb))
  have hsq : sa ^ 2 + sb ^ 2 - 2 * sa * sb * Real.cos θ ≤ 4 * (m : ℝ) ^ 2 := by
    have h1 := scaled_sqDist_div_four_U_sq D (D.boundary.owner ka) (D.boundary.owner kb)
    have h2 : sqDist (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) ≤
        (2 * (m : ℝ) * upperRadius) ^ 2 := by
      have heq : sqDist (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) =
          length (vsub (scaledCenter D (D.boundary.owner kb)) (scaledCenter D (D.boundary.owner ka))) ^ 2 := by
        rw [length_sq]; dsimp [sqDist, sqNorm, vsub]; ring
      rw [heq]; exact pow_le_pow_left₀ (length_nonneg _) hdist 2
    have h3 : sqDist (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) /
        (4 * upperRadius ^ 2) ≤ (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h2, show (2 * (m : ℝ) * upperRadius) ^ 2 = (m : ℝ) ^ 2 * (4 * upperRadius ^ 2) by ring]
    rw [h1] at h3; linarith only [h3]
  have hsin_sq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith only [this, Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_lb : 4 * M0 ^ 2 * Real.sin (θ / 2) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    have h1 : 2 * sa * sb * (1 - Real.cos θ) ≤ sa ^ 2 + sb ^ 2 - 2 * sa * sb * Real.cos θ := by
      linarith only [sq_nonneg (sa - sb)]
    have h2 : M0 ^ 2 ≤ sa * sb := by
      have := mul_le_mul hba.le hbb.le hM_pos.le (hM_pos.le.trans hba.le)
      linarith only [this, show M0 * M0 = M0 ^ 2 by ring]
    rw [hsin_sq] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin (θ / 2)))
    linarith only [h1, hsq, h3]
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθ.1]) (by linarith only [hθ.2, Real.pi_pos])
  have hsin_le : Real.sin (θ / 2) ≤ (m : ℝ) / M0 := by
    have h1 : Real.sin (θ / 2) ^ 2 ≤ ((m : ℝ) / M0) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hM_pos)]
      linarith only [hsin_lb]
    nlinarith only [h1, hsin_nn, div_nonneg (Nat.cast_nonneg m) hM_pos.le]
  have has := Real.arcsin_le_arcsin hsin_le
  rw [Real.arcsin_sin (by linarith only [hθ.1, Real.pi_pos]) (by linarith only [hθ.2])] at has
  linarith only [has]

/-- Triangle inequality upper bound on scaled length of an `m`-step Voronoi chain. -/
lemma scaled_chain_length_lt (D : RadialStrictVoronoiCover 30 radius)
    {a b : Fin D.m}
    (hstep : ∀ u v : Fin D.m, VoronoiAdjacent D.center u v →
      length (vsub (scaledCenter D v) (scaledCenter D u)) < 2 * upperRadius) :
    (VoronoiAdjacent D.center a b → length (vsub (scaledCenter D b) (scaledCenter D a)) ≤ 2 * (1 : ℝ) * upperRadius) ∧
    (∀ w, VoronoiAdjacent D.center a w → VoronoiAdjacent D.center w b →
      length (vsub (scaledCenter D b) (scaledCenter D a)) ≤ 2 * (2 : ℝ) * upperRadius) ∧
    (∀ w1 w2, VoronoiAdjacent D.center a w1 → VoronoiAdjacent D.center w1 w2 → VoronoiAdjacent D.center w2 b →
      length (vsub (scaledCenter D b) (scaledCenter D a)) ≤ 2 * (3 : ℝ) * upperRadius) := by
  have htri (u v w : Point) : length (vsub w u) ≤ length (vsub v u) + length (vsub w v) := by
    have h1 := DiskCovering.Geometry.Basic.VectorAngle.gram (vsub v u) (vsub w v)
    have hcos := Real.cos_le_one (DiskCovering.Geometry.Basic.VectorAngle.angle (vsub v u) (vsub w v))
    have hsq : length (vsub w u) ^ 2 ≤ (length (vsub v u) + length (vsub w v)) ^ 2 := by
      rw [length_sq, add_sq, length_sq, length_sq]
      have hvec : sqNorm (vsub w u) = sqNorm (vsub v u) + sqNorm (vsub w v) + 2 * dot (vsub v u) (vsub w v) := by
        dsimp [sqNorm, vsub, dot]; ring
      rw [hvec, h1]
      have := mul_le_mul_of_nonneg_left hcos (mul_nonneg (length_nonneg (vsub v u)) (length_nonneg (vsub w v)))
      linarith only [this]
    nlinarith only [hsq, length_nonneg (vsub w u), length_nonneg (vsub v u), length_nonneg (vsub w v)]
  refine ⟨fun h1 => by linarith only [hstep a b h1],
    fun w h1 h2 => by linarith only [htri (scaledCenter D a) (scaledCenter D w) (scaledCenter D b), hstep a w h1, hstep w b h2],
    fun w1 w2 h1 h2 h3 => by
      linarith only [htri (scaledCenter D a) (scaledCenter D w1) (scaledCenter D b),
        htri (scaledCenter D w1) (scaledCenter D w2) (scaledCenter D b),
        hstep a w1 h1, hstep w1 w2 h2, hstep w2 b h3]⟩

lemma scaled_voronoiAdjacent_length_lt' (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {a b : Fin D.m} (hab : VoronoiAdjacent D.center a b) :
    length (vsub (scaledCenter D b) (scaledCenter D a)) < 2 * upperRadius := by
  have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hab
  have heq : length (vsub (scaledCenter D b) (scaledCenter D a)) ^ 2 = sqDist (scaledCenter D a) (scaledCenter D b) := by
    rw [length_sq]; dsimp [sqNorm, vsub, sqDist]; ring
  nlinarith only [hsq, heq, length_nonneg (vsub (scaledCenter D b) (scaledCenter D a)), upperRadius_pos]

/-- Generic ordinary-edge lower bound: `0 ≤ faceDef (boundaryEdgeFace k) + edgeNet k`
whenever `checkBTree` and `btreeSplitsLePi` pass for `(ln, ld, bh, T)`. -/
lemma ordinary_edge_nonneg_of_btree (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {ln ld bh : Int} {T : BTree}
    (hld : 0 < ld)
    (hchk : checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true)
    (hsp : btreeSplitsLePi T = true) (k : Fin D.B) :
    0 ≤ faceDef D (boundaryEdgeFace D k) + edgeNet D ln ld bh k := by
  have hu := upperRadius_pos
  have hK := ocK_posR; have hc := ncConsts_sound
  set k1 := D.boundary.next k
  set t1 := scaledFootprintHalfAngle D (D.boundary.owner k)
  set t2 := scaledFootprintHalfAngle D (D.boundary.owner k1)
  set d := scaledPolarGap D k
  set s1 := scaledNormRadius D (D.boundary.owner k)
  set s2 := scaledNormRadius D (D.boundary.owner k1)
  have ht1 := scaledFootprintHalfAngle_mem D hU k
  have ht2 := scaledFootprintHalfAngle_mem D hU k1
  rw [alphaMax_Q0_eq] at ht1 ht2
  have hB3 := lemma_B3_scaled D hU k
  have hs1 : s1 = radialRho upperRadius t1 := scaledNormRadius_eq_radialRho D hU k
  have hs2 : s2 = radialRho upperRadius t2 := scaledNormRadius_eq_radialRho D hU k1
  have hd0 : 0 ≤ d := (lemma_B4_ccw_order D hU).2.2.1 k |>.le
  have hd_hi : d ≤ (ncB2 : ℝ) / ocK := by
    dsimp [ncB2]; rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    linarith only [hB3.2, ht1.2, ht2.2, hc.2.2.2.2.2.2.2.2.1]
  have hd_pi : d ≤ Real.pi := by
    have h1 : (ncB2 : ℝ) / ocK ≤ (ncPiLoK : ℝ) / ocK :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr (by decide : ncB2 ≤ ncPiLoK)) hK.le
    exact hd_hi.trans (h1.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hne_lr : D.boundary.owner k ≠ D.boundary.owner k1 :=
    D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) k
  have hadj : VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner k1) :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D k) hne_lr
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k)
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k)
  have he2_lt1 : sqDist (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner k1)) /
      (4 * upperRadius ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; exact scaled_voronoiAdjacent_sqDist_lt D hU hadj
  have hang_eq : DiskCovering.Geometry.Basic.VectorAngle.angle
      (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner k1)) = d := by
    have hcr := (lemma_B4_ccw_order D hU).2.1 k
    change _ = DiskCovering.Geometry.Basic.SignedAngle.value
      (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner k1))
    unfold DiskCovering.Geometry.Basic.SignedAngle.value
    rw [ite_eq_left hcr.le]
  have he2_eq : (s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d) / 4 =
      sqDist (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner k1)) / (4 * upperRadius ^ 2) := by
    rw [← hang_eq]; exact (scaled_sqDist_div_four_U_sq D _ _).symm
  have he2_nn : 0 ≤ (s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d) / 4 := by
    rw [he2_eq]; exact div_nonneg (by dsimp [sqDist]; positivity) (by positivity)
  have hface_ub : scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 ≤
      fTri (Real.sqrt ((s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d) / 4)) := by
    have hcap := scaledFaceArea_div_U_sq_le_capFn D hU (boundaryEdgeFace D k) hne_lr
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k)
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k)
    have heq4 : 4 * Real.sqrt ((s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d) / 4) ^ 2 =
        sqDist (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner k1)) / upperRadius ^ 2 := by
      rw [Real.sq_sqrt he2_nn, he2_eq]; ring
    rw [← fTri_eq_capFn (Real.sqrt_nonneg _), heq4]; exact hcap
  have hsec_eq : scaledSectorArea D k / upperRadius ^ 2 = s1 * s2 * Real.sin d / 2 := by
    rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_normalized]; ring
  have hbt : (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - s1 * s2 * Real.sin d / 2 -
      (A0 - fTri (Real.sqrt ((s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d) / 4))) ≤ (bh : ℝ) / ocK := by
    have hpi_b2 : (ncB2 : ℝ) / ocK ≤ Real.pi :=
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (by decide : ncB2 ≤ ncPiLoK)) hK.le).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases le_total t2 t1 with h21 | h12
    · have hdm : t1 - t2 ≤ d := (le_abs_self _).trans hB3.1
      have hres := checkBTree_sound (lamN := ln) (lamD := ld) (bHiK := bh)
        (t1l := 0) (t1h := ocAlphaHiK) (t2l := 0) (t2h := ocAlphaHiK) (dl := 0) (dh := ncB2)
        hld (by decide) (by decide) (by decide) hpi_b2 hsp hchk
        (by simpa using ht1.1) (ht1.2.trans hc.2.2.2.2.2.2.2.2.1) ht1.2
        (by simpa using ht2.1) (ht2.2.trans hc.2.2.2.2.2.2.2.2.1) ht2.2
        h21 hdm hB3.2 (by simpa using hd0) hd_hi (by rw [← hs1, ← hs2, he2_eq]; exact he2_lt1.le)
      rw [← hs1, ← hs2] at hres; exact hres
    · have hdm : t2 - t1 ≤ d := (le_abs_self _).trans (by rw [abs_sub_comm]; exact hB3.1)
      have hres := checkBTree_sound (lamN := ln) (lamD := ld) (bHiK := bh)
        (t1l := 0) (t1h := ocAlphaHiK) (t2l := 0) (t2h := ocAlphaHiK) (dl := 0) (dh := ncB2)
        hld (by decide) (by decide) (by decide) hpi_b2 hsp hchk
        (by simpa using ht2.1) (ht2.2.trans hc.2.2.2.2.2.2.2.2.1) ht2.2
        (by simpa using ht1.1) (ht1.2.trans hc.2.2.2.2.2.2.2.2.1) ht1.2
        h12 hdm (by linarith only [hB3.2]) (by simpa using hd0) hd_hi
        (by rw [← hs1, ← hs2, show s2 ^ 2 + s1 ^ 2 - 2 * s2 * s1 * Real.cos d = s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d by ring, he2_eq]; exact he2_lt1.le)
      rw [← hs1, ← hs2] at hres
      have hsym1 : s2 * s1 * Real.sin d / 2 = s1 * s2 * Real.sin d / 2 := by ring
      have hsym2 : s2 ^ 2 + s1 ^ 2 - 2 * s2 * s1 * Real.cos d = s1 ^ 2 + s2 ^ 2 - 2 * s1 * s2 * Real.cos d := by ring
      rw [hsym1, hsym2] at hres; exact hres
  unfold faceDef edgeNet
  linarith only [hface_ub, hsec_eq, hbt]

/-- Signed polygon area of a displacement chain `[v₀, v₁...]` matching `checkChainXLo_sound`. -/
noncomputable def polyAreaV : List Point → ℝ
  | [] => 0
  | v0 :: vrest =>
    (vrest.foldl (fun (acc : ℝ × Point) v =>
      (acc.1 + cross acc.2 v / 2, (acc.2.1 + v.1, acc.2.2 + v.2))) (0, v0)).1

lemma chain_cross_sum_m1 (u0 u1 : Point) :
    cross u0 u1 / 2 = cross u0 u1 / 2 + polyAreaV [vsub u1 u0] := by
  simp [polyAreaV]

lemma chain_cross_sum_m2 (u0 u1 u2 : Point) :
    cross u0 u1 / 2 + cross u1 u2 / 2 =
      cross u0 u2 / 2 + polyAreaV [vsub u1 u0, vsub u2 u1] := by
  dsimp [polyAreaV, cross, vsub]; ring

lemma chain_cross_sum_m3 (u0 u1 u2 u3 : Point) :
    cross u0 u1 / 2 + cross u1 u2 / 2 + cross u2 u3 / 2 =
      cross u0 u3 / 2 + polyAreaV [vsub u1 u0, vsub u2 u1, vsub u3 u2] := by
  dsimp [polyAreaV, cross, vsub]; ring

/-- Lookup soundness for `ocCapCerts_*` rows. -/
lemma capCostOf_eq_of_mem_nodup {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    {name : String} {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hfind : rows.find? (fun r => r.1 == name) = some row) :
    row ∈ rows ∧ capCostOf rows name = row.2.2.2.2.2.2.2.2.2.2.2.2.2 :=
  ⟨List.mem_of_find?_eq_some hfind, by simp [capCostOf, hfind]⟩

def checkCapRowMeta (row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int) : Bool :=
  let (_, h, m, s, dmK, dcapK, _, _, ho, xs, _, _, _, _) := row
  decide (1 ≤ m && m ≤ 3) && decide (2 ≤ h + m + 2 * s) &&
  decide (dcapK ≤ ncPiLoK - 1) &&
  decide (min (dmK + 2 * ocAlphaHiK) dcapK ≤ ncPiLoK - 1) &&
  decide (1 ≤ ho) &&
  xs.all (fun x => decide (0 ≤ x))

theorem checkCapRowsMeta_ok :
    (ocCapCerts_m4.all checkCapRowMeta && ocCapCerts_m1.all checkCapRowMeta &&
     ocCapCerts_p12.all checkCapRowMeta && ocCapCerts_p32.all checkCapRowMeta) = true := by
  decide +kernel

/-- Apply any certified `checkCapCertRow` (`m ∈ {1, 2, 3}`, `eta0 ∈ {0, 1}`, `ue ∈ {false, true}`)
to an actual scaled open chain `u_0..., u_m` with polar span `d ∈ [0, π)`. -/
lemma cap_row_algebra_bound {ln ld bh : Int}
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true)
    (hmeta : checkCapRowMeta row = true)
    (_hld : 0 < ld)
    {hAct : ℕ} (hh_ge : row.2.1 ≤ hAct)
    (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {F_act : ℕ} (hF_ge : hAct + row.2.2.1 + 2 * row.2.2.2.1 - 2 ≤ F_act)
    {t0 tm d : ℝ} (ht0 : 0 ≤ t0) (ht0a : t0 ≤ Real.arcsin upperRadius)
    (htm : 0 ≤ tm) (htma : tm ≤ Real.arcsin upperRadius)
    (hd0 : 0 ≤ d) (_hd_pi : d ≤ Real.pi)
    (hd_cap : d ≤ (row.2.2.2.2.2.1 : ℝ) / ocK)
    (hd_mode : (row.2.2.2.2.2.2.2.1 = false → d ≤ (row.2.2.2.2.1 : ℝ) / ocK + t0 + tm) ∧
      (row.2.2.2.2.2.2.2.1 = true → ∃ t2 d02 : ℝ,
        0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius t0 ^ 2 + radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        d ≤ d02 + t2 + tm + 2 * ((row.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius))
    {vs : List Point} (hvlen : vs.length = row.2.2.1)
    (hv_le : ∀ v ∈ vs, sqNorm v / 4 ≤ 1)
    (hv_sum : ∀ v0 vr, vs = v0 :: vr →
      sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
        (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4)
    {extra : ℝ}
    (hextra : (row.2.2.2.2.2.2.1 = 0 → 0 ≤ extra) ∧
      (row.2.2.2.2.2.2.1 = 1 → ∀ x0 : Int, row.2.2.2.2.2.2.2.2.2.1 = [x0] →
        ∀ v0, vs = [v0] → (x0 : ℝ) / ocK * (sqNorm v0 / 4) - extra ≤
          ((lookupUCertE x0).getD 0 : ℝ) / ocK)) :
    let s0 := radialRho upperRadius t0
    let sm := radialRho upperRadius tm
    (row.2.2.2.2.2.2.2.2.2.2.2.2.2 : ℝ) / ocK ≤
      (F_act : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) + extra -
        ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - s0 * sm * Real.sin d / 2 - polyAreaV vs) := by
  intro s0 sm
  rcases row with ⟨name, h, m, s, dmK, dcapK, eta0, ue, ho, xs, xlo, us, wh, cost⟩
  dsimp only at hh_ge hF_ge hd_cap hd_mode hvlen hextra ⊢
  have hu := upperRadius_pos
  have hK := ocK_posR; have hc := ncConsts_sound
  unfold checkCapCertRow at hrow
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  rcases hrow with ⟨⟨⟨⟨hlen_xs, hchain⟩, hUchk⟩, hWchk⟩, hcost⟩
  unfold checkCapRowMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨_hm_rng, hFP_ge2⟩, hdcap_pi⟩, hdmax_tight⟩, hOrd1⟩, hxs_nn⟩
  have hW_bd : (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - s0 * sm * Real.sin d / 2 -
      ((xlo : ℝ) / ocK) * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) ≤ (wh : ℝ) / ocK := by
    cases hue : ue
    · rw [hue] at hWchk
      exact checkWGen_sound hWchk hdmax_tight ht0 ht0a htm htma hd0 (hd_mode.1 hue) hd_cap
    · rw [hue] at hWchk
      obtain ⟨t2, d02, ht20, ht2a, hd020, hd02pi, hch02, hdub⟩ := hd_mode.2 hue
      exact checkWE1_sound hWchk (by exact_mod_cast hOrd1) hdcap_pi ht0 ht0a ht20 ht2a htm htma hd0 hd_cap hch02 hdub hd020 hd02pi
  have hpoly_bd : -polyAreaV vs ≤ (us : ℝ) / ocK + extra -
      ((xlo : ℝ) / ocK) * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) := by
    obtain ⟨y, hy_ge, hy_ineq⟩ := checkChainXLo_sound hxs_nn hchain
    cases vs with
    | nil =>
      cases xs with
      | nil => simp [checkChainXLo] at hchain
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hvlen hlen_xs; omega
    | cons v0 vr =>
      have hlen_eq : vr.length + 1 = xs.length := by
        simp only [List.length_cons] at hvlen; omega
      have hneg := hy_ineq (-1) v0 vr (Or.inr rfl) hlen_eq
      simp only [neg_one_mul] at hneg
      have hvs_eq : polyAreaV (v0 :: vr) =
          (vr.foldl (fun (acc : ℝ × Point) v =>
            (acc.1 + cross acc.2 v / 2, (acc.2.1 + v.1, acc.2.2 + v.2))) (0, v0)).1 := rfl
      have hsum_eq := hv_sum v0 vr rfl
      have hy_term : ((xlo : ℝ) / ocK) * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) ≤
          y * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) := by
        have he2_nn : 0 ≤ sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 := by
          dsimp [sqNorm]; positivity
        rw [hsum_eq] at he2_nn
        exact mul_le_mul_of_nonneg_right hy_ge he2_nn
      rw [← hvs_eq, hsum_eq] at hneg
      have hzw_ub : ∀ (xl : List Int) (vl : List Point), xl.length = vl.length →
          (∀ x ∈ xl, 0 ≤ x) → (∀ v ∈ vl, sqNorm v / 4 ≤ 1) →
          (List.zipWith (fun x v => ((x : ℝ) / ocK) * (sqNorm v / 4)) xl vl).sum ≤
            ((xl.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) := by
        intro xl; induction xl with
        | nil => intro vl _ _ _; simp
        | cons x xrest ih =>
          intro vl hlen' hx0 hv1
          cases vl with
          | nil => simp at hlen'
          | cons v vrest =>
            have h1 : ((x : ℝ) / ocK) * (sqNorm v / 4) ≤ ((max 0 x + 1 : Int) : ℝ) / ocK := by
              have hxn : 0 ≤ (x : ℝ) / ocK := div_nonneg (Int.cast_nonneg (hx0 x List.mem_cons_self)) hK.le
              have hm1 := mul_le_of_le_one_right hxn (hv1 v List.mem_cons_self)
              have hm2 : (x : ℝ) / ocK ≤ ((max 0 x + 1 : Int) : ℝ) / ocK :=
                div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hK.le
              exact hm1.trans hm2
            have h2 := ih vrest (by simpa using hlen')
              (fun z hz => hx0 z (List.mem_cons_of_mem _ hz))
              (fun w hw => hv1 w (List.mem_cons_of_mem _ hw))
            change ((x : ℝ) / ocK) * (sqNorm v / 4) +
                (List.zipWith (fun x v => ((x : ℝ) / ocK) * (sqNorm v / 4)) xrest vrest).sum ≤
              (((max 0 x + 1) + (xrest.map (fun x => max 0 x + 1)).sum : Int) : ℝ) / ocK
            rw [Int.cast_add, add_div]
            exact add_le_add h1 h2
      rcases eta0 with _ | _ | eta'
      · have hex0 : 0 ≤ extra := hextra.1 rfl
        have hus_le : ((xs.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) ≤ (us : ℝ) / ocK :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (by simpa using hUchk)) hK.le
        have hzw := hzw_ub xs (v0 :: vr) (by simp only [List.length_cons]; omega) hxs_nn hv_le
        have hbind_eq : ∀ xl : List Int, (do let a ← xl; pure (a : ℝ)) = xl.map (fun a : Int => (a : ℝ)) := by
          intro xl; induction xl with
          | nil => rfl
          | cons a t ih => change (a : ℝ) :: (do let b ← t; pure (b : ℝ)) = (a : ℝ) :: t.map (fun a : Int => (a : ℝ)); rw [ih]
        rw [hbind_eq, List.zipWith_map_left] at hneg hzw
        linarith only [hneg, hy_term, hzw, hus_le, hex0]
      · cases xs with
        | nil => simp at hUchk
        | cons x0 xr =>
          cases xr with
          | cons _ _ => simp at hUchk
          | nil =>
            cases hu : lookupUCertE x0 with
            | none => simp [hu] at hUchk
            | some u0 =>
              simp only [hu, decide_eq_true_eq] at hUchk
              have hvr_nil : vr = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_singleton] at hlen_eq; omega)
              subst hvr_nil
              have hu_le : (u0 : ℝ) / ocK ≤ (us : ℝ) / ocK :=
                div_le_div_of_nonneg_right (Int.cast_le.mpr hUchk) hK.le
              have he0_bd := hextra.2 rfl x0 rfl v0 rfl
              rw [hu, Option.getD_some] at he0_bd
              have hpa0 : polyAreaV [v0] = 0 := rfl
              have he_eq : sqNorm v0 / 4 = (s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4 := by
                simpa using hv_sum v0 [] rfl
              change -0 ≤ (List.zipWith (fun x v => x / (ocK : ℝ) * (sqNorm v / 4)) [((x0 : ℝ))] [v0]).sum -
                  y * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) at hneg
              simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero, he_eq] at hneg
              rw [hpa0]; rw [he_eq] at he0_bd
              linarith only [hneg, hy_term, he0_bd, hu_le]
      · cases hUchk
  have hcost_r : (cost : ℝ) / ocK ≤ ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) -
      (us : ℝ) / ocK - (wh : ℝ) / ocK := by
    have hc1 := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hcost) hK.le
    have hFP_nn : (0 : ℝ) ≤ ((h + m + 2 * s - 2 : Int) : ℝ) := Int.cast_nonneg (by omega)
    have hA0 := mul_le_mul_of_nonneg_left hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hFP_nn
    push_cast at hA0 hc1 ⊢
    rw [sub_div, sub_div, add_div, mul_div_assoc, mul_div_assoc] at hc1
    linarith only [hc1, hA0]
  have hF_pad : ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) ≤
      (F_act : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) := by
    have hdh : (0 : ℝ) ≤ (hAct : ℝ) - (h : ℝ) := by
      have : (h : ℝ) ≤ (hAct : ℝ) := by exact_mod_cast hh_ge
      linarith
    have hdf : ((hAct : ℝ) - (h : ℝ)) * A0 ≤ ((F_act : ℝ) - ((h + m + 2 * s - 2 : Int) : ℝ)) * A0 := by
      apply mul_le_mul_of_nonneg_right _ A0_pos.le
      have h1 : ((hAct + m + 2 * s - 2 : ℕ) : ℝ) ≤ (F_act : ℝ) := by exact_mod_cast hF_ge
      have h2 : ((h + m + 2 * s - 2 : Int) : ℝ) + ((hAct : ℝ) - (h : ℝ)) = ((hAct + m + 2 * s - 2 : ℕ) : ℝ) := by
        have hm2 : 2 ≤ hAct + m + 2 * s := by omega
        rw [Nat.cast_sub hm2]; push_cast; ring
      linarith only [h1, h2]
    have hpad := mul_nonneg hdh hAbh_nn
    linarith only [hdf, hpad]
  linarith only [hcost_r, hF_pad, hW_bd, hpoly_bd]


/-! ### Section 2.3: Extra Mid/Tail Cap Certs, Green's Theorem, Half-Plane Span & Unconditional `c1_exc ≤ k*` -/

def ocCapMidCerts_m4 : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int) := [
  ("c1_e2_5_mid", 5, 2, 0, 1004778, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 5809005, 7486183),
  ("c1_e2_6_any", 6, 2, 0, 1183162, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 5889171, 11265055),
  ("c2_e1_4_mid", 4, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 11270978, 4660361),
  ("c2_e1_5_mid", 5, 3, 2, 1444390, 1981770, 0, false, 1, [4000000, 4000000, 4000000], 1106382, 12000003, 9305884, 4484493),
  ("c2_e2_5_mid", 5, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 11270978, 8519399),
  ("c2_e2_6_mid", 6, 3, 2, 1444390, 1981770, 0, false, 1, [4000000, 4000000, 4000000], 1106382, 12000003, 9305884, 8343531),
  ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [5000000, 5000000, 5000000], 1486486, 15000003, 9498413, 9010040),
]
def ocCapMidCerts_m1 : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int) := [
  ("c1_e2_5_mid", 5, 2, 0, 1004778, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 2925048, 4420140),
  ("c1_e2_6_any", 6, 2, 0, 1183162, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 2925048, 7089178),
  ("c2_e1_4_mid", 4, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 7222434, 3948905),
  ("c2_e1_5_mid", 5, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 7375406, 3464971),
  ("c2_e2_5_mid", 5, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 7222434, 6617943),
  ("c2_e2_6_mid", 6, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 7375406, 6134009),
  ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [5000000, 5000000, 5000000], 1486486, 15000003, 3553103, 6625350),
]
def ocCapMidCerts_p12 : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int) := [
  ("c1_e2_5_mid", 5, 2, 0, 1004778, 1183162, 0, false, 1, [2500000, 2500000], 1050000, 5000002, 2050903, 3444285),
  ("c1_e2_6_any", 6, 2, 0, 1183162, 1183162, 0, false, 1, [2500000, 2500000], 1050000, 5000002, 2050903, 5543323),
  ("c2_e1_4_mid", 4, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 5243449, 3647890),
  ("c2_e1_5_mid", 5, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 4867011, 3123366),
  ("c2_e2_5_mid", 5, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 5243449, 5746928),
  ("c2_e2_6_mid", 6, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 4867011, 5222404),
  ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [5000000, 5000000, 5000000], 1486486, 15000003, 1996924, 4191529),
]
def ocCapMidCerts_p32 : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int) := [
  ("c1_e2_5_mid", 5, 2, 0, 1004778, 1183162, 0, false, 1, [2000000, 2000000], 750000, 4000002, 1595258, 3049930),
  ("c1_e2_6_any", 6, 2, 0, 1183162, 1183162, 0, false, 1, [2500000, 2500000], 1050000, 5000002, 1267679, 4106547),
  ("c2_e1_4_mid", 4, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 3953917, 3457422),
  ("c2_e1_5_mid", 5, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 3222621, 2917756),
  ("c2_e2_5_mid", 5, 3, 2, 1004778, 1981770, 0, false, 1, [2000000, 2000000, 2000000], 181818, 6000003, 3953917, 5186460),
  ("c2_e2_6_mid", 6, 3, 2, 1444390, 1981770, 0, false, 1, [3000000, 3000000, 3000000], 692307, 9000003, 3222621, 4646794),
  ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [4000000, 4000000, 4000000], 1106382, 12000003, 2018999, 4579454),
]

theorem checkCapMidCerts_m4_ok : (ocCapMidCerts_m4.all (checkCapCertRow (-4) 1 2560000)) = true := by native_decide
theorem checkCapMidCerts_m1_ok : (ocCapMidCerts_m1.all (checkCapCertRow (-1) 1 1370000)) = true := by native_decide
theorem checkCapMidCerts_p12_ok : (ocCapMidCerts_p12.all (checkCapCertRow 1 2 800000)) = true := by native_decide
theorem checkCapMidCerts_p32_ok : (ocCapMidCerts_p32.all (checkCapCertRow 3 2 430000)) = true := by native_decide

theorem checkCapMidMeta_ok :
    (ocCapMidCerts_m4.all checkCapRowMeta && ocCapMidCerts_m1.all checkCapRowMeta &&
     ocCapMidCerts_p12.all checkCapRowMeta && ocCapMidCerts_p32.all checkCapRowMeta) = true := by
  decide +kernel

/-- Exact `cross` sum of the 3 positively oriented directed edges of a Delaunay face equals
twice its `scaledFaceArea`. -/
lemma scaledFaceArea_eq_sum_directedEdges (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) :
    scaledFaceArea D f =
      ∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
        cross (scaledCenter D e.1) (scaledCenter D e.2) / 2 := by
  change (∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
    cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
  rw [Finset.sum_div]

/-- Green's theorem on any finite face subset `S: Finset D.Face`. -/
lemma sum_faces_scaledFaceArea_eq_directedBoundary (D : RadialStrictVoronoiCover 30 radius)
    (_hU : D.rho < upperRadius) (S : Finset D.Face) :
    ∑ f ∈ S, scaledFaceArea D f =
      ∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2) / 2 := by
  calc ∑ f ∈ S, scaledFaceArea D f
      = ∑ f ∈ S, ∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
            cross (scaledCenter D e.1) (scaledCenter D e.2) / 2 :=
          Finset.sum_congr rfl fun f _ => scaledFaceArea_eq_sum_directedEdges D f
    _ = ∑ e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S,
          cross (scaledCenter D e.1) (scaledCenter D e.2) / 2 :=
        DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary S
          (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f))
          (fun e => cross (scaledCenter D e.1) (scaledCenter D e.2) / 2)
          (fun f _ g _ e hf hg =>
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
              D.normalizedCover f g e hf hg)
          (fun e _ => by dsimp [cross]; ring)

/-- Scaled sector area equals half the cross product of consecutive boundary owners. -/
lemma scaledSectorArea_eq_half_cross' (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    scaledSectorArea D k =
      cross (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) / 2 := by
  have hu := upperRadius_pos
  have h1 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_normalized D k
  have hcr : 0 < cross (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) :=
    (lemma_B4_ccw_order D hU).2.1 k
  have hlag : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 +
      dot (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 =
      length (scaledCenter D (D.boundary.owner k)) ^ 2 *
        length (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 := by
    rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
  have hang_eq : DiskCovering.Geometry.Basic.VectorAngle.angle
      (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) = scaledPolarGap D k := by
    change _ = DiskCovering.Geometry.Basic.SignedAngle.value _ _
    unfold DiskCovering.Geometry.Basic.SignedAngle.value
    rw [ite_eq_left hcr.le]
  have hdot := DiskCovering.Geometry.Basic.VectorAngle.gram
    (scaledCenter D (D.boundary.owner k))
    (scaledCenter D (D.boundary.owner (D.boundary.next k)))
  have hsin_sq : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 =
      (length (scaledCenter D (D.boundary.owner k)) *
        length (scaledCenter D (D.boundary.owner (D.boundary.next k))) *
        Real.sin (scaledPolarGap D k)) ^ 2 := by
    rw [← hang_eq, mul_pow, mul_pow, Real.sin_sq]
    have hd2 : dot (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 =
        length (scaledCenter D (D.boundary.owner k)) ^ 2 *
          length (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 *
          Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle
            (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k)))) ^ 2 := by rw [hdot]; ring
    linarith only [hlag, hd2]
  have hsin_nn : 0 ≤ Real.sin (scaledPolarGap D k) := by
    rw [← hang_eq]
    have ha := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc
      (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k)))
    exact Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  have hc_eq : cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) =
      length (scaledCenter D (D.boundary.owner k)) *
        length (scaledCenter D (D.boundary.owner (D.boundary.next k))) *
        Real.sin (scaledPolarGap D k) := by
    nlinarith only [hsin_sq, hcr, mul_nonneg (mul_nonneg (length_nonneg (scaledCenter D (D.boundary.owner k))) (length_nonneg (scaledCenter D (D.boundary.owner (D.boundary.next k))))) hsin_nn]
  rw [hc_eq]
  have : scaledSectorArea D k = (1 / 2) * (scaledNormRadius D (D.boundary.owner k) *
      scaledNormRadius D (D.boundary.owner (D.boundary.next k)) *
      Real.sin (scaledPolarGap D k)) * upperRadius ^ 2 := by
    have := (div_eq_iff (by positivity : upperRadius ^ 2 ≠ 0)).mp h1
    linarith only [this]
  rw [this]; unfold scaledNormRadius; field_simp [hu.ne']

lemma ownerStep_eq_bs {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (t : ℕ) (k : Fin D.B) :
    ownerStep D t k = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k t := by
  induction t with
  | zero => simp [ownerStep, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero]
  | succ m ih =>
    unfold ownerStep; rw [Function.iterate_succ_apply']
    change D.boundary.next (ownerStep D m k) = _
    rw [ih, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]

private lemma exists_bs_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k0 k : Fin D.B) :
    ∃ t < D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k0 t = k := by
  have hB : 0 < D.B := by have := k0.isLt; omega
  have hinj : Function.Injective (fun j : Fin D.B => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k0 j.val) :=
    fun a b hab => Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 a.isLt b.isLt).mp hab)
  have hsurj : Function.Surjective (fun j : Fin D.B => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k0 j.val) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨j, hj⟩ := hsurj k
  exact ⟨j.val, j.isLt, hj⟩

private lemma unit_cross_dot_sq {a b : Point} (ha : 0 < length a) (hb : 0 < length b) :
    (cross a b / (length a * length b)) ^ 2 + (dot a b / (length a * length b)) ^ 2 = 1 := by
  have hab : 0 < length a * length b := mul_pos ha hb
  have hsq : cross a b ^ 2 + dot a b ^ 2 = (length a * length b) ^ 2 := by
    rw [mul_pow, length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
  rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_pos hab 2).ne']

/-- Exact polar-span angle equality for any chain of `h ≥ 1` consecutive boundary edges
whose total polar span is `< π`. -/
lemma chain_polar_cross_and_angle (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k0 : Fin D.B) {h : ℕ}
    (hd_lt_pi : (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi) :
    let u0 := scaledCenter D (D.boundary.owner k0)
    let uh := scaledCenter D (D.boundary.owner (ownerStep D h k0))
    let d := ∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)
    DiskCovering.Geometry.Basic.VectorAngle.angle u0 uh = d ∧
    cross u0 uh / 2 / upperRadius ^ 2 =
      scaledNormRadius D (D.boundary.owner k0) *
      scaledNormRadius D (D.boundary.owner (ownerStep D h k0)) * Real.sin d / 2 ∧
    0 ≤ d ∧ d ≤ Real.pi := by
  intro u0 uh d
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hgap_pos (j : Fin D.B) : 0 < scaledPolarGap D j := (lemma_B4_ccw_order D hU).2.2.1 j
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun j _ => (hgap_pos _).le
  by_cases hh0 : h = 0
  · subst hh0
    have hd_eq : d = 0 := by simp [d]
    have hu_eq : uh = u0 := rfl
    have hlen : 0 < length u0 := by
      have hb := (lt_div_iff₀ upperRadius_pos).mp (lemma_B1_radial_band D hU k0).1
      have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
      nlinarith only [hb, hM, upperRadius_pos]
    have ha0 : DiskCovering.Geometry.Basic.VectorAngle.angle u0 u0 = 0 := by
      have hg := DiskCovering.Geometry.Basic.VectorAngle.gram u0 u0
      have hd_self : dot u0 u0 = length u0 ^ 2 := by rw [length_sq]; dsimp [dot, sqNorm]; ring
      rw [hd_self] at hg
      have hc1 : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle u0 u0) = 1 := by
        nlinarith only [hg, sq_pos_of_pos hlen]
      have hm := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc u0 u0
      by_contra hne
      have hlt : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle u0 u0) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hm (lt_of_le_of_ne hm.1 (Ne.symm hne))
      rw [Real.cos_zero] at hlt; linarith only [hc1, hlt]
    rw [hd_eq, Real.sin_zero]; refine ⟨ha0, ?_, le_rfl, Real.pi_pos.le⟩
    change cross u0 u0 / 2 / upperRadius ^ 2 = _; dsimp [cross]; ring
  · have h_le_B : h ≤ D.B := by
      by_contra hgt; push Not at hgt
      have hsub : (∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0)) ≤ d := by
        let S : Finset (Fin h) := Finset.univ.image (fun j : Fin D.B => (⟨j.val, by omega⟩ : Fin h))
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := S) (Finset.subset_univ _)
          (f := fun j : Fin h => scaledPolarGap D (ownerStep D j.val k0))
          (fun _ _ _ => (hgap_pos _).le)
        have himg : ∑ x ∈ S, scaledPolarGap D (ownerStep D x.val k0) =
            ∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0) := by
          dsimp only [S]
          exact Finset.sum_image (f := fun x : Fin h => scaledPolarGap D (ownerStep D x.val k0))
            (by intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab))
        rw [himg] at hle; exact hle
      have hfull : ∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0) = 2 * Real.pi := by
        have hbij : ∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val k0) =
            ∑ k : Fin D.B, scaledPolarGap D k := by
          refine Finset.sum_bij (fun j _ => ownerStep D j.val k0) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro a _ b _ hab
            rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
            exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 a.isLt b.isLt).mp hab)
          · intro k _
            obtain ⟨t, ht, htk⟩ := exists_bs_eq D k0 k
            exact ⟨⟨t, ht⟩, Finset.mem_univ _, by rw [ownerStep_eq_bs]; exact htk⟩
        rw [hbij]; exact (lemma_B4_ccw_order D hU).2.2.2
      linarith only [hsub, hfull, hd_lt_pi, Real.pi_pos]
    have hch := DiskCovering.N30.Lower.Residual.Frontend.Realization.chainPolarSpan_angle_identity D hU k0 (r := h) (by omega)
    have hang := hch.2.2.2.2
    have hspan_eq : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chainPolarSpan D h k0 = d := rfl
    rw [hspan_eq, min_eq_left (by linarith only [hd_lt_pi])] at hang
    refine ⟨hang, ?_, hd0, hd_lt_pi.le⟩
    rw [hch.2.2.2.1, hspan_eq]
    unfold scaledNormRadius; field_simp [upperRadius_pos.ne']

/-- Signed angle `∈ (-π/2, π/2)` from a nonzero reference vector `u` to `p` in the open half-plane
`0 < dot u p`, yielding `chainPolarSpan_lt_pi_of_halfplane` in ~15 lines. -/
private lemma halfplane_step_angle_eq {u p q : Point}
    (hu : 0 < length u) (hp : 0 < length p) (hq : 0 < length q)
    (hdp : 0 < dot u p) (hdq : 0 < dot u q) (hcr : 0 < cross p q) :
    Real.arcsin (cross u q / (length u * length q)) -
      Real.arcsin (cross u p / (length u * length p)) =
      DiskCovering.Geometry.Basic.VectorAngle.angle p q := by
  let sp := cross u p / (length u * length p)
  let cp := dot u p / (length u * length p)
  let sq := cross u q / (length u * length q)
  let cq := dot u q / (length u * length q)
  have hup : 0 < length u * length p := mul_pos hu hp
  have huq : 0 < length u * length q := mul_pos hu hq
  have hpq : 0 < length p * length q := mul_pos hp hq
  have hunit_p : sp ^ 2 + cp ^ 2 = 1 := unit_cross_dot_sq hu hp
  have hunit_q : sq ^ 2 + cq ^ 2 = 1 := unit_cross_dot_sq hu hq
  have hcp_pos : 0 < cp := div_pos hdp hup
  have hcq_pos : 0 < cq := div_pos hdq huq
  let ap := Real.arcsin sp
  let aq := Real.arcsin sq
  have hsp_b : -1 ≤ sp ∧ sp ≤ 1 := by constructor <;> nlinarith only [hunit_p, sq_nonneg cp]
  have hsq_b : -1 ≤ sq ∧ sq ≤ 1 := by constructor <;> nlinarith only [hunit_q, sq_nonneg cq]
  have hsap : Real.sin ap = sp := Real.sin_arcsin hsp_b.1 hsp_b.2
  have hsaq : Real.sin aq = sq := Real.sin_arcsin hsq_b.1 hsq_b.2
  have hcaq : Real.cos aq = cq := by
    have hnn : 0 ≤ Real.cos aq := Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin sq, Real.arcsin_le_pi_div_two sq⟩
    have hsq1 : Real.cos aq ^ 2 = cq ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq aq; rw [hsaq] at hsc; linarith only [hsc, hunit_q]
    nlinarith only [hsq1, hnn, hcq_pos]
  have hcap : Real.cos ap = cp := by
    have hnn : 0 ≤ Real.cos ap := Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin sp, Real.arcsin_le_pi_div_two sp⟩
    have hsq1 : Real.cos ap ^ 2 = cp ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq ap; rw [hsap] at hsc; linarith only [hsc, hunit_p]
    nlinarith only [hsq1, hnn, hcp_pos]
  have hsin_diff : Real.sin (aq - ap) = cross p q / (length p * length q) := by
    rw [Real.sin_sub, hsaq, hcap, hcaq, hsap]
    dsimp [sp, cp, sq, cq]
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero huq.ne' hup.ne') hpq.ne']
    have hl : cross u q * dot u p - dot u q * cross u p = length u ^ 2 * cross p q := by
      rw [length_sq u]; dsimp [cross, dot, sqNorm]; ring
    calc (cross u q * dot u p - dot u q * cross u p) * (length p * length q)
        = (length u ^ 2 * cross p q) * (length p * length q) := by rw [hl]
      _ = cross p q * (length u * length q * (length u * length p)) := by ring
  have hcos_diff : Real.cos (aq - ap) = dot p q / (length p * length q) := by
    rw [Real.cos_sub, hcaq, hcap, hsaq, hsap]
    dsimp [sp, cp, sq, cq]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero huq.ne' hup.ne') hpq.ne']
    have hl : dot u q * dot u p + cross u q * cross u p = length u ^ 2 * dot p q := by
      rw [length_sq u]; dsimp [cross, dot, sqNorm]; ring
    calc (dot u q * dot u p + cross u q * cross u p) * (length p * length q)
        = (length u ^ 2 * dot p q) * (length p * length q) := by rw [hl]
      _ = dot p q * (length u * length q * (length u * length p)) := by ring
  have hdiff_pos : 0 < aq - ap := by
    by_contra hle; push Not at hle
    have hlo : -Real.pi ≤ aq - ap := by
      linarith only [Real.neg_pi_div_two_le_arcsin sq, Real.arcsin_le_pi_div_two sp]
    have hsn : Real.sin (aq - ap) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hle] : 0 ≤ -(aq - ap)) (by linarith only [hlo])
      rw [Real.sin_neg] at this; linarith only [this]
    linarith only [hsin_diff, hsn, div_pos hcr hpq]
  have hdiff_lt_pi : aq - ap < Real.pi := by
    have h1 : -(Real.pi / 2) < ap := by
      rcases lt_or_eq_of_le (Real.neg_pi_div_two_le_arcsin sp) with h | he
      · exact h
      · have : cp = 0 := by rw [← hcap]; change Real.cos (Real.arcsin sp) = 0; rw [← he, Real.cos_neg, Real.cos_pi_div_two]
        linarith only [hcp_pos, this]
    have h2 : aq < Real.pi / 2 := by
      rcases lt_or_eq_of_le (Real.arcsin_le_pi_div_two sq) with h | he
      · exact h
      · have : cq = 0 := by rw [← hcaq]; change Real.cos (Real.arcsin sq) = 0; rw [he, Real.cos_pi_div_two]
        linarith only [hcq_pos, this]
    linarith only [h1, h2]
  have hcos_ang : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) = dot p q / (length p * length q) := by
    rw [eq_div_iff hpq.ne', mul_comm]
    exact (DiskCovering.Geometry.Basic.VectorAngle.gram p q).symm
  have hm := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
  exact Real.strictAntiOn_cos.injOn ⟨hdiff_pos.le, hdiff_lt_pi.le⟩ hm (hcos_diff.trans hcos_ang.symm)

private lemma arcsin_gt_neg_half_pi_of_dot_pos {u p : Point} (hu : 0 < length u) (hp : 0 < length p)
    (hdp : 0 < dot u p) : -(Real.pi / 2) < Real.arcsin (cross u p / (length u * length p)) := by
  have hunit := unit_cross_dot_sq hu hp
  have hsb : -1 ≤ cross u p / (length u * length p) ∧ cross u p / (length u * length p) ≤ 1 := by
    constructor <;> nlinarith only [hunit, sq_nonneg (dot u p / (length u * length p))]
  rcases lt_or_eq_of_le (Real.neg_pi_div_two_le_arcsin (cross u p / (length u * length p))) with h | he
  · exact h
  · exfalso
    have hcos0 : Real.cos (Real.arcsin (cross u p / (length u * length p))) = 0 := by
      rw [← he, Real.cos_neg, Real.cos_pi_div_two]
    have hsq : Real.cos (Real.arcsin (cross u p / (length u * length p))) ^ 2 =
        (dot u p / (length u * length p)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (cross u p / (length u * length p)))
      rw [Real.sin_arcsin hsb.1 hsb.2] at hsc; linarith only [hsc, hunit]
    rw [hcos0] at hsq
    have : 0 < (dot u p / (length u * length p)) ^ 2 := sq_pos_of_pos (div_pos hdp (mul_pos hu hp))
    linarith only [hsq, this]

private lemma arcsin_lt_half_pi_of_dot_pos {u p : Point} (hu : 0 < length u) (hp : 0 < length p)
    (hdp : 0 < dot u p) : Real.arcsin (cross u p / (length u * length p)) < Real.pi / 2 := by
  have hunit := unit_cross_dot_sq hu hp
  have hsb : -1 ≤ cross u p / (length u * length p) ∧ cross u p / (length u * length p) ≤ 1 := by
    constructor <;> nlinarith only [hunit, sq_nonneg (dot u p / (length u * length p))]
  rcases lt_or_eq_of_le (Real.arcsin_le_pi_div_two (cross u p / (length u * length p))) with h | he
  · exact h
  · exfalso
    have hcos0 : Real.cos (Real.arcsin (cross u p / (length u * length p))) = 0 := by
      rw [he, Real.cos_pi_div_two]
    have hsq : Real.cos (Real.arcsin (cross u p / (length u * length p))) ^ 2 =
        (dot u p / (length u * length p)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (cross u p / (length u * length p)))
      rw [Real.sin_arcsin hsb.1 hsb.2] at hsc; linarith only [hsc, hunit]
    rw [hcos0] at hsq
    have : 0 < (dot u p / (length u * length p)) ^ 2 := sq_pos_of_pos (div_pos hdp (mul_pos hu hp))
    linarith only [hsq, this]

/-- If every boundary owner on `k0 .. k0+h` lies in the open half-plane `0 < dot u p`,
then the total polar span `∑_{j=0}^{h-1} scaledPolarGap (k0 + j)` is strictly `< π`. -/
lemma chainPolarSpan_lt_pi_of_halfplane (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {u : Point} (hu : 0 < length u) (k0 : Fin D.B) (h : ℕ)
    (hdp : ∀ j : ℕ, j ≤ h → 0 < dot u (scaledCenter D (D.boundary.owner (ownerStep D j k0)))) :
    (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi := by
  let q (j : ℕ) : ℝ :=
    let p := scaledCenter D (D.boundary.owner (ownerStep D j k0))
    Real.arcsin (cross u p / (length u * length p))
  have hlen_o (j : ℕ) : 0 < length (scaledCenter D (D.boundary.owner (ownerStep D j k0))) := by
    have hb := (lt_div_iff₀ upperRadius_pos).mp (lemma_B1_radial_band D hU (ownerStep D j k0)).1
    have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    nlinarith only [hb, hM, upperRadius_pos]
  have htel : ∀ r : ℕ, (∀ j, j ≤ r → 0 < dot u (scaledCenter D (D.boundary.owner (ownerStep D j k0)))) →
      (∑ j : Fin r, scaledPolarGap D (ownerStep D j.val k0)) = q r - q 0 := by
    intro r; induction r with
    | zero => intro _; simp
    | succ m ih =>
      intro hdp'
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (fun j hj => hdp' j (by omega))]
      have hstep : ownerStep D (m + 1) k0 = D.boundary.next (ownerStep D m k0) := by
        unfold ownerStep; rw [Function.iterate_succ_apply']
      have hcr : 0 < cross (scaledCenter D (D.boundary.owner (ownerStep D m k0)))
          (scaledCenter D (D.boundary.owner (ownerStep D (m + 1) k0))) := by
        rw [hstep]; exact (lemma_B4_ccw_order D hU).2.1 _
      have hang_eq : DiskCovering.Geometry.Basic.VectorAngle.angle
          (scaledCenter D (D.boundary.owner (ownerStep D m k0)))
          (scaledCenter D (D.boundary.owner (ownerStep D (m + 1) k0))) =
          scaledPolarGap D (ownerStep D m k0) := by
        rw [hstep]
        change _ = DiskCovering.Geometry.Basic.SignedAngle.value _ _
        unfold DiskCovering.Geometry.Basic.SignedAngle.value
        rw [ite_eq_left (by rw [← hstep]; exact hcr.le)]
      have hdiff := halfplane_step_angle_eq hu (hlen_o m) (hlen_o (m + 1))
        (hdp' m (by omega)) (hdp' (m + 1) le_rfl) hcr
      rw [hang_eq] at hdiff
      dsimp only [q]; linarith only [hdiff]
  rw [htel h hdp]
  have hlt_lo := arcsin_gt_neg_half_pi_of_dot_pos hu (hlen_o 0) (hdp 0 (Nat.zero_le h))
  have hlt_hi := arcsin_lt_half_pi_of_dot_pos hu (hlen_o h) (hdp h le_rfl)
  dsimp only [q]; linarith only [hlt_lo, hlt_hi]

/-- Cramer's rule: if `p, q, r` are strictly CCW inside a half-turn (`0 < cross p q, cross q r, cross p r`),
and `p, r` lie in `{v | 0 < dot u v}`, then `q` also lies in `{v | 0 < dot u v}`. -/
lemma dot_pos_of_ccw_between {u p q r : Point}
    (h1 : 0 < cross p q) (h2 : 0 < cross q r) (h3 : 0 < cross p r)
    (hp : 0 < dot u p) (hr : 0 < dot u r) :
    0 < dot u q := by
  have hcram : cross p r * dot u q = cross q r * dot u p + cross p q * dot u r := by
    dsimp [cross, dot]; ring
  have hrhs : 0 < cross q r * dot u p + cross p q * dot u r :=
    add_pos (mul_pos h2 hp) (mul_pos h1 hr)
  nlinarith only [hcram, hrhs, h3]

/-- Elementary radial & angular bounds for an interior site `w` adjacent to a boundary owner `o`. -/
lemma interior_adj_boundary_angle_bound (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {w : Fin D.m} {k : Fin D.B}
    (hadj : VoronoiAdjacent D.center w (D.boundary.owner k)) :
    let uW := scaledCenter D w
    let uO := scaledCenter D (D.boundary.owner k)
    (M0 - 2) * upperRadius < length uW ∧
    0 < dot uW uO ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle uW uO < 6 / 10 := by
  intro uW uO
  have hu := upperRadius_pos
  have hc := ncConsts_sound
  have hM_lo : 358 / 100 ≤ M0 :=
    le_trans (by norm_num [ocMLoK, ocK]) hc.2.2.2.1
  have ho_lo : M0 * upperRadius < length uO := by
    have hb := (lemma_B1_radial_band D hU k).1
    unfold scaledNormRadius at hb
    exact (lt_div_iff₀ hu).mp hb
  have hdist : length (vsub uO uW) < 2 * upperRadius :=
    scaled_voronoiAdjacent_length_lt' D hU hadj
  have htri : length uO ≤ length uW + length (vsub uO uW) := by
    have h1 := DiskCovering.Geometry.Basic.VectorAngle.gram uW (vsub uO uW)
    have hcos := Real.cos_le_one (DiskCovering.Geometry.Basic.VectorAngle.angle uW (vsub uO uW))
    have hsq : length uO ^ 2 ≤ (length uW + length (vsub uO uW)) ^ 2 := by
      rw [length_sq, add_sq, length_sq, length_sq]
      have hv : sqNorm uO = sqNorm uW + sqNorm (vsub uO uW) + 2 * dot uW (vsub uO uW) := by
        dsimp [sqNorm, vsub, dot]; ring
      rw [hv, h1]
      have := mul_le_mul_of_nonneg_left hcos (mul_nonneg (length_nonneg uW) (length_nonneg (vsub uO uW)))
      linarith only [this]
    nlinarith only [hsq, length_nonneg uO, length_nonneg uW, length_nonneg (vsub uO uW)]
  have hw_lo : (M0 - 2) * upperRadius < length uW := by linarith only [ho_lo, hdist, htri]
  have hw_pos : 0 < length uW := by nlinarith only [hw_lo, hM_lo, hu]
  have ho_pos : 0 < length uO := by nlinarith only [ho_lo, hM_lo, hu]
  have hsq_dist : length uW ^ 2 + length uO ^ 2 - 2 * dot uW uO < 4 * upperRadius ^ 2 := by
    have h1 : length (vsub uO uW) ^ 2 < (2 * upperRadius) ^ 2 :=
      pow_lt_pow_left₀ hdist (length_nonneg _) (by decide)
    rw [length_sq] at h1
    have hv : sqNorm (vsub uO uW) = length uW ^ 2 + length uO ^ 2 - 2 * dot uW uO := by
      rw [length_sq, length_sq]; dsimp [sqNorm, vsub, dot]; ring
    linarith only [h1, hv]
  have hdot_pos : 0 < dot uW uO := by
    have ho2 : (M0 * upperRadius) ^ 2 < length uO ^ 2 :=
      pow_lt_pow_left₀ ho_lo (by nlinarith only [hM_lo, hu]) (by decide)
    have h4lt : 4 * upperRadius ^ 2 < (M0 * upperRadius) ^ 2 := by
      have hm2 : (4 : ℝ) < M0 ^ 2 := by nlinarith only [hM_lo]
      nlinarith only [hm2, sq_pos_of_pos hu]
    nlinarith only [hsq_dist, ho2, h4lt, sq_nonneg (length uW)]
  have hlag : cross uW uO ^ 2 + dot uW uO ^ 2 = length uW ^ 2 * length uO ^ 2 := by
    rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
  have hsin_ub : |cross uW uO| < length uW * (2 * upperRadius) := by
    have h1 : (cross uW uO) ^ 2 = length uW ^ 2 * length (vsub uO uW) ^ 2 -
        (dot uW (vsub uO uW)) ^ 2 := by
      rw [length_sq, length_sq]; dsimp [cross, dot, vsub, sqNorm]; ring
    have h2 : length (vsub uO uW) ^ 2 < (2 * upperRadius) ^ 2 :=
      pow_lt_pow_left₀ hdist (length_nonneg _) (by decide)
    have h3 : cross uW uO ^ 2 < (length uW * (2 * upperRadius)) ^ 2 := by
      nlinarith only [h1, h2, sq_nonneg (dot uW (vsub uO uW)), sq_pos_of_pos hw_pos]
    nlinarith only [h3, sq_abs (cross uW uO), abs_nonneg (cross uW uO), mul_pos hw_pos hu]
  set θ := DiskCovering.Geometry.Basic.VectorAngle.angle uW uO
  have hθm := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc uW uO
  have hcos_θ : Real.cos θ = dot uW uO / (length uW * length uO) := by
    rw [eq_div_iff (mul_pos hw_pos ho_pos).ne', mul_comm]
    exact (DiskCovering.Geometry.Basic.VectorAngle.gram uW uO).symm
  have hcos_pos : 0 < Real.cos θ := by rw [hcos_θ]; exact div_pos hdot_pos (mul_pos hw_pos ho_pos)
  have hθ_lt_half : θ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith only [hθm.2, Real.pi_pos])
    linarith only [hcos_pos, this]
  have hsin_lt : Real.sin θ < 56 / 100 := by
    have hsnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθm.1 hθm.2
    have hsq : Real.sin θ ^ 2 = (cross uW uO / (length uW * length uO)) ^ 2 := by
      rw [Real.sin_sq, hcos_θ, div_pow, div_pow]
      have : (1 - dot uW uO ^ 2 / (length uW * length uO) ^ 2) * (length uW * length uO) ^ 2 =
          cross uW uO ^ 2 := by field_simp [(mul_pos hw_pos ho_pos).ne']; linarith only [hlag]
      rw [eq_div_iff (pow_pos (mul_pos hw_pos ho_pos) 2).ne']; linarith only [this]
    have hbound : |cross uW uO| / (length uW * length uO) < 56 / 100 := by
      rw [div_lt_iff₀ (mul_pos hw_pos ho_pos)]
      have h2lt : (2 : ℝ) * upperRadius < (56 / 100) * (M0 * upperRadius) := by nlinarith only [hM_lo, hu]
      nlinarith only [hsin_ub, ho_lo, h2lt, hw_pos]
    have hsq_eq : Real.sin θ = |cross uW uO| / (length uW * length uO) := by
      have hnn2 : 0 ≤ |cross uW uO| / (length uW * length uO) :=
        div_nonneg (abs_nonneg _) (mul_pos hw_pos ho_pos).le
      have hsq2 : Real.sin θ ^ 2 = (|cross uW uO| / (length uW * length uO)) ^ 2 := by
        rw [div_pow, sq_abs, ← div_pow]; exact hsq
      nlinarith only [hsq2, hsnn, hnn2]
    rw [hsq_eq]; exact hbound
  have hsin_6 : (56 / 100 : ℝ) < Real.sin (6 / 10) := by
    have h := (nc_sin_cos_taylor (x := 6 / 10) (by norm_num)).1
    linarith only [h, (by norm_num : (56 / 100 : ℝ) < 6 / 10 - (6 / 10) ^ 3 / 6 + (6 / 10) ^ 5 / 120 - (6 / 10) ^ 7 / 5040 + (6 / 10) ^ 9 / 362880 - (6 / 10) ^ 11 / 39916800)]
  have hθ_lt : θ < 6 / 10 := by
    by_contra hge; push Not at hge
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hθ_lt_half.le hge
    linarith only [hsin_lt, hsin_6, hle]
  exact ⟨hw_lo, hdot_pos, hθ_lt⟩

/-- For two adjacent interior sites `w1, w2` each with `length > (M0 - 2) * U`,
their angle is `< 1.37`, and their unit-vector sum `u = w1/|w1| + w2/|w2|` satisfies
`0 < dot u o` for every boundary owner `o` adjacent to `w1` OR `w2`. -/
lemma pair_bisector_dot_pos_of_adj (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {w1 w2 : Fin D.m} {k : Fin D.B}
    (h12 : VoronoiAdjacent D.center w1 w2)
    (hw1_lo : (M0 - 2) * upperRadius < length (scaledCenter D w1))
    (hw2_lo : (M0 - 2) * upperRadius < length (scaledCenter D w2))
    (hadj : VoronoiAdjacent D.center w1 (D.boundary.owner k) ∨
            VoronoiAdjacent D.center w2 (D.boundary.owner k)) :
    let e1 : Point := ((scaledCenter D w1).1 / length (scaledCenter D w1), (scaledCenter D w1).2 / length (scaledCenter D w1))
    let e2 : Point := ((scaledCenter D w2).1 / length (scaledCenter D w2), (scaledCenter D w2).2 / length (scaledCenter D w2))
    let u : Point := (e1.1 + e2.1, e1.2 + e2.2)
    0 < length u ∧ 0 < dot u (scaledCenter D (D.boundary.owner k)) := by
  intro e1 e2 u
  have hu := upperRadius_pos
  have hc := ncConsts_sound
  have hM_lo : 358 / 100 ≤ M0 := le_trans (by norm_num [ocMLoK, ocK]) hc.2.2.2.1
  set p1 := scaledCenter D w1
  set p2 := scaledCenter D w2
  set po := scaledCenter D (D.boundary.owner k)
  have hl1 : 0 < length p1 := by nlinarith only [hw1_lo, hM_lo, hu]
  have hl2 : 0 < length p2 := by nlinarith only [hw2_lo, hM_lo, hu]
  have hlo : 0 < length po := by
    have hb := (lt_div_iff₀ upperRadius_pos).mp (lemma_B1_radial_band D hU k).1
    nlinarith only [hb, hM_lo, hu]
  have hdist12 : length (vsub p2 p1) < 2 * upperRadius := scaled_voronoiAdjacent_length_lt' D hU h12
  have hsq12 : length p1 ^ 2 + length p2 ^ 2 - 2 * dot p1 p2 < 4 * upperRadius ^ 2 := by
    have h1 : length (vsub p2 p1) ^ 2 < (2 * upperRadius) ^ 2 := pow_lt_pow_left₀ hdist12 (length_nonneg _) (by decide)
    rw [length_sq] at h1
    have hv : sqNorm (vsub p2 p1) = length p1 ^ 2 + length p2 ^ 2 - 2 * dot p1 p2 := by
      rw [length_sq, length_sq]; dsimp [sqNorm, vsub, dot]; ring
    linarith only [h1, hv]
  have hcos12_lb : (19 / 100 : ℝ) < Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2) := by
    have h1 : 2 * length p1 * length p2 * (1 - Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2)) ≤
        length p1 ^ 2 + length p2 ^ 2 - 2 * dot p1 p2 := by
      have hg := DiskCovering.Geometry.Basic.VectorAngle.gram p1 p2
      linarith only [sq_nonneg (length p1 - length p2), hg]
    have hmul : ((M0 - 2) * upperRadius) ^ 2 < length p1 * length p2 := by
      have hr : 0 < (M0 - 2) * upperRadius := by nlinarith only [hM_lo, hu]
      nlinarith only [hw1_lo, hw2_lo, hr]
    have h2 : 1 - Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2) < 81 / 100 := by
      have hc1 : 0 ≤ 1 - Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2) :=
        sub_nonneg.mpr (Real.cos_le_one _)
      have hdiv : 2 * (1 - Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2)) * ((M0 - 2) * upperRadius) ^ 2 <
          4 * upperRadius ^ 2 := by
        nlinarith only [h1, hsq12, hmul, hc1]
      have hsqM : (24964 / 10000 : ℝ) ≤ (M0 - 2) ^ 2 := by nlinarith only [hM_lo]
      have hfac : (4 : ℝ) < 2 * (81 / 100) * (M0 - 2) ^ 2 := by linarith only [hsqM]
      have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos hu
      by_contra hge; push Not at hge
      have h1 : (2 * (81 / 100) * (M0 - 2) ^ 2) * upperRadius ^ 2 ≤
          2 * (1 - Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2)) * ((M0 - 2) * upperRadius) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ ((M0 - 2) * upperRadius) ^ 2))
        linarith only [this]
      nlinarith only [h1, hdiv, hfac, hu2]
    linarith only [h2]
  have hθ12_ub : DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2 < 138 / 100 := by
    have hcos_138 : Real.cos (138 / 100) < 19 / 100 := by
      have h := (nc_sin_cos_taylor (x := 138 / 100) (by norm_num)).2.2.2
      linarith only [h, (by norm_num : (1 : ℝ) - (138 / 100) ^ 2 / 2 + (138 / 100) ^ 4 / 24 - (138 / 100) ^ 6 / 720 + (138 / 100) ^ 8 / 40320 < 19 / 100)]
    have hm := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p1 p2
    by_contra hge; push Not at hge
    have hle := Real.antitoneOn_cos ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ hm hge
    linarith only [hcos12_lb, hcos_138, hle]
  have he12_dot : dot e1 e2 = Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2) := by
    have hg := DiskCovering.Geometry.Basic.VectorAngle.gram p1 p2
    have h1 : dot e1 e2 = dot p1 p2 / (length p1 * length p2) := by dsimp [e1, e2, dot]; ring
    rw [h1, div_eq_iff (mul_pos hl1 hl2).ne']; linarith only [hg]
  have he1_sq : dot e1 e1 = 1 := by
    have h1 : dot e1 e1 = sqNorm p1 / length p1 ^ 2 := by dsimp [e1, dot, sqNorm]; ring
    rw [h1, ← length_sq, div_self (pow_pos hl1 2).ne']
  have he2_sq : dot e2 e2 = 1 := by
    have h1 : dot e2 e2 = sqNorm p2 / length p2 ^ 2 := by dsimp [e2, dot, sqNorm]; ring
    rw [h1, ← length_sq, div_self (pow_pos hl2 2).ne']
  have hu_sq : length u ^ 2 = 2 * (1 + dot e1 e2) := by
    rw [length_sq]; dsimp [u, sqNorm, dot] at he1_sq he2_sq ⊢; linarith only [he1_sq, he2_sq]
  have hu_pos : 0 < length u := by
    have : 0 < length u ^ 2 := by rw [hu_sq, he12_dot]; linarith only [hcos12_lb]
    nlinarith only [this, length_nonneg u]
  -- `dot u po = length po * (cos (angle p1 po) + cos (angle p2 po))`.
  -- By triangle inequality on unit sphere, `angle p_j po < angle p1 p2 + 0.6 < 1.98`.
  have hcos_sum_pos (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 6 / 10) (hb : 0 ≤ b) (hb1 : b < 138 / 100) :
      0 < Real.cos a + Real.cos (a + b) := by
    have h1 : (82 / 100 : ℝ) < Real.cos a := by
      have hlo := Real.antitoneOn_cos ⟨ha, by linarith only [ha1, Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ ha1.le
      have hc6 := (nc_sin_cos_taylor (x := 6 / 10) (by norm_num)).2.2.1
      linarith only [hlo, hc6, (by norm_num : (82 / 100 : ℝ) < 1 - (6 / 10) ^ 2 / 2 + (6 / 10) ^ 4 / 24 - (6 / 10) ^ 6 / 720)]
    have h2 : -(41 / 100 : ℝ) < Real.cos (a + b) := by
      have hlo := Real.antitoneOn_cos ⟨by linarith only [ha, hb], by linarith only [ha1, hb1, Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ (show a + b ≤ 198 / 100 by linarith only [ha1, hb1])
      have hc198 := (nc_sin_cos_taylor (x := 198 / 100) (by norm_num)).2.2.1
      linarith only [hlo, hc198, (by norm_num : -(41 / 100 : ℝ) < 1 - (198 / 100) ^ 2 / 2 + (198 / 100) ^ 4 / 24 - (198 / 100) ^ 6 / 720)]
    linarith only [h1, h2]
  have hdot_le_cos_add (pa pb : Point) (ha : 0 < length pa) (hb : 0 < length pb)
      (hθa : DiskCovering.Geometry.Basic.VectorAngle.angle pa po < 6 / 10)
      (hθab : DiskCovering.Geometry.Basic.VectorAngle.angle pa pb < 138 / 100) :
      0 < dot ((pa.1 / length pa + pb.1 / length pb, pa.2 / length pa + pb.2 / length pb) : Point) po := by
    let α := DiskCovering.Geometry.Basic.VectorAngle.angle pa po
    let β := DiskCovering.Geometry.Basic.VectorAngle.angle pa pb
    let γ := DiskCovering.Geometry.Basic.VectorAngle.angle pb po
    have hα := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc pa po
    have hβ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc pa pb
    have hγ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc pb po
    -- Prove `cos γ ≥ cos (α + β)` directly via unit vectors (zero spherical-triangle import needed!)
    have hcos_γ_ge : Real.cos (α + β) ≤ Real.cos γ := by
      let ea : Point := (pa.1 / length pa, pa.2 / length pa)
      let eb : Point := (pb.1 / length pb, pb.2 / length pb)
      let eo : Point := (po.1 / length po, po.2 / length po)
      have hda : dot ea eo = Real.cos α := by
        have hg := DiskCovering.Geometry.Basic.VectorAngle.gram pa po
        have h1 : dot ea eo = dot pa po / (length pa * length po) := by dsimp [ea, eo, dot]; ring
        rw [h1, div_eq_iff (mul_pos ha hlo).ne']; linarith only [hg]
      have hdb : dot ea eb = Real.cos β := by
        have hg := DiskCovering.Geometry.Basic.VectorAngle.gram pa pb
        have h1 : dot ea eb = dot pa pb / (length pa * length pb) := by dsimp [ea, eb, dot]; ring
        rw [h1, div_eq_iff (mul_pos ha hb).ne']; linarith only [hg]
      have hdg : dot eb eo = Real.cos γ := by
        have hg := DiskCovering.Geometry.Basic.VectorAngle.gram pb po
        have h1 : dot eb eo = dot pb po / (length pb * length po) := by dsimp [eb, eo, dot]; ring
        rw [h1, div_eq_iff (mul_pos hb hlo).ne']; linarith only [hg]
      have hna : cross ea eo ^ 2 + dot ea eo ^ 2 = 1 := by
        have h1 : cross ea eo = cross pa po / (length pa * length po) := by dsimp [ea, eo, cross]; ring
        have h2 : dot ea eo = dot pa po / (length pa * length po) := by dsimp [ea, eo, dot]; ring
        rw [h1, h2]; exact unit_cross_dot_sq ha hlo
      have hnb : cross ea eb ^ 2 + dot ea eb ^ 2 = 1 := by
        have h1 : cross ea eb = cross pa pb / (length pa * length pb) := by dsimp [ea, eb, cross]; ring
        have h2 : dot ea eb = dot pa pb / (length pa * length pb) := by dsimp [ea, eb, dot]; ring
        rw [h1, h2]; exact unit_cross_dot_sq ha hb
      have hident : dot eb eo = dot ea eb * dot ea eo + cross ea eb * cross ea eo := by
        have hnum : dot pa pb * dot pa po + cross pa pb * cross pa po = length pa ^ 2 * dot pb po := by
          rw [length_sq pa]; dsimp [dot, cross, sqNorm]; ring
        have h1 : dot ea eb * dot ea eo + cross ea eb * cross ea eo =
            (dot pa pb * dot pa po + cross pa pb * cross pa po) / (length pa ^ 2 * (length pb * length po)) := by
          dsimp [ea, eb, eo, dot, cross]; ring
        have h2 : dot eb eo = dot pb po / (length pb * length po) := by dsimp [eb, eo, dot]; ring
        rw [h1, h2, hnum, mul_div_mul_left _ _ (pow_pos ha 2).ne']
      have hsa : cross ea eo ^ 2 = Real.sin α ^ 2 := by
        rw [Real.sin_sq]; have : dot ea eo ^ 2 = Real.cos α ^ 2 := by rw [hda]
        linarith only [hna, this]
      have hsb : cross ea eb ^ 2 = Real.sin β ^ 2 := by
        rw [Real.sin_sq]; have : dot ea eb ^ 2 = Real.cos β ^ 2 := by rw [hdb]
        linarith only [hnb, this]
      have hsn_a : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
      have hsn_b : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2
      have hprod : - (Real.sin α * Real.sin β) ≤ cross ea eb * cross ea eo := by
        have hsq : (cross ea eb * cross ea eo) ^ 2 = (Real.sin α * Real.sin β) ^ 2 := by
          rw [mul_pow, mul_pow, hsa, hsb]; ring
        nlinarith only [hsq, mul_nonneg hsn_a hsn_b]
      rw [Real.cos_add, ← hdg, hident, hdb, hda]; linarith only [hprod]
    have hcs := hcos_sum_pos α β hα.1 hθa hβ.1 hθab
    have hdp : dot ((pa.1 / length pa + pb.1 / length pb, pa.2 / length pa + pb.2 / length pb) : Point) po =
        length po * (Real.cos α + Real.cos γ) := by
      have hg1 := DiskCovering.Geometry.Basic.VectorAngle.gram pa po
      have hg2 := DiskCovering.Geometry.Basic.VectorAngle.gram pb po
      have h1 : dot ((pa.1 / length pa + pb.1 / length pb, pa.2 / length pa + pb.2 / length pb) : Point) po =
          dot pa po / length pa + dot pb po / length pb := by dsimp [dot]; ring
      rw [h1, hg1, hg2]; rw [show length pa * length po * Real.cos α / length pa = length po * Real.cos α by field_simp [ha.ne'], show length pb * length po * Real.cos γ / length pb = length po * Real.cos γ by field_simp [hb.ne']]; ring
    rw [hdp]; exact mul_pos hlo (by linarith only [hcs, hcos_γ_ge])
  refine ⟨hu_pos, ?_⟩
  rcases hadj with h1 | h2
  · exact hdot_le_cos_add p1 p2 hl1 hl2 (interior_adj_boundary_angle_bound D hU h1).2.2 hθ12_ub
  · have hsym_ang : DiskCovering.Geometry.Basic.VectorAngle.angle p2 p1 =
        DiskCovering.Geometry.Basic.VectorAngle.angle p1 p2 :=
      DiskCovering.Geometry.Basic.VectorAngle.angle_symm p2 p1
    have hd := hdot_le_cos_add p2 p1 hl2 hl1 (interior_adj_boundary_angle_bound D hU h2).2.2 (hsym_ang ▸ hθ12_ub)
    dsimp [u, e1, e2, dot] at hd ⊢; linarith only [hd]

/-- A pure-shell vertex `w` sits behind two distinct non-boundary `OO` chords sharing `b2`
(in `d = 1` with `e2 = 0`, this means `2` single ears attached back-to-back at `w`!). -/
def IsDualChordVertex (D : RadialStrictVoronoiCover 30 radius) (w : Fin D.m) : Prop :=
  ∃ b1 b2 b3 : Fin D.m,
    b1 ∈ BoundarySites D ∧ b2 ∈ BoundarySites D ∧ b3 ∈ BoundarySites D ∧
    b1 ≠ b2 ∧ b2 ≠ b3 ∧ b1 ≠ b3 ∧
    VoronoiAdjacent D.center w b1 ∧ VoronoiAdjacent D.center w b2 ∧ VoronoiAdjacent D.center w b3 ∧
    VoronoiAdjacent D.center b1 b2 ∧ VoronoiAdjacent D.center b2 b3 ∧
    (¬ ∃ j : Fin D.B, ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) = {b1, b2}) ∧
    (¬ ∃ j : Fin D.B, ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) = {b2, b3})

/-- **Unconditional Single-Pocket Interior-Neighbor Dichotomy (`d = 1`, NO `hClean`)**:
for ANY `w ∈ singlePocketSites D \ attachedLeafSites D`, EITHER
`2 ≤ |N(w) ∩ deepShellSites D|` OR `IsDualChordVertex D w`. -/
lemma singlePocket_not_leaf_deepShell_dichotomy (D : RadialStrictVoronoiCover 30 radius)
    {w : Fin D.m} (hwS : w ∈ singlePocketSites D) (hwNL : w ∉ attachedLeafSites D) :
    2 ≤ (neighbors D.center w ∩ deepShellSites D).card ∨ IsDualChordVertex D w := by
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
  have hnoP : ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hwS).2
  have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hwP).1
  have hwInt : w ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hwSh
  have hEq : neighbors D.center w ∩ D.interiorSites = neighbors D.center w ∩ deepShellSites D := by
    ext u; simp only [Finset.mem_inter, DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
    constructor
    · rintro ⟨hadj, huI⟩
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D u with hB | hS | hD
      · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D u).mp huI hB).elim
      · by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center u z
        · exact ⟨hadj, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        · push Not at hDS; exact (hnoP u (Finset.mem_filter.mpr ⟨hS, hDS⟩) hadj).elim
      · exact ((Finset.mem_filter.mp hwP).2 u hD hadj).elim
    · rintro ⟨hadj, huDS⟩
      exact ⟨hadj, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1⟩
  by_cases hge2 : 2 ≤ (neighbors D.center w ∩ D.interiorSites).card
  · left; rwa [← hEq]
  · right
    have hfan0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree D w = 0 := by
      by_contra hne
      have hle1 : (neighbors D.center w ∩ D.interiorSites).card ≤ 1 := by omega
      exact hwNL (Finset.mem_filter.mpr ⟨hwSh, hle1, Nat.pos_of_ne_zero hne⟩)
    have hnot_bdry_pair {u v : Fin D.m} (hf : ∃ f : D.Face, f.val = {w, u, v}) :
        ¬ ∃ j : Fin D.B, ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) = {u, v} := by
      rintro ⟨j, hj⟩
      obtain ⟨f, hfv⟩ := hf
      have hfu : D.boundary.owner j ∈ f.val := by
        have hm : D.boundary.owner j ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hj]; simp
        rw [hfv]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
      have hfv' : D.boundary.owner (D.boundary.next j) ∈ f.val := by
        have hm : D.boundary.owner (D.boundary.next j) ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hj]; simp
        rw [hfv]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
      have hf_eq : f = boundaryEdgeFace D j := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D j hfu hfv'
      have hw_in : w ∈ (boundaryEdgeFace D j).val := by rw [← hf_eq, hfv]; simp
      have hap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w := by
        have hspec := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j
        have hne_uv : D.boundary.owner j ≠ D.boundary.owner (D.boundary.next j) :=
          D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) j
        have hcard3 : (boundaryEdgeFace D j).val.card = 3 := (boundaryEdgeFace D j).card
        have hw_nb : w ≠ D.boundary.owner j ∧ w ≠ D.boundary.owner (D.boundary.next j) :=
          ⟨fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary j),
           fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)⟩
        have hfv2 : (boundaryEdgeFace D j).val = {D.boundary.owner j, D.boundary.owner (D.boundary.next j), w} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
            · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
            · exact hw_in
          · rw [hcard3, Finset.card_insert_of_notMem (by simp [hne_uv, hw_nb.1.symm]),
                Finset.card_insert_of_notMem (by simp [hw_nb.2.symm]), Finset.card_singleton]
        have hm := hspec.1
        rw [hfv2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hspec.2.1 h).elim
        · exact (hspec.2.2 h).elim
        · exact h
      have hpos : 0 < DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree D w :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hap⟩⟩
      omega
    have hw_nb : w ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt
    let k := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center w).card
    have hk4 : 4 ≤ k := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D hwInt
    obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hw_nb (k := k) rfl
    have hverts (i : Fin k) : (F i).val.val = {w, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)).complete_faces, (hcyc i).1]
    have hnbr_inj : Function.Injective nbr := fun i j hij => F.injective (by rw [(hcyc i).2, (hcyc j).2, hij])
    let Iidx := Finset.univ.filter fun i : Fin k => (nbr i).val ∉ BoundarySites D
    have hIcard : Iidx.card ≤ 1 := by
      have hinj : Set.InjOn (fun i : Fin k => (nbr i).val) (Iidx : Set (Fin k)) := fun a _ b _ h => hnbr_inj (Subtype.ext h)
      have hsub : Iidx.image (fun i : Fin k => (nbr i).val) ⊆ neighbors D.center w ∩ D.interiorSites := by
        intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_inter.mpr ⟨(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors).mpr (nbr i).property, ?_⟩
        rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D (nbr i).val with h1 | h2 | h3
        · exact ((Finset.mem_filter.mp hi).2 h1).elim
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D h2
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D h3
      rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans (by omega)
    -- Pick a starting index `s0: Fin k` such that `s0, s0+1, s0+2` are ALL outside `Iidx`.
    have hs0_ex : ∃ s0 : Fin k,
        s0 ∉ Iidx ∧ finRotate k s0 ∉ Iidx ∧ finRotate k (finRotate k s0) ∉ Iidx := by
      by_cases hI0 : Iidx = ∅
      · exact ⟨⟨0, by omega⟩, by simp [hI0]⟩
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)))
        have hI_eq : Iidx = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz, fun u hu => by
          by_contra hne
          have := Finset.card_le_card (show ({z, u} : Finset (Fin k)) ⊆ Iidx by intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht' <;> simp_all)
          rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
        let s0 := finRotate k z
        have hrot_ne (a : Fin k) : finRotate k a ≠ a := fun h => by
          have hv := congrArg Fin.val h
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
          have := a.isLt; by_cases h1 : a.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show a.val + 1 = k by omega, Nat.mod_self] at hv; omega
        have hmod_step (n : ℕ) (hn : n < k) : (n + 1) % k = if n + 1 < k then n + 1 else 0 := by
          split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · rw [show n + 1 = k by omega, Nat.mod_self]
        have hrot2_ne (a : Fin k) : finRotate k (finRotate k a) ≠ a := fun h => by
          have hv1 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) a
          have hv2 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) (finRotate k a)
          have hv := congrArg Fin.val h
          rw [hv2, hv1] at hv
          rw [hmod_step a.val a.isLt] at hv
          split_ifs at hv with h1
          · rw [hmod_step (a.val + 1) h1] at hv; split_ifs at hv <;> omega
          · rw [hmod_step 0 (by omega)] at hv; split_ifs at hv <;> omega
        have hrot3_ne (a : Fin k) : finRotate k (finRotate k (finRotate k a)) ≠ a := fun h => by
          have hv1 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) a
          have hv2 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) (finRotate k a)
          have hv3 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) (finRotate k (finRotate k a))
          have hv := congrArg Fin.val h
          rw [hv3, hv2, hv1] at hv
          rw [hmod_step a.val a.isLt] at hv
          split_ifs at hv with h1
          · rw [hmod_step (a.val + 1) h1] at hv; split_ifs at hv with h2
            · rw [hmod_step (a.val + 2) h2] at hv; split_ifs at hv <;> omega
            · rw [hmod_step 0 (by omega)] at hv; split_ifs at hv <;> omega
          · rw [hmod_step 0 (by omega)] at hv; split_ifs at hv with h2
            · rw [hmod_step 1 h2] at hv; split_ifs at hv <;> omega
            · omega
        exact ⟨s0, by rw [hI_eq, Finset.mem_singleton]; exact hrot_ne z,
          by rw [hI_eq, Finset.mem_singleton]; exact hrot2_ne z,
          by rw [hI_eq, Finset.mem_singleton]; exact hrot3_ne z⟩
    obtain ⟨s0, hs0, hs1, hs2⟩ := hs0_ex
    let i1 := s0; let i2 := finRotate k s0; let i3 := finRotate k (finRotate k s0)
    have hB1 : (nbr i1).val ∈ BoundarySites D := by by_contra h; exact hs0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hB2 : (nbr i2).val ∈ BoundarySites D := by by_contra h; exact hs1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hB3 : (nbr i3).val ∈ BoundarySites D := by by_contra h; exact hs2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hmod_step (n : ℕ) (hn : n < k) : (n + 1) % k = if n + 1 < k then n + 1 else 0 := by
      split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · rw [show n + 1 = k by omega, Nat.mod_self]
    have hi12 : i1 ≠ i2 := fun h => by
      have hv := congrArg Fin.val h; rw [show i2 = finRotate k i1 from rfl, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      rw [hmod_step i1.val i1.isLt] at hv; split_ifs at hv <;> omega
    have hi23 : i2 ≠ i3 := fun h => by
      have hv1 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) i2
      have hv : i2.val = (i2.val + 1) % k := (congrArg Fin.val h).trans hv1
      rw [hmod_step i2.val i2.isLt] at hv
      split_ifs at hv <;> omega
    have hi13 : i1 ≠ i3 := fun h => by
      have hv1 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) i1
      have hv2 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (n := k) i2
      have hv := congrArg Fin.val h; rw [show i3 = finRotate k i2 from rfl, hv2] at hv
      dsimp only [i2] at hv; rw [hv1, hmod_step i1.val i1.isLt] at hv; split_ifs at hv with h1
      · rw [hmod_step (i1.val + 1) h1] at hv; split_ifs at hv <;> omega
      · rw [hmod_step 0 (by omega)] at hv; split_ifs at hv <;> omega
    have hne12 : (nbr i1).val ≠ (nbr i2).val := fun h => hi12 (hnbr_inj (Subtype.ext h))
    have hne23 : (nbr i2).val ≠ (nbr i3).val := fun h => hi23 (hnbr_inj (Subtype.ext h))
    have hne13 : (nbr i1).val ≠ (nbr i3).val := fun h => hi13 (hnbr_inj (Subtype.ext h))
    have hadj12 : VoronoiAdjacent D.center (nbr i1).val (nbr i2).val :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F i1).val hne12 (by rw [hverts i1]; simp) (by rw [hverts i1]; simp [i1, i2])
    have hadj23 : VoronoiAdjacent D.center (nbr i2).val (nbr i3).val :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (F i2).val hne23 (by rw [hverts i2]; simp) (by rw [hverts i2]; simp [i2, i3])
    exact ⟨(nbr i1).val, (nbr i2).val, (nbr i3).val, hB1, hB2, hB3, hne12, hne23, hne13,
      (nbr i1).property, (nbr i2).property, (nbr i3).property, hadj12, hadj23,
      hnot_bdry_pair ⟨(F i1).val, hverts i1⟩, hnot_bdry_pair ⟨(F i2).val, hverts i2⟩⟩

/-- **Unconditional `singlePocket_excised_le_siteDegree_of_d1`** (NO `hClean`, NO `e1 = 0`,
NO `e2 = 0`, NO `a = 0`!). -/
theorem singlePocket_excised_le_siteDegree_of_d1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D)
    (hNoDual : ∀ w ∈ singlePocketSites D \ attachedLeafSites D, ¬ IsDualChordVertex D w) :
    (singlePocketSites D \ attachedLeafSites D).card ≤ siteDegree D v₀ := by
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hhit : ∀ w ∈ singlePocketSites D \ attachedLeafSites D, ∃ j : Fin CR.R, CR.outerCoreApex j = w := by
    intro w hw
    obtain ⟨hwS, hwNL⟩ := Finset.mem_sdiff.mp hw
    have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
    let NSet := neighbors D.center w ∩ deepShellSites D
    have hge2 : 2 ≤ NSet.card := (singlePocket_not_leaf_deepShell_dichotomy D hwS hwNL).resolve_right (hNoDual w hw)
    have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR x y := by
      intro x hx y hy hxy
      have hxw : VoronoiAdjacent D.center x w := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
      have hwy : VoronoiAdjacent D.center w y := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp) hnd
        (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
        (fun i hi h0 hl => by
            have hi1 : i = 1 := by simp at hi hl; omega
            simp [hi1, hwP])
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    have hle2 : NSet.card ≤ 2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
    obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
    have hxE : x ∈ NSet := by rw [hEqXY]; simp
    have hyE : y ∈ NSet := by rw [hEqXY]; simp
    obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
    have hxw : VoronoiAdjacent D.center x w := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
    have hwy : VoronoiAdjacent D.center w y := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hyE).1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, w, y] le_rfl hnd
      (by simpa using hj)
      (fun i hi h0 hl => by have hi1 : i = 1 := by simp at hi hl; omega
                            simp [hi1, hwP])
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    refine ⟨j, ?_⟩
    have hm := hpa.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exfalso; obtain ⟨_, q, hq, ha⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hxE).2
      have hP' : x ∈ pureShellSites D := h ▸ hpa.2
      exact (Finset.mem_filter.mp hP').2 q hq ha
    · exact h
    · exfalso; obtain ⟨_, q, hq, ha⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hyE).2
      have hP' : y ∈ pureShellSites D := h ▸ hpa.2
      exact (Finset.mem_filter.mp hP').2 q hq ha
  have hsub : singlePocketSites D \ attachedLeafSites D ⊆ Finset.univ.image CR.outerCoreApex := fun w hw => by
    obtain ⟨j, hj⟩ := hhit w hw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  rw [← hR]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Unconditional `k* ≥ 6` closures for `d = 1` (NO `hClean`, NO `e1 = 0`, NO `e2 = 0`!). -/
theorem m30_b17_d1_kStar_ge_six_of_a0_c2_0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hNoDual : ∀ w ∈ singlePocketSites D \ attachedLeafSites D, ¬ IsDualChordVertex D w) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocket_excised_le_siteDegree_of_d1 D hT hm30 hd1 hv₀ hNoDual
  have hL0 : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
  rw [hL0, Finset.sdiff_empty] at hle
  change singlePocketCount D ≤ siteDegree D v₀ at hle
  omega

theorem m30_b18_d1_kStar_ge_six_of_a0_c2_0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hd1 : deepCount D = 1)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hNoDual : ∀ w ∈ singlePocketSites D \ attachedLeafSites D, ¬ IsDualChordVertex D w) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocket_excised_le_siteDegree_of_d1 D hT hm30 hd1 hv₀ hNoDual
  have hL0 : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
  rw [hL0, Finset.sdiff_empty] at hle
  change singlePocketCount D ≤ siteDegree D v₀ at hle
  omega

theorem m30_b17_d1_kStar_ge_six_of_a1_c2_0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hNoDual : ∀ w ∈ singlePocketSites D \ attachedLeafSites D, ¬ IsDualChordVertex D w) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocket_excised_le_siteDegree_of_d1 D hT hm30 hd1 hv₀ hNoDual
  have hsub : attachedLeafSites D ⊆ singlePocketSites D := by
    intro x hx
    have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hx).1
    have hP3 := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30
    have hnoD : ∀ z ∈ DeepSites D, ¬ VoronoiAdjacent D.center x z := by
      intro z hz hadj
      -- Attached leaf `x` has `≤ 1` interior neighbor (`p`), and if `p ∈ DeepSites D`, then `p = v₀`,
      -- wait: `x ∈ attachedLeafSites D` in `d=1` has `1` interior neighbor `p`; is `p ∈ deepShellSites D`?
      have hxInt := (Finset.mem_filter.mp hx).2.1
      have hd_eq : DeepSites D = {v₀} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
        have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
        unfold DeepSites; rw [hw, hvw]
      have hz_eq : z = v₀ := Finset.mem_singleton.mp (hd_eq ▸ hz)
      rw [hz_eq] at hadj
      have hsub2 : neighbors D.center x ∩ D.interiorSites = {v₀} := by
        have h1 : v₀ ∈ neighbors D.center x ∩ D.interiorSites :=
          Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀⟩
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun u hu => by
          by_contra hne
          have hpair : ({v₀, u} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact h1
            · rw [Finset.mem_singleton.mp ht']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
      have hex_p : ∃ (p : Fin D.m) (kb : Fin D.B),
          p ∈ D.interiorSites ∧ VoronoiAdjacent D.center x p ∧ VoronoiAdjacent D.center p (D.boundary.owner kb) := by
        rcases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
          ⟨lf, hx', _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _⟩
        · exact ⟨lf.p, lf.k0, lf.p_int,
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
              (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
              (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
        · exact ⟨lf.p, lf.k0, lf.p_int,
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
              (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
              (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
        · exact ⟨lf.p, lf.k0, lf.p_int,
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
              (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
              (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
        · exact ⟨lf.p, lf.k0, lf.p_int,
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
              (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
              (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
      obtain ⟨p, kb, hpI, hxp, hpB⟩ := hex_p
      have hp_eq : p = v₀ := Finset.mem_singleton.mp (hsub2 ▸ Finset.mem_inter.mpr
        ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxp, hpI⟩)
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ (hp_eq ▸ hpB)) (D.boundary.owner_boundary kb)
    have hxP : x ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hxSh, hnoD⟩
    refine Finset.mem_filter.mpr ⟨hxP, fun t ht hadj => ?_⟩
    have hnoP3 : (neighbors D.center x ∩ pureShellSites D).card ≤ 1 := (hP3 x hxP).1
    have ht_eq : neighbors D.center x ∩ pureShellSites D = {t} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩,
        fun u hu => by
          by_contra hne
          have hpair : ({t, u} : Finset _) ⊆ neighbors D.center x ∩ pureShellSites D := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩
            · rw [Finset.mem_singleton.mp hz']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
    have htn : (neighbors D.center t ∩ pureShellSites D).card ≤ 1 := (hP3 t ht).1
    have ht_eq2 : neighbors D.center t ∩ pureShellSites D = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩,
        fun u hu => by
          by_contra hne
          have hpair : ({x, u} : Finset _) ⊆ neighbors D.center t ∩ pureShellSites D := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩
            · rw [Finset.mem_singleton.mp hz']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
    have hmem_dp : ({x, t} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
      Finset.mem_filter.mpr ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x t).mpr hadj,
        x, t, hxP, ht, hadj.1, rfl, ht_eq, ht_eq2⟩
    have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{x, t}, hmem_dp⟩
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  have hc_eq : (singlePocketSites D).card = singlePocketCount D := rfl
  have ha_eq : (attachedLeafSites D).card = attachedLeafCount D := rfl
  rw [hc_eq, ha_eq] at hsd
  omega

/-- Generic open-chain cap record for the zero-overlap potential assembly. -/
structure OCCap (D : RadialStrictVoronoiCover 30 radius) (ln ld bh : Int) where
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  costK : Int
  hBound : (costK : ℝ) / ocK ≤
    (∑ f ∈ faces, faceDef D f) + (∑ j ∈ arc, edgeNet D ln ld bh j)
  hNoDeep : ∀ f ∈ faces, ∀ z ∈ DeepSites D, z ∉ f.val

/-- **Master Zero-Overlap DP Contradiction Lemma**:
given pairwise-disjoint `OCCap`s covering every non-ordinary boundary edge (`singleEar` and `quadCap`)
and avoiding `DeepSites D`, `bgK < ∑ c.costK + starDeficitK (siteDegree D v₀)` is impossible. -/
lemma dp_contradiction_of_caps (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {ln ld bh : Int}
    (hld : 0 < ld) {T : BTree}
    (hBT : checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true)
    (hsp : btreeSplitsLePi T = true)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hk5 : 5 ≤ siteDegree D v₀)
    (caps : List (OCCap D ln ld bh))
    (hpwArc : caps.Pairwise fun c1 c2 => Disjoint c1.arc c2.arc)
    (hpwFac : caps.Pairwise fun c1 c2 => Disjoint c1.faces c2.faces)
    (hCovEars : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k →
      k ∈ caps.foldr (fun c s => c.arc ∪ s) ∅ ∧
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ caps.foldr (fun c s => c.arc ∪ s) ∅)
    (hNoTouch : ∀ k : Fin D.B, k ∉ caps.foldr (fun c s => c.arc ∪ s) ∅ →
      boundaryEdgeFace D k ∉ caps.foldr (fun c s => c.faces ∪ s) ∅)
    (hClear : bgK D.B ln ld bh < (caps.map OCCap.costK).sum + starDeficitK (siteDegree D v₀)) :
    False := by
  let allA : Finset (Fin D.B) := caps.foldr (fun c s => c.arc ∪ s) ∅
  let allF : Finset D.Face := caps.foldr (fun c s => c.faces ∪ s) ∅
  have hmemA {x : Fin D.B} : ∀ cs : List (OCCap D ln ld bh),
      x ∈ cs.foldr (fun c s => c.arc ∪ s) ∅ ↔ ∃ c ∈ cs, x ∈ c.arc := by
    intro cs; induction cs with
    | nil => simp
    | cons c cr ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; constructor
                      · rintro (h | ⟨a, ha, hxa⟩)
                        · exact ⟨c, Or.inl rfl, h⟩
                        · exact ⟨a, Or.inr ha, hxa⟩
                      · rintro ⟨a, rfl | ha, hxa⟩
                        · exact Or.inl hxa
                        · exact Or.inr ⟨a, ha, hxa⟩
  have hmemF {f : D.Face} : ∀ cs : List (OCCap D ln ld bh),
      f ∈ cs.foldr (fun c s => c.faces ∪ s) ∅ ↔ ∃ c ∈ cs, f ∈ c.faces := by
    intro cs; induction cs with
    | nil => simp
    | cons c cr ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; constructor
                      · rintro (h | ⟨a, ha, hxa⟩)
                        · exact ⟨c, Or.inl rfl, h⟩
                        · exact ⟨a, Or.inr ha, hxa⟩
                      · rintro ⟨a, rfl | ha, hxa⟩
                        · exact Or.inl hxa
                        · exact Or.inr ⟨a, ha, hxa⟩
  have hsumA : ∀ cs : List (OCCap D ln ld bh), cs.Pairwise (fun a b => Disjoint a.arc b.arc) →
      (cs.map (fun c => ∑ j ∈ c.arc, edgeNet D ln ld bh j)).sum =
      ∑ j ∈ cs.foldr (fun c s => c.arc ∪ s) ∅, edgeNet D ln ld bh j := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons c cr ih =>
      intro hpw
      obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hpw
      have hd : Disjoint c.arc (cr.foldr (fun a s => a.arc ∪ s) ∅) :=
        Finset.disjoint_left.mpr fun x hx hc => by
          obtain ⟨a, ha, hxa⟩ := (hmemA cr).mp hc
          exact Finset.disjoint_left.mp (hhd a ha) hx hxa
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.sum_union hd, ih htl]
  have hsumF : ∀ cs : List (OCCap D ln ld bh), cs.Pairwise (fun a b => Disjoint a.faces b.faces) →
      (cs.map (fun c => ∑ f ∈ c.faces, faceDef D f)).sum =
      ∑ f ∈ cs.foldr (fun c s => c.faces ∪ s) ∅, faceDef D f := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons c cr ih =>
      intro hpw
      obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hpw
      have hd : Disjoint c.faces (cr.foldr (fun a s => a.faces ∪ s) ∅) :=
        Finset.disjoint_left.mpr fun x hx hc => by
          obtain ⟨a, ha, hxa⟩ := (hmemF cr).mp hc
          exact Finset.disjoint_left.mp (hhd a ha) hx hxa
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.sum_union hd, ih htl]
  have hcaps_lb : ((caps.map OCCap.costK).sum : ℝ) / ocK ≤
      (∑ f ∈ allF, faceDef D f) + (∑ j ∈ allA, edgeNet D ln ld bh j) := by
    have hsum_bd : ∀ cs : List (OCCap D ln ld bh),
        ((cs.map OCCap.costK).sum : ℝ) / ocK ≤
        (cs.map (fun c => ∑ f ∈ c.faces, faceDef D f)).sum +
        (cs.map (fun c => ∑ j ∈ c.arc, edgeNet D ln ld bh j)).sum := by
      intro cs; induction cs with
      | nil => simp
      | cons c cr ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith only [c.hBound, ih]
    have h := hsum_bd caps
    rw [hsumF caps hpwFac, hsumA caps hpwArc] at h; exact h
  let remA : Finset (Fin D.B) := Finset.univ \ allA
  let ordF : Finset D.Face := remA.image (boundaryEdgeFace D)
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hinj_ord : Set.InjOn (boundaryEdgeFace D) (remA : Set (Fin D.B)) := by
    intro k1 hk1 k2 hk2 hEq
    by_contra hne
    have h1 := Finset.mem_sdiff.mp hk1 |>.2
    have h2 := Finset.mem_sdiff.mp hk2 |>.2
    -- Two distinct boundary edges sharing a face `f` imply `k1 = prev k2` or `k2 = prev k1` (raw ear!).
    have h1L := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k1
    have h1R := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k1
    have h2L := hEq ▸ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k2
    have h2R := hEq ▸ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k2
    have hcard3 : (boundaryEdgeFace D k1).val.card = 3 := (boundaryEdgeFace D k1).card
    have hsub : ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} ∪
        {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset (Fin D.m)) ⊆
        (boundaryEdgeFace D k1).val := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hcl := Finset.card_le_card hsub
    have hne1 : D.boundary.owner k1 ≠ D.boundary.owner (D.boundary.next k1) :=
      D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := hB7; omega) k1
    have hne2 : D.boundary.owner k2 ≠ D.boundary.owner (D.boundary.next k2) :=
      D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := hB7; omega) k2
    by_cases hov : D.boundary.owner k2 = D.boundary.owner (D.boundary.next k1)
    · have hk2_eq : k2 = D.boundary.next k1 := D.owner_injective hov
      have hp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2 = k1 := by rw [hk2_eq]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D k1
      exact h1 (hp ▸ (hCovEars k2 (by change boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2) = _; rw [hp]; exact hEq)).2)
    · by_cases hov2 : D.boundary.owner k1 = D.boundary.owner (D.boundary.next k2)
      · have hk1_eq : k1 = D.boundary.next k2 := D.owner_injective hov2
        have hp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1 = k2 := by rw [hk1_eq]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D k2
        exact h2 (hp ▸ (hCovEars k1 (by change boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1) = _; rw [hp]; exact hEq.symm)).2)
      · have hdisj_p : Disjoint ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} : Finset _)
            {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · exact hne (D.owner_injective h)
            · exact hov2 h
            · exact hov h.symm
            · exact hne (D.boundary.next_injective (D.owner_injective h))
        rw [Finset.card_union_of_disjoint hdisj_p, Finset.card_pair hne1, Finset.card_pair hne2] at hcl
        omega
  have hord_lb : 0 ≤ (∑ f ∈ ordF, faceDef D f) + (∑ k ∈ remA, edgeNet D ln ld bh k) := by
    rw [show ∑ f ∈ ordF, faceDef D f = ∑ k ∈ remA, faceDef D (boundaryEdgeFace D k) from
      Finset.sum_image hinj_ord, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun k _ => ordinary_edge_nonneg_of_btree D hT.1 hld hBT hsp k
  let starF : Finset D.Face := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v₀
  have hdisj_allF_ordF : Disjoint allF ordF :=
    Finset.disjoint_right.mpr fun f hf hfa => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
      exact hNoTouch k (Finset.mem_sdiff.mp hk).2 hfa
  have hdisj_allF_starF : Disjoint allF starF :=
    Finset.disjoint_left.mpr fun f hf hs => by
      obtain ⟨c, _, hfc⟩ := (hmemF caps).mp hf
      exact c.hNoDeep f hfc v₀ hv₀ (Finset.mem_filter.mp hs).2
  have hdisj_ordF_starF : Disjoint ordF starF :=
    Finset.disjoint_left.mpr fun f hf hs => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      have hv_in := (Finset.mem_filter.mp hs).2
      have ho_in := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k
      have hne : v₀ ≠ D.boundary.owner k := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v₀).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀)
          (h ▸ D.boundary.owner_boundary k)
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
        (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D k) hne hv_in ho_in))
        (D.boundary.owner_boundary k)
  have hrem_nn : 0 ≤ ∑ f ∈ (Finset.univ : Finset D.Face) \ (allF ∪ ordF ∪ starF), faceDef D f :=
    Finset.sum_nonneg fun f _ => (faceDef_pos D hT.1 f).le
  have hsumF_all : (∑ f ∈ allF, faceDef D f) + (∑ f ∈ ordF, faceDef D f) + (∑ f ∈ starF, faceDef D f) ≤
      ∑ f : D.Face, faceDef D f := by
    have hd12 : Disjoint (allF ∪ ordF) starF := Finset.disjoint_union_left.mpr ⟨hdisj_allF_starF, hdisj_ordF_starF⟩
    have hun := Finset.sum_union hd12 (f := faceDef D)
    rw [Finset.sum_union hdisj_allF_ordF] at hun
    have hsplit := Finset.sum_sdiff (Finset.subset_univ (allF ∪ ordF ∪ starF)) (f := faceDef D)
    linarith only [hun, hsplit, hrem_nn]
  have hsumA_all : (∑ j ∈ allA, edgeNet D ln ld bh j) + (∑ k ∈ remA, edgeNet D ln ld bh k) =
      ∑ k : Fin D.B, edgeNet D ln ld bh k := by
    simp [remA]
  have hstar_lt := starDeficitK_lt_sum_faceDef D hT.1 hv₀ hk5
  have hglob := global_potential_le_bgK D hT hm30 (ln := ln) (ld := ld) (bh := bh) hld
  have hclearR : (bgK D.B ln ld bh : ℝ) / ocK <
      ((caps.map OCCap.costK).sum : ℝ) / ocK + (starDeficitK (siteDegree D v₀) : ℝ) / ocK := by
    rw [← add_div, ← Int.cast_add]; exact div_lt_div_of_pos_right (Int.cast_lt.mpr hClear) ocK_posR
  linarith only [hcaps_lb, hord_lb, hsumF_all, hsumA_all, hstar_lt, hglob, hclearR]

/-- Master Green's-theorem bridge from ANY open-chain face set `F_cap` (with `h` CCW outer
boundary edges starting at `k0` and an `m`-step reversed inner chain `ws` from `O_h` back to `O_0`)
to `cap_row_algebra_bound`. -/
lemma occap_of_open_chain (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
    (k0 : Fin D.B) (hAct : ℕ) (hh_ge : row.2.1 ≤ hAct) (hh_le_B : hAct ≤ D.B)
    (F_cap : Finset D.Face) (hF_ge : hAct + row.2.2.1 + 2 * row.2.2.2.1 - 2 ≤ F_cap.card)
    (hNoDeep : ∀ f ∈ F_cap, ∀ z ∈ DeepSites D, z ∉ f.val)
    (ws : List (Fin D.m)) (hwlen : ws.length = row.2.2.1 + 1)
    (hw_head : ws.head? = some (D.boundary.owner k0))
    (hw_last : ws.getLast? = some (D.boundary.owner (ownerStep D hAct k0)))
    (hw_adj : ∀ i : ℕ, (hi : i + 1 < ws.length) →
      VoronoiAdjacent D.center (ws[i]'(by omega)) (ws[i + 1]'hi))
    (hdir_eq : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D F_cap =
      (Finset.univ.image fun j : Fin hAct =>
        (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0))) ∪
      (Finset.univ.image fun i : Fin row.2.2.1 =>
        (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hdisj_dir : Disjoint
      (Finset.univ.image fun j : Fin hAct =>
        (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0)))
      (Finset.univ.image fun i : Fin row.2.2.1 =>
        (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hinj_chain : Function.Injective (fun i : Fin row.2.2.1 =>
      (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hrow_eta0 : row.2.2.2.2.2.2.1 = 0)
    (hd_lt_pi : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi)
    (hd_cap : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤ (row.2.2.2.2.2.1 : ℝ) / ocK)
    (hd_mode : (row.2.2.2.2.2.2.2.1 = false →
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          (row.2.2.2.2.1 : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0) +
            scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ∧
      (row.2.2.2.2.2.2.2.1 = true → ∃ t2 d02 : ℝ,
        0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0)) +
            2 * ((row.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius))
    (hRev : Bool)
    (hRev_false : hRev = false) :
    ∃ C : OCCap D ln ld bh,
      C.arc = Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0) ∧
      C.faces = F_cap ∧
      C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have _ := hRev_false
  have hu := upperRadius_pos
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  let arc : Finset (Fin D.B) := Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0)
  have harc_inj : Function.Injective (fun j : Fin hAct => ownerStep D j.val k0) := fun a b hab => by
    dsimp only at hab
    rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hab)
  have hbd_inj : Function.Injective (fun j : Fin hAct =>
      (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0))) :=
    fun a b hab => harc_inj (D.owner_injective (congrArg Prod.fst hab))
  have hgreen := sum_faces_scaledFaceArea_eq_directedBoundary D hU F_cap
  rw [hdir_eq, Finset.sum_union hdisj_dir, Finset.sum_image (fun a _ b _ h => hbd_inj h),
      Finset.sum_image (fun a _ b _ h => hinj_chain h)] at hgreen
  have hsec_sum : ∑ j : Fin hAct, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
        (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) k0))) / 2 =
      ∑ j ∈ arc, scaledSectorArea D j := by
    rw [Finset.sum_image (fun a _ b _ h => harc_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : ownerStep D (j.val + 1) k0 = D.boundary.next (ownerStep D j.val k0) := by
      unfold ownerStep; rw [Function.iterate_succ_apply']
    rw [hstep, scaledSectorArea_eq_half_cross' D hU]
  let sc (v : Fin D.m) : Point := ((scaledCenter D v).1 / upperRadius, (scaledCenter D v).2 / upperRadius)
  have hsc_cross (a b : Fin D.m) :
      cross (scaledCenter D a) (scaledCenter D b) / 2 / upperRadius ^ 2 = cross (sc a) (sc b) / 2 := by
    dsimp [sc, cross]; field_simp [hu.ne']
  have hsc_step_le (a b : Fin D.m) (hab : VoronoiAdjacent D.center a b) :
      sqNorm (vsub (sc b) (sc a)) / 4 ≤ 1 := by
    have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hab
    have heq : sqNorm (vsub (sc b) (sc a)) = sqDist (scaledCenter D a) (scaledCenter D b) / upperRadius ^ 2 := by
      dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq]; rw [div_le_one (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (sq_pos_of_pos hu)]; linarith only [hsq]
  set t0 := scaledFootprintHalfAngle D (D.boundary.owner k0)
  set tm := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))
  set d := ∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)
  have ht0 := scaledFootprintHalfAngle_mem D hU k0; rw [alphaMax_Q0_eq] at ht0
  have htm := scaledFootprintHalfAngle_mem D hU (ownerStep D hAct k0); rw [alphaMax_Q0_eq] at htm
  have hs0 : scaledNormRadius D (D.boundary.owner k0) = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU k0
  have hsm : scaledNormRadius D (D.boundary.owner (ownerStep D hAct k0)) = radialRho upperRadius tm := scaledNormRadius_eq_radialRho D hU _
  have hch_ang := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  have hd0 : 0 ≤ d := hch_ang.2.2.1
  have hd_pi : d ≤ Real.pi := hch_ang.2.2.2
  have hsum_sec : (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 =
      (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d + (∑ j ∈ arc, edgeNet D ln ld bh j) - (hAct : ℝ) * ((bh : ℝ) / ocK) := by
    have he : ∑ j ∈ arc, edgeNet D ln ld bh j =
        (hAct : ℝ) * ((bh : ℝ) / ocK) + (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 -
          (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d := by
      unfold edgeNet
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_image_of_injective _ harc_inj, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum,
          Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h),
          Finset.sum_image (f := fun j : Fin D.B => scaledPolarGap D j) (fun a _ b _ h => harc_inj h)]
    have hsum_eq : ∑ j ∈ arc, scaledSectorArea D j = ∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0) :=
      Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h)
    rw [hsum_eq] at he ⊢
    rw [he]; rw [show (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) / upperRadius ^ 2 =
      (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) * upperRadius⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]]; ring
  have hsum_f : (∑ f ∈ F_cap, faceDef D f) =
      (F_cap.card : ℝ) * A0 - (∑ f ∈ F_cap, scaledFaceArea D f) / upperRadius ^ 2 := by
    unfold faceDef; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  have hchord_eq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) / 4 =
      (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
        2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4 := by
    have heq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) =
        sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D hAct k0))) / upperRadius ^ 2 := by
      dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    have hs := scaled_sqDist_div_four_U_sq D (D.boundary.owner k0) (D.boundary.owner (ownerStep D hAct k0))
    rw [heq, div_div, show upperRadius ^ 2 * 4 = 4 * upperRadius ^ 2 by ring, hs, hs0, hsm, hch_ang.1]
  have hcr_ends : cross (sc (D.boundary.owner k0)) (sc (D.boundary.owner (ownerStep D hAct k0))) / 2 =
      radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 := by
    rw [← hsc_cross, hch_ang.2.1, hs0, hsm]
  -- Split `m ∈ {1, 2, 3}` (note `checkCapCertRow` enforces `ws.length = m + 1`).
  have hmk_chain : ∃ vs : List Point, vs.length = row.2.2.1 ∧
      (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
      (∀ v0 vr, vs = v0 :: vr →
        sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
          (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
            2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
      (∑ i : Fin row.2.2.1, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
        -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
    have hmk : ∀ (m0 : ℕ) (wl : List (Fin D.m)) (_hm_eq : m0 = row.2.2.1) (hwl : wl.length = m0 + 1),
        wl.head? = some (D.boundary.owner k0) → wl.getLast? = some (D.boundary.owner (ownerStep D hAct k0)) →
        (∀ i : ℕ, (hi : i + 1 < wl.length) → VoronoiAdjacent D.center (wl[i]'(by omega)) (wl[i + 1]'hi)) →
        ∃ vs : List Point, vs.length = m0 ∧ (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
          (∀ v0 vr, vs = v0 :: vr → sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
            (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 - 2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
          (∑ i : Fin m0, cross (scaledCenter D (wl[i.val + 1]'(by omega))) (scaledCenter D (wl[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
            -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
      intro m0 wl hm_eq hwl hwh hwlast hwadj
      match m0, wl with
      | 1, [a0, a1] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha1 : a1 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        have h01 : VoronoiAdjacent D.center a0 a1 := hwadj 0 (by simp)
        refine ⟨[vsub (sc a1) (sc a0)], rfl, by intro v hv; simp at hv; subst hv; exact hsc_step_le _ _ h01,
          by intro v0 vr h; cases h; simpa [ha0, ha1] using hchord_eq, ?_⟩
        rw [Fin.sum_univ_one]
        have hc := chain_cross_sum_m1 (sc a0) (sc a1)
        have hdiv : cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = _
        rw [hdiv, hc, ha0, ha1, hcr_ends]
      | 2, [a0, a1, a2] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha2 : a2 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        have h01 : VoronoiAdjacent D.center a0 a1 := hwadj 0 (by simp)
        have h12 : VoronoiAdjacent D.center a1 a2 := hwadj 1 (by simp)
        refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1)], rfl,
          by intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact hsc_step_le _ _ (by assumption),
          by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
             have hvsum : ((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1,
                 (vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) = vsub (sc a2) (sc a0) := by
               dsimp [vsub]; ext <;> ring
             rw [hvsum, ha0, ha2]; exact hchord_eq, ?_⟩
        rw [Fin.sum_univ_two, add_div]
        have hc := chain_cross_sum_m2 (sc a0) (sc a1) (sc a2)
        have hd1 : cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        have hd2 : cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = _
        rw [hd1, hd2, show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) =
            -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2) by ring, hc, ha0, ha2, hcr_ends]
      | 3, [a0, a1, a2, a3] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha3 : a3 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        have h01 : VoronoiAdjacent D.center a0 a1 := hwadj 0 (by simp)
        have h12 : VoronoiAdjacent D.center a1 a2 := hwadj 1 (by simp)
        have h23 : VoronoiAdjacent D.center a2 a3 := hwadj 2 (by simp)
        refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1), vsub (sc a3) (sc a2)], rfl,
          by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> exact hsc_step_le _ _ (by assumption),
          by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
             have hvsum : (((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1) + (vsub (sc a3) (sc a2)).1,
                 ((vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) + (vsub (sc a3) (sc a2)).2) = vsub (sc a3) (sc a0) := by
               dsimp [vsub]; ext <;> ring
             rw [hvsum, ha0, ha3]; exact hchord_eq, ?_⟩
        rw [Fin.sum_univ_three, add_div, add_div]
        have hc := chain_cross_sum_m3 (sc a0) (sc a1) (sc a2) (sc a3)
        have hd1 : cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        have hd2 : cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        have hd3 : cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = -(cross (sc a2) (sc a3) / 2) := by
          rw [hsc_cross]; dsimp [cross]; ring
        change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = _
        rw [hd1, hd2, hd3, show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) + -(cross (sc a2) (sc a3) / 2) =
            -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2 + cross (sc a2) (sc a3) / 2) by ring, hc, ha0, ha3, hcr_ends]
      | 0, _ | _ + 4, _ =>
        exfalso; unfold checkCapRowMeta at hmeta
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
        rcases hmeta with ⟨⟨⟨⟨⟨hm13, _⟩, _⟩, _⟩, _⟩, _⟩
        rw [← hm_eq] at hm13; omega
      | 1, [] | 1, [_] | 1, _ :: _ :: _ :: _ => simp at hwl
      | 2, [] | 2, [_] | 2, [_, _] | 2, _ :: _ :: _ :: _ :: _ => simp at hwl
      | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _] | 3, _ :: _ :: _ :: _ :: _ :: _ => simp at hwl
    exact hmk row.2.2.1 ws rfl hwlen hw_head hw_last hw_adj
  obtain ⟨vs, hvlen, hv_le, hv_sum, hchain_area⟩ := hmk_chain
  have halg := cap_row_algebra_bound hrow hmeta hld hh_ge hAbh_nn hF_ge ht0.1 ht0.2 htm.1 htm.2
    hd0 hd_pi hd_cap hd_mode hvlen hv_le hv_sum ⟨fun _ => le_rfl, fun h1 => by omega⟩
  dsimp only at halg
  have hpot : (F_cap.card : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) + 0 -
      ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 -
        polyAreaV vs) =
      (∑ f ∈ F_cap, faceDef D f) + (∑ j ∈ arc, edgeNet D ln ld bh j) := by
    have hsec_eq : (∑ j : Fin hAct, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0))) (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) k0))) / 2) / upperRadius ^ 2 =
        (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 := by rw [hsec_sum]
    rw [hsum_f, hgreen, add_div, hsec_eq, hsum_sec, hchain_area]
    dsimp only [d]; ring
  exact ⟨⟨arc, F_cap, row.2.2.2.2.2.2.2.2.2.2.2.2.2, by linarith only [halg, hpot], hNoDeep⟩, rfl, rfl, rfl⟩


/-! ### Section 2.3B: Concrete `OCCap` Builders (`e1`, `e2`, `a2`, `a3`, `a_e1_3`),
Outer-Deficit Degree Caps (`M3` + `B=17,18`), and `OO`-Chord Classification -/

/-- Convenience lookup of a certified row by name in `ocCapCerts_*` or `ocCapMidCerts_*`. -/
lemma capRow_lookup {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hall : rows.all (checkCapCertRow ln ld bh) = true)
    (hmeta_all : rows.all checkCapRowMeta = true)
    {name : String}
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hf : rows.find? (fun r => r.1 == name) = some row) :
    checkCapCertRow ln ld bh row = true ∧ checkCapRowMeta row = true ∧
      capCostOf rows name = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have hm : row ∈ rows := List.mem_of_find?_eq_some hf
  exact ⟨List.all_eq_true.mp hall row hm, List.all_eq_true.mp hmeta_all row hm,
    by simp [capCostOf, hf]⟩

/-- Symmetric `checkWE1_sound` wrapper (also accepts `t0, tm` swapped when the ear/quadCap
lies at the RIGHT end of the cap arc!). -/
lemma checkWE1_sound_sym {ln ld : Int} {hOrd : Nat} {dcapK xlo wHi : Int}
    (hchk : checkWE1 ln ld (hOrd : Int) dcapK xlo wHi = true)
    (hOrd1 : (1 : Int) ≤ (hOrd : Int)) (hdcap_pi : dcapK ≤ ncPiLoK - 1)
    {t0 tm d : ℝ} (ht0 : 0 ≤ t0) (ht0a : t0 ≤ Real.arcsin upperRadius)
    (htm : 0 ≤ tm) (htma : tm ≤ Real.arcsin upperRadius)
    (hd0 : 0 ≤ d) (hd_cap : d ≤ (dcapK : ℝ) / ocK)
    (hcond : (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius t0 ^ 2 + radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        d ≤ d02 + t2 + tm + 2 * ((hOrd : ℝ) - 1) * Real.arcsin upperRadius) ∨
      (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius tm ^ 2 + radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius tm * radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        d ≤ d02 + t2 + t0 + 2 * ((hOrd : ℝ) - 1) * Real.arcsin upperRadius)) :
    let s0 := radialRho upperRadius t0
    let sm := radialRho upperRadius tm
    (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - s0 * sm * Real.sin d / 2 -
      ((xlo : ℝ) / ocK) * ((s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d) / 4) ≤ (wHi : ℝ) / ocK := by
  intro s0 sm
  rcases hcond with ⟨t2, d02, h1, h2, h3, h4, h5, h6⟩ | ⟨t2, d02, h1, h2, h3, h4, h5, h6⟩
  · exact checkWE1_sound hchk hOrd1 hdcap_pi ht0 ht0a h1 h2 htm htma hd0 hd_cap h5 h6 h3 h4
  · have h := checkWE1_sound hchk hOrd1 hdcap_pi htm htma h1 h2 ht0 ht0a hd0 hd_cap h5 h6 h3 h4
    have h1' : sm * s0 * Real.sin d / 2 = s0 * sm * Real.sin d / 2 := by ring
    have h2' : sm ^ 2 + s0 ^ 2 - 2 * sm * s0 * Real.cos d = s0 ^ 2 + sm ^ 2 - 2 * s0 * sm * Real.cos d := by ring
    dsimp only at h; dsimp only [s0, sm] at h1' h2' ⊢; rw [h1', h2'] at h; exact h

/-- Two consecutive boundary edges around `k` satisfy `gap(k) + ... ≤ (h - 1) * B2 + t0 + th`. -/
lemma chain_gap_le_ordinary (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k0 : Fin D.B) {h : ℕ} (hh1 : 1 ≤ h) :
    (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) ≤
      (((h - 1 : ℕ) : ℝ) * (ncB2 : ℝ)) / ocK +
        scaledFootprintHalfAngle D (D.boundary.owner k0) +
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D h k0)) := by
  have hc := ncConsts_sound
  have ha_le : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := hc.2.2.2.2.2.2.2.2.1
  have hB2_eq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by
    dsimp [ncB2]; rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
  have htel : ∀ r : ℕ, 1 ≤ r →
      (∑ j : Fin r, scaledPolarGap D (ownerStep D j.val k0)) ≤
        (((r - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius)) +
          scaledFootprintHalfAngle D (D.boundary.owner k0) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D r k0)) := by
    intro r; induction r with
    | zero => intro h0; omega
    | succ m ih =>
      intro _
      by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
        rw [Fin.sum_univ_one]; change scaledPolarGap D (ownerStep D 0 k0) ≤ _
        have h1 : ownerStep D 0 k0 = k0 := rfl
        have h2 : ownerStep D 1 k0 = D.boundary.next k0 := rfl
        rw [h1, h2]; exact (lemma_B3_scaled D hU k0).2
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hih := ih (by omega)
        have hb3 := (lemma_B3_scaled D hU (ownerStep D m k0)).2
        have hst : D.boundary.next (ownerStep D m k0) = ownerStep D (m + 1) k0 := by
          unfold ownerStep; rw [Function.iterate_succ_apply']
        rw [hst] at hb3
        have htm := (scaledFootprintHalfAngle_mem D hU (ownerStep D m k0)).2
        rw [alphaMax_Q0_eq] at htm
        have hsub : ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hsub]; linarith only [hih, hb3, htm]
  have h1 := htel h hh1
  have h2 : (((h - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius)) ≤ (((h - 1 : ℕ) : ℝ) * (ncB2 : ℝ)) / ocK := by
    rw [mul_div_assoc, hB2_eq]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha_le]) (Nat.cast_nonneg _)
  linarith only [h1, h2]

/-- Standalone single-ear `OCCap` (`"e1"`): covers `{prev k, k}` and `{boundaryEdgeFace D k, rawEarBackFace D hk.1}`. -/
lemma make_ear_cap (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
    (hspec_row : row.2.1 = 2 ∧ row.2.2.1 = 1 ∧ row.2.2.2.1 = 0 ∧ row.2.2.2.2.1 = ncB2 ∧
      row.2.2.2.2.2.1 = ocBetaHiK ∧ row.2.2.2.2.2.2.1 = 1 ∧ row.2.2.2.2.2.2.2.1 = false ∧
      row.2.2.2.2.2.2.2.2.2.1 = [500000])
    {k : Fin D.B} (hk : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k)
    (hBack_noDeep : ∀ z ∈ DeepSites D, z ∉ (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hk.1).val) :
    ∃ C : OCCap D ln ld bh,
      C.arc = {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} ∧
      C.faces = {boundaryEdgeFace D k, DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hk.1} ∧
      C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have hU := hT.1; have hu := upperRadius_pos; have hc := ncConsts_sound; have hK := ocK_posR
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  let k0 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k
  let fE := boundaryEdgeFace D k
  let fB := DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hk.1
  have hbf_spec := (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hk.1).choose_spec
  have hne_EB : fE ≠ fB := hbf_spec.1.symm
  have hprev_ne : k0 ≠ k := fun h => by
    have h1 : ownerStep D 1 k0 = k0 := by
      change D.boundary.next k0 = k0; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev, h]
    rw [ownerStep_eq_bs] at h1
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp
      ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero D k0).trans h1.symm)
    omega
  have hst1 : ownerStep D 1 k0 = k := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D k
  have hst2 : ownerStep D 2 k0 = D.boundary.next k := by
    change D.boundary.next (D.boundary.next k0) = _
    rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
  have hne02 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 2 k0) := by
    have hsh := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (r := 0) (s := 2) (by omega) (by omega)
    rw [← ownerStep_eq_bs, ← ownerStep_eq_bs] at hsh
    exact D.owner_injective.ne (hsh.not.mpr (by decide))
  have hadj_ch : VoronoiAdjacent D.center (D.boundary.owner k0) (D.boundary.owner (ownerStep D 2 k0)) :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D fB hne02 hbf_spec.2.1 (hst2 ▸ hbf_spec.2.2)
  set d := ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k0)
  have hd_eq : d = scaledPolarGap D k0 + scaledPolarGap D k := by
    dsimp only [d]; rw [Fin.sum_univ_two]; change scaledPolarGap D k0 + scaledPolarGap D (ownerStep D 1 k0) = _; rw [hst1]
  have hd_beta : d ≤ 2 * Real.arcsin (1 / M0) := by
    have hd_lt_pi : d < Real.pi := by
      have hg := chain_gap_le_ordinary D hU k0 (h := 2) (by decide)
      have ha1 := (scaledFootprintHalfAngle_mem D hU k0).2; rw [alphaMax_Q0_eq] at ha1
      have ha2 := (scaledFootprintHalfAngle_mem D hU (ownerStep D 2 k0)).2; rw [alphaMax_Q0_eq] at ha2
      have hα1 := ha1.trans hc.2.2.2.2.2.2.2.2.1
      have hα2 := ha2.trans hc.2.2.2.2.2.2.2.2.1
      have hpi := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hnum : ((ncB2 : ℝ) / ocK) + 2 * ((ocAlphaHiK : ℝ) / ocK) < (ncPiLoK : ℝ) / ocK := by
        norm_num [ncB2, ocAlphaHiK, ncPiLoK, ocK]
      have hg' : d ≤ (ncB2 : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 k0)) := by
        simpa only [Nat.reduceSub, Nat.cast_one, one_mul] using hg
      linarith only [hg', hα1, hα2, hpi, hnum]
    have hch := chain_polar_cross_and_angle D hU k0 hd_lt_pi
    have hdist : length (vsub (scaledCenter D (D.boundary.owner (ownerStep D 2 k0)))
        (scaledCenter D (D.boundary.owner k0))) ≤ 2 * ((1 : ℕ) : ℝ) * upperRadius := by
      have := scaled_voronoiAdjacent_length_lt' D hU hadj_ch
      rw [Nat.cast_one]; linarith only [this]
    have hM1 : ((1 : ℕ) : ℝ) ≤ M0 := by rw [Nat.cast_one]; unfold M0; linarith only [Q0_gt_four]
    have hle := owner_angle_le_two_arcsin_of_dist D hU (ka := k0) (kb := ownerStep D 2 k0) (m := 1) hdist hM1
    simpa only [hch.1, Nat.cast_one] using hle
  have hd_cap : d ≤ (ocBetaHiK : ℝ) / ocK := hd_beta.trans hc.2.2.2.2.2.2.2.2.2.1
  have hd_pi : d ≤ Real.pi :=
    hd_cap.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr (by decide : ocBetaHiK ≤ ncPiLoK)) hK.le).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd_lt_pi : d < Real.pi :=
    hd_cap.trans_lt ((div_lt_div_of_pos_right (Int.cast_lt.mpr (by decide : ocBetaHiK < ncPiLoK)) hK).trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le
  set t0 := scaledFootprintHalfAngle D (D.boundary.owner k0)
  set tm := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 k0))
  have ht0 := scaledFootprintHalfAngle_mem D hU k0; rw [alphaMax_Q0_eq] at ht0
  have htm := scaledFootprintHalfAngle_mem D hU (ownerStep D 2 k0); rw [alphaMax_Q0_eq] at htm
  have hdm_ok : d ≤ (ncB2 : ℝ) / ocK + t0 + tm := by
    simpa only [Nat.reduceSub, Nat.cast_one, one_mul] using chain_gap_le_ordinary D hU k0 (h := 2) (by decide)
  have hch_ang := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  have hs0 : scaledNormRadius D (D.boundary.owner k0) = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU k0
  have hsm : scaledNormRadius D (D.boundary.owner (ownerStep D 2 k0)) = radialRho upperRadius tm := scaledNormRadius_eq_radialRho D hU _
  let sc (v : Fin D.m) : Point := ((scaledCenter D v).1 / upperRadius, (scaledCenter D v).2 / upperRadius)
  let v0 := vsub (sc (D.boundary.owner (ownerStep D 2 k0))) (sc (D.boundary.owner k0))
  have hv_le : sqNorm v0 / 4 ≤ 1 := by
    have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hadj_ch
    have heq : sqNorm v0 = sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k0))) / upperRadius ^ 2 := by
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_le_one (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (sq_pos_of_pos hu)]; linarith only [hsq]
  have hv_sum : sqNorm v0 / 4 =
      (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
        2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4 := by
    have heq : sqNorm v0 = sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k0))) / upperRadius ^ 2 := by
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_div, show upperRadius ^ 2 * 4 = 4 * upperRadius ^ 2 by ring,
        scaled_sqDist_div_four_U_sq, hs0, hsm, hch_ang.1]
  have he_bd : ((500000 : Int) : ℝ) / ocK * (sqNorm v0 / 4) - faceDef D fB ≤
      ((lookupUCertE 500000).getD 0 : ℝ) / ocK := by
    have hlu : lookupUCertE 500000 = some 447601 := by decide +kernel
    rw [hlu, Option.getD_some]
    have hsound := lookupUCertE_sound hlu (e := Real.sqrt (sqNorm v0 / 4))
      (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hv_le)
    have hcap := DiskCovering.N30.Lower.Residual.Frontend.Realization.scaledFaceArea_div_U_sq_le_capFn D hU fB hne02 hbf_spec.2.1 (hst2 ▸ hbf_spec.2.2)
    have hsq_eq : 4 * Real.sqrt (sqNorm v0 / 4) ^ 2 =
        sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k0))) / upperRadius ^ 2 := by
      rw [Real.sq_sqrt (by dsimp [sqNorm]; positivity)]
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    have hf_ub : scaledFaceArea D fB / upperRadius ^ 2 ≤ fTri (Real.sqrt (sqNorm v0 / 4)) := by
      rw [← fTri_eq_capFn (Real.sqrt_nonneg _), hsq_eq]; exact hcap
    rw [Real.sq_sqrt (by dsimp [sqNorm]; positivity)] at hsound
    unfold faceDef; linarith only [hsound, hf_ub]
  rcases hspec_row with ⟨hr_h, hr_m, hr_s, hr_dm, hr_dcap, hr_e0, hr_ue, hr_xs⟩
  have halg := cap_row_algebra_bound hrow hmeta hld (hAct := 2) (by omega) hAbh_nn
    (F_act := 1) (by omega) ht0.1 ht0.2 htm.1 htm.2 hd0 hd_pi
    (by rw [hr_dcap]; exact hd_cap)
    ⟨fun _ => by rw [hr_dm]; exact hdm_ok, fun h1 => by rw [hr_ue] at h1; cases h1⟩
    (vs := [v0]) (by simp [hr_m]) (by intro v hv; simp at hv; subst hv; exact hv_le)
    (by intro v0' vr h; cases h; simpa using hv_sum)
    (extra := faceDef D fB)
    ⟨fun h0 => by omega, fun _ x0 hxs v0' hvv => by
      rw [hr_xs] at hxs; cases hxs; cases hvv; exact he_bd⟩
  dsimp only at halg
  have htel := DiskCovering.N30.Lower.Residual.Frontend.Realization.raw_ear_sector_telescope D hU hk.1
  have hpot : (1 : ℝ) * A0 + (2 : ℝ) * ((bh : ℝ) / ocK) + faceDef D fB -
      ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 -
        polyAreaV [v0]) =
      (∑ f ∈ ({fE, fB} : Finset D.Face), faceDef D f) +
      (∑ j ∈ ({k0, k} : Finset (Fin D.B)), edgeNet D ln ld bh j) := by
    rw [Finset.sum_pair hne_EB, Finset.sum_pair hprev_ne]
    unfold edgeNet faceDef
    have hcr : (scaledSectorArea D k0 + scaledSectorArea D k - scaledFaceArea D fE) / upperRadius ^ 2 =
        radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 := by
      rw [htel, ← hst2, hch_ang.2.1, hs0, hsm]
    have hpa0 : polyAreaV [v0] = 0 := rfl
    rw [hpa0]
    have h1 : (scaledSectorArea D k0 + scaledSectorArea D k - scaledFaceArea D fE) / upperRadius ^ 2 =
        scaledSectorArea D k0 / upperRadius ^ 2 + scaledSectorArea D k / upperRadius ^ 2 -
        scaledFaceArea D fE / upperRadius ^ 2 := by ring
    have hq : (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d =
        (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * scaledPolarGap D k0 + (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * scaledPolarGap D k := by
      rw [hd_eq]; ring
    linarith only [hcr, h1, hq]
  refine ⟨⟨{k0, k}, {fE, fB}, row.2.2.2.2.2.2.2.2.2.2.2.2.2, by linarith only [halg, hpot], ?_⟩, rfl, rfl, rfl⟩
  intro f hf z hz
  rcases Finset.mem_insert.mp hf with rfl | hfb
  · intro hz_in
    have hne : D.boundary.owner k ≠ z := fun h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
        (h ▸ D.boundary.owner_boundary k)
    exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D (D.boundary.owner k)).mp
      (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz
        (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D fE hne (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k) hz_in).symm)
      (D.boundary.owner_boundary k)
  · rw [Finset.mem_singleton.mp hfb]; exact hBack_noDeep z hz

/-- Helper: every `SOO` back face `fB` of a standalone single ear `k` contains `O_{k-1}, O_{k+1}`
and its 3rd vertex `s` is NOT in `DeepSites D` (it is adjacent to `O_{k-1}`!). -/
lemma rawEarBackFace_noDeep (D : RadialStrictVoronoiCover 30 radius)
    {k : Fin D.B} (hk : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k) :
    ∀ z ∈ DeepSites D, z ∉ (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hk).val := by
  intro z hz hz_in
  have hsp := (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hk).choose_spec
  have hne : z ≠ D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
      (h ▸ D.boundary.owner_boundary _)
  exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
    (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz
      (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D hk) hne hz_in hsp.2.1))
    (D.boundary.owner_boundary _)

/-- **Sharp `siteDegree D z < exDeg` from ANY `outerDeficitSingleTangentRows` row**
(handles `(18, 2) -> k* ≤ 8`, `(18, 3) -> k* ≤ 7`, `(19, 1) -> k* ≤ 7`, `(19, 2) -> k* ≤ 7`,
NOT limited to the 8 rows in `deepStarRowsU30`!). -/
theorem deep_star_deg_cap_of_singleTangentRow (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D)
    {B e : Nat} {zrN zrD zcN zcD d0N d0D d1N d1D duN duD : Int}
    (hRow : (B, e, zrN, zrD, zcN, zcD, d0N, d0D, d1N, d1D, duN, duD) ∈ DiskCovering.N30.Lower.Residual.Frontend.Realization.outerDeficitSingleTangentRows)
    (hB : D.B = B) (he : singleEarCount D = e) (hm30 : D.m = 30)
    {exDeg : Nat} (hk6 : 6 ≤ exDeg)
    (hchk : duD * (2 * starDeficitK exDeg) > duN * ocK ∧ 0 < duD) :
    ∀ z ∈ DeepSites D, siteDegree D z < exDeg := by
  have hdef := DiskCovering.N30.Lower.Residual.Frontend.Realization.innerAreaDeficit_le_of_singleTangentRow D hT hClean hRow hB he
  simp only [hm30, show ¬ (30 = 29) by decide, ↓reduceIte, sub_zero] at hdef
  have hduD : (0 : ℝ) < (duD : ℝ) := by exact_mod_cast hchk.2
  have hstrict : (duN : ℝ) / (duD : ℝ) < 2 * starDeficit exDeg := by
    have h1 : (duN : ℝ) / (duD : ℝ) < 2 * ((starDeficitK exDeg : ℝ) / ocK) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hduD ocK_posR]
      have hcast := Int.cast_lt (R := ℝ).mpr hchk.1
      push_cast at hcast; linarith only [hcast]
    exact h1.trans_le (by linarith only [starDeficitK_le (k := exDeg) (by omega)])
  intro z hz
  by_contra hge; push Not at hge
  have hlb := DiskCovering.N30.Lower.Residual.Frontend.Realization.two_mul_deep_star_deficit_le_innerAreaDeficit D hz hk6 hge
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith only [hdef, hlb, hstrict, hρ2]

/-- **`M3` (`B = 19, d = 1`, nonclean): `a = 0 ∧ c2 = 0 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 7`!** -/
theorem m3_b19_d1_nonclean_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hNc : RegimeD1Nonclean D) (hB19 : D.B = 19) :
    attachedLeafCount D = 0 ∧ doublePocketCount D = 0 ∧
    (∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 7) := by
  have hm30 : D.m = 30 := hNc.1
  have ha0 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.b19_attachedLeafCount_eq_zero_of_cover D hT hm30 hB19
  have hc20 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.b19_doublePocketCount_eq_zero_of_cover D hT hm30 hB19
  refine ⟨ha0, hc20, ?_⟩
  rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hClean, hq0, hB⟩ | ⟨h18, _⟩
  · have he1_le2 : singleEarCount D ≤ 2 := by
      rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ <;> omega
    have he1_pos : singleEarCount D = 1 ∨ singleEarCount D = 2 := by
      rcases hNc.2.2.1 with h1 | h2 | h3 <;> omega
    intro v₀ hv₀
    rcases he1_pos with he1 | he1
    · have hlt := deep_star_deg_cap_of_singleTangentRow D hT hClean
        (B := 19) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
        (d0N := 338) (d0D := 1000) (d1N := 417) (d1D := 1000) (duN := 5) (duD := 4)
        (by decide) hB19 he1 hm30 (exDeg := 8) (by decide) (by decide +kernel) v₀ hv₀
      omega
    · have hlt := deep_star_deg_cap_of_singleTangentRow D hT hClean
        (B := 19) (e := 2) (zrN := 220) (zrD := 100) (zcN := 365) (zcD := 100)
        (d0N := 347) (d0D := 1000) (d1N := 469) (d1D := 1000) (duN := 7) (duD := 10)
        (by decide) hB19 he1 hm30 (exDeg := 8) (by decide) (by decide +kernel) v₀ hv₀
      omega
  · omega

/-- Unconditional deep-star degree upper bounds for `B = 18, e1 ∈ {2, 3}` (plus `B = 17, e1 ∈ {1, 2}` and `B = 18, e1 = 1` from `deep_star_deg_cap_all8_on_cover`). -/
theorem d1_nonclean_kStar_upper_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    (D.B = 17 → DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 17 → DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D → singleEarCount D = 2 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
    (D.B = 18 → DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 18 → DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D → singleEarCount D = 2 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 18 → DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D → singleEarCount D = 3 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) := by
  have hall := DiskCovering.N30.Lower.Residual.Frontend.Realization.deep_star_deg_cap_all8_on_cover D hT hm30
  refine ⟨hall.2.2.2.2.1, hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro hB18 hCl he2 z hz
    have hlt := deep_star_deg_cap_of_singleTangentRow D hT hCl
      (B := 18) (e := 2) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 371) (d0D := 1000) (d1N := 530) (d1D := 1000) (duN := 3) (duD := 2)
      (by decide) hB18 he2 hm30 (exDeg := 9) (by decide) (by decide +kernel) z hz
    omega
  · intro hB18 hCl he3 z hz
    have hlt := deep_star_deg_cap_of_singleTangentRow D hT hCl
      (B := 18) (e := 3) (zrN := 255) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 386) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 3) (duD := 5)
      (by decide) hB18 he3 hm30 (exDeg := 8) (by decide) (by decide +kernel) z hz
    omega

/-- Small helper: `checkCapCerts_*` lookup + `checkCapRowsMeta_ok` bundled per regime. -/
theorem checkCapRowsMeta_parts :
    ocCapCerts_m4.all checkCapRowMeta = true ∧
    ocCapCerts_m1.all checkCapRowMeta = true ∧
    ocCapCerts_p12.all checkCapRowMeta = true ∧
    ocCapCerts_p32.all checkCapRowMeta = true ∧
    ocCapMidCerts_m4.all checkCapRowMeta = true ∧
    ocCapMidCerts_m1.all checkCapRowMeta = true ∧
    ocCapMidCerts_p12.all checkCapRowMeta = true ∧
    ocCapMidCerts_p32.all checkCapRowMeta = true := by
  have h1 := checkCapRowsMeta_ok
  have h2 := checkCapMidMeta_ok
  simp only [Bool.and_eq_true] at h1 h2
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-- Helper: `0 ≤ A0 + bh / ocK` for all four regimes (`bh ≥ 0` in all 4!). -/
lemma Abh_nonneg_of_nonneg {bh : Int} (hbh : 0 ≤ bh) : 0 ≤ A0 + (bh : ℝ) / ocK :=
  add_nonneg A0_pos.le (div_nonneg (Int.cast_nonneg hbh) ocK_posR.le)


/-! ### Section 2.3B-2: Unified `OOOCapDecomposition` Cap (`e1`/`e2`), Symmetric `ue = true` Open-Chain Bridge, & Attached-Leaf Cap (`a2`/`a3`/`a_e1_3`) -/

/-- Unified standalone `OCCap` for ANY `i: Fin nCut` of `dec: OOOCapDecomposition D nCut kSum`
with `capFaces i ∈ {1, 2}`: covers `"e1"` (`capFaces i = 1`) AND `"e2"` (`capFaces i = 2`). -/
lemma make_dec_cap (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (i : Fin nCut) (hcf : dec.capFaces i = 1 ∨ dec.capFaces i = 2)
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
    (hspec_row : row.2.1 = dec.capFaces i + 1 ∧ row.2.2.1 = 1 ∧ row.2.2.2.1 = 0 ∧
      row.2.2.2.2.1 = (dec.capFaces i : Int) * ncB2 ∧
      row.2.2.2.2.2.1 = ocBetaHiK ∧ row.2.2.2.2.2.2.1 = 1 ∧
      row.2.2.2.2.2.2.2.1 = false ∧ row.2.2.2.2.2.2.2.2.2.1 = [500000])
    (hExcNoDeep : ∀ f ∈ dec.excisedFaces i, ∀ z ∈ DeepSites D, z ∉ f.val) :
    ∃ C : OCCap D ln ld bh,
      C.arc = dec.arcEdges i ∧
      C.faces = insert (dec.backFace i) (dec.excisedFaces i) ∧
      C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have hU := hT.1; have hu := upperRadius_pos; have hc := ncConsts_sound; have hK := ocK_posR
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  let h := dec.capFaces i + 1
  let k0 := dec.startIdx i
  let fB := dec.backFace i
  have hnot_exc : fB ∉ dec.excisedFaces i := dec.backFace_not_excised i i
  have hne_end : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D h k0) := (dec.cut_adj i).1
  have harc_inj : Function.Injective (fun j : Fin h => ownerStep D j.val k0) := fun a b hab => by
    dsimp only at hab; rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
    have hlt : h ≤ D.B := by
      have := dec.capFaces_sum; have := dec.cap_total_le; have := dec.capFaces_pos i
      calc h = dec.capFaces i + 1 := rfl
        _ ≤ (∑ j : Fin nCut, dec.capFaces j) + nCut := by
            have h1 : dec.capFaces i ≤ ∑ j : Fin nCut, dec.capFaces j :=
              Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            have h2 : 1 ≤ nCut := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)
            omega
        _ ≤ D.B := by rw [dec.capFaces_sum]; exact dec.cap_total_le
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hab)
  set d := ∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)
  have hd_beta : d ≤ 2 * Real.arcsin (1 / M0) := dec.cut_short i
  have hd_cap : d ≤ (ocBetaHiK : ℝ) / ocK := hd_beta.trans hc.2.2.2.2.2.2.2.2.2.1
  have hd_pi : d ≤ Real.pi :=
    hd_cap.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr (by decide : ocBetaHiK ≤ ncPiLoK)) hK.le).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd_lt_pi : d < Real.pi :=
    hd_cap.trans_lt ((div_lt_div_of_pos_right (Int.cast_lt.mpr (by decide : ocBetaHiK < ncPiLoK)) hK).trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le
  set t0 := scaledFootprintHalfAngle D (D.boundary.owner k0)
  set tm := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D h k0))
  have ht0 := scaledFootprintHalfAngle_mem D hU k0; rw [alphaMax_Q0_eq] at ht0
  have htm := scaledFootprintHalfAngle_mem D hU (ownerStep D h k0); rw [alphaMax_Q0_eq] at htm
  have hdm_ok : d ≤ (((dec.capFaces i : Int) * ncB2 : Int) : ℝ) / ocK + t0 + tm := by
    have hg := chain_gap_le_ordinary D hU k0 (h := h) (by omega)
    have hsub : ((h - 1 : ℕ) : ℝ) * (ncB2 : ℝ) = (((dec.capFaces i : Int) * ncB2 : Int) : ℝ) := by
      rw [show h - 1 = dec.capFaces i by omega]; push_cast; ring
    rw [hsub] at hg; exact hg
  have hch_ang := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  have hs0 : scaledNormRadius D (D.boundary.owner k0) = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU k0
  have hsm : scaledNormRadius D (D.boundary.owner (ownerStep D h k0)) = radialRho upperRadius tm := scaledNormRadius_eq_radialRho D hU _
  let sc (v : Fin D.m) : Point := ((scaledCenter D v).1 / upperRadius, (scaledCenter D v).2 / upperRadius)
  let v0 := vsub (sc (D.boundary.owner (ownerStep D h k0))) (sc (D.boundary.owner k0))
  have hv_le : sqNorm v0 / 4 ≤ 1 := by
    have hsq := scaled_voronoiAdjacent_sqDist_lt D hU (dec.cut_adj i)
    have heq : sqNorm v0 = sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D h k0))) / upperRadius ^ 2 := by
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_le_one (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (sq_pos_of_pos hu)]; linarith only [hsq]
  have hv_sum : sqNorm v0 / 4 =
      (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
        2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4 := by
    have heq : sqNorm v0 = sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D h k0))) / upperRadius ^ 2 := by
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_div, show upperRadius ^ 2 * 4 = 4 * upperRadius ^ 2 by ring,
        scaled_sqDist_div_four_U_sq, hs0, hsm, hch_ang.1]
  have he_bd : ((500000 : Int) : ℝ) / ocK * (sqNorm v0 / 4) - faceDef D fB ≤
      ((lookupUCertE 500000).getD 0 : ℝ) / ocK := by
    have hlu : lookupUCertE 500000 = some 447601 := by decide +kernel
    rw [hlu, Option.getD_some]
    have hsound := lookupUCertE_sound hlu (e := Real.sqrt (sqNorm v0 / 4))
      (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hv_le)
    have hcap := DiskCovering.N30.Lower.Residual.Frontend.Realization.scaledFaceArea_div_U_sq_le_capFn D hU fB hne_end
      (dec.backFace_left i) (dec.backFace_right i)
    have hsq_eq : 4 * Real.sqrt (sqNorm v0 / 4) ^ 2 =
        sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D h k0))) / upperRadius ^ 2 := by
      rw [Real.sq_sqrt (by dsimp [sqNorm]; positivity)]
      dsimp [v0, sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    have hf_ub : scaledFaceArea D fB / upperRadius ^ 2 ≤ fTri (Real.sqrt (sqNorm v0 / 4)) := by
      rw [← fTri_eq_capFn (Real.sqrt_nonneg _), hsq_eq]; exact hcap
    rw [Real.sq_sqrt (by dsimp [sqNorm]; positivity)] at hsound
    unfold faceDef; linarith only [hsound, hf_ub]
  rcases hspec_row with ⟨hr_h, hr_m, hr_s, hr_dm, hr_dcap, hr_e0, hr_ue, hr_xs⟩
  have hF_card : (dec.excisedFaces i).card = dec.capFaces i := dec.excisedFaces_card i
  have halg := cap_row_algebra_bound hrow hmeta hld (hAct := h) (by omega) hAbh_nn
    (F_act := dec.capFaces i) (by omega) ht0.1 ht0.2 htm.1 htm.2 hd0 hd_pi
    (by rw [hr_dcap]; exact hd_cap)
    ⟨fun _ => by rw [hr_dm]; exact hdm_ok, fun h1 => by rw [hr_ue] at h1; cases h1⟩
    (vs := [v0]) (by simp [hr_m]) (by intro v hv; simp at hv; subst hv; exact hv_le)
    (by intro v0' vr h; cases h; simpa using hv_sum)
    (extra := faceDef D fB)
    ⟨fun h0 => by omega, fun _ x0 hxs v0' hvv => by
      rw [hr_xs] at hxs; cases hxs; cases hvv; exact he_bd⟩
  dsimp only at halg
  have hsum_sec : (∑ j ∈ dec.arcEdges i, edgeNet D ln ld bh j) =
      (h : ℝ) * ((bh : ℝ) / ocK) + (∑ j ∈ dec.arcEdges i, scaledSectorArea D j) / upperRadius ^ 2 -
        (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d := by
    rw [dec.arcEdges_eq i]; unfold edgeNet
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_image_of_injective _ harc_inj, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_image (f := fun j : Fin D.B => scaledPolarGap D j) (fun a _ b _ he => harc_inj he)]
  have hsum_exc : (∑ f ∈ dec.excisedFaces i, faceDef D f) =
      (dec.capFaces i : ℝ) * A0 - (∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) / upperRadius ^ 2 := by
    unfold faceDef; rw [Finset.sum_sub_distrib, Finset.sum_const, hF_card, nsmul_eq_mul, ← Finset.sum_div]
  have hcr : ((∑ j ∈ dec.arcEdges i, scaledSectorArea D j) -
      (∑ f ∈ dec.excisedFaces i, scaledFaceArea D f)) / upperRadius ^ 2 =
      radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 := by
    rw [dec.telescope_cap i, hch_ang.2.1, hs0, hsm]
  have hpot : (dec.capFaces i : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) + faceDef D fB -
      ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 -
        polyAreaV [v0]) =
      (∑ f ∈ insert fB (dec.excisedFaces i), faceDef D f) +
      (∑ j ∈ dec.arcEdges i, edgeNet D ln ld bh j) := by
    rw [Finset.sum_insert hnot_exc, hsum_exc, hsum_sec]
    have hpa0 : polyAreaV [v0] = 0 := rfl
    rw [hpa0]
    rw [sub_div] at hcr
    linarith only [hcr]
  refine ⟨⟨dec.arcEdges i, insert fB (dec.excisedFaces i), row.2.2.2.2.2.2.2.2.2.2.2.2.2,
    by linarith only [halg, hpot], ?_⟩, rfl, rfl, rfl⟩
  intro f hf z hz
  rcases Finset.mem_insert.mp hf with rfl | hfe
  · intro hz_in
    have hne : z ≠ D.boundary.owner k0 := fun h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
        (by rw [h]; exact D.boundary.owner_boundary k0)
    exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
      (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D fB hne hz_in (dec.backFace_left i)))
      (D.boundary.owner_boundary k0)
  · exact hExcNoDeep f hfe z hz

/-- Symmetric `ue = true, ho = 1` variant of `occap_of_open_chain`: accepts the ear/quadCap
at EITHER the left end (`t0, t2, tm`) OR the right end (`tm, t2, t0`). -/
lemma occap_of_open_chain_ue1_sym (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
    (k0 : Fin D.B) (hAct : ℕ) (hh_ge : row.2.1 ≤ hAct) (hh_le_B : hAct ≤ D.B)
    (F_cap : Finset D.Face) (hF_ge : hAct + row.2.2.1 + 2 * row.2.2.2.1 - 2 ≤ F_cap.card)
    (hNoDeep : ∀ f ∈ F_cap, ∀ z ∈ DeepSites D, z ∉ f.val)
    (ws : List (Fin D.m)) (hwlen : ws.length = row.2.2.1 + 1)
    (hw_head : ws.head? = some (D.boundary.owner k0))
    (hw_last : ws.getLast? = some (D.boundary.owner (ownerStep D hAct k0)))
    (hw_adj : ∀ i : ℕ, (hi : i + 1 < ws.length) →
      VoronoiAdjacent D.center (ws[i]'(by omega)) (ws[i + 1]'hi))
    (hdir_eq : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D F_cap =
      (Finset.univ.image fun j : Fin hAct =>
        (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0))) ∪
      (Finset.univ.image fun i : Fin row.2.2.1 =>
        (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hdisj_dir : Disjoint
      (Finset.univ.image fun j : Fin hAct =>
        (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0)))
      (Finset.univ.image fun i : Fin row.2.2.1 =>
        (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hinj_chain : Function.Injective (fun i : Fin row.2.2.1 =>
      (ws[i.val + 1]'(by omega), ws[i.val]'(by omega))))
    (hrow_spec : row.2.2.2.2.2.2.1 = 0 ∧ row.2.2.2.2.2.2.2.1 = true ∧ row.2.2.2.2.2.2.2.2.1 = 1)
    (hd_lt_pi : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi)
    (hd_cap : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤ (row.2.2.2.2.2.1 : ℝ) / ocK)
    (hcond :
      (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ∨
      (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner k0))) :
    ∃ C : OCCap D ln ld bh,
      C.arc = Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0) ∧
      C.faces = F_cap ∧
      C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have _ := hld
  rcases hcond with hL | hR
  · have hcond_L : (row.2.2.2.2.2.2.2.1 = false →
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          (row.2.2.2.2.1 : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0) +
            scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ∧
      (row.2.2.2.2.2.2.2.1 = true → ∃ t2 d02 : ℝ,
        0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0)) +
            2 * ((row.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius) := by
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [hrow_spec.2.1] at h; cases h
      · obtain ⟨t2, d02, h1, h2, h3, h4, h5, h6⟩ := hL
        exact ⟨t2, d02, h1, h2, h3, h4, h5, by rw [hrow_spec.2.2]; simp; exact h6⟩
    exact occap_of_open_chain D hU hld hAbh_nn hrow hmeta k0 hAct hh_ge hh_le_B F_cap hF_ge
      hNoDeep ws hwlen hw_head hw_last hw_adj hdir_eq hdisj_dir hinj_chain hrow_spec.1 hd_lt_pi hd_cap
      hcond_L false rfl
  · -- Right-end symmetry: direct proof using `checkWE1_sound_sym`.
    have hu := upperRadius_pos; have hK := ocK_posR; have hc := ncConsts_sound
    have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
    let arc : Finset (Fin D.B) := Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0)
    have harc_inj : Function.Injective (fun j : Fin hAct => ownerStep D j.val k0) := fun a b hab => by
      dsimp only at hab; rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
      exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hab)
    have hbd_inj : Function.Injective (fun j : Fin hAct =>
        (D.boundary.owner (ownerStep D j.val k0), D.boundary.owner (ownerStep D (j.val + 1) k0))) :=
      fun a b hab => harc_inj (D.owner_injective (congrArg Prod.fst hab))
    have hgreen := sum_faces_scaledFaceArea_eq_directedBoundary D hU F_cap
    rw [hdir_eq, Finset.sum_union hdisj_dir, Finset.sum_image (fun a _ b _ h => hbd_inj h),
        Finset.sum_image (fun a _ b _ h => hinj_chain h)] at hgreen
    have hsec_sum : ∑ j : Fin hAct, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
          (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) k0))) / 2 =
        ∑ j ∈ arc, scaledSectorArea D j := by
      rw [Finset.sum_image (fun a _ b _ h => harc_inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : ownerStep D (j.val + 1) k0 = D.boundary.next (ownerStep D j.val k0) := by
        unfold ownerStep; rw [Function.iterate_succ_apply']
      rw [hstep, scaledSectorArea_eq_half_cross' D hU]
    let sc (v : Fin D.m) : Point := ((scaledCenter D v).1 / upperRadius, (scaledCenter D v).2 / upperRadius)
    have hsc_cross (a b : Fin D.m) :
        cross (scaledCenter D a) (scaledCenter D b) / 2 / upperRadius ^ 2 = cross (sc a) (sc b) / 2 := by
      dsimp [sc, cross]; field_simp [hu.ne']
    have hsc_step_le (a b : Fin D.m) (hab : VoronoiAdjacent D.center a b) :
        sqNorm (vsub (sc b) (sc a)) / 4 ≤ 1 := by
      have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hab
      have heq : sqNorm (vsub (sc b) (sc a)) = sqDist (scaledCenter D a) (scaledCenter D b) / upperRadius ^ 2 := by
        dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
      rw [heq, div_le_one (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (sq_pos_of_pos hu)]; linarith only [hsq]
    set t0 := scaledFootprintHalfAngle D (D.boundary.owner k0)
    set tm := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))
    set d := ∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)
    have ht0 := scaledFootprintHalfAngle_mem D hU k0; rw [alphaMax_Q0_eq] at ht0
    have htm := scaledFootprintHalfAngle_mem D hU (ownerStep D hAct k0); rw [alphaMax_Q0_eq] at htm
    have hs0 : scaledNormRadius D (D.boundary.owner k0) = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU k0
    have hsm : scaledNormRadius D (D.boundary.owner (ownerStep D hAct k0)) = radialRho upperRadius tm := scaledNormRadius_eq_radialRho D hU _
    have hch_ang := chain_polar_cross_and_angle D hU k0 hd_lt_pi
    have hd0 : 0 ≤ d := hch_ang.2.2.1
    rcases row with ⟨name, h, m, s, dmK, dcapK, eta0, ue, ho, xs, xlo, us, wh, cost⟩
    dsimp only at hh_ge hF_ge hd_cap hrow_spec hwlen hdir_eq hdisj_dir hinj_chain ⊢
    rcases hrow_spec with ⟨rfl, rfl, rfl⟩
    unfold checkCapCertRow at hrow; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨hlen_xs, hchain⟩, hUchk⟩, hWchk⟩, hcost⟩
    unfold checkCapRowMeta at hmeta; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
    rcases hmeta with ⟨⟨⟨⟨⟨hm13, hFP_ge2⟩, hdcap_pi⟩, _⟩, _⟩, hxs_nn⟩
    have hW_bd := checkWE1_sound_sym (ln := ln) (ld := ld) (hOrd := 1) (dcapK := dcapK) (xlo := xlo) (wHi := wh)
      hWchk le_rfl hdcap_pi ht0.1 ht0.2 htm.1 htm.2 hd0 hd_cap
      (Or.inr (by obtain ⟨t2, d02, h1, h2, h3, h4, h5, h6⟩ := hR; exact ⟨t2, d02, h1, h2, h3, h4, h5, by simp; exact h6⟩))
    dsimp only at hW_bd
    have hsum_sec : (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 =
        (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d + (∑ j ∈ arc, edgeNet D ln ld bh j) - (hAct : ℝ) * ((bh : ℝ) / ocK) := by
      have he : ∑ j ∈ arc, edgeNet D ln ld bh j =
          (hAct : ℝ) * ((bh : ℝ) / ocK) + (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 -
            (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d := by
        unfold edgeNet
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_image_of_injective _ harc_inj, Finset.card_fin, nsmul_eq_mul,
            ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h),
            Finset.sum_image (f := fun j : Fin D.B => scaledPolarGap D j) (fun a _ b _ h => harc_inj h)]
      have hsum_eq : ∑ j ∈ arc, scaledSectorArea D j = ∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0) :=
        Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h)
      rw [hsum_eq] at he ⊢
      rw [he]; rw [show (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) / upperRadius ^ 2 =
        (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) * upperRadius⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]]; ring
    have hsum_f : (∑ f ∈ F_cap, faceDef D f) =
        (F_cap.card : ℝ) * A0 - (∑ f ∈ F_cap, scaledFaceArea D f) / upperRadius ^ 2 := by
      unfold faceDef; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
    have hchord_eq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) / 4 =
        (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4 := by
      have heq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) =
          sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D hAct k0))) / upperRadius ^ 2 := by
        dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
      rw [heq, div_div, show upperRadius ^ 2 * 4 = 4 * upperRadius ^ 2 by ring,
          scaled_sqDist_div_four_U_sq, hs0, hsm, hch_ang.1]
    have hcr_ends : cross (sc (D.boundary.owner k0)) (sc (D.boundary.owner (ownerStep D hAct k0))) / 2 =
        radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 := by
      rw [← hsc_cross, hch_ang.2.1, hs0, hsm]
    -- Reuse `checkWGen` is bypassed; just apply `checkChainXLo_sound` directly for `m ∈ {1, 2, 3}`.
    have hmk_chain : ∃ vs : List Point, vs.length = m ∧ (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
        (∀ v0 vr, vs = v0 :: vr → sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
          (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 - 2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
        (∑ i : Fin m, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
          -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
      have hgo : ∀ (m0 : ℕ) (wl : List (Fin D.m)) (hm : m0 = m) (hwl : wl.length = m0 + 1),
          wl.head? = some (D.boundary.owner k0) → wl.getLast? = some (D.boundary.owner (ownerStep D hAct k0)) →
          (∀ i : ℕ, (hi : i + 1 < wl.length) → VoronoiAdjacent D.center (wl[i]'(by omega)) (wl[i + 1]'hi)) →
          ∃ vs : List Point, vs.length = m0 ∧ (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
            (∀ v0 vr, vs = v0 :: vr → sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
              (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 - 2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
            (∑ i : Fin m0, cross (scaledCenter D (wl[i.val + 1]'(by omega))) (scaledCenter D (wl[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
              -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
        intro m0 wl hm hwl hwh hwlast hwadj
        match m0, wl with
        | 1, [a0, a1] =>
          have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
          have ha1 : a1 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
          refine ⟨[vsub (sc a1) (sc a0)], rfl, by intro v hv; simp at hv; subst hv; exact hsc_step_le _ _ (hwadj 0 (by simp)),
            by intro v0 vr h; cases h; simpa [ha0, ha1] using hchord_eq, ?_⟩
          rw [Fin.sum_univ_one]; change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = _
          rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            chain_cross_sum_m1 (sc a0) (sc a1), ha0, ha1, hcr_ends]
        | 2, [a0, a1, a2] =>
          have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
          have ha2 : a2 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
          refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1)], rfl,
            by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hsc_step_le _ _ (hwadj 0 (by simp)); exact hsc_step_le _ _ (hwadj 1 (by simp)),
            by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
               have hvsum : ((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1,
                   (vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) = vsub (sc a2) (sc a0) := by dsimp [vsub]; ext <;> ring
               rw [hvsum, ha0, ha2]; exact hchord_eq, ?_⟩
          rw [Fin.sum_univ_two, add_div]
          change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = _
          rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            show cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) = -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2) by ring,
            chain_cross_sum_m2 (sc a0) (sc a1) (sc a2), ha0, ha2, hcr_ends]
        | 3, [a0, a1, a2, a3] =>
          have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
          have ha3 : a3 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
          refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1), vsub (sc a3) (sc a2)], rfl,
            by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exact hsc_step_le _ _ (hwadj 0 (by simp)); exact hsc_step_le _ _ (hwadj 1 (by simp)); exact hsc_step_le _ _ (hwadj 2 (by simp)),
            by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
               have hvsum : (((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1) + (vsub (sc a3) (sc a2)).1,
                   ((vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) + (vsub (sc a3) (sc a2)).2) = vsub (sc a3) (sc a0) := by dsimp [vsub]; ext <;> ring
               rw [hvsum, ha0, ha3]; exact hchord_eq, ?_⟩
          rw [Fin.sum_univ_three, add_div, add_div]
          change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 +
            cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = _
          rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            show cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            show cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = -(cross (sc a2) (sc a3) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
            show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) + -(cross (sc a2) (sc a3) / 2) =
              -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2 + cross (sc a2) (sc a3) / 2) by ring,
            chain_cross_sum_m3 (sc a0) (sc a1) (sc a2) (sc a3), ha0, ha3, hcr_ends]
        | 0, _ | _ + 4, _ => exfalso; rw [← hm] at hm13; omega
        | 1, [] | 1, [_] | 1, _ :: _ :: _ :: _ => simp at hwl
        | 2, [] | 2, [_] | 2, [_, _] | 2, _ :: _ :: _ :: _ :: _ => simp at hwl
        | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _] | 3, _ :: _ :: _ :: _ :: _ :: _ => simp at hwl
      exact hgo m ws rfl hwlen hw_head hw_last hw_adj
    obtain ⟨vs, hvlen, hv_le, hv_sum, hchain_area⟩ := hmk_chain
    obtain ⟨y, hy_ge, hy_ineq⟩ := checkChainXLo_sound hxs_nn hchain
    have hpoly_bd : -polyAreaV vs ≤ (us : ℝ) / ocK -
        ((xlo : ℝ) / ocK) * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) := by
      cases vs with
      | nil => cases xs with | nil => simp [checkChainXLo] at hchain | cons _ _ => simp at hvlen hlen_xs; omega
      | cons v0 vr =>
        have hneg := hy_ineq (-1) v0 vr (Or.inr rfl) (by simp at hvlen; omega)
        simp only [neg_one_mul] at hneg
        have hsum_eq := hv_sum v0 vr rfl
        have hy_term : ((xlo : ℝ) / ocK) * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
            2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ≤
            y * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
              2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) := by
          have he2_nn : 0 ≤ sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 := by dsimp [sqNorm]; positivity
          rw [hsum_eq] at he2_nn; exact mul_le_mul_of_nonneg_right hy_ge he2_nn
        have hbind_eq : ∀ xl : List Int, (do let a ← xl; pure (a : ℝ)) = xl.map (fun a : Int => (a : ℝ)) := by
          intro xl; induction xl with | nil => rfl | cons a t ih => change (a : ℝ) :: (do let b ← t; pure (b : ℝ)) = _; rw [ih]; rfl
        have hzw_ub : ∀ (xl : List Int) (vl : List Point), xl.length = vl.length →
            (∀ x ∈ xl, 0 ≤ x) → (∀ v ∈ vl, sqNorm v / 4 ≤ 1) →
            (List.zipWith (fun x v => x / (ocK : ℝ) * (sqNorm v / 4)) (xl.map (fun a : Int => (a : ℝ))) vl).sum ≤
              ((xl.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) := by
          intro xl; induction xl with
          | nil => intro _ _ _ _; simp
          | cons x xr ih =>
            intro vl hl hx0 hv1; cases vl with
            | nil => simp at hl
            | cons v vr' =>
              simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
              rw [Int.cast_add, add_div]
              have h1 : (x : ℝ) / ocK * (sqNorm v / 4) ≤ ((max 0 x + 1 : Int) : ℝ) / ocK := by
                have hxn : 0 ≤ (x : ℝ) / ocK := div_nonneg (Int.cast_nonneg (hx0 x List.mem_cons_self)) hK.le
                exact (mul_le_of_le_one_right hxn (hv1 v List.mem_cons_self)).trans
                  (div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hK.le)
              exact add_le_add h1 (ih vr' (by simpa using hl) (fun z hz => hx0 z (List.mem_cons_of_mem _ hz)) (fun w hw => hv1 w (List.mem_cons_of_mem _ hw)))
        have hzw := hzw_ub xs (v0 :: vr) (by rw [hlen_xs, hvlen]) hxs_nn hv_le
        have hus_le : ((xs.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) ≤ (us : ℝ) / ocK :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (by simpa using hUchk)) hK.le
        rw [hbind_eq] at hneg
        change -(polyAreaV (v0 :: vr)) ≤ _ - _ at hneg
        rw [hsum_eq] at hneg
        linarith only [hneg, hy_term, hzw, hus_le]
    have hcost_r : (cost : ℝ) / ocK ≤ ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) -
        (us : ℝ) / ocK - (wh : ℝ) / ocK := by
      have hc1 := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hcost) hK.le
      have hFP_nn : (0 : ℝ) ≤ ((h + m + 2 * s - 2 : Int) : ℝ) := Int.cast_nonneg (by omega)
      have hA0 := mul_le_mul_of_nonneg_left hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hFP_nn
      push_cast at hA0 hc1 ⊢
      have hsplit : (((h : ℝ) + (m : ℝ) + 2 * (s : ℝ) - 2) * (ocA0LoK : ℝ) + (h : ℝ) * (bh : ℝ) - (us : ℝ) - (wh : ℝ)) / (ocK : ℝ) =
          ((h : ℝ) + (m : ℝ) + 2 * (s : ℝ) - 2) * ((ocA0LoK : ℝ) / ocK) + (h : ℝ) * ((bh : ℝ) / ocK) -
          (us : ℝ) / ocK - (wh : ℝ) / ocK := by ring
      rw [hsplit] at hc1; linarith only [hc1, hA0]
    have hF_pad : ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) ≤
        (F_cap.card : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) := by
      have hdh : (0 : ℝ) ≤ (hAct : ℝ) - (h : ℝ) := by
        have hle : (h : ℝ) ≤ (hAct : ℝ) := by exact_mod_cast hh_ge
        linarith only [hle]
      have hdf : ((hAct : ℝ) - (h : ℝ)) * A0 ≤ ((F_cap.card : ℝ) - ((h + m + 2 * s - 2 : Int) : ℝ)) * A0 := by
        apply mul_le_mul_of_nonneg_right _ A0_pos.le
        have h1 : ((hAct + m + 2 * s - 2 : ℕ) : ℝ) ≤ (F_cap.card : ℝ) := by exact_mod_cast hF_ge
        have h2 : ((h + m + 2 * s - 2 : Int) : ℝ) + ((hAct : ℝ) - (h : ℝ)) = ((hAct + m + 2 * s - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ hAct + m + 2 * s)]; push_cast; ring
        linarith only [h1, h2]
      linarith only [hdf, mul_nonneg hdh hAbh_nn]
    have hpot : (F_cap.card : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) -
        ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 -
          polyAreaV vs) = (∑ f ∈ F_cap, faceDef D f) + (∑ j ∈ arc, edgeNet D ln ld bh j) := by
      have hsec_eq : (∑ j : Fin hAct, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
          (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) k0))) / 2) / upperRadius ^ 2 =
          (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 := by rw [hsec_sum]
      rw [hsum_f, hgreen, add_div, hsec_eq, hsum_sec, hchain_area]; dsimp only [d]; ring
    exact ⟨⟨arc, F_cap, cost, by linarith only [hcost_r, hF_pad, hW_bd, hpoly_bd, hpot], hNoDeep⟩, rfl, rfl, rfl⟩

/-- Exact `directedBoundaryOf` of a `PhysicalLeaf4` face set `{f1, f2, f3, f4}`. -/
lemma physicalLeaf4_directedBoundary (D : RadialStrictVoronoiCover 30 radius)
    (lf : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.PhysicalLeaf4 D) :
    DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D {lf.f1, lf.f2, lf.f3, lf.f4} =
      {(D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0)),
       (D.boundary.owner (ownerStep D 1 lf.k0), D.boundary.owner (ownerStep D 2 lf.k0)),
       (D.boundary.owner (ownerStep D 2 lf.k0), lf.p),
       (lf.p, D.boundary.owner lf.k0)} := by
  let a := D.boundary.owner lf.k0
  let b := D.boundary.owner (ownerStep D 1 lf.k0)
  let q := D.boundary.owner (ownerStep D 2 lf.k0)
  let p := lf.p
  let x := lf.x
  have hdisj := lf.sites_distinct
  have hd_f := lf.faces_distinct
  have htri_edges (f : D.Face) (u v w : Fin D.m)
      (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
      (hval : f.val = {u, v, w})
      (hdir : (u, v) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f) =
        {(u, v), (v, w), (w, u)} := by
    have hv : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices = {u, v, w} :=
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f).trans hval
    have hmw : w ∈ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices := by
      rw [hv]; simp
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,
      Finset.mem_insert, Finset.mem_singleton] at hmw
    simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
    · rcases hmw with h | h | h
      · exact (hwu (h.trans ha.symm)).elim
      · exact (hvw (hb.trans h.symm)).elim
      · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
          Finset.mem_insert, Finset.mem_singleton, ha.symm, hb.symm, h.symm]
    · rcases hmw with h | h | h
      · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
          Finset.mem_insert, Finset.mem_singleton, hb.symm, hc.symm, h.symm]; tauto
      · exact (hwu (h.trans hb.symm)).elim
      · exact (hvw (hc.trans h.symm)).elim
    · rcases hmw with h | h | h
      · exact (hvw (ha.trans h.symm)).elim
      · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
          Finset.mem_insert, Finset.mem_singleton, hc.symm, ha.symm, h.symm]; tauto
      · exact (hwu (h.trans hc.symm)).elim
  have he1 := htri_edges lf.f1 p a x hdisj.1 hdisj.2.2.2.1.symm lf.p_ne_x.symm lf.hf1_val lf.hf1_dir
  have he2 := htri_edges lf.f2 a b x hdisj.2.2.2.2.2.2.1 hdisj.2.2.2.2.1.symm hdisj.2.2.2.1 (by rw [lf.hf2_val]; ext z; simp; tauto) lf.hf2_dir
  have he3 := htri_edges lf.f3 b q x hdisj.2.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.1.symm hdisj.2.2.2.2.1 (by rw [lf.hf3_val]; ext z; simp; tauto) lf.hf3_dir
  have he4 := htri_edges lf.f4 q p x hdisj.2.2.1.symm lf.p_ne_x hdisj.2.2.2.2.2.1 (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
  have he_S : ∀ e : Fin D.m × Fin D.m,
      e ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D {lf.f1, lf.f2, lf.f3, lf.f4} ↔
        (∃ f ∈ ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face),
          e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) ∧
        (¬ ∃ g ∈ ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face),
          (e.2, e.1) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g)) := by
    intro e
    unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf
      DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
      DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
    simp only [Finset.mem_filter, Finset.mem_biUnion, Prod.swap]
  ext ⟨u, v⟩; rw [he_S]
  have h12 := hdisj.1; have h13 := hdisj.2.1; have h14 := hdisj.2.2.1
  have hxa := hdisj.2.2.2.1; have hxb := hdisj.2.2.2.2.1; have hxq := hdisj.2.2.2.2.2.1
  have hab := hdisj.2.2.2.2.2.2.1; have hbq := hdisj.2.2.2.2.2.2.2.1; have haq := hdisj.2.2.2.2.2.2.2.2
  have hpx := lf.p_ne_x
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    he1, he2, he3, he4, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exfalso; apply h2; right; left; right; right; exact ⟨rfl, rfl⟩
    · exfalso; apply h2; right; right; right; right; left; exact ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; apply h2; right; right; left; right; right; exact ⟨rfl, rfl⟩
    · exfalso; apply h2; left; right; left; exact ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso; apply h2; right; right; right; right; right; exact ⟨rfl, rfl⟩
    · exfalso; apply h2; right; left; right; left; exact ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exfalso; apply h2; left; right; right; exact ⟨rfl, rfl⟩
    · exfalso; apply h2; right; right; left; right; left; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) <;>
        exact (by tauto : False)
    · refine ⟨Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))), ?_⟩
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) <;>
        exact (by tauto : False)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) <;>
        exact (by tauto : False)
    · refine ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) <;>
        exact (by tauto : False)

private lemma not_opposite_directed_edge_of_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace c) {a b : Fin n}
    (h1 : (a, b) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f))
    (h2 : (b, a) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) : False := by
  obtain ⟨d1, hd1, ha, hb, hab, hbd1, had1, hp1⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners h f h1
  obtain ⟨d2, hd2, _, _, _, had2, hbd2, hp2⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners h f h2
  have hd_eq : d1 = d2 := by
    by_contra hne
    have h4 : 4 ≤ f.val.card := by
      have hsub : ({a, b, d1, d2} : Finset (Fin n)) ⊆ f.val := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, d1, d2} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, had1, had2⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbd1, hbd2⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne), Finset.card_singleton]
      exact hcard ▸ Finset.card_le_card hsub
    rw [f.card] at h4; omega
  subst hd_eq
  have hsw := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_swap (c a) (c b) (c d1)
  have hrot1 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (c a) (c d1) (c b)
  have hrot2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (c d1) (c b) (c a)
  linarith

/-- Unified attached-leaf `OCCap` builder (`a2`, `a3`, `a_e1_3`) covering ALL 4 branches of
`OuterShellDecomposition.attachedLeaf_classify D hT x hx`. -/
lemma make_leaf_cap (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hall : rows.all (checkCapCertRow ln ld bh) = true)
    (hmeta_all : rows.all checkCapRowMeta = true)
    (hrows_ok : (∃ rA2, rows.find? (fun r => r.1 == "a2") = some rA2 ∧
        rA2.2.1 = 2 ∧ rA2.2.2.1 = 2 ∧ rA2.2.2.2.1 = 1 ∧
        rA2.2.2.2.2.1 = ncB2 ∧ rA2.2.2.2.2.2.1 = ncD2HiK ∧
        rA2.2.2.2.2.2.2.1 = 0 ∧ rA2.2.2.2.2.2.2.2.1 = false) ∧
      (∃ rA3, rows.find? (fun r => r.1 == "a3") = some rA3 ∧
        rA3.2.1 = 3 ∧ rA3.2.2.1 = 2 ∧ rA3.2.2.2.1 = 1 ∧
        rA3.2.2.2.2.1 = 2 * ncB2 ∧ rA3.2.2.2.2.2.1 = ncD2HiK ∧
        rA3.2.2.2.2.2.2.1 = 0 ∧ rA3.2.2.2.2.2.2.2.1 = false) ∧
      (∃ rAE1, rows.find? (fun r => r.1 == "a_e1_3") = some rAE1 ∧
        rAE1.2.1 = 3 ∧ rAE1.2.2.1 = 2 ∧ rAE1.2.2.2.1 = 1 ∧
        rAE1.2.2.2.2.2.1 = ncD2HiK ∧
        rAE1.2.2.2.2.2.2.1 = 0 ∧ rAE1.2.2.2.2.2.2.2.1 = true ∧ rAE1.2.2.2.2.2.2.2.2.1 = 1))
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    ∃ (C : OCCap D ln ld bh) (earOpt : Option (Fin D.B)),
      (∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k →
        (earOpt = some k → k ∈ C.arc ∧ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ C.arc ∧ boundaryEdgeFace D k ∈ C.faces)) ∧
      (∀ f ∈ C.faces, x ∈ f.val ∨ (earOpt.isSome = true ∧ f.val ⊆ BoundarySites D)) ∧
      (∀ k : Fin D.B, earOpt = some k →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k ∧
        (∀ f ∈ C.faces, f ≠ boundaryEdgeFace D k → x ∈ f.val) ∧
        (∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x ∨ j = k ∨ j = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ∧
        (∃ g ∈ C.faces, g ≠ boundaryEdgeFace D k ∧
          D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ∈ g.val ∧
          D.boundary.owner (D.boundary.next k) ∈ g.val)) ∧
      (earOpt = none → (∀ f ∈ C.faces, x ∈ f.val) ∧ (∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x)) ∧
      (earOpt = none → C.costK = capCostOf rows "a2" ∨ C.costK = capCostOf rows "a3") ∧
      (earOpt.isSome → C.costK = capCostOf rows "a_e1_3") ∧
      (∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc) ∧
      (∀ j : Fin D.B, boundaryEdgeFace D j ∈ C.faces → j ∈ C.arc) ∧
      (17 ≤ D.B → ∀ (s : Fin D.B) (r : ℕ), (r = 2 ∨ r = 3) →
        (∃ f ∈ C.faces, D.boundary.owner s ∈ f.val ∧ D.boundary.owner (ownerStep D r s) ∈ f.val) →
        s ∈ C.arc ∨ (r = 2 ∧ ownerStep D 1 s ∈ C.arc)) := by
  have hU := hT.1; have hc := ncConsts_sound; have hK := ocK_posR
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  rcases hrows_ok with ⟨⟨rA2, hfA2, hA2⟩, ⟨rA3, hfA3, hA3⟩, ⟨rAE1, hfAE1, hAE1⟩⟩
  have hstep_span_lt_pi (k0 : Fin D.B) (h : ℕ) (hh : h ≤ 3) :
      (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi := by
    by_cases hh0 : h = 0
    · subst hh0; simp [Real.pi_pos]
    · have hg := chain_gap_le_ordinary D hU k0 (h := h) (by omega)
      have ha1 : scaledFootprintHalfAngle D (D.boundary.owner k0) ≤ (ocAlphaHiK : ℝ) / ocK :=
        (scaledFootprintHalfAngle_mem D hU k0).2.trans (by rw [alphaMax_Q0_eq]; exact hc.2.2.2.2.2.2.2.2.1)
      have ha2 : scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D h k0)) ≤ (ocAlphaHiK : ℝ) / ocK :=
        (scaledFootprintHalfAngle_mem D hU (ownerStep D h k0)).2.trans (by rw [alphaMax_Q0_eq]; exact hc.2.2.2.2.2.2.2.2.1)
      have hnum : (3 : ℝ) * (ncB2 : ℝ) / ocK < (ncPiLoK : ℝ) / ocK := by
        norm_num [ncB2, ocAlphaHiK, ncPiLoK, ocK]
      have hB2_eq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by
        norm_num [ncB2, ocAlphaHiK, ocK]
      have hm : (((h - 1 : ℕ) : ℝ) * (ncB2 : ℝ)) / ocK ≤ (2 * (ncB2 : ℝ)) / ocK := by
        apply div_le_div_of_nonneg_right _ hK.le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show h - 1 ≤ 2 by omega)) (by norm_num [ncB2, ocAlphaHiK])
      have h3 : (2 * (ncB2 : ℝ)) / ocK + 2 * ((ocAlphaHiK : ℝ) / ocK) = (3 : ℝ) * (ncB2 : ℝ) / ocK := by
        rw [← hB2_eq]; ring
      linarith only [hg, ha1, ha2, hm, h3, hnum, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have h2step_dcap (k0 : Fin D.B) (p : Fin D.m) (h : ℕ) (hh : h ≤ 3)
      (h1 : VoronoiAdjacent D.center (D.boundary.owner k0) p)
      (h2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D h k0))) :
      (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) ≤ (ncD2HiK : ℝ) / ocK := by
    have hch := chain_polar_cross_and_angle D hU k0 (hstep_span_lt_pi k0 h hh)
    rw [← hch.1]
    have hdist := (scaled_chain_length_lt D (fun _ _ ha => scaled_voronoiAdjacent_length_lt' D hU ha)).2.1 p h1 h2
    have hM2 : ((2 : ℕ) : ℝ) ≤ M0 := by rw [Nat.cast_ofNat]; unfold M0; linarith only [Q0_gt_four]
    exact (owner_angle_le_two_arcsin_of_dist D hU hdist hM2).trans hc.2.2.2.2.2.2.2.2.2.2.1
  have h3step_dir_split (lf : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PhysicalLeaf3Step D) :
      let ws : List (Fin D.m) := [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)]
      DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces =
        (Finset.univ.image fun j : Fin 3 =>
          (D.boundary.owner (ownerStep D j.val lf.k0), D.boundary.owner (ownerStep D (j.val + 1) lf.k0))) ∪
        (Finset.univ.image fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) ∧
      Disjoint
        (Finset.univ.image fun j : Fin 3 =>
          (D.boundary.owner (ownerStep D j.val lf.k0), D.boundary.owner (ownerStep D (j.val + 1) lf.k0)))
        (Finset.univ.image fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) ∧
      Function.Injective (fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) := by
    intro ws
    have hsd := lf.sites_distinct
    refine ⟨?_, ?_, ?_⟩
    · rw [lf.hDir]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, ws, List.getElem_cons_succ]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨⟨0, by decide⟩, rfl⟩
        · exact Or.inl ⟨⟨1, by decide⟩, rfl⟩
        · exact Or.inl ⟨⟨2, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
      · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
        · fin_cases j <;> simp [ownerStep]
        · fin_cases i <;> simp [ownerStep]
    · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨j, rfl⟩ := h1
      obtain ⟨i, hi⟩ := h2
      fin_cases j <;> fin_cases i <;>
        simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hi
      · exact hnb _ hi.1
      · exact hnb _ hi.2
      · exact hnb _ hi.1
      · exact hnb _ hi.2
      · exact hnb _ hi.1
      · exact hnb _ hi.2
    · intro a b hab
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso; simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hab; exact hnb _ hab.2.symm
      · exfalso; simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hab; exact hnb _ hab.2
      · rfl
  have hnot_x_B : x ∉ BoundarySites D := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp
    (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
  have hleaf_apex_subset {A : Finset (Fin D.B)} (hsub : ∀ j ∈ A, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x)
      (hcard : A.card = fanDegree D x) :
      ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ A := by
    have heq : A = Finset.univ.filter (fun j : Fin D.B => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x) :=
      Finset.eq_of_subset_of_card_le (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub j hj⟩)
        (by rw [hcard]; rfl)
    intro j hj; rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hleaf_no_touch {C : OCCap D ln ld bh} {earOpt : Option (Fin D.B)}
      (hApexAll : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc)
      (hEarIn : ∀ k : Fin D.B, earOpt = some k →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k ∧ k ∈ C.arc ∧ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ C.arc)
      (hOtherX : ∀ f ∈ C.faces, (∀ k : Fin D.B, earOpt = some k → f ≠ boundaryEdgeFace D k) → x ∈ f.val) :
      ∀ j : Fin D.B, boundaryEdgeFace D j ∈ C.faces → j ∈ C.arc := by
    intro j hj
    by_cases hear : ∃ k : Fin D.B, earOpt = some k ∧ boundaryEdgeFace D j = boundaryEdgeFace D k
    · obtain ⟨k, hok, hfe⟩ := hear
      obtain ⟨hsk, hkA, hpkA⟩ := hEarIn k hok
      have hl := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
      have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
      rw [hfe, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hsk.1] at hl hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
      rcases hl with hl | hl | hl
      · have := D.owner_injective hl; rw [this] at *; exact hpkA
      · exact (D.owner_injective hl) ▸ hkA
      · exfalso; have hje := D.owner_injective hl
        rw [hje] at hr
        have h2 : D.boundary.next (D.boundary.next k) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∨ D.boundary.next (D.boundary.next k) = k ∨ D.boundary.next (D.boundary.next k) = D.boundary.next k := by rcases hr with h | h | h; exact Or.inl (D.owner_injective h); exact Or.inr (Or.inl (D.owner_injective h)); exact Or.inr (Or.inr (D.owner_injective h))
        have hnk : D.boundary.next (D.boundary.next k) = ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := by
          change D.boundary.next (D.boundary.next k) = D.boundary.next (D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)))
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        have h1 : ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = k := by
          change D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = k; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D k
        have h2' : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = D.boundary.next k := by
          change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)) = D.boundary.next k
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        rcases h2 with h | h | h
        · have h3 : ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := hnk.symm.trans h
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) (show 3 < D.B by omega) (show 0 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h3)
          omega
        · have h3 : ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := hnk.symm.trans (h.trans h1.symm)
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) (show 3 < D.B by omega) (show 1 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h3)
          omega
        · have h3 : ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := hnk.symm.trans (h.trans h2'.symm)
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) (show 3 < D.B by omega) (show 2 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h3)
          omega
    · push Not at hear
      have hx_in := hOtherX (boundaryEdgeFace D j) hj hear
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j
      have hsub3 : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j), x} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D j).val := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
        · exact hx_in
      have hfx : (boundaryEdgeFace D j).val = {D.boundary.owner j, D.boundary.owner (D.boundary.next j), x} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by
          rw [(boundaryEdgeFace D j).card,
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j, fun h => hnot_x_B (h ▸ D.boundary.owner_boundary j)⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact fun h => hnot_x_B (h ▸ D.boundary.owner_boundary _)),
              Finset.card_singleton])).symm
      have hm := hsp.1; rw [hfx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hsp.2.1 h).elim
      · exact (hsp.2.2 h).elim
      · exact hApexAll j h
  have hinterval_back (k0 : Fin D.B) (h : ℕ) (hh : h ≤ 3) (hB17 : 17 ≤ D.B)
      (s : Fin D.B) (r : ℕ) (hr : r = 2 ∨ r = 3)
      (hs_in : ∃ a ≤ h, s = ownerStep D a k0) (ht_in : ∃ b ≤ h, ownerStep D r s = ownerStep D b k0) :
      ∃ a < h, s = ownerStep D a k0 := by
    obtain ⟨a, ha, rfl⟩ := hs_in
    obtain ⟨b, hb, hab⟩ := ht_in
    have hadd : ownerStep D r (ownerStep D a k0) = ownerStep D (a + r) k0 := by dsimp [ownerStep]; rw [add_comm, Function.iterate_add_apply]
    rw [hadd, ownerStep_eq_bs, ownerStep_eq_bs] at hab
    have heq := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hab
    exact ⟨a, by omega, rfl⟩
  rcases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
    ⟨lf, hx', hfan⟩ | ⟨lf, hx', hEar, hfan, hfEar, hOther⟩ | ⟨lf, hx', hEar, hfan, hfEar, hOther⟩ | ⟨lf, hx', hfan, hAllX⟩
  · -- `leaf4` → `"a2"`
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hfA2
    rcases rA2 with ⟨nm2, hh2, hm2, hs2, hdm2, hdc2, he02, hue2, hho2, hxs2, hxlo2, hus2, hwh2, hcost2⟩
    dsimp only at hA2 hrow hmeta hcost
    rcases hA2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd := lf.sites_distinct
    have hf_d := lf.faces_distinct
    let F : Finset D.Face := {lf.f1, lf.f2, lf.f3, lf.f4}
    let ws : List (Fin D.m) := [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 2 lf.k0)]
    have hF_card : F.card = 4 := by
      simp [F, hf_d.1, hf_d.2.1, hf_d.2.2.1, hf_d.2.2.2.1, hf_d.2.2.2.2.1, hf_d.2.2.2.2.2]
    have hnoD : ∀ f ∈ F, ∀ z ∈ DeepSites D, z ∉ f.val := by
      intro f hf z hz hzin
      have hbad (k : Fin D.B) (hk : D.boundary.owner k ∈ f.val) : False :=
        have hne : D.boundary.owner k ≠ z := fun h =>
          (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
            (h ▸ D.boundary.owner_boundary k)
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D (D.boundary.owner k)).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz
            (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hk hzin).symm)
          (D.boundary.owner_boundary k)
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hbad lf.k0 (by rw [lf.hf1_val]; simp)
      · exact hbad lf.k0 (by rw [lf.hf2_val]; simp)
      · exact hbad (ownerStep D 2 lf.k0) (by rw [lf.hf3_val]; simp)
      · exact hbad (ownerStep D 2 lf.k0) (by rw [lf.hf4_val]; simp)
    have hdir_eq : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D F =
        (Finset.univ.image fun j : Fin 2 =>
          (D.boundary.owner (ownerStep D j.val lf.k0), D.boundary.owner (ownerStep D (j.val + 1) lf.k0))) ∪
        (Finset.univ.image fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) := by
      rw [physicalLeaf4_directedBoundary D lf]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, ws, List.getElem_cons_succ]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨⟨0, by decide⟩, rfl⟩
        · exact Or.inl ⟨⟨1, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
        · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
      · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
        · fin_cases j <;> simp [ownerStep]
        · fin_cases i <;> simp [ownerStep]
    have hdisj_dir : Disjoint
        (Finset.univ.image fun j : Fin 2 =>
          (D.boundary.owner (ownerStep D j.val lf.k0), D.boundary.owner (ownerStep D (j.val + 1) lf.k0)))
        (Finset.univ.image fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) := by
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨j, rfl⟩ := h1
      obtain ⟨i, hi⟩ := h2
      fin_cases j <;> fin_cases i <;>
        simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hi
      · exact hnb _ hi.1
      · exact hnb _ hi.2
      · exact hnb _ hi.1
      · exact hnb _ hi.2
    have hinj_ch : Function.Injective (fun i : Fin 2 => (ws[i.val + 1]'(by simp [ws]; omega), ws[i.val]'(by simp [ws]; omega))) := by
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      intro a b hab; fin_cases a <;> fin_cases b
      · rfl
      · exfalso; simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hab; exact hnb _ hab.2.symm
      · exfalso; simp only [ws, List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at hab; exact hnb _ hab.2
      · rfl
    have h1 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have h2 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 hsd.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_open_chain D hU hld hAbh_nn hrow hmeta lf.k0 2
      le_rfl (by omega) F (by rw [hF_card]; norm_num) hnoD
      [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 2 lf.k0)] (by simp) rfl rfl
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact h1
        · exact h2)
      hdir_eq hdisj_dir hinj_ch rfl
      (hstep_span_lt_pi lf.k0 2 (by decide))
      (h2step_dcap lf.k0 lf.p 2 (by decide) h1 h2)
      ⟨fun _ => by simpa only [Nat.reduceSub, Nat.cast_one, one_mul] using chain_gap_le_ordinary D hU lf.k0 (h := 2) (by decide),
       fun h1' => by cases h1'⟩ false rfl
    have hAllX : ∀ f ∈ C.faces, x ∈ f.val := by
      intro f hf; rw [hCf] at hf
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val, hx']; simp
      · rw [lf.hf2_val, hx']; simp
      · rw [lf.hf3_val, hx']; simp
      · rw [lf.hf4_val, hx']; simp
    have hApX : ∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x := by
      intro j hj; rw [hCa] at hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hbf : boundaryEdgeFace D (ownerStep D t.val lf.k0) = if t.val = 0 then lf.f2 else lf.f3 := by
        fin_cases t
        · simp only [↓reduceIte, ownerStep]
          exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)).symm
        · simp only [one_ne_zero, ↓reduceIte]
          exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (ownerStep D 1 lf.k0) (by rw [lf.hf3_val]; simp [ownerStep]) (by rw [lf.hf3_val]; simp [ownerStep])).symm
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (ownerStep D t.val lf.k0)
      have hm := hsp.1; rw [hbf] at hm
      fin_cases t
      · simp only [↓reduceIte, lf.hf2_val, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h.trans hx'
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
      · simp only [one_ne_zero, ↓reduceIte, lf.hf3_val, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h.trans hx'
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
    have hApAll : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc :=
      hleaf_apex_subset hApX (by
        rw [hCa]; have hne : lf.k0 ≠ ownerStep D 1 lf.k0 := fun h => by
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (show 0 < D.B by omega) (show 1 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h)
          omega
        have hEq : (Finset.univ.image fun j : Fin 2 => ownerStep D j.val lf.k0) = {lf.k0, ownerStep D 1 lf.k0} := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ownerStep]
          · rintro (rfl | rfl)
            · exact ⟨⟨0, by decide⟩, rfl⟩
            · exact ⟨⟨1, by decide⟩, rfl⟩
        rw [hEq, Finset.card_pair hne]; exact hfan.symm)
    have hNT := hleaf_no_touch (earOpt := none) hApAll (fun _ h => by cases h) (fun f hf _ => hAllX f hf)
    have hBack : 17 ≤ D.B → ∀ (s : Fin D.B) (r : ℕ), (r = 2 ∨ r = 3) →
        (∃ f ∈ C.faces, D.boundary.owner s ∈ f.val ∧ D.boundary.owner (ownerStep D r s) ∈ f.val) →
        s ∈ C.arc ∨ (r = 2 ∧ ownerStep D 1 s ∈ C.arc) := by
      intro hB17 s r hr ⟨f, hf, hms, hmt⟩
      have hmem (u : Fin D.B) (hu : D.boundary.owner u ∈ f.val) : ∃ a ≤ 2, u = ownerStep D a lf.k0 := by
        rw [hCf] at hf; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [lf.hf1_val] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)).elim
          · exact ⟨0, by omega, D.owner_injective h⟩
          · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
        · rw [lf.hf2_val] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
          · exact ⟨0, by omega, D.owner_injective h⟩
          · exact ⟨1, by omega, D.owner_injective h⟩
        · rw [lf.hf3_val] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
          · exact ⟨1, by omega, D.owner_injective h⟩
          · exact ⟨2, by omega, D.owner_injective h⟩
        · rw [lf.hf4_val] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
          · exact ⟨2, by omega, D.owner_injective h⟩
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)).elim
      obtain ⟨a, ha, rfl⟩ := hinterval_back lf.k0 2 (by omega) hB17 s r hr (hmem s hms) (hmem _ hmt)
      left; rw [hCa]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
    refine ⟨C, none, (fun _ _ h => by cases h), (fun f hf => Or.inl (hAllX f hf)), (fun _ h => by cases h),
      (fun _ => ⟨hAllX, hApX⟩), (fun _ => Or.inl (by rw [hCk, hcost])), (fun h => by simp at h), hApAll, hNT, hBack⟩
  · -- `cm4LeftEar` → `"a_e1_3"`
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hfAE1
    rcases rAE1 with ⟨nmE, hhE, hmE, hsE, hdmE, hdcE, he0E, hueE, hhoE, hxsE, hxloE, husE, hwhE, hcostE⟩
    dsimp only at hAE1 hrow hmeta hcost
    rcases hAE1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd := lf.sites_distinct
    have hsp := h3step_dir_split lf
    have hnoD : ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin => by
      have hzS := lf.hSub f hf hzin
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.2.2.2.2.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
    have hp1 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hp2 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 hsd.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    let k1 := ownerStep D 1 lf.k0
    have hch02 : radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner lf.k0)) ^ 2 +
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0))) ^ 2 -
        2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner lf.k0)) *
          radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0))) *
          Real.cos (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤ 4 := by
      have hfval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1
      have hpr : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1 = lf.k0 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D lf.k0
      have hnx : D.boundary.next k1 = ownerStep D 2 lf.k0 := rfl
      have hadj02 : VoronoiAdjacent D.center (D.boundary.owner lf.k0) (D.boundary.owner (ownerStep D 2 lf.k0)) :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D k1) hsd.2.2.2.2.2.2.2.2.2.1 (by rw [hfval, hpr]; simp) (by rw [hfval, hnx]; simp)
      have hch := chain_polar_cross_and_angle D hU lf.k0 (hstep_span_lt_pi lf.k0 2 (by decide))
      have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hadj02
      have hs := scaled_sqDist_div_four_U_sq D (D.boundary.owner lf.k0) (D.boundary.owner (ownerStep D 2 lf.k0))
      rw [scaledNormRadius_eq_radialRho D hU, scaledNormRadius_eq_radialRho D hU, hch.1] at hs
      have : sqDist (scaledCenter D (D.boundary.owner lf.k0)) (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0))) / (4 * upperRadius ^ 2) < 1 := by
        rw [div_lt_one (by have := upperRadius_pos; positivity)]; exact hsq
      linarith only [hs, this]
    have hd_ub : (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤
        (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0)) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0)) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0)) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hb3 := (lemma_B3_scaled D hU (ownerStep D 2 lf.k0)).2
      change scaledPolarGap D (ownerStep D 2 lf.k0) ≤
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0)) +
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0)) at hb3
      linarith only [hb3]
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_open_chain_ue1_sym D hU hld hAbh_nn hrow hmeta lf.k0 3
      le_rfl (by omega) lf.faces (by rw [lf.hCard]; norm_num) hnoD
      [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)] (by simp) rfl rfl
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hp1
        · exact hp2)
      hsp.1 hsp.2.1 hsp.2.2 ⟨rfl, rfl, rfl⟩
      (hstep_span_lt_pi lf.k0 3 (by decide))
      (h2step_dcap lf.k0 lf.p 3 (by decide) hp1 hp2)
      (Or.inl ⟨scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 lf.k0)),
        ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val lf.k0),
        (scaledFootprintHalfAngle_mem D hU _).1,
        by simpa [alphaMax_Q0_eq] using (scaledFootprintHalfAngle_mem D hU _).2,
        Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le,
        (hstep_span_lt_pi lf.k0 2 (by decide)).le, hch02, hd_ub⟩)
    have hprev1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1 = lf.k0 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D lf.k0
    have hother_x : ∀ f ∈ C.faces, f ≠ boundaryEdgeFace D k1 → x ∈ f.val := fun f hf hne => by
      rw [hCf] at hf; exact hOther f hf hne
    have hface_or : ∀ f ∈ C.faces, x ∈ f.val ∨ ((some k1 : Option (Fin D.B)).isSome = true ∧ f.val ⊆ BoundarySites D) := fun f hf => by
      by_cases hfe : f = boundaryEdgeFace D k1
      · right; refine ⟨rfl, ?_⟩; rw [hfe, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1]
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      · exact Or.inl (hother_x f hf hfe)
    have hback_ex : ∃ g ∈ C.faces, g ≠ boundaryEdgeFace D k1 ∧
        D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1) ∈ g.val ∧
        D.boundary.owner (D.boundary.next k1) ∈ g.val := by
      have hdir_e : (D.boundary.owner (D.boundary.next k1), D.boundary.owner lf.k0) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D k1)) := by
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k1
        have hm := hsp.1; rw [hv, hprev1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k1 = D.boundary.owner lf.k0 := by
          rcases hm with h | h | h
          · exact h
          · exact (hsp.2.1 h).elim
          · exact (hsp.2.2 h).elim
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D k1, hap]; simp
      have hnot_bd : (D.boundary.owner (D.boundary.next k1), D.boundary.owner lf.k0) ∉
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [lf.hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hsd.2.2.2.2.2.2.2.2.2.1 h.1.symm,
               fun h => hsd.2.2.2.2.2.2.2.2.2.2.2.1 h.1.symm,
               fun h => hsd.2.2.2.2.2.2.2.2.2.2.1 h.2,
               fun h => hsd.1 h.2.symm,
               fun h => hsd.2.2.1 h.1.symm⟩
      have hall_in : (D.boundary.owner (D.boundary.next k1), D.boundary.owner lf.k0) ∈
          DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges lf.faces
            (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :=
        Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D k1, hfEar, hdir_e⟩
      have hsw_in : (D.boundary.owner lf.k0, D.boundary.owner (D.boundary.next k1)) ∈
          DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges lf.faces
            (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) := by
        by_contra hnot
        exact hnot_bd (by
          rw [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf,
              DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_eq_sdiff]
          refine Finset.mem_sdiff.mpr ⟨hall_in, fun h => hnot (Finset.mem_filter.mp h).2⟩)
      obtain ⟨g, hg, hdir_g⟩ := Finset.mem_biUnion.mp hsw_in
      have hne_g : g ≠ boundaryEdgeFace D k1 := fun heq => by
        subst heq
        exact not_opposite_directed_edge_of_face D.normalizedCover (boundaryEdgeFace D k1) hdir_g hdir_e
      obtain ⟨_, _, ha_g, hb_g, _, _, _, _⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover g hdir_g
      exact ⟨g, by rw [hCf]; exact hg, hne_g, by rw [hprev1]; exact ha_g, hb_g⟩
    have hApX : ∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x ∨ j = k1 ∨ j = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1 := by
      intro j hj; rw [hCa] at hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      fin_cases t
      · right; right; exact hprev1.symm
      · right; left; rfl
      · left
        have hne_f : boundaryEdgeFace D (ownerStep D 2 lf.k0) ≠ boundaryEdgeFace D k1 := fun heq => by
          have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (ownerStep D 2 lf.k0)
          rw [heq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1, hprev1] at hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with hr | hr | hr
          · exact hsd.2.2.2.2.2.2.2.2.2.2.1 hr.symm
          · exact hsd.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.symm
          · exact hsd.2.2.2.2.2.2.2.2.2.2.2.2.2 hr.symm
        have hm_f : boundaryEdgeFace D (ownerStep D 2 lf.k0) ∈ lf.faces := by
          have hdir_2 : (D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0)) ∈
              DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
          rw [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf,
              DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_eq_sdiff] at hdir_2
          obtain ⟨g, hg, hdg⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hdir_2).1
          have hd_k2 : (D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0)) ∈
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
                (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D (ownerStep D 2 lf.k0))) := by
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D (ownerStep D 2 lf.k0)]; simp [ownerStep]
          exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ hdg hd_k2) ▸ hg
        have hx_in := hOther _ hm_f hne_f
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (ownerStep D 2 lf.k0)
        have hsub3 : ({D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0), x} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D (ownerStep D 2 lf.k0)).val := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
          · exact hx_in
        have hfx : (boundaryEdgeFace D (ownerStep D 2 lf.k0)).val = {D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0), x} :=
          (Finset.eq_of_subset_of_card_le hsub3 (by
            rw [← hx', (boundaryEdgeFace D _).card,
                Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hsd.2.2.2.2.2.2.2.2.2.2.2.2.2, hsd.2.2.2.2.2.2.1.symm⟩),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hsd.2.2.2.2.2.2.2.1.symm),
                Finset.card_singleton])).symm
        have hm := hsp.1; rw [hfx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
        · exact h
    have hApAll : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc := by
      have hx2 := hApX (ownerStep D 2 lf.k0) (by rw [hCa]; exact Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩)
      have hap2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ownerStep D 2 lf.k0) = x := by
        rcases hx2 with h | h | h
        · exact h
        · exfalso; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (show 2 < D.B by omega) (show 1 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h); omega
        · exfalso; rw [hprev1] at h
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (show 2 < D.B by omega) (show 0 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h); omega
      intro j hj
      have := hleaf_apex_subset (A := {ownerStep D 2 lf.k0}) (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hap2)
        (by rw [Finset.card_singleton, hfan]) j hj
      rw [Finset.mem_singleton.mp this, hCa]; exact Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
    have hNT := hleaf_no_touch (earOpt := some k1) hApAll
      (fun k hok => by cases hok; exact ⟨hEar, by rw [hCa]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩,
        by rw [hCa, hprev1]; exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩⟩)
      (fun f hf hne => hother_x f hf (hne k1 rfl))
    have hBack : 17 ≤ D.B → ∀ (s : Fin D.B) (r : ℕ), (r = 2 ∨ r = 3) →
        (∃ f ∈ C.faces, D.boundary.owner s ∈ f.val ∧ D.boundary.owner (ownerStep D r s) ∈ f.val) →
        s ∈ C.arc ∨ (r = 2 ∧ ownerStep D 1 s ∈ C.arc) := by
      intro hB17 s r hr ⟨f, hf, hms, hmt⟩
      have hmem (u : Fin D.B) (hu : D.boundary.owner u ∈ f.val) : ∃ a ≤ 3, u = ownerStep D a lf.k0 := by
        rw [hCf] at hf; have hsub := lf.hSub f hf hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with h | h | h | h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)).elim
        · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
        · exact ⟨0, by omega, D.owner_injective h⟩
        · exact ⟨1, by omega, D.owner_injective h⟩
        · exact ⟨2, by omega, D.owner_injective h⟩
        · exact ⟨3, by omega, D.owner_injective h⟩
      obtain ⟨a, ha, rfl⟩ := hinterval_back lf.k0 3 (by omega) hB17 s r hr (hmem s hms) (hmem _ hmt)
      left; rw [hCa]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
    refine ⟨C, some k1, fun k _ hopt => ?_, hface_or, fun k hopt => by cases hopt; exact ⟨hEar, hother_x, hApX, hback_ex⟩,
      fun h => by simp at h, fun h => by simp at h, fun _ => by rw [hCk, hcost], hApAll, hNT, hBack⟩
    cases hopt
    refine ⟨?_, ?_, ?_⟩
    · rw [hCa]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩
    · rw [hCa, hprev1]; exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
    · rw [hCf]; exact hfEar
  · -- `cm4RightEar` → `"a_e1_3"` (right-end branch!)
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hfAE1
    rcases rAE1 with ⟨nmE, hhE, hmE, hsE, hdmE, hdcE, he0E, hueE, hhoE, hxsE, hxloE, husE, hwhE, hcostE⟩
    dsimp only at hAE1 hrow hmeta hcost
    rcases hAE1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd := lf.sites_distinct
    have hsp := h3step_dir_split lf
    have hnoD : ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin => by
      have hzS := lf.hSub f hf hzin
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.2.2.2.2.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
    have hp1 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hp2 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 hsd.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    let k2 := ownerStep D 2 lf.k0
    let k1 := ownerStep D 1 lf.k0
    have hch13 : radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0))) ^ 2 +
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k1)) ^ 2 -
        2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 3 lf.k0))) *
          radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k1)) *
          Real.cos (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k1)) ≤ 4 := by
      have hfval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1
      have hpr : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2 = k1 := by
        change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next k1) = k1
        exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D k1
      have hnx : D.boundary.next k2 = ownerStep D 3 lf.k0 := rfl
      have hadj13 : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner (ownerStep D 3 lf.k0)) :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D k2) hsd.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hfval, hpr]; simp) (by rw [hfval, hnx]; simp)
      have hch := chain_polar_cross_and_angle D hU k1 (hstep_span_lt_pi k1 2 (by decide))
      have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hadj13
      have hs := scaled_sqDist_div_four_U_sq D (D.boundary.owner k1) (D.boundary.owner (ownerStep D 3 lf.k0))
      have heq_step : ownerStep D 2 k1 = ownerStep D 3 lf.k0 := rfl
      rw [scaledNormRadius_eq_radialRho D hU, scaledNormRadius_eq_radialRho D hU,
          show ownerStep D 3 lf.k0 = ownerStep D 2 k1 from heq_step.symm, hch.1] at hs
      have : sqDist (scaledCenter D (D.boundary.owner k1)) (scaledCenter D (D.boundary.owner (ownerStep D 2 k1))) / (4 * upperRadius ^ 2) < 1 := by
        rw [div_lt_one (by have := upperRadius_pos; positivity)]; exact hsq
      rw [show ownerStep D 3 lf.k0 = ownerStep D 2 k1 from heq_step.symm]
      linarith only [hs, this]
    have hd_ub : (∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val lf.k0)) ≤
        (∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k1)) +
          scaledFootprintHalfAngle D (D.boundary.owner k1) +
          scaledFootprintHalfAngle D (D.boundary.owner lf.k0) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hb3 := (lemma_B3_scaled D hU lf.k0).2
      change scaledPolarGap D (ownerStep D 0 lf.k0) ≤
        scaledFootprintHalfAngle D (D.boundary.owner lf.k0) +
        scaledFootprintHalfAngle D (D.boundary.owner k1) at hb3
      have h1 : ownerStep D 1 lf.k0 = ownerStep D 0 k1 := rfl
      have h2 : ownerStep D 2 lf.k0 = ownerStep D 1 k1 := rfl
      rw [h1, h2]; linarith only [hb3]
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_open_chain_ue1_sym D hU hld hAbh_nn hrow hmeta lf.k0 3
      le_rfl (by omega) lf.faces (by rw [lf.hCard]; norm_num) hnoD
      [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)] (by simp) rfl rfl
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hp1
        · exact hp2)
      hsp.1 hsp.2.1 hsp.2.2 ⟨rfl, rfl, rfl⟩
      (hstep_span_lt_pi lf.k0 3 (by decide))
      (h2step_dcap lf.k0 lf.p 3 (by decide) hp1 hp2)
      (Or.inr ⟨scaledFootprintHalfAngle D (D.boundary.owner k1),
        ∑ j : Fin 2, scaledPolarGap D (ownerStep D j.val k1),
        (scaledFootprintHalfAngle_mem D hU _).1,
        by simpa [alphaMax_Q0_eq] using (scaledFootprintHalfAngle_mem D hU _).2,
        Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le,
        (hstep_span_lt_pi k1 2 (by decide)).le, hch13, hd_ub⟩)
    have hprev2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2 = k1 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D k1
    have hother_x : ∀ f ∈ C.faces, f ≠ boundaryEdgeFace D k2 → x ∈ f.val := fun f hf hne => by
      rw [hCf] at hf; exact hOther f hf hne
    have hface_or : ∀ f ∈ C.faces, x ∈ f.val ∨ ((some k2 : Option (Fin D.B)).isSome = true ∧ f.val ⊆ BoundarySites D) := fun f hf => by
      by_cases hfe : f = boundaryEdgeFace D k2
      · right; refine ⟨rfl, ?_⟩; rw [hfe, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1]
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      · exact Or.inl (hother_x f hf hfe)
    have hback_ex : ∃ g ∈ C.faces, g ≠ boundaryEdgeFace D k2 ∧
        D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2) ∈ g.val ∧
        D.boundary.owner (D.boundary.next k2) ∈ g.val := by
      have hdir_e : (D.boundary.owner (D.boundary.next k2), D.boundary.owner k1) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D k2)) := by
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k2
        have hm := hsp.1; rw [hv, hprev2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k2 = D.boundary.owner k1 := by
          rcases hm with h | h | h
          · exact h
          · exact (hsp.2.1 h).elim
          · exact (hsp.2.2 h).elim
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D k2, hap]; simp
      have hnot_bd : (D.boundary.owner (D.boundary.next k2), D.boundary.owner k1) ∉
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [lf.hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hsd.2.2.2.2.2.2.2.2.2.2.1 h.1.symm,
               fun h => hsd.2.2.2.2.2.2.2.2.2.2.2.1 h.2,
               fun h => hsd.2.2.2.2.2.2.2.2.2.2.2.2.2 h.1.symm,
               fun h => hsd.2.1 h.2.symm,
               fun h => hsd.2.2.2.2.2.2.2.2.1 h.2.symm⟩
      have hall_in : (D.boundary.owner (D.boundary.next k2), D.boundary.owner k1) ∈
          DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges lf.faces
            (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :=
        Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D k2, hfEar, hdir_e⟩
      have hsw_in : (D.boundary.owner k1, D.boundary.owner (D.boundary.next k2)) ∈
          DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges lf.faces
            (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) := by
        by_contra hnot
        exact hnot_bd (by
          rw [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf,
              DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_eq_sdiff]
          refine Finset.mem_sdiff.mpr ⟨hall_in, fun h => hnot (Finset.mem_filter.mp h).2⟩)
      obtain ⟨g, hg, hdir_g⟩ := Finset.mem_biUnion.mp hsw_in
      have hne_g : g ≠ boundaryEdgeFace D k2 := fun heq => by
        subst heq
        exact not_opposite_directed_edge_of_face D.normalizedCover (boundaryEdgeFace D k2) hdir_g hdir_e
      obtain ⟨_, _, ha_g, hb_g, _, _, _, _⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover g hdir_g
      exact ⟨g, by rw [hCf]; exact hg, hne_g, by rw [hprev2]; exact ha_g, hb_g⟩
    have hApX : ∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x ∨ j = k2 ∨ j = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2 := by
      intro j hj; rw [hCa] at hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      fin_cases t
      · left
        have hne_f : boundaryEdgeFace D lf.k0 ≠ boundaryEdgeFace D k2 := fun heq => by
          have hl := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D lf.k0
          rw [heq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar.1, hprev2] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with hl | hl | hl
          · exact hsd.2.2.2.2.2.2.2.2.1 hl
          · exact hsd.2.2.2.2.2.2.2.2.2.1 hl
          · exact hsd.2.2.2.2.2.2.2.2.2.2.1 hl
        have hm_f : boundaryEdgeFace D lf.k0 ∈ lf.faces := by
          have hdir_0 : (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0)) ∈
              DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
          rw [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf,
              DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_eq_sdiff] at hdir_0
          obtain ⟨g, hg, hdg⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hdir_0).1
          have hd_k0 : (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0)) ∈
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
                (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D lf.k0)) := by
            rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D lf.k0]; simp [ownerStep]
          exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ hdg hd_k0) ▸ hg
        have hx_in := hOther _ hm_f hne_f
        have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D lf.k0
        have hsub3 : ({D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0), x} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D lf.k0).val := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
          · exact hx_in
        have hfx : (boundaryEdgeFace D lf.k0).val = {D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0), x} :=
          (Finset.eq_of_subset_of_card_le hsub3 (by
            rw [← hx', (boundaryEdgeFace D _).card,
                Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hsd.2.2.2.2.2.2.2.2.1, hsd.2.2.2.2.1.symm⟩),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hsd.2.2.2.2.2.1.symm),
                Finset.card_singleton])).symm
        have hm := hsp.1; rw [hfx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
        · exact h
      · right; right; exact hprev2.symm
      · right; left; rfl
    have hApAll : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc := by
      have hx0 := hApX lf.k0 (by rw [hCa]; exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩)
      have hap0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D lf.k0 = x := by
        rcases hx0 with h | h | h
        · exact h
        · exfalso; have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (show 0 < D.B by omega) (show 2 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h); omega
        · exfalso; rw [hprev2] at h
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (show 0 < D.B by omega) (show 1 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h); omega
      intro j hj
      have := hleaf_apex_subset (A := {lf.k0}) (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hap0)
        (by rw [Finset.card_singleton, hfan]) j hj
      rw [Finset.mem_singleton.mp this, hCa]; exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
    have hNT := hleaf_no_touch (earOpt := some k2) hApAll
      (fun k hok => by cases hok; exact ⟨hEar, by rw [hCa]; exact Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩,
        by rw [hCa, hprev2]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩⟩)
      (fun f hf hne => hother_x f hf (hne k2 rfl))
    have hBack : 17 ≤ D.B → ∀ (s : Fin D.B) (r : ℕ), (r = 2 ∨ r = 3) →
        (∃ f ∈ C.faces, D.boundary.owner s ∈ f.val ∧ D.boundary.owner (ownerStep D r s) ∈ f.val) →
        s ∈ C.arc ∨ (r = 2 ∧ ownerStep D 1 s ∈ C.arc) := by
      intro hB17 s r hr ⟨f, hf, hms, hmt⟩
      have hmem (u : Fin D.B) (hu : D.boundary.owner u ∈ f.val) : ∃ a ≤ 3, u = ownerStep D a lf.k0 := by
        rw [hCf] at hf; have hsub := lf.hSub f hf hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with h | h | h | h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)).elim
        · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
        · exact ⟨0, by omega, D.owner_injective h⟩
        · exact ⟨1, by omega, D.owner_injective h⟩
        · exact ⟨2, by omega, D.owner_injective h⟩
        · exact ⟨3, by omega, D.owner_injective h⟩
      obtain ⟨a, ha, rfl⟩ := hinterval_back lf.k0 3 (by omega) hB17 s r hr (hmem s hms) (hmem _ hmt)
      left; rw [hCa]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
    refine ⟨C, some k2, fun k _ hopt => ?_, hface_or, fun k hopt => by cases hopt; exact ⟨hEar, hother_x, hApX, hback_ex⟩,
      fun h => by simp at h, fun h => by simp at h, fun _ => by rw [hCk, hcost], hApAll, hNT, hBack⟩
    cases hopt
    refine ⟨?_, ?_, ?_⟩
    · rw [hCa]; exact Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
    · rw [hCa, hprev2]; exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩
    · rw [hCf]; exact hfEar
  · -- `cm4Deg5` → `"a3"`
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hfA3
    rcases rA3 with ⟨nm3, hh3, hm3, hs3, hdm3, hdc3, he03, hue3, hho3, hxs3, hxlo3, hus3, hwh3, hcost3⟩
    dsimp only at hA3 hrow hmeta hcost
    rcases hA3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd := lf.sites_distinct
    have hsp := h3step_dir_split lf
    have hnoD : ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin => by
      have hzS := lf.hSub f hf hzin
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
          (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.2.2.2.2.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)))
          (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (D.boundary.owner_boundary _)
    have hp1 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 hsd.1.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hp2 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4 hsd.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_open_chain D hU hld hAbh_nn hrow hmeta lf.k0 3
      le_rfl (by omega) lf.faces (by rw [lf.hCard]; norm_num) hnoD
      [D.boundary.owner lf.k0, lf.p, D.boundary.owner (ownerStep D 3 lf.k0)] (by simp) rfl rfl
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hp1
        · exact hp2)
      hsp.1 hsp.2.1 hsp.2.2 rfl
      (hstep_span_lt_pi lf.k0 3 (by decide))
      (h2step_dcap lf.k0 lf.p 3 (by decide) hp1 hp2)
      ⟨fun _ => by have := chain_gap_le_ordinary D hU lf.k0 (h := 3) (by decide); rw [show ((3 - 1 : ℕ) : ℝ) * (ncB2 : ℝ) / ocK = ((2 * ncB2 : Int) : ℝ) / ocK by push_cast; ring] at this; exact this,
       fun h1' => by cases h1'⟩ false rfl
    have hAllX' : ∀ f ∈ C.faces, x ∈ f.val := fun f hf => by rw [hCf] at hf; exact hAllX f hf
    have hApX : ∀ j ∈ C.arc, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x := by
      intro j hj; rw [hCa] at hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hm_f : boundaryEdgeFace D (ownerStep D t.val lf.k0) ∈ lf.faces := by
        have hdir_t : (D.boundary.owner (ownerStep D t.val lf.k0), D.boundary.owner (ownerStep D (t.val + 1) lf.k0)) ∈
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
          rw [lf.hDir]; fin_cases t <;> simp [ownerStep]
        rw [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf,
            DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_eq_sdiff] at hdir_t
        obtain ⟨g, hg, hdg⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hdir_t).1
        have hd_t : (D.boundary.owner (ownerStep D t.val lf.k0), D.boundary.owner (ownerStep D (t.val + 1) lf.k0)) ∈
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D (ownerStep D t.val lf.k0))) := by
          rw [show ownerStep D (t.val + 1) lf.k0 = D.boundary.next (ownerStep D t.val lf.k0) from
            Function.iterate_succ_apply' _ _ _]
          rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D (ownerStep D t.val lf.k0)]; simp
        exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ hdg hd_t) ▸ hg
      have hx_in := hAllX _ hm_f
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (ownerStep D t.val lf.k0)
      have hne_01 : D.boundary.owner (ownerStep D t.val lf.k0) ≠ D.boundary.owner (ownerStep D (t.val + 1) lf.k0) := by
        rw [show ownerStep D (t.val + 1) lf.k0 = D.boundary.next (ownerStep D t.val lf.k0) from
          Function.iterate_succ_apply' _ _ _]
        exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _
      have hx_ne0 : D.boundary.owner (ownerStep D t.val lf.k0) ≠ x := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (hx' ▸ lf.x_shell)) (h ▸ D.boundary.owner_boundary _)
      have hx_ne1 : D.boundary.owner (ownerStep D (t.val + 1) lf.k0) ≠ x := fun h =>
        (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (hx' ▸ lf.x_shell)) (h ▸ D.boundary.owner_boundary _)
      have hsub3 : ({D.boundary.owner (ownerStep D t.val lf.k0), D.boundary.owner (ownerStep D (t.val + 1) lf.k0), x} : Finset (Fin D.m)) ⊆
          (boundaryEdgeFace D (ownerStep D t.val lf.k0)).val := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
        · rw [show ownerStep D (t.val + 1) lf.k0 = D.boundary.next (ownerStep D t.val lf.k0) from
            Function.iterate_succ_apply' _ _ _]
          exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
        · exact hx_in
      have hfx : (boundaryEdgeFace D (ownerStep D t.val lf.k0)).val =
          {D.boundary.owner (ownerStep D t.val lf.k0), D.boundary.owner (ownerStep D (t.val + 1) lf.k0), x} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by
          rw [(boundaryEdgeFace D _).card,
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_01, hx_ne0⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hx_ne1),
              Finset.card_singleton])).symm
      have hm := hsp.1; rw [hfx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hsp.2.1 h).elim
      · rw [show ownerStep D (t.val + 1) lf.k0 = D.boundary.next (ownerStep D t.val lf.k0) from
          Function.iterate_succ_apply' _ _ _] at h
        exact (hsp.2.2 h).elim
      · exact h
    have hApAll : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = x → j ∈ C.arc :=
      hleaf_apex_subset hApX (by
        rw [hCa]
        have hinj : Function.Injective (fun j : Fin 3 => ownerStep D j.val lf.k0) := fun a b hab =>
          Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact hab))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hfan])
    have hNT := hleaf_no_touch (earOpt := none) hApAll (fun _ h => by cases h) (fun f hf _ => hAllX' f hf)
    have hBack : 17 ≤ D.B → ∀ (s : Fin D.B) (r : ℕ), (r = 2 ∨ r = 3) →
        (∃ f ∈ C.faces, D.boundary.owner s ∈ f.val ∧ D.boundary.owner (ownerStep D r s) ∈ f.val) →
        s ∈ C.arc ∨ (r = 2 ∧ ownerStep D 1 s ∈ C.arc) := by
      intro hB17 s r hr ⟨f, hf, hms, hmt⟩
      have hmem (u : Fin D.B) (hu : D.boundary.owner u ∈ f.val) : ∃ a ≤ 3, u = ownerStep D a lf.k0 := by
        rw [hCf] at hf; have hsub := lf.hSub f hf hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with h | h | h | h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)).elim
        · exact (hnot_x_B (hx' ▸ h ▸ D.boundary.owner_boundary u)).elim
        · exact ⟨0, by omega, D.owner_injective h⟩
        · exact ⟨1, by omega, D.owner_injective h⟩
        · exact ⟨2, by omega, D.owner_injective h⟩
        · exact ⟨3, by omega, D.owner_injective h⟩
      obtain ⟨a, ha, rfl⟩ := hinterval_back lf.k0 3 (by omega) hB17 s r hr (hmem s hms) (hmem _ hmt)
      left; rw [hCa]; exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
    refine ⟨C, none, (fun _ _ h => by cases h), (fun f hf => Or.inl (hAllX' f hf)), (fun _ h => by cases h),
      (fun _ => ⟨hAllX', hApX⟩), (fun _ => Or.inr (by rw [hCk, hcost])), (fun h => by simp at h), hApAll, hNT, hBack⟩


/-! ### Section 2.3C-1: Star-Fan Area Telescoping, `OO`-Chord Matching, & Unified `occap_of_star_sum` -/

/-- Rotate `s: Fin k` forward `t` times around the cyclic star of degree `k`. -/
def rotPow (k : ℕ) (t : ℕ) (s : Fin k) : Fin k := (finRotate k)^[t] s

lemma rotPow_zero (k : ℕ) (s : Fin k) : rotPow k 0 s = s := rfl

lemma rotPow_succ (k t : ℕ) (s : Fin k) : rotPow k (t + 1) s = finRotate k (rotPow k t s) :=
  Function.iterate_succ_apply' (finRotate k) t s

lemma boundaryShift_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D k D.B = k :=
  Fin.ext (by simp [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])

lemma rotPow_val {k : ℕ} (_hk : 0 < k) (t : ℕ) (s : Fin k) :
    (rotPow k t s).val = (s.val + t) % k := by
  induction t with
  | zero => simp [rotPow, Nat.mod_eq_of_lt s.isLt]
  | succ n ih =>
    rw [rotPow_succ, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih]
    rw [Nat.mod_add_mod, add_assoc]

lemma rotPow_inj_lt {k : ℕ} {s : Fin k} {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : rotPow k a s = rotPow k b s) : a = b := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s)
  have hv := congrArg Fin.val h
  rw [rotPow_val hk, rotPow_val hk] at hv
  by_cases ha' : s.val + a < k <;> by_cases hb' : s.val + b < k
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv; omega
  · rw [Nat.mod_eq_of_lt ha', show s.val + b = k + (s.val + b - k) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show s.val + a = k + (s.val + a - k) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at hv; omega
  · rw [show s.val + a = k + (s.val + a - k) by omega, Nat.add_mod_left,
        show s.val + b = k + (s.val + b - k) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma rotPow_self {k : ℕ} (s : Fin k) : rotPow k k s = s := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s)
  exact Fin.ext (by rw [rotPow_val hk, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt])

lemma exists_rotPow_eq {k : ℕ} (s0 s : Fin k) : ∃ t < k, rotPow k t s0 = s := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s0)
  refine ⟨(s.val + k - s0.val) % k, Nat.mod_lt _ hk, Fin.ext ?_⟩
  rw [rotPow_val hk, Nat.add_mod_mod]
  by_cases hle : s0.val ≤ s.val
  · rw [show s0.val + (s.val + k - s0.val) = s.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
  · rw [show s0.val + (s.val + k - s0.val) = s.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

/-- Directed edges of a positively oriented triangle `(z, u, v)` inside `D`. -/
lemma directedEdges_positiveTriangle_of_pos_orient (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) {z u v : Fin D.m}
    (hzu : z ≠ u) (huv : u ≠ v) (hvz : v ≠ z)
    (hval : f.val = {z, u, v})
    (hpos : 0 < cross (vsub (D.center u) (D.center z)) (vsub (D.center v) (D.center z))) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f) =
      {(z, u), (u, v), (v, z)} := by
  have h1 : (z, u) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f) := by
    have hor := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f) z u).mpr
      ⟨hzu, by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hval]; simp,
            by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hval]; simp⟩
    rcases hor with h | h
    · exact h
    · exfalso
      have hv_eq : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices = {z, u, v} :=
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f).trans hval
      -- `orient (u) (z) (v) = -orient z u v < 0`
      have hbad : 0 < DiskCovering.Geometry.Rod.orient (D.center u) (D.center z) (D.center v) := by
        have hv_mem : v ∈ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices := by
          rw [hv_eq]; simp
        have hpos_t := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_positive D.normalizedCover f
        simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,
          Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases h with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
        · rcases hv_mem with hv' | hv' | hv'
          · exact (huv (ha.trans hv'.symm)).elim
          · exact (hvz (hv'.trans hb.symm)).elim
          · rw [← ha, ← hb, ← hv'] at hpos_t; exact hpos_t
        · rcases hv_mem with hv' | hv' | hv'
          · rw [← DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate,
                ← hb, ← hc, ← hv'] at hpos_t; exact hpos_t
          · exact (huv (hb.trans hv'.symm)).elim
          · exact (hvz (hv'.trans hc.symm)).elim
        · rcases hv_mem with hv' | hv' | hv'
          · exact (hvz (hv'.trans ha.symm)).elim
          · rw [← DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate,
                ← DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate,
                ← hc, ← ha, ← hv'] at hpos_t; exact hpos_t
          · exact (huv (hc.trans hv'.symm)).elim
      have hneg : DiskCovering.Geometry.Rod.orient (D.center u) (D.center z) (D.center v) =
          -cross (vsub (D.center u) (D.center z)) (vsub (D.center v) (D.center z)) := by
        dsimp [DiskCovering.Geometry.Rod.orient, cross, vsub]; ring
      linarith only [hpos, hbad, hneg]
  have hv : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices = {z, u, v} :=
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f).trans hval
  have hmw : v ∈ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f).vertices := by
    rw [hv]; simp
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,
    Finset.mem_insert, Finset.mem_singleton] at hmw
  simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  rcases h1 with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
  · rcases hmw with h | h | h
    · exact (hvz (h.trans ha.symm)).elim
    · exact (huv (hb.trans h.symm)).elim
    · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, ha.symm, hb.symm, h.symm]
  · rcases hmw with h | h | h
    · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, hb.symm, hc.symm, h.symm]; tauto
    · exact (hvz (h.trans hb.symm)).elim
    · exact (huv (hc.trans h.symm)).elim
  · rcases hmw with h | h | h
    · exact (huv (ha.trans h.symm)).elim
    · ext e; simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, hc.symm, ha.symm, h.symm]; tauto
    · exact (hvz (h.trans hc.symm)).elim

/-- Exact scaled face area from a positively oriented triple `(z, u, v)`. -/
lemma scaledFaceArea_of_pos_orient (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) {z u v : Fin D.m}
    (hzu : z ≠ u) (huv : u ≠ v) (hvz : v ≠ z)
    (hval : f.val = {z, u, v})
    (hpos : 0 < cross (vsub (D.center u) (D.center z)) (vsub (D.center v) (D.center z))) :
    scaledFaceArea D f =
      cross (scaledCenter D z) (scaledCenter D u) / 2 +
      cross (scaledCenter D u) (scaledCenter D v) / 2 +
      cross (scaledCenter D v) (scaledCenter D z) / 2 := by
  rw [scaledFaceArea_eq_sum_directedEdges, directedEdges_positiveTriangle_of_pos_orient D f hzu huv hvz hval hpos]
  rw [Finset.sum_insert (by simp [hzu, huv, hzu.symm, hvz.symm]),
      Finset.sum_insert (by simp [huv, hvz]),
      Finset.sum_singleton]
  ring

/-- Star-arc area telescoping around any interior vertex `w`:
summing `t` consecutive star faces starting at `s0` cancels all internal spokes. -/
lemma star_arc_area_sum (D : RadialStrictVoronoiCover 30 radius)
    {w : Fin D.m} (hw_nb : w ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center)
    {k : ℕ} (nbr : Fin k → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center w)
    (F : Fin k ≃ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center w)
    (hcyc : ∀ i, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)).next = nbr (finRotate k i) ∧
      F i = (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)).face)
    (hnbr_inj : Function.Injective nbr) (hk2 : 2 ≤ k)
    (s0 : Fin k) (t : ℕ) :
    (∑ i : Fin t, scaledFaceArea D (F (rotPow k i.val s0)).val) =
      cross (scaledCenter D w) (scaledCenter D (nbr s0).val) / 2 +
      cross (scaledCenter D (nbr (rotPow k t s0)).val) (scaledCenter D w) / 2 +
      ∑ i : Fin t, cross (scaledCenter D (nbr (rotPow k i.val s0)).val)
        (scaledCenter D (nbr (rotPow k (i.val + 1) s0)).val) / 2 := by
  have hface (i : Fin k) :
      scaledFaceArea D (F i).val =
        cross (scaledCenter D w) (scaledCenter D (nbr i).val) / 2 +
        cross (scaledCenter D (nbr i).val) (scaledCenter D (nbr (finRotate k i)).val) / 2 +
        cross (scaledCenter D (nbr (finRotate k i)).val) (scaledCenter D w) / 2 := by
    let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)
    have hval : (F i).val.val = {w, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [(hcyc i).2, st.complete_faces, (hcyc i).1]
    have hpos : 0 < cross (vsub (D.center (nbr i).val) (D.center w))
        (vsub (D.center (nbr (finRotate k i)).val) (D.center w)) := by
      have hp := st.positive
      rw [(hcyc i).1] at hp
      exact hp
    have hne1 : w ≠ (nbr i).val := (nbr i).property.1
    have hne3 : (nbr (finRotate k i)).val ≠ w := (nbr (finRotate k i)).property.1.symm
    have hne2 : (nbr i).val ≠ (nbr (finRotate k i)).val := fun h => by
      have heq := hnbr_inj (Subtype.ext h)
      have hv := congrArg Fin.val heq
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      have := i.isLt
      by_cases h1 : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
    exact scaledFaceArea_of_pos_orient D (F i).val hne1 hne2 hne3 hval hpos
  induction t with
  | zero =>
    simp only [rotPow_zero]
    dsimp [cross]; ring
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hface (rotPow k n s0), ← rotPow_succ k n s0]
    have hswap : cross (scaledCenter D (nbr (rotPow k n s0)).val) (scaledCenter D w) =
        -cross (scaledCenter D w) (scaledCenter D (nbr (rotPow k n s0)).val) := by
      dsimp [cross]; ring
    linarith only [hswap]

private lemma nc_length_vsub_triangle (p q r : Point) :
    length (vsub p r) ≤ length (vsub p q) + length (vsub q r) := by
  have h1 := length_sq (vsub p q)
  have h2 := length_sq (vsub q r)
  have h3 := length_sq (vsub p r)
  have hcs : dot (vsub p q) (vsub q r) ≤ length (vsub p q) * length (vsub q r) := by
    have hsq : dot (vsub p q) (vsub q r) ^ 2 ≤ sqNorm (vsub p q) * sqNorm (vsub q r) := by
      dsimp only [dot, sqNorm, vsub]
      nlinarith only [sq_nonneg ((p.1 - q.1) * (q.2 - r.2) - (p.2 - q.2) * (q.1 - r.1))]
    rw [← h1, ← h2] at hsq
    nlinarith only [hsq, mul_nonneg (length_nonneg (vsub p q)) (length_nonneg (vsub q r))]
  have hid : sqNorm (vsub p r) = sqNorm (vsub p q) + sqNorm (vsub q r) +
      2 * dot (vsub p q) (vsub q r) := by dsimp only [sqNorm, vsub, dot]; ring
  nlinarith only [h1, h2, h3, hcs, hid, length_nonneg (vsub p q), length_nonneg (vsub q r), length_nonneg (vsub p r)]

/-- Every non-boundary `OO` edge `(O_a, O_b)` forming a positively oriented interior face
`f = {w, O_a, O_b}` (`w ∈ D.interiorSites`) matches a UNIQUE `dec` cap `i: Fin nCut` with
`dec.startIdx i = a`, `ownerStep D (dec.capFaces i + 1) a = b`, and `dec.backFace i = f`. -/
lemma oo_chord_short_matches_dec (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (_hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    {w : Fin D.m} (hwInt : w ∈ D.interiorSites)
    {a b : Fin D.B} (hab : a ≠ b)
    (hnot1 : ownerStep D 1 a ≠ b) (hnot2 : ownerStep D 1 b ≠ a)
    (f : D.Face) (hf_val : f.val = {w, D.boundary.owner a, D.boundary.owner b})
    (hdir : (D.boundary.owner a, D.boundary.owner b) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :
    ∃ i : Fin nCut,
      dec.startIdx i = a ∧
      ownerStep D (dec.capFaces i + 1) a = b ∧
      dec.backFace i = f := by
  have hU := hT.1; have hc := ncConsts_sound; have hK := ocK_posR
  have hB_ge15 : 15 ≤ D.B := by
    have hs := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega
  have hwb : ∀ k : Fin D.B, w ≠ D.boundary.owner k := fun k h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary k)
  have hadj_ab : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b) :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f (D.owner_injective.ne hab)
      (by rw [hf_val]; simp) (by rw [hf_val]; simp)
  obtain ⟨r, hr_lt, hr_eq⟩ := exists_bs_eq D a b
  rw [← ownerStep_eq_bs] at hr_eq
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [ownerStep_eq_bs, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] at hr_eq; exact hab hr_eq
    · exact hnot1 hr_eq
  have hr_le : r ≤ D.B - 2 := by
    by_contra hgt; push Not at hgt
    have hr1 : r = D.B - 1 := by omega
    have hb1 : ownerStep D 1 b = a := by
      rw [← hr_eq, ownerStep_eq_bs, ownerStep_eq_bs, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add,
          show r + 1 = D.B by omega, boundaryShift_B]
    exact hnot2 hb1
  -- Short side of `(a, b)` has length `≤ D.B - 14` (by `2*arcsin(1/M0) + 13*2*arcsin(U) < 2*pi`!).
  have hshort_dich : r + 14 ≤ D.B ∨ (D.B - r) + 14 ≤ D.B := by
    have hsum_full : (∑ j : Fin D.B, scaledPolarGap D (ownerStep D j.val a)) = 2 * Real.pi := by
      have hinj : Function.Injective (fun j : Fin D.B => ownerStep D j.val a) := fun x y hxy => by
        dsimp only at hxy; rw [ownerStep_eq_bs, ownerStep_eq_bs] at hxy
        exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a x.isLt y.isLt).mp hxy)
      have hsurj : Function.Surjective (fun j : Fin D.B => ownerStep D j.val a) :=
        Finite.injective_iff_surjective.mp hinj
      exact (Equiv.sum_comp (Equiv.ofBijective _ ⟨hinj, hsurj⟩) (fun j => scaledPolarGap D j)).trans
        (lemma_B4_ccw_order D hU).2.2.2
    have hgap_ub (j : Fin D.B) : scaledPolarGap D j ≤ (ncB2 : ℝ) / ocK := by
      have hb3 := (lemma_B3_scaled D hU j).2
      have h1 : scaledFootprintHalfAngle D (D.boundary.owner j) ≤ (ocAlphaHiK : ℝ) / ocK := by
        have := (scaledFootprintHalfAngle_mem D hU j).2; rw [alphaMax_Q0_eq] at this; exact this.trans hc.2.2.2.2.2.2.2.2.1
      have h2 : scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next j)) ≤ (ocAlphaHiK : ℝ) / ocK := by
        have := (scaledFootprintHalfAngle_mem D hU (D.boundary.next j)).2; rw [alphaMax_Q0_eq] at this; exact this.trans hc.2.2.2.2.2.2.2.2.1
      have heq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by norm_num [ncB2, ocAlphaHiK, ocK]
      linarith only [hb3, h1, h2, heq]
    have hdist_ab : length (vsub (scaledCenter D (D.boundary.owner b)) (scaledCenter D (D.boundary.owner a))) ≤
        2 * ((1 : ℕ) : ℝ) * upperRadius := by
      have := scaled_voronoiAdjacent_length_lt' D hU hadj_ab; rw [Nat.cast_one]; linarith only [this]
    have hM1 : ((1 : ℕ) : ℝ) ≤ M0 := by rw [Nat.cast_one]; unfold M0; linarith only [Q0_gt_four]
    have hang_le : DiskCovering.Geometry.Basic.VectorAngle.angle
        (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) ≤ (ocBetaHiK : ℝ) / ocK := by
      have := owner_angle_le_two_arcsin_of_dist D hU hdist_ab hM1
      rw [Nat.cast_one] at this; exact this.trans hc.2.2.2.2.2.2.2.2.2.1
    set d1 := ∑ j : Fin r, scaledPolarGap D (ownerStep D j.val a)
    set d2 := ∑ j : Fin (D.B - r), scaledPolarGap D (ownerStep D (r + j.val) a)
    have hsplit : d1 + d2 = 2 * Real.pi := by
      have hs0 : (∑ t ∈ Finset.range D.B, scaledPolarGap D (ownerStep D t a)) = 2 * Real.pi := by
        rwa [← Fin.sum_univ_eq_sum_range]
      have hs1 : d1 = ∑ t ∈ Finset.range r, scaledPolarGap D (ownerStep D t a) :=
        Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t a)) r
      have hs2 : d2 = ∑ t ∈ Finset.range (D.B - r), scaledPolarGap D (ownerStep D (r + t) a) :=
        Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D (r + t) a)) (D.B - r)
      rw [hs1, hs2, ← Finset.sum_range_add (fun t => scaledPolarGap D (ownerStep D t a)) r (D.B - r),
          show r + (D.B - r) = D.B by omega, hs0]
    have hd1_le : d1 ≤ (r : ℝ) * ((ncB2 : ℝ) / ocK) := by
      calc d1 ≤ ∑ _j : Fin r, (ncB2 : ℝ) / ocK := Finset.sum_le_sum fun j _ => hgap_ub _
        _ = (r : ℝ) * ((ncB2 : ℝ) / ocK) := by simp
    have hd2_le : d2 ≤ ((D.B - r : ℕ) : ℝ) * ((ncB2 : ℝ) / ocK) := by
      calc d2 ≤ ∑ _j : Fin (D.B - r), (ncB2 : ℝ) / ocK := Finset.sum_le_sum fun j _ => hgap_ub _
        _ = ((D.B - r : ℕ) : ℝ) * ((ncB2 : ℝ) / ocK) := by simp
    have hd1_ne_pi : d1 ≠ Real.pi := fun hpi_eq => by
      have hgap_last := hgap_ub (ownerStep D (r - 1) a)
      have hsum_prev : (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) +
          scaledPolarGap D (ownerStep D (r - 1) a) = d1 := by
        dsimp only [d1]
        have hr_eq' : r = (r - 1) + 1 := by omega
        conv_rhs => rw [Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t a)) r,
          hr_eq', Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      have hgap_pos := (lemma_B4_ccw_order D hU).2.2.1 (ownerStep D (r - 1) a)
      have hprev_lt : (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) < Real.pi := by
        linarith only [hsum_prev, hpi_eq, hgap_pos]
      have hch_p := chain_polar_cross_and_angle D hU a hprev_lt
      have hprev_gt : 26 / 10 < (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) := by
        have hB2_lt : (ncB2 : ℝ) / ocK < 44 / 100 := by norm_num [ncB2, ocAlphaHiK, ocK]
        have hpi_gt : 314 / 100 < Real.pi := by
          have := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact (by norm_num [ncPiLoK, ocK] : (314 : ℝ) / 100 < (ncPiLoK : ℝ) / ocK).trans_le this
        linarith only [hsum_prev, hpi_eq, hgap_last, hB2_lt, hpi_gt]
      have hcos_neg : Real.cos (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) < 0 := by
        have hlt_pi : (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) < Real.pi := hprev_lt
        have hgt_hp : Real.pi / 2 < (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) := by
          have hpi_lt : Real.pi < 315 / 100 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_lt (by norm_num [ncPiHiK, ocK])
          linarith only [hprev_gt, hpi_lt]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt_hp (by linarith only [hlt_pi, Real.pi_pos])
      set p0 := scaledCenter D (D.boundary.owner a)
      set pp := scaledCenter D (D.boundary.owner (ownerStep D (r - 1) a))
      set pb := scaledCenter D (D.boundary.owner b)
      have hsq_p : 2 * M0 ^ 2 * upperRadius ^ 2 < sqDist p0 pp := by
        have h0 := (lt_div_iff₀ upperRadius_pos).mp (lemma_B1_radial_band D hU a).1
        have hp := (lt_div_iff₀ upperRadius_pos).mp (lemma_B1_radial_band D hU (ownerStep D (r - 1) a)).1
        have hsq_id := scaled_sqDist_div_four_U_sq D (D.boundary.owner a) (D.boundary.owner (ownerStep D (r - 1) a))
        rw [hch_p.1] at hsq_id
        have hu := upperRadius_pos
        have hr0 : M0 < scaledNormRadius D (D.boundary.owner a) := by
          unfold scaledNormRadius; exact (lt_div_iff₀ hu).mpr h0
        have hrp : M0 < scaledNormRadius D (D.boundary.owner (ownerStep D (r - 1) a)) := by
          unfold scaledNormRadius; exact (lt_div_iff₀ hu).mpr hp
        have hnn : 0 ≤ scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (ownerStep D (r - 1) a)) := by
          have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
          nlinarith only [hr0, hrp, hM]
        have hcos_t := mul_nonpos_of_nonneg_of_nonpos hnn hcos_neg.le
        have hM_sq : 2 * M0 ^ 2 < scaledNormRadius D (D.boundary.owner a) ^ 2 +
            scaledNormRadius D (D.boundary.owner (ownerStep D (r - 1) a)) ^ 2 -
            2 * scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (ownerStep D (r - 1) a)) *
              Real.cos (∑ j : Fin (r - 1), scaledPolarGap D (ownerStep D j.val a)) := by
          have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
          nlinarith only [hr0, hrp, hcos_t, hM]
        have hden : 0 < 4 * upperRadius ^ 2 := by positivity
        have := (div_eq_iff hden.ne').mp hsq_id
        nlinarith only [this, hM_sq, sq_pos_of_pos hu]
      have hlen_p : 5 * upperRadius < length (vsub pp p0) := by
        have hM : 358 / 100 ≤ M0 := le_trans (by norm_num [ocMLoK, ocK]) hc.2.2.2.1
        have h25 : (5 * upperRadius) ^ 2 < length (vsub pp p0) ^ 2 := by
          rw [length_sq]; have : sqNorm (vsub pp p0) = sqDist p0 pp := by dsimp [sqNorm, vsub, sqDist]; ring
          rw [this]
          have hnum : (25 : ℝ) < 2 * (358 / 100) ^ 2 := by norm_num
          have hM2 : (358 / 100 : ℝ) ^ 2 ≤ M0 ^ 2 := by nlinarith only [hM]
          nlinarith only [hsq_p, hnum, hM2, sq_pos_of_pos upperRadius_pos]
        nlinarith only [h25, length_nonneg (vsub pp p0), upperRadius_pos]
      have hstep_pb : D.boundary.next (ownerStep D (r - 1) a) = b := by
        rw [← hr_eq, ownerStep_eq_bs, ownerStep_eq_bs, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add, show r - 1 + 1 = r by omega]
      have hadj_pb : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D (r - 1) a)) (D.boundary.owner b) := by
        rw [← hstep_pb]; exact DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.boundary_next_adjacent D _
      have hlen_pb : length (vsub pb pp) < 2 * upperRadius := scaled_voronoiAdjacent_length_lt' D hU hadj_pb
      have htri : length (vsub pp p0) ≤ length (vsub pb p0) + length (vsub pb pp) := by
        have ht := nc_length_vsub_triangle pp pb p0
        have hsym : length (vsub pp pb) = length (vsub pb pp) := by
          change Real.sqrt (sqNorm (vsub pp pb)) = Real.sqrt (sqNorm (vsub pb pp))
          congr 1; dsimp only [sqNorm, vsub]; ring
        linarith only [ht, hsym]
      push_cast at hdist_ab
      linarith only [hlen_p, hlen_pb, hdist_ab, htri, upperRadius_pos]
    by_cases h1 : d1 < Real.pi
    · left
      have hch := chain_polar_cross_and_angle D hU a h1
      rw [hr_eq] at hch
      have hd1_b : d1 ≤ (ocBetaHiK : ℝ) / ocK := hch.1.symm.trans_le hang_le
      have hnum : (ocBetaHiK : ℝ) / ocK + (13 : ℝ) * ((ncB2 : ℝ) / ocK) < 2 * ((ncPiLoK : ℝ) / ocK) := by
        norm_num [ocBetaHiK, ncB2, ocAlphaHiK, ncPiLoK, ocK]
      by_contra hlt; push Not at hlt
      have h13 : ((D.B - r : ℕ) : ℝ) ≤ 13 := by exact_mod_cast (show D.B - r ≤ 13 by omega)
      have hmul : ((D.B - r : ℕ) : ℝ) * ((ncB2 : ℝ) / ocK) ≤ 13 * ((ncB2 : ℝ) / ocK) :=
        mul_le_mul_of_nonneg_right h13 (by norm_num [ncB2, ocAlphaHiK, ocK])
      linarith only [hsplit, hd1_b, hd2_le, hmul, hnum, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · right
      have h2 : d2 < Real.pi := by
        have hne : d1 ≠ Real.pi := hd1_ne_pi
        have hgt : Real.pi < d1 := lt_of_le_of_ne (le_of_not_gt h1) hne.symm
        linarith only [hsplit, hgt]
      have hd2_eq : d2 = ∑ j : Fin (D.B - r), scaledPolarGap D (ownerStep D j.val b) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; rw [← hr_eq, ownerStep_eq_bs, ownerStep_eq_bs, ownerStep_eq_bs,
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]
      have hch := chain_polar_cross_and_angle D hU b (hd2_eq ▸ h2)
      have hstep_B : ownerStep D (D.B - r) b = a := by
        rw [← hr_eq, ownerStep_eq_bs, ownerStep_eq_bs, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add,
            show r + (D.B - r) = D.B by omega, boundaryShift_B]
      dsimp only at hch
      rw [hstep_B, DiskCovering.Geometry.Basic.VectorAngle.angle_symm] at hch
      have hd2_b : d2 ≤ (ocBetaHiK : ℝ) / ocK := hd2_eq.trans_le (hch.1.symm.trans_le hang_le)
      have hnum : (ocBetaHiK : ℝ) / ocK + (13 : ℝ) * ((ncB2 : ℝ) / ocK) < 2 * ((ncPiLoK : ℝ) / ocK) := by
        norm_num [ocBetaHiK, ncB2, ocAlphaHiK, ncPiLoK, ocK]
      by_contra hlt; push Not at hlt
      have h13 : (r : ℝ) ≤ 13 := by exact_mod_cast (show r ≤ 13 by omega)
      have hmul : (r : ℝ) * ((ncB2 : ℝ) / ocK) ≤ 13 * ((ncB2 : ℝ) / ocK) :=
        mul_le_mul_of_nonneg_right h13 (by norm_num [ncB2, ocAlphaHiK, ocK])
      linarith only [hsplit, hd2_b, hd1_le, hmul, hnum, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rcases hshort_dich with hr14 | hbr14
  · -- Short arc is `a → b`.
    obtain ⟨S, hSubV, hScard, hArcIn, _, hMidIn, hDirS, _⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT a hr_ge2 hr14 (hr_eq ▸ hadj_ab)
    have hV_sub_B : (Finset.univ : Finset (Fin (r + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a)) ⊆
        BoundarySites D := by
      intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact D.boundary.owner_boundary _
    have ha_ooo : a ∈ oooBoundaryEdges D := by
      have hf0 := hArcIn ⟨0, by omega⟩
      rw [show ownerStep D 0 a = a by simp [ownerStep]] at hf0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mpr
          (by have := hSubV _ hf0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D a).1
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp this
              exact ⟨ownerStep D t.val a, ht⟩)⟩
    rw [← hAllOOO, Finset.mem_biUnion] at ha_ooo
    obtain ⟨i, _, hai⟩ := ha_ooo
    rw [dec.arcEdges_eq i, Finset.mem_image] at hai
    obtain ⟨t, _, ht⟩ := hai
    have hri_le3 : dec.capFaces i + 1 ≤ 3 := by have := hcf_le2 i; omega
    have hri_14 : dec.capFaces i + 1 + 14 ≤ D.B := by omega
    obtain ⟨Si, hSubVi, _, _, _, hMidIni, _, _⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT (dec.startIdx i)
        (by have := dec.capFaces_pos i; omega) hri_14 (dec.cut_adj i)
    have ht0 : t.val = 0 := by
      by_contra hne
      have hpos_t : 1 ≤ t.val := Nat.pos_of_ne_zero hne
      have hf_in := hMidIni ⟨t.val - 1, by omega⟩ f (by
        rw [show t.val - 1 + 1 = t.val by omega, ht, hf_val]; simp)
      have hw_rim := hSubVi f hf_in (by rw [hf_val]; simp : w ∈ f.val)
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hw_rim
      exact hwb _ hs.symm
    have hstart : dec.startIdx i = a := by
      rw [ht0, show ownerStep D 0 (dec.startIdx i) = dec.startIdx i by simp [ownerStep]] at ht; exact ht
    have hreq : r = dec.capFaces i + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hf_in := hMidIni ⟨r - 1, by omega⟩ f (by
          rw [show r - 1 + 1 = r by omega, hstart, hr_eq, hf_val]; simp)
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hSubVi f hf_in (by rw [hf_val]; simp : w ∈ f.val))
        exact hwb _ hs.symm
      · have hf_in := hMidIn ⟨dec.capFaces i, by omega⟩ (dec.backFace i)
          (Finset.mem_of_mem_inter_left (by rw [hBackSOO i, hstart]; simp))
        have hsubB : (dec.backFace i).val ⊆ BoundarySites D := (hSubV _ hf_in).trans hV_sub_B
        have hcard3 : ((dec.backFace i).val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr hsubB]; exact (dec.backFace i).card
        have := hBackCard i; omega
    have hb_eq : ownerStep D (dec.capFaces i + 1) a = b := by rw [← hreq, hr_eq]
    have hbf_eq : dec.backFace i = f := by
      have hba_S : (D.boundary.owner b, D.boundary.owner a) ∈
          DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
            (fun g => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g)) := by
        have hm : (D.boundary.owner b, D.boundary.owner a) ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S := by
          rw [hDirS, hr_eq]; simp
        exact (Finset.mem_filter.mp hm).1
      obtain ⟨g, hgS, hg_dir⟩ := Finset.mem_biUnion.mp hba_S
      have hgB : g.val ⊆ BoundarySites D := (hSubV g hgS).trans hV_sub_B
      have hbf_ne_g : dec.backFace i ≠ g := fun h => by
        have h3 : ((dec.backFace i).val ∩ BoundarySites D).card = 3 := by
          rw [h, Finset.inter_eq_left.mpr hgB]; exact g.card
        have := hBackCard i; omega
      have hbf_dir_or := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (dec.backFace i))
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover (dec.backFace i))
        (D.boundary.owner a) (D.boundary.owner b)).mpr
        ⟨D.owner_injective.ne hab,
          by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, ← hstart]; exact dec.backFace_left i,
          by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, ← hb_eq, ← hstart]; exact dec.backFace_right i⟩
      rcases hbf_dir_or with hbf_d | hbf_swap
      · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
          D.normalizedCover (dec.backFace i) f (D.boundary.owner a, D.boundary.owner b) hbf_d hdir
      · exact (hbf_ne_g (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
          D.normalizedCover (dec.backFace i) g (D.boundary.owner b, D.boundary.owner a) hbf_swap hg_dir)).elim
    exact ⟨i, hstart, hb_eq, hbf_eq⟩
  · -- Short arc is `b → a`: contradicts `(O_a, O_b) ∈ directedEdges f`.
    exfalso
    have hstep_ba : ownerStep D (D.B - r) b = a := by
      rw [← hr_eq, ownerStep_eq_bs, ownerStep_eq_bs, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add,
          show r + (D.B - r) = D.B by omega, boundaryShift_B]
    obtain ⟨S, hSubV, _, _, _, _, hDirS, _⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT b (by omega) hbr14 (hstep_ba ▸ hadj_ab.symm)
    have hab_S : (D.boundary.owner a, D.boundary.owner b) ∈
        DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
          (fun g => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g)) := by
      have hm : (D.boundary.owner a, D.boundary.owner b) ∈ DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D S := by
        rw [hDirS, hstep_ba]; simp
      exact (Finset.mem_filter.mp hm).1
    obtain ⟨g, hgS, hg_dir⟩ := Finset.mem_biUnion.mp hab_S
    have hfg := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
      D.normalizedCover f g (D.boundary.owner a, D.boundary.owner b) hdir hg_dir
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hSubV g hgS (hfg ▸ (by rw [hf_val]; simp : w ∈ f.val)))
    exact hwb _ ht.symm

/-- Unified star-sum `OCCap` constructor: supports `ue = false` AND `ue = true` for ANY `ho ≥ 1`
(left OR right end!), taking the telescoped area identity directly. -/
lemma occap_of_star_sum (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int}
    (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
    (k0 : Fin D.B) (hAct : ℕ) (hh_ge : row.2.1 ≤ hAct) (hh_le_B : hAct ≤ D.B)
    (F_cap : Finset D.Face) (hF_ge : hAct + row.2.2.1 + 2 * row.2.2.2.1 - 2 ≤ F_cap.card)
    (hNoDeep : ∀ f ∈ F_cap, ∀ z ∈ DeepSites D, z ∉ f.val)
    (ws : List (Fin D.m)) (hwlen : ws.length = row.2.2.1 + 1)
    (hw_head : ws.head? = some (D.boundary.owner k0))
    (hw_last : ws.getLast? = some (D.boundary.owner (ownerStep D hAct k0)))
    (hw_adj : ∀ i : ℕ, (hi : i + 1 < ws.length) →
      VoronoiAdjacent D.center (ws[i]'(by omega)) (ws[i + 1]'hi))
    (hrow_eta0 : row.2.2.2.2.2.2.1 = 0)
    (harea : (∑ f ∈ F_cap, scaledFaceArea D f) =
      (∑ j ∈ (Finset.univ.image fun t : Fin hAct => ownerStep D t.val k0), scaledSectorArea D j) +
      ∑ i : Fin row.2.2.1, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2)
    (hd_lt_pi : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi)
    (hd_cap : (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤ (row.2.2.2.2.2.1 : ℝ) / ocK)
    (hcond : (row.2.2.2.2.2.2.2.1 = false →
        (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
          (row.2.2.2.2.1 : ℝ) / ocK + scaledFootprintHalfAngle D (D.boundary.owner k0) +
            scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ∧
      (row.2.2.2.2.2.2.2.1 = true →
        (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
          radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) ^ 2 +
            radialRho upperRadius t2 ^ 2 -
            2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k0)) *
              radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
          (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
            d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0)) +
              2 * ((row.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius) ∨
        (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
          radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) ^ 2 +
            radialRho upperRadius t2 ^ 2 -
            2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))) *
              radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
          (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)) ≤
            d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner k0) +
              2 * ((row.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius))) :
    ∃ C : OCCap D ln ld bh,
      C.arc = Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0) ∧
      C.faces = F_cap ∧
      C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  have hu := upperRadius_pos; have hK := ocK_posR; have hc := ncConsts_sound
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  let arc : Finset (Fin D.B) := Finset.univ.image (fun j : Fin hAct => ownerStep D j.val k0)
  have harc_inj : Function.Injective (fun j : Fin hAct => ownerStep D j.val k0) := fun a b hab => by
    dsimp only at hab; rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hab)
  let sc (v : Fin D.m) : Point := ((scaledCenter D v).1 / upperRadius, (scaledCenter D v).2 / upperRadius)
  have hsc_cross (a b : Fin D.m) :
      cross (scaledCenter D a) (scaledCenter D b) / 2 / upperRadius ^ 2 = cross (sc a) (sc b) / 2 := by
    dsimp [sc, cross]; field_simp [hu.ne']
  have hsc_step_le (a b : Fin D.m) (hab : VoronoiAdjacent D.center a b) :
      sqNorm (vsub (sc b) (sc a)) / 4 ≤ 1 := by
    have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hab
    have heq : sqNorm (vsub (sc b) (sc a)) = sqDist (scaledCenter D a) (scaledCenter D b) / upperRadius ^ 2 := by
      dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_le_one (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (sq_pos_of_pos hu)]; linarith only [hsq]
  set t0 := scaledFootprintHalfAngle D (D.boundary.owner k0)
  set tm := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D hAct k0))
  set d := ∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val k0)
  have ht0 := scaledFootprintHalfAngle_mem D hU k0; rw [alphaMax_Q0_eq] at ht0
  have htm := scaledFootprintHalfAngle_mem D hU (ownerStep D hAct k0); rw [alphaMax_Q0_eq] at htm
  have hs0 : scaledNormRadius D (D.boundary.owner k0) = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU k0
  have hsm : scaledNormRadius D (D.boundary.owner (ownerStep D hAct k0)) = radialRho upperRadius tm := scaledNormRadius_eq_radialRho D hU _
  have hch_ang := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  have hd0 : 0 ≤ d := hch_ang.2.2.1
  have hd_pi : d ≤ Real.pi := hch_ang.2.2.2
  have hsum_sec : (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 =
      (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d + (∑ j ∈ arc, edgeNet D ln ld bh j) - (hAct : ℝ) * ((bh : ℝ) / ocK) := by
    have he : ∑ j ∈ arc, edgeNet D ln ld bh j =
        (hAct : ℝ) * ((bh : ℝ) / ocK) + (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 -
          (Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d := by
      unfold edgeNet
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_image_of_injective _ harc_inj, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum,
          Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h),
          Finset.sum_image (f := fun j : Fin D.B => scaledPolarGap D j) (fun a _ b _ h => harc_inj h)]
    have hsum_eq : ∑ j ∈ arc, scaledSectorArea D j = ∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0) :=
      Finset.sum_image (f := fun j : Fin D.B => scaledSectorArea D j) (fun a _ b _ h => harc_inj h)
    rw [hsum_eq] at he ⊢; rw [he]
    rw [show (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) / upperRadius ^ 2 =
      (∑ j : Fin hAct, scaledSectorArea D (ownerStep D j.val k0)) * upperRadius⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]]; ring
  have hsum_f : (∑ f ∈ F_cap, faceDef D f) =
      (F_cap.card : ℝ) * A0 - (∑ f ∈ F_cap, scaledFaceArea D f) / upperRadius ^ 2 := by
    unfold faceDef; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  have hchord_eq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) / 4 =
      (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
        2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4 := by
    have heq : sqNorm (vsub (sc (D.boundary.owner (ownerStep D hAct k0))) (sc (D.boundary.owner k0))) =
        sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D (D.boundary.owner (ownerStep D hAct k0))) / upperRadius ^ 2 := by
      dsimp [sc, sqNorm, vsub, sqDist]; field_simp [hu.ne']; ring
    rw [heq, div_div, show upperRadius ^ 2 * 4 = 4 * upperRadius ^ 2 by ring,
        scaled_sqDist_div_four_U_sq, hs0, hsm, hch_ang.1]
  have hcr_ends : cross (sc (D.boundary.owner k0)) (sc (D.boundary.owner (ownerStep D hAct k0))) / 2 =
      radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 := by
    rw [← hsc_cross, hch_ang.2.1, hs0, hsm]
  have hmeta' := hmeta
  unfold checkCapRowMeta at hmeta'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta'
  have hm13 : 1 ≤ row.2.2.1 ∧ row.2.2.1 ≤ 3 := hmeta'.1.1.1.1.1
  have hmk_chain : ∃ vs : List Point, vs.length = row.2.2.1 ∧
      (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
      (∀ v0 vr, vs = v0 :: vr → sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
        (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
      (∑ i : Fin row.2.2.1, cross (scaledCenter D (ws[i.val + 1]'(by omega))) (scaledCenter D (ws[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
        -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
    have hgo : ∀ (m0 : ℕ) (wl : List (Fin D.m)) (hm : m0 = row.2.2.1) (hwl : wl.length = m0 + 1),
        wl.head? = some (D.boundary.owner k0) → wl.getLast? = some (D.boundary.owner (ownerStep D hAct k0)) →
        (∀ i : ℕ, (hi : i + 1 < wl.length) → VoronoiAdjacent D.center (wl[i]'(by omega)) (wl[i + 1]'hi)) →
        ∃ vs : List Point, vs.length = m0 ∧ (∀ v ∈ vs, sqNorm v / 4 ≤ 1) ∧
          (∀ v0 vr, vs = v0 :: vr → sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 =
            (radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
              2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ∧
          (∑ i : Fin m0, cross (scaledCenter D (wl[i.val + 1]'(by omega))) (scaledCenter D (wl[i.val]'(by omega))) / 2) / upperRadius ^ 2 =
            -(radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 + polyAreaV vs) := by
      intro m0 wl hm hwl hwh hwlast hwadj
      match m0, wl with
      | 1, [a0, a1] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha1 : a1 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        refine ⟨[vsub (sc a1) (sc a0)], rfl, by intro v hv; simp at hv; subst hv; exact hsc_step_le _ _ (hwadj 0 (by simp)),
          by intro v0 vr h; cases h; simpa [ha0, ha1] using hchord_eq, ?_⟩
        rw [Fin.sum_univ_one]; change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = _
        rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          chain_cross_sum_m1 (sc a0) (sc a1), ha0, ha1, hcr_ends]
      | 2, [a0, a1, a2] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha2 : a2 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1)], rfl,
          by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hsc_step_le _ _ (hwadj 0 (by simp)); exact hsc_step_le _ _ (hwadj 1 (by simp)),
          by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
             have hvsum : ((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1,
                 (vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) = vsub (sc a2) (sc a0) := by dsimp [vsub]; ext <;> ring
             rw [hvsum, ha0, ha2]; exact hchord_eq, ?_⟩
        rw [Fin.sum_univ_two, add_div]
        change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
          cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = _
        rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          show cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) = -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2) by ring,
          chain_cross_sum_m2 (sc a0) (sc a1) (sc a2), ha0, ha2, hcr_ends]
      | 3, [a0, a1, a2, a3] =>
        have ha0 : a0 = D.boundary.owner k0 := by simpa using hwh
        have ha3 : a3 = D.boundary.owner (ownerStep D hAct k0) := by simpa using hwlast
        refine ⟨[vsub (sc a1) (sc a0), vsub (sc a2) (sc a1), vsub (sc a3) (sc a2)], rfl,
          by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exact hsc_step_le _ _ (hwadj 0 (by simp)); exact hsc_step_le _ _ (hwadj 1 (by simp)); exact hsc_step_le _ _ (hwadj 2 (by simp)),
          by intro v0 vr h; cases h; simp only [List.foldl_cons, List.foldl_nil]
             have hvsum : (((vsub (sc a1) (sc a0)).1 + (vsub (sc a2) (sc a1)).1) + (vsub (sc a3) (sc a2)).1,
                 ((vsub (sc a1) (sc a0)).2 + (vsub (sc a2) (sc a1)).2) + (vsub (sc a3) (sc a2)).2) = vsub (sc a3) (sc a0) := by dsimp [vsub]; ext <;> ring
             rw [hvsum, ha0, ha3]; exact hchord_eq, ?_⟩
        rw [Fin.sum_univ_three, add_div, add_div]
        change cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 +
          cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 +
          cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = _
        rw [show cross (scaledCenter D a1) (scaledCenter D a0) / 2 / upperRadius ^ 2 = -(cross (sc a0) (sc a1) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          show cross (scaledCenter D a2) (scaledCenter D a1) / 2 / upperRadius ^ 2 = -(cross (sc a1) (sc a2) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          show cross (scaledCenter D a3) (scaledCenter D a2) / 2 / upperRadius ^ 2 = -(cross (sc a2) (sc a3) / 2) by rw [hsc_cross]; dsimp [cross]; ring,
          show -(cross (sc a0) (sc a1) / 2) + -(cross (sc a1) (sc a2) / 2) + -(cross (sc a2) (sc a3) / 2) =
            -(cross (sc a0) (sc a1) / 2 + cross (sc a1) (sc a2) / 2 + cross (sc a2) (sc a3) / 2) by ring,
          chain_cross_sum_m3 (sc a0) (sc a1) (sc a2) (sc a3), ha0, ha3, hcr_ends]
      | 0, _ | _ + 4, _ => exfalso; rw [← hm] at hm13; omega
      | 1, [] | 1, [_] | 1, _ :: _ :: _ :: _ => simp at hwl
      | 2, [] | 2, [_] | 2, [_, _] | 2, _ :: _ :: _ :: _ :: _ => simp at hwl
      | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _] | 3, _ :: _ :: _ :: _ :: _ :: _ => simp at hwl
    exact hgo row.2.2.1 ws rfl hwlen hw_head hw_last hw_adj
  obtain ⟨vs, hvlen, hv_le, hv_sum, hchain_area⟩ := hmk_chain
  have hpot : (F_cap.card : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) -
      ((Q0 ^ 2 / 2 - (ln : ℝ) / ld) * d - radialRho upperRadius t0 * radialRho upperRadius tm * Real.sin d / 2 -
        polyAreaV vs) = (∑ f ∈ F_cap, faceDef D f) + (∑ j ∈ arc, edgeNet D ln ld bh j) := by
    rw [hsum_f, harea, add_div, hsum_sec, hchain_area]; ring
  rcases row with ⟨name, h, m, s, dmK, dcapK, eta0, ue, ho, xs, xlo, us, wh, cost⟩
  dsimp only at hh_ge hF_ge hd_cap hrow_eta0 hcond hvlen hv_le hv_sum hpot hmeta' ⊢
  subst hrow_eta0
  cases ue
  · have halg := cap_row_algebra_bound hrow hmeta hld hh_ge hAbh_nn hF_ge ht0.1 ht0.2 htm.1 htm.2 hd0 hd_pi hd_cap
      ⟨hcond.1, fun h1 => by cases h1⟩ hvlen hv_le hv_sum (extra := 0) ⟨fun _ => le_rfl, fun h0 => by cases h0⟩
    dsimp only at halg
    exact ⟨⟨arc, F_cap, cost, by linarith only [halg, hpot], hNoDeep⟩, rfl, rfl, rfl⟩
  · unfold checkCapCertRow at hrow; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨hlen_xs, hchain⟩, hUchk⟩, hWchk⟩, hcost⟩
    rcases hmeta' with ⟨⟨⟨⟨⟨_, hFP_ge2⟩, hdcap_pi⟩, _⟩, hho1⟩, hxs_nn⟩
    have hW_bd := checkWE1_sound_sym (ln := ln) (ld := ld) (hOrd := ho) (dcapK := dcapK) (xlo := xlo) (wHi := wh)
      hWchk (by exact_mod_cast hho1) hdcap_pi ht0.1 ht0.2 htm.1 htm.2 hd0 hd_cap (hcond.2 rfl)
    dsimp only at hW_bd
    obtain ⟨y, hy_ge, hy_ineq⟩ := checkChainXLo_sound hxs_nn hchain
    have hpoly_bd : -polyAreaV vs ≤ (us : ℝ) / ocK -
        ((xlo : ℝ) / ocK) * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
          2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) := by
      cases vs with
      | nil => cases xs with | nil => simp [checkChainXLo] at hchain | cons _ _ => simp at hvlen hlen_xs; omega
      | cons v0 vr =>
        have hneg := hy_ineq (-1) v0 vr (Or.inr rfl) (by exact hvlen.trans hlen_xs.symm)
        simp only [neg_one_mul] at hneg
        have hsum_eq := hv_sum v0 vr rfl
        have hy_term : ((xlo : ℝ) / ocK) * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
            2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) ≤
            y * ((radialRho upperRadius t0 ^ 2 + radialRho upperRadius tm ^ 2 -
              2 * radialRho upperRadius t0 * radialRho upperRadius tm * Real.cos d) / 4) := by
          have he2_nn : 0 ≤ sqNorm (vr.foldl (fun a b => (a.1 + b.1, a.2 + b.2)) v0) / 4 := by dsimp [sqNorm]; positivity
          rw [hsum_eq] at he2_nn; exact mul_le_mul_of_nonneg_right hy_ge he2_nn
        have hbind_eq : ∀ xl : List Int, (do let a ← xl; pure (a : ℝ)) = xl.map (fun a : Int => (a : ℝ)) := by
          intro xl; induction xl with | nil => rfl | cons a t ih => change (a : ℝ) :: (do let b ← t; pure (b : ℝ)) = _; rw [ih]; rfl
        have hzw_ub : ∀ (xl : List Int) (vl : List Point), xl.length = vl.length →
            (∀ x ∈ xl, 0 ≤ x) → (∀ v ∈ vl, sqNorm v / 4 ≤ 1) →
            (List.zipWith (fun x v => x / (ocK : ℝ) * (sqNorm v / 4)) (xl.map (fun a : Int => (a : ℝ))) vl).sum ≤
              ((xl.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) := by
          intro xl; induction xl with
          | nil => intro _ _ _ _; simp
          | cons x xr ih =>
            intro vl hl hx0 hv1; cases vl with
            | nil => simp at hl
            | cons v vr' =>
              simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
              rw [Int.cast_add, add_div]
              have h1 : (x : ℝ) / ocK * (sqNorm v / 4) ≤ ((max 0 x + 1 : Int) : ℝ) / ocK := by
                have hxn : 0 ≤ (x : ℝ) / ocK := div_nonneg (Int.cast_nonneg (hx0 x List.mem_cons_self)) hK.le
                exact (mul_le_of_le_one_right hxn (hv1 v List.mem_cons_self)).trans
                  (div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) hK.le)
              exact add_le_add h1 (ih vr' (by simpa using hl) (fun z hz => hx0 z (List.mem_cons_of_mem _ hz)) (fun w hw => hv1 w (List.mem_cons_of_mem _ hw)))
        have hzw := hzw_ub xs (v0 :: vr) (by rw [hlen_xs, hvlen]) hxs_nn hv_le
        have hus_le : ((xs.map (fun x => max 0 x + 1)).sum : Int) / (ocK : ℝ) ≤ (us : ℝ) / ocK :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (by simpa using hUchk)) hK.le
        rw [hbind_eq] at hneg
        change -(polyAreaV (v0 :: vr)) ≤ _ - _ at hneg
        rw [hsum_eq] at hneg
        linarith only [hneg, hy_term, hzw, hus_le]
    have hcost_r : (cost : ℝ) / ocK ≤ ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) -
        (us : ℝ) / ocK - (wh : ℝ) / ocK := by
      have hc1 := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hcost) hK.le
      have hFP_nn : (0 : ℝ) ≤ ((h + m + 2 * s - 2 : Int) : ℝ) := Int.cast_nonneg (by omega)
      have hA0 := mul_le_mul_of_nonneg_left hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hFP_nn
      push_cast at hA0 hc1 ⊢
      have hsplit : (((h : ℝ) + (m : ℝ) + 2 * (s : ℝ) - 2) * (ocA0LoK : ℝ) + (h : ℝ) * (bh : ℝ) - (us : ℝ) - (wh : ℝ)) / (ocK : ℝ) =
          ((h : ℝ) + (m : ℝ) + 2 * (s : ℝ) - 2) * ((ocA0LoK : ℝ) / ocK) + (h : ℝ) * ((bh : ℝ) / ocK) -
          (us : ℝ) / ocK - (wh : ℝ) / ocK := by ring
      rw [hsplit] at hc1; linarith only [hc1, hA0]
    have hF_pad : ((h + m + 2 * s - 2 : Int) : ℝ) * A0 + (h : ℝ) * ((bh : ℝ) / ocK) ≤
        (F_cap.card : ℝ) * A0 + (hAct : ℝ) * ((bh : ℝ) / ocK) := by
      have hdh : (0 : ℝ) ≤ (hAct : ℝ) - (h : ℝ) := by
        have hle : (h : ℝ) ≤ (hAct : ℝ) := by exact_mod_cast hh_ge
        linarith only [hle]
      have hdf : ((hAct : ℝ) - (h : ℝ)) * A0 ≤ ((F_cap.card : ℝ) - ((h + m + 2 * s - 2 : Int) : ℝ)) * A0 := by
        apply mul_le_mul_of_nonneg_right _ A0_pos.le
        have h1 : ((hAct + m + 2 * s - 2 : ℕ) : ℝ) ≤ (F_cap.card : ℝ) := by exact_mod_cast hF_ge
        have h2 : ((h + m + 2 * s - 2 : Int) : ℝ) + ((hAct : ℝ) - (h : ℝ)) = ((hAct + m + 2 * s - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ hAct + m + 2 * s)]; push_cast; ring
        linarith only [h1, h2]
      linarith only [hdf, mul_nonneg hdh hAbh_nn]
    exact ⟨⟨arc, F_cap, cost, by linarith only [hcost_r, hF_pad, hW_bd, hpoly_bd, hpot], hNoDeep⟩, rfl, rfl, rfl⟩

/-- Decomposition of a single positively oriented `(w, O_a, O_b)` boundary-facing star step
into either `1` ordinary boundary edge (`dec = none`) or `1` absorbed `dec` cap (`dec = some i`). -/
lemma owner_step_of_star_pair (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (_hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    {w : Fin D.m} (hwInt : w ∈ D.interiorSites)
    {a b : Fin D.B} (hab : a ≠ b)
    (f : D.Face) (hf_val : f.val = {w, D.boundary.owner a, D.boundary.owner b})
    (hdir : (D.boundary.owner a, D.boundary.owner b) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)) :
    (ownerStep D 1 a = b ∧
      cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) / 2 =
        scaledSectorArea D a) ∨
    (∃ i : Fin nCut,
      dec.startIdx i = a ∧
      ownerStep D (dec.capFaces i + 1) a = b ∧
      dec.backFace i = f ∧
      cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) / 2 =
        (∑ j ∈ dec.arcEdges i, scaledSectorArea D j) - (∑ g ∈ dec.excisedFaces i, scaledFaceArea D g)) := by
  by_cases h1 : ownerStep D 1 a = b
  · left; refine ⟨h1, ?_⟩
    have hn : D.boundary.next a = b := h1
    rw [← hn, scaledSectorArea_eq_half_cross' D hT.1 a]
  · right
    have hnot2 : ownerStep D 1 b ≠ a := fun h2 => by
      have hn : D.boundary.next b = a := h2
      have hbf_f : f = boundaryEdgeFace D b :=
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D b (by rw [hf_val]; simp) (by rw [hf_val, hn]; simp)
      have hbd_dir : (D.boundary.owner b, D.boundary.owner a) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D b)) := by
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D b, hn]; simp
      have hwb : D.boundary.owner a ≠ D.boundary.owner b := D.owner_injective.ne hab
      rw [hbf_f] at hdir
      have hv_pos := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid
        D.normalizedCover (boundaryEdgeFace D b)
      have hne_ab := hv_pos.1.1
      have hne_bc := hv_pos.2.1.1
      have hne_ca := hv_pos.2.2.1
      simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir hbd_dir
      rcases hbd_dir with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases hdir with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
        simp_all
    obtain ⟨i, hst, hbe, hbf⟩ :=
      oo_chord_short_matches_dec D hT hm30 hB17 dec hAllOOO _hExcB hBackCard hBackSOO hcf_le2 hwInt hab h1 hnot2 f hf_val hdir
    refine ⟨i, hst, hbe, hbf, ?_⟩
    have htel := dec.telescope_cap i
    rw [hst, hbe] at htel
    exact htel.symm


/-! ### Section 2.3C-2: `StarChordChain`, Single-Pocket (`c1_*`), & Dual-Ear (`a4`) Caps -/

lemma ownerStep_add' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (a b : ℕ) (k : Fin D.B) :
    ownerStep D b (ownerStep D a k) = ownerStep D (a + b) k := by
  rw [ownerStep_eq_bs, ownerStep_eq_bs, ownerStep_eq_bs, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_add]

/-- Helper: `∑ i: Fin t, hStep i < D.B` whenever no `bs 0` lies strictly inside any absorbed `dec` chord. -/
private lemma star_hAct_lt_B (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (_hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    {t : ℕ} (ht_pos : 1 ≤ t) (bs : Fin (t + 1) → Fin D.B)
    (hbs_inj : Function.Injective (fun r : Fin (t + 1) => bs r))
    (hStep : Fin t → ℕ)
    (absOpt : Fin t → Option (Fin nCut))
    (hStep_eq : ∀ i : Fin t, hStep i = match absOpt i with | none => 1 | some c => dec.capFaces c + 1)
    (hStep_end : ∀ i : Fin t, ownerStep D (hStep i) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩)
    (hAbs_st : ∀ (i : Fin t) (c : Fin nCut), absOpt i = some c → dec.startIdx c = bs ⟨i.val, by omega⟩)
    (hNoBS0_int : ∀ (i : Fin t) (c : Fin nCut), absOpt i = some c →
      ∀ q : ℕ, 0 < q → q < dec.capFaces c + 1 → ownerStep D q (dec.startIdx c) ≠ bs ⟨0, by omega⟩) :
    (∑ i : Fin t, hStep i) ≤ D.B := by
  let pref (r : ℕ) : ℕ := ∑ i : Fin t, if i.val < r then hStep i else 0
  have hpref_0 : pref 0 = 0 := by simp [pref]
  have hpref_succ (r : ℕ) (hr : r < t) : pref (r + 1) = pref r + hStep ⟨r, hr⟩ := by
    dsimp only [pref]
    have hsplit : ∀ i : Fin t, (if i.val < r + 1 then hStep i else 0) =
        (if i.val < r then hStep i else 0) + (if i = ⟨r, hr⟩ then hStep i else 0) := by
      intro i; by_cases h1 : i.val < r
      · have h2 : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : i.val < r + 1 := by omega
        simp [h1, h2, hlt]
      · by_cases h2 : i.val = r
        · have heq : i = ⟨r, hr⟩ := Fin.ext h2
          subst heq
          simp
        · have hne : i ≠ ⟨r, hr⟩ := fun h => h2 (congrArg Fin.val h)
          have hnl : ¬ i.val < r + 1 := by omega
          simp [h1, hne, hnl]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hpref_step (r : ℕ) (hr : r ≤ t) : ownerStep D (pref r) (bs ⟨0, by omega⟩) = bs ⟨r, by omega⟩ := by
    induction r with
    | zero => rw [hpref_0]; simp [ownerStep]
    | succ n ih => rw [hpref_succ n (by omega), ← ownerStep_add', ih (by omega), hStep_end ⟨n, by omega⟩]
  have hpref_le : ∀ r : ℕ, r ≤ t → pref r ≤ D.B := by
    intro r; induction r with
    | zero => intro _; rw [hpref_0]; omega
    | succ n ih =>
      intro hle
      have hprev := ih (by omega)
      rw [hpref_succ n (by omega)]
      by_contra hgt; push Not at hgt
      have hlt : pref n < D.B := by
        by_contra hge; have heq : pref n = D.B := by omega
        have hbs_eq : bs ⟨n, by omega⟩ = bs ⟨0, by omega⟩ := by
          rw [← hpref_step n (by omega), heq, ownerStep_eq_bs, boundaryShift_B]
        have hn0 : n = 0 := congrArg Fin.val (hbs_inj hbs_eq)
        rw [hn0, hpref_0] at heq; omega
      have hq_pos : 0 < D.B - pref n := by omega
      have hq_lt : D.B - pref n < hStep ⟨n, by omega⟩ := by omega
      cases hc' : absOpt ⟨n, by omega⟩ with
      | none =>
        have hcf := hStep_eq ⟨n, by omega⟩; rw [hc'] at hcf; dsimp only at hcf; omega
      | some c =>
        have hst := hAbs_st ⟨n, by omega⟩ c hc'
        have hcf := hStep_eq ⟨n, by omega⟩; rw [hc'] at hcf; dsimp only at hcf
        rw [hcf] at hq_lt
        have heq0 : ownerStep D (D.B - pref n) (dec.startIdx c) = bs ⟨0, by omega⟩ := by
          rw [hst, ← hpref_step n (by omega), ownerStep_add',
              show pref n + (D.B - pref n) = D.B by omega, ownerStep_eq_bs, boundaryShift_B]
        exact hNoBS0_int ⟨n, by omega⟩ c hc' (D.B - pref n) hq_pos hq_lt heq0
  have := hpref_le t le_rfl
  have ht_eq : pref t = ∑ i : Fin t, hStep i := Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  linarith only [this, ht_eq]

/-- Helper: strict-interior vertices of a `dec` cap (`dec.capFaces c ≤ 2`) cannot be adjacent
to any `w ∈ D.interiorSites`. -/
private lemma dec_no_interior_on_strict_mid (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (c : Fin nCut) {q : ℕ} (hq1 : 0 < q) (hq2 : q < dec.capFaces c + 1)
    {w : Fin D.m} (hwInt : w ∈ D.interiorSites) :
    ¬ VoronoiAdjacent D.center w (D.boundary.owner (ownerStep D q (dec.startIdx c))) := by
  intro hadj
  have hri14 : dec.capFaces c + 1 + 14 ≤ D.B := by have := hcf_le2 c; omega
  obtain ⟨S, hSubV, _, _, _, hMidIn, _, _⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT (dec.startIdx c)
      (by have := dec.capFaces_pos c; omega) hri14 (dec.cut_adj c)
  have hw_nb : w ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt
  let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb
    ⟨D.boundary.owner (ownerStep D q (dec.startIdx c)), hadj⟩
  have hfS := hMidIn ⟨q - 1, by omega⟩ st.face
    (by
      have hq' : (⟨q - 1, by omega⟩ : Fin (dec.capFaces c)).val + 1 = q := by dsimp only; omega
      rw [hq', st.complete_faces]; simp)
  have hw_rim := hSubV st.face hfS (by show w ∈ (st.face.val).val; rw [st.complete_faces]; simp)
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hw_rim
  exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (hs ▸ D.boundary.owner_boundary _)

structure StarChordChain (D : RadialStrictVoronoiCover 30 radius)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (t : ℕ) (bs : Fin (t + 1) → Fin D.B) (fs : Fin t → D.Face) where
  hStep : Fin t → ℕ
  absOpt : Fin t → Option (Fin nCut)
  hAct : ℕ
  hAct_eq : hAct = ∑ i : Fin t, hStep i
  hAct_le_B : hAct ≤ D.B
  hStep_eq : ∀ i : Fin t, hStep i = match absOpt i with | none => 1 | some c => dec.capFaces c + 1
  hStep_pos : ∀ i : Fin t, 1 ≤ hStep i
  hStep_le3 : ∀ i : Fin t, hStep i ≤ 3
  hStep_end : ∀ i : Fin t, ownerStep D (hStep i) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩
  hEnd : ownerStep D hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩
  hAbs_spec : ∀ (i : Fin t) (c : Fin nCut), absOpt i = some c →
    dec.startIdx c = bs ⟨i.val, by omega⟩ ∧
    ownerStep D (dec.capFaces c + 1) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ ∧
    dec.backFace c = fs i
  hAbs_inj : ∀ (i j : Fin t) (c : Fin nCut), absOpt i = some c → absOpt j = some c → i = j
  arc_all : Finset (Fin D.B)
  arc_eq : arc_all = Finset.univ.image (fun j : Fin hAct => ownerStep D j.val (bs ⟨0, by omega⟩))
  exc_all : Finset D.Face
  exc_eq : exc_all = Finset.univ.biUnion (fun i : Fin t =>
    match absOpt i with | none => ∅ | some c => dec.excisedFaces c)
  exc_card : exc_all.card = hAct - t
  hsum_area : (∑ i : Fin t,
      cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
        (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) =
    (∑ j ∈ arc_all, scaledSectorArea D j) - (∑ g ∈ exc_all, scaledFaceArea D g)
  hdp_all : ∀ {u : Point}, 0 < length u →
    (∀ r : Fin (t + 1), 0 < dot u (scaledCenter D (D.boundary.owner (bs r)))) →
    (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))) < Real.pi
  hAbs_in_arc : ∀ (i : Fin t) (c : Fin nCut), absOpt i = some c → dec.arcEdges c ⊆ arc_all
  hNoExc_arc : ∀ j ∈ arc_all,
    (∀ (i : Fin t) (c : Fin nCut), absOpt i = some c → j ∉ dec.arcEdges c) →
    ∃ i : Fin t, absOpt i = none ∧ j = bs ⟨i.val, by omega⟩
  hExc_sub_B : ∀ g ∈ exc_all, g.val ⊆ BoundarySites D

lemma build_star_chord_chain (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (t : ℕ) (ht_pos : 1 ≤ t) (bs : Fin (t + 1) → Fin D.B) (fs : Fin t → D.Face)
    (ws_v : Fin t → Fin D.m)
    (hws_int : ∀ i : Fin t, ws_v i ∈ D.interiorSites)
    (hbs_inj : Function.Injective bs)
    (hbs_ne : ∀ i : Fin t, bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩)
    (hfs_val : ∀ i : Fin t, (fs i).val = {ws_v i, D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)})
    (hfs_dir : ∀ i : Fin t, (D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)))
    (hfs_inj : Function.Injective fs) :
    Nonempty (StarChordChain D dec t bs fs) := by
  have hU := hT.1; have hc := ncConsts_sound
  have hpair (i : Fin t) := owner_step_of_star_pair D hT hm30 hB17 dec hAllOOO hExcB hBackCard
    hBackSOO hcf_le2 (hws_int i) (hbs_ne i) (fs i) (hfs_val i) (hfs_dir i)
  classical
  let absOpt : Fin t → Option (Fin nCut) := fun i =>
    if h : ∃ c : Fin nCut, dec.startIdx c = bs ⟨i.val, by omega⟩ ∧
        ownerStep D (dec.capFaces c + 1) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ ∧
        dec.backFace c = fs i ∧
        cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 =
          (∑ j ∈ dec.arcEdges c, scaledSectorArea D j) - (∑ g ∈ dec.excisedFaces c, scaledFaceArea D g)
    then some h.choose else none
  let hStep : Fin t → ℕ := fun i => match absOpt i with | none => 1 | some c => dec.capFaces c + 1
  have hStep_pos (i : Fin t) : 1 ≤ hStep i := by
    cases hc' : absOpt i with
    | none => simp [hStep, hc']
    | some c => have := dec.capFaces_pos c; simp [hStep, hc']
  have hStep_le3 (i : Fin t) : hStep i ≤ 3 := by
    cases hc' : absOpt i with
    | none => simp [hStep, hc']
    | some c => have := hcf_le2 c; simp [hStep, hc']; omega
  have hAbs_spec (i : Fin t) (c : Fin nCut) (hc' : absOpt i = some c) :
      dec.startIdx c = bs ⟨i.val, by omega⟩ ∧
      ownerStep D (dec.capFaces c + 1) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ ∧
      dec.backFace c = fs i := by
    dsimp only [absOpt] at hc'; split_ifs at hc' with hex
    · cases hc'; exact ⟨hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩
  have hStep_end (i : Fin t) : ownerStep D (hStep i) (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
    dsimp only [hStep, absOpt]; split_ifs with hex
    · exact hex.choose_spec.2.1
    · rcases hpair i with ⟨h1, _⟩ | hex'
      · exact h1
      · exact (hex hex').elim
  have hAbs_inj (i j : Fin t) (c : Fin nCut) (hi : absOpt i = some c) (hj : absOpt j = some c) : i = j :=
    hfs_inj ((hAbs_spec i c hi).2.2.symm.trans (hAbs_spec j c hj).2.2)
  have hhAct_le : (∑ i : Fin t, hStep i) ≤ D.B :=
    star_hAct_lt_B D hT hB17 dec hcf_le2 ht_pos bs hbs_inj hStep absOpt
      (fun _ => rfl) hStep_end (fun i c hc' => (hAbs_spec i c hc').1)
      (fun _ c _ q hq1 hq2 heq => by
        have hadj0 : VoronoiAdjacent D.center (ws_v ⟨0, by omega⟩) (D.boundary.owner (bs ⟨0, by omega⟩)) :=
          DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (fs ⟨0, by omega⟩)
            (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (hws_int ⟨0, by omega⟩) (h ▸ D.boundary.owner_boundary _))
            (by rw [hfs_val]; simp) (by rw [hfs_val]; simp)
        exact dec_no_interior_on_strict_mid D hT hB17 dec hcf_le2 c hq1 hq2 (hws_int ⟨0, by omega⟩) (heq ▸ hadj0))
  let pref (r : ℕ) : ℕ := ∑ i : Fin t, if i.val < r then hStep i else 0
  have hpref_0 : pref 0 = 0 := by simp [pref]
  have hpref_succ (r : ℕ) (hr : r < t) : pref (r + 1) = pref r + hStep ⟨r, hr⟩ := by
    dsimp only [pref]
    have hsplit : ∀ i : Fin t, (if i.val < r + 1 then hStep i else 0) =
        (if i.val < r then hStep i else 0) + (if i = ⟨r, hr⟩ then hStep i else 0) := by
      intro i; by_cases h1 : i.val < r
      · have h2 : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : i.val < r + 1 := by omega
        simp [h1, h2, hlt]
      · by_cases h2 : i.val = r
        · have heq : i = ⟨r, hr⟩ := Fin.ext h2
          subst heq
          simp
        · have hne : i ≠ ⟨r, hr⟩ := fun h => h2 (congrArg Fin.val h)
          have hnl : ¬ i.val < r + 1 := by omega
          simp [h1, hne, hnl]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  let hAct : ℕ := ∑ i : Fin t, hStep i
  have hpref_t : pref t = hAct := Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hpref_step (r : ℕ) (hr : r ≤ t) : ownerStep D (pref r) (bs ⟨0, by omega⟩) = bs ⟨r, by omega⟩ := by
    induction r with
    | zero => rw [hpref_0]; simp [ownerStep]
    | succ n ih => rw [hpref_succ n (by omega), ← ownerStep_add', ih (by omega), hStep_end ⟨n, by omega⟩]
  have hEnd : ownerStep D hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ := by rw [← hpref_t]; exact hpref_step t le_rfl
  let arc_all : Finset (Fin D.B) := Finset.univ.image (fun j : Fin hAct => ownerStep D j.val (bs ⟨0, by omega⟩))
  let exc_all : Finset D.Face := Finset.univ.biUnion (fun i : Fin t =>
    match absOpt i with | none => ∅ | some c => dec.excisedFaces c)
  have harc_inj : Function.Injective (fun j : Fin hAct => ownerStep D j.val (bs ⟨0, by omega⟩)) := fun a b hab => by
    dsimp only at hab; rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
    exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp hab)
  have hpref_mono {a b : ℕ} (hab : a ≤ b) : pref a ≤ pref b :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  have hseg_eq (i : Fin t) :
      (Finset.univ.image fun q : Fin (hStep i) => ownerStep D (pref i.val + q.val) (bs ⟨0, by omega⟩)) =
      match absOpt i with | none => {bs ⟨i.val, by omega⟩} | some c => dec.arcEdges c := by
    cases hc' : absOpt i with
    | none =>
      have h1 : hStep i = 1 := by simp [hStep, hc']
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl⟩; have hq0 : q.val = 0 := by omega
        rw [hq0, add_zero]; exact hpref_step i.val (by omega)
      · rintro rfl; exact ⟨⟨0, by omega⟩, by rw [add_zero]; exact hpref_step i.val (by omega)⟩
    | some c =>
      have h1 : hStep i = dec.capFaces c + 1 := by simp [hStep, hc']
      have hst := (hAbs_spec i c hc').1
      dsimp only
      rw [dec.arcEdges_eq c, hst]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨⟨q.val, by omega⟩, by rw [← ownerStep_add', hpref_step i.val (by omega)]⟩
      · rintro ⟨q, rfl⟩; exact ⟨⟨q.val, by omega⟩, by rw [← ownerStep_add', hpref_step i.val (by omega)]⟩
  have hseg_disj : Pairwise fun i j : Fin t =>
      Disjoint (Finset.univ.image fun q : Fin (hStep i) => ownerStep D (pref i.val + q.val) (bs ⟨0, by omega⟩))
               (Finset.univ.image fun q : Fin (hStep j) => ownerStep D (pref j.val + q.val) (bs ⟨0, by omega⟩)) := by
    intro i j hij; refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨q1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q2, _, hEq⟩ := Finset.mem_image.mp h2
    have hlt1 : pref i.val + q1.val < hAct := by
      have hs1 := hpref_succ i.val i.isLt; rw [Fin.eta] at hs1
      have hm1 := hpref_mono (show i.val + 1 ≤ t by omega); omega
    have hlt2 : pref j.val + q2.val < hAct := by
      have hs2 := hpref_succ j.val j.isLt; rw [Fin.eta] at hs2
      have hm2 := hpref_mono (show j.val + 1 ≤ t by omega); omega
    have heq_n := congrArg Fin.val (harc_inj (a₁ := ⟨pref i.val + q1.val, hlt1⟩) (a₂ := ⟨pref j.val + q2.val, hlt2⟩) hEq.symm)
    dsimp only at heq_n
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hs1 := hpref_succ i.val i.isLt; rw [Fin.eta] at hs1
      have hm1 := hpref_mono (show i.val + 1 ≤ j.val by omega); omega
    · have hs2 := hpref_succ j.val j.isLt; rw [Fin.eta] at hs2
      have hm2 := hpref_mono (show j.val + 1 ≤ i.val by omega); omega
  have harc_biUnion : Finset.univ.biUnion (fun i : Fin t =>
      Finset.univ.image fun q : Fin (hStep i) => ownerStep D (pref i.val + q.val) (bs ⟨0, by omega⟩)) = arc_all := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, arc_all]
    constructor
    · rintro ⟨i, q, rfl⟩
      have hlt : pref i.val + q.val < hAct := by
        have hs1 := hpref_succ i.val i.isLt; rw [Fin.eta] at hs1
        have hm1 := hpref_mono (show i.val + 1 ≤ t by omega); omega
      exact ⟨⟨pref i.val + q.val, hlt⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have hex : ∀ r : ℕ, r ≤ t → j.val < pref r →
          ∃ i : Fin t, i.val < r ∧ pref i.val ≤ j.val ∧ j.val < pref i.val + hStep i := by
        intro r; induction r with
        | zero => intro _ hlt; rw [hpref_0] at hlt; omega
        | succ n ih =>
          intro hle hlt; by_cases h1 : j.val < pref n
          · obtain ⟨i, hi1, hi2, hi3⟩ := ih (by omega) h1; exact ⟨i, by omega, hi2, hi3⟩
          · rw [hpref_succ n (by omega)] at hlt
            exact ⟨⟨n, by omega⟩, Nat.lt_succ_self n, le_of_not_gt h1, hlt⟩
      obtain ⟨i, _, hi2, hi3⟩ := hex t le_rfl (by rw [hpref_t]; exact j.isLt)
      exact ⟨i, ⟨j.val - pref i.val, by omega⟩, by congr 1; dsimp only; omega⟩
  have hexc_disj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun i =>
      match absOpt i with | none => ∅ | some c => dec.excisedFaces c) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    cases hi : absOpt i with
    | none => simp
    | some ci =>
      cases hj : absOpt j with
      | none => simp
      | some cj => exact dec.excisedFaces_disj (fun h => hij (hAbs_inj i j ci hi (by rwa [h])))
  have hexc_card : exc_all.card = hAct - t := by
    dsimp only [exc_all]; rw [Finset.card_biUnion hexc_disj]
    have hsum_eq : (∑ i : Fin t, (match absOpt i with | none => (∅ : Finset D.Face) | some c => dec.excisedFaces c).card) + (∑ _i : Fin t, 1) = hAct := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hc' : absOpt i with
      | none => simp [hStep, hc']
      | some c => simp [hStep, hc', dec.excisedFaces_card c]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum_eq
    omega
  have hsum_area : (∑ i : Fin t,
      cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
        (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) =
      (∑ j ∈ arc_all, scaledSectorArea D j) - (∑ g ∈ exc_all, scaledFaceArea D g) := by
    have hsec : ∑ j ∈ arc_all, scaledSectorArea D j =
        ∑ i : Fin t, ∑ j ∈ (match absOpt i with | none => {bs ⟨i.val, by omega⟩} | some c => dec.arcEdges c),
          scaledSectorArea D j := by
      rw [← harc_biUnion, Finset.sum_biUnion (fun i _ j _ hij => hseg_disj hij)]
      exact Finset.sum_congr rfl fun i _ => by rw [hseg_eq i]
    have hexc : ∑ g ∈ exc_all, scaledFaceArea D g =
        ∑ i : Fin t, ∑ g ∈ (match absOpt i with | none => (∅ : Finset D.Face) | some c => dec.excisedFaces c),
          scaledFaceArea D g := Finset.sum_biUnion hexc_disj
    rw [hsec, hexc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [absOpt]; split_ifs with hex
    · exact hex.choose_spec.2.2.2
    · simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero]
      rcases hpair i with ⟨_, hsc⟩ | hex'
      · exact hsc
      · exact (hex hex').elim
  have hdp_all : ∀ {u : Point}, 0 < length u →
      (∀ r : Fin (t + 1), 0 < dot u (scaledCenter D (D.boundary.owner (bs r)))) →
      (∑ j : Fin hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))) < Real.pi := by
    intro u hu hdp_r
    refine chainPolarSpan_lt_pi_of_halfplane D hU hu (bs ⟨0, by omega⟩) hAct fun j hj => ?_
    by_cases hje : j = hAct
    · subst hje; rw [hEnd]; exact hdp_r ⟨t, by omega⟩
    · have hjlt : j < hAct := by omega
      have hex : ∀ r : ℕ, r ≤ t → j < pref r →
          ∃ i : Fin t, pref i.val ≤ j ∧ j < pref i.val + hStep i := by
        intro r; induction r with
        | zero => intro _ hlt; rw [hpref_0] at hlt; omega
        | succ n ih =>
          intro hle hlt; by_cases h1 : j < pref n
          · obtain ⟨i, hi2, hi3⟩ := ih (by omega) h1; exact ⟨i, hi2, hi3⟩
          · rw [hpref_succ n (by omega)] at hlt
            exact ⟨⟨n, by omega⟩, le_of_not_gt h1, hlt⟩
      obtain ⟨i, hi1, hi2⟩ := hex t le_rfl (by rw [hpref_t]; exact hjlt)
      set q := j - pref i.val
      have hjeq : ownerStep D j (bs ⟨0, by omega⟩) = ownerStep D q (bs ⟨i.val, by omega⟩) := by
        rw [show j = pref i.val + q by omega, ← ownerStep_add', hpref_step i.val (by omega)]
      rw [hjeq]
      by_cases hq0 : q = 0
      · rw [hq0, show ownerStep D 0 (bs ⟨i.val, by omega⟩) = bs ⟨i.val, by omega⟩ by simp [ownerStep]]
        exact hdp_r ⟨i.val, by omega⟩
      · cases hc' : absOpt i with
        | none =>
          have : hStep i = 1 := by simp [hStep, hc']
          omega
        | some c =>
          have hst := (hAbs_spec i c hc').1
          have hsh : (∑ m : Fin (hStep i), scaledPolarGap D (ownerStep D m.val (bs ⟨i.val, by omega⟩))) < Real.pi := by
            have h1 := dec.cut_short c; rw [hst] at h1
            have hhi : hStep i = dec.capFaces c + 1 := by simp [hStep, hc']
            have h2 := h1.trans hc.2.2.2.2.2.2.2.2.2.1
            have hlt_b : (ocBetaHiK : ℝ) / ocK < (ncPiLoK : ℝ) / ocK := by norm_num [ocBetaHiK, ncPiLoK, ocK]
            rw [hhi]; exact h2.trans_lt (hlt_b.trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          have hpos_all (k : Fin D.B) : 0 < scaledPolarGap D k := (lemma_B4_ccw_order D hU).2.2.1 k
          have hsum_s : (∑ m : Fin q, scaledPolarGap D (ownerStep D m.val (bs ⟨i.val, by omega⟩))) +
              (∑ m : Fin (hStep i - q), scaledPolarGap D (ownerStep D (q + m.val) (bs ⟨i.val, by omega⟩))) =
              ∑ m : Fin (hStep i), scaledPolarGap D (ownerStep D m.val (bs ⟨i.val, by omega⟩)) := by
            let g : ℕ → ℝ := fun m => scaledPolarGap D (ownerStep D m (bs ⟨i.val, by omega⟩))
            change (∑ m : Fin q, g m.val) + (∑ m : Fin (hStep i - q), g (q + m.val)) = ∑ m : Fin (hStep i), g m.val
            rw [Fin.sum_univ_eq_sum_range g q, Fin.sum_univ_eq_sum_range (fun m => g (q + m)) (hStep i - q),
                Fin.sum_univ_eq_sum_range g (hStep i), ← Finset.sum_range_add g q (hStep i - q),
                show q + (hStep i - q) = hStep i by omega]
          have hp1 : 0 < ∑ m : Fin q, scaledPolarGap D (ownerStep D m.val (bs ⟨i.val, by omega⟩)) :=
            Finset.sum_pos (fun _ _ => hpos_all _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hp2 : 0 < ∑ m : Fin (hStep i - q), scaledPolarGap D (ownerStep D (q + m.val) (bs ⟨i.val, by omega⟩)) :=
            Finset.sum_pos (fun _ _ => hpos_all _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hlt1 : (∑ m : Fin q, scaledPolarGap D (ownerStep D m.val (bs ⟨i.val, by omega⟩))) < Real.pi := by linarith only [hsum_s, hp2, hsh]
          have hlt2 : (∑ m : Fin (hStep i - q), scaledPolarGap D (ownerStep D (q + m.val) (bs ⟨i.val, by omega⟩))) < Real.pi := by linarith only [hsum_s, hp1, hsh]
          have hch1 := chain_polar_cross_and_angle D hU (bs ⟨i.val, by omega⟩) hlt1
          have hch_full := chain_polar_cross_and_angle D hU (bs ⟨i.val, by omega⟩) hsh
          have hgap2_eq : (∑ m : Fin (hStep i - q), scaledPolarGap D (ownerStep D m.val (ownerStep D q (bs ⟨i.val, by omega⟩)))) =
              ∑ m : Fin (hStep i - q), scaledPolarGap D (ownerStep D (q + m.val) (bs ⟨i.val, by omega⟩)) :=
            Finset.sum_congr rfl fun m _ => by rw [ownerStep_add']
          have hch2 := chain_polar_cross_and_angle D hU (ownerStep D q (bs ⟨i.val, by omega⟩)) (hgap2_eq ▸ hlt2)
          have hstep2 : ownerStep D (hStep i - q) (ownerStep D q (bs ⟨i.val, by omega⟩)) = bs ⟨i.val + 1, by omega⟩ := by
            rw [ownerStep_add', show q + (hStep i - q) = hStep i by omega, hStep_end i]
          rw [hstep2] at hch2; rw [hStep_end i] at hch_full
          have hpos_r (k : Fin D.B) : 0 < scaledNormRadius D (D.boundary.owner k) := by
            have hb := (lemma_B1_radial_band D hU k).1
            have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
            linarith only [hb, hM]
          have hcr_pos (ka kb : Fin D.B) (ang : ℝ) (ha0 : 0 < ang) (hapi : ang < Real.pi)
              (h : cross (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) / 2 / upperRadius ^ 2 =
                scaledNormRadius D (D.boundary.owner ka) * scaledNormRadius D (D.boundary.owner kb) * Real.sin ang / 2) :
              0 < cross (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) := by
            have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
            have hrhs : 0 < scaledNormRadius D (D.boundary.owner ka) * scaledNormRadius D (D.boundary.owner kb) * Real.sin ang / 2 :=
              div_pos (mul_pos (mul_pos (hpos_r ka) (hpos_r kb)) (Real.sin_pos_of_pos_of_lt_pi ha0 hapi)) (by norm_num)
            have : 0 < cross (scaledCenter D (D.boundary.owner ka)) (scaledCenter D (D.boundary.owner kb)) / 2 / upperRadius ^ 2 := h.symm ▸ hrhs
            rw [div_div] at this
            exact (div_pos_iff_of_pos_right (by positivity)).mp this
          exact dot_pos_of_ccw_between
            (hcr_pos _ _ _ hp1 hlt1 hch1.2.1)
            (hcr_pos _ _ _ (hgap2_eq ▸ hp2) (hgap2_eq ▸ hlt2) hch2.2.1)
            (hcr_pos _ _ _ (by linarith only [hsum_s, hp1, hp2]) hsh hch_full.2.1)
            (hdp_r ⟨i.val, by omega⟩) (hdp_r ⟨i.val + 1, by omega⟩)
  exact ⟨{
    hStep := hStep, absOpt := absOpt, hAct := hAct, hAct_eq := rfl, hAct_le_B := hhAct_le,
    hStep_eq := fun _ => rfl, hStep_pos := hStep_pos, hStep_le3 := hStep_le3,
    hStep_end := hStep_end, hEnd := hEnd, hAbs_spec := hAbs_spec, hAbs_inj := hAbs_inj,
    arc_all := arc_all, arc_eq := rfl, exc_all := exc_all, exc_eq := rfl,
    exc_card := hexc_card, hsum_area := hsum_area, hdp_all := hdp_all,
    hAbs_in_arc := fun i c hc' x hx => by
      rw [← harc_biUnion, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, by rw [hseg_eq i, hc']; exact hx⟩,
    hNoExc_arc := fun j hj hno => by
      rw [← harc_biUnion, Finset.mem_biUnion] at hj
      obtain ⟨i, _, hji⟩ := hj; rw [hseg_eq i] at hji
      cases hc' : absOpt i with
      | none => rw [hc', Finset.mem_singleton] at hji; exact ⟨i, hc', hji⟩
      | some c => rw [hc'] at hji; exact (hno i c hc' hji).elim,
    hExc_sub_B := fun g hg => by
      dsimp only [exc_all] at hg; obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp hg
      cases hc' : absOpt i with
      | none => rw [hc'] at hgi; simp at hgi
      | some c => rw [hc'] at hgi; exact hExcB c g hgi
  }⟩

/-- Gap bounds for a `StarChordChain` (all-`dec`, 2-`e1`+1-ord, left/right 1-`dec`+ord, middle 1-`dec`+ord). -/
lemma starChordChain_gap_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius)
    {nCut kSum : ℕ} {dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum}
    (hcf_le2 : ∀ c : Fin nCut, dec.capFaces c ≤ 2)
    {t : ℕ} (ht_pos : 1 ≤ t) {bs : Fin (t + 1) → Fin D.B} {fs : Fin t → D.Face}
    (ch : StarChordChain D dec t bs fs) :
    let d := ∑ j : Fin ch.hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))
    let isE1 (i : Fin t) : Bool := match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false
    let isQ (i : Fin t) : Bool := match ch.absOpt i with | some c => dec.capFaces c == 2 | none => false
    let isOrd (i : Fin t) : Bool := (ch.absOpt i).isNone
    let ew := (Finset.univ.filter fun i => isE1 i = true).card
    let qw := (Finset.univ.filter fun i => isQ i = true).card
    let ow := (Finset.univ.filter fun i => isOrd i = true).card
    (ew + qw + ow = t) ∧
    (ch.hAct = ow + 2 * ew + 3 * qw) ∧
    (ow = 0 → d ≤ (t : ℝ) * ((ocBetaHiK : ℝ) / ocK)) ∧
    (ew = 2 → qw = 0 → ow = 1 → d ≤ ((2 * ocBetaHiK + ncB2 : Int) : ℝ) / ocK) ∧
    (ew + qw = 1 → 1 ≤ ow →
      ∀ (i0 : Fin t), (ch.absOpt i0).isSome = true →
      (i0.val = 0 → ∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) +
          2 * ((ow : ℝ) - 1) * Real.arcsin upperRadius) ∧
      (i0.val = t - 1 → ∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) ^ 2 +
          radialRho upperRadius t2 ^ 2 -
          2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) *
            radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
        d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          2 * ((ow : ℝ) - 1) * Real.arcsin upperRadius) ∧
      (0 < i0.val → i0.val < t - 1 →
        d ≤ (((ow - 1 : ℕ) * ncB2 + ocBetaHiK : Int) : ℝ) / ocK +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)))) := by
  intro d isE1 isQ isOrd ew qw ow
  have hc := ncConsts_sound; have hK := ocK_posR; have hu := upperRadius_pos
  have hB2_eq : (ncB2 : ℝ) / ocK = 2 * ((ocAlphaHiK : ℝ) / ocK) := by norm_num [ncB2, ocAlphaHiK, ocK]
  have hα_hi (k : Fin D.B) : scaledFootprintHalfAngle D (D.boundary.owner k) ≤ (ocAlphaHiK : ℝ) / ocK := by
    have := (scaledFootprintHalfAngle_mem D hU k).2; rw [alphaMax_Q0_eq] at this; exact this.trans hc.2.2.2.2.2.2.2.2.1
  have hsum_part : ew + qw + ow = t := by
    have hdisj1 : Disjoint (Finset.univ.filter fun i => isE1 i = true) (Finset.univ.filter fun i => isQ i = true) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isE1, isQ] at h1 h2
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at h1; cases h1
        | some c => rw [hc'] at h1 h2; simp only [beq_iff_eq] at h1 h2; omega
    have hdisj2 : Disjoint ((Finset.univ.filter fun i => isE1 i = true) ∪ (Finset.univ.filter fun i => isQ i = true))
        (Finset.univ.filter fun i => isOrd i = true) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isE1, isQ, isOrd] at h1 h2
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at h1; simp at h1
        | some c => rw [hc'] at h2; cases h2
    have hunion : ((Finset.univ.filter fun i => isE1 i = true) ∪ (Finset.univ.filter fun i => isQ i = true)) ∪
        (Finset.univ.filter fun i => isOrd i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, isE1, isQ, isOrd]
      cases hc' : ch.absOpt i with
      | none => right; rfl
      | some c =>
        left; have h1 := dec.capFaces_pos c; have h2 := hcf_le2 c
        rcases (show dec.capFaces c = 1 ∨ dec.capFaces c = 2 by omega) with h | h <;> simp [h]
    dsimp only [ew, qw, ow]
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion, Finset.card_fin]
  have hh_eq : ch.hAct = ow + 2 * ew + 3 * qw := by
    rw [ch.hAct_eq]
    have hs : ∀ i : Fin t, ch.hStep i = (if isOrd i then 1 else 0) + (if isE1 i then 2 else 0) + (if isQ i then 3 else 0) := by
      intro i; rw [ch.hStep_eq i]
      cases hc' : ch.absOpt i with
      | none => simp [isOrd, isE1, isQ, hc']
      | some c =>
        have h1 := dec.capFaces_pos c; have h2 := hcf_le2 c
        rcases (show dec.capFaces c = 1 ∨ dec.capFaces c = 2 by omega) with h | h <;> simp [isOrd, isE1, isQ, hc', h]
    simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    dsimp only [ew, qw, ow]; ring
  let segGap (i : Fin t) : ℝ := ∑ q : Fin (ch.hStep i), scaledPolarGap D (ownerStep D q.val (bs ⟨i.val, by omega⟩))
  have hd_seg : d = ∑ i : Fin t, segGap i := by
    let pref (r : ℕ) : ℕ := ∑ i : Fin t, if i.val < r then ch.hStep i else 0
    have hpref_0 : pref 0 = 0 := by simp [pref]
    have hpref_succ (r : ℕ) (hr : r < t) : pref (r + 1) = pref r + ch.hStep ⟨r, hr⟩ := by
      dsimp only [pref]
      have hsplit : ∀ i : Fin t, (if i.val < r + 1 then ch.hStep i else 0) =
          (if i.val < r then ch.hStep i else 0) + (if i = ⟨r, hr⟩ then ch.hStep i else 0) := by
        intro i; by_cases h1 : i.val < r
        · have h2 : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have hlt : i.val < r + 1 := by omega
          simp [h1, h2, hlt]
        · by_cases h2 : i.val = r
          · have heq : i = ⟨r, hr⟩ := Fin.ext h2
            subst heq
            simp
          · have hne : i ≠ ⟨r, hr⟩ := fun h => h2 (congrArg Fin.val h)
            have hnl : ¬ i.val < r + 1 := by omega
            simp [h1, hne, hnl]
      simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hpref_step (r : ℕ) (hr : r ≤ t) : ownerStep D (pref r) (bs ⟨0, by omega⟩) = bs ⟨r, by omega⟩ := by
      induction r with
      | zero => rw [hpref_0]; simp [ownerStep]
      | succ n ih => rw [hpref_succ n (by omega), ← ownerStep_add', ih (by omega), ch.hStep_end ⟨n, by omega⟩]
    have hind : ∀ r : ℕ, r ≤ t →
        (∑ j : Fin (pref r), scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))) =
        ∑ i : Fin t, if i.val < r then segGap i else 0 := by
      intro r; induction r with
      | zero => intro _; simp [hpref_0]
      | succ n ih =>
        intro hle
        rw [Fin.sum_univ_eq_sum_range (fun q => scaledPolarGap D (ownerStep D q (bs ⟨0, by omega⟩))) (pref (n + 1)),
            hpref_succ n (by omega), Finset.sum_range_add,
            ← Fin.sum_univ_eq_sum_range, ih (by omega)]
        have htail : (∑ q ∈ Finset.range (ch.hStep ⟨n, by omega⟩),
            scaledPolarGap D (ownerStep D (pref n + q) (bs ⟨0, by omega⟩))) = segGap ⟨n, by omega⟩ := by
          dsimp only [segGap]
          rw [Fin.sum_univ_eq_sum_range (fun q => scaledPolarGap D (ownerStep D q (bs ⟨n, by omega⟩))) (ch.hStep ⟨n, by omega⟩)]
          refine Finset.sum_congr rfl fun q _ => by rw [← ownerStep_add', hpref_step n (by omega)]
        rw [htail]
        have hsplit : ∀ i : Fin t, (if i.val < n + 1 then segGap i else 0) =
            (if i.val < n then segGap i else 0) + (if i = ⟨n, by omega⟩ then segGap i else 0) := by
          intro i; by_cases h1 : i.val < n
          · have h2 : i ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hlt : i.val < n + 1 := by omega
            simp [h1, h2, hlt]
          · by_cases h2 : i.val = n
            · have heq : i = ⟨n, by omega⟩ := Fin.ext h2
              rw [heq]
              simp
            · have hne : i ≠ ⟨n, by omega⟩ := fun h => h2 (congrArg Fin.val h)
              have hnl : ¬ i.val < n + 1 := by omega
              simp [h1, hne, hnl]
        simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have ht_eq : pref t = ch.hAct := by rw [ch.hAct_eq]; exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hfin := hind t le_rfl
    have hrhs : (∑ i : Fin t, if i.val < t then segGap i else 0) = ∑ i : Fin t, segGap i :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hrhs] at hfin
    dsimp only [d]
    calc (∑ j : Fin ch.hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩)))
        = ∑ j : Fin (pref t), scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩)) :=
            Equiv.sum_comp (finCongr ht_eq) (fun j : Fin ch.hAct => scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))) |>.symm
      _ = ∑ i : Fin t, segGap i := hfin
  have hseg_dec (i : Fin t) (c : Fin nCut) (hc' : ch.absOpt i = some c) :
      segGap i ≤ 2 * Real.arcsin (1 / M0) ∧ segGap i ≤ (ocBetaHiK : ℝ) / ocK := by
    have h1 := dec.cut_short c; rw [(ch.hAbs_spec i c hc').1] at h1
    have hhi : ch.hStep i = dec.capFaces c + 1 := by rw [ch.hStep_eq i, hc']
    have heq : segGap i = ∑ q : Fin (dec.capFaces c + 1), scaledPolarGap D (ownerStep D q.val (bs ⟨i.val, by omega⟩)) := by
      dsimp only [segGap]
      exact (Equiv.sum_comp (finCongr hhi.symm) (fun q : Fin (ch.hStep i) => scaledPolarGap D (ownerStep D q.val (bs ⟨i.val, by omega⟩)))).symm
    rw [heq]; exact ⟨h1, h1.trans hc.2.2.2.2.2.2.2.2.2.1⟩
  have hseg_ord (i : Fin t) (hc' : ch.absOpt i = none) :
      segGap i ≤ scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val, by omega⟩)) +
        scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∧
      segGap i ≤ (ncB2 : ℝ) / ocK := by
    have h1 : ch.hStep i = 1 := by rw [ch.hStep_eq i, hc']
    have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
      have := ch.hStep_end i; rw [h1] at this; exact this
    have heq : segGap i = scaledPolarGap D (bs ⟨i.val, by omega⟩) := by
      dsimp only [segGap]
      rw [Fin.sum_univ_eq_sum_range (fun q => scaledPolarGap D (ownerStep D q (bs ⟨i.val, by omega⟩))) (ch.hStep i), h1]
      simp [ownerStep]
    rw [heq]; have hb3 := (lemma_B3_scaled D hU (bs ⟨i.val, by omega⟩)).2; rw [hn] at hb3
    exact ⟨hb3, by linarith only [hb3, hα_hi (bs ⟨i.val, by omega⟩), hα_hi (bs ⟨i.val + 1, by omega⟩), hB2_eq]⟩
  have hdec_chord_le4 (i : Fin t) (c : Fin nCut) (hc' : ch.absOpt i = some c) :
      radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val, by omega⟩))) ^ 2 +
        radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) ^ 2 -
        2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val, by omega⟩))) *
          radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) *
          Real.cos (segGap i) ≤ 4 := by
    have hsd := hseg_dec i c hc'
    have hlt_pi : segGap i < Real.pi :=
      hsd.2.trans_lt ((by norm_num [ocBetaHiK, ncPiLoK, ocK] : (ocBetaHiK : ℝ) / ocK < (ncPiLoK : ℝ) / ocK).trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hch := chain_polar_cross_and_angle D hU (bs ⟨i.val, by omega⟩) hlt_pi
    rw [ch.hStep_end i] at hch
    have hadj : VoronoiAdjacent D.center (D.boundary.owner (bs ⟨i.val, by omega⟩)) (D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) := by
      have h := dec.cut_adj c; rw [(ch.hAbs_spec i c hc').1, (ch.hAbs_spec i c hc').2.1] at h; exact h
    have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hadj
    have hs := scaled_sqDist_div_four_U_sq D (D.boundary.owner (bs ⟨i.val, by omega⟩)) (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))
    rw [scaledNormRadius_eq_radialRho D hU, scaledNormRadius_eq_radialRho D hU, hch.1] at hs
    have hlt1 : sqDist (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
        (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / (4 * upperRadius ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; exact hsq
    linarith only [hs, hlt1]
  have hord_sum_bound (S : Finset (Fin t)) (hS : ∀ i ∈ S, ch.absOpt i = none) :
      (∑ i ∈ S, segGap i) ≤ (S.card : ℝ) * ((ncB2 : ℝ) / ocK) :=
    (Finset.sum_le_sum fun i hi => (hseg_ord i (hS i hi)).2).trans_eq (by simp)
  have huniq_ord (i0 : Fin t) (hsum1 : ew + qw = 1) (hi0 : (ch.absOpt i0).isSome = true)
      (j : Fin t) (hne : j ≠ i0) : ch.absOpt j = none := by
    by_contra hj
    have hj_s : (ch.absOpt j).isSome = true := Option.isSome_iff_ne_none.mpr hj
    have hsub : ({i0, j} : Finset (Fin t)) ⊆
        (Finset.univ.filter fun i => isE1 i = true) ∪ (Finset.univ.filter fun i => isQ i = true) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hmem (z : Fin t) (hz : (ch.absOpt z).isSome = true) :
          z ∈ (Finset.univ.filter fun i => isE1 i = true) ∪ (Finset.univ.filter fun i => isQ i = true) := by
        cases hcz : ch.absOpt z with
        | none => rw [hcz] at hz; cases hz
        | some c =>
          have := dec.capFaces_pos c; have := hcf_le2 c
          rcases (show dec.capFaces c = 1 ∨ dec.capFaces c = 2 by omega) with h | h <;> simp [isE1, isQ, hcz, h]
      rcases hx with rfl | rfl
      · exact hmem _ hi0
      · exact hmem _ hj_s
    have hdisj : Disjoint (Finset.univ.filter fun i => isE1 i = true) (Finset.univ.filter fun i => isQ i = true) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isE1, isQ] at h1 h2
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at h1; cases h1
        | some c => rw [hc'] at h1 h2; simp only [beq_iff_eq] at h1 h2; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm, Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [ew, qw] at hsum1; omega
  have hord_chain_ub (a : ℕ) (n : ℕ) (hn_pos : 1 ≤ n) (han : a + n ≤ t)
      (hall : ∀ k : ℕ, (hk : k < n) → ch.absOpt ⟨a + k, by omega⟩ = none) :
      (∑ k : Fin n, segGap ⟨a + k.val, by omega⟩) ≤
        scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨a, by omega⟩)) +
        scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨a + n, by omega⟩)) +
        2 * ((n : ℝ) - 1) * Real.arcsin upperRadius := by
    induction n with
    | zero => omega
    | succ m ih =>
      have hstep_b (k : ℕ) (hk : k < m + 1) : segGap ⟨a + k, by omega⟩ ≤
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨a + k, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨a + k + 1, by omega⟩)) :=
        (hseg_ord ⟨a + k, by omega⟩ (hall k hk)).1
      by_cases hm0 : m = 0
      · subst hm0; rw [Fin.sum_univ_one]; simpa using hstep_b 0 (by omega)
      · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ih (by omega) (by omega) (fun k hk => hall k (by omega))
        have h2 := hstep_b m (by omega)
        have hmid := (scaledFootprintHalfAngle_mem D hU (bs ⟨a + m, by omega⟩)).2
        rw [alphaMax_Q0_eq] at hmid
        rw [show (⟨a + m + 1, by omega⟩ : Fin (t + 1)) = ⟨a + (m + 1), by omega⟩ from Fin.ext (by dsimp only; omega)] at h2
        have hmul : 2 * (((m + 1 : ℕ) : ℝ) - 1) * Real.arcsin upperRadius =
            2 * ((m : ℝ) - 1) * Real.arcsin upperRadius + 2 * Real.arcsin upperRadius := by
          push_cast; ring
        linarith only [h1, h2, hmid, hmul]
  refine ⟨hsum_part, hh_eq, ?_, ?_, ?_⟩
  · intro ho0; rw [hd_seg]
    calc ∑ i : Fin t, segGap i
        ≤ ∑ _i : Fin t, (ocBetaHiK : ℝ) / ocK := Finset.sum_le_sum fun i _ => by
            cases hc' : ch.absOpt i with
            | none => exfalso; have hpos : 0 < ow := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [isOrd, hc']⟩⟩; omega
            | some c => exact (hseg_dec i c hc').2
      _ = (t : ℝ) * ((ocBetaHiK : ℝ) / ocK) := by simp
  · intro he2 hq0 ho1; rw [hd_seg]
    have hsum_bd : (∑ i : Fin t, segGap i) ≤ ∑ i : Fin t,
        ((if isOrd i then (ncB2 : ℝ) / ocK else 0) + (if isE1 i then (ocBetaHiK : ℝ) / ocK else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases hc' : ch.absOpt i with
      | none => simp [isOrd, isE1, hc', (hseg_ord i hc').2]
      | some c =>
        have h1 := dec.capFaces_pos c; have h2 := hcf_le2 c
        by_cases hcf1 : dec.capFaces c = 1
        · simp [isOrd, isE1, hc', hcf1, (hseg_dec i c hc').2]
        · exfalso; have hcf2 : dec.capFaces c = 2 := by omega
          have hpos : 0 < qw := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [isQ, hc', hcf2]⟩⟩
          omega
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at hsum_bd
    change _ ≤ (ow : ℝ) * ((ncB2 : ℝ) / ocK) + (ew : ℝ) * ((ocBetaHiK : ℝ) / ocK) at hsum_bd
    rw [ho1, he2] at hsum_bd
    rw [show ((2 * ocBetaHiK + ncB2 : Int) : ℝ) / ocK = 2 * ((ocBetaHiK : ℝ) / ocK) + (ncB2 : ℝ) / ocK by push_cast; ring]
    push_cast at hsum_bd; linarith only [hsum_bd]
  · intro hsum1 ho1 i0 hi0
    have ht2 : 2 ≤ t := by omega
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hi0
    refine ⟨?_, ?_, ?_⟩
    · intro hi0_0
      have hi0_eq : i0 = ⟨0, by omega⟩ := Fin.ext hi0_0
      have htail := hord_chain_ub 1 (t - 1) (by omega) (by omega) fun k hk =>
        huniq_ord i0 hsum1 hi0 ⟨1 + k, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have hd_sp : d = segGap i0 + ∑ k : Fin (t - 1), segGap ⟨1 + k.val, by omega⟩ := by
        rw [hd_seg, hi0_eq]
        have heq := (Equiv.sum_comp (finCongr (show 1 + (t - 1) = t by omega)) segGap).symm
        rw [heq, Fin.sum_univ_add, Fin.sum_univ_one]
        exact congrArg₂ (· + ·) (congrArg segGap (Fin.ext (by simp)))
          (Finset.sum_congr rfl fun k _ => congrArg segGap (Fin.ext (by simp)))
      have hα_s := (scaledFootprintHalfAngle_mem D hU (bs ⟨1, by omega⟩)).2
      rw [alphaMax_Q0_eq] at hα_s
      refine ⟨scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨1, by omega⟩)), segGap i0,
        (scaledFootprintHalfAngle_mem D hU _).1,
        by simpa [alphaMax_Q0_eq] using (scaledFootprintHalfAngle_mem D hU _).2,
        Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le,
        (hseg_dec i0 c0 hc0).2.trans ((by norm_num [ocBetaHiK, ncPiLoK, ocK] : (ocBetaHiK : ℝ) / ocK ≤ (ncPiLoK : ℝ) / ocK).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        ?_, ?_⟩
      · simpa [hi0_eq] using hdec_chord_le4 i0 c0 hc0
      · have how_eq : ow = t - 1 := by omega
        rw [show (⟨1 + (t - 1), by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ from Fin.ext (by dsimp only; omega)] at htail
        rw [how_eq]; linarith only [hd_sp, htail]
    · intro hi0_last
      have hi0_eq : i0 = ⟨t - 1, by omega⟩ := Fin.ext hi0_last
      have hhead := hord_chain_ub 0 (t - 1) (by omega) (by omega) fun k hk =>
        huniq_ord i0 hsum1 hi0 ⟨0 + k, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have hd_sp : d = (∑ k : Fin (t - 1), segGap ⟨0 + k.val, by omega⟩) + segGap i0 := by
        rw [hd_seg]
        have heq := (Equiv.sum_comp (finCongr (show (t - 1) + 1 = t by omega)) segGap).symm
        rw [heq, Fin.sum_univ_add, Fin.sum_univ_one]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg segGap (Fin.ext (by simp))) ?_
        exact congrArg segGap (Fin.ext (by simp [hi0_last]))
      refine ⟨scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t - 1, by omega⟩)), segGap i0,
        (scaledFootprintHalfAngle_mem D hU _).1,
        by simpa [alphaMax_Q0_eq] using (scaledFootprintHalfAngle_mem D hU _).2,
        Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hU).2.2.1 _).le,
        (hseg_dec i0 c0 hc0).2.trans ((by norm_num [ocBetaHiK, ncPiLoK, ocK] : (ocBetaHiK : ℝ) / ocK ≤ (ncPiLoK : ℝ) / ocK).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        ?_, ?_⟩
      · have h := hdec_chord_le4 i0 c0 hc0
        have he1 : (⟨i0.val, by omega⟩ : Fin (t + 1)) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have he2 : (⟨i0.val + 1, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he1, he2] at h; linarith only [h]
      · have how_eq : ow = t - 1 := by omega
        have he0' : (⟨0 + (t - 1), by omega⟩ : Fin (t + 1)) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he0'] at hhead
        rw [how_eq]; linarith only [hd_sp, hhead]
    · intro h0_lt hlt_last
      have hord0 : ch.absOpt ⟨0, by omega⟩ = none :=
        huniq_ord i0 hsum1 hi0 ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have hordL : ch.absOpt ⟨t - 1, by omega⟩ = none :=
        huniq_ord i0 hsum1 hi0 ⟨t - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      let mid : Finset (Fin t) := (Finset.univ.erase i0).erase ⟨0, by omega⟩ |>.erase ⟨t - 1, by omega⟩
      have hmid_ord : ∀ i ∈ mid, ch.absOpt i = none := fun i hi =>
        huniq_ord i0 hsum1 hi0 i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
      have hmid_card : mid.card = ow - 2 := by
        have h1 : ⟨0, by omega⟩ ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : ⟨t - 1, by omega⟩ ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have h3 : (⟨t - 1, by omega⟩ : Fin t) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        dsimp only [mid]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      have hne0L : (⟨0, by omega⟩ : Fin t) ≠ ⟨t - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hneL_i0 : (⟨t - 1, by omega⟩ : Fin t) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hne0_i0 : (⟨0, by omega⟩ : Fin t) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hsum_sp : d = segGap i0 + segGap ⟨0, by omega⟩ + segGap ⟨t - 1, by omega⟩ + ∑ i ∈ mid, segGap i := by
        rw [hd_seg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0_i0, Finset.mem_univ _⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0L.symm, Finset.mem_erase.mpr ⟨hneL_i0, Finset.mem_univ _⟩⟩)]
        ring
      have hb0 := (hseg_ord ⟨0, by omega⟩ hord0).1
      have hbL := (hseg_ord ⟨t - 1, by omega⟩ hordL).1
      rw [show (⟨t - 1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ from Fin.ext (by dsimp only; omega)] at hbL
      have hbM := hord_sum_bound mid hmid_ord
      rw [hmid_card] at hbM
      have hbI := (hseg_dec i0 c0 hc0).2
      have hα_mid : scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0 + 1, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t - 1, by omega⟩)) ≤ (ncB2 : ℝ) / ocK := by
        linarith only [hα_hi (bs ⟨0 + 1, by omega⟩), hα_hi (bs ⟨t - 1, by omega⟩), hB2_eq]
      have how_ge2 : 2 ≤ ow := by
        have hsub : ({⟨0, by omega⟩, ⟨t - 1, by omega⟩} : Finset (Fin t)) ⊆ Finset.univ.filter fun i => isOrd i = true := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isOrd, hord0]⟩
          · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isOrd, hordL]⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne0L] at this; exact this
      have hcast_ow : (((ow - 1 : ℕ) * ncB2 + ocBetaHiK : Int) : ℝ) / ocK =
          ((ow - 2 : ℕ) : ℝ) * ((ncB2 : ℝ) / ocK) + (ncB2 : ℝ) / ocK + (ocBetaHiK : ℝ) / ocK := by
        have : (ow - 1 : ℕ) = (ow - 2 : ℕ) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast_ow]; linarith only [hsum_sp, hb0, hbL, hbM, hbI, hα_mid]

/-- Helper: `d ≤ ncD2HiK / ocK` for any 2-step boundary pair `O_{k0} ~ p ~ O_{k1}` with `d < π`. -/
lemma dcap_two_step (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {k0 k1 : Fin D.B} {h : ℕ} (hstep : ownerStep D h k0 = k1)
    {p : Fin D.m} (h1 : VoronoiAdjacent D.center (D.boundary.owner k0) p)
    (h2 : VoronoiAdjacent D.center p (D.boundary.owner k1))
    (hd_lt_pi : (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi) :
    (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) ≤ (ncD2HiK : ℝ) / ocK := by
  have hch := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  rw [hstep] at hch; rw [← hch.1]
  have hdist := (scaled_chain_length_lt D (fun _ _ ha => scaled_voronoiAdjacent_length_lt' D hU ha)).2.1 p h1 h2
  have hM2 : ((2 : ℕ) : ℝ) ≤ M0 := by rw [Nat.cast_ofNat]; unfold M0; linarith only [Q0_gt_four]
  exact (owner_angle_le_two_arcsin_of_dist D hU hdist hM2).trans ncConsts_sound.2.2.2.2.2.2.2.2.2.2.1

/-- Helper: `d ≤ ncD3HiK / ocK` for any 3-step boundary pair `O_{k0} ~ p1 ~ p2 ~ O_{k1}` with `d < π`. -/
lemma dcap_three_step (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {k0 k1 : Fin D.B} {h : ℕ} (hstep : ownerStep D h k0 = k1)
    {p1 p2 : Fin D.m} (h1 : VoronoiAdjacent D.center (D.boundary.owner k0) p1)
    (h2 : VoronoiAdjacent D.center p1 p2)
    (h3 : VoronoiAdjacent D.center p2 (D.boundary.owner k1))
    (hd_lt_pi : (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) < Real.pi) :
    (∑ j : Fin h, scaledPolarGap D (ownerStep D j.val k0)) ≤ (ncD3HiK : ℝ) / ocK := by
  have hch := chain_polar_cross_and_angle D hU k0 hd_lt_pi
  rw [hstep] at hch; rw [← hch.1]
  have hdist := (scaled_chain_length_lt D (fun _ _ ha => scaled_voronoiAdjacent_length_lt' D hU ha)).2.2 p1 p2 h1 h2 h3
  have hM3 : ((3 : ℕ) : ℝ) ≤ M0 := by rw [Nat.cast_ofNat]; unfold M0; linarith only [Q0_gt_four]
  exact (owner_angle_le_two_arcsin_of_dist D hU hdist hM3).trans ncConsts_sound.2.2.2.2.2.2.2.2.2.2.2.1

/-- Helper: `bs i ∈ ch.arc_all`, non-excised `boundaryEdgeFace D j` forces `j ∈ ch.arc_all`,
and `dec.backFace c ∈ Fset` forces `c ∈ absSet`. -/
lemma star_chain_extra_postconds (D : RadialStrictVoronoiCover 30 radius)
    (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    {t : ℕ} {bs : Fin (t + 1) → Fin D.B} {fs : Fin t → D.Face} {ap : Fin t → Fin D.m}
    (hap_int : ∀ i : Fin t, ap i ∈ D.interiorSites)
    (hfs_val : ∀ i : Fin t, (fs i).val = {ap i, D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)})
    (hfs_dir : ∀ i : Fin t, (D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)))
    (ch : StarChordChain D dec t bs fs)
    (extras : Finset D.Face)
    (hex_b1 : ∀ f ∈ extras, (f.val ∩ BoundarySites D).card ≤ 1) :
    let absSet : Finset (Fin nCut) := Finset.univ.biUnion fun i : Fin t =>
      match ch.absOpt i with | none => ∅ | some c => {c}
    let Fset := extras ∪ (Finset.univ.image fs ∪ ch.exc_all)
    (∀ i : Fin t, bs ⟨i.val, by omega⟩ ∈ ch.arc_all) ∧
    (∀ f ∈ Fset, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ ch.arc_all) ∧
    (∀ f ∈ Fset, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet) := by
  intro absSet Fset
  have hbs_in : ∀ i : Fin t, bs ⟨i.val, by omega⟩ ∈ ch.arc_all := by
    let pref (n : ℕ) : ℕ := ∑ i : Fin t, if i.val < n then ch.hStep i else 0
    have hpref_step : ∀ n (hn : n ≤ t), ownerStep D (pref n) (bs ⟨0, by omega⟩) = bs ⟨n, by omega⟩ := by
      intro n; induction n with
      | zero => intro _; simp [pref, ownerStep]
      | succ k ih =>
        intro hk
        have hsum : pref (k + 1) = pref k + ch.hStep ⟨k, by omega⟩ := by
          dsimp [pref]
          have hpt : ∀ i : Fin t, (if i.val < k + 1 then ch.hStep i else 0) =
              (if i.val < k then ch.hStep i else 0) + (if i = ⟨k, by omega⟩ then ch.hStep i else 0) := by
            intro i; by_cases h1 : i.val < k
            · have hne : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [h1, Nat.lt_succ_of_lt h1, hne]
            · by_cases h2 : i.val = k
              · have heq : i = ⟨k, by omega⟩ := Fin.ext h2
                simp [heq]
              · have hne : i ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                have hnlt : ¬ i.val < k + 1 := by omega
                simp [h1, hnlt, hne]
          rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsum, show ownerStep D (pref k + ch.hStep ⟨k, by omega⟩) (bs ⟨0, by omega⟩) = ownerStep D (ch.hStep ⟨k, by omega⟩) (ownerStep D (pref k) (bs ⟨0, by omega⟩)) by dsimp [ownerStep]; rw [add_comm, Function.iterate_add_apply], ih (by omega), ch.hStep_end ⟨k, by omega⟩]
    intro i
    have hlt : pref i.val < ch.hAct := by
      rw [ch.hAct_eq]
      calc pref i.val = ∑ k : Fin t, if k.val < i.val then ch.hStep k else 0 := rfl
        _ < ∑ k : Fin t, ch.hStep k := Finset.sum_lt_sum (fun k _ => by split_ifs <;> omega)
            ⟨i, Finset.mem_univ _, by simp [show 0 < ch.hStep i from ch.hStep_pos i]⟩
    rw [ch.arc_eq]
    exact Finset.mem_image.mpr ⟨⟨pref i.val, hlt⟩, Finset.mem_univ _, hpref_step i.val (by omega)⟩
  refine ⟨hbs_in, ?_, ?_⟩
  · intro f hf hnoexc j hfj
    rcases Finset.mem_union.mp hf with hex | hsub
    · exfalso
      have h2 : 2 ≤ (f.val ∩ BoundarySites D).card := by
        have hsub2 : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆ f.val ∩ BoundarySites D := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hfj ▸ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨hfj ▸ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j, D.boundary.owner_boundary _⟩
        exact (Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)).symm.trans_le (Finset.card_le_card hsub2)
      have := hex_b1 f hex; omega
    · rcases Finset.mem_union.mp hsub with hfan | hexc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan
        have hdir_j : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
          rw [hfj, DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D j]; simp
        have hne_ap : ∀ u : Fin D.B, D.boundary.owner u ≠ ap i := fun u h =>
          (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D (ap i)).mp (hap_int i) (h ▸ D.boundary.owner_boundary u)
        obtain ⟨_, _, hj1, hj2, _, _, _, _⟩ :=
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover (fs i) hdir_j
        rw [hfs_val i] at hj1 hj2; simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
        have h1 : j = bs ⟨i.val, by omega⟩ ∨ j = bs ⟨i.val + 1, by omega⟩ := by
          rcases hj1 with h | h | h
          · exact (hne_ap j h).elim
          · exact Or.inl (D.owner_injective h)
          · exact Or.inr (D.owner_injective h)
        have h2 : D.boundary.next j = bs ⟨i.val, by omega⟩ ∨ D.boundary.next j = bs ⟨i.val + 1, by omega⟩ := by
          rcases hj2 with h | h | h
          · exact (hne_ap _ h).elim
          · exact Or.inl (D.owner_injective h)
          · exact Or.inr (D.owner_injective h)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j (congrArg D.boundary.owner (h1.trans h2.symm))
        · rw [h1]; exact hbs_in i
        · exfalso; rw [h2, h1] at hdir_j
          exact not_opposite_directed_edge_of_face D.normalizedCover (fs i) (hfs_dir i) hdir_j
        · exfalso; exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j (congrArg D.boundary.owner (h1.trans h2.symm))
      · exfalso; rw [ch.exc_eq] at hexc; obtain ⟨i, _, hfi⟩ := Finset.mem_biUnion.mp hexc
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at hfi; simp at hfi
        | some c =>
          rw [hc'] at hfi
          exact hnoexc c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hc']⟩) hfi
  · intro f hf c hbf
    rcases Finset.mem_union.mp hf with hex | hsub
    · exfalso; have h1 := hex_b1 f hex; rw [← hbf, hBackCard c] at h1; omega
    · rcases Finset.mem_union.mp hsub with hfan | hexc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan
        have hfs_B : (fs i).val ∩ BoundarySites D =
            {D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
          ext u; rw [Finset.mem_inter, hfs_val i]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hB⟩
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D (ap i)).mp (hap_int i) hB).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
            · exact ⟨Or.inr (Or.inr rfl), D.boundary.owner_boundary _⟩
        have hset : ({D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} : Finset _) =
            {D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c))} := by
          rw [← hfs_B, ← hbf, hBackSOO c]
        have hm1 : bs ⟨i.val, by omega⟩ = dec.startIdx c ∨
            bs ⟨i.val, by omega⟩ = ownerStep D (dec.capFaces c + 1) (dec.startIdx c) := by
          have : D.boundary.owner (bs ⟨i.val, by omega⟩) ∈ ({D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c))} : Finset _) := by rw [← hset]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        have hm2 : bs ⟨i.val + 1, by omega⟩ = dec.startIdx c ∨
            bs ⟨i.val + 1, by omega⟩ = ownerStep D (dec.capFaces c + 1) (dec.startIdx c) := by
          have : D.boundary.owner (bs ⟨i.val + 1, by omega⟩) ∈ ({D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c))} : Finset _) := by rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exfalso; have := ch.hStep_end i; rw [h1, h2] at this
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show ch.hStep i < D.B by have := ch.hStep_le3 i; omega) (show 0 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact this)
          have := ch.hStep_pos i; omega
        · cases hc' : ch.absOpt i with
          | none =>
            exfalso; have hs1 := ch.hStep_eq i; rw [hc'] at hs1; dsimp only at hs1
            have := ch.hStep_end i; rw [hs1, h1, h2] at this
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show 1 < D.B by omega) (show dec.capFaces c + 1 < D.B by have := hcf_le2 c; omega)).mp
              (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact this)
            have := dec.capFaces_pos c; omega
          | some c' =>
            have hst := (ch.hAbs_spec i c' hc').1.trans h1
            have hcc : c' = c := by
              by_contra hne
              have hm1' : dec.startIdx c' ∈ dec.arcEdges c' := by rw [dec.arcEdges_eq c']; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c'; omega⟩, Finset.mem_univ _, rfl⟩
              have hm2' : dec.startIdx c ∈ dec.arcEdges c := by rw [dec.arcEdges_eq c]; exact Finset.mem_image.mpr ⟨⟨0, by have := dec.capFaces_pos c; omega⟩, Finset.mem_univ _, rfl⟩
              exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hm1' (hst ▸ hm2')
            subst hcc; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hc']⟩
        · exfalso
          have hst_eq : ownerStep D (ch.hStep i) (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) =
              ownerStep D (dec.capFaces c + 1 + ch.hStep i) (dec.startIdx c) := by
            dsimp only [ownerStep]
            rw [← Function.iterate_add_apply]; congr 1; omega
          have := ch.hStep_end i; rw [h1, h2, hst_eq] at this
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show dec.capFaces c + 1 + ch.hStep i < D.B by have := hcf_le2 c; have := ch.hStep_le3 i; omega) (show 0 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact this)
          have := ch.hStep_pos i; omega
        · exfalso; have := ch.hStep_end i; rw [h1, h2] at this
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) (show ch.hStep i < D.B by have := ch.hStep_le3 i; omega) (show 0 < D.B by omega)).mp
            (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact this)
          have := ch.hStep_pos i; omega
      · exfalso; have hsubB := ch.hExc_sub_B f hexc
        have h3 : (f.val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr hsubB, f.card]
        rw [← hbf, hBackCard c] at h3; omega

set_option maxHeartbeats 400000 in
/-- Single-pocket `OCCap` builder for `w ∈ singlePocketSites D \ attachedLeafSites D` with
`2 ≤ |N(w) ∩ deepShellSites D|` (`e_w, q_w` absorbed from `dec`, ALL `c1_*` + `c1_e2_5_mid/6_any`!). -/

lemma make_single_pocket_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / ocK)
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hall : rows.all (checkCapCertRow ln ld bh) = true)
    (hmeta_all : rows.all checkCapRowMeta = true)
    (hrows_c1 : rows = ocCapCerts_m4 ∨ rows = ocCapCerts_m1 ∨ rows = ocCapCerts_p12 ∨ rows = ocCapCerts_p32)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_spec : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000)
    {w : Fin D.m} (hwS : w ∈ singlePocketSites D) (_hwNL : w ∉ attachedLeafSites D)
    (hge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card) :
    ∃ (C : OCCap D ln ld bh) (ew qw : ℕ) (absSet : Finset (Fin nCut)),
      (∀ f ∈ C.faces, w ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w) ∧
      (∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet) ∧
      ew = (absSet.filter fun c => dec.capFaces c = 1).card ∧
      qw = (absSet.filter fun c => dec.capFaces c = 2).card ∧
      ((ew = 0 ∧ qw = 0 ∧ min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2"))
          (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")) ≤ C.costK) ∨
       (ew = 1 ∧ qw = 0 ∧ min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4")) ≤ C.costK) ∨
       (ew = 2 ∧ qw = 0 ∧ min (capCostOf rows "c1_2e1_4") (capCostOf rows "c1_2e1_5") ≤ C.costK) ∨
       (ew = 3 ∧ qw = 0 ∧ capCostOf rows "c1_3e1_6" ≤ C.costK) ∨
       (ew = 0 ∧ qw = 1 ∧
         (min (capCostOf rows "c1_e2_3") (min (capCostOf rows "c1_e2_4") (capCostOf rows "c1_e2_5")) ≤ C.costK ∨
          (rows = ocCapCerts_m4 ∧ 1000 + bgK 18 (-4) 1 2560000 < C.costK)))) := by
  have hU := hT.1; have hc := ncConsts_sound
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
  have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hwP).1
  have hwInt : w ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hwSh
  have hw_nb : w ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt
  -- Identify `N(w) ∩ deepShellSites D = {x, y}` and `j: Fin CR.R` with `CR.outerCoreApex j = w`.
  let NSet := neighbors D.center w ∩ deepShellSites D
  have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR x y := by
    intro x hx y hy hxy
    have hxw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
    have hwy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1
    exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
      (by simp [hxy, hxw.1, hwy.1]) (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        simp [hi1, hwP])
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have hle2 : NSet.card ≤ 2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
  obtain ⟨x0, y0, hxy0, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hx0E : x0 ∈ NSet := by rw [hEqXY]; simp
  have hy0E : y0 ∈ NSet := by rw [hEqXY]; simp
  obtain ⟨j, hj⟩ := hClique x0 hx0E y0 hy0E hxy0
  let x := CR.core j; let y := CR.core (finRotate CR.R j)
  have hN_eq : NSet = {x, y} := by rw [hEqXY, hj]
  have hw_ap : CR.outerCoreApex j = w := by
    have hxw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : x ∈ NSet)).1).symm
    have hwy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : y ∈ NSet)).1
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, w, y] le_rfl
      (by simp [hxw.1, hwy.1]; exact (CR.core_adj_next j).1)
      (by simp [x, y])
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        simp [hi1, hwP])
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    rcases List.mem_cons.mp hpa.1 with h | h
    · exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell j)
      have hxp : x ∈ pureShellSites D := by rw [← h]; exact hpa.2
      exact (Finset.mem_filter.mp hxp).2 z hz hadj
    · rcases List.mem_cons.mp h with h | h
      · exact h
      · rw [List.mem_singleton] at h
        exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell (finRotate CR.R j))
        have hyp : y ∈ pureShellSites D := by rw [← h]; exact hpa.2
        exact (Finset.mem_filter.mp hyp).2 z hz hadj
  -- Extract cyclic star around `w`.
  let kw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center w).card
  have hkw4 : 4 ≤ kw := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D hwInt
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hw_nb (k := kw) rfl
  have hnbr_inj : Function.Injective nbr := fun a b hab => F.injective (by rw [(hcyc a).2, (hcyc b).2, hab])
  have hnbr_surj : Function.Surjective nbr := by
    have hcard : Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center w) = kw := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.symm)),
          Fintype.card_coe]
    exact ((Fintype.bijective_iff_injective_and_card nbr).mpr ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
  have hverts (i : Fin kw) : (F i).val.val = {w, (nbr i).val, (nbr (finRotate kw i)).val} := by
    rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)).complete_faces, (hcyc i).1]
  have hdir_f (i : Fin kw) :
      ((nbr i).val, (nbr (finRotate kw i)).val) ∈
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F i).val) := by
    let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)
    have hp := st.positive; rw [(hcyc i).1] at hp
    have hne2 : (nbr i).val ≠ (nbr (finRotate kw i)).val := fun h => by
      have heq := congrArg Fin.val (hnbr_inj (Subtype.ext h))
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at heq
      have := i.isLt; by_cases h1 : i.val + 1 < kw
      · rw [Nat.mod_eq_of_lt h1] at heq; omega
      · rw [show i.val + 1 = kw by omega, Nat.mod_self] at heq; omega
    rw [directedEdges_positiveTriangle_of_pos_orient D (F i).val (nbr i).property.1 hne2 (nbr _).property.1.symm (hverts i) hp]; simp
  have hF_inj : Function.Injective (fun i : Fin kw => (F i).val) := fun a b h => F.injective (Subtype.ext h)
  -- Find `s0: Fin kw` with `F s0 = CR.outerCoreFace j`, `nbr s0 = y`, `nbr (rotPow kw 1 s0) = x`.
  have hF_oc_mem : CR.outerCoreFace j ∈ (Finset.univ.image fun i : Fin kw => (F i).val) := by
    have hap := CR.outerCoreApex_spec j
    have hinc : CR.outerCoreFace j ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hw_ap]; exact hap.1⟩
    have := (F.surjective ⟨CR.outerCoreFace j, by exact (by rw [← hw_ap]; exact hap.1)⟩)
    obtain ⟨s0, hs0⟩ := this
    exact Finset.mem_image.mpr ⟨s0, Finset.mem_univ _, congrArg Subtype.val hs0⟩
  obtain ⟨s0, _, hs0_F⟩ := Finset.mem_image.mp hF_oc_mem
  have hs0_yx : (nbr s0).val = y ∧ (nbr (finRotate kw s0)).val = x := by
    have hoc := CR.outerCoreFace_spec j
    have hpair_d : (y, x) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F s0).val) := by
      rw [hs0_F]; exact hoc.2.2.2
    have hv_s0 := hverts s0
    have hap := CR.outerCoreApex_spec j
    have hne_w : w ≠ y ∧ w ≠ x := ⟨by rw [← hw_ap]; exact hap.2.2.1, by rw [← hw_ap]; exact hap.2.1⟩
    have hyx := (CR.core_adj_next j).1.symm
    have hdir_s0 := hdir_f s0
    let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr s0)
    have hp := st.positive; rw [(hcyc s0).1] at hp
    have hne2 : (nbr s0).val ≠ (nbr (finRotate kw s0)).val := fun h => by
      have heq := congrArg Fin.val (hnbr_inj (Subtype.ext h))
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at heq
      have := s0.isLt; by_cases h1 : s0.val + 1 < kw
      · rw [Nat.mod_eq_of_lt h1] at heq; omega
      · rw [show s0.val + 1 = kw by omega, Nat.mod_self] at heq; omega
    have hde := directedEdges_positiveTriangle_of_pos_orient D (F s0).val (nbr s0).property.1 hne2 (nbr _).property.1.symm hv_s0 hp
    rw [hde] at hpair_d; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair_d
    rcases hpair_d with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hne_w.1 h1.symm).elim
    · exact ⟨h1.symm, h2.symm⟩
    · exact (hne_w.2 h2.symm).elim
  -- The remaining `t:= kw - 3 ≥ 1` faces start at `s_b:= rotPow kw 2 s0` and end at `s0`.
  let s_b : Fin kw := rotPow kw 2 s0
  let t : ℕ := kw - 3
  have ht_pos : 1 ≤ t := by omega
  have hnb_is_B (r : ℕ) (hr : r ≤ t) : (nbr (rotPow kw r s_b)).val ∈ BoundarySites D := by
    let idx := rotPow kw r s_b
    have hne_s0 : idx ≠ s0 := fun h => by
      have h1 : rotPow kw (2 + r) s0 = rotPow kw 0 s0 := by
        dsimp only [idx, s_b, rotPow] at h ⊢; rw [← Function.iterate_add_apply, add_comm] at h; exact h
      have := rotPow_inj_lt (by omega) (by omega) h1; omega
    have hne_s1 : idx ≠ finRotate kw s0 := fun h => by
      have h1 : rotPow kw (2 + r) s0 = rotPow kw 1 s0 := by
        dsimp only [idx, s_b, rotPow] at h ⊢; rw [← Function.iterate_add_apply, add_comm] at h; exact h
      have := rotPow_inj_lt (by omega) (by omega) h1; omega
    have hny : (nbr idx).val ≠ y := fun h => hne_s0 (hnbr_inj (Subtype.ext (h.trans hs0_yx.1.symm)))
    have hnx : (nbr idx).val ≠ x := fun h => hne_s1 (hnbr_inj (Subtype.ext (h.trans hs0_yx.2.symm)))
    rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D (nbr idx).val with hB | hS | hD
    · exact hB
    · exfalso
      by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center (nbr idx).val z
      · have hmem : (nbr idx).val ∈ NSet := Finset.mem_inter.mpr
          ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (nbr idx).property,
           Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        rw [hN_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hnx h
        · exact hny h
      · push Not at hDS
        exact (Finset.mem_filter.mp hwS).2 _ (Finset.mem_filter.mpr ⟨hS, hDS⟩) (nbr idx).property
    · exact ((Finset.mem_filter.mp hwP).2 _ hD (nbr idx).property).elim
  let bs : Fin (t + 1) → Fin D.B := fun r =>
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D (nbr (rotPow kw r.val s_b)).val).mp (hnb_is_B r.val (by omega))).choose
  have hbs_eq (r : Fin (t + 1)) : D.boundary.owner (bs r) = (nbr (rotPow kw r.val s_b)).val :=
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnb_is_B r.val (by omega))).choose_spec
  have hbs_inj : Function.Injective bs := fun a b hab => by
    have h1 := congrArg D.boundary.owner hab; rw [hbs_eq, hbs_eq] at h1
    have h2 := hnbr_inj (Subtype.ext h1)
    exact Fin.ext (rotPow_inj_lt (by omega) (by omega) h2)
  have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hbs_inj h); dsimp only at this; omega
  let fs : Fin t → D.Face := fun i => (F (rotPow kw i.val s_b)).val
  have hfs_inj : Function.Injective fs := fun a b hab =>
    Fin.ext (rotPow_inj_lt (by omega) (by omega) (hF_inj hab))
  have hfs_val (i : Fin t) : (fs i).val = {w, D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
    rw [hbs_eq, hbs_eq]; simpa [fs, rotPow_succ] using hverts (rotPow kw i.val s_b)
  have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
    rw [hbs_eq, hbs_eq]; simpa [fs, rotPow_succ] using hdir_f (rotPow kw i.val s_b)
  obtain ⟨ch⟩ := build_star_chord_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
    t ht_pos bs fs (fun _ => w) (fun _ => hwInt) hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
  -- Prove `d < π` from `u:= scaledCenter D w`.
  have hw_len : 0 < length (scaledCenter D w) := by
    have h0 := (interior_adj_boundary_angle_bound D hU
      (show VoronoiAdjacent D.center w (D.boundary.owner (bs ⟨0, by omega⟩)) by rw [hbs_eq]; simpa [rotPow_zero] using (nbr s_b).property)).1
    have hM : 358 / 100 ≤ M0 := le_trans (by norm_num [ocMLoK, ocK]) hc.2.2.2.1
    nlinarith only [h0, hM, upperRadius_pos]
  set d := ∑ j : Fin ch.hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))
  have hd_lt_pi : d < Real.pi := ch.hdp_all hw_len fun r =>
    (interior_adj_boundary_angle_bound D hU (by rw [hbs_eq]; exact (nbr (rotPow kw r.val s_b)).property)).2.1
  have hd_d2 : d ≤ (ncD2HiK : ℝ) / ocK :=
    dcap_two_step D hU ch.hEnd (by rw [hbs_eq]; exact (nbr s_b).property.symm)
      (by rw [hbs_eq]; exact (nbr (rotPow kw t s_b)).property) hd_lt_pi
  -- Sub-face set `F_sub` (`m = 2, s = 0, ws = [b_0, w, b_t]`) and full-face set `F_full` (`m = 3, s = 1, ws = [b_0, x, y, b_t]`).
  let fanSub : Finset D.Face := Finset.univ.image fs
  let F_sub : Finset D.Face := fanSub ∪ ch.exc_all
  have hdisj_sub : Disjoint fanSub ch.exc_all :=
    Finset.disjoint_left.mpr fun f hf he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt
        (ch.hExc_sub_B (fs i) he (by rw [hfs_val i]; simp))
  have hF_sub_card : F_sub.card = ch.hAct := by
    rw [Finset.card_union_of_disjoint hdisj_sub, Finset.card_image_of_injective _ hfs_inj,
        Finset.card_fin, ch.exc_card]; have := fun i : Fin t => ch.hStep_pos i
    have ht_le : t ≤ ch.hAct := by
      rw [ch.hAct_eq]; calc t = ∑ _i : Fin t, 1 := by simp
        _ ≤ ∑ i : Fin t, ch.hStep i := Finset.sum_le_sum fun i _ => this i
    omega
  have hnoD_Fsub : ∀ f ∈ F_sub, ∀ z ∈ DeepSites D, z ∉ f.val := by
    intro f hf z hz hzin
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf1
      have hne : z ≠ w := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hwSh (h ▸ hz)
      exact (Finset.mem_filter.mp hwP).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (fs i) hne hzin (by rw [hfs_val i]; simp)).symm
    · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
        (ch.hExc_sub_B f hf2 hzin)
  have harea_sub : (∑ f ∈ F_sub, scaledFaceArea D f) =
      (∑ j ∈ ch.arc_all, scaledSectorArea D j) +
      (cross (scaledCenter D w) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
       cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D w) / 2) := by
    rw [Finset.sum_union hdisj_sub, Finset.sum_image (fun a _ b _ h => hfs_inj h)]
    have hfan := star_arc_area_sum D hw_nb nbr F hcyc hnbr_inj (by omega) s_b t
    have hfan_eq : (∑ i : Fin t, scaledFaceArea D (fs i)) =
        cross (scaledCenter D w) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
        cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D w) / 2 +
        ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
      rw [show (∑ i : Fin t, scaledFaceArea D (fs i)) = ∑ i : Fin t, scaledFaceArea D (F (rotPow kw i.val s_b)).val from rfl, hfan]
      congr 1; · congr 1 <;> rw [hbs_eq]; simp [rotPow_zero]
      · exact Finset.sum_congr rfl fun i _ => by rw [hbs_eq, hbs_eq]
    rw [hfan_eq, ch.hsum_area]; ring
  let f_s0 : D.Face := (F s0).val
  let f_s1 : D.Face := (F (finRotate kw s0)).val
  let f_last : D.Face := (F (rotPow kw t s_b)).val
  have h3_distinct : f_s0 ≠ f_s1 ∧ f_s0 ≠ f_last ∧ f_s1 ≠ f_last := by
    have hne (a b : ℕ) (ha : a < kw) (hb : b < kw) (hab : a ≠ b) :
        (F (rotPow kw a s0)).val ≠ (F (rotPow kw b s0)).val :=
      fun h => hab (rotPow_inj_lt ha hb (hF_inj h))
    have hlast_eq : rotPow kw t s_b = rotPow kw (2 + t) s0 := by
      dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply, add_comm]
    refine ⟨hne 0 1 (by omega) (by omega) (by omega),
            by rw [show f_last = (F (rotPow kw (2 + t) s0)).val by dsimp [f_last]; rw [hlast_eq]]; exact hne 0 (2 + t) (by omega) (by omega) (by omega),
            by rw [show f_last = (F (rotPow kw (2 + t) s0)).val by dsimp [f_last]; rw [hlast_eq]]; exact hne 1 (2 + t) (by omega) (by omega) (by omega)⟩
  have h3_not_fanSub : f_s0 ∉ fanSub ∧ f_s1 ∉ fanSub ∧ f_last ∉ fanSub := by
    have hno (a : ℕ) (ha : a < kw) (hlo : a < 2 ∨ a = 2 + t) : (F (rotPow kw a s0)).val ∉ fanSub := fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have h1 : rotPow kw (2 + i.val) s0 = rotPow kw a s0 := by
        have := hF_inj hi; simpa [fs, s_b, rotPow, Function.iterate_add_apply, add_comm] using this
      have := rotPow_inj_lt (by omega) ha h1; omega
    have hlast_eq : rotPow kw t s_b = rotPow kw (2 + t) s0 := by
      dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply, add_comm]
    exact ⟨hno 0 (by omega) (Or.inl (by omega)), hno 1 (by omega) (Or.inl (by omega)),
      by rw [show f_last = (F (rotPow kw (2 + t) s0)).val by dsimp [f_last]; rw [hlast_eq]]; exact hno (2 + t) (by omega) (Or.inr rfl)⟩
  let F_full : Finset D.Face := ({f_s0, f_s1, f_last} : Finset D.Face) ∪ F_sub
  have hdisj_3 : Disjoint ({f_s0, f_s1, f_last} : Finset D.Face) F_sub := by
    refine Finset.disjoint_left.mpr fun f h3 hsub => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases Finset.mem_union.mp hsub with hfan | hexc
    · rcases h3 with rfl | rfl | rfl
      · exact h3_not_fanSub.1 hfan
      · exact h3_not_fanSub.2.1 hfan
      · exact h3_not_fanSub.2.2 hfan
    · have hw_in : w ∈ f.val := by
        rcases h3 with rfl | rfl | rfl <;> (rw [hverts]; simp)
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (ch.hExc_sub_B f hexc hw_in)
  have hF_full_card : F_full.card = ch.hAct + 3 := by
    rw [Finset.card_union_of_disjoint hdisj_3, hF_sub_card,
        Finset.card_insert_of_notMem (by simp [h3_distinct.1, h3_distinct.2.1]),
        Finset.card_insert_of_notMem (by simp [h3_distinct.2.2]), Finset.card_singleton]; omega
  have hnoD_Ffull : ∀ f ∈ F_full, ∀ z ∈ DeepSites D, z ∉ f.val := by
    intro f hf z hz hzin
    rcases Finset.mem_union.mp hf with h3 | hsub
    · have hw_in : w ∈ f.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl <;> (rw [hverts]; simp)
      have hne : z ≠ w := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hwSh (h ▸ hz)
      exact (Finset.mem_filter.mp hwP).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hzin hw_in).symm
    · exact hnoD_Fsub f hsub z hz hzin
  have harea_full : (∑ f ∈ F_full, scaledFaceArea D f) =
      (∑ j ∈ ch.arc_all, scaledSectorArea D j) +
      (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
       cross (scaledCenter D y) (scaledCenter D x) / 2 +
       cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2) := by
    rw [Finset.sum_union hdisj_3, harea_sub,
        Finset.sum_insert (by simp [h3_distinct.1, h3_distinct.2.1]),
        Finset.sum_insert (by simp [h3_distinct.2.2]), Finset.sum_singleton]
    have htri (i : Fin kw) : scaledFaceArea D (F i).val =
        cross (scaledCenter D w) (scaledCenter D (nbr i).val) / 2 +
        cross (scaledCenter D (nbr i).val) (scaledCenter D (nbr (finRotate kw i)).val) / 2 +
        cross (scaledCenter D (nbr (finRotate kw i)).val) (scaledCenter D w) / 2 := by
      let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)
      have hp := st.positive; rw [(hcyc i).1] at hp
      have hne2 : (nbr i).val ≠ (nbr (finRotate kw i)).val := fun h => by
        have heq := congrArg Fin.val (hnbr_inj (Subtype.ext h))
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at heq
        have := i.isLt; by_cases h1 : i.val + 1 < kw
        · rw [Nat.mod_eq_of_lt h1] at heq; omega
        · rw [show i.val + 1 = kw by omega, Nat.mod_self] at heq; omega
      exact scaledFaceArea_of_pos_orient D (F i).val (nbr i).property.1 hne2 (nbr _).property.1.symm (hverts i) hp
    have ht0 := htri s0; have ht1 := htri (finRotate kw s0); have htL := htri (rotPow kw t s_b)
    have hr1 : (nbr (finRotate kw (finRotate kw s0))).val = D.boundary.owner (bs ⟨0, by omega⟩) := by
      rw [hbs_eq]; simp [s_b, rotPow]
    have hrL : finRotate kw (rotPow kw t s_b) = s0 := by
      rw [← rotPow_succ, show rotPow kw (t + 1) s_b = rotPow kw kw s0 by
        dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply]; congr 1; omega, rotPow_self]
    rw [hs0_yx.1, hs0_yx.2] at ht0
    rw [hs0_yx.2, hr1] at ht1
    rw [← hbs_eq ⟨t, by omega⟩, hrL, hs0_yx.1] at htL
    change scaledFaceArea D f_s0 = _ at ht0; change scaledFaceArea D f_s1 = _ at ht1; change scaledFaceArea D f_last = _ at htL
    rw [ht0, ht1, htL]; dsimp [cross]; ring
  -- Helper constructors for `F_sub` and `F_full`.
  let absSet : Finset (Fin nCut) := Finset.univ.biUnion fun i : Fin t =>
    match ch.absOpt i with | none => ∅ | some c => {c}
  have hsub_faces (Fset : Finset D.Face) (hF : F_sub ⊆ Fset) (hInc : ∀ f ∈ Fset, f ∈ F_sub ∨ w ∈ f.val) :
      ∀ f ∈ Fset, w ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c := by
    intro f hf; rcases hInc f hf with hsub | hw
    · rcases Finset.mem_union.mp hsub with hfan | hexc
      · left; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan; rw [hfs_val i]; simp
      · right; rw [ch.exc_eq] at hexc; obtain ⟨i, _, hfi⟩ := Finset.mem_biUnion.mp hexc
        cases hc' : ch.absOpt i with
        | none => rw [hc'] at hfi; simp at hfi
        | some c => rw [hc'] at hfi; exact ⟨c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩, hfi⟩
    · left; exact hw
  have habs_cov (Fset : Finset D.Face) (hF : F_sub ⊆ Fset) :
      ∀ c ∈ absSet, dec.arcEdges c ⊆ ch.arc_all ∧ dec.excisedFaces c ⊆ Fset ∧ dec.backFace c ∈ Fset := by
    intro c hcM; obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp hcM
    cases hc' : ch.absOpt i with
    | none => rw [hc'] at hci; simp at hci
    | some c' =>
      rw [hc', Finset.mem_singleton] at hci; subst hci
      refine ⟨ch.hAbs_in_arc i c hc', fun g hg => hF (Finset.mem_union_right _ (by rw [ch.exc_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc', hg]⟩)),
              hF (Finset.mem_union_left _ (by rw [(ch.hAbs_spec i c hc').2.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))⟩
  have hnoexc_apex : ∀ j ∈ ch.arc_all, (∀ c ∈ absSet, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w := by
    intro j hj hno
    obtain ⟨i, hi_ord, rfl⟩ := ch.hNoExc_arc j hj (fun i c hc' hm =>
      hno c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩) hm)
    have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
      have := ch.hStep_end i; rw [ch.hStep_eq i, hi_ord] at this; exact this
    have hbf : fs i = boundaryEdgeFace D (bs ⟨i.val, by omega⟩) :=
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
    have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (bs ⟨i.val, by omega⟩)
    have hm := hsp.1; rw [← hbf, hfs_val i] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact (hsp.2.1 h).elim
    · rw [hn] at hsp; exact (hsp.2.2 h).elim
  have hsub_ext := star_chain_extra_postconds D hB17 dec hBackCard hBackSOO hcf_le2
    (fun _ => hwInt) hfs_val hfs_dir ch ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
  have hfull_ext := star_chain_extra_postconds D hB17 dec hBackCard hBackSOO hcf_le2
    (fun _ => hwInt) hfs_val hfs_dir ch {f_s0, f_s1, f_last} (fun f hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · have h0 : f_s0.val ∩ BoundarySites D = ∅ := by
          ext u; rw [Finset.mem_inter, hverts s0]; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro (h | h | h) hB
          · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ hB)
          · rw [hs0_yx.1] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h ▸ hB)
          · rw [hs0_yx.2] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h ▸ hB)
        rw [h0]; simp
      · have hsub1 : f_s1.val ∩ BoundarySites D ⊆ {D.boundary.owner (bs ⟨0, by omega⟩)} := by
          intro u hu; rw [Finset.mem_inter, hverts] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu.1 with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ hu.2)).elim
          · rw [hs0_yx.2] at h; exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h ▸ hu.2)).elim
          · rw [hbs_eq ⟨0, by omega⟩, rotPow_zero]; exact h
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : f_last.val ∩ BoundarySites D ⊆ {D.boundary.owner (bs ⟨t, by omega⟩)} := by
          intro u hu; rw [Finset.mem_inter, hverts] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu.1 with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ hu.2)).elim
          · rw [hbs_eq ⟨t, by omega⟩]; exact h
          · have hrL : finRotate kw (rotPow kw t s_b) = s0 := by
              rw [← rotPow_succ, show rotPow kw (t + 1) s_b = rotPow kw kw s0 by
                dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply]; congr 1; omega, rotPow_self]
            rw [hrL, hs0_yx.1] at h
            exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h ▸ hu.2)).elim
        exact (Finset.card_le_card hsub1).trans (by simp))
  have hw_ap_arc : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w → j ∈ ch.arc_all := by
    intro j hj
    have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j
    have hw_in : w ∈ (boundaryEdgeFace D j).val := hj ▸ hsp.1
    have hwo : VoronoiAdjacent D.center w (D.boundary.owner j) :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D j)
        (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary j))
        hw_in (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j)
    obtain ⟨idx, hidx⟩ := hnbr_surj ⟨D.boundary.owner j, hwo⟩
    obtain ⟨a, ha_lt, rfl⟩ := exists_rotPow_eq s0 idx
    have ha_ne0 : a ≠ 0 := fun h0 => by
      subst h0; rw [rotPow_zero] at hidx
      have := (congrArg Subtype.val hidx).symm.trans hs0_yx.1
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (this ▸ D.boundary.owner_boundary j)
    have ha_ne1 : a ≠ 1 := fun h1 => by
      subst h1; rw [show rotPow kw 1 s0 = finRotate kw s0 from rfl] at hidx
      have := (congrArg Subtype.val hidx).symm.trans hs0_yx.2
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (this ▸ D.boundary.owner_boundary j)
    have ha_le : a - 2 ≤ t := by omega
    have hjeq : bs ⟨a - 2, by omega⟩ = j := D.owner_injective (by
      rw [hbs_eq]; dsimp only [s_b, rotPow]
      rw [← Function.iterate_add_apply, show a - 2 + 2 = a by omega]
      exact congrArg Subtype.val hidx)
    have hne_t : a - 2 ≠ t := fun ht => by
      have hbf_eq : boundaryEdgeFace D j = f_last :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover (boundaryEdgeFace D j) f_last (w, D.boundary.owner j)
          (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D j, hj]; simp)
          (by
            have hde := directedEdges_positiveTriangle_of_pos_orient D f_last (nbr (rotPow kw t s_b)).property.1
              (by
                intro he; have := congrArg Fin.val (hnbr_inj (Subtype.ext he))
                rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at this
                have hlt := (rotPow kw t s_b).isLt; by_cases h1 : (rotPow kw t s_b).val + 1 < kw
                · rw [Nat.mod_eq_of_lt h1] at this; omega
                · rw [show (rotPow kw t s_b).val + 1 = kw by omega, Nat.mod_self] at this; omega)
              (nbr _).property.1.symm (hverts (rotPow kw t s_b))
              (by have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr (rotPow kw t s_b))).positive; rw [(hcyc _).1] at hp; exact hp)
            rw [hde]; simp [← hbs_eq ⟨t, by omega⟩, show (⟨t, by omega⟩ : Fin (t + 1)) = ⟨a - 2, by omega⟩ from Fin.ext ht.symm, hjeq])
      have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
      rw [hbf_eq, hverts] at hr
      have hrL : finRotate kw (rotPow kw t s_b) = s0 := by
        rw [← rotPow_succ, show rotPow kw (t + 1) s_b = rotPow kw kw s0 by
          dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply]; congr 1; omega, rotPow_self]
      rw [hrL, hs0_yx.1, ← hbs_eq ⟨t, by omega⟩, show (⟨t, by omega⟩ : Fin (t + 1)) = ⟨a - 2, by omega⟩ from Fin.ext ht.symm, hjeq] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
      · exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j h.symm
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h ▸ D.boundary.owner_boundary _)
    rw [← hjeq]; exact hsub_ext.1 ⟨a - 2, by omega⟩
  have hmk_sub (name : String) {r : _} (hf : rows.find? (fun z => z.1 == name) = some r)
      (hm2 : r.2.2.1 = 2) (hs0 : r.2.2.2.1 = 0) (he0 : r.2.2.2.2.2.2.1 = 0)
      (hh_ge : r.2.1 ≤ ch.hAct) (hd_cap : d ≤ (r.2.2.2.2.2.1 : ℝ) / ocK)
      (hcond : (r.2.2.2.2.2.2.2.1 = false → d ≤ (r.2.2.2.2.1 : ℝ) / ocK +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) ∧
        (r.2.2.2.2.2.2.2.1 = true →
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) +
              2 * ((r.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius) ∨
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
              2 * ((r.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius))) :
      ∃ C : OCCap D ln ld bh, C.arc = ch.arc_all ∧ C.faces = F_sub ∧ C.costK = capCostOf rows name := by
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hf
    rcases r with ⟨rn, rh, rm, rs, rdm, rdc, re0, rue, rho, rxs, rxlo, rus, rwh, rcost⟩
    dsimp only at hm2 hs0 he0 hh_ge hd_cap hcond hcost; subst hm2 hs0 he0
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
      hh_ge ch.hAct_le_B F_sub (by rw [hF_sub_card]; dsimp only; omega) hnoD_Fsub
      [D.boundary.owner (bs ⟨0, by omega⟩), w, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
      (by rw [ch.hEnd]; rfl)
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr s_b).property.symm
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr (rotPow kw t s_b)).property)
      rfl (by rw [← ch.arc_eq, harea_sub, Fin.sum_univ_two]; simp)
      hd_lt_pi hd_cap (by dsimp only [d] at hcond; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]; exact hcond)
    exact ⟨C, hCa.trans ch.arc_eq.symm, hCf, hCk.trans hcost.symm⟩
  have hmk_full (name : String) {r : _} (hf : rows.find? (fun z => z.1 == name) = some r)
      (hm3 : r.2.2.1 = 3) (hs1 : r.2.2.2.1 = 1) (he0 : r.2.2.2.2.2.2.1 = 0)
      (hh_ge : r.2.1 ≤ ch.hAct) (hd_cap : d ≤ (r.2.2.2.2.2.1 : ℝ) / ocK)
      (hdm_ok : d ≤ (r.2.2.2.2.1 : ℝ) / ocK +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)))
      (hue_f : r.2.2.2.2.2.2.2.1 = false) :
      ∃ C : OCCap D ln ld bh, C.arc = ch.arc_all ∧ C.faces = F_full ∧ C.costK = capCostOf rows name := by
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hf
    rcases r with ⟨rn, rh, rm, rs, rdm, rdc, re0, rue, rho, rxs, rxlo, rus, rwh, rcost⟩
    dsimp only at hm3 hs1 he0 hh_ge hd_cap hdm_ok hue_f hcost; subst hm3 hs1 he0 hue_f
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
      hh_ge ch.hAct_le_B F_full (by rw [hF_full_card]; dsimp only; omega) hnoD_Ffull
      [D.boundary.owner (bs ⟨0, by omega⟩), x, y, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
      (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f_s1
            (fun h => by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell j)) (h ▸ D.boundary.owner_boundary _))
            (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts, hbs_eq]; simp [s_b, rotPow])
            (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts, hs0_yx.2]; simp)
        · exact CR.core_adj_next j
        · exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f_last
            (fun h => by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)) (h.symm ▸ D.boundary.owner_boundary _))
            (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts]
                have hrL : finRotate kw (rotPow kw t s_b) = s0 := by
                  rw [← rotPow_succ, show rotPow kw (t + 1) s_b = rotPow kw kw s0 by
                    dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply]; congr 1; omega, rotPow_self]
                rw [hrL, hs0_yx.1]; simp)
            (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts, hbs_eq ⟨t, by omega⟩]; simp))
      rfl (by rw [← ch.arc_eq, harea_full, Fin.sum_univ_three]; simp)
      hd_lt_pi hd_cap ⟨fun _ => by dsimp only [d] at hdm_ok; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]; exact hdm_ok, fun h1 => by cases h1⟩
    exact ⟨C, hCa.trans ch.arc_eq.symm, hCf, hCk.trans hcost.symm⟩
  -- Relate `ew, qw` on `Fin t` to `absSet`.
  have hgb := starChordChain_gap_bounds D hU hcf_le2 ht_pos ch
  dsimp only at hgb
  rcases hgb with ⟨hpart_t, hh_eq, hd_all_dec, hd_2e1_1, hd_1dec⟩
  set ew := (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false) = true).card
  set qw := (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 2 | none => false) = true).card
  set ow := (Finset.univ.filter fun i : Fin t => (ch.absOpt i).isNone = true).card
  have habs_ew : ew = (absSet.filter fun c => dec.capFaces c = 1).card := by
    by_cases hn0 : nCut = 0
    · subst hn0
      have h1 : ew = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => by
        cases hc' : ch.absOpt i with | none => simp | some c => exact Fin.elim0 c)
      have h2 : (absSet.filter fun c => dec.capFaces c = 1).card = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun c _ => Fin.elim0 c)
      omega
    let f : Fin t → Fin nCut := fun i => (ch.absOpt i).getD ⟨0, by omega⟩
    have hfinj : Set.InjOn f ((Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false) = true) : Set (Fin t)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases hci : ch.absOpt i with
      | none => rw [hci] at hi; cases hi
      | some ci => cases hcj : ch.absOpt j with
        | none => rw [hcj] at hj; cases hj
        | some cj => simp only [f, hci, hcj, Option.getD_some] at heq; exact ch.hAbs_inj i j ci hci (heq ▸ hcj)
    have hmap : (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false) = true).image f =
        absSet.filter fun c => dec.capFaces c = 1 := by
      ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, absSet, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi, rfl⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; cases hi
        | some ci => rw [hci] at hi; simp only [beq_iff_eq] at hi; exact ⟨⟨i, by simp [hci, f]⟩, by simpa [f, hci] using hi⟩
      · rintro ⟨⟨i, hi⟩, hcf1⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; simp at hi
        | some ci => rw [hci, Finset.mem_singleton] at hi; subst hi; exact ⟨i, by simp [hci, hcf1], by simp [f, hci]⟩
    rw [← hmap, Finset.card_image_of_injOn hfinj]
  have habs_qw : qw = (absSet.filter fun c => dec.capFaces c = 2).card := by
    by_cases hn0 : nCut = 0
    · subst hn0
      have h1 : qw = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => by
        cases hc' : ch.absOpt i with | none => simp | some c => exact Fin.elim0 c)
      have h2 : (absSet.filter fun c => dec.capFaces c = 2).card = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun c _ => Fin.elim0 c)
      omega
    let f : Fin t → Fin nCut := fun i => (ch.absOpt i).getD ⟨0, by omega⟩
    have hfinj : Set.InjOn f ((Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 2 | none => false) = true) : Set (Fin t)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases hci : ch.absOpt i with
      | none => rw [hci] at hi; cases hi
      | some ci => cases hcj : ch.absOpt j with
        | none => rw [hcj] at hj; cases hj
        | some cj => simp only [f, hci, hcj, Option.getD_some] at heq; exact ch.hAbs_inj i j ci hci (heq ▸ hcj)
    have hmap : (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 2 | none => false) = true).image f =
        absSet.filter fun c => dec.capFaces c = 2 := by
      ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, absSet, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi, rfl⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; cases hi
        | some ci => rw [hci] at hi; simp only [beq_iff_eq] at hi; exact ⟨⟨i, by simp [hci, f]⟩, by simpa [f, hci] using hi⟩
      · rintro ⟨⟨i, hi⟩, hcf2⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; simp at hi
        | some ci => rw [hci, Finset.mem_singleton] at hi; subst hi; exact ⟨i, by simp [hci, hcf2], by simp [f, hci]⟩
    rw [← hmap, Finset.card_image_of_injOn hfinj]
  -- Extract row existence in ALL 4 regimes uniformly (`rcases hrows_c1`).
  have hord_gap (hh : ch.hAct ≤ 4) : d ≤ (((ch.hAct - 1 : ℕ) * ncB2 : Int) : ℝ) / ocK +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) := by
    have hpos : 1 ≤ ch.hAct := by
      rw [ch.hAct_eq]
      exact (ch.hStep_pos ⟨0, by omega⟩).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have hg := chain_gap_le_ordinary D hU (bs ⟨0, by omega⟩) (h := ch.hAct) hpos
    rw [ch.hEnd] at hg; dsimp only [d]; push_cast; exact hg
  have hd_b1 : ch.hAct = 1 → d ≤ (ocBetaHiK : ℝ) / ocK := fun hh1 => by
    have hg := hord_gap (by omega); rw [hh1] at hg; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Int.cast_zero, zero_div, zero_add] at hg
    have h1 := (scaledFootprintHalfAngle_mem D hU (bs ⟨0, by omega⟩)).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hU (bs ⟨t, by omega⟩)).2; rw [alphaMax_Q0_eq] at h2
    have ha := hc.2.2.2.2.2.2.2.2.1
    have hnum : 2 * ((ocAlphaHiK : ℝ) / ocK) ≤ (ocBetaHiK : ℝ) / ocK := by norm_num [ocAlphaHiK, ocBetaHiK, ocK]
    dsimp only [d] at hg ⊢; linarith only [hg, h1, h2, ha, hnum]
  have hd_d2_le_dm (dm : Int) (hdm : ncD2HiK ≤ dm) : d ≤ (dm : ℝ) / ocK +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) := by
    have h1 := (scaledFootprintHalfAngle_mem D hU (bs ⟨0, by omega⟩)).1
    have h2 := (scaledFootprintHalfAngle_mem D hU (bs ⟨t, by omega⟩)).1
    have hle := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hdm) ocK_posR.le
    dsimp only [d] at hd_d2 ⊢; linarith only [hd_d2, h1, h2, hle]
  have hret_sub {C : OCCap D ln ld bh} (hCa : C.arc = ch.arc_all) (hCf : C.faces = F_sub) :
      (∀ f ∈ C.faces, w ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w) := by
    rw [hCa, hCf]; exact ⟨hsub_faces F_sub Finset.Subset.rfl (fun _ hf => Or.inl hf), habs_cov F_sub Finset.Subset.rfl, hnoexc_apex⟩
  have hret_full' {C : OCCap D ln ld bh} (hCa : C.arc = ch.arc_all) (hCf : C.faces = F_full) :
      (∀ f ∈ C.faces, w ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = w) := by
    rw [hCa, hCf]; refine ⟨hsub_faces F_full Finset.subset_union_right (fun f hf => ?_), habs_cov F_full Finset.subset_union_right, hnoexc_apex⟩
    rcases Finset.mem_union.mp hf with h3 | hsub
    · right; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl <;> (rw [hverts]; simp)
    · exact Or.inl hsub
  -- Helper: lookup `name` in `rows` with exact metadata (all 4 regimes share exact `(h,m,s,dm,dcap,e0,ue,ho)`!).
  have hq_dich : qw = 0 ∨ (ew = 0 ∧ qw = 1) := by
    rcases hq_excl with h1 | ⟨hn1, h2⟩
    · left; rw [habs_qw]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h1 c; omega)
    · by_cases hq0 : qw = 0
      · left; exact hq0
      · right
        have h1e : ew = 0 := by rw [habs_ew]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h2 c; omega)
        have hle1 : qw ≤ 1 := by
          rw [habs_qw]; calc (absSet.filter _).card ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = nCut := Finset.card_fin nCut
            _ = 1 := hn1
        exact ⟨h1e, by omega⟩
  have hfind_c1_spec :
      (∃ r, rows.find? (fun z => z.1 == "c1_1") = some r ∧ r.2.1 = 1 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 1 ∧ r.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_2") = some r ∧ r.2.1 = 2 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 1 ∧ r.2.2.2.2.1 = ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.1 = 3 * ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_e1_2") = some r ∧ r.2.1 = 2 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 1 ∧ r.2.2.2.2.1 = ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_e1_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 1) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_2e1_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.1 = 2 * ocBetaHiK ∧ r.2.2.2.2.2.1 = 2 * ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_2e1_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.1 = 4 * ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_3e1_6") = some r ∧ r.2.1 = 6 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.1 = 5 * ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_e2_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 1 ∧ r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_e2_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 1) ∧
      (∃ r, rows.find? (fun z => z.1 == "c1_e2_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 0 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 2) := by
    rcases hrows_c1 with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨⟨r1, hf1, hs1⟩, ⟨r2, hf2, hs2⟩, ⟨r3, hf3, hs3⟩, ⟨r4, hf4, hs4⟩,
          ⟨re12, hfe12, hse12⟩, ⟨re13, hfe13, hse13⟩, ⟨r2e4, hf2e4, hs2e4⟩,
          ⟨r2e5, hf2e5, hs2e5⟩, ⟨r3e6, hf3e6, hs3e6⟩, ⟨re23, hfe23, hse23⟩,
          ⟨re24, hfe24, hse24⟩, ⟨re25, hfe25, hse25⟩⟩ := hfind_c1_spec
  rcases hq_dich with hq0 | ⟨he0, hq1⟩
  · by_cases he0 : ew = 0
    · by_cases h1 : ch.hAct = 1
      · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c1_1" hf1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.2.2.1 (by omega)
          (by rw [hs1.2.2.2.2.1]; exact hd_b1 h1)
          (by rw [hs1.2.2.2.1]; simpa [h1] using hord_gap (by omega)) hs1.2.2.2.2.2.2
        exact ⟨C, ew, qw, absSet, (hret_full' hCa hCf).1, (hret_full' hCa hCf).2.1, (hret_full' hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact hfull_ext.2.1), (by rw [hCf]; exact hfull_ext.2.2),
          habs_ew, habs_qw, Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_left _ _)⟩⟩
      · by_cases h2 : ch.hAct = 2
        · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c1_2" hf2 hs2.2.1 hs2.2.2.1 hs2.2.2.2.2.2.1 (by omega)
            (by rw [hs2.2.2.2.2.1]; exact hd_d2)
            (by rw [hs2.2.2.2.1]; simpa [h2] using hord_gap (by omega)) hs2.2.2.2.2.2.2
          exact ⟨C, ew, qw, absSet, (hret_full' hCa hCf).1, (hret_full' hCa hCf).2.1, (hret_full' hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact hfull_ext.2.1), (by rw [hCf]; exact hfull_ext.2.2),
            habs_ew, habs_qw, Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_right _ _)⟩⟩
        · by_cases h3 : ch.hAct = 3
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_3" hf3 hs3.2.1 hs3.2.2.1 hs3.2.2.2.2.2.1 (by omega)
              (by rw [hs3.2.2.2.2.1]; exact hd_d2)
              ⟨(fun _ => by rw [hs3.2.2.2.1]; simpa [h3] using hord_gap (by omega)), (fun h => by rw [hs3.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_left _ _)⟩⟩
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_4" hf4 hs4.2.1 hs4.2.2.1 hs4.2.2.2.2.2.1 (by omega)
              (by rw [hs4.2.2.2.2.1]; exact hd_d2)
              ⟨(fun _ => by rw [hs4.2.2.2.1]; exact hd_d2_le_dm _ (by decide)), (fun h => by rw [hs4.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_right _ _)⟩⟩
    · by_cases he1 : ew = 1
      · by_cases ho0 : ow = 0
        · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c1_e1_2" hfe12 hse12.2.1 hse12.2.2.1 hse12.2.2.2.2.2.1 (by omega)
            (by rw [hse12.2.2.2.2.1]; have h := hd_all_dec ho0; rw [show (t : ℝ) = 1 by exact_mod_cast (show t = 1 by omega), one_mul] at h; exact h)
            (by rw [hse12.2.2.2.1]; have h := hord_gap (by omega); rw [show ch.hAct = 2 by omega] at h; simpa using h) hse12.2.2.2.2.2.2
          exact ⟨C, ew, qw, absSet, (hret_full' hCa hCf).1, (hret_full' hCa hCf).2.1, (hret_full' hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact hfull_ext.2.1), (by rw [hCf]; exact hfull_ext.2.2),
            habs_ew, habs_qw, Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact min_le_left _ _⟩)⟩
        · by_cases ho1 : ow = 1
          · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false) = true).card by omega)
            have hi0_s : (ch.absOpt i0).isSome = true := by
              have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
            have ht2 : t = 2 := by omega
            have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
            have hi0_cases : i0.val = 0 ∨ i0.val = t - 1 := by omega
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_e1_3" hfe13 hse13.2.1 hse13.2.2.1 hse13.2.2.2.2.1 (by omega)
              (by rw [hse13.2.2.2.1]; exact hd_d2)
              ⟨(fun h => by rw [hse13.2.2.2.2.2.1] at h; cases h), (fun _ => by
                rw [hse13.2.2.2.2.2.2]
                rcases hi0_cases with h0 | hL
                · left; simpa [d, ho1] using h1d.1 h0
                · right; simpa [d, ho1] using h1d.2.1 hL)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_left _ _)⟩)⟩
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_4" hf4 hs4.2.1 hs4.2.2.1 hs4.2.2.2.2.2.1 (by omega)
              (by rw [hs4.2.2.2.2.1]; exact hd_d2)
              ⟨(fun _ => by rw [hs4.2.2.2.1]; exact hd_d2_le_dm _ (by decide)), (fun h => by rw [hs4.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_right _ _)⟩)⟩
      · by_cases he2 : ew = 2
        · by_cases ho0 : ow = 0
          · have h2b : d ≤ ((2 * ocBetaHiK : Int) : ℝ) / ocK := by
              have h := hd_all_dec ho0; dsimp only [d]; rw [show (t : ℝ) = 2 by exact_mod_cast (show t = 2 by omega)] at h; push_cast at h ⊢; exact by rw [mul_div_assoc]; exact h
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_2e1_4" hf2e4 hs2e4.2.1 hs2e4.2.2.1 hs2e4.2.2.2.2.2.1 (by omega)
              (by rw [hs2e4.2.2.2.2.1]; exact h2b)
              ⟨(fun _ => by rw [hs2e4.2.2.2.1]; dsimp only [d] at h2b ⊢; linarith only [h2b, (scaledFootprintHalfAngle_mem D hU (bs ⟨0, by omega⟩)).1, (scaledFootprintHalfAngle_mem D hU (bs ⟨t, by omega⟩)).1]),
               (fun h => by rw [hs2e4.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inr (Or.inr (Or.inl ⟨he2, hq0, by rw [hCk]; exact min_le_left _ _⟩))⟩
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_2e1_5" hf2e5 hs2e5.2.1 hs2e5.2.2.1 hs2e5.2.2.2.2.2.1 (by omega)
              (by rw [hs2e5.2.2.2.2.1]; exact hd_d2)
              ⟨(fun _ => by rw [hs2e5.2.2.2.1]; exact hd_d2_le_dm _ (by decide)), (fun h => by rw [hs2e5.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inr (Or.inr (Or.inl ⟨he2, hq0, by rw [hCk]; exact min_le_right _ _⟩))⟩
        · have he3 : ew = 3 := by
            have hle3 : ew ≤ 3 := by
              rw [habs_ew]
              exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ absSet))).trans he1_le3
            omega
          obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_3e1_6" hf3e6 hs3e6.2.1 hs3e6.2.2.1 hs3e6.2.2.2.2.2.1 (by omega)
            (by rw [hs3e6.2.2.2.2.1]; exact hd_d2)
            ⟨(fun _ => by rw [hs3e6.2.2.2.1]; exact hd_d2_le_dm _ (by decide)), (fun h => by rw [hs3e6.2.2.2.2.2.2] at h; cases h)⟩
          exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
            habs_ew, habs_qw, Or.inr (Or.inr (Or.inr (Or.inl ⟨he3, hq0, by rw [hCk]⟩)))⟩
  · -- `ew = 0, qw = 1` (`e2 = 1`!)
    by_cases ho0 : ow = 0
    · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c1_e2_3" hfe23 hse23.2.1 hse23.2.2.1 hse23.2.2.2.2.2.1 (by omega)
        (by rw [hse23.2.2.2.2.1]; have h := hd_all_dec ho0; rw [show (t : ℝ) = 1 by exact_mod_cast (show t = 1 by omega), one_mul] at h; exact h)
        (by rw [hse23.2.2.2.1]; have h := hord_gap (by omega); rw [show ch.hAct = 3 by omega] at h; dsimp only [d]; simpa only [Nat.reduceSub, Nat.cast_ofNat] using h) hse23.2.2.2.2.2.2
      exact ⟨C, ew, qw, absSet, (hret_full' hCa hCf).1, (hret_full' hCa hCf).2.1, (hret_full' hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact hfull_ext.2.1), (by rw [hCf]; exact hfull_ext.2.2),
        habs_ew, habs_qw, Or.inr (Or.inr (Or.inr (Or.inr ⟨he0, hq1, Or.inl (by rw [hCk]; exact min_le_left _ _)⟩)))⟩
    · by_cases ho1 : ow = 1
      · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < qw by rw [hq1]; decide)
        have hi0_s : (ch.absOpt i0).isSome = true := by
          have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
        have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
        have hi0_cases : i0.val = 0 ∨ i0.val = t - 1 := by omega
        obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_e2_4" hfe24 hse24.2.1 hse24.2.2.1 hse24.2.2.2.2.1 (by omega)
          (by rw [hse24.2.2.2.1]; exact hd_d2)
          ⟨(fun h => by rw [hse24.2.2.2.2.2.1] at h; cases h), (fun _ => by
            rw [hse24.2.2.2.2.2.2]
            rcases hi0_cases with h0 | hL
            · left; simpa [d, ho1] using h1d.1 h0
            · right; simpa [d, ho1] using h1d.2.1 hL)⟩
        exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
          habs_ew, habs_qw, Or.inr (Or.inr (Or.inr (Or.inr ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_right _ _).trans (min_le_left _ _))⟩)))⟩
      · by_cases ho2 : ow = 2
        · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < qw by rw [hq1]; decide)
          have hi0_s : (ch.absOpt i0).isSome = true := by
            have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
          have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
          by_cases hend : i0.val = 0 ∨ i0.val = t - 1
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_sub "c1_e2_5" hfe25 hse25.2.1 hse25.2.2.1 hse25.2.2.2.2.1 (by omega)
              (by rw [hse25.2.2.2.1]; exact hd_d2)
              ⟨(fun h => by rw [hse25.2.2.2.2.2.1] at h; cases h), (fun _ => by
                rw [hse25.2.2.2.2.2.2]
                rcases hend with h0 | hL
                · left; simpa [d, ho2] using h1d.1 h0
                · right; simpa [d, ho2] using h1d.2.1 hL)⟩
            exact ⟨C, ew, qw, absSet, (hret_sub hCa hCf).1, (hret_sub hCa hCf).2.1, (hret_sub hCa hCf).2.2, (by rw [hCa]; exact hw_ap_arc), (by rw [hCa, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)),
              habs_ew, habs_qw, Or.inr (Or.inr (Or.inr (Or.inr ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_right _ _).trans (min_le_right _ _))⟩)))⟩
          · -- Middle `e2` (`ow = 2`, `h = 5`): direct `m4` closure via `c1_e2_5_mid` (`7,486,183 > 6,827,340`).
            have hmid_d := h1d.2.2 (by omega) (by omega)
            rw [ho2] at hmid_d
            have hm4_eq : rows = ocCapCerts_m4 := hm4_or_e2_0.resolve_left fun h1 => by
              have hq0' : qw = 0 := by
                rw [habs_qw]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h1 c; omega)
              omega
            subst hm4_eq
            obtain ⟨rfl, rfl, rfl⟩ := hm4_spec rfl
            have hmm := checkCapRowsMeta_parts.2.2.2.2.1
            have hfm : ocCapMidCerts_m4.find? (fun z => z.1 == "c1_e2_5_mid") =
                some ("c1_e2_5_mid", 5, 2, 0, 1004778, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 5809005, 7486183) := rfl
            obtain ⟨hrow, hmeta, _⟩ := capRow_lookup checkCapMidCerts_m4_ok hmm hfm
            obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
              (by change 5 ≤ ch.hAct; omega) ch.hAct_le_B F_sub (by rw [hF_sub_card]; dsimp only; omega) hnoD_Fsub
              [D.boundary.owner (bs ⟨0, by omega⟩), w, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
              (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
              (fun i hi => by
                simp only [List.length_cons, List.length_nil] at hi
                rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
                · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr s_b).property.symm
                · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr (rotPow kw t s_b)).property)
              rfl (by rw [← ch.arc_eq, harea_sub, Fin.sum_univ_two]; simp)
              hd_lt_pi hd_d2
              ⟨fun _ => by
                 rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]
                 norm_num [ncB2, ocAlphaHiK, ocBetaHiK] at hmid_d ⊢; exact hmid_d,
               fun h => by cases h⟩
            exact ⟨C, ew, qw, absSet, (hret_sub (hCa.trans ch.arc_eq.symm) hCf).1, (hret_sub (hCa.trans ch.arc_eq.symm) hCf).2.1,
              (hret_sub (hCa.trans ch.arc_eq.symm) hCf).2.2, (by rw [hCa, ← ch.arc_eq]; exact hw_ap_arc), (by rw [hCa, ← ch.arc_eq, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨he0, hq1, Or.inr ⟨rfl, by rw [hCk]; decide +kernel⟩⟩)))⟩
        · -- `ow ≥ 3` (`h ≥ 6`): direct `m4` closure via `c1_e2_6_any` (`11,265,055 > 6,827,340`).
          have hm4_eq : rows = ocCapCerts_m4 := hm4_or_e2_0.resolve_left fun h1 => by
            have hq0' : qw = 0 := by
              rw [habs_qw]
              refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ h2 => ?_)
              have := h1 c; omega
            exact Nat.ne_of_gt (by rw [hq1]; decide : 0 < qw) hq0'
          subst hm4_eq
          obtain ⟨rfl, rfl, rfl⟩ := hm4_spec rfl
          have hmm := checkCapRowsMeta_parts.2.2.2.2.1
          have hfm : ocCapMidCerts_m4.find? (fun z => z.1 == "c1_e2_6_any") =
              some ("c1_e2_6_any", 6, 2, 0, 1183162, 1183162, 0, false, 1, [3000000, 3000000], 1333333, 6000002, 5889171, 11265055) := rfl
          obtain ⟨hrow, hmeta, _⟩ := capRow_lookup checkCapMidCerts_m4_ok hmm hfm
          obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
            (by change 6 ≤ ch.hAct; omega) ch.hAct_le_B F_sub (by rw [hF_sub_card]; dsimp only; omega) hnoD_Fsub
            [D.boundary.owner (bs ⟨0, by omega⟩), w, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
            (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
            (fun i hi => by
              simp only [List.length_cons, List.length_nil] at hi
              rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
              · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr s_b).property.symm
              · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hbs_eq]; exact (nbr (rotPow kw t s_b)).property)
            rfl (by rw [← ch.arc_eq, harea_sub, Fin.sum_univ_two]; simp)
            hd_lt_pi hd_d2
            ⟨fun _ => by
               rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]
               exact hd_d2_le_dm 1183162 le_rfl, fun h => by cases h⟩
          exact ⟨C, ew, qw, absSet, (hret_sub (hCa.trans ch.arc_eq.symm) hCf).1, (hret_sub (hCa.trans ch.arc_eq.symm) hCf).2.1,
            (hret_sub (hCa.trans ch.arc_eq.symm) hCf).2.2, (by rw [hCa, ← ch.arc_eq]; exact hw_ap_arc), (by rw [hCa, ← ch.arc_eq, hCf]; exact fun f hf hne => hsub_ext.2.1 f (by rw [Finset.empty_union]; exact hf) hne), (by rw [hCf]; exact fun f hf => hsub_ext.2.2 f (by rw [Finset.empty_union]; exact hf)), habs_ew, habs_qw,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨he0, hq1, Or.inr ⟨rfl, by rw [hCk]; decide +kernel⟩⟩)))⟩


end Realization

end DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps
