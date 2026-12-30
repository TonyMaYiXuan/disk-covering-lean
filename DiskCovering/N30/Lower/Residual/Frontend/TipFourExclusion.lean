module

public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Excludes `maxTipFanDegree D = 4` in the two remaining residual boundary cases on `m = 30`:
1. `b18_e2_one_maxTipFanDegree_le_three`: `D.B = 18 ∧ quadCapCount D = 1 → maxTipFanDegree D ≤ 3`.
2. `b17_c2_one_maxTipFanDegree_le_three`: `D.B = 17 ∧ doublePocketCount D = 1 → maxTipFanDegree D ≤ 3`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.TipFourExclusion

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (mem_interiorSites_iff three_cycle_is_face adjacent_of_face face_count_euler interior_degree_ge_four
   interior_edge_second_face_of_mem deep_neighbor_mem_interior deep_nonempty)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledFaceArea scaledSectorArea scaledSectorArea_eq_half_cross
   lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho open_chain_radial_product_ge strictMonoOn_radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv m30Iv alpha30Iv beta30Iv
   q30Iv_contains m30Iv_contains alpha30Iv_contains beta30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_length_lt ownerStep chainPolarSpan chainPolarSpan_upper)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites
   BoundarySites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_trichotomy boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one
   boundaryShift_add boundaryNext_prev boundaryPrev_next boundaryShift_eq_iff
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   oooBoundaryEdges shellBoundaryEdges fanDegree
   isRawOOOEars rawOOOEars_face_val isSingleEar singleEarIndices quadCapIndices singleEarCount quadCapCount
   pureShellSites deepShellSites singlePocketSites doublePocketEdges doublePocketCount earOwnedEdges)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (gReqByB maxTipFanDegree)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (capFn_eq scaledNormRadius_eq_radialRho chainPolarSpan_angle_identity
   scaledFaceArea_div_U_sq_le_capFn raw_ear_sector_telescope
   CleanSingleEarLayout
   angle_dlen4_two_edge_cap_excluded shell_fan_arc_hull
   unconditional_maxFanDegree_le_gReqByB fan_sector_face_telescope
   quadCap_sector_telescope_and_bound)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf faceIndicator boundary_next_adjacent
   edgeCoefficient_faceIndicator_iff outsideFaces_scaled_area_eq
   edgeAtom cap_face_count_ge directedBoundaryOf_not_subset_outer_of_proper
   directedBoundaryOf_out_eq_in directedBoundaryOf_adjacent)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (edgeFaceTax threeEdgeFbar3 threeEdgeT threeEdgeP threeEdgeZ threeEdgePsi
   enclosedInterior ooo_whitelist_all_B_of_cover
   three_edge_cap_excluded_of_residual three_edge_chain_area_tax_bound)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (twoEdgeFbar2 twoEdgePsi earCapFn ocCapFn
   ocK ocQLoK ocMLoK ocM2LoK ocAlphaLoK ocAlphaHiK ocBetaHiK ocA0LoK ocSq3HiK
   ocFastCosHi checkPartK checkPartK_sound
   ocGroupLineIv ocGroupLHiK ocGroupRows
   checkOcKConsts checkOcKConsts_ok checkOcGroupPart
   checkOcPartG0_ok checkOcPartG1_ok
   ocLookupTgt checkOcBudgetCmp ocEvalBinK ocEvalBinK_sound ocCapUpperK ocOrdLineIv_sound)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqNorm sqDist_eq vsub vadd)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges full_boundary_eq_outer edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch faceBoundary)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients (edgeCoefficient)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Pure-Kernel Scale-`10^6` Certificates & Budget Checker -/

private def tip4G1Rows : List (Nat × Nat × Int × List (Int × Int × Int × Int)) := [
  (2, 4, -10444, [
    (1060351, 0, 0, 0),
    (1106309, 0, 0, 1529245),
    (1131711, 0, 0, 1263862),
    (1151135, 0, 0, 1058378),
    (1170663, 0, 0, 849593),
    (1199247, 0, 0, 539882),
    (1758448, 0, 0, 0)
  ]),
  (0, 2, -4048, [(565166, 0, 0, 0)])
]

private def tip4G0Rows : List (Nat × Nat × Int × List (Int × Int × Int × Int)) := [
  (3, 1, -12000, [(439612, 0, 0, 0)]),
  (3, 2, -18500, [(879224, 0, 0, 0)]),
  (3, 3, -26000, [(1318836, 0, 0, 0)]),
  (3, 4, -33000, [(1732558, 0, 0, 0), (1758448, 4152834, 0, 0)]),
  (3, 5, -35000, [
    (1827584, 0, 0, 0),
    (1932887, 3596218, 5694894, 2947606),
    (2000000, 3652149, 0, 0)
  ]),
  (3, 6, -36000, [
    (1874120, 0, 0, 0),
    (1994555, 0, 5779544, 2547019),
    (2000000, 0, 0, 0)
  ])
]

private def checkTip4Rows (gid : Nat)
    (rows : List (Nat × Nat × Int × List (Int × Int × Int × Int))) : Bool :=
  let lHiK := ocGroupLHiK gid
  rows.all fun (ck, m, tgtMilli, steps) =>
    checkPartK (ocEvalBinK lHiK ck m (tgtMilli * 1000)) 0 (ocCapUpperK ck m) steps

private theorem checkTip4G1Rows_ok : checkTip4Rows 1 tip4G1Rows = true := by decide +kernel
private theorem checkTip4G0Rows_ok : checkTip4Rows 0 tip4G0Rows = true := by decide +kernel

private def checkTip4LineOkAux (gid : Nat) (opt : Option (FixedIv × FixedIv)) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    lIv.hi * ocK ≤ ocGroupLHiK gid * S &&
    cOrdIv.hi ≤ a0Iv.lo

private def checkTip4LineOk (gid : Nat) : Bool :=
  checkTip4LineOkAux gid (ocGroupLineIv gid)

private theorem checkTip4LineG0_ok : checkTip4LineOk 0 = true := by decide +kernel
private theorem checkTip4LineG1_ok : checkTip4LineOk 1 = true := by decide +kernel

private def checkTip4CmpAux (opt : Option (FixedIv × FixedIv)) (nOrd fRem : Nat) (sumM : Int) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) => checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem sumM

private def checkTip4Cmp (gid nOrd fRem : Nat) (sumM : Int) : Bool :=
  checkTip4CmpAux (ocGroupLineIv gid) nOrd fRem sumM

private theorem checkTip4B18_ok : checkTip4Cmp 0 11 34 (-18742 - 8735) = true := by decide +kernel

private theorem checkTip4B17_m_ok (m : Nat) (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (eR : Nat) (heR : eR ≤ 2) :
    let t3 := match ocLookupTgt 1 3 m with | some v => v | none => 0
    checkTip4Cmp 1 (13 - m - 2 * eR) (32 - m) (-10444 + t3 - 4048 * (eR : Int) + 180) = true := by
  interval_cases m <;> interval_cases eR <;> decide +kernel

private def tip4B17Ge10List : List (Nat × Nat × Int) := [
  (1, 0, -12000), (2, 0, -18500), (3, 0, -26000),
  (4, 0, -33000), (5, 0, -35000), (6, 0, -36000), (6, 1, -36000)
]

private theorem checkTip4B17Ge10List_ok :
    tip4B17Ge10List.all (fun (m, Δ, t3) => checkTip4Cmp 0 (17 - (m + Δ)) (22 - (m + Δ)) (t3 - 1600)) = true := by
  decide +kernel

private def tip4G0T3 : Nat → Int
  | 1 => -12000 | 2 => -18500 | 3 => -26000 | 4 => -33000 | 5 => -35000 | _ => -36000

private theorem checkTip4B17_ge10_ok (m : Nat) (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (Δ : Nat) (hΔ : m = 6 ∨ Δ = 0)
    (hΔ1 : Δ ≤ 1) :
    checkTip4Cmp 0 (17 - (m + Δ)) (22 - (m + Δ)) (tip4G0T3 m - 1600) = true := by
  have hall := List.all_eq_true.mp checkTip4B17Ge10List_ok
  simp only [tip4B17Ge10List, List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hΔ with rfl | rfl
  · interval_cases Δ
    · exact hall (6, 0, -36000) (by simp)
    · exact hall (6, 1, -36000) (by simp)
  · interval_cases m
    · exact hall (1, 0, -12000) (by simp)
    · exact hall (2, 0, -18500) (by simp)
    · exact hall (3, 0, -26000) (by simp)
    · exact hall (4, 0, -33000) (by simp)
    · exact hall (5, 0, -35000) (by simp)
    · exact hall (6, 0, -36000) (by simp)

/-! ## Section 2: Basic Constants, Fast Trig Bounds & Row Soundness -/

private lemma t4_ocK_pos : (0 : ℝ) < (ocK : ℝ) := by norm_num [ocK]

private lemma t4_M0_nonneg : 0 ≤ M0 := by
  have hu := upperRadius_pos; have hq := upperRadius_lt_quarter
  unfold M0 Q0; linarith [show (1 : ℝ) ≤ 1 / upperRadius by rw [one_le_div hu]; linarith]

private lemma t4_consts_sound :
    Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK ∧
    (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius ∧
    2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK ∧
    (ocM2LoK : ℝ) / ocK ≤ M0 ^ 2 ∧
    (ocA0LoK : ℝ) / ocK ≤ A0 ∧
    (3141592 : ℝ) / ocK ≤ Real.pi := by
  have hk := checkOcKConsts_ok
  unfold checkOcKConsts at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hK : (0 : ℝ) < (ocK : ℝ) := t4_ocK_pos
  have hα_hi : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK :=
    alpha30Iv_contains.2.trans ((div_le_div_iff₀ hS hK).mpr (by exact_mod_cast hk.1.1.1.1.2))
  have hα_lo : (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius :=
    ((div_le_div_iff₀ hK hS).mpr (by exact_mod_cast hk.1.1.1.1.1.2)).trans alpha30Iv_contains.1
  have hβ_hi : 2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK :=
    beta30Iv_contains.2.trans ((div_le_div_iff₀ hS hK).mpr (by exact_mod_cast hk.1.1.1.2))
  have hm_lo : (ocMLoK : ℝ) / ocK ≤ M0 :=
    ((div_le_div_iff₀ hK hS).mpr (by exact_mod_cast hk.1.1.1.1.1.1.1.2)).trans m30Iv_contains.1
  have hm2_lo : (ocM2LoK : ℝ) / ocK ≤ M0 ^ 2 := by
    have h1 : (ocM2LoK : ℝ) / ocK ≤ ((ocMLoK : ℝ) / ocK) ^ 2 := by
      have hc : (ocM2LoK : ℝ) * (ocK : ℝ) ≤ (ocMLoK : ℝ) * (ocMLoK : ℝ) := by
        exact_mod_cast hk.1.1.1.1.1.1.2
      rw [div_pow, div_le_div_iff₀ hK (sq_pos_of_pos hK)]
      nlinarith
    have h0 : 0 ≤ (ocMLoK : ℝ) / ocK := by norm_num [ocMLoK, ocK]
    exact h1.trans (sq_le_sq' (by linarith) hm_lo)
  have ha0_lo : (ocA0LoK : ℝ) / ocK ≤ A0 :=
    ((div_le_div_iff₀ hK hS).mpr (by exact_mod_cast hk.1.1.2)).trans a0Iv_contains.1
  have hpi_lo : (3141592 : ℝ) / ocK ≤ Real.pi := by
    have hpi : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
    have hc : (3141592 : ℝ) * (S : ℝ) ≤ (piLo : ℝ) * (ocK : ℝ) := by exact_mod_cast hk.2
    exact ((div_le_div_iff₀ hK hS).mpr hc).trans hpi
  exact ⟨hα_hi, hα_lo, hβ_hi, hm2_lo, ha0_lo, hpi_lo⟩

private lemma t4_sin_ge_sub_cube_div_six {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have hcos : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Continuous.continuousOn (by fun_prop))
        ((by fun_prop : Differentiable ℝ (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2))).differentiableOn) ?_
      intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2)) (-Real.sin y + y) y := by
        have h1 := Real.hasDerivAt_cos y
        have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
          have := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
          convert this using 1; ring
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      have hsy := Real.sin_le (le_of_lt hy)
      linarith
    have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    simp only [Real.cos_zero] at h0; norm_num at h0; linarith
  have hmono : MonotoneOn (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Continuous.continuousOn (by fun_prop))
      ((by fun_prop : Differentiable ℝ (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6))).differentiableOn) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6)) (Real.cos y - (1 - y ^ 2 / 2)) y := by
      have h1 := Real.hasDerivAt_sin y
      have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - y ^ 2 / 2) y := by
        have hpow : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
          have := (hasDerivAt_pow 3 y).div_const 6
          exact this.congr_deriv (by norm_num; ring)
        exact ((hasDerivAt_id y).sub hpow).congr_deriv (by ring)
      exact h1.sub h2
    rw [hd.deriv]
    linarith [hcos y (le_of_lt hy)]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [Real.sin_zero] at h0; norm_num at h0; linarith

private lemma t4_cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hmono : MonotoneOn (fun y : ℝ => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Continuous.continuousOn (by fun_prop))
      ((by fun_prop : Differentiable ℝ (fun y : ℝ => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)).differentiableOn) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun z : ℝ => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
        (Real.sin y - (y - y ^ 3 / 6)) y := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24) (-y + y ^ 3 / 6) y := by
        have ha := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
        have hb := (hasDerivAt_pow 4 y).div_const 24
        convert ha.add hb using 1; norm_num; ring
      convert h1.sub (Real.hasDerivAt_cos y) using 1; ring
    rw [hd.deriv]
    linarith [t4_sin_ge_sub_cube_div_six (le_of_lt hy)]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [Real.cos_zero] at h0; norm_num at h0; linarith

private lemma t4_cos1_le : Real.cos 1 ≤ 13 / 24 := by
  have h := t4_cos_le_quartic (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h; exact h

private lemma t4_cos2_le : Real.cos 2 ≤ -119 / 288 := by
  have h1 : Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by
    have h := Real.cos_two_mul 1; rwa [mul_one] at h
  have hc0 : 0 ≤ Real.cos 1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  nlinarith [t4_cos1_le]

private lemma t4_cos2_lt_neg_third : Real.cos 2 < -1 / 3 := by
  linarith [t4_cos2_le]

private lemma t4_capUpper_ge {ck m : Nat} {d : ℝ}
    (hdom : (ck = 0 ∨ ck = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (ck = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (ck = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9))
    (hck : ck = 0 ∨ ck = 1 ∨ ck = 2 ∨ ck = 3) :
    d ≤ (ocCapUpperK ck m : ℝ) / ocK := by
  have hC := t4_consts_sound
  have hK : (0 : ℝ) < (ocK : ℝ) := t4_ocK_pos
  unfold ocCapUpperK
  rcases hck with rfl | rfl | rfl | rfl
  · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact (hdom.1 (Or.inl rfl)).trans hC.2.2.1
  · simp only [show (1 == 0 || 1 == 1) = true by rfl, ↓reduceIte]
    exact (hdom.1 (Or.inr rfl)).trans hC.2.2.1
  · simp only [show (2 == 0 || 2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [Int.cast_min, ← min_div_div_right hK.le]
    have h1 : 2 * (m : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
      have := mul_le_mul_of_nonneg_left hC.1 (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
      push_cast; linarith [show 2 * (m : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
        2 * (m : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
    have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
    exact (hdom.2.1 rfl).1.trans (min_le_min h1 h2)
  · simp only [show (3 == 0 || 3 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [Int.cast_min, ← min_div_div_right hK.le]
    have h1 : 2 * (m : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
      have := mul_le_mul_of_nonneg_left hC.1 (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
      push_cast; linarith [show 2 * (m : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
        2 * (m : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
    have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
    exact (hdom.2.2 rfl).1.trans (min_le_min h1 h2)

private theorem t4_row_sound {gid ck m : Nat} {tgtMilli : Int}
    {steps : List (Int × Int × Int × Int)}
    (hck : ck = 0 ∨ ck = 1 ∨ ck = 2 ∨ ck = 3)
    (hm1 : ck = 2 ∨ ck = 3 → 1 ≤ m)
    (hrow : checkPartK (ocEvalBinK (ocGroupLHiK gid) ck m (tgtMilli * 1000)) 0 (ocCapUpperK ck m) steps = true)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (ck = 0 ∨ ck = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (ck = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (ck = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn ck m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  have hhi := t4_capUpper_ge hdom hck
  have hres := checkPartK_sound
    (P := fun x => x = d → ((tgtMilli * 1000 : Int) : ℝ) / ocK <
      ocCapFn ck m x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
    (fun a b wR wX wF hev x hax hxb hxd => by
      subst hxd
      exact ocEvalBinK_sound hck hm1 hev hax hxb
        ⟨fun h2 => ⟨(hdom.2.1 h2).1.trans (min_le_left _ _), (hdom.2.1 h2).2⟩,
         fun h3 => ⟨(hdom.2.2 h3).1.trans (min_le_left _ _), (hdom.2.2 h3).2⟩⟩)
    steps 0 (ocCapUpperK ck m) hrow d (by simpa using hd0) hhi rfl
  have hEq : ((tgtMilli * 1000 : Int) : ℝ) / (ocK : ℝ) = (tgtMilli : ℝ) / 1000 := by
    push_cast; unfold ocK; norm_num; ring
  rwa [hEq] at hres

private theorem t4_ocCapLower_of_group {gid ck m : Nat} {tgtMilli : Int}
    (hgid : gid = 0 ∨ gid = 1)
    (hck : ck = 0 ∨ ck = 1 ∨ ck = 2 ∨ ck = 3)
    (hm1 : ck = 2 ∨ ck = 3 → 1 ≤ m)
    (hLook : ocLookupTgt gid ck m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (ck = 0 ∨ ck = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (ck = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (ck = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn ck m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  have hpart_ok : checkOcGroupPart gid = true := by
    rcases hgid with rfl | rfl
    · exact checkOcPartG0_ok
    · exact checkOcPartG1_ok
  unfold ocLookupTgt at hLook
  cases hfind : (ocGroupRows gid).find? (fun r => r.1 == ck && r.2.1 == m) with
  | none => simp [hfind] at hLook
  | some row =>
    rw [hfind] at hLook; simp only [Option.some.injEq] at hLook
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases row with ⟨ck', m', tM', steps⟩
    dsimp only at hpred hLook
    rcases hpred with ⟨rfl, rfl⟩; subst hLook
    unfold checkOcGroupPart at hpart_ok
    have hrow_ok := (List.all_eq_true.mp hpart_ok) (ck', m', tM', steps) hmem
    exact t4_row_sound hck hm1 hrow_ok hd0 hdom

private theorem t4_extraRow_sound {gid ck m : Nat} {tgtMilli : Int}
    {rows : List (Nat × Nat × Int × List (Int × Int × Int × Int))}
    (hrows_ok : checkTip4Rows gid rows = true)
    (hmem : ∃ steps, (ck, m, tgtMilli, steps) ∈ rows)
    (hck : ck = 0 ∨ ck = 1 ∨ ck = 2 ∨ ck = 3)
    (hm1 : ck = 2 ∨ ck = 3 → 1 ≤ m)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (ck = 0 ∨ ck = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (ck = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (ck = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn ck m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  obtain ⟨steps, hmem⟩ := hmem
  unfold checkTip4Rows at hrows_ok
  exact t4_row_sound hck hm1 ((List.all_eq_true.mp hrows_ok) _ hmem) hd0 hdom

private theorem t4_g1_2_4_bound {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : d ≤ min (2 * (4 : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ 4 d ≤ 4) :
    (-10444 : ℝ) / 1000 < twoEdgePsi 4 d - ((ocGroupLHiK 1 : ℝ) / ocK) * d := by
  have hok := checkTip4G1Rows_ok
  simp only [checkTip4Rows, tip4G1Rows, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hok
  have h := t4_row_sound (gid := 1) (ck := 2) (m := 4) (tgtMilli := -10444)
    (Or.inr (Or.inr (Or.inl rfl))) (fun _ => by decide) hok.1 hd0
    ⟨by intro hc; rcases hc with hc | hc <;> omega, fun _ => hdom, by intro hc; omega⟩
  simpa [ocCapFn] using h

private theorem t4_g1_0_2_bound {d : ℝ} (hd0 : 0 ≤ d) (hdom : d ≤ 2 * Real.arcsin (1 / M0)) :
    (-4048 : ℝ) / 1000 < earCapFn 0 d - ((ocGroupLHiK 1 : ℝ) / ocK) * d := by
  have hok := checkTip4G1Rows_ok
  simp only [checkTip4Rows, tip4G1Rows, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hok
  have h := t4_row_sound (gid := 1) (ck := 0) (m := 2) (tgtMilli := -4048)
    (Or.inl rfl) (by intro hc; rcases hc with hc | hc <;> omega) hok.2 hd0
    ⟨fun _ => hdom, by intro hc; omega, by intro hc; omega⟩
  simpa [ocCapFn] using h

private theorem t4_g0_3_bound {m : Nat} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tip4G0T3 m : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 0 : ℝ) / ocK) * d := by
  have hok := checkTip4G0Rows_ok
  simp only [checkTip4Rows, tip4G0Rows, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hok
  rcases hok with ⟨h1, h2, h3, h4, h5, h6⟩
  interval_cases m
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 1) (tgtMilli := -12000)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h1 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 2) (tgtMilli := -18500)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h2 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 3) (tgtMilli := -26000)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h3 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 4) (tgtMilli := -33000)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h4 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 5) (tgtMilli := -35000)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h5 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩
  · simpa [ocCapFn, tip4G0T3] using t4_row_sound (gid := 0) (ck := 3) (m := 6) (tgtMilli := -36000)
      (Or.inr (Or.inr (Or.inr rfl))) (fun _ => by decide) h6 hd0
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => hdom⟩

private theorem t4_cmp_sound {lIv cOrdIv : FixedIv} {nOrd fRem : Nat} {sumM : Int} {L cOrd : ℝ}
    (hLC : lIv.Contains L) (hcC : cOrdIv.Contains cOrd)
    (hok : checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem sumM = true) :
    (fRem : ℝ) * A0 < (nOrd : ℝ) * cOrd + L * (2 * Real.pi) + (sumM : ℝ) / 1000 := by
  unfold checkOcBudgetCmp at hok; simp only [decide_eq_true_eq] at hok
  have htotC : (FixedIv.add
      (FixedIv.add (FixedIv.scaleInt (nOrd : Int) cOrdIv) (FixedIv.mul lIv FixedIv.twoPi))
      (FixedIv.ofFrac sumM 1000)).Contains
      ((nOrd : ℝ) * cOrd + L * (2 * Real.pi) + (sumM : ℝ) / 1000) := by
    refine FixedIv.add_contains (FixedIv.add_contains ?_ (FixedIv.mul_contains hLC FixedIv.twoPi_contains))
      (FixedIv.ofFrac_contains (by decide))
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (nOrd : Int) hcC
  have hfRemC : (FixedIv.scaleInt (fRem : Int) a0Iv).Contains ((fRem : ℝ) * A0) := by
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (fRem : Int) a0Iv_contains
  have hlt := div_lt_div_of_pos_right (Int.cast_lt (R := ℝ).mpr hok) S_pos_real
  linarith only [hfRemC.2, hlt, htotC.1]

private lemma t4_line_extract_aux (gid : Nat) {nOrd fRem : Nat} {sumM : Int}
    (opt : Option (FixedIv × FixedIv))
    (hl : checkTip4LineOkAux gid opt = true)
    (hc : checkTip4CmpAux opt nOrd fRem sumM = true) :
    ∃ lIv cOrdIv, opt = some (lIv, cOrdIv) ∧
      lIv.hi * ocK ≤ ocGroupLHiK gid * S ∧ cOrdIv.hi ≤ a0Iv.lo ∧
      checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem sumM = true := by
  cases opt with
  | none => cases hl
  | some p =>
    rcases p with ⟨lIv, cOrdIv⟩
    dsimp only [checkTip4LineOkAux, checkTip4CmpAux] at hl hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨lIv, cOrdIv, rfl, hl.1, hl.2, hc⟩

private lemma t4_ocGroupLineIv_eq (gid : Nat) :
    ocGroupLineIv gid = DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocOrdLineIv
      (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).1
      (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).2.1
      (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).2.2 := by
  unfold ocGroupLineIv
  cases DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid; rfl

private theorem t4_ordLine_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {gid nOrd fRem : Nat} {sumM : Int}
    (hgid : gid = 0 ∨ gid = 1)
    (hok : checkTip4Cmp gid nOrd fRem sumM = true) :
    ∃ (L cOrd : ℝ),
      L ≤ (ocGroupLHiK gid : ℝ) / ocK ∧
      cOrd ≤ A0 ∧
      (fRem : ℝ) * A0 < (nOrd : ℝ) * cOrd + L * (2 * Real.pi) + (sumM : ℝ) / 1000 ∧
      ∀ j : Fin D.B,
        let tau : ℝ := if gid = 0 then 0 else 1
        L * scaledPolarGap D j + cOrd ≤
          (scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
            tau * A0 := by
  have hlok : checkTip4LineOk gid = true := by
    rcases hgid with rfl | rfl
    · exact checkTip4LineG0_ok
    · exact checkTip4LineG1_ok
  obtain ⟨lIv, cOrdIv, hline, hlHi, hcLe, hcmp_ok⟩ :=
    t4_line_extract_aux gid (ocGroupLineIv gid) hlok hok
  rw [t4_ocGroupLineIv_eq gid] at hline
  have htm : (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).1 = 0 ∨
      (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).1 = 1 ∨
      (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams gid).1 = 2 := by
    rcases hgid with rfl | rfl <;> simp [DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams]
  obtain ⟨L, cOrd, hLC, hcC, _, hO⟩ := ocOrdLineIv_sound D hT htm hline
  have hL_hi : L ≤ (ocGroupLHiK gid : ℝ) / ocK :=
    hLC.2.trans ((div_le_div_iff₀ S_pos_real t4_ocK_pos).mpr (by exact_mod_cast hlHi))
  have hc_hi : cOrd ≤ A0 :=
    hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcLe) S_pos_real.le).trans a0Iv_contains.1)
  refine ⟨L, cOrd, hL_hi, hc_hi, t4_cmp_sound hLC hcC hcmp_ok, fun j => ?_⟩
  have hj := hO j
  rcases hgid with rfl | rfl
  · simp only [DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams, ↓reduceIte, zero_mul, sub_zero, add_zero] at hj ⊢
    exact hj
  · simp only [DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupParams, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, one_mul] at hj ⊢
    exact hj

/-! ## Section 3: Analytic Two-Edge & Three-Edge Chain Bounds -/

private lemma t4_ownerStep_eq_boundaryShift (D : RadialStrictVoronoiCover 30 radius)
    (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
  induction t with
  | zero => simp [ownerStep, boundaryShift_zero]
  | succ m ih =>
    have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
      (Function.iterate_succ_apply' D.boundary.next m x).symm
    rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]

private lemma t4_ownerStep_add (D : RadialStrictVoronoiCover 30 radius)
    (r s : ℕ) (x : Fin D.B) : ownerStep D s (ownerStep D r x) = ownerStep D (r + s) x := by
  rw [t4_ownerStep_eq_boundaryShift, t4_ownerStep_eq_boundaryShift, t4_ownerStep_eq_boundaryShift,
    boundaryShift_add]

private lemma t4_ownerStep_val (D : RadialStrictVoronoiCover 30 radius)
    (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B := by
  rw [t4_ownerStep_eq_boundaryShift]; rfl

private lemma t4_ownerStep_eq_iff (D : RadialStrictVoronoiCover 30 radius)
    (x : Fin D.B) {r s : ℕ} (hr : r < D.B) (hs : s < D.B)
    (h : ownerStep D r x = ownerStep D s x) : r = s := by
  rw [t4_ownerStep_eq_boundaryShift, t4_ownerStep_eq_boundaryShift] at h
  exact (boundaryShift_eq_iff D x hr hs).mp h

private lemma t4_boundary_next_ne_self (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    D.boundary.next k ≠ k := fun h => by
  have hB := seven_le_boundary D
  have h1 : ownerStep D 1 k = ownerStep D 0 k := by simpa [ownerStep] using h
  have := t4_ownerStep_eq_iff D k (by omega) (by omega) h1
  omega

private lemma t4_boundary_next2_ne_self (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    D.boundary.next (D.boundary.next k) ≠ k := fun h => by
  have hB := seven_le_boundary D
  have h1 : ownerStep D 2 k = ownerStep D 0 k := by simpa [ownerStep] using h
  have := t4_ownerStep_eq_iff D k (by omega) (by omega) h1
  omega

private lemma t4_triangle_le (a b : Point) : length (vadd a b) ≤ length a + length b := by
  have hsq : length (vadd a b) ^ 2 ≤ (length a + length b) ^ 2 := by
    rw [length_sq, add_sq, length_sq, length_sq]
    have hcs : dot a b ^ 2 ≤ sqNorm a * sqNorm b := by
      have hid : sqNorm a * sqNorm b - dot a b ^ 2 = (a.1 * b.2 - a.2 * b.1) ^ 2 := by
        dsimp [sqNorm, dot]; ring
      nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
    have hdot : dot a b ≤ length a * length b := by
      have hp : 0 ≤ length a * length b := mul_nonneg (length_nonneg a) (length_nonneg b)
      have h2 : (length a * length b) ^ 2 = sqNorm a * sqNorm b := by
        rw [mul_pow, length_sq, length_sq]
      nlinarith
    have hexp : sqNorm (vadd a b) = sqNorm a + sqNorm b + 2 * dot a b := by
      dsimp [sqNorm, dot, vadd]; ring
    linarith
  nlinarith [length_nonneg (vadd a b), length_nonneg a, length_nonneg b]

private lemma t4_radialRho_zero : radialRho upperRadius 0 = M0 := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_Q upperRadius_pos 0]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
    Real.sqrt_one, M0, Q0]

private lemma t4_threeEdgeP_le_prod (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) :
    threeEdgeP m (chainPolarSpan D m a) ≤
      scaledNormRadius D (D.boundary.owner a) *
      scaledNormRadius D (D.boundary.owner (ownerStep D m a)) := by
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have h1 := scaledFootprintHalfAngle_mem D hT.1 a
  have h2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)
  rw [alphaMax_Q0_eq] at h1 h2
  rw [scaledNormRadius_eq_radialRho D hT.1 a, scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)]
  unfold threeEdgeP; split_ifs with ht
  · have hM1 := lemma_B1_radial_band D hT.1 a
    have hM2 := lemma_B1_radial_band D hT.1 (ownerStep D m a)
    rw [scaledNormRadius_eq_radialRho D hT.1 a] at hM1
    rw [scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)] at hM2
    nlinarith only [hM1.1, hM2.1, t4_M0_nonneg]
  · push Not at ht
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h := open_chain_radial_product_ge (t0 := 2 * threeEdgeT m (chainPolarSpan D m a))
      upperRadius_pos hu27 h1.1 h1.2 h2.1 h2.2
      (by linarith only [ht])
      (by unfold threeEdgeT; linarith only [hub])
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

private lemma t4_twoEdgeFbar2_anti : AntitoneOn twoEdgeFbar2 (Set.Icc 0 4) := by
  intro x hx y hy hxy
  unfold twoEdgeFbar2
  by_cases hx8 : x ^ 2 ≤ 8
  · rw [ite_eq_left hx8]
    by_cases hy8 : y ^ 2 ≤ 8
    · rw [ite_eq_left hy8]
    · rw [ite_eq_right hy8]
      have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ 8 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
        nlinarith [sq_nonneg (y ^ 2 - 8)]
      nlinarith [Real.sqrt_nonneg (16 - y ^ 2), hy.1]
  · have hy8 : ¬ y ^ 2 ≤ 8 := fun h => hx8 (by nlinarith [hx.1, hxy])
    rw [ite_eq_right hx8, ite_eq_right hy8]
    have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ (x * Real.sqrt (16 - x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2]),
        Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
      have hx2 : 8 < x ^ 2 := not_le.mp hx8
      have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hxy]
      nlinarith [hx2, hxy2, hy.2]
    nlinarith [mul_nonneg hx.1 (Real.sqrt_nonneg (16 - x ^ 2)),
      mul_nonneg hy.1 (Real.sqrt_nonneg (16 - y ^ 2))]

private lemma t4_twoEdge_area_zero_tax (p0 p1 p2 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) :
    let x := length (vsub p2 p0)
    x ≤ 4 ∧ (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 ≤ twoEdgeFbar2 x := by
  intro x
  set w1 : Point := vsub p1 p2; set w2 : Point := vsub p0 p1
  have hw1 : length w1 = length (vsub p2 p1) := by dsimp [w1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2 : length w2 = length (vsub p1 p0) := by dsimp [w2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_eq : length (vadd w1 w2) = x := by dsimp [w1, w2, x]; unfold length; congr 1; dsimp [sqNorm, vadd, vsub]; ring
  have hx4 : x ≤ 4 := by rw [← hx_eq]; linarith [t4_triangle_le w1 w2, hw1, hw2]
  have hcr : cross w1 w2 = cross p0 p2 - cross p0 p1 - cross p1 p2 := by dsimp [w1, w2, cross, vsub]; ring
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 →
      cross w1 w2 / 2 ≤ 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 := by
    intro u hu0 hu1
    have hsq1 : sqNorm w1 ≤ 4 := by rw [← length_sq, hw1]; nlinarith [length_nonneg (vsub p2 p1)]
    have hsq2 : sqNorm w2 ≤ 4 := by rw [← length_sq, hw2]; nlinarith [length_nonneg (vsub p1 p0)]
    have hsqx : sqNorm (vadd w1 w2) = x ^ 2 := by rw [← hx_eq, length_sq]
    set A1 := (1 + u ^ 2) * w1.1 - (1 - u ^ 2) * w2.1 - 2 * u * w2.2
    set B1 := (1 + u ^ 2) * w1.2 - (1 - u ^ 2) * w2.2 + 2 * u * w2.1
    have hsos : 4 * u * (1 + u ^ 2) *
        ((sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
          ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2)) =
        (1 / 2) * (A1 ^ 2 + B1 ^ 2) := by
      dsimp only [sqNorm, cross, vadd, A1, B1]; field_simp [hu0.ne']; ring
    have hnn : 0 ≤ (sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
        ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2) :=
      nonneg_of_mul_nonneg_right (by rw [hsos]; positivity) (by positivity : 0 < 4 * u * (1 + u ^ 2))
    rw [hsqx] at hnn
    have hbd : (sqNorm w1 + sqNorm w2) / (4 * u) ≤ 2 / u := by
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith
    linarith
  refine ⟨hx4, ?_⟩
  rw [← hcr]; unfold twoEdgeFbar2
  by_cases hx8 : x ^ 2 ≤ 8
  · rw [ite_eq_left hx8]; linarith [hgen 1 (by norm_num) le_rfl]
  · rw [ite_eq_right hx8]
    by_cases hx4' : x < 4
    · have hx0 : 0 < x := by nlinarith [length_nonneg (vsub p2 p0)]
      set u : ℝ := Real.sqrt ((16 - x ^ 2) / x ^ 2)
      have hu2 : u ^ 2 = (16 - x ^ 2) / x ^ 2 := Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg x))
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hx0))
      have hu1 : u ≤ 1 := by
        have : u ^ 2 ≤ 1 := by rw [hu2, div_le_one (sq_pos_of_pos hx0)]; linarith
        nlinarith
      have h := hgen u hu0 hu1
      have hval : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = x * Real.sqrt (16 - x ^ 2) / 4 := by
        have heq : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = (x ^ 2 * u ^ 2) / (4 * u) := by
          field_simp [hu0.ne']; rw [hu2]; field_simp [hx0.ne']; ring
        rw [heq, show (x ^ 2 * u ^ 2) / (4 * u) = x * (x * u) / 4 by field_simp [hu0.ne']]
        have hxu : x * u = Real.sqrt (16 - x ^ 2) := by
          have hsq : (x * u) ^ 2 = Real.sqrt (16 - x ^ 2) ^ 2 := by
            rw [mul_pow, hu2, mul_div_cancel₀ _ (sq_pos_of_pos hx0).ne',
              Real.sq_sqrt (by nlinarith)]
          nlinarith [mul_nonneg hx0.le hu0.le, Real.sqrt_nonneg (16 - x ^ 2)]
        rw [hxu]
      rwa [hval] at h
    · have hx_eq4 : x = 4 := le_antisymm hx4 (not_lt.mp hx4')
      have h1e : length w1 = 2 := by linarith [t4_triangle_le w1 w2, hx_eq, hw1, hw2]
      have h2e : length w2 = 2 := by linarith [t4_triangle_le w1 w2, hx_eq, hw1, hw2]
      have hdot : dot w1 w2 = 4 := by
        have h : sqNorm (vadd w1 w2) = sqNorm w1 + sqNorm w2 + 2 * dot w1 w2 := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [← length_sq, ← length_sq, ← length_sq, hx_eq, hx_eq4, h1e, h2e] at h; linarith
      have hcr0 : cross w1 w2 ^ 2 = 0 := by
        have hid : cross w1 w2 ^ 2 + dot w1 w2 ^ 2 = sqNorm w1 * sqNorm w2 := by
          dsimp [cross, dot, sqNorm]; ring
        rw [hdot, ← length_sq, ← length_sq, h1e, h2e] at hid; linarith
      rw [sq_eq_zero_iff.mp hcr0, hx_eq4]; norm_num

private lemma t4_twoEdge_chain_psi_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {p : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) p)
    (hadj2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D m a)))
    (hshort : chainPolarSpan D m a ≤ Real.pi) :
    let d := chainPolarSpan D m a
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D p
    let p2 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4 ∧
    twoEdgePsi m d ≤ (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by
  intro d p0 p1 p2
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  obtain ⟨hx4, h0tax⟩ := t4_twoEdge_area_zero_tax q0 q1 q2 hl1 hl2
  rw [hcr_div, hcr_div, hcr_div] at h0tax
  set x := length (vsub q2 q0)
  have hx_sq : x ^ 2 = sqDist p0 p2 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr02 : cross p0 p2 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    dsimp only [p0, p2, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p2 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hsq : sqDist p0 p2 = length p0 ^ 2 + length p2 ^ 2 - 2 * dot p0 p2 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p2 = length p0 * length p2 * Real.cos d from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := t4_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le hshort
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le h1mc_nn, sq_nonneg (s1 - s2)]
  have hz_le4 : threeEdgeZ m d ≤ 4 := by
    nlinarith only [h4z_le_x2, hx4, length_nonneg (vsub q2 q0)]
  have hd_le2 : d ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hcos_le : Real.cos d ≤ Real.cos 2 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨hd_pos.le, hshort⟩ hgt.le
    have hM2_le : (ocM2LoK : ℝ) / ocK ≤ threeEdgeP m d := by
      have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
      have hP_ge : M0 ^ 2 ≤ threeEdgeP m d := by
        unfold threeEdgeP; split_ifs with ht
        · exact le_rfl
        · push Not at ht
          have hT_le : threeEdgeT m d ≤ Real.arcsin upperRadius := by
            unfold threeEdgeT
            have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
            rw [← hm_sub] at hd_leM; linarith only [hd_leM]
          have hr := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, hT_le⟩ ht.le
          rw [t4_radialRho_zero] at hr; nlinarith only [hr, t4_M0_nonneg]
      exact t4_consts_sound.2.2.2.1.trans hP_ge
    have hM2_gt : (12 : ℝ) < (ocM2LoK : ℝ) / ocK := by norm_num [ocM2LoK, ocK]
    unfold threeEdgeZ at hz_le4; nlinarith only [hz_le4, hM2_le, hM2_gt, hcos_le, t4_cos2_lt_neg_third]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ
    have hP_nn : 0 ≤ threeEdgeP m d := by unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q2 q0)]
  have hf2_le := t4_twoEdgeFbar2_anti ⟨by positivity, h2sz_le_x.trans hx4⟩ ⟨length_nonneg _, hx4⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p2 / (2 * upperRadius ^ 2) := by
    rw [hcr02]; linarith [mul_le_mul_of_nonneg_right hP_le hsin_nn]
  have hcr_re : (cross p0 p2 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 - cross p1 p2 / upperRadius ^ 2) / 2 =
      cross p0 p2 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by ring
  rw [hcr_re] at h0tax
  unfold twoEdgePsi
  exact ⟨hd_pos.le, le_min hd_leM hd_le2, hz_le4, by linarith⟩

private lemma t4_threeEdgeFbar3_anti : AntitoneOn threeEdgeFbar3 (Set.Icc 0 6) := by
  have hfac : ∀ t : ℝ, (t + 2) ^ 3 * (6 - t) = 432 - (t - 4) ^ 2 * (t ^ 2 + 8 * t + 24) := fun t => by ring
  intro x hx y hy hxy
  unfold threeEdgeFbar3 DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3
  by_cases hx4 : x ≤ 4
  · rw [ite_eq_left hx4]
    by_cases hy4 : y ≤ 4
    · rw [ite_eq_left hy4]
    · rw [ite_eq_right hy4]
      have hsq : (y + 2) ^ 3 * (6 - y) ≤ 432 := by
        rw [hfac y]; nlinarith [sq_nonneg (y - 4), hy.1]
      have hr : Real.sqrt ((y + 2) ^ 3 * (6 - y)) ≤ 12 * Real.sqrt 3 := by
        have := Real.sqrt_le_sqrt hsq
        rwa [show (432 : ℝ) = (12 * Real.sqrt 3) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
          Real.sqrt_sq (by positivity)] at this
      linarith
  · have hy4 : ¬ y ≤ 4 := fun h => hx4 (hxy.trans h)
    rw [ite_eq_right hx4, ite_eq_right hy4]
    have hxgt : 4 < x := not_le.mp hx4
    have hpoly : (y + 2) ^ 3 * (6 - y) ≤ (x + 2) ^ 3 * (6 - x) := by
      rw [hfac y, hfac x]
      have h1 : (x - 4) ^ 2 ≤ (y - 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h2 : x ^ 2 + 8 * x + 24 ≤ y ^ 2 + 8 * y + 24 := by nlinarith
      have h3 : (x - 4) ^ 2 * (x ^ 2 + 8 * x + 24) ≤ (y - 4) ^ 2 * (y ^ 2 + 8 * y + 24) :=
        mul_le_mul h1 h2 (by nlinarith) (sq_nonneg _)
      linarith
    linarith [Real.sqrt_le_sqrt hpoly]

private lemma t4_threeEdge_chain_dCap_lt_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    chainPolarSpan D m a < 2 := by
  have hu := upperRadius_pos
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hα_lt : Real.arcsin upperRadius < 22 / 100 :=
    t4_consts_sound.1.trans_lt (by norm_num [ocAlphaHiK, ocK])
  set d := chainPolarSpan D m a
  have hd_le : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  have hd_lt4 : d < 4 := by
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    nlinarith [Real.arcsin_nonneg.mpr hu.le]
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
  have hx_lt6 : length (vsub p3 p0) / upperRadius < 6 := by
    have htri : length (vsub p3 p0) ≤ length (vsub p1 p0) + length (vsub p2 p1) + length (vsub p3 p2) := by
      have heq : vsub p3 p0 = vadd (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2) := by
        ext <;> dsimp [vsub, vadd] <;> ring
      rw [heq]; linarith [t4_triangle_le (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2),
        t4_triangle_le (vsub p1 p0) (vsub p2 p1)]
    rw [div_lt_iff₀ hu]
    linarith [scaled_voronoiAdjacent_length_lt D hT.1 hadj1,
      scaled_voronoiAdjacent_length_lt D hT.1 hadj2,
      scaled_voronoiAdjacent_length_lt D hT.1 hadj3]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  by_contra hge; push Not at hge
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by
    linarith [t4_consts_sound.2.2.2.2.2, (by norm_num [ocK] : (314 / 100 : ℝ) < (3141592 : ℝ) / ocK)]
  let ang : ℝ := min d (2 * Real.pi - d)
  have hang_ge2 : 2 ≤ ang := le_min hge (by linarith)
  have hang_le_pi : ang ≤ Real.pi := by
    by_cases h : d ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h1mc_gt : (407 / 288 : ℝ) ≤ 1 - Real.cos ang := by
    have hcos_le : Real.cos ang ≤ Real.cos 2 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, hang_le_pi⟩ hang_ge2
    linarith [t4_cos2_le]
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hr1 : M0 < r1 := (lemma_B1_radial_band D hT.1 a).1
  have hr2 : M0 < r2 := (lemma_B1_radial_band D hT.1 (ownerStep D m a)).1
  have hsq : length (vsub p3 p0) ^ 2 / upperRadius ^ 2 =
      (r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos ang) := by
    have h1 : length (vsub p3 p0) ^ 2 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by
      rw [length_sq, length_sq, length_sq]; dsimp [sqNorm, vsub, dot]; ring
    have hcos_eq : Real.cos ang = Real.cos d := by
      dsimp only [ang]
      by_cases h : d ≤ 2 * Real.pi - d
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h), Real.cos_two_pi_sub]
    rw [h1, hid.2.2.1, ← hcos_eq]; dsimp [r1, r2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hlt36 : length (vsub p3 p0) ^ 2 / upperRadius ^ 2 < 36 := by
    have h0 : 0 ≤ length (vsub p3 p0) / upperRadius := div_nonneg (length_nonneg _) hu.le
    rw [show length (vsub p3 p0) ^ 2 / upperRadius ^ 2 = (length (vsub p3 p0) / upperRadius) ^ 2 by ring]
    nlinarith only [h0, hx_lt6]
  have hrP : M0 ^ 2 < r1 * r2 := by nlinarith only [hr1, hr2, hM0_gt]
  have hprod : 2 * M0 ^ 2 * (407 / 288 : ℝ) < 2 * r1 * r2 * (1 - Real.cos ang) := by
    nlinarith only [hrP, h1mc_gt, hM0_gt]
  have hnum : (36 : ℝ) < 2 * M0 ^ 2 * (407 / 288 : ℝ) := by nlinarith only [hM0_gt]
  nlinarith only [hsq, hlt36, hprod, hnum, sq_nonneg (r1 - r2)]

private lemma t4_edgeFaceTax_eq {l : ℝ} (hl0 : 0 ≤ l) :
    edgeFaceTax l = A0 - (l / 2 + l * Real.sqrt (4 - l ^ 2) / 4) := by
  unfold edgeFaceTax
  rw [capFn_eq, Real.sqrt_sq hl0, show 4 * l ^ 2 - (l ^ 2) ^ 2 = l ^ 2 * (4 - l ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]

private lemma t4_edgeFaceTax_le_A0 {l : ℝ} (hl0 : 0 ≤ l) (_hl2 : l ≤ 2) :
    edgeFaceTax l ≤ A0 := by
  rw [t4_edgeFaceTax_eq hl0]
  linarith [mul_nonneg hl0 (Real.sqrt_nonneg (4 - l ^ 2))]

private lemma t4_edgeFaceTax_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    0 ≤ edgeFaceTax l := by
  rw [t4_edgeFaceTax_eq hl0]
  set s := l / 2; set c := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hval : l / 2 + l * Real.sqrt (4 - l ^ 2) / 4 = s + s * c := by
    have hr : Real.sqrt (4 - l ^ 2) = 2 * c := by
      dsimp only [c]
      rw [show 4 - l ^ 2 = 4 * (1 - s ^ 2) by dsimp [s]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hr]; dsimp [s]; ring
  have hmax : s + s * c ≤ 3 * Real.sqrt 3 / 4 := by
    have hsq : (s + s * c) ^ 2 ≤ (3 * Real.sqrt 3 / 4) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h1 : s ^ 2 * (1 + c) ^ 2 = (1 - c) * (1 + c) ^ 3 := by
        have : s ^ 2 = (1 - c) * (1 + c) := by linarith
        rw [this]; ring
      have h2 : (1 - c) * (1 + c) ^ 3 = 27 / 16 - (c - 1 / 2) ^ 2 * (c ^ 2 + 3 * c + 11 / 4) := by ring
      have h3 : 0 ≤ (c - 1 / 2) ^ 2 * (c ^ 2 + 3 * c + 11 / 4) := by positivity
      calc (s + s * c) ^ 2 = s ^ 2 * (1 + c) ^ 2 := by ring
        _ = (1 - c) * (1 + c) ^ 3 := h1
        _ ≤ 27 / 16 := by linarith
        _ = (3 ^ 2 * 3) / 4 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 3, mul_nonneg hs0 hc0]
  have hA0 : A0 = 3 * Real.sqrt 3 / 4 := by
    unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; rfl
  rw [hval, hA0]; linarith [hmax]

private lemma t4_threeEdge_psi_loose (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    let d := chainPolarSpan D m a
    let m' := min m 6
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 ∧
    threeEdgeZ m' d ≤ 9 ∧
    threeEdgePsi m' d - 1600 / 1000 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
  intro d m' p0 p1 p2 p3
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt2 : d < 2 := t4_threeEdge_chain_dCap_lt_two D hT hm1 hm9 hmB hadj1 hadj2 hadj3
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  have hd_leM' : d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 := by
    refine le_min ?_ hd_lt2.le
    by_cases hm6 : m ≤ 6
    · simpa [m', min_eq_left hm6] using hd_leM
    · have hα_gt : (219 / 1000 : ℝ) < Real.arcsin upperRadius :=
        (by norm_num [ocAlphaLoK, ocK] : (219 / 1000 : ℝ) < (ocAlphaLoK : ℝ) / ocK).trans_le t4_consts_sound.2.1
      rw [show m' = 6 by omega]; norm_num; linarith only [hd_lt2, hα_gt]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  have hl3 : length (vsub q3 q2) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le
  obtain ⟨hx6, htax⟩ := three_edge_chain_area_tax_bound q0 q1 q2 q3 hl1 hl2 hl3
  rw [hcr_div, hcr_div, hcr_div, hcr_div] at htax
  have hA0_le : A0 ≤ 13 / 10 := by linarith [A0_bounds.2]
  have ht1 := t4_edgeFaceTax_le_A0 (length_nonneg (vsub q1 q0)) hl1
  have ht2 := t4_edgeFaceTax_le_A0 (length_nonneg (vsub q2 q1)) hl2
  have ht3 := t4_edgeFaceTax_le_A0 (length_nonneg (vsub q3 q2)) hl3
  set x := length (vsub q3 q0)
  have hx_sq : x ^ 2 = sqDist p0 p3 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr03 : cross p0 p3 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    dsimp only [p0, p3, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p3 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hsq : sqDist p0 p3 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p3 = length p0 * length p3 * Real.cos d from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := t4_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le h1mc_nn, sq_nonneg (s1 - s2)]
  have hz_le9 : threeEdgeZ m d ≤ 9 := by nlinarith only [h4z_le_x2, hx6, length_nonneg (vsub q3 q0)]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ; have : 0 ≤ threeEdgeP m d := by unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q3 q0)]
  have hf3_le := t4_threeEdgeFbar3_anti ⟨by positivity, h2sz_le_x.trans hx6⟩ ⟨length_nonneg _, hx6⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p3 / (2 * upperRadius ^ 2) := by
    rw [hcr03]; linarith [mul_le_mul_of_nonneg_right hP_le hsin_nn]
  have hP_eq : threeEdgeP m' d = threeEdgeP m d := by
    unfold threeEdgeP threeEdgeT
    by_cases hm6 : m ≤ 6
    · simp [m', min_eq_left hm6]
    · have hm'6 : m' = 6 := by omega
      have hα_gt : (219 / 1000 : ℝ) < Real.arcsin upperRadius :=
        (by norm_num [ocAlphaLoK, ocK] : (219 / 1000 : ℝ) < (ocAlphaLoK : ℝ) / ocK).trans_le t4_consts_sound.2.1
      have h1 : d / 2 - ((m' - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0 := by
        rw [hm'6]; norm_num; linarith only [hd_lt2, hα_gt]
      have h2 : d / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0 := by
        have : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m - 1 by omega)
        nlinarith only [hd_lt2, hα_gt, this]
      rw [ite_eq_left h1, ite_eq_left h2]
  have hz_eq : threeEdgeZ m' d = threeEdgeZ m d := by unfold threeEdgeZ; rw [hP_eq]
  have hpsi_eq : threeEdgePsi m' d = threeEdgePsi m d := by unfold threeEdgePsi; rw [hP_eq, hz_eq]
  have hcr_re : (cross p0 p3 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 -
      cross p1 p2 / upperRadius ^ 2 - cross p2 p3 / upperRadius ^ 2) / 2 =
      cross p0 p3 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
    ring
  rw [hcr_re] at htax
  refine ⟨hd_pos.le, hd_leM', hz_eq ▸ hz_le9, ?_⟩
  rw [hpsi_eq]; unfold threeEdgePsi
  have hiff : threeEdgeZ m d ≤ 4 ↔ 2 * Real.sqrt (threeEdgeZ m d) ≤ 4 := by
    constructor
    · intro h
      have : Real.sqrt (threeEdgeZ m d) ≤ 2 :=
        (Real.sqrt_le_sqrt h).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      linarith
    · intro h
      have hsr : Real.sqrt (threeEdgeZ m d) ≤ 2 := by linarith
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (threeEdgeZ m d)]) hsr
      rw [Real.sq_sqrt hz_nn] at this; linarith
  have hf3_val : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) =
      if threeEdgeZ m d ≤ 4 then 3 * Real.sqrt 3
      else DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m d)) := by
    unfold threeEdgeFbar3; simp only [← hiff]
  by_cases hz4 : threeEdgeZ m d ≤ 4
  · rw [ite_eq_left hz4] at hf3_val ⊢; rw [hf3_val] at hf3_le; linarith
  · rw [ite_eq_right hz4] at hf3_val ⊢; rw [hf3_val] at hf3_le; linarith

private lemma t4_three_edge_chain_ss_tax_bound (q0 q1 q2 q3 : Point)
    (hl1 : length (vsub q1 q0) ≤ 2) (hl2 : length (vsub q2 q1) ≤ 2) (hl3 : length (vsub q3 q2) ≤ 2) :
    (cross q0 q3 - cross q0 q1 - cross q1 q2 - cross q2 q3) / 2 - edgeFaceTax (length (vsub q2 q1)) ≤
      threeEdgeFbar3 (length (vsub q3 q0)) - 9 / 50 := by
  set l1 := length (vsub q1 q0); set l2 := length (vsub q2 q1); set l3 := length (vsub q3 q2)
  set x := length (vsub q3 q0)
  set w1 : Point := vsub q2 q3; set w2 : Point := vsub q1 q2; set w3 : Point := vsub q0 q1
  have hw1 : length w1 = l3 := by dsimp [w1, l3]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2 : length w2 = l2 := by dsimp [w2, l2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw3 : length w3 = l1 := by dsimp [w3, l1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_eq : length (vadd (vadd w1 w2) w3) = x := by
    dsimp [w1, w2, w3, x]; unfold length; congr 1; dsimp [sqNorm, vadd, vsub]; ring
  have hx6 : x ≤ 6 := by
    have h1 := t4_triangle_le (vadd w1 w2) w3
    have h2 := t4_triangle_le w1 w2
    linarith [hx_eq, hw1, hw2, hw3, hl1, hl2, hl3]
  have hcr_eq : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross q0 q3 - cross q0 q1 - cross q1 q2 - cross q2 q3 := by dsimp [w1, w2, w3, cross, vsub]; ring
  have hsos3 : ∀ {u' : ℝ}, 0 < u' → u' ^ 2 < 3 →
      (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 ≤
        (sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u') -
          ((1 - 3 * u' ^ 2) / (4 * u' * (3 - u' ^ 2))) * sqNorm (vadd (vadd w1 w2) w3) := by
    intro u' hu0 hu3
    set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2; set x3 := w3.1; set y3 := w3.2
    set A1 := 2 * (1 + u' ^ 2) * x1 - (1 - 3 * u' ^ 2) * (x2 + x3) - u' * (3 - u' ^ 2) * (y2 + y3)
    set B1 := 2 * (1 + u' ^ 2) * y1 - (1 - 3 * u' ^ 2) * (y2 + y3) + u' * (3 - u' ^ 2) * (x2 + x3)
    set A2 := (1 + u' ^ 2) * x2 + (u' ^ 2 - 1) * x3 - 2 * u' * y3
    set B2 := (1 + u' ^ 2) * y2 + (u' ^ 2 - 1) * y3 + 2 * u' * x3
    have h3u : 0 < 3 - u' ^ 2 := by linarith
    have hid : 8 * u' * (3 - u' ^ 2) * (1 + u' ^ 2) *
        ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u') -
          (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
          ((1 - 3 * u' ^ 2) / (4 * u' * (3 - u' ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) =
        A1 ^ 2 + B1 ^ 2 + (3 - u' ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
      dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
      field_simp [hu0.ne', h3u.ne']; ring
    linarith [nonneg_of_mul_nonneg_right (by rw [hid]; positivity)
      (by positivity : 0 < 8 * u' * (3 - u' ^ 2) * (1 + u' ^ 2))]
  have hmid_tax : ∀ {u' : ℝ}, 0 < u' → u' ≤ 1 / Real.sqrt 3 →
      l2 ^ 2 / (4 * u') - edgeFaceTax l2 ≤ 1 / u' - 9 / 50 := by
    intro u' hu0 hu'
    have hu7 : u' ≤ 7 / 12 := hu'.trans (by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
    have hl2_nn : 0 ≤ l2 := length_nonneg _
    have hdiff_le : (l2 ^ 2 - 4) / (4 * u') ≤ (3 / 7 : ℝ) * (l2 ^ 2 - 4) := by
      have hnum_np : l2 ^ 2 - 4 ≤ 0 := by nlinarith only [hl2_nn, hl2]
      have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u') := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonpos_left h1 hnum_np,
        show (l2 ^ 2 - 4) / (4 * u') = (l2 ^ 2 - 4) * (1 / (4 * u')) by ring,
        show (3 / 7 : ℝ) * (l2 ^ 2 - 4) = (l2 ^ 2 - 4) * (1 / (4 * (7 / 12))) by ring]
    set s := l2 / 2; set c := Real.sqrt (1 - s ^ 2)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hl2_nn]
    have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hl2]
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
    have hs_ub : s ≤ 1 - c ^ 2 / 2 := by nlinarith only [hsc, sq_nonneg (1 - s)]
    have hsc_ub : s * c ≤ c := by nlinarith only [hs1, hc0]
    have htax_eq : edgeFaceTax l2 = A0 - (s + s * c) := by
      rw [t4_edgeFaceTax_eq hl2_nn, show 4 - l2 ^ 2 = 4 * (1 - s ^ 2) by dsimp [s]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
    have hl2_eq : l2 ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
    have hquad : -(31 / 14 : ℝ) * c ^ 2 + c + 1 ≤ 69 / 62 := by nlinarith [sq_nonneg (c - 7 / 31)]
    have hA0_gt : (69 / 62 : ℝ) + 9 / 50 < A0 := by linarith [A0_bounds.1]
    have hsplit : l2 ^ 2 / (4 * u') - 1 / u' = (l2 ^ 2 - 4) / (4 * u') := by field_simp [hu0.ne']
    rw [htax_eq]; linarith
  have hgen : ∀ u' : ℝ, 0 < u' → u' ≤ 1 / Real.sqrt 3 →
      (cross q0 q3 - cross q0 q1 - cross q1 q2 - cross q2 q3) / 2 - edgeFaceTax l2 ≤
        3 / u' - ((1 - 3 * u' ^ 2) / (4 * u' * (3 - u' ^ 2))) * x ^ 2 - 9 / 50 := by
    intro u' hu0 hu'
    have hu3 : u' ^ 2 < 3 := by
      have h1 : u' ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu'
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hsos := hsos3 hu0 hu3
    rw [hcr_eq, ← length_sq, ← length_sq, ← length_sq, ← length_sq, hw1, hw2, hw3, hx_eq] at hsos
    have hl1sq : l1 ^ 2 / (4 * u') ≤ 1 / u' := by
      have h1 : l1 ^ 2 ≤ 4 := by nlinarith [length_nonneg (vsub q1 q0), hl1]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith only [h1, hu0]
    have hl3sq : l3 ^ 2 / (4 * u') ≤ 1 / u' := by
      have h3 : l3 ^ 2 ≤ 4 := by nlinarith [length_nonneg (vsub q3 q2), hl3]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith only [h3, hu0]
    have hmt := hmid_tax hu0 hu'
    have hadd : (l3 ^ 2 + l2 ^ 2 + l1 ^ 2) / (4 * u') =
        l3 ^ 2 / (4 * u') + l2 ^ 2 / (4 * u') + l1 ^ 2 / (4 * u') := by ring
    have h3u' : 1 / u' + 1 / u' + 1 / u' = 3 / u' := by ring
    linarith only [hsos, hl1sq, hl3sq, hmt, hadd, h3u']
  unfold threeEdgeFbar3
  by_cases hx4 : x ≤ 4
  · rw [ite_eq_left hx4]
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hv1 : 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 := by field_simp
    have hv2 : (1 - 3 * (1 / Real.sqrt 3) ^ 2) = 0 := by rw [div_pow, one_pow, hsq3]; norm_num
    rw [hv1, hv2, zero_div, zero_mul, sub_zero] at h; exact h
  · rw [ite_eq_right hx4]
    by_cases hx6' : x < 6
    · have hx0 : 0 < x := by linarith [not_le.mp hx4]
      set u' : ℝ := Real.sqrt ((6 - x) / (x + 2))
      have hu2 : u' ^ 2 = (6 - x) / (x + 2) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
      have hu0 : 0 < u' := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have hu1 : u' ≤ 1 / Real.sqrt 3 := by
        have h1 : u' ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
          rw [hu2, div_pow, one_pow, Real.sq_sqrt (by norm_num), div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith [not_le.mp hx4]
        have h2 : 0 ≤ 1 / Real.sqrt 3 := by positivity
        nlinarith
      have h := hgen u' hu0 hu1
      have hx2p : 0 < x + 2 := by linarith
      have h3u : 3 - u' ^ 2 = 4 * x / (x + 2) := by rw [hu2]; field_simp [hx2p.ne']; ring
      have h13u : 1 - 3 * u' ^ 2 = 4 * (x - 4) / (x + 2) := by rw [hu2]; field_simp [hx2p.ne']; ring
      have hval : 3 / u' - ((1 - 3 * u' ^ 2) / (4 * u' * (3 - u' ^ 2))) * x ^ 2 =
          (x + 2) * Real.sqrt ((x + 2) * (6 - x)) / 4 := by
        have h3u_ne : 3 - u' ^ 2 ≠ 0 := by rw [h3u]; positivity
        have heq : 3 / u' - ((1 - 3 * u' ^ 2) / (4 * u' * (3 - u' ^ 2))) * x ^ 2 =
            ((x + 2) ^ 2 * u' ^ 2) / (4 * u') := by
          rw [h3u, h13u]; field_simp [hu0.ne', hx0.ne', hx2p.ne']; rw [hu2]; field_simp [hx2p.ne']; ring
        rw [heq, show ((x + 2) ^ 2 * u' ^ 2) / (4 * u') = (x + 2) * ((x + 2) * u') / 4 by field_simp [hu0.ne']]
        have hxu : (x + 2) * u' = Real.sqrt ((x + 2) * (6 - x)) := by
          have hsq : ((x + 2) * u') ^ 2 = (x + 2) * (6 - x) := by
            rw [mul_pow, hu2, show (x + 2) ^ 2 * ((6 - x) / (x + 2)) = (x + 2) * (6 - x) by
              field_simp [hx2p.ne']]
          have hnn : 0 ≤ (x + 2) * u' := mul_nonneg hx2p.le hu0.le
          rw [← hsq, Real.sqrt_sq hnn]
        rw [hxu]
      have hcap_eq : DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3 x =
          (x + 2) * Real.sqrt ((x + 2) * (6 - x)) / 4 := by
        unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3
        congr 1
        have hsq : ((x + 2) * Real.sqrt ((x + 2) * (6 - x))) ^ 2 = (x + 2) ^ 3 * (6 - x) := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
        rw [← hsq, Real.sqrt_sq (mul_nonneg hx2p.le (Real.sqrt_nonneg _))]
      rw [hcap_eq]; rwa [hval] at h
    · have hx_eq6 : x = 6 := le_antisymm hx6 (not_lt.mp hx6')
      have hw1e : length w1 = 2 := by
        have h1 := t4_triangle_le (vadd w1 w2) w3; have h2 := t4_triangle_le w1 w2; linarith
      have hw2e : length w2 = 2 := by
        have h1 := t4_triangle_le (vadd w1 w2) w3; have h2 := t4_triangle_le w1 w2; linarith
      have hw3e : length w3 = 2 := by
        have h1 := t4_triangle_le (vadd w1 w2) w3; have h2 := t4_triangle_le w1 w2; linarith
      have hsum_dot : dot w1 w2 + dot w1 w3 + dot w2 w3 = 12 := by
        have h : sqNorm (vadd (vadd w1 w2) w3) =
            sqNorm w1 + sqNorm w2 + sqNorm w3 + 2 * (dot w1 w2 + dot w1 w3 + dot w2 w3) := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [← length_sq, ← length_sq, ← length_sq, ← length_sq, hx_eq, hx_eq6, hw1e, hw2e, hw3e] at h; linarith
      have hdot_le : ∀ a' b' : Point, length a' = 2 → length b' = 2 → dot a' b' ≤ 4 := fun a' b' ha hb => by
        have h : sqNorm a' * sqNorm b' - dot a' b' ^ 2 = (a'.1 * b'.2 - a'.2 * b'.1) ^ 2 := by
          dsimp [sqNorm, dot]; ring
        rw [← length_sq, ← length_sq, ha, hb] at h; nlinarith [sq_nonneg (a'.1 * b'.2 - a'.2 * b'.1)]
      have hd12 : dot w1 w2 = 4 := by linarith [hdot_le w1 w2 hw1e hw2e, hdot_le w1 w3 hw1e hw3e, hdot_le w2 w3 hw2e hw3e]
      have hd13 : dot w1 w3 = 4 := by linarith [hdot_le w1 w2 hw1e hw2e, hdot_le w1 w3 hw1e hw3e, hdot_le w2 w3 hw2e hw3e]
      have hd23 : dot w2 w3 = 4 := by linarith [hdot_le w1 w2 hw1e hw2e, hdot_le w1 w3 hw1e hw3e, hdot_le w2 w3 hw2e hw3e]
      have hcr0 : ∀ a' b' : Point, length a' = 2 → length b' = 2 → dot a' b' = 4 → cross a' b' = 0 :=
        fun a' b' ha hb hd => by
          have hid : cross a' b' ^ 2 + dot a' b' ^ 2 = sqNorm a' * sqNorm b' := by
            dsimp [cross, dot, sqNorm]; ring
          rw [← length_sq, ← length_sq, ha, hb, hd] at hid
          exact sq_eq_zero_iff.mp (by linarith)
      rw [← hcr_eq, hcr0 w1 w2 hw1e hw2e hd12, hcr0 w1 w3 hw1e hw3e hd13, hcr0 w2 w3 hw2e hw3e hd23, hx_eq6]
      have hl2_eq2 : l2 = 2 := by rw [← hw2, hw2e]
      have htax2 : edgeFaceTax 2 = A0 - 1 := by unfold edgeFaceTax; rw [capFn_eq]; norm_num
      rw [hl2_eq2, htax2]; unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3; norm_num; linarith [A0_bounds.1]

private lemma t4_threeEdge_psi_ss (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    let d := chainPolarSpan D m a
    let m' := min m 6
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 ∧
    threeEdgeZ m' d ≤ 9 ∧
    threeEdgePsi m' d + 9 / 50 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) := by
  intro d m' p0 p1 p2 p3
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt2 : d < 2 := t4_threeEdge_chain_dCap_lt_two D hT hm1 hm9 hmB hadj1 hadj2 hadj3
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  have hd_leM' : d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 := by
    refine le_min ?_ hd_lt2.le
    by_cases hm6 : m ≤ 6
    · simpa [m', min_eq_left hm6] using hd_leM
    · have hα_gt : (219 / 1000 : ℝ) < Real.arcsin upperRadius :=
        (by norm_num [ocAlphaLoK, ocK] : (219 / 1000 : ℝ) < (ocAlphaLoK : ℝ) / ocK).trans_le t4_consts_sound.2.1
      rw [show m' = 6 by omega]; norm_num; linarith only [hd_lt2, hα_gt]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  have hl3 : length (vsub q3 q2) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le
  have hx6 : length (vsub q3 q0) ≤ 6 := (three_edge_chain_area_tax_bound q0 q1 q2 q3 hl1 hl2 hl3).1
  set x := length (vsub q3 q0)
  have hss := t4_three_edge_chain_ss_tax_bound q0 q1 q2 q3 hl1 hl2 hl3
  rw [hcr_div, hcr_div, hcr_div, hcr_div, hlen_div] at hss
  have hx_sq : x ^ 2 = sqDist p0 p3 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr03 : cross p0 p3 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    dsimp only [p0, p3, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p3 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hsq : sqDist p0 p3 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p3 = length p0 * length p3 * Real.cos d from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := t4_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le h1mc_nn, sq_nonneg (s1 - s2)]
  have hz_le9 : threeEdgeZ m d ≤ 9 := by nlinarith only [h4z_le_x2, hx6, length_nonneg (vsub q3 q0)]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ; have : 0 ≤ threeEdgeP m d := by unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q3 q0)]
  have hf3_le := t4_threeEdgeFbar3_anti ⟨by positivity, h2sz_le_x.trans hx6⟩ ⟨length_nonneg _, hx6⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p3 / (2 * upperRadius ^ 2) := by
    rw [hcr03]; linarith [mul_le_mul_of_nonneg_right hP_le hsin_nn]
  have hP_eq : threeEdgeP m' d = threeEdgeP m d := by
    unfold threeEdgeP threeEdgeT
    by_cases hm6 : m ≤ 6
    · simp [m', min_eq_left hm6]
    · have hm'6 : m' = 6 := by omega
      have hα_gt : (219 / 1000 : ℝ) < Real.arcsin upperRadius :=
        (by norm_num [ocAlphaLoK, ocK] : (219 / 1000 : ℝ) < (ocAlphaLoK : ℝ) / ocK).trans_le t4_consts_sound.2.1
      have h1 : d / 2 - ((m' - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0 := by
        rw [hm'6]; norm_num; linarith only [hd_lt2, hα_gt]
      have h2 : d / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0 := by
        have : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m - 1 by omega)
        nlinarith only [hd_lt2, hα_gt, this]
      rw [ite_eq_left h1, ite_eq_left h2]
  have hz_eq : threeEdgeZ m' d = threeEdgeZ m d := by unfold threeEdgeZ; rw [hP_eq]
  have hpsi_eq : threeEdgePsi m' d = threeEdgePsi m d := by unfold threeEdgePsi; rw [hP_eq, hz_eq]
  have hcr_re : (cross p0 p3 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 -
      cross p1 p2 / upperRadius ^ 2 - cross p2 p3 / upperRadius ^ 2) / 2 =
      cross p0 p3 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
    ring
  rw [hcr_re] at hss
  refine ⟨hd_pos.le, hd_leM', hz_eq ▸ hz_le9, ?_⟩
  rw [hpsi_eq]; unfold threeEdgePsi
  have hiff : threeEdgeZ m d ≤ 4 ↔ 2 * Real.sqrt (threeEdgeZ m d) ≤ 4 := by
    constructor
    · intro h
      have : Real.sqrt (threeEdgeZ m d) ≤ 2 :=
        (Real.sqrt_le_sqrt h).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      linarith
    · intro h
      have hsr : Real.sqrt (threeEdgeZ m d) ≤ 2 := by linarith
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (threeEdgeZ m d)]) hsr
      rw [Real.sq_sqrt hz_nn] at this; linarith
  have hf3_val : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) =
      if threeEdgeZ m d ≤ 4 then 3 * Real.sqrt 3
      else DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m d)) := by
    unfold threeEdgeFbar3; simp only [← hiff]
  by_cases hz4 : threeEdgeZ m d ≤ 4
  · rw [ite_eq_left hz4] at hf3_val ⊢; rw [hf3_val] at hf3_le; linarith
  · rw [ite_eq_right hz4] at hf3_val ⊢; rw [hf3_val] at hf3_le; linarith

/-! ## Section 4: `tip4` Extraction (`B ∈ {17, 18}`) -/

private structure Tip4Cap (D : RadialStrictVoronoiCover 30 radius) where
  tip : Fin D.m
  a : Fin D.B
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  d : ℝ
  htip : tip ∈ singlePocketSites D
  hall : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a) = tip
  hArc_eq : arc = (Finset.univ : Finset (Fin 4)).image (fun j => ownerStep D j.val a)
  hFaces_eq : faces = arc.image (boundaryEdgeFace D)
  hArc_card : arc.card = 4
  hFaces_card : faces.card = 4
  hFaces_has_tip : ∀ f ∈ faces, tip ∈ f.val
  hArc_not_ooo : ∀ j ∈ arc, j ∉ oooBoundaryEdges D
  hd0 : 0 ≤ d
  hSumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hDom : d ≤ min (2 * (4 : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ 4 d ≤ 4
  hPsi : twoEdgePsi 4 d ≤
    ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2

private lemma tip4_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB : D.B = 17 ∨ D.B = 18) (hgt : ¬ maxTipFanDegree D ≤ 3) :
    Nonempty (Tip4Cap D) := by
  have hB7 := seven_le_boundary D
  have hle_g := (unconditional_maxFanDegree_le_gReqByB D hT hm30).2.2
  have hg4 : gReqByB D.B = 4 := by rcases hB with h | h <;> simp [gReqByB, h]
  have hmax4 : maxTipFanDegree D = 4 := by omega
  have hex_tip : ∃ tip ∈ singlePocketSites D, fanDegree D tip = 4 := by
    by_contra hall; push Not at hall
    have : maxTipFanDegree D ≤ 3 := by
      unfold maxTipFanDegree
      refine Finset.sup_le fun s hs => ?_
      have hs_sp : s ∈ singlePocketSites D := by
        simpa only [singlePocketSites, pureShellSites] using hs
      have hle4 : fanDegree D s ≤ 4 :=
        (Finset.le_sup (f := fanDegree D) hs).trans hmax4.le
      have hne4 := hall s hs_sp
      omega
    omega
  obtain ⟨tip, htip_sp, hdeg4⟩ := hex_tip
  have htip_sh : tip ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp htip_sp).1).1
  obtain ⟨a, L, h4L, hLB, ha_adj, hb_adj, hshort, hsub⟩ :=
    shell_fan_arc_hull D hT (s := tip) (by omega)
  have hinj_arc : Set.InjOn (fun t : Fin L => ownerStep D t.val a) ((Finset.univ : Finset (Fin L)) : Set (Fin L)) :=
    fun i _ j _ h => Fin.ext (t4_ownerStep_eq_iff D a (by omega) (by omega) h)
  have harcL_card : (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)).card = L := by
    rw [Finset.card_image_of_injOn hinj_arc]; simp
  have hL4 : L = 4 := by
    have hnot12 : ¬ D.B - L ≤ 12 := fun h12 =>
      angle_dlen4_two_edge_cap_excluded D hT (by omega) hLB ha_adj hb_adj hshort h12
    rcases hB with hB17 | hB18
    · omega
    · have hL45 : L = 4 ∨ L = 5 := by omega
      rcases hL45 with rfl | rfl
      · rfl
      · exfalso
        have hdiff_card :
            ((Finset.univ.image (fun t : Fin 5 => ownerStep D t.val a)) \ shellBoundaryEdges D tip).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, harcL_card]; change 5 - fanDegree D tip = 1; omega
        obtain ⟨kMiss, hkMiss_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hkMiss_mem : kMiss ∈ (Finset.univ.image (fun t : Fin 5 => ownerStep D t.val a)) \ shellBoundaryEdges D tip := by
          rw [hkMiss_eq]; simp
        obtain ⟨jM, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hkMiss_mem).1
        have hnot_in : ownerStep D jM.val a ∉ shellBoundaryEdges D tip := (Finset.mem_sdiff.mp hkMiss_mem).2
        have hother_in : ∀ t : Fin 5, t ≠ jM → ownerStep D t.val a ∈ shellBoundaryEdges D tip := by
          intro t ht; by_contra hnt
          have hmem : ownerStep D t.val a ∈ (Finset.univ.image (fun t : Fin 5 => ownerStep D t.val a)) \ shellBoundaryEdges D tip :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, hnt⟩
          rw [hkMiss_eq, Finset.mem_singleton] at hmem
          exact ht (hinj_arc (Finset.mem_univ t) (Finset.mem_univ jM) hmem)
        have hleft_adj : VoronoiAdjacent D.center tip (D.boundary.owner (ownerStep D jM.val a)) := by
          by_cases hj0 : jM.val = 0
          · rw [hj0]; simpa [ownerStep] using ha_adj
          · have hprev := hother_in ⟨jM.val - 1, by omega⟩
              (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
            have hap := (Finset.mem_filter.mp hprev).2
            have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val - 1) a); rw [hap] at hsp
            have hstep : D.boundary.next (ownerStep D (jM.val - 1) a) = ownerStep D jM.val a := by
              have h := (Function.iterate_succ_apply' D.boundary.next (jM.val - 1) a).symm
              rwa [show (jM.val - 1).succ = jM.val by omega] at h
            rw [← hstep]
            exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val - 1) a)) hsp.2.2 hsp.1
              (boundaryEdgeFace_mem_right D _)
        have hright_adj : VoronoiAdjacent D.center tip (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) := by
          have hstep : D.boundary.next (ownerStep D jM.val a) = ownerStep D (jM.val + 1) a :=
            (Function.iterate_succ_apply' D.boundary.next jM.val a).symm
          rw [hstep]
          by_cases hjL : jM.val + 1 = 5
          · rw [hjL]; exact hb_adj
          · have hnext := hother_in ⟨jM.val + 1, by omega⟩
              (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
            have hap := (Finset.mem_filter.mp hnext).2
            have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val + 1) a); rw [hap] at hsp
            exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val + 1) a)) hsp.2.1 hsp.1
              (boundaryEdgeFace_mem_left D _)
        have hedge_adj : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D jM.val a))
            (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) :=
          adjacent_of_face D (boundaryEdgeFace D (ownerStep D jM.val a))
            (D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) _)
            (boundaryEdgeFace_mem_left D _) (boundaryEdgeFace_mem_right D _)
        obtain ⟨f3, hf3⟩ := three_cycle_is_face D hedge_adj hright_adj.symm hleft_adj
        have hf3_eq : f3 = boundaryEdgeFace D (ownerStep D jM.val a) :=
          boundaryEdgeFace_unique D (ownerStep D jM.val a) (by rw [hf3]; simp) (by rw [hf3]; simp)
        have hs_in : tip ∈ (boundaryEdgeFace D (ownerStep D jM.val a)).val := by rw [← hf3_eq, hf3]; simp
        rw [boundaryEdgeFace_val D (ownerStep D jM.val a)] at hs_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
        rcases hs_in with hs1 | hs2 | hs3
        · exact hleft_adj.1 hs1
        · exact hright_adj.1 hs2
        · exact hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs3.symm⟩)
  subst hL4
  have hall : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a) = tip := by
    have hset_eq : shellBoundaryEdges D tip = Finset.univ.image (fun t : Fin 4 => ownerStep D t.val a) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [harcL_card]; exact hdeg4.ge)
    intro j
    have hmem : ownerStep D j.val a ∈ shellBoundaryEdges D tip := by
      rw [hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp hmem).2
  let arc : Finset (Fin D.B) := (Finset.univ : Finset (Fin 4)).image (fun j => ownerStep D j.val a)
  let faces : Finset D.Face := arc.image (boundaryEdgeFace D)
  have hinj4 : Function.Injective (fun j : Fin 4 => ownerStep D j.val a) := fun i j h =>
    Fin.ext (t4_ownerStep_eq_iff D a (by omega) (by omega) h)
  have hFace_inj : Set.InjOn (boundaryEdgeFace D) (arc : Set (Fin D.B)) := by
    intro j1 hj1 j2 hj2 heq
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨t2, _, rfl⟩ := Finset.mem_image.mp hj2
    have hfv1 := boundaryEdgeFace_val D (ownerStep D t1.val a)
    have hfv2 := boundaryEdgeFace_val D (ownerStep D t2.val a)
    rw [hall t1] at hfv1; rw [hall t2] at hfv2
    have htip_ne_b : ∀ k : Fin D.B, D.boundary.owner k ≠ tip := fun k h =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) htip_sh
    have hpair : ({D.boundary.owner (ownerStep D t1.val a), D.boundary.owner (D.boundary.next (ownerStep D t1.val a))} : Finset _) =
        {D.boundary.owner (ownerStep D t2.val a), D.boundary.owner (D.boundary.next (ownerStep D t2.val a))} := by
      have hval := hfv1.symm.trans ((congrArg Subtype.val heq).trans hfv2)
      ext w; constructor
      · intro hw
        have hm : w ∈ ({D.boundary.owner (ownerStep D t2.val a), D.boundary.owner (D.boundary.next (ownerStep D t2.val a)), tip} : Finset _) := by
          rw [← hval]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> exact (htip_ne_b _ hw.symm).elim
      · intro hw
        have hm : w ∈ ({D.boundary.owner (ownerStep D t1.val a), D.boundary.owner (D.boundary.next (ownerStep D t1.val a)), tip} : Finset _) := by
          rw [hval]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> exact (htip_ne_b _ hw.symm).elim
    have hm1 : D.boundary.owner (ownerStep D t1.val a) ∈
        ({D.boundary.owner (ownerStep D t2.val a), D.boundary.owner (D.boundary.next (ownerStep D t2.val a))} : Finset _) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    rcases hm1 with h1 | h1
    · exact congrArg (fun t : Fin 4 => ownerStep D t.val a) (hinj4 (D.owner_injective h1))
    · have hk1 : ownerStep D t1.val a = D.boundary.next (ownerStep D t2.val a) := D.owner_injective h1
      have hm2 : D.boundary.owner (D.boundary.next (ownerStep D t1.val a)) ∈
          ({D.boundary.owner (ownerStep D t2.val a), D.boundary.owner (D.boundary.next (ownerStep D t2.val a))} : Finset _) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      rcases hm2 with h2 | h2
      · exact (t4_boundary_next2_ne_self D (ownerStep D t2.val a) (by rw [← hk1]; exact D.owner_injective h2)).elim
      · exact (t4_boundary_next_ne_self D (ownerStep D t2.val a)
          (hk1.symm.trans (D.boundary.next_injective (D.owner_injective h2)))).elim
  have hArc_card : arc.card = 4 := by
    dsimp [arc]; rw [Finset.card_image_of_injective _ hinj4, Finset.card_univ, Fintype.card_fin]
  have hFaces_card : faces.card = 4 := by
    dsimp [faces]; rw [Finset.card_image_of_injOn hFace_inj, hArc_card]
  have hshort_pi : chainPolarSpan D 4 a ≤ Real.pi := by
    have hM0_gt : (35 / 10 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    have h1 : 2 / M0 < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : Real.arcsin (2 / M0) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    linarith
  have hpsi := t4_twoEdge_chain_psi_bounds D hT a (by decide : 1 ≤ 4) hLB ha_adj.symm hb_adj hshort_pi
  have htel := fan_sector_face_telescope D hT.1 (by decide : 1 ≤ 4) hLB hall
  have hor_eq : cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 -
      orient (scaledCenter D tip) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 =
      (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D tip) +
       cross (scaledCenter D tip) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) / 2 := by
    unfold orient cross vsub; ring
  have harea_eq : (∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f =
      (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D tip) +
       cross (scaledCenter D tip) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) / 2 := by
    have hs1 : ∑ j ∈ arc, scaledSectorArea D j = ∑ j : Fin 4, scaledSectorArea D (ownerStep D j.val a) :=
      Finset.sum_image (fun _ _ _ _ h => hinj4 h)
    have hf1 : ∑ f ∈ faces, scaledFaceArea D f =
        ∑ j : Fin 4, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)) := by
      dsimp [faces]; rw [Finset.sum_image hFace_inj]
      exact Finset.sum_image (fun _ _ _ _ h => hinj4 h)
    rw [hs1, hf1, ← Finset.sum_sub_distrib, htel, hor_eq]
  refine ⟨⟨tip, a, arc, faces, chainPolarSpan D 4 a, htip_sp, hall, rfl, rfl, hArc_card, hFaces_card,
    fun f hf => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hsp := boundaryEdgeApex_spec D (ownerStep D t.val a); rw [hall t] at hsp; exact hsp.1,
    fun j hj hooo => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hapB : boundaryEdgeApex D (ownerStep D t.val a) ∈ BoundarySites D :=
        (Finset.mem_filter.mp hooo).2
      rw [hall t] at hapB
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hapB htip_sh,
    hpsi.1,
    by dsimp [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj4 h)]; rfl,
    ⟨hpsi.2.1, hpsi.2.2.1⟩,
    by rw [harea_eq, show ((cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D tip) +
      cross (scaledCenter D tip) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) / 2) /
      upperRadius ^ 2 = (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D tip) +
      cross (scaledCenter D tip) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) /
      (2 * upperRadius ^ 2) by ring]; exact hpsi.2.2.2⟩⟩

/-! ## Section 5: Public Theorem 1 (`B = 18, e₂ = 1 ⇒ maxTipFanDegree ≤ 3`) -/

/-- On `m = 30, B = 18` with a quadrilateral `OOO` cap (`quadCapCount D = 1`),
no single-pocket pure-shell tip has fan degree `4`. -/
theorem b18_e2_one_maxTipFanDegree_le_three (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (he2 : quadCapCount D = 1) :
    maxTipFanDegree D ≤ 3 := by
  by_contra hgt
  obtain ⟨tp⟩ := tip4_extract D hT hm30 (Or.inr hB18) hgt
  have hB7 := seven_le_boundary D
  obtain ⟨kQ, hkQ⟩ := Finset.card_pos.mp (by unfold quadCapCount at he2; omega : 0 < (quadCapIndices D).card)
  obtain ⟨qStart, qF1, qF2, hqNe, hq1B, hq2B, hqOOO, hqSpan, hqBound⟩ :=
    quadCap_sector_telescope_and_bound D hT (Finset.mem_filter.mp hkQ).2
  have hinjQ : Function.Injective (fun j : Fin 3 => ownerStep D j.val qStart) := fun i j h =>
    Fin.ext (t4_ownerStep_eq_iff D qStart (by omega) (by omega) h)
  let qArc : Finset (Fin D.B) := (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val qStart)
  let qFaces : Finset D.Face := {qF1, qF2}
  have hqArc_card : qArc.card = 3 := by
    dsimp [qArc]; rw [Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin]
  have hqFaces_card : qFaces.card = 2 := Finset.card_pair hqNe
  have hArc_disj : Disjoint tp.arc qArc := Finset.disjoint_left.mpr fun j h1 h2 => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
    exact tp.hArc_not_ooo _ h1 (hqOOO t)
  have htip_sh : tp.tip ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp tp.htip).1).1
  have hFaces_disj : Disjoint tp.faces qFaces := Finset.disjoint_left.mpr fun f h1 h2 => by
    have htf := tp.hFaces_has_tip f h1
    simp only [qFaces, Finset.mem_insert, Finset.mem_singleton] at h2
    have hfB : f.val ⊆ BoundarySites D := by rcases h2 with rfl | rfl; exact hq1B; exact hq2B
    exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hfB htf) htip_sh
  let remE : Finset (Fin D.B) := Finset.univ \ (tp.arc ∪ qArc)
  let Fout : Finset D.Face := Finset.univ \ (tp.faces ∪ qFaces)
  have hremE_card : remE.card = 11 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (tp.arc ∪ qArc))
    rw [Finset.card_union_of_disjoint hArc_disj, tp.hArc_card, hqArc_card,
      Finset.card_univ, Fintype.card_fin] at h
    dsimp [remE]; omega
  have hF_tot : D.faces.card = 40 := by
    have he := face_count_euler D; have hBc := BoundarySites_card D; omega
  have hFout_card : Fout.card = 34 := by
    have h : Fout.card + (tp.faces ∪ qFaces).card = (Finset.univ : Finset D.Face).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (tp.faces ∪ qFaces))
    rw [Finset.card_union_of_disjoint hFaces_disj, tp.hFaces_card, hqFaces_card,
      Finset.card_univ] at h
    have hfc : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
    rw [hfc, hF_tot] at h
    omega
  obtain ⟨L, cOrd, hL_hi, hc_hi, hCmp, hOrd⟩ :=
    t4_ordLine_sound D hT (Or.inl rfl) checkTip4B18_ok
  set dQ := chainPolarSpan D 3 qStart
  have hdQ0 : 0 ≤ dQ := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
  have hQ_cap : (-8735 : ℝ) / 1000 < earCapFn 0 dQ - ((ocGroupLHiK 0 : ℝ) / ocK) * dQ := by
    have h := t4_ocCapLower_of_group (gid := 0) (ck := 0) (m := 3) (tgtMilli := -8735)
      (Or.inl rfl) (Or.inl rfl) (by intro hc; rcases hc with hc | hc <;> omega)
      (by decide) hdQ0 ⟨fun _ => hqSpan, by intro hc; omega, by intro hc; omega⟩
    simpa [ocCapFn] using h
  have hT_cap : (-18742 : ℝ) / 1000 < twoEdgePsi 4 tp.d - ((ocGroupLHiK 0 : ℝ) / ocK) * tp.d := by
    have h := t4_ocCapLower_of_group (gid := 0) (ck := 2) (m := 4) (tgtMilli := -18742)
      (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (fun _ => by decide)
      (by decide) tp.hd0 ⟨by intro hc; rcases hc with hc | hc <;> omega, fun _ => tp.hDom, by intro hc; omega⟩
    simpa [ocCapFn] using h
  have hQ_area : earCapFn 0 dQ ≤ ((∑ j ∈ qArc, scaledSectorArea D j) - ∑ f ∈ qFaces, scaledFaceArea D f) / upperRadius ^ 2 := by
    unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero]
    have hsec : ∑ j ∈ qArc, scaledSectorArea D j = ∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart) :=
      Finset.sum_image (fun _ _ _ _ h => hinjQ h)
    have hfac : ∑ f ∈ qFaces, scaledFaceArea D f = scaledFaceArea D qF1 + scaledFaceArea D qF2 :=
      Finset.sum_pair hqNe
    rw [hsec, hfac, ← sub_sub, show M0 ^ 2 * Real.sin dQ / 2 = (1 / 2) * M0 ^ 2 * Real.sin dQ by ring]
    exact hqBound
  have hQ_sumA : ∑ j ∈ qArc, scaledPolarGap D j = dQ := by
    dsimp [qArc, dQ]; rw [Finset.sum_image (fun _ _ _ _ h => hinjQ h)]; rfl
  have hgap : (∑ j ∈ remE, scaledPolarGap D j) + tp.d + dQ = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE ∪ (tp.arc ∪ qArc) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hArc_disj,
      tp.hSumA, hQ_sumA] at h2pi
    linarith
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (11 : ℝ) * cOrd ≤
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
    have hs := Finset.sum_le_sum (s := remE) fun j _ => by
      have h := hOrd j; simpa using h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hremE_card, ← Finset.sum_div] at hs
    push_cast at hs; exact hs
  have htel := lemma_B5_area_telescoping D
  have harea_tot : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      ((∑ j ∈ tp.arc, scaledSectorArea D j) - ∑ f ∈ tp.faces, scaledFaceArea D f) / upperRadius ^ 2 +
      ((∑ j ∈ qArc, scaledSectorArea D j) - ∑ f ∈ qFaces, scaledFaceArea D f) / upperRadius ^ 2 =
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) := by
    have hpE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (tp.arc ∪ qArc) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    have hpF : (Finset.univ : Finset D.Face) = Fout ∪ (tp.faces ∪ qFaces) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [hpE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hArc_disj,
      hpF, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hFaces_disj] at htel
    have hu2 := sq_pos_of_pos upperRadius_pos
    rw [← Finset.sum_div, sub_div, sub_div]
    have hdiv := congrArg (· / upperRadius ^ 2) htel
    rw [add_div, add_div, add_div, add_div] at hdiv
    linarith
  have hFout_le : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) ≤ (34 : ℝ) * A0 := by
    calc ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2
        ≤ ∑ _f ∈ Fout, A0 := Finset.sum_le_sum fun f _ => by
          obtain ⟨x, y, hne, hx, hy⟩ : ∃ x y : Fin D.m, x ≠ y ∧ x ∈ f.val ∧ y ∈ f.val := by
            have h3 : 2 ≤ f.val.card := by
              have heq : f.val = Finset.univ.image f.labels := by
                ext i; rw [f.mem_iff_labels]
                constructor
                · rintro (rfl | rfl | rfl) <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                · intro h; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; fin_cases j <;> simp
              rw [heq, Finset.card_image_of_injective _ f.labels.injective, Finset.card_univ, Fintype.card_fin]; decide
            obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f.val.card)
            exact ⟨x, y, hne, hx, hy⟩
          have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 f hne hx hy
          have hsq : sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 =
              (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 := by
            rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
          have hadj := adjacent_of_face D f hne hx hy
          have htax_nn := t4_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
            ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj).le)
          unfold edgeFaceTax at htax_nn; rw [← hsq] at htax_nn; linarith
      _ = (34 : ℝ) * A0 := by rw [Finset.sum_const, hFout_card, nsmul_eq_mul]; norm_num
  have hLtp : L * tp.d ≤ ((ocGroupLHiK 0 : ℝ) / ocK) * tp.d :=
    mul_le_mul_of_nonneg_right hL_hi tp.hd0
  have hLdQ : L * dQ ≤ ((ocGroupLHiK 0 : ℝ) / ocK) * dQ :=
    mul_le_mul_of_nonneg_right hL_hi hdQ0
  have hLgap : L * (∑ j ∈ remE, scaledPolarGap D j) + L * tp.d + L * dQ = L * (2 * Real.pi) := by
    rw [← mul_add, ← mul_add, hgap]
  have hCmp' : (34 : ℝ) * A0 < (11 : ℝ) * cOrd + L * (2 * Real.pi) +
      ((-18742 : ℝ) / 1000 + (-8735 : ℝ) / 1000) := by
    push_cast at hCmp; linarith
  linarith [hord_sum, tp.hPsi, hQ_area, harea_tot, hFout_le, hT_cap, hQ_cap, hLtp, hLdQ, hLgap, hCmp']

/-! ## Section 6: Single Double-Pocket 3-Edge Cap Extraction (`B = 17, c₂ = 1`) -/

private lemma t4_zmod2_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact (h rfl).elim

private lemma t4_zmod2_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

private lemma t4_faceInd_singleton (D : RadialStrictVoronoiCover 30 radius)
    (fe : D.Face) (E : Edge D.center) :
    edgeCoefficient (faceIndicator D {fe}) E = faceBoundary fe E := by
  unfold edgeCoefficient
  rw [Finset.sum_eq_single fe]
  · simp [faceIndicator, Finset.mem_singleton]
  · intro g _ hne; simp [faceIndicator, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma t4_faceInd_compl (D : RadialStrictVoronoiCover 30 radius)
    (S : Finset D.Face) (E : Edge D.center) :
    edgeCoefficient (faceIndicator D (Finset.univ \ S)) E =
      edgeCoefficient (faceIndicator D Finset.univ) E +
      edgeCoefficient (faceIndicator D S) E := by
  unfold edgeCoefficient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← add_mul]; congr 1
  unfold faceIndicator
  by_cases hf : f ∈ S
  · rw [ite_eq_right (fun hm => (Finset.mem_sdiff.mp hm).2 hf), ite_eq_left (Finset.mem_univ f), ite_eq_left hf]
    exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
  · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩), ite_eq_left (Finset.mem_univ f), ite_eq_right hf, add_zero]

private lemma t4_edgeCoeff_univ_iff (D : RadialStrictVoronoiCover 30 radius) (E : Edge D.center) :
    edgeCoefficient (faceIndicator D Finset.univ) E =
      if ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) then 1 else 0 := by
  have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ E E.src_ne_dst E.val_eq).1
  change _ ↔ (E.src, E.dst) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) ∨
    (E.dst, E.src) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) at h1
  rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1
  by_cases hx : ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)
  · rw [ite_eq_left hx]; obtain ⟨k, rfl⟩ := hx
    apply h1.mpr
    have hs := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inl rfl)
    have hd := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inr rfl)
    simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hs hd
    rcases hs with hs | hs <;> rcases hd with hd | hd
    · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
    · exact Or.inl (by
        rw [show (edgeOfAdjacent (boundary_next_adjacent D k)).src = D.boundary.owner k from hs,
          show (edgeOfAdjacent (boundary_next_adjacent D k)).dst = D.boundary.owner (D.boundary.next k) from hd]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (by
        rw [show (edgeOfAdjacent (boundary_next_adjacent D k)).src = D.boundary.owner (D.boundary.next k) from hs,
          show (edgeOfAdjacent (boundary_next_adjacent D k)).dst = D.boundary.owner k from hd]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
  · rw [ite_eq_right hx]; apply t4_zmod2_zero_of_ne_one; intro hc
    rcases h1.mp hc with hm | hm <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    · obtain ⟨hfs, hsn⟩ := Prod.mk.inj hk
      exact hx ⟨k, Subtype.ext (by
        rw [E.val_eq]
        change ({E.src, E.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}
        rw [← hfs, ← hsn])⟩
    · obtain ⟨hfs, hsn⟩ := Prod.mk.inj hk
      exact hx ⟨k, Subtype.ext (by
        rw [E.val_eq]
        change ({E.src, E.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}
        rw [← hfs, ← hsn, Finset.pair_comm])⟩

private lemma t4_exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) : ∃ f : D.Face, z ∈ f.val := by
  have hpos : 0 < (neighbors D.center z).card := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hz)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨f, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent (mem_neighbors.mp hw))
  refine ⟨f, ?_⟩
  rcases ((edgeOfAdjacent (mem_neighbors.mp hw)).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h
  · exact h ▸ h1
  · exact h ▸ h2

private lemma t4_deep_site_forces_three_inside (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} {f : D.Face} {u v : Fin D.m} {S : Finset D.Face}
    (hzD : z ∈ DeepSites D) (hzf : z ∈ f.val) (hfS : f ∈ S)
    (huND : u ∉ DeepSites D) (hvND : v ∉ DeepSites D)
    (hIcl : ∀ w ∈ enclosedInterior D u v S, ∀ g : D.Face, w ∈ g.val → g ∈ S) :
    3 ≤ (enclosedInterior D u v S).card := by
  have hzI : z ∈ enclosedInterior D u v S :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨DeepSites_subset_interior D hzD, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => huND (h ▸ hzD), fun h => hvND (h ▸ hzD)⟩⟩, f, hfS, hzf⟩
  have hdeg : 4 ≤ (neighbors D.center z).card := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
  have hsub : (neighbors D.center z) \ {u, v} ⊆ enclosedInterior D u v S := fun w hw => by
    have hadj := mem_neighbors.mp (Finset.mem_sdiff.mp hw).1
    have hwn := (Finset.mem_sdiff.mp hw).2
    obtain ⟨g, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
    have hzg : z ∈ g.val := by
      rcases ((edgeOfAdjacent hadj).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h <;> exact h ▸ ‹_›
    have hwg : w ∈ g.val := by
      rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with h | h <;> exact h ▸ ‹_›
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨deep_neighbor_mem_interior D hzD hadj, hwn⟩,
      g, hIcl z hzI g hzg, hwg⟩
  have hsd : (neighbors D.center z).card - ({u, v} : Finset _).card ≤ ((neighbors D.center z) \ {u, v}).card :=
    Finset.le_card_sdiff {u, v} (neighbors D.center z)
  have hp2 : ({u, v} : Finset _).card ≤ 2 := Finset.card_le_two
  have hzNot : z ∉ (neighbors D.center z) \ {u, v} := fun h =>
    (mem_neighbors.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have h3 := Finset.card_le_card (Finset.insert_subset hzI hsub)
  rw [Finset.card_insert_of_notMem hzNot] at h3
  omega

private lemma t4_threeEdge_cap_dir_and_card (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hCoeff : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0) :
    let V_rim : Finset (Fin D.m) :=
      ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u}
    (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
    (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S) ∧
    (∀ f ∈ S, f.val ⊆ V_rim ∪ enclosedInterior D u v S) ∧
    directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
    m + 1 + 2 * (enclosedInterior D u v S).card ≤ S.card := by
  intro V_rim
  have hB7 := seven_le_boundary D
  have huNB := (mem_interiorSites_iff D u).mp huInt
  have hvNB := (mem_interiorSites_iff D v).mp hvInt
  have hBnd_unique : ∀ k : Fin D.B,
      edgeCoefficient (faceIndicator D S) (edgeOfAdjacent (boundary_next_adjacent D k)) =
      faceIndicator D S (boundaryEdgeFace D k) := fun k => by
    unfold edgeCoefficient
    rw [Finset.sum_eq_single (boundaryEdgeFace D k)]
    · have ht : touch (boundaryEdgeFace D k) (edgeOfAdjacent (boundary_next_adjacent D k)) := by
        intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact boundaryEdgeFace_mem_left D k
        · exact boundaryEdgeFace_mem_right D k
      unfold faceBoundary; rw [ite_eq_left ht, mul_one]
    · intro f _ hne
      have hnt : ¬ touch f (edgeOfAdjacent (boundary_next_adjacent D k)) := fun ht =>
        hne (boundaryEdgeFace_unique D k (ht (by simp [edgeOfAdjacent])) (ht (by simp [edgeOfAdjacent])))
      unfold faceBoundary; rw [ite_eq_right hnt, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hArcIn : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := fun t => by
    have h1 := hBnd_unique (ownerStep D t.val a)
    rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))] at h1
    by_contra hn; simp [faceIndicator, hn] at h1
  have hOutNot : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S := fun t => by
    let k := ownerStep D (m + t.val) a
    have h1 := hBnd_unique k; rw [hCoeff] at h1
    have hnot : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3 ∨
        ∃ s : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a))) := by
      have hno : ∀ {x : Fin D.m}, x ∉ BoundarySites D →
          x ∉ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := fun hx hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> exact hx (h ▸ D.boundary.owner_boundary _)
      rintro (h | h | h | ⟨s, hs⟩)
      · exact hno huNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {D.boundary.owner a, u} from congrArg Subtype.val h]; simp)
      · exact hno huNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {u, v} from congrArg Subtype.val h]; simp)
      · exact hno hvNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {v, D.boundary.owner (ownerStep D m a)} from congrArg Subtype.val h]; simp)
      · have hval : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
            {D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} := congrArg Subtype.val hs
        have hm1' : D.boundary.owner k ∈ ({D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
        rcases hm1' with h' | h'
        · have := t4_ownerStep_eq_iff D a (by omega) (by omega) (D.owner_injective h'); omega
        · have hk1 : k = D.boundary.next (ownerStep D s.val a) := D.owner_injective h'
          have hm2' : D.boundary.owner (D.boundary.next k) ∈ ({D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) := by rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
          rcases hm2' with h2 | h2
          · exact t4_boundary_next2_ne_self D (ownerStep D s.val a) (by rw [← hk1]; exact D.owner_injective h2)
          · exact t4_boundary_next_ne_self D (ownerStep D s.val a) (hk1.symm.trans (D.boundary.next_injective (D.owner_injective h2)))
    rw [ite_eq_right hnot] at h1
    intro hmem; unfold faceIndicator at h1; rw [ite_eq_left hmem] at h1; exact zero_ne_one h1
  have hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ enclosedInterior D u v S := fun f hf w hwf => by
    by_cases hwB : w ∈ BoundarySites D
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      obtain ⟨j, rfl⟩ := (mem_BoundarySites_iff D w).mp hwB
      let r := (j.val + D.B - a.val) % D.B
      have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hst : ownerStep D r a = j := by
        apply Fin.ext; rw [t4_ownerStep_val]; dsimp [r]; have := a.isLt; have := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (j.val + D.B - a.val) = j.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      by_cases hle : r ≤ m
      · exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, by rw [hst]⟩
      · exfalso
        have hzero : ∀ e : Edge D.center, D.boundary.owner j ∈ e.val →
            edgeCoefficient (faceIndicator D S) e = 0 := fun e hje => by
          rw [hCoeff]; refine ite_eq_right ?_
          rintro (he | he | he | ⟨t, ht⟩)
          · have hmem : D.boundary.owner j ∈ ({D.boundary.owner a, u} : Finset _) := by
              rw [show ({D.boundary.owner a, u} : Finset _) = e.val from (congrArg Subtype.val he).symm]; exact hje
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · have := t4_ownerStep_eq_iff D a hrB (by omega)
                (show ownerStep D r a = ownerStep D 0 a from hst.trans (D.owner_injective h)); omega
            · exact huNB (h ▸ D.boundary.owner_boundary _)
          · have hmem : D.boundary.owner j ∈ ({u, v} : Finset _) := by
              rw [show ({u, v} : Finset _) = e.val from (congrArg Subtype.val he).symm]; exact hje
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h <;> [exact huNB (h ▸ D.boundary.owner_boundary _); exact hvNB (h ▸ D.boundary.owner_boundary _)]
          · have hmem : D.boundary.owner j ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by
              rw [show ({v, D.boundary.owner (ownerStep D m a)} : Finset _) = e.val from (congrArg Subtype.val he).symm]; exact hje
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact hvNB (h ▸ D.boundary.owner_boundary _)
            · have := t4_ownerStep_eq_iff D a hrB hmB (hst.trans (D.owner_injective h)); omega
          · have hmem : D.boundary.owner j ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by
              rw [show ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) = e.val from (congrArg Subtype.val ht).symm]; exact hje
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · have := t4_ownerStep_eq_iff D a hrB (by omega)
                (show ownerStep D r a = ownerStep D t.val a from hst.trans (D.owner_injective h)); omega
            · have hstep : D.boundary.next (ownerStep D t.val a) = ownerStep D (t.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              rw [hstep] at h
              have := t4_ownerStep_eq_iff D a hrB (by omega) (hst.trans (D.owner_injective h)); omega
        have hf0_not : boundaryEdgeFace D j ∉ S := by
          have := hOutNot ⟨r - m, by omega⟩
          rwa [show m + (r - m) = r by omega, hst] at this
        have h0 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.incident_faces_zero_of_one_zero
          D.normalizedCover (faceIndicator D S) (D.boundary.owner j) hzero
          (boundaryEdgeFace D j) (boundaryEdgeFace_mem_left D j)
          (by simp [faceIndicator, hf0_not]) f hwf
        simp [faceIndicator, hf] at h0
    · by_cases hwuv : w ∈ ({v, u} : Finset _)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwuv)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, f, hf, hwf⟩)
        · exact (mem_interiorSites_iff D w).mpr hwB
        · simpa [Finset.pair_comm] using hwuv
  have hno_out_swap : ∀ (T : Finset D.Face) {e : Fin D.m × Fin D.m},
      e ∈ directedBoundaryOf D T → e.swap ∉ outerEdges D.boundary := fun T e he hout => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hout
    have h1 := (Prod.mk.inj hk).2; have h2 := (Prod.mk.inj hk).1
    obtain ⟨f, hfT, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    have hfe : f = boundaryEdgeFace D k :=
      boundaryEdgeFace_unique D k (h2.symm ▸ hy) (h1.symm ▸ hx)
    have hfd := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
      D.boundary D.normalizedCover D.rho_half k (boundaryEdgeFace D k)
      (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)
    subst hfe
    exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D k, hfT, by
      rwa [show e.swap = (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) from Prod.ext h2.symm h1.symm]⟩)
  let arcD : Finset (Fin D.m × Fin D.m) := (Finset.univ : Finset (Fin m)).image (fun t =>
    (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))
  have hDir : directedBoundaryOf D S = arcD ∪ {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} := by
    have hiff_undir : ∀ x y : Fin D.m, (x, y) ∈ directedBoundaryOf D S ∨ (y, x) ∈ directedBoundaryOf D S ↔
        ({x, y} : Finset _) = {D.boundary.owner a, u} ∨ ({x, y} : Finset _) = {u, v} ∨
        ({x, y} : Finset _) = {v, D.boundary.owner (ownerStep D m a)} ∨
        ∃ t : Fin m, ({x, y} : Finset _) = {D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} := fun x y => by
      constructor
      · intro hor
        have hadj : VoronoiAdjacent D.center x y := by
          rcases hor with h | h
          · exact directedBoundaryOf_adjacent D h
          · exact (directedBoundaryOf_adjacent D h).symm
        have h1 := (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadj) hadj.1 rfl).1.mpr hor
        rw [hCoeff] at h1
        by_cases hc : edgeOfAdjacent hadj = edgeOfAdjacent hadj1 ∨ edgeOfAdjacent hadj = edgeOfAdjacent hadj2 ∨
            edgeOfAdjacent hadj = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, edgeOfAdjacent hadj = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        · rcases hc with h | h | h | ⟨t, h⟩
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (Or.inl (congrArg Subtype.val h))
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
          · exact Or.inr (Or.inr (Or.inr ⟨t, congrArg Subtype.val h⟩))
        · rw [ite_eq_right hc] at h1; exact absurd h1 (by decide)
      · intro hc
        have hne_pair : ∀ {p q : Fin D.m}, p ≠ q → ({x, y} : Finset _) = {p, q} → x ≠ y := fun hpq heq hxy => by
          subst hxy; have := congrArg Finset.card heq
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hpq] at this; omega
        rcases hc with h | h | h | ⟨t, h⟩
        · exact (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadj1) (hne_pair hadj1.1 h) h.symm).1.mp
            (by rw [hCoeff, ite_eq_left (Or.inl rfl)])
        · exact (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadj2) (hne_pair hadj2.1 h) h.symm).1.mp
            (by rw [hCoeff, ite_eq_left (Or.inr (Or.inl rfl))])
        · exact (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadj3) (hne_pair hadj3.1 h) h.symm).1.mp
            (by rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))])
        · exact (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)))
            (hne_pair (boundary_next_adjacent D (ownerStep D t.val a)).1 h) h.symm).1.mp
            (by rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))])
    have hno_both : ∀ e : Fin D.m × Fin D.m, e ∈ directedBoundaryOf D S → e.swap ∉ directedBoundaryOf D S := fun e h1 h2 => by
      obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_biUnion.mpr ⟨f, hfS, hfdir⟩)
    have hfwd_out : ∀ t : Fin m, (D.boundary.owner (ownerStep D t.val a),
        D.boundary.owner (D.boundary.next (ownerStep D t.val a))) ∈ directedBoundaryOf D S := fun t => by
      rcases (hiff_undir _ _).mpr (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))) with h | h
      · exact h
      · exact (hno_out_swap S h (Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)).elim
    have hu_in_or_out : (u, D.boundary.owner a) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir u (D.boundary.owner a)).mpr (Or.inl (Finset.pair_comm _ _)) with h | h
      · exact h
      · exfalso
        have h0 := hfwd_out ⟨0, by omega⟩
        have hfilt_sub : ({(D.boundary.owner a, u), (D.boundary.owner a, D.boundary.owner (D.boundary.next a))} : Finset _) ⊆
            (directedBoundaryOf D S).filter (fun e => e.1 = D.boundary.owner a) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          · exact Finset.mem_filter.mpr ⟨h0, rfl⟩
        have hne_e : (D.boundary.owner a, u) ≠ (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) := fun heq =>
          huNB (by have h' : u = D.boundary.owner (D.boundary.next a) := congrArg Prod.snd heq; exact h' ▸ D.boundary.owner_boundary _)
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = D.boundary.owner a)).card := by
          have := Finset.card_le_card hfilt_sub; rwa [Finset.card_pair hne_e] at this
        rw [directedBoundaryOf_out_eq_in D S (D.boundary.owner a)] at h2
        have hemp : ((directedBoundaryOf D S).filter (fun e => e.2 = D.boundary.owner a)) = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
          rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
          · have hm' : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
            · exact hno_both (D.boundary.owner a, u) h (by rwa [show (D.boundary.owner a, u).swap = e from (Prod.ext h1' he2).symm])
          · have hm' : D.boundary.owner a ∈ ({u, v} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1' <;> [exact huNB (h1'.symm ▸ D.boundary.owner_boundary a); exact hvNB (h1'.symm ▸ D.boundary.owner_boundary a)]
          · have hm' : D.boundary.owner a ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hvNB (h1'.symm ▸ D.boundary.owner_boundary a)
            · have := t4_ownerStep_eq_iff D a (by omega) (by omega) (show ownerStep D 0 a = ownerStep D m a from D.owner_injective h1'); omega
          · have hm1 : e.1 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
            have hm2 : e.2 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans h2'.symm)
            · have hstep : D.boundary.next (ownerStep D t.val a) = ownerStep D (t.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              have := t4_ownerStep_eq_iff D a (by omega) (by omega)
                (show ownerStep D (t.val + 1) a = ownerStep D 0 a from by rw [← hstep]; exact D.owner_injective (h2'.symm.trans he2)); omega
            · exact hno_out_swap S heD (by
                rw [show e.swap = (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))) from Prod.ext h2' h1']
                exact Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans h2'.symm)
        rw [hemp, Finset.card_empty] at h2; omega
    have hvu : (v, u) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir v u).mpr (Or.inr (Or.inl (Finset.pair_comm _ _))) with h | h
      · exact h
      · exfalso
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = u)).card := by
          have hsub : ({(u, D.boundary.owner a), (u, v)} : Finset _) ⊆ (directedBoundaryOf D S).filter (fun e => e.1 = u) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu_in_or_out, rfl⟩
            · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h' => hvNB (by have h'' : D.boundary.owner a = v := congrArg Prod.snd h'; exact h'' ▸ D.boundary.owner_boundary a))] at this
        rw [directedBoundaryOf_out_eq_in D S u] at h2
        have hemp : ((directedBoundaryOf D S).filter (fun e => e.2 = u)) = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
          rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
          · have hm' : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hno_both (u, D.boundary.owner a) hu_in_or_out (by rwa [show (u, D.boundary.owner a).swap = e from (Prod.ext h1' he2).symm])
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
          · have hm' : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
            · exact hno_both (u, v) h (by rwa [show (u, v).swap = e from (Prod.ext h1' he2).symm])
          · have hm' : u ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact huv h1'
            · exact huNB (h1' ▸ D.boundary.owner_boundary _)
          · have hm' : u ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1' <;> exact huNB (h1' ▸ D.boundary.owner_boundary _)
        rw [hemp, Finset.card_empty] at h2; omega
    have homv : (D.boundary.owner (ownerStep D m a), v) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir (D.boundary.owner (ownerStep D m a)) v).mpr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))) with h | h
      · exact h
      · exfalso
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = v)).card := by
          have hsub : ({(v, u), (v, D.boundary.owner (ownerStep D m a))} : Finset _) ⊆ (directedBoundaryOf D S).filter (fun e => e.1 = v) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hvu, rfl⟩
            · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h' => huNB (by have h'' : u = D.boundary.owner (ownerStep D m a) := congrArg Prod.snd h'; exact h'' ▸ D.boundary.owner_boundary _))] at this
        rw [directedBoundaryOf_out_eq_in D S v] at h2
        have hemp : ((directedBoundaryOf D S).filter (fun e => e.2 = v)) = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
          rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
          · have hm' : v ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hvNB (h1' ▸ D.boundary.owner_boundary _)
            · exact huv h1'.symm
          · have hm' : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hno_both (v, u) hvu (by rwa [show (v, u).swap = e from (Prod.ext h1' he2).symm])
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
          · have hm' : e.1 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
            · exact hno_both (v, D.boundary.owner (ownerStep D m a)) h (by rwa [show (v, D.boundary.owner (ownerStep D m a)).swap = e from (Prod.ext h1' he2).symm])
          · have hm' : v ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1' <;> exact hvNB (h1' ▸ D.boundary.owner_boundary _)
        rw [hemp, Finset.card_empty] at h2; omega
    ext e; simp only [arcD, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have hne := (directedBoundaryOf_adjacent D he).1
      rcases (hiff_undir e.1 e.2).mp (Or.inl he) with hp' | hp' | hp' | ⟨t, hp'⟩
      · have h1 : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (u, D.boundary.owner a) hu_in_or_out (by rwa [show (u, D.boundary.owner a).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inr (Or.inr (Prod.ext ha1 hb1))
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (v, u) hvu (by rwa [show (v, u).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inr (Or.inl (Prod.ext ha1 hb1))
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (D.boundary.owner (ownerStep D m a), v) homv (by rwa [show (D.boundary.owner (ownerStep D m a), v).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inl (Prod.ext ha1 hb1)
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · left; exact ⟨t, (Prod.ext ha1 hb1).symm⟩
        · exact (hno_out_swap S he (by rw [show e.swap = (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))) from Prod.ext hb1 ha1]; exact Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)).elim
        · exact (hne (ha1.trans hb1.symm)).elim
    · rintro (⟨t, rfl⟩ | rfl | rfl | rfl)
      · exact hfwd_out t
      · exact homv
      · exact hvu
      · exact hu_in_or_out
  let L := m + 3
  let nxtL : Fin L → Fin L := fun t => ⟨(t.val + 1) % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩
  let w : Fin L → Fin D.m := fun t =>
    if t.val ≤ m then D.boundary.owner (ownerStep D t.val a)
    else if t.val = m + 1 then v else u
  have hwInj : Function.Injective w := fun x y h => by
    dsimp only [w] at h
    split_ifs at h with hx hy hy hx1 hy1 hy1 hx1 hy1
    · exact Fin.ext (t4_ownerStep_eq_iff D a (by omega) (by omega) (D.owner_injective h))
    · exact (hvNB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (huNB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hvNB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact Fin.ext (by omega)
    · exact (huv h.symm).elim
    · exact (huNB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact (huv h).elim
    · exact Fin.ext (by dsimp [L] at *; omega)
  have hVrim_eq : Finset.univ.image w = V_rim := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, V_rim, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩; dsimp only [w]; split_ifs with h1 h2
      · left; exact ⟨⟨t.val, by omega⟩, rfl⟩
      · right; exact Or.inl rfl
      · right; exact Or.inr rfl
    · rintro (⟨t, rfl⟩ | rfl | rfl)
      · exact ⟨⟨t.val, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_left (by omega)]⟩
      · exact ⟨⟨m + 1, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl]⟩
      · exact ⟨⟨m + 2, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  let E_rim : Finset (Edge D.center) :=
    insert (edgeOfAdjacent hadj1) (insert (edgeOfAdjacent hadj2) (insert (edgeOfAdjacent hadj3)
      ((Finset.univ : Finset (Fin m)).image (fun t => edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))))))
  have hhadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (nxtL t)) := fun t => by
    by_cases hlt : t.val < m
    · have hr : (nxtL t).val = t.val + 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
      dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega),
        show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from
          Function.iterate_succ_apply' D.boundary.next t.val a]
      exact boundary_next_adjacent D _
    · by_cases hm_eq : t.val = m
      · have hr : (nxtL t).val = m + 1 := by dsimp [nxtL]; rw [Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
        dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]; exact hadj3.symm
      · by_cases hm1_eq : t.val = m + 1
        · have hr : (nxtL t).val = m + 2 := by dsimp [nxtL]; rw [Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hadj2.symm
        · have hm2 : t.val = m + 2 := by dsimp [L] at t; omega
          have hr : (nxtL t).val = 0 := by dsimp [nxtL]; rw [show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
          dsimp only [w]; rw [hm2, ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m)]; exact hadj1.symm
  have hErim_eq : E_rim = Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hhadjW t)) := by
    ext e; simp only [E_rim, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨m + 2, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (nxtL ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
            dsimp [nxtL, L]; exact Nat.mod_self _
          change ({w ⟨m + 2, _⟩, w _} : Finset _) = {D.boundary.owner a, u}
          dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m), Finset.pair_comm]; rfl)⟩
      · exact ⟨⟨m + 1, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (nxtL ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          change ({w ⟨m + 1, _⟩, w _} : Finset _) = {u, v}
          dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm])⟩
      · exact ⟨⟨m, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (nxtL ⟨m, by dsimp [L]; omega⟩).val = m + 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          change ({w ⟨m, _⟩, w _} : Finset _) = {v, D.boundary.owner (ownerStep D m a)}
          dsimp [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm])⟩
      · exact ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (nxtL ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          change ({w ⟨t.val, _⟩, w _} : Finset _) =
            {D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
          dsimp [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega),
            show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from
              Function.iterate_succ_apply' D.boundary.next t.val a])⟩
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · right; right; right; refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        have hr : (nxtL t).val = t.val + 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
        have h1 : ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) = {w t, w (nxtL t)} := by
          dsimp [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega),
            show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from
              Function.iterate_succ_apply' D.boundary.next t.val a]
        exact h1
      · by_cases hm_eq : t.val = m
        · right; right; left; apply Subtype.ext
          have hr : (nxtL t).val = m + 1 := by dsimp [nxtL]; rw [Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          change ({w t, w (nxtL t)} : Finset _) = {v, D.boundary.owner (ownerStep D m a)}
          dsimp [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
        · by_cases hm1_eq : t.val = m + 1
          · right; left; apply Subtype.ext
            have hr : (nxtL t).val = m + 2 := by dsimp [nxtL]; rw [Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            change ({w t, w (nxtL t)} : Finset _) = {u, v}
            dsimp [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm]
          · left; apply Subtype.ext
            have hm2 : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (nxtL t).val = 0 := by dsimp [nxtL]; rw [show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            change ({w t, w (nxtL t)} : Finset _) = {D.boundary.owner a, u}
            dsimp [w]; rw [hm2, ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m), Finset.pair_comm]; rfl
  have hErim_inj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hhadjW t)) := fun t1 t2 he => by
    have hval : ({w t1, w (nxtL t1)} : Finset _) = {w t2, w (nxtL t2)} := congrArg Subtype.val he
    have hm1 : w t1 ∈ ({w t2, w (nxtL t2)} : Finset _) := by rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    rcases hm1 with h1 | h1
    · exact hwInj h1
    · have ht1 : t1 = nxtL t2 := hwInj h1
      have hm2 : w (nxtL t1) ∈ ({w t2, w (nxtL t2)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      rcases hm2 with h2 | h2
      · have hrot2 := congrArg Fin.val (hwInj h2)
        rw [ht1] at hrot2; dsimp [nxtL] at hrot2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hrot2
        have hL4 : 4 ≤ L := by dsimp [L]; omega
        have ht2l : t2.val < L := t2.isLt
        by_cases hwrap : t2.val + 2 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hrot2; omega
        · rw [show t2.val + 1 + 1 = (t2.val + 2 - L) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hrot2; omega
      · have hrot := congrArg Fin.val (hwInj h2)
        have ht2' := congrArg Fin.val ht1
        dsimp [nxtL] at hrot ht2'
        have hL4 : 4 ≤ L := by dsimp [L]; omega
        have ht2l : t2.val < L := t2.isLt
        have ht1l : t1.val < L := t1.isLt
        by_cases hwrap : t1.val + 1 < L
        · rw [Nat.mod_eq_of_lt hwrap] at hrot; omega
        · rw [show t1.val + 1 = L by omega, Nat.mod_self] at hrot
          have ht10 : t1.val = 0 := by omega
          by_cases hw2 : t2.val + 1 < L
          · rw [Nat.mod_eq_of_lt hw2] at ht2'; omega
          · rw [show t2.val + 1 = L by omega, Nat.mod_self] at ht2'; omega
  have hVrim_card : V_rim.card = L := by rw [← hVrim_eq, Finset.card_image_of_injective _ hwInj, Finset.card_univ, Fintype.card_fin]
  have hErim_card : E_rim.card = V_rim.card := by
    rw [hErim_eq, Finset.card_image_of_injective _ hErim_inj, Finset.card_univ, Fintype.card_fin, hVrim_card]
  have hDisjVI : Disjoint V_rim (enclosedInterior D u v S) := Finset.disjoint_left.mpr fun z hzR hzI => by
    obtain ⟨hInt, hnot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hzI).1
    simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hzR
    rcases hzR with ⟨t, rfl⟩ | rfl | rfl
    · exact (mem_interiorSites_iff D _).mp hInt (D.boundary.owner_boundary _)
    · exact hnot (by simp)
    · exact hnot (by simp)
  have hI_cl : ∀ z ∈ enclosedInterior D u v S, ∀ f : D.Face, z ∈ f.val → f ∈ S := fun z hz f hzf => by
    obtain ⟨hInt, hnot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1
    obtain ⟨g, hgS, hzg⟩ := (Finset.mem_filter.mp hz).2
    have hzero : ∀ e : Edge D.center, z ∈ e.val → edgeCoefficient (faceIndicator D S) e = 0 := fun e hze => by
      rw [hCoeff]; refine ite_eq_right ?_
      rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h | h <;> [exact (mem_interiorSites_iff D z).mp hInt (h ▸ D.boundary.owner_boundary _); exact hnot (by simp [h])]
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h | h <;> exact hnot (by simp [h])
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h | h <;> [exact hnot (by simp [h]); exact (mem_interiorSites_iff D z).mp hInt (h ▸ D.boundary.owner_boundary _)]
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h | h <;> exact (mem_interiorSites_iff D z).mp hInt (h ▸ D.boundary.owner_boundary _)
    by_contra hfn
    have h0 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.incident_faces_zero_of_one_zero
      D.normalizedCover (faceIndicator D S) z hzero f hzf (by unfold faceIndicator; rw [ite_eq_right hfn]) g hzg
    unfold faceIndicator at h0; rw [ite_eq_left hgS] at h0; exact one_ne_zero h0
  have hRim_edges : ∀ e : Edge D.center, e ∈ E_rim ↔ (S.filter (fun f => touch f e)).card = 1 := fun e => by
    have hmod : edgeCoefficient (faceIndicator D S) e = ((S.filter (fun f => touch f e)).card : ZMod 2) := by
      unfold edgeCoefficient faceIndicator faceBoundary
      rw [show (S.filter fun f => touch f e) = Finset.univ.filter fun f => f ∈ S ∧ touch f e by ext f; simp,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hfS : f ∈ S <;> by_cases hte : touch f e <;> simp [hfS, hte]
    have hle2 : (S.filter (fun f => touch f e)).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.filter (fun f => touch f e)).card by omega)
      have hdir_le : ∀ f ∈ T, (e.src, e.dst) ∈ directedEdges (positiveTriangle f) ∨ (e.dst, e.src) ∈ directedEdges (positiveTriangle f) := fun f hf => by
        have ht := (Finset.mem_filter.mp (hTs hf)).2
        exact (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f) (positiveTriangle_valid D.normalizedCover f) e.src e.dst).mpr
          ⟨e.src_ne_dst, (positiveTriangle_vertices f).symm ▸ ht ((e.mem_iff e.src).mpr (Or.inl rfl)),
            (positiveTriangle_vertices f).symm ▸ ht ((e.mem_iff e.dst).mpr (Or.inr rfl))⟩
      have hsub1 : (T.filter (fun f => (e.src, e.dst) ∈ directedEdges (positiveTriangle f))).card ≤ 1 :=
        Finset.card_le_one.mpr fun f1 h1 f2 h2 =>
          directed_edge_unique D.normalizedCover f1 f2 (e.src, e.dst) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub2 : (T.filter (fun f => (e.dst, e.src) ∈ directedEdges (positiveTriangle f))).card ≤ 1 :=
        Finset.card_le_one.mpr fun f1 h1 f2 h2 =>
          directed_edge_unique D.normalizedCover f1 f2 (e.dst, e.src) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hcovT : T = T.filter (fun f => (e.src, e.dst) ∈ directedEdges (positiveTriangle f)) ∪
          T.filter (fun f => (e.dst, e.src) ∈ directedEdges (positiveTriangle f)) := by
        ext f; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hf => (hdir_le f hf).elim (fun h => Or.inl ⟨hf, h⟩) (fun h => Or.inr ⟨hf, h⟩),
          fun h => h.elim (·.1) (·.1)⟩
      have := Finset.card_union_le (T.filter (fun f => (e.src, e.dst) ∈ directedEdges (positiveTriangle f)))
        (T.filter (fun f => (e.dst, e.src) ∈ directedEdges (positiveTriangle f)))
      rw [← hcovT, hTc] at this; omega
    have hmem_iff : e ∈ E_rim ↔ edgeCoefficient (faceIndicator D S) e = 1 := by
      have hiff_or : e ∈ E_rim ↔
          (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
        simp only [E_rim, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
      rw [hiff_or, hCoeff]
      by_cases h : e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
      · simp [h]
      · simp [h]
    rw [hmem_iff, hmod]
    interval_cases (S.filter (fun f => touch f e)).card <;> decide
  have hRim_conn : ∀ x : Fin D.m → ZMod 2, (∀ e ∈ E_rim, x e.src = x e.dst) →
      ∀ p ∈ V_rim, ∀ q ∈ V_rim, x p = x q := fun x hx p hp q hq => by
    have hstep : ∀ t : Fin L, x (w t) = x (w (nxtL t)) := fun t => by
      have hm : edgeOfAdjacent (hhadjW t) ∈ E_rim := by rw [hErim_eq]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have he := hx _ hm
      have h1 := ((edgeOfAdjacent (hhadjW t)).mem_iff (edgeOfAdjacent (hhadjW t)).src).mpr (Or.inl rfl)
      have h2 := ((edgeOfAdjacent (hhadjW t)).mem_iff (edgeOfAdjacent (hhadjW t)).dst).mpr (Or.inr rfl)
      simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ((edgeOfAdjacent (hhadjW t)).src_ne_dst (h1.trans h2.symm)).elim
      · exact (congrArg x h1).symm.trans (he.trans (congrArg x h2))
      · exact (congrArg x h2).symm.trans (he.symm.trans (congrArg x h1))
      · exact ((edgeOfAdjacent (hhadjW t)).src_ne_dst (h1.trans h2.symm)).elim
    have h0 : ∀ k : ℕ, (hk : k < L) → x (w ⟨0, by dsimp [L]; omega⟩) = x (w ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans ?_
        have hr : nxtL ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
        rw [← hr]; exact hstep ⟨k, by omega⟩
    rw [← hVrim_eq] at hp hq
    obtain ⟨tp, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨tq, _, rfl⟩ := Finset.mem_image.mp hq
    exact (h0 tp.val tp.isLt).symm.trans (h0 tq.val tq.isLt)
  have hCard := cap_face_count_ge D S V_rim (enclosedInterior D u v S) E_rim
    hDisjVI (by rw [← hVrim_eq]; exact Finset.image_nonempty.mpr ⟨⟨0, by dsimp [L]; omega⟩, Finset.mem_univ _⟩)
    hErim_card hSub hI_cl hRim_edges hRim_conn
  rw [hVrim_card] at hCard
  dsimp [L] at hCard
  exact ⟨hArcIn, hOutNot, hSub, hDir, by omega⟩

private lemma t4_dir_compl_three_edge (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (_hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (_huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hCoeff : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0) :
    let a' := ownerStep D m a
    let m' := D.B - m
    ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D (Finset.univ \ S)) e =
        if e = edgeOfAdjacent hadj3.symm ∨ e = edgeOfAdjacent hadj2.symm ∨
          e = edgeOfAdjacent (by
            have hsb : ownerStep D m' a' = a := by
              dsimp [a', m']; rw [t4_ownerStep_add, show m + (D.B - m) = D.B by omega]
              apply Fin.ext; rw [t4_ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            exact hsb.symm ▸ hadj1.symm : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a'))) ∨
          ∃ t : Fin m', e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a'))
        then 1 else 0 := by
  intro a' m' E
  have hB7 := seven_le_boundary D
  have hsb : ownerStep D m' a' = a := by
    dsimp [a', m']; rw [t4_ownerStep_add, show m + (D.B - m) = D.B by omega]
    apply Fin.ext; rw [t4_ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have he1 : edgeOfAdjacent hadj1 = edgeOfAdjacent (hsb.symm ▸ hadj1.symm : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a'))) :=
    Subtype.ext (by change ({D.boundary.owner a, u} : Finset _) = {u, D.boundary.owner (ownerStep D m' a')}; rw [hsb, Finset.pair_comm])
  have he2 : edgeOfAdjacent hadj2 = edgeOfAdjacent hadj2.symm := Subtype.ext (Finset.pair_comm _ _)
  have he3 : edgeOfAdjacent hadj3 = edgeOfAdjacent hadj3.symm := Subtype.ext (Finset.pair_comm _ _)
  have hnb : ∀ (p q : Fin D.m) (h : VoronoiAdjacent D.center p q), p ∈ D.interiorSites ∨ q ∈ D.interiorSites →
      ¬ ∃ k : Fin D.B, edgeOfAdjacent h = edgeOfAdjacent (boundary_next_adjacent D k) := fun p q h hi ⟨k, hk⟩ => by
    have hval : ({p, q} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := congrArg Subtype.val hk
    rcases hi with hp | hq
    · have hm : p ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> exact (mem_interiorSites_iff D p).mp hp (h' ▸ D.boundary.owner_boundary _)
    · have hm : q ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> exact (mem_interiorSites_iff D q).mp hq (h' ▸ D.boundary.owner_boundary _)
  rw [t4_faceInd_compl D S E, t4_edgeCoeff_univ_iff D E, hCoeff E, he1, he2, he3]
  by_cases hE3 : E = edgeOfAdjacent hadj3.symm
  · rw [hE3]; simp [hnb _ _ hadj3.symm (Or.inr hvInt)]
  · by_cases hE2 : E = edgeOfAdjacent hadj2.symm
    · rw [hE2]; simp [hnb _ _ hadj2.symm (Or.inl hvInt)]
    · by_cases hE1 : E = edgeOfAdjacent (hsb.symm ▸ hadj1.symm : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a')))
      · rw [hE1]; simp [hnb _ _ _ (Or.inl huInt)]
      · simp only [hE3, hE2, hE1, false_or]
        by_cases hEall : ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)
        · obtain ⟨k, rfl⟩ := hEall
          let r := (k.val + D.B - a.val) % D.B
          have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
          have hkr : ownerStep D r a = k := by
            apply Fin.ext; rw [t4_ownerStep_val]; dsimp [r]; have := a.isLt; have := k.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (k.val + D.B - a.val) = k.val + D.B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          have hbij : ∀ s1 s2 : Fin D.B, edgeOfAdjacent (boundary_next_adjacent D s1) = edgeOfAdjacent (boundary_next_adjacent D s2) → s1 = s2 := fun s1 s2 hs => by
            have hval : ({D.boundary.owner s1, D.boundary.owner (D.boundary.next s1)} : Finset _) = {D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} := congrArg Subtype.val hs
            have hm : D.boundary.owner s1 ∈ ({D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} : Finset _) := by rw [← hval]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
            · exact D.owner_injective h'
            · have hm2 : D.boundary.owner (D.boundary.next s1) ∈ ({D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} : Finset _) := by rw [← hval]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; rcases hm2 with h2' | h2'
              · exact (t4_boundary_next2_ne_self D s2 (by rw [← D.owner_injective h']; exact D.owner_injective h2')).elim
              · exact (t4_boundary_next_ne_self D s2 ((D.owner_injective h').symm.trans (D.boundary.next_injective (D.owner_injective h2')))).elim
          by_cases hrm : r < m
          · have hA : ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := ⟨⟨r, hrm⟩, by rw [hkr]⟩
            have hB : ¬ ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) := fun ⟨t, ht⟩ => by
              have hke : ownerStep D r a = ownerStep D (m + t.val) a := by rw [hkr, ← t4_ownerStep_add]; exact hbij _ _ ht
              have := t4_ownerStep_eq_iff D a (by omega) (by omega) hke; omega
            rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left hA, ite_eq_right hB]; decide
          · have hA : ¬ ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := fun ⟨t, ht⟩ => by
              have hke : ownerStep D r a = ownerStep D t.val a := by rw [hkr]; exact hbij _ _ ht
              have := t4_ownerStep_eq_iff D a (by omega) (by omega) hke; omega
            have hB : ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) :=
              ⟨⟨r - m, by omega⟩, by dsimp [a']; rw [t4_ownerStep_add, show m + (r - m) = r by omega, hkr]⟩
            rw [ite_eq_left ⟨k, rfl⟩, ite_eq_right hA, ite_eq_left hB]; decide
        · have hA : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := fun ⟨t, ht⟩ => hEall ⟨_, ht⟩
          have hB : ¬ ∃ t : Fin m', E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) := fun ⟨t, ht⟩ => hEall ⟨_, ht⟩
          rw [ite_eq_right hEall, ite_eq_right hA, ite_eq_right hB]; decide

private structure DpCap (D : RadialStrictVoronoiCover 30 radius) where
  s₁ : Fin D.m
  s₂ : Fin D.m
  a : Fin D.B
  m : ℕ
  u : Fin D.m
  v : Fin D.m
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  g2 : D.Face
  hs1_pure : s₁ ∈ pureShellSites D
  hs2_pure : s₂ ∈ pureShellSites D
  hs_ne : s₁ ≠ s₂
  hadj_s : VoronoiAdjacent D.center s₁ s₂
  hm1 : 1 ≤ m
  hmB : m < D.B
  hu_ds : u ∈ deepShellSites D
  hv_ds : v ∈ deepShellSites D
  huv : u ≠ v
  hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u
  hadj2 : VoronoiAdjacent D.center u v
  hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))
  hArc_eq : arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
  hArc_card : arc.card = m
  hArc_in : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ faces
  hOut_not : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces
  hFaces_card : m + 5 ≤ faces.card
  hCompl_card : (D.B - m) + 1 + 2 * (enclosedInterior D u v (Finset.univ \ faces)).card ≤ (Finset.univ \ faces).card
  hCompl_enc_card : (enclosedInterior D u v (Finset.univ \ faces)).card = D.interiorSites.card - 4
  hFaces_sub : ∀ f ∈ faces, f.val ⊆
    ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u, s₁, s₂}
  hDir_eq : directedBoundaryOf D faces =
    ((Finset.univ : Finset (Fin m)).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a),
       D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
    {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}
  hg2_not_in : g2 ∉ faces
  hg2_deep : ∃ z ∈ DeepSites D, z ∈ g2.val
  hg2_u : u ∈ g2.val
  hg2_v : v ∈ g2.val

private lemma t4_dp_cap_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hc2 : 1 ≤ doublePocketCount D) :
    Nonempty (DpCap D) := by
  have hB7 := seven_le_boundary D
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ DeepSites D, z ∈ f.val)
  have hdeep_pos : 0 < (DeepSites D).card := by
    rw [DeepSites_card]; exact lt_of_lt_of_le Nat.zero_lt_one (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0D⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hz0f0⟩ := t4_exists_face_of_interior D (DeepSites_subset_interior D hz0D)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0D, hz0f0⟩
  have hQ_ds : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D := fun e he => by
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hnotD : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ DeepSites D := fun w hw hwD => by
      obtain ⟨f', hf'ne, hx', hy'⟩ : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hwD) f hx hy hxy
        · obtain ⟨f', hn', h2', h1'⟩ := interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hwD) f hy hx hxy.symm
          exact ⟨f', hn', h1', h2'⟩
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f', w, hwD, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f') (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩ with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hds : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ deepShellSites D := fun w hw hwf => by
      have hwn := hnotD w hw
      have hadj := adjacent_of_face D f (fun h => hwn (by subst h; exact hzD)) hzf hwf
      have hwI := deep_neighbor_mem_interior D hzD hadj
      exact Finset.mem_filter.mpr ⟨by rcases site_trichotomy D w with hb | hsh | hd
                                      · exact ((mem_interiorSites_iff D w).mp hwI hb).elim
                                      · exact hsh
                                      · exact (hwn hd).elim, z, hzD, hadj.symm⟩
    exact ⟨hds e.1 (Or.inl rfl) hx, hds e.2 (Or.inr rfl) hy⟩
  have hexB : ∀ s : Fin D.m, s ∈ ShellSites D → ∃ k : Fin D.B, VoronoiAdjacent D.center s (D.boundary.owner k) := fun s hs => by
    obtain ⟨_, o, hoB, hadj⟩ := (mem_ShellSites_iff D s).mp hs
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp hoB; exact ⟨k, hadj⟩
  let bIdx (s : Fin D.m) : Fin D.B := if hs : s ∈ ShellSites D then (hexB s hs).choose else ⟨0, D.boundary.count_pos⟩
  have hbAdj : ∀ s ∈ ShellSites D, VoronoiAdjacent D.center s (D.boundary.owner (bIdx s)) := fun s hs => by
    dsimp only [bIdx]; rw [dite_eq_left hs]; exact (hexB s hs).choose_spec
  let dQ := directedBoundaryOf D Q
  have hCap_ex : ∀ (e : Fin D.m × Fin D.m) (he : e ∈ dQ),
      ∃ C : Finset D.Face, f0 ∉ C ∧
        (∀ E : Edge D.center, (¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)) →
          edgeCoefficient (faceIndicator D C) E =
            edgeAtom (edgeOfAdjacent (directedBoundaryOf_adjacent D he)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.1 (Finset.mem_filter.mp (hQ_ds e he).1).1)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.2 (Finset.mem_filter.mp (hQ_ds e he).2).1)) E) ∧
        ((bIdx e.1 = bIdx e.2 ∧ ∀ g ∈ C, g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
         (bIdx e.1 ≠ bIdx e.2 ∧ ∃ (a : Fin D.B) (m : ℕ) (u v : Fin D.m) (hm1 : 1 ≤ m) (hmB : m < D.B)
            (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
            (hadj2 : VoronoiAdjacent D.center u v)
            (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))),
            ((u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)) ∧
            (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ C) ∧
            (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ C) ∧
            (∀ f ∈ C, f.val ⊆ ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u} ∪ enclosedInterior D u v C) ∧
            directedBoundaryOf D C =
              ((Finset.univ : Finset (Fin m)).image (fun t =>
                (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
              {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
            m + 1 + 2 * (enclosedInterior D u v C).card ≤ C.card ∧
            (D.B - m) + 1 + 2 * (enclosedInterior D u v (Finset.univ \ C)).card ≤ (Finset.univ \ C).card ∧
            (∀ z ∈ enclosedInterior D u v C, ∀ f : D.Face, z ∈ f.val → f ∈ C) ∧
            (enclosedInterior D u v C).card ≤ 2)) := fun e he => by
    have hsh1 := (Finset.mem_filter.mp (hQ_ds e he).1).1
    have hsh2 := (Finset.mem_filter.mp (hQ_ds e he).2).1
    have hadjE := directedBoundaryOf_adjacent D he
    have hb1 := hbAdj e.1 hsh1; have hb2 := hbAdj e.2 hsh2
    by_cases hbk : bIdx e.1 = bIdx e.2
    · have hb2' : VoronoiAdjacent D.center e.2 (D.boundary.owner (bIdx e.1)) := hbk ▸ hb2
      obtain ⟨fe, hfeVal⟩ := three_cycle_is_face D hb1.symm hadjE hb2'
      have hf0_ne : f0 ≠ fe := fun hEq => by
        rw [hEq, hfeVal] at hz0f0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0f0
        rcases hz0f0 with h | h | h
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsh1) hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsh2) hz0D
      refine ⟨{fe}, by simp [hf0_ne], fun E _ => ?_, Or.inl ⟨hbk, fun g hg => (Finset.mem_singleton.mp hg) ▸ hfeVal⟩⟩
      rw [t4_faceInd_singleton D fe E]
      have hne1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
        have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> [exact hb1.1.symm h'; exact hb2'.1.symm h']
      have hne2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
        have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> [exact hb1.1.symm (hbk ▸ h'); exact hb2.1.symm h']
      have hne3 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
        have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset _) := by rw [← show ({e.1, D.boundary.owner (bIdx e.1)} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> [exact hadjE.1 h'; exact hb1.1 (hbk ▸ h')]
      have hti : touch fe E ↔ E = edgeOfAdjacent hadjE ∨ E = edgeOfAdjacent hb1 ∨ E = edgeOfAdjacent hb2 := by
        constructor
        · intro ht; have hsub : E.val ⊆ {D.boundary.owner (bIdx e.1), e.1, e.2} := hfeVal ▸ ht
          have hs := hsub ((E.mem_iff E.src).mpr (Or.inl rfl))
          have hd := hsub ((E.mem_iff E.dst).mpr (Or.inr rfl))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
          rcases hs with h1 | h1 | h1 <;> rcases hd with h2 | h2 | h2
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
          · right; left; exact Subtype.ext (by rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl)
          · right; right; exact Subtype.ext (by rw [E.val_eq, h1, h2, hbk, Finset.pair_comm]; rfl)
          · right; left; exact Subtype.ext (by rw [E.val_eq, h1, h2]; rfl)
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
          · left; exact Subtype.ext (by rw [E.val_eq, h1, h2]; rfl)
          · right; right; exact Subtype.ext (by rw [E.val_eq, h1, h2, hbk]; rfl)
          · left; exact Subtype.ext (by rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl)
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
        · rintro (rfl | rfl | rfl) <;> (intro z hz; rw [hfeVal]; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton, hbk] at hz ⊢; tauto)
      unfold faceBoundary edgeAtom; simp only [hti]
      by_cases h1 : E = edgeOfAdjacent hadjE
      · rw [h1]; simp [hne1, hne2]
      · by_cases h2 : E = edgeOfAdjacent hb1
        · rw [h2]; simp [hne1.symm, hne3]
        · by_cases h3 : E = edgeOfAdjacent hb2
          · rw [h3]; simp [hne2.symm, hne3.symm]
          · simp [h1, h2, h3]
    · let m := ((bIdx e.2).val + D.B - (bIdx e.1).val) % D.B
      have hmB : m < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hstep : ownerStep D m (bIdx e.1) = bIdx e.2 := by
        apply Fin.ext; rw [t4_ownerStep_val]; dsimp [m]; have := (bIdx e.1).isLt; have := (bIdx e.2).isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (bIdx e.1).val + ((bIdx e.2).val + D.B - (bIdx e.1).val) = (bIdx e.2).val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (bIdx e.2).isLt]
      have hm1 : 1 ≤ m := by by_contra h0; rw [show m = 0 by omega] at hstep; exact hbk hstep
      have hadj3 : VoronoiAdjacent D.center e.2 (D.boundary.owner (ownerStep D m (bIdx e.1))) := hstep.symm ▸ hb2
      obtain ⟨S, hI1, hI2, _, hle2, hCoeff⟩ := three_edge_cap_excluded_of_residual D hT (bIdx e.1)
        hm1 hmB (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) hadjE.1 hb1.symm hadjE hadj3
      have h1ND : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1
      have h2ND : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2
      let C : Finset D.Face := if f0 ∈ S then Finset.univ \ S else S
      refine ⟨C, by dsimp [C]; split_ifs with h; exact fun hm => (Finset.mem_sdiff.mp hm).2 h; exact h, fun E hEnB => ?_, Or.inr ⟨hbk, ?_⟩⟩
      · have hCeq : edgeCoefficient (faceIndicator D C) E = edgeCoefficient (faceIndicator D S) E := by
          dsimp only [C]; split_ifs with hf0S
          · rw [t4_faceInd_compl D S E, t4_edgeCoeff_univ_iff D E, ite_eq_right hEnB, zero_add]
          · rfl
        rw [hCeq, hCoeff E]
        have hnotB : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) :=
          fun ⟨t, ht⟩ => hEnB ⟨_, ht⟩
        have hb1_eq : edgeOfAdjacent hb1.symm = edgeOfAdjacent hb1 := Subtype.ext (Finset.pair_comm _ _)
        have hb2_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hb2 := Subtype.ext (by
          change ({e.2, D.boundary.owner (ownerStep D m (bIdx e.1))} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)}; rw [hstep])
        have hp12 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
          have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
          · exact hb1.1.symm h'
          · exact (mem_interiorSites_iff D e.2).mp (ShellSites_subset_interior D hsh2) (h' ▸ D.boundary.owner_boundary _)
        have hp13 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
          have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
          · exact (mem_interiorSites_iff D e.1).mp (ShellSites_subset_interior D hsh1) (h' ▸ D.boundary.owner_boundary _)
          · exact hb2.1.symm h'
        have hp23 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
          have hm : D.boundary.owner (bIdx e.1) ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset _) := by
            rw [← show ({e.1, D.boundary.owner (bIdx e.1)} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
          · exact (mem_interiorSites_iff D e.2).mp (ShellSites_subset_interior D hsh2) (h' ▸ D.boundary.owner_boundary _)
          · exact hbk (D.owner_injective h')
        rw [hb1_eq, hb2_eq]; unfold edgeAtom
        by_cases h1 : E = edgeOfAdjacent hadjE
        · rw [h1] at hnotB ⊢; simp only [ite_true, ite_false, hp12, hp13, hnotB, add_zero, true_or, or_true]
        · by_cases h2 : E = edgeOfAdjacent hb1
          · rw [h2] at hnotB ⊢; simp only [ite_true, ite_false, hp12.symm, hp23, hnotB, zero_add, add_zero, true_or]
          · by_cases h3 : E = edgeOfAdjacent hb2
            · rw [h3] at hnotB ⊢; simp only [ite_true, ite_false, hp13.symm, hp23.symm, hnotB, zero_add, true_or, or_true]
            · simp only [h1, h2, h3, hnotB, ite_false, add_zero, or_false]
      · have hCoeff' := t4_dir_compl_three_edge D (bIdx e.1) hm1 hmB
          (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) hadjE.1 hb1.symm hadjE hadj3 S hCoeff
        have hstep' : ownerStep D (D.B - m) (ownerStep D m (bIdx e.1)) = bIdx e.1 := by
          rw [t4_ownerStep_add, show m + (D.B - m) = D.B by omega]
          apply Fin.ext; rw [t4_ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt (bIdx e.1).isLt]
        have hdirS := t4_threeEdge_cap_dir_and_card D (bIdx e.1) hm1 hmB
          (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) hadjE.1
          hb1.symm hadjE hadj3 S hCoeff
        have hdirC := t4_threeEdge_cap_dir_and_card D (ownerStep D m (bIdx e.1)) (by omega) (by omega)
          (ShellSites_subset_interior D hsh2) (ShellSites_subset_interior D hsh1) hadjE.1.symm
          hadj3.symm hadjE.symm (hstep'.symm ▸ hb1) (Finset.univ \ S) hCoeff'
        have hswap : enclosedInterior D e.2 e.1 S = enclosedInterior D e.1 e.2 S := by ext z; simp [enclosedInterior, Finset.pair_comm]
        have hswapC : enclosedInterior D e.2 e.1 (Finset.univ \ S) = enclosedInterior D e.1 e.2 (Finset.univ \ S) := by ext z; simp [enclosedInterior, Finset.pair_comm]
        by_cases hf0S : f0 ∈ S
        · have hC : C = Finset.univ \ S := by simp [C, hf0S]
          have h3_S := t4_deep_site_forces_three_inside D hz0D hz0f0 hf0S h1ND h2ND hI1
          have h2_C := hle2.resolve_left (fun h => absurd (Nat.le_trans h3_S h) (by decide))
          refine ⟨ownerStep D m (bIdx e.1), D.B - m, e.2, e.1, by omega, by omega,
            hadj3.symm, hadjE.symm, hstep'.symm ▸ hb1, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rw [hC]
          refine ⟨hdirC.1, hdirC.2.1, hdirC.2.2.1, hdirC.2.2.2.1, hdirC.2.2.2.2, ?_, ?_, ?_⟩
          · rw [show Finset.univ \ (Finset.univ \ S) = S by ext f; simp, show D.B - (D.B - m) = m by omega, hswap]
            exact hdirS.2.2.2.2
          · intro z hz f hzf; exact hI2 z (by rwa [← hswapC]) f hzf
          · rw [hswapC]; exact h2_C
        · have hC : C = S := by simp [C, hf0S]
          have hf0C : f0 ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0S⟩
          have h3_C := t4_deep_site_forces_three_inside D hz0D hz0f0 hf0C h1ND h2ND hI2
          have h2_S := hle2.resolve_right (fun h => absurd (Nat.le_trans h3_C h) (by decide))
          refine ⟨bIdx e.1, m, e.1, e.2, hm1, hmB, hb1.symm, hadjE, hadj3, Or.inl ⟨rfl, rfl⟩, ?_⟩
          rw [hC]
          exact ⟨hdirS.1, hdirS.2.1, hdirS.2.2.1, hdirS.2.2.2.1, hdirS.2.2.2.2, by rw [← hswapC]; exact hdirC.2.2.2.2, hI1, h2_S⟩
  let capSet (e : Fin D.m × Fin D.m) : Finset D.Face := if he : e ∈ dQ then (hCap_ex e he).choose else ∅
  let F : D.Face → ZMod 2 := fun f => faceIndicator D Q f + ∑ e ∈ dQ, faceIndicator D (capSet e) f
  let T : Finset D.Face := Finset.univ.filter (fun f => F f ≠ 0)
  have hF_eq_ind : F = faceIndicator D T := by
    funext f; simp only [faceIndicator, T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : F f = 0 <;> [simp [h0]; simp [t4_zmod2_one_of_ne_zero h0]]
  have hf0T : f0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc0 : ∑ e ∈ dQ, faceIndicator D (capSet e) f0 = 0 := Finset.sum_eq_zero fun e he => by
      have hnot : f0 ∉ capSet e := by dsimp [capSet]; rw [dite_eq_left he]; exact (hCap_ex e he).choose_spec.1
      unfold faceIndicator; rw [ite_eq_right hnot]
    dsimp only [F]; rw [hc0, add_zero]; unfold faceIndicator; rw [ite_eq_left hf0Q]; exact one_ne_zero
  have hT_sub_outer : directedBoundaryOf D T ⊆ outerEdges D.boundary := by
    intro uv huv; by_contra hnotOut
    have hadjUV := directedBoundaryOf_adjacent D huv
    let E := edgeOfAdjacent hadjUV
    have hEnotBnd : ¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) := fun ⟨k, hk⟩ => by
      have hval : ({uv.1, uv.2} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := congrArg Subtype.val hk
      have h1 : uv.1 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      have h2 : uv.2 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hadjUV.1 (h1.trans h2.symm)
      · exact hnotOut (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩)
      · obtain ⟨f, hfT, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp huv).1
        obtain ⟨_, _, hx, hy, _⟩ := directed_edge_owners D.normalizedCover f hfdir
        have hfe : f = boundaryEdgeFace D k := boundaryEdgeFace_unique D k (h2.symm ▸ hy) (h1.symm ▸ hx)
        have hfd := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
          D.boundary D.normalizedCover D.rho_half k (boundaryEdgeFace D k)
          (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)
        subst hfe; exact (Finset.mem_filter.mp huv).2 (Finset.mem_biUnion.mpr ⟨_, hfT, by
          have hsw : uv.swap = (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) :=
            Prod.ext h2 h1
          rw [hsw]; exact hfd⟩)
      · exact hadjUV.1 (h1.trans h2.symm)
    have hcoeff1 : edgeCoefficient (faceIndicator D T) E = 1 :=
      (edgeCoefficient_faceIndicator_iff D T E hadjUV.1 rfl).1.mpr (Or.inl huv)
    rw [← hF_eq_ind] at hcoeff1
    have hcoeff_exp : edgeCoefficient F E =
        edgeCoefficient (faceIndicator D Q) E + ∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capSet e)) E := by
      unfold edgeCoefficient; simp only [F, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
    rw [hcoeff_exp] at hcoeff1
    have hsum_cap : (∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capSet e)) E) = edgeCoefficient (faceIndicator D Q) E := by
      have hterm : ∀ e ∈ dQ, edgeCoefficient (faceIndicator D (capSet e)) E =
          (if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) +
          ((if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
           (if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0)) := fun e he => by
        have hsp := (hCap_ex e he).choose_spec.2.1 E hEnotBnd
        have heq : capSet e = (hCap_ex e he).choose := by dsimp [capSet]; rw [dite_eq_left he]
        rw [heq, hsp]; unfold edgeAtom; simp only [Subtype.ext_iff, edgeOfAdjacent, add_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hpartA : (∑ e ∈ dQ, if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) = edgeCoefficient (faceIndicator D Q) E := by
        have hno_rev : ∀ x y : Fin D.m, (x, y) ∈ dQ → (y, x) ∉ dQ := fun x y h hr =>
          (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hr).1
        have hiff := (edgeCoefficient_faceIndicator_iff D Q E E.src_ne_dst E.val_eq).1
        by_cases h1 : (E.src, E.dst) ∈ dQ
        · rw [hiff.mpr (Or.inl h1), Finset.sum_eq_single (E.src, E.dst)]
          · rw [ite_eq_left E.val_eq]
          · intro e he hne; rw [ite_eq_right]; intro hEq
            have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact hne (Prod.ext ha hb)
            · exact hno_rev E.src E.dst h1 (by have hsw : e = (E.dst, E.src) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
          · intro h; exact (h h1).elim
        · by_cases h2 : (E.dst, E.src) ∈ dQ
          · rw [hiff.mpr (Or.inr h2), Finset.sum_eq_single (E.dst, E.src)]
            · rw [ite_eq_left (E.val_eq.trans (Finset.pair_comm _ _))]
            · intro e he hne; rw [ite_eq_right]; intro hEq
              have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
              · exact h1 (by have hsw : e = (E.src, E.dst) := Prod.ext ha hb; rw [hsw] at he; exact he)
              · exact hne (Prod.ext ha hb)
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · intro h; exact (h h2).elim
          · have hzQ : edgeCoefficient (faceIndicator D Q) E = 0 :=
              t4_zmod2_zero_of_ne_one fun hc => by rcases hiff.mp hc with h | h; exact h1 h; exact h2 h
            rw [hzQ]; refine Finset.sum_eq_zero fun e he => ite_eq_right fun hEq => ?_
            have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact h1 (by have hsw : e = (E.src, E.dst) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact h2 (by have hsw : e = (E.dst, E.src) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
      have hpartB : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
          (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) = 0 := by
        by_cases hexS : ∃ s ∈ ShellSites D, E.val = {s, D.boundary.owner (bIdx s)}
        · obtain ⟨s, hsSh, hEs⟩ := hexS
          have hu : ∀ x ∈ ShellSites D, E.val = {x, D.boundary.owner (bIdx x)} ↔ x = s := fun x hxSh =>
            ⟨fun hEx => by
              have hm : x ∈ ({s, D.boundary.owner (bIdx s)} : Finset _) := by rw [← hEs, hEx]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | hB
              · rfl
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (hB ▸ hxSh)).elim,
             fun h => h ▸ hEs⟩
          have hS1 : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.1 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [hu e.1 (Finset.mem_filter.mp (hQ_ds e he).1).1]
          have hS2 : (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.2 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [hu e.2 (Finset.mem_filter.mp (hQ_ds e he).2).1]
          rw [hS1, hS2, directedBoundaryOf_out_eq_in D Q s]; exact CharTwo.add_self_eq_zero _
        · rw [Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.1, (Finset.mem_filter.mp (hQ_ds e he).1).1, h⟩,
              Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.2, (Finset.mem_filter.mp (hQ_ds e he).2).1, h⟩, add_zero]
      rw [hpartA, hpartB, add_zero]
    rw [hsum_cap, CharTwo.add_self_eq_zero] at hcoeff1; exact zero_ne_one hcoeff1
  have hT_univ : T = Finset.univ := by
    by_contra hne; exact directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0T⟩ hne hT_sub_outer
  have hcov : ∀ gs : D.Face, gs ∉ Q → ∃ e ∈ dQ, gs ∈ capSet e := fun gs hgsNotQ => by
    have hF1 : F gs = 1 := t4_zmod2_one_of_ne_zero (Finset.mem_filter.mp (show gs ∈ T from by rw [hT_univ]; exact Finset.mem_univ gs)).2
    dsimp only [F] at hF1
    rw [show faceIndicator D Q gs = 0 by unfold faceIndicator; rw [ite_eq_right hgsNotQ], zero_add] at hF1
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero fun e he => by unfold faceIndicator; rw [ite_eq_right (hall e he)]] at hF1
    exact zero_ne_one hF1
  obtain ⟨dpE, hdp⟩ := Finset.card_pos.mp (by unfold doublePocketCount at hc2; omega : 0 < (doublePocketEdges D).card)
  obtain ⟨hve, s₁, s₂, hs₁, hs₂, hsne, rfl, _, _⟩ := Finset.mem_filter.mp hdp
  have hs1Sh := (Finset.mem_filter.mp hs₁).1; have hs2Sh := (Finset.mem_filter.mp hs₂).1
  obtain ⟨gs, hs1gs⟩ := t4_exists_face_of_interior D (ShellSites_subset_interior D hs1Sh)
  have hgsNotQ : gs ∉ Q := fun hQ => by
    obtain ⟨z, hzD, hzg⟩ := (Finset.mem_filter.mp hQ).2
    exact (Finset.mem_filter.mp hs₁).2 z hzD
      (adjacent_of_face D gs (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hs1Sh (by subst h; exact hzD)) hzg hs1gs).symm
  obtain ⟨e, he, hgsC⟩ := hcov gs hgsNotQ
  have hds1 := (hQ_ds e he).1; have hds2 := (hQ_ds e he).2
  have hpure_not : ∀ w ∈ pureShellSites D, w ≠ e.1 ∧ w ≠ e.2 := fun w hw =>
    ⟨fun h => by obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds1; exact (Finset.mem_filter.mp hw).2 z hzD (by subst h; exact hadj),
     fun h => by obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds2; exact (Finset.mem_filter.mp hw).2 z hzD (by subst h; exact hadj)⟩
  have hCeq : capSet e = (hCap_ex e he).choose := by dsimp [capSet]; rw [dite_eq_left he]
  rw [hCeq] at hgsC
  rcases (hCap_ex e he).choose_spec.2.2 with ⟨_, htri⟩ |
      ⟨_, a, m, u, v, hm1, hmB, hadj1, hadj2, hadj3, huv_or, hAI, hON, hSb, hDr, hCd, hCdC, hIcl, hI2⟩
  · exfalso; have hv := htri gs hgsC; rw [hv] at hs1gs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1gs
    rcases hs1gs with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hs1Sh
    · exact (hpure_not s₁ hs₁).1 h
    · exact (hpure_not s₁ hs₁).2 h
  · set S := (hCap_ex e he).choose
    have hu_ds : u ∈ deepShellSites D := by rcases huv_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hv_ds : v ∈ deepShellSites D := by rcases huv_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have huv : u ≠ v := by rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (directedBoundaryOf_adjacent D he).1; exact (directedBoundaryOf_adjacent D he).1.symm
    have hs1_not : s₁ ∉ ({u, v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpure_not s₁ hs₁; exact (hpure_not s₁ hs₁).symm
    have hs2_not : s₂ ∉ ({u, v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpure_not s₂ hs₂; exact (hpure_not s₂ hs₂).symm
    have hs1I : s₁ ∈ enclosedInterior D u v S :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hs1Sh, hs1_not⟩, gs, hgsC, hs1gs⟩
    have hadj_s := (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp hve
    obtain ⟨g12, h12a, h12b⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj_s)
    have hs1g : s₁ ∈ g12.val := by rcases ((edgeOfAdjacent hadj_s).mem_iff s₁).mp (by simp [edgeOfAdjacent]) with h | h <;> exact h ▸ ‹_›
    have hs2g : s₂ ∈ g12.val := by rcases ((edgeOfAdjacent hadj_s).mem_iff s₂).mp (by simp [edgeOfAdjacent]) with h | h <;> exact h ▸ ‹_›
    have hs2I : s₂ ∈ enclosedInterior D u v S :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hs2Sh, hs2_not⟩, g12, hIcl s₁ hs1I g12 hs1g, hs2g⟩
    have hEnc_eq : enclosedInterior D u v S = {s₁, s₂} :=
      (Finset.eq_of_subset_of_card_le (fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hsne]; exact hI2)).symm
    have hFaces_sub : ∀ f ∈ S, f.val ⊆
        ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u, s₁, s₂} :=
      fun f hf w hwf => by
        have hsub := hSb f hf hwf; rw [hEnc_eq] at hsub
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
        rcases hsub with (h1 | h2 | h3) | (h4 | h5)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    have hCompl_enc : enclosedInterior D u v (Finset.univ \ S) = D.interiorSites \ {u, v, s₁, s₂} := by
      ext z; simp only [enclosedInterior, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzI, hnotuv⟩, f, hfC, hzf⟩
        refine ⟨hzI, ?_⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hnotuv (Or.inl rfl)
        · exact hnotuv (Or.inr rfl)
        · exact hfC.2 (hIcl z hs1I f hzf)
        · exact hfC.2 (hIcl z hs2I f hzf)
      · rintro ⟨hzI, hnot⟩
        have hnotuv : ¬ (z = u ∨ z = v) := fun h => hnot (by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        obtain ⟨fz, hzfz⟩ := t4_exists_face_of_interior D hzI
        have hfz_not : fz ∉ S := fun hfzS => by
          have hsub := hFaces_sub fz hfzS hzfz
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with ⟨t, ht⟩ | rfl | rfl | rfl | rfl
          · exact (mem_interiorSites_iff D z).mp hzI (ht ▸ D.boundary.owner_boundary _)
          · exact hnot (Or.inr (Or.inl rfl))
          · exact hnot (Or.inl rfl)
          · exact hnot (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnot (Or.inr (Or.inr (Or.inr rfl)))
        exact ⟨⟨hzI, hnotuv⟩, fz, ⟨Finset.mem_univ fz, hfz_not⟩, hzfz⟩
    have h4sub : ({u, v, s₁, s₂} : Finset _) ⊆ D.interiorSites := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ShellSites_subset_interior D (Finset.mem_filter.mp hu_ds).1
      · exact ShellSites_subset_interior D (Finset.mem_filter.mp hv_ds).1
      · exact ShellSites_subset_interior D hs1Sh
      · exact ShellSites_subset_interior D hs2Sh
    have h4card : ({u, v, s₁, s₂} : Finset _).card = 4 := by
      have hu_n : u ∉ ({v, s₁, s₂} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv, fun h => by simp [h] at hs1_not, fun h => by simp [h] at hs2_not⟩
      have hv_n : v ∉ ({s₁, s₂} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by simp [h] at hs1_not, fun h => by simp [h] at hs2_not⟩
      rw [Finset.card_insert_of_notMem hu_n, Finset.card_insert_of_notMem hv_n, Finset.card_pair hsne]
    have hCompl_enc_card : (enclosedInterior D u v (Finset.univ \ S)).card = D.interiorSites.card - 4 := by
      rw [hCompl_enc, Finset.card_sdiff_of_subset h4sub, h4card]
    obtain ⟨g2, hg2Q, hg2d⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hg2_1, hg2_2, _⟩ := directed_edge_owners D.normalizedCover g2 hg2d
    have hg2_u : u ∈ g2.val := by rcases huv_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.symm ▸ hg2_1; exact h1.symm ▸ hg2_2]
    have hg2_v : v ∈ g2.val := by rcases huv_or with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.symm ▸ hg2_2; exact h2.symm ▸ hg2_1]
    have hg2_not : g2 ∉ S := fun hm => by
      obtain ⟨z, hzD, hzg⟩ := (Finset.mem_filter.mp hg2Q).2
      have hsub := hFaces_sub g2 hm hzg
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with ⟨t, h⟩ | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hv_ds).1 hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hu_ds).1 hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs1Sh hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs2Sh hzD
    have hinj : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h =>
      Fin.ext (t4_ownerStep_eq_iff D a (by omega) (by omega) h)
    exact ⟨⟨s₁, s₂, a, m, u, v, (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a),
      S, g2, hs₁, hs₂, hsne, hadj_s, hm1, hmB, hu_ds, hv_ds, huv, hadj1, hadj2, hadj3, rfl,
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      hAI, hON, by rw [hEnc_eq, Finset.card_pair hsne] at hCd; omega, hCdC,
      hCompl_enc_card, hFaces_sub, hDr, hg2_not, (Finset.mem_filter.mp hg2Q).2, hg2_u, hg2_v⟩⟩

private lemma t4_cross_sum_of_dir (D : RadialStrictVoronoiCover 30 radius) (S : Finset D.Face) :
    (∑ f ∈ S, scaledFaceArea D f) =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
  have h := outsideFaces_scaled_area_eq D S
  have htel := lemma_B5_area_telescoping D
  have hpart : (Finset.univ : Finset D.Face) = (Finset.univ \ S) ∪ S :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ S)).symm
  have hu2 := sq_pos_of_pos upperRadius_pos
  have htot : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart, ← Finset.sum_div, ← Finset.sum_div, htel]
  have h1 : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) := by
    rw [Finset.sum_div, Finset.sum_div]
    have hsub : (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) := by
      rw [Finset.sum_div]
    linarith [htot, h, hsub]
  have hmul := congrArg (· * upperRadius ^ 2) h1
  rw [div_mul_cancel₀ _ hu2.ne'] at hmul
  rw [hmul, show (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) /
      (2 * upperRadius ^ 2) * upperRadius ^ 2 =
      ((∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2) /
      upperRadius ^ 2 * upperRadius ^ 2 by rw [div_div], div_mul_cancel₀ _ hu2.ne']

/-! ## Section 7: Public Theorem 2 (`B = 17, c₂ = 1 ⇒ maxTipFanDegree ≤ 3`) -/

private lemma t4_face_card_three (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) :
    f.val.card = 3 := by
  have heq : f.val = Finset.univ.image f.labels := by
    ext i; rw [f.mem_iff_labels]
    constructor
    · rintro (rfl | rfl | rfl) <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro h; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; fin_cases j <;> simp
  rw [heq, Finset.card_image_of_injective _ f.labels.injective, Finset.card_univ, Fintype.card_fin]

private lemma t4_face_area_le_A0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (f : D.Face) :
    scaledFaceArea D f / upperRadius ^ 2 ≤ A0 := by
  have h3 : 2 ≤ f.val.card := by rw [t4_face_card_three D f]; decide
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f.val.card)
  have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 f hne hx hy
  have hsq : sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 =
      (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 := by
    rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  have htax_nn := t4_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 (adjacent_of_face D f hne hx hy)).le)
  unfold edgeFaceTax at htax_nn; rw [← hsq] at htax_nn; linarith

private lemma t4_dp_m_le_nine (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (dp : DpCap D) :
    dp.m ≤ 9 := by
  by_contra hgt; push Not at hgt
  have hB7 := seven_le_boundary D
  have hF_tot : D.faces.card = 41 := by
    have he := face_count_euler D; have hBc := BoundarySites_card D; omega
  have hInt_card : D.interiorSites.card = 13 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (BoundarySites D))
    have hBc := BoundarySites_card D
    have hcompl : Finset.univ \ BoundarySites D = D.interiorSites := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_interiorSites_iff,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites, RadialStrictVoronoiCover.boundaryOwners,
        DiskCovering.Geometry.Basic.PreparedCover.boundaryOwners]
    rw [hcompl, hBc, Finset.card_univ, Fintype.card_fin] at h; omega
  let a' := ownerStep D dp.m dp.a
  let m' := D.B - dp.m
  have hm'1 : 1 ≤ m' := by have := dp.hmB; dsimp only [m']; omega
  have hm'7 : m' ≤ 7 := by dsimp only [m']; omega
  have hm'B : m' < D.B := by have := dp.hm1; dsimp only [m']; omega
  have hsb : ownerStep D m' a' = dp.a := by
    dsimp [a', m']; rw [t4_ownerStep_add, show dp.m + (D.B - dp.m) = D.B by omega]
    apply Fin.ext; rw [t4_ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt dp.a.isLt]
  have hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') dp.v := dp.hadj3.symm
  have hadj2' : VoronoiAdjacent D.center dp.v dp.u := dp.hadj2.symm
  have hadj3' : VoronoiAdjacent D.center dp.u (D.boundary.owner (ownerStep D m' a')) := hsb.symm ▸ dp.hadj1.symm
  let mc := min m' 6
  let Δ := m' - mc
  have hmc1 : 1 ≤ mc := by omega
  have hmc6 : mc ≤ 6 := min_le_right _ _
  have hchk := checkTip4B17_ge10_ok mc hmc1 hmc6 Δ (by omega) (by omega)
  obtain ⟨L, cOrd, hL_hi, _, hCmp, hOrd⟩ := t4_ordLine_sound D hT (Or.inl rfl) hchk
  have hpsi := t4_threeEdge_psi_loose D hT a' hm'1 (by omega) hm'B hadj1' hadj2' hadj3'
  have hrow := t4_g0_3_bound hmc1 hmc6 hpsi.1 ⟨hpsi.2.1, hpsi.2.2.1⟩
  let arc' : Finset (Fin D.B) := (Finset.univ : Finset (Fin m')).image (fun t => ownerStep D t.val a')
  let remE : Finset (Fin D.B) := Finset.univ \ arc'
  have hinj' : Function.Injective (fun t : Fin m' => ownerStep D t.val a') := fun x y h =>
    Fin.ext (t4_ownerStep_eq_iff D a' (by omega) (by omega) h)
  have harc'_card : arc'.card = m' := by
    dsimp [arc']; rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
  have hrem_card : remE.card = 17 - (mc + Δ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arc')
    rw [harc'_card, Finset.card_univ, Fintype.card_fin] at h; dsimp [remE]; omega
  have hS'_ge : m' + 19 ≤ (Finset.univ \ dp.faces).card := by
    have h := dp.hCompl_card; rw [dp.hCompl_enc_card, hInt_card] at h; omega
  have hS_le : dp.faces.card ≤ 22 - (mc + Δ) := by
    have h : (Finset.univ \ dp.faces).card + dp.faces.card = (Finset.univ : Finset D.Face).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ dp.faces)
    have hfc : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
    rw [Finset.card_univ, hfc, hF_tot] at h; omega
  have hgap : (∑ j ∈ remE, scaledPolarGap D j) + chainPolarSpan D m' a' = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hp : (Finset.univ : Finset (Fin D.B)) = remE ∪ arc' := (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [hp, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => hinj' h)] at h2pi
    exact h2pi
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + ((17 - (mc + Δ) : Nat) : ℝ) * cOrd ≤
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
    have hs := Finset.sum_le_sum (s := remE) fun j _ => by simpa using hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hrem_card, ← Finset.sum_div] at hs
    exact hs
  have hcrS : (∑ f ∈ dp.faces, scaledFaceArea D f) =
      (∑ j ∈ remE, scaledSectorArea D j) +
      (cross (scaledCenter D (D.boundary.owner a')) (scaledCenter D dp.v) +
       cross (scaledCenter D dp.v) (scaledCenter D dp.u) +
       cross (scaledCenter D dp.u) (scaledCenter D (D.boundary.owner (ownerStep D m' a')))) / 2 := by
    have hcr := t4_cross_sum_of_dir D dp.faces; rw [dp.hDir_eq] at hcr
    have huNB := (mem_interiorSites_iff D dp.u).mp (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hu_ds).1)
    have hvNB := (mem_interiorSites_iff D dp.v).mp (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hv_ds).1)
    have hinjM : Function.Injective (fun t : Fin dp.m => ownerStep D t.val dp.a) := fun x y h =>
      Fin.ext (t4_ownerStep_eq_iff D dp.a (by omega) (by omega) h)
    have hinjD : Function.Injective (fun t : Fin dp.m =>
        (D.boundary.owner (ownerStep D t.val dp.a), D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))) :=
      fun _ _ h => hinjM (D.owner_injective (congrArg Prod.fst h))
    have hdisj : Disjoint ((Finset.univ : Finset (Fin dp.m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val dp.a), D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))))
        ({(D.boundary.owner (ownerStep D dp.m dp.a), dp.v), (dp.v, dp.u), (dp.u, D.boundary.owner dp.a)} : Finset _) := by
      rw [Finset.disjoint_left]; intro z hA hC; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hC
      rcases hC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
      · exact huNB (h ▸ D.boundary.owner_boundary _)
    have h12 : (D.boundary.owner (ownerStep D dp.m dp.a), dp.v) ≠ (dp.v, dp.u) := fun h =>
      hvNB (by have : dp.v = D.boundary.owner (ownerStep D dp.m dp.a) := (congrArg Prod.fst h).symm; exact this ▸ D.boundary.owner_boundary _)
    have h13 : (D.boundary.owner (ownerStep D dp.m dp.a), dp.v) ≠ (dp.u, D.boundary.owner dp.a) := fun h =>
      huNB (by have : dp.u = D.boundary.owner (ownerStep D dp.m dp.a) := (congrArg Prod.fst h).symm; exact this ▸ D.boundary.owner_boundary _)
    have h23 : (dp.v, dp.u) ≠ (dp.u, D.boundary.owner dp.a) := fun h => dp.huv (congrArg Prod.fst h).symm
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinjD h),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hcr
    have hrem_eq : remE = dp.arc := by
      ext j; simp only [remE, arc', dp.hArc_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      let r := (j.val + D.B - dp.a.val) % D.B
      have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hst : ownerStep D r dp.a = j := by
        apply Fin.ext; rw [t4_ownerStep_val]; dsimp [r]; have := dp.a.isLt; have := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show dp.a.val + (j.val + D.B - dp.a.val) = j.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      constructor
      · intro hnot
        have hlt : r < dp.m := by
          by_contra hge; exact hnot ⟨r - dp.m, by omega⟩ (by dsimp [a']; rw [t4_ownerStep_add, show dp.m + (r - dp.m) = r by omega, hst])
        exact ⟨⟨r, hlt⟩, hst⟩
      · rintro ⟨t, rfl⟩ s hs
        dsimp [a'] at hs; rw [t4_ownerStep_add] at hs
        have := t4_ownerStep_eq_iff D dp.a (by omega) (by omega) hs; omega
    have hsum_sec : ∑ j ∈ remE, scaledSectorArea D j =
        (∑ t : Fin dp.m, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val dp.a)))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a))))) / 2 := by
      rw [hrem_eq, dp.hArc_eq, Finset.sum_image (fun _ _ _ _ h => hinjM h), Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [scaledSectorArea_eq_half_cross]
    rw [hcr, hsum_sec]; dsimp only [a']; rw [hsb]; ring
  have hS_ub : (∑ f ∈ dp.faces, scaledFaceArea D f) / upperRadius ^ 2 ≤ ((22 - (mc + Δ) : Nat) : ℝ) * A0 := by
    rw [Finset.sum_div]
    calc ∑ f ∈ dp.faces, scaledFaceArea D f / upperRadius ^ 2
        ≤ ∑ _f ∈ dp.faces, A0 := Finset.sum_le_sum fun f _ => t4_face_area_le_A0 D hT f
      _ = (dp.faces.card : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((22 - (mc + Δ) : Nat) : ℝ) * A0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le) A0_pos.le
  have hLmul := mul_le_mul_of_nonneg_right hL_hi hpsi.1
  have hLgap : L * (∑ j ∈ remE, scaledPolarGap D j) + L * chainPolarSpan D m' a' = L * (2 * Real.pi) := by
    rw [← mul_add, hgap]
  have hcr_div := congrArg (· / upperRadius ^ 2) hcrS
  rw [add_div, div_div, mul_comm (2 : ℝ)] at hcr_div
  let t3 : Int := tip4G0T3 mc
  have hCmp' : ((22 - (mc + Δ) : Nat) : ℝ) * A0 <
      ((17 - (mc + Δ) : Nat) : ℝ) * cOrd + L * (2 * Real.pi) + ((t3 : ℝ) / 1000 - 1600 / 1000) := by
    dsimp only [t3] at hCmp ⊢; push_cast at hCmp ⊢; linarith
  have hrow' : (t3 : ℝ) / 1000 < threeEdgePsi mc (chainPolarSpan D m' a') -
      ((ocGroupLHiK 0 : ℝ) / ocK) * chainPolarSpan D m' a' := hrow
  have hcr_div' : (∑ f ∈ dp.faces, scaledFaceArea D f) / upperRadius ^ 2 =
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      (cross (scaledCenter D (D.boundary.owner a')) (scaledCenter D dp.v) +
       cross (scaledCenter D dp.v) (scaledCenter D dp.u) +
       cross (scaledCenter D dp.u) (scaledCenter D (D.boundary.owner (ownerStep D m' a')))) /
      (2 * upperRadius ^ 2) := by
    rw [hcrS, add_div, div_div, mul_comm (2 : ℝ)]
  linarith [hord_sum, hpsi.2.2.2, hrow', hLmul, hLgap, hcr_div', hS_ub, hCmp']

private lemma t4_raw_ear_cap_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : isRawOOOEars D k) :
    let d := scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k
    0 ≤ d ∧ d ≤ 2 * Real.arcsin (1 / M0) ∧
    earCapFn 0 d ≤ (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
      scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 := by
  intro d
  have hB7 := seven_le_boundary D
  have hgap_eq : d = chainPolarSpan D 2 (boundaryPrev D k) := by
    unfold chainPolarSpan; rw [Fin.sum_univ_two]
    have h1 : ownerStep D 1 (boundaryPrev D k) = k := by simpa [ownerStep] using boundaryNext_prev D k
    dsimp [d]; rw [show ownerStep D 0 (boundaryPrev D k) = boundaryPrev D k from rfl, h1]
  have h2_eq : ownerStep D 2 (boundaryPrev D k) = D.boundary.next k := by
    have := t4_ownerStep_add D 1 1 (boundaryPrev D k)
    have h1 : ownerStep D 1 (boundaryPrev D k) = k := by simpa [ownerStep] using boundaryNext_prev D k
    rw [h1] at this; exact this.symm
  have hd0 : 0 ≤ d := add_nonneg ((lemma_B4_ccw_order D hT.1).2.2.1 _).le ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
  have hid := chainPolarSpan_angle_identity D hT.1 (boundaryPrev D k) (r := 2) (by omega)
  rw [← hgap_eq, h2_eq] at hid
  have hval := rawOOOEars_face_val D hk
  have hne02 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) := fun h => by
    have h1 : ownerStep D 0 (boundaryPrev D k) = ownerStep D 2 (boundaryPrev D k) := by
      rw [h2_eq]; exact D.owner_injective h
    have := t4_ownerStep_eq_iff D (boundaryPrev D k) (by omega) (by omega) h1; omega
  have hadj02 : VoronoiAdjacent D.center (D.boundary.owner (boundaryPrev D k)) (D.boundary.owner (D.boundary.next k)) :=
    adjacent_of_face D (boundaryEdgeFace D k) hne02 (by rw [hval]; simp) (by rw [hval]; simp)
  have hu := upperRadius_pos
  have hM0_pos : 0 < M0 := by
    have hu := upperRadius_pos; have hq := upperRadius_lt_quarter
    unfold M0 Q0; linarith [show (1 : ℝ) < 1 / upperRadius by rw [one_lt_div hu]; linarith]
  set s1 := scaledNormRadius D (D.boundary.owner (boundaryPrev D k))
  set s2 := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
  have hM1 : M0 < s1 := (lemma_B1_radial_band D hT.1 (boundaryPrev D k)).1
  have hM2 : M0 < s2 := (lemma_B1_radial_band D hT.1 (D.boundary.next k)).1
  have hd_ub : d / 2 ≤ Real.pi / 2 := by
    have hub := chainPolarSpan_upper D hT.1 (boundaryPrev D k) 2 (by decide); rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 (boundaryPrev D k)).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 (boundaryPrev D k))).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hα_lt : Real.arcsin upperRadius ≤ 1 / 4 := t4_consts_sound.1.trans (by norm_num [ocAlphaHiK, ocK])
    rw [← hgap_eq] at hub; norm_num at hub; linarith [Real.pi_gt_three]
  have hd_hi : d ≤ 2 * Real.arcsin (1 / M0) := by
    have hlen := (scaled_voronoiAdjacent_length_lt D hT.1 hadj02).le
    have hsq : length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
        (scaledCenter D (D.boundary.owner (boundaryPrev D k)))) ^ 2 / upperRadius ^ 2 =
        (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
      have h1 : length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner (boundaryPrev D k)))) ^ 2 =
          length (scaledCenter D (D.boundary.owner (boundaryPrev D k))) ^ 2 +
          length (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 -
          2 * dot (scaledCenter D (D.boundary.owner (boundaryPrev D k)))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
        rw [length_sq, length_sq, length_sq]; dsimp [sqNorm, vsub, dot]; ring
      rw [h1, hid.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
    have hsin2 : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      have h := Real.cos_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (d / 2)]
    have hlen_sq : length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
        (scaledCenter D (D.boundary.owner (boundaryPrev D k)))) ^ 2 / upperRadius ^ 2 ≤ 4 := by
      have h0 : 0 ≤ length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner (boundaryPrev D k)))) / upperRadius := div_nonneg (length_nonneg _) hu.le
      have hdiv : length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner (boundaryPrev D k)))) / upperRadius ≤ 2 :=
        (div_le_iff₀ hu).mpr hlen
      rw [show _ ^ 2 / upperRadius ^ 2 = (_ / upperRadius) ^ 2 by ring]
      nlinarith [h0, hdiv]
    have hs_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (d / 2) ≤ 1 / M0 := by
      have hP : M0 ^ 2 ≤ s1 * s2 := by nlinarith
      have h1mc : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
      have hss : M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤ 1 := by
        nlinarith [hsq, hlen_sq, hsin2, hP, h1mc, sq_nonneg (s1 - s2)]
      rw [le_div_iff₀ hM0_pos]; nlinarith
    have := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hd_ub] at this; linarith
  have htel := raw_ear_sector_telescope D hT.1 hk
  have hcr : cross (scaledCenter D (D.boundary.owner (boundaryPrev D k)))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) / (2 * upperRadius ^ 2) =
      (1 / 2) * s1 * s2 * Real.sin d := by
    rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  refine ⟨hd0, hd_hi, ?_⟩
  unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero]
  rw [htel, div_div, show (2 : ℝ) * upperRadius ^ 2 = 2 * upperRadius ^ 2 from rfl, hcr]
  have hP : M0 ^ 2 ≤ s1 * s2 := by nlinarith
  have hPm := mul_le_mul_of_nonneg_right hP hsin_nn
  linarith

private lemma t4_sqDist_div_eq (p q : Point) (u : ℝ) :
    (length (vsub q p) / u) ^ 2 = sqDist p q / u ^ 2 := by
  rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring

/-- On `m = 30, B = 17` with a double-pocket edge (`doublePocketCount D = 1`),
no single-pocket pure-shell tip has fan degree `4`. -/
theorem b17_c2_one_maxTipFanDegree_le_three (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hc2 : doublePocketCount D = 1) :
    maxTipFanDegree D ≤ 3 := by
  by_contra hgt
  obtain ⟨tp⟩ := tip4_extract D hT hm30 (Or.inl hB17) hgt
  obtain ⟨dp⟩ := t4_dp_cap_extract D hT (by omega)
  have hm9 : dp.m ≤ 9 := t4_dp_m_le_nine D hT hm30 hB17 dp
  have hB7 := seven_le_boundary D
  have hClean_le2 : CleanSingleEarLayout D ∧ singleEarCount D ≤ 2 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, _, hB⟩ | ⟨hB18, _, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
      exact ⟨hCl, he⟩
    · omega
  obtain ⟨hClean, he1_le2⟩ := hClean_le2
  have htip_pure : tp.tip ∈ pureShellSites D := (Finset.mem_filter.mp tp.htip).1
  have htip_sh : tp.tip ∈ ShellSites D := (Finset.mem_filter.mp htip_pure).1
  have htip_not_dpF : ∀ f ∈ dp.faces, tp.tip ∉ f.val := fun f hf htf => by
    have hsub := dp.hFaces_sub f hf htf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with ⟨t, ht⟩ | hv | hu | hs2 | hs1
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (ht ▸ D.boundary.owner_boundary _) htip_sh
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp dp.hv_ds
      exact (Finset.mem_filter.mp htip_pure).2 z hzD (hv ▸ hadj)
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp dp.hu_ds
      exact (Finset.mem_filter.mp htip_pure).2 z hzD (hu ▸ hadj)
    · exact (Finset.mem_filter.mp tp.htip).2 dp.s₂ dp.hs2_pure (hs2 ▸ dp.hadj_s)
    · exact (Finset.mem_filter.mp tp.htip).2 dp.s₁ dp.hs1_pure (hs1 ▸ dp.hadj_s.symm)
  have hDisjF_tp_dp : Disjoint tp.faces dp.faces :=
    Finset.disjoint_left.mpr fun f h1 h2 => htip_not_dpF f h2 (tp.hFaces_has_tip f h1)
  have hDisjA_tp_dp : Disjoint tp.arc dp.arc := Finset.disjoint_left.mpr fun j h1 h2 => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rwa [dp.hArc_eq] at h2)
    exact Finset.disjoint_left.mp hDisjF_tp_dp (by rw [tp.hFaces_eq]; exact Finset.mem_image.mpr ⟨_, h1, rfl⟩) (dp.hArc_in t)
  have hdp_out : ∀ j : Fin D.B, j ∉ dp.arc → boundaryEdgeFace D j ∉ dp.faces := fun j hj => by
    let r := (j.val + D.B - dp.a.val) % D.B
    have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hst : ownerStep D r dp.a = j := by
      apply Fin.ext; rw [t4_ownerStep_val]; dsimp [r]; have := dp.a.isLt; have := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show dp.a.val + (j.val + D.B - dp.a.val) = j.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hge : dp.m ≤ r := by
      by_contra hlt; exact hj (by rw [dp.hArc_eq]; exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, hst⟩)
    have h := dp.hOut_not ⟨r - dp.m, by omega⟩
    rwa [show dp.m + (r - dp.m) = r by omega, hst] at h
  let remEars : Finset (Fin D.B) := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp.faces)
  let eR : ℕ := remEars.card
  have heR_le2 : eR ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans he1_le2
  let earE (k : Fin D.B) : Finset (Fin D.B) := {boundaryPrev D k, k}
  have hearE_eq : ∀ k ∈ singleEarIndices D, earOwnedEdges D k = earE k := fun k hk => by
    have hnq := (Finset.mem_filter.mp hk).2.2
    unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isQuadCap at hnq; push Not at hnq
    unfold earOwnedEdges; rw [ite_eq_right hnq.1, ite_eq_right hnq.2]
  have hear_disj_pair : ∀ k1 ∈ remEars, ∀ k2 ∈ remEars, k1 ≠ k2 → Disjoint (earE k1) (earE k2) := by
    intro k1 hk1 k2 hk2 hne
    have hraw1 : isRawOOOEars D k1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).1).2.1
    have hraw2 : isRawOOOEars D k2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2.1
    have hno_step : ∀ {p q : Fin D.B}, isRawOOOEars D p → isRawOOOEars D q → p = boundaryPrev D q → False := by
      intro p q hp hq heq
      have hfpeq : boundaryEdgeFace D p = boundaryEdgeFace D q := by rw [heq]; exact hq
      have hsub : ({D.boundary.owner (boundaryPrev D p), D.boundary.owner p, D.boundary.owner q, D.boundary.owner (D.boundary.next q)} : Finset _) ⊆
          (boundaryEdgeFace D q).val := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · rw [← hfpeq, rawOOOEars_face_val D hp]; simp
        · rw [← hfpeq, rawOOOEars_face_val D hp]; simp
        · rw [rawOOOEars_face_val D hq]; simp
        · rw [rawOOOEars_face_val D hq]; simp
      have h4 : 4 ≤ (boundaryEdgeFace D q).val.card := by
        have h3 : (Finset.univ.image (fun t : Fin 4 => D.boundary.owner (ownerStep D t.val (boundaryPrev D p)))).card = 4 := by
          rw [Finset.card_image_of_injOn (fun i _ j _ h =>
            Fin.ext (t4_ownerStep_eq_iff D (boundaryPrev D p) (by omega) (by omega) (D.owner_injective h)))]
          simp
        have hsub' : Finset.univ.image (fun t : Fin 4 => D.boundary.owner (ownerStep D t.val (boundaryPrev D p))) ⊆
            (boundaryEdgeFace D q).val := by
          intro w hw; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
          have hp_eq : ownerStep D 1 (boundaryPrev D p) = p := by simpa [ownerStep] using boundaryNext_prev D p
          have hq_eq : ownerStep D 2 (boundaryPrev D p) = q := by
            rw [show 2 = 1 + 1 by rfl, ← t4_ownerStep_add, hp_eq]; simpa [ownerStep, heq] using boundaryNext_prev D q
          have hn_eq : ownerStep D 3 (boundaryPrev D p) = D.boundary.next q := by
            rw [show 3 = 2 + 1 by rfl, ← t4_ownerStep_add, hq_eq]; rfl
          fin_cases t
          · exact hsub (by simp [ownerStep])
          · exact hsub (by simp [hp_eq])
          · exact hsub (by simp [hq_eq])
          · exact hsub (by simp [hn_eq])
        calc 4 = (Finset.univ.image (fun t : Fin 4 => D.boundary.owner (ownerStep D t.val (boundaryPrev D p)))).card := h3.symm
          _ ≤ (boundaryEdgeFace D q).val.card := Finset.card_le_card hsub'
      have hcard3 : (boundaryEdgeFace D q).val.card = 3 := by
        rw [rawOOOEars_face_val D hq]
        have h1 : D.boundary.owner (boundaryPrev D q) ≠ D.boundary.owner q := fun h =>
          t4_boundary_next_ne_self D (boundaryPrev D q) (by rw [boundaryNext_prev]; exact (D.owner_injective h).symm)
        have h2 : D.boundary.owner (boundaryPrev D q) ≠ D.boundary.owner (D.boundary.next q) := fun h =>
          t4_boundary_next2_ne_self D (boundaryPrev D q) (by
            have : D.boundary.next (D.boundary.next (boundaryPrev D q)) = D.boundary.next q := by rw [boundaryNext_prev]
            rw [this]; exact (D.owner_injective h).symm)
        have h3 : D.boundary.owner q ≠ D.boundary.owner (D.boundary.next q) :=
          D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) q
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      omega
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
    simp only [earE, Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    rcases hj1 with rfl | rfl <;> rcases hj2 with heq | heq
    · have : k1 = k2 := by rw [← boundaryNext_prev D k1, heq, boundaryNext_prev]
      exact hne this
    · exact hno_step hraw2 hraw1 heq.symm
    · exact hno_step hraw1 hraw2 heq
    · exact hne heq
  have hear_not_tp : ∀ k ∈ remEars, Disjoint tp.arc (earE k) := fun k hk => by
    have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
    refine Finset.disjoint_left.mpr fun j h1 h2 => tp.hArc_not_ooo j h1 ?_
    simp only [earE, Finset.mem_insert, Finset.mem_singleton] at h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsp := boundaryEdgeApex_spec D j
    have hfv : (boundaryEdgeFace D j).val = {D.boundary.owner (boundaryPrev D k), D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
      rcases h2 with rfl | rfl
      · rw [hraw]; exact rawOOOEars_face_val D hraw
      · exact rawOOOEars_face_val D hraw
    have hm := hsp.1; rw [hfv] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> (unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [h]; exact D.boundary.owner_boundary _)
  have hear_not_dp : ∀ k ∈ remEars, Disjoint dp.arc (earE k) := fun k hk => by
    have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
    have hnotF := (Finset.mem_filter.mp hk).2
    refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (by rwa [dp.hArc_eq] at h1)
    have hfIn := dp.hArc_in t
    simp only [earE, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with heq | heq
    · rw [heq, hraw] at hfIn; exact hnotF hfIn
    · rw [heq] at hfIn; exact hnotF hfIn
  let remEarEdges : Finset (Fin D.B) := remEars.biUnion earE
  let remEarFaces : Finset D.Face := remEars.image (boundaryEdgeFace D)
  have hremEarEdges_card : remEarEdges.card = 2 * eR := by
    dsimp [remEarEdges]
    rw [Finset.card_biUnion (fun k1 h1 k2 h2 hne => hear_disj_pair k1 h1 k2 h2 hne)]
    have h2 : ∀ k ∈ remEars, (earE k).card = 2 := fun k _ => by
      dsimp [earE]; refine Finset.card_pair fun h => t4_boundary_next_ne_self D (boundaryPrev D k) (by rw [boundaryNext_prev, h])
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hearF_inj : Set.InjOn (boundaryEdgeFace D) (remEars : Set (Fin D.B)) := fun k1 hk1 k2 hk2 hfeq => by
    by_contra hne
    have hraw1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).1).2.1
    have hraw2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2.1
    have hval := (rawOOOEars_face_val D hraw1).symm.trans ((congrArg Subtype.val hfeq).trans (rawOOOEars_face_val D hraw2))
    have hsub : ∀ j ∈ earE k1, D.boundary.owner j ∈ ({D.boundary.owner (boundaryPrev D k2), D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) :=
      fun j hj => by
        rw [← hval]; simp only [earE, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> tauto
    have h1 := hsub k1 (by simp [earE])
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact Finset.disjoint_left.mp (hear_disj_pair k1 hk1 k2 hk2 hne)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self k1))
        (Finset.mem_insert.mpr (Or.inl (D.owner_injective h)))
    · exact hne (D.owner_injective h)
    · have hk1_eq : k1 = D.boundary.next k2 := D.owner_injective h
      have hp : boundaryPrev D k1 = k2 := by rw [hk1_eq, boundaryPrev_next]
      exact Finset.disjoint_left.mp (hear_disj_pair k1 hk1 k2 hk2 hne)
        (Finset.mem_insert.mpr (Or.inl hp.symm))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self k2))
  have hremEarFaces_card : remEarFaces.card = eR := by
    dsimp [remEarFaces]; rw [Finset.card_image_of_injOn hearF_inj]
  have hdisjF_tp_ear : Disjoint tp.faces remEarFaces := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
    have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
    have htf := tp.hFaces_has_tip _ h1
    rw [rawOOOEars_face_val D hraw] at htf
    simp only [Finset.mem_insert, Finset.mem_singleton] at htf
    rcases htf with h | h | h <;> exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) htip_sh
  have hdisjF_dp_ear : Disjoint dp.faces remEarFaces := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_filter.mp hk).2 h1
  have hdisjE_tpd_ear : Disjoint (tp.arc ∪ dp.arc) remEarEdges := Finset.disjoint_left.mpr fun j h1 h2 => by
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp h2
    rcases Finset.mem_union.mp h1 with ht | hd
    · exact Finset.disjoint_left.mp (hear_not_tp k hk) ht hjk
    · exact Finset.disjoint_left.mp (hear_not_dp k hk) hd hjk
  let remE : Finset (Fin D.B) := Finset.univ \ (tp.arc ∪ dp.arc ∪ remEarEdges)
  let Fout : Finset D.Face := Finset.univ \ (tp.faces ∪ dp.faces ∪ remEarFaces)
  let mc := min dp.m 6
  let Δ := dp.m - mc
  have hmc1 : 1 ≤ mc := by have := dp.hm1; omega
  have hmc6 : mc ≤ 6 := min_le_right _ _
  have hremE_card : remE.card + Δ = 13 - mc - 2 * eR := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (tp.arc ∪ dp.arc ∪ remEarEdges))
    rw [Finset.card_union_of_disjoint hdisjE_tpd_ear, Finset.card_union_of_disjoint hDisjA_tp_dp,
      tp.hArc_card, dp.hArc_card, hremEarEdges_card, Finset.card_univ, Fintype.card_fin] at h
    dsimp [remE]; omega
  have hF_tot : D.faces.card = 41 := by
    have he := face_count_euler D; have hBc := BoundarySites_card D; omega
  have hFout_card : Fout.card + Δ ≤ 32 - mc := by
    have hdisjF : Disjoint (tp.faces ∪ dp.faces) remEarFaces := Finset.disjoint_union_left.mpr ⟨hdisjF_tp_ear, hdisjF_dp_ear⟩
    have h : Fout.card + (tp.faces ∪ dp.faces ∪ remEarFaces).card = (Finset.univ : Finset D.Face).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (tp.faces ∪ dp.faces ∪ remEarFaces))
    rw [Finset.card_union_of_disjoint hdisjF, Finset.card_union_of_disjoint hDisjF_tp_dp,
      tp.hFaces_card, hremEarFaces_card, Finset.card_univ] at h
    have hfc : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
    rw [hfc, hF_tot] at h
    have := dp.hFaces_card; omega
  have hremE_bEF_in : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout := fun j hj => by
    have hnot : j ∉ tp.arc ∪ dp.arc ∪ remEarEdges := (Finset.mem_sdiff.mp hj).2
    have hnt : j ∉ tp.arc := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnd : j ∉ dp.arc := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hne : j ∉ remEarEdges := fun h => hnot (Finset.mem_union_right _ h)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨?_, hdp_out j hnd⟩, ?_⟩
    · intro hf; obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp (by rwa [tp.hFaces_eq] at hf)
      rw [tp.hArc_eq] at hj'
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hj'
      have hfv := boundaryEdgeFace_val D (ownerStep D t'.val tp.a); rw [tp.hall t'] at hfv
      have h1 : D.boundary.owner j ∈ ({D.boundary.owner (ownerStep D t'.val tp.a), D.boundary.owner (D.boundary.next (ownerStep D t'.val tp.a)), tp.tip} : Finset _) := by
        rw [← hfv, heq]; exact boundaryEdgeFace_mem_left D j
      have h2 : D.boundary.owner (D.boundary.next j) ∈ ({D.boundary.owner (ownerStep D t'.val tp.a), D.boundary.owner (D.boundary.next (ownerStep D t'.val tp.a)), tp.tip} : Finset _) := by
        rw [← hfv, heq]; exact boundaryEdgeFace_mem_right D j
      have htb : ∀ k : Fin D.B, D.boundary.owner k ≠ tp.tip := fun k h =>
        Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) htip_sh
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1
      · exact hnt (by rw [D.owner_injective h1, tp.hArc_eq]; exact Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩)
      · rcases h2 with h2 | h2 | h2
        · exact t4_boundary_next2_ne_self D (ownerStep D t'.val tp.a) (by rw [← D.owner_injective h1]; exact D.owner_injective h2)
        · exact t4_boundary_next_ne_self D (ownerStep D t'.val tp.a) ((D.owner_injective h1).symm.trans (D.boundary.next_injective (D.owner_injective h2)))
        · exact htb _ h2
      · exact htb _ h1
    · intro hf; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hf
      have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
      have hfv := rawOOOEars_face_val D hraw
      have h1 : D.boundary.owner j ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
        rw [← hfv, heq]; exact boundaryEdgeFace_mem_left D j
      have h2 : D.boundary.owner (D.boundary.next j) ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
        rw [← hfv, heq]; exact boundaryEdgeFace_mem_right D j
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1
      · exact hne (Finset.mem_biUnion.mpr ⟨k, hk, by simp [earE, D.owner_injective h1]⟩)
      · exact hne (Finset.mem_biUnion.mpr ⟨k, hk, by simp [earE, D.owner_injective h1]⟩)
      · have hj_eq : j = D.boundary.next k := D.owner_injective h1
        rcases h2 with h2 | h2 | h2
        · have h3 : ownerStep D 3 (boundaryPrev D k) = ownerStep D 0 (boundaryPrev D k) := by
            have hs : ownerStep D 3 (boundaryPrev D k) = D.boundary.next j := by
              rw [show 3 = 1 + 1 + 1 by rfl, ← t4_ownerStep_add, ← t4_ownerStep_add]
              simp only [ownerStep, Function.iterate_one]; rw [boundaryNext_prev, hj_eq]
            rw [hs]; exact D.owner_injective h2
          have := t4_ownerStep_eq_iff D (boundaryPrev D k) (by omega) (by omega) h3; omega
        · exact t4_boundary_next2_ne_self D k (by rw [← hj_eq]; exact D.owner_injective h2)
        · exact t4_boundary_next_ne_self D k (hj_eq.symm.trans (D.boundary.next_injective (D.owner_injective h2)))
  have hremE_inj : Set.InjOn (boundaryEdgeFace D) (remE : Set (Fin D.B)) := fun j1 hj1 j2 hj2 heq => by
    by_contra hne
    have hnot1 : j1 ∉ tp.arc ∪ dp.arc ∪ remEarEdges := (Finset.mem_sdiff.mp hj1).2
    have hnd1 : j1 ∉ dp.arc := fun h => hnot1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hner1 : j1 ∉ remEarEdges := fun h => hnot1 (Finset.mem_union_right _ h)
    have hooo1 : j1 ∈ oooBoundaryEdges D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : D.boundary.owner j2 ∈ (boundaryEdgeFace D j1).val := heq ▸ boundaryEdgeFace_mem_left D j2
      have h2 : D.boundary.owner (D.boundary.next j2) ∈ (boundaryEdgeFace D j1).val := heq ▸ boundaryEdgeFace_mem_right D j2
      rw [boundaryEdgeFace_val D j1] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1
      · exact (hne (D.owner_injective h1).symm).elim
      · have hj2 : j2 = D.boundary.next j1 := D.owner_injective h1
        rcases h2 with h2 | h2 | h2
        · exact (t4_boundary_next2_ne_self D j1 (by rw [← hj2]; exact D.owner_injective h2)).elim
        · exact (t4_boundary_next_ne_self D j1 (hj2.symm.trans (D.boundary.next_injective (D.owner_injective h2)))).elim
        · exact by unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [← h2]; exact D.boundary.owner_boundary _
      · exact by unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [← h1]; exact D.boundary.owner_boundary _
    rw [hClean.1] at hooo1
    obtain ⟨k1, hk1, hjk1⟩ := Finset.mem_biUnion.mp hooo1
    rw [hearE_eq k1 hk1] at hjk1
    have hraw1 := (Finset.mem_filter.mp hk1).2.1
    have hk1_not : boundaryEdgeFace D k1 ∉ dp.faces := by
      have hfeq : boundaryEdgeFace D j1 = boundaryEdgeFace D k1 := by
        simp only [earE, Finset.mem_insert, Finset.mem_singleton] at hjk1
        rcases hjk1 with rfl | rfl <;> [exact hraw1; rfl]
      rw [← hfeq]; exact hdp_out j1 hnd1
    exact hner1 (Finset.mem_biUnion.mpr ⟨k1, Finset.mem_filter.mpr ⟨hk1, hk1_not⟩, hjk1⟩)
  have hg2_in_Fout : dp.g2 ∈ Fout := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, not_or]
    obtain ⟨z, hzD, hzg⟩ := dp.hg2_deep
    refine ⟨⟨fun hf => ?_, dp.hg2_not_in⟩, fun hf => ?_⟩
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (by rwa [tp.hFaces_eq] at hf)
      rw [tp.hArc_eq] at hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hfv := boundaryEdgeFace_val D (ownerStep D t.val tp.a); rw [tp.hall t] at hfv
      rw [← heq, hfv] at hzg; simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
      rcases hzg with h | h | h
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ htip_sh) hzD
    · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hf
      have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
      rw [← heq, rawOOOEars_face_val D hraw] at hzg; simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
      rcases hzg with h | h | h <;> exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD
  have hg2_not_img : dp.g2 ∉ remE.image (boundaryEdgeFace D) := fun h => by
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h
    obtain ⟨z, hzD, hzg⟩ := dp.hg2_deep
    have hsub : ({dp.u, dp.v, z} : Finset _) ⊆ dp.g2.val := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> [exact dp.hg2_u; exact dp.hg2_v; exact hzg]
    have hc3 : 3 ≤ ({dp.u, dp.v, z} : Finset _).card := by
      have hu_n : dp.u ∉ ({dp.v, z} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨dp.huv, fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp dp.hu_ds).1 (h ▸ hzD)⟩
      have hv_n : dp.v ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp dp.hv_ds).1 (h ▸ hzD)
      rw [Finset.card_insert_of_notMem hu_n, Finset.card_pair hv_n]
    have hg2_eq : dp.g2.val = {dp.u, dp.v, z} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [t4_face_card_three D dp.g2]; exact hc3)).symm
    have hbm : D.boundary.owner j ∈ ({dp.u, dp.v, z} : Finset _) := by rw [← hg2_eq, ← heq]; exact boundaryEdgeFace_mem_left D j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
    rcases hbm with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary j) (h ▸ (Finset.mem_filter.mp dp.hu_ds).1)
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary j) (h ▸ (Finset.mem_filter.mp dp.hv_ds).1)
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary j) (h ▸ hzD)
  have hchk := checkTip4B17_m_ok mc hmc1 hmc6 eR heR_le2
  obtain ⟨L, cOrd, hL_hi, hc_hi, hCmp, hOrd⟩ := t4_ordLine_sound D hT (Or.inr rfl) hchk
  have hT_cap := t4_g1_2_4_bound tp.hd0 tp.hDom
  have hdp_psi := t4_threeEdge_psi_ss D hT dp.a dp.hm1 hm9 dp.hmB dp.hadj1 dp.hadj2 dp.hadj3
  obtain ⟨t3, ht3_lk, hD_cap⟩ : ∃ t3 : Int, ocLookupTgt 1 3 mc = some t3 ∧
      (t3 : ℝ) / 1000 < threeEdgePsi mc (chainPolarSpan D dp.m dp.a) -
        ((ocGroupLHiK 1 : ℝ) / ocK) * chainPolarSpan D dp.m dp.a := by
    have hex : ∃ t3 : Int, ocLookupTgt 1 3 mc = some t3 := by
      interval_cases mc
      · exact ⟨-7592, by decide⟩
      · exact ⟨-10697, by decide⟩
      · exact ⟨-14397, by decide⟩
      · exact ⟨-18059, by decide⟩
      · exact ⟨-21195, by decide⟩
      · exact ⟨-21587, by decide⟩
    obtain ⟨t3, ht3⟩ := hex
    refine ⟨t3, ht3, ?_⟩
    have h := t4_ocCapLower_of_group (gid := 1) (ck := 3) (m := mc) (tgtMilli := t3)
      (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hmc1) ht3 hdp_psi.1
      ⟨by intro hc; rcases hc with hc | hc <;> omega, by intro hc; omega, fun _ => ⟨hdp_psi.2.1, hdp_psi.2.2.1⟩⟩
    simpa [ocCapFn] using h
  have hear_sum : (∑ k ∈ remEars, (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) =
      ∑ j ∈ remEarEdges, scaledPolarGap D j := by
    dsimp [remEarEdges]
    rw [Finset.sum_biUnion (fun k1 h1 k2 h2 hne => hear_disj_pair k1 h1 k2 h2 hne)]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp [earE]; exact (Finset.sum_pair fun h => t4_boundary_next_ne_self D (boundaryPrev D k) (by rw [boundaryNext_prev, h])).symm
  have hear_sec : (∑ k ∈ remEars, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k)) =
      ∑ j ∈ remEarEdges, scaledSectorArea D j := by
    dsimp [remEarEdges]
    rw [Finset.sum_biUnion (fun k1 h1 k2 h2 hne => hear_disj_pair k1 h1 k2 h2 hne)]
    refine Finset.sum_congr rfl fun k _ => by
      dsimp [earE]; exact (Finset.sum_pair fun h => t4_boundary_next_ne_self D (boundaryPrev D k) (by rw [boundaryNext_prev, h])).symm
  have hear_fac : (∑ k ∈ remEars, scaledFaceArea D (boundaryEdgeFace D k)) = ∑ f ∈ remEarFaces, scaledFaceArea D f := by
    dsimp [remEarFaces]; exact (Finset.sum_image hearF_inj).symm
  have hear_bound : (eR : ℝ) * ((-4048 : ℝ) / 1000) + L * (∑ j ∈ remEarEdges, scaledPolarGap D j) ≤
      ((∑ j ∈ remEarEdges, scaledSectorArea D j) - ∑ f ∈ remEarFaces, scaledFaceArea D f) / upperRadius ^ 2 := by
    have hsum : ∑ k ∈ remEars, ((-4048 : ℝ) / 1000 + L * (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) ≤
        ∑ k ∈ remEars, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
          scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 :=
      Finset.sum_le_sum fun k hk => by
        have hraw := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1
        have he := t4_raw_ear_cap_zero D hT hraw
        have h02 := t4_g1_0_2_bound he.1 he.2.1
        have hLmul := mul_le_mul_of_nonneg_right hL_hi he.1
        linarith [he.2.2, h02, hLmul]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hear_sum,
      ← Finset.sum_div, Finset.sum_sub_distrib, hear_sec, hear_fac] at hsum
    exact hsum
  have hdp_sumA : ∑ j ∈ dp.arc, scaledPolarGap D j = chainPolarSpan D dp.m dp.a := by
    have hinj : Function.Injective (fun t : Fin dp.m => ownerStep D t.val dp.a) := fun x y h =>
      Fin.ext (t4_ownerStep_eq_iff D dp.a (by have := dp.hmB; omega) (by have := dp.hmB; omega) h)
    rw [dp.hArc_eq, Finset.sum_image (fun _ _ _ _ h => hinj h)]; rfl
  have hdp_area : ((∑ j ∈ dp.arc, scaledSectorArea D j) - ∑ f ∈ dp.faces, scaledFaceArea D f) / upperRadius ^ 2 =
      (cross (scaledCenter D (D.boundary.owner dp.a)) (scaledCenter D dp.u) +
       cross (scaledCenter D dp.u) (scaledCenter D dp.v) +
       cross (scaledCenter D dp.v) (scaledCenter D (D.boundary.owner (ownerStep D dp.m dp.a)))) / (2 * upperRadius ^ 2) := by
    have hcr := t4_cross_sum_of_dir D dp.faces; rw [dp.hDir_eq] at hcr
    have huNB := (mem_interiorSites_iff D dp.u).mp (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hu_ds).1)
    have hvNB := (mem_interiorSites_iff D dp.v).mp (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hv_ds).1)
    have hinj : Function.Injective (fun t : Fin dp.m => ownerStep D t.val dp.a) := fun x y h =>
      Fin.ext (t4_ownerStep_eq_iff D dp.a (by have := dp.hmB; omega) (by have := dp.hmB; omega) h)
    have hinjD : Function.Injective (fun t : Fin dp.m =>
        (D.boundary.owner (ownerStep D t.val dp.a), D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))) :=
      fun _ _ h => hinj (D.owner_injective (congrArg Prod.fst h))
    have hdisj : Disjoint ((Finset.univ : Finset (Fin dp.m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val dp.a), D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))))
        ({(D.boundary.owner (ownerStep D dp.m dp.a), dp.v), (dp.v, dp.u), (dp.u, D.boundary.owner dp.a)} : Finset _) := by
      rw [Finset.disjoint_left]; intro z hA hC; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hC
      rcases hC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
      · exact huNB (h ▸ D.boundary.owner_boundary _)
    have h12 : (D.boundary.owner (ownerStep D dp.m dp.a), dp.v) ≠ (dp.v, dp.u) := fun h =>
      hvNB (by have : dp.v = D.boundary.owner (ownerStep D dp.m dp.a) := (congrArg Prod.fst h).symm; exact this ▸ D.boundary.owner_boundary _)
    have h13 : (D.boundary.owner (ownerStep D dp.m dp.a), dp.v) ≠ (dp.u, D.boundary.owner dp.a) := fun h =>
      huNB (by have : dp.u = D.boundary.owner (ownerStep D dp.m dp.a) := (congrArg Prod.fst h).symm; exact this ▸ D.boundary.owner_boundary _)
    have h23 : (dp.v, dp.u) ≠ (dp.u, D.boundary.owner dp.a) := fun h => dp.huv (congrArg Prod.fst h).symm
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinjD h),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hcr
    have hsum_sec : (∑ j ∈ dp.arc, scaledSectorArea D j) / upperRadius ^ 2 =
        ∑ t : Fin dp.m, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val dp.a)))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))) / (2 * upperRadius ^ 2) := by
      rw [dp.hArc_eq, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [scaledSectorArea_eq_half_cross]; ring
    rw [sub_div, hsum_sec, hcr, div_div, add_div, Finset.sum_div, add_div, add_div]
    generalize (∑ t : Fin dp.m, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val dp.a)))
      (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val dp.a)))) / (2 * upperRadius ^ 2)) = Ssum
    dsimp only [cross]; ring
  have hg2_ub : scaledFaceArea D dp.g2 / upperRadius ^ 2 +
      edgeFaceTax (length (vsub (scaledCenter D dp.v) (scaledCenter D dp.u)) / upperRadius) ≤ A0 := by
    have hsq : (length (vsub (scaledCenter D dp.v) (scaledCenter D dp.u)) / upperRadius) ^ 2 =
        sqDist (scaledCenter D dp.u) (scaledCenter D dp.v) / upperRadius ^ 2 :=
      t4_sqDist_div_eq _ _ _
    have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 dp.g2 dp.huv dp.hg2_u dp.hg2_v
    unfold edgeFaceTax; rw [hsq]; linarith
  have hgap : (∑ j ∈ remE, scaledPolarGap D j) + tp.d + chainPolarSpan D dp.m dp.a +
      (∑ j ∈ remEarEdges, scaledPolarGap D j) = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (tp.arc ∪ dp.arc ∪ remEarEdges) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [hpE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE_tpd_ear,
      Finset.sum_union hDisjA_tp_dp, tp.hSumA, hdp_sumA] at h2pi
    linarith
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      (∑ j ∈ remE, (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2) +
      (remE.card : ℝ) * A0 := by
    have hs := Finset.sum_le_sum (s := remE) fun j _ => by simpa using hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have htel := lemma_B5_area_telescoping D
  have harea_tot : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      ((∑ j ∈ tp.arc, scaledSectorArea D j) - ∑ f ∈ tp.faces, scaledFaceArea D f) / upperRadius ^ 2 +
      ((∑ j ∈ dp.arc, scaledSectorArea D j) - ∑ f ∈ dp.faces, scaledFaceArea D f) / upperRadius ^ 2 +
      ((∑ j ∈ remEarEdges, scaledSectorArea D j) - ∑ f ∈ remEarFaces, scaledFaceArea D f) / upperRadius ^ 2 =
      ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    have hpE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (tp.arc ∪ dp.arc ∪ remEarEdges) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    have hdisjF : Disjoint (tp.faces ∪ dp.faces) remEarFaces := Finset.disjoint_union_left.mpr ⟨hdisjF_tp_ear, hdisjF_dp_ear⟩
    have hpF : (Finset.univ : Finset D.Face) = Fout ∪ (tp.faces ∪ dp.faces ∪ remEarFaces) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [hpE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE_tpd_ear,
      Finset.sum_union hDisjA_tp_dp, hpF, Finset.sum_union disjoint_sdiff_self_left,
      Finset.sum_union hdisjF, Finset.sum_union hDisjF_tp_dp] at htel
    rw [← Finset.sum_div, sub_div, sub_div, sub_div]
    have hdiv := congrArg (· / upperRadius ^ 2) htel
    rw [add_div, add_div, add_div, add_div, add_div, add_div] at hdiv
    linarith
  have hFout_sub : insert dp.g2 (remE.image (boundaryEdgeFace D)) ⊆ Fout :=
    Finset.insert_subset hg2_in_Fout (Finset.image_subset_iff.mpr hremE_bEF_in)
  have hFout_ub : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ j ∈ remE, scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2) +
      edgeFaceTax (length (vsub (scaledCenter D dp.v) (scaledCenter D dp.u)) / upperRadius) +
      (remE.card : ℝ) * A0 ≤ (Fout.card : ℝ) * A0 := by
    let restF := Fout \ insert dp.g2 (remE.image (boundaryEdgeFace D))
    have hpart : Fout = restF ∪ insert dp.g2 (remE.image (boundaryEdgeFace D)) :=
      (Finset.sdiff_union_of_subset hFout_sub).symm
    have hsumF : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ restF, scaledFaceArea D f / upperRadius ^ 2) +
        scaledFaceArea D dp.g2 / upperRadius ^ 2 +
        ∑ j ∈ remE, scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2 := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union disjoint_sdiff_self_left, Finset.sum_insert hg2_not_img,
        Finset.sum_image hremE_inj, add_assoc]
    have hrest_le : (∑ f ∈ restF, scaledFaceArea D f / upperRadius ^ 2) ≤ (restF.card : ℝ) * A0 := by
      calc ∑ f ∈ restF, scaledFaceArea D f / upperRadius ^ 2
          ≤ ∑ _f ∈ restF, A0 := Finset.sum_le_sum fun f _ => t4_face_area_le_A0 D hT f
        _ = (restF.card : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : restF.card + 1 + remE.card = Fout.card := by
      have h := Finset.card_sdiff_add_card_eq_card hFout_sub
      rw [Finset.card_insert_of_notMem hg2_not_img, Finset.card_image_of_injOn hremE_inj] at h
      dsimp [restF]; omega
    have hcardR : (restF.card : ℝ) + 1 + (remE.card : ℝ) = (Fout.card : ℝ) := by exact_mod_cast hcard_eq
    have hcardRA : ((restF.card : ℝ) + 1 + (remE.card : ℝ)) * A0 = (Fout.card : ℝ) * A0 := by rw [hcardR]
    linarith [hsumF, hrest_le, hg2_ub, hcardRA]
  have hLtp := mul_le_mul_of_nonneg_right hL_hi tp.hd0
  have hLdp := mul_le_mul_of_nonneg_right hL_hi hdp_psi.1
  have hLgap : L * (∑ j ∈ remE, scaledPolarGap D j) + L * tp.d + L * chainPolarSpan D dp.m dp.a +
      L * (∑ j ∈ remEarEdges, scaledPolarGap D j) = L * (2 * Real.pi) := by
    rw [← mul_add, ← mul_add, ← mul_add, hgap]
  have hord_re : (∑ j ∈ remE, (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2) =
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 -
      ∑ j ∈ remE, scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2 := by
    rw [Finset.sum_div]; simp_rw [sub_div]; rw [Finset.sum_sub_distrib]
  have hΔ_c : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 := mul_le_mul_of_nonneg_left hc_hi (Nat.cast_nonneg Δ)
  have hremR : (remE.card : ℝ) + (Δ : ℝ) = ((13 - mc - 2 * eR : Nat) : ℝ) := by exact_mod_cast hremE_card
  have hFoutR : (Fout.card : ℝ) + (Δ : ℝ) ≤ ((32 - mc : Nat) : ℝ) := by exact_mod_cast hFout_card
  have hFoutA : ((Fout.card : ℝ) + (Δ : ℝ)) * A0 ≤ ((32 - mc : Nat) : ℝ) * A0 :=
    mul_le_mul_of_nonneg_right hFoutR A0_pos.le
  have hCmp' : ((32 - mc : Nat) : ℝ) * A0 <
      ((13 - mc - 2 * eR : Nat) : ℝ) * cOrd + L * (2 * Real.pi) +
      ((-10444 : ℝ) / 1000 + (t3 : ℝ) / 1000 + (eR : ℝ) * ((-4048 : ℝ) / 1000) + 9 / 50) := by
    have ht : (match ocLookupTgt 1 3 mc with | some v => v | none => 0) = t3 := by rw [ht3_lk]
    rw [ht] at hCmp; push_cast at hCmp; linarith
  have hremC : (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd = ((13 - mc - 2 * eR : Nat) : ℝ) * cOrd := by
    rw [← add_mul, hremR]
  have hFout_split : ((Fout.card : ℝ) + (Δ : ℝ)) * A0 = (Fout.card : ℝ) * A0 + (Δ : ℝ) * A0 := by ring
  linarith [hord_sum, hord_re, tp.hPsi, hT_cap, hdp_psi.2.2.2, hD_cap, hdp_area, hear_bound,
    harea_tot, hFout_ub, hLtp, hLdp, hLgap, hΔ_c, hremC, hFout_split, hFoutA, hCmp']

end

end DiskCovering.N30.Lower.Residual.Frontend.TipFourExclusion
