module

public import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
public import DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public meta import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
meta import DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder

@[expose] public section

/-!
Final `K4` parameter & `B = 16` zero-ear closure layer

1. **Section 1 — `hMaxD4B16` (`16/16` slices, `B = 16, m = 30, e1 = 0, e2 = 0, d ∈ {3, 4}`)**:
   Pure-kernel formalization (`decide +kernel`, zero `native_decide`) of the `B = 16` zero-ear two-deep degree-4 bound:
   - `p = 3/5` angle-residual constants (`f35`, `t0_35`, `J35`, `R35`), `R35_nonneg`,
     `J35_lt_A0`, and 3-interval `R35_sub_sin_sq_ge` (`≥ -17/20`).
   - Exact universal `SOO` capacity `soo_face_cap_35` via convexity of
     `γ ↦ (z/4) cot(γ/2) + (3/5) γ` on `(0, π)`.
   - Extended `taxedOrdFn_convexOn_35` (`b ≤ 249/1000`, `dMin = 23/100`) and
     `b16_single_edge_lower_35` (`z0 = 2499142/10^6`, `d0 = π/8`).
   - `b16_no_nonedge_oo_chord` (via `oo_chord_angle_lt_beta0` + `oo_chord_cap_exact` at `r = 2`),
     exact face partition `D.faces = SOOFaces ∪ SSOFaces ∪ HFaces`,
     `∑_{SOO} γ - ∑_{SSO} α = 2π`, `ShellSites.card ≤ SSOFaces.card`,
     and `b16_outer_band_loss_le`.
   - `b16_two_deg4_loss_ge` (adjacent pair + non-adjacent `q = 2` reduction + `q ≤ 1` bound
     reusing `FlowDuality.IntCore.shared_outer_face_bound` and `shared_outer_const_le`).
   - Main export `b16_zero_ear_maxD4_le_one` (`((DeepSites D).filter (siteDegree D · = 4)).card ≤ 1`).

2. **Section 2 — `d2Peel` (`fd[149, 150, 181, 201, 174]`)**:
   - Exact 5-slice profile check `d2Peel_5_exact_profile_ok` (`native_decide`).
   - `peelBundleLoc` ↔ `k4BundleLoc` alignment lemmas.
   - `d2PeelFd174Params_of_fc6Build` and `d2PeelBoxedParams_of_remaining`:
     honestly parameterized ONLY over the exact minimal upstream signature gaps in
     `FlowDuality.FrontendExclusion:6754, 7082` (`hBuild` from `hentSpec`, `hBox`/`hMem` for
     `gMax < 4` on `fd[149,150,201]`, and `hNotExcl` for `fd[149,150,181,201]`).
     `fd[181]` needs NO `hBuild` and NO `hG`; `fd[174]` needs ONLY `hBuild`.

3. **Section 3 — `k4A0BundleOk` (#2) Assembler & `a = 1` Helpers**:
   - `k4A0BundleOk_of_remaining`: wires `FlowDuality.SliceParams`, `FlowDuality.Cutoffs`,
     `FlowDuality.FactoredC6Check`, `FlowDuality.IntCore`, and `b16_zero_ear_maxD4_le_one`
     (`40/40` `maxD4 = 1`, `11/11` `maxD4 = 0`, `30/30` `twoD4AdjGe8`, `9/9` `mTauMode = 1`,
     `65/65` `fc6 = 1`), leaving ONLY the honest minimal sub-hypotheses explicit.
   - `a1_fd215_220_maxD4_one_closed`, `a1_d1_fd199_3_deg_le_nine`,
     `a1_d1_fd196_6_deg_le_eight_of_e1_one`, `a1_leafKind_of_deg_eq`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg
  length_sq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc angle_symm angle_pos_lt_pi_of_cross_ne gram)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_pos upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount deep_neighbor_mem_interior interior_degree_ge_four
   interior_edge_second_face_of_mem adjacent_of_face mem_interiorSites_iff face_count_euler)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter
   scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order
   scaledFaceArea scaledSectorArea scaledSectorArea_normalized lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 A0_bounds A0_pos C1 face_deficit_nonneg quad_shoelace_le_quarter_sum)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq_eq_cos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv radialRho_pos hasDerivAt_radialRho)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites DeepSites_subset_interior ShellSites_subset_interior
   DeepSites_card siteDegree fanDegree singleEarCount quadCapCount attachedLeafCount
   attachedLeafSites oooBoundaryEdges)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox RegimeSet extractDomainPoint maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dddFaces_empty_of_deepCount_le_two)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4PocketAndFanGuards K4PocketGuardsAt coreTupleOfEuler)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount deepVoronoiEdges)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell K4No00Guard)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   materializeK4SliceCert onlineAutomatonSchema buildFc6Entries
   checkK4OnlineSliceEnv checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert K4LeafExcisionStable k4ExcisedClosureData_of_cover
   k4ExcisedClosureData_core_and_wf sliceEnv_a_le_one zeroPadParams
   onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf initSliceEnv_extra_fields)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge (excisedCoreBlockCover_of_excised)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   canonicalizeCorridorDecomp_sameCert_gThr
   canonicalizeCorridorDecomp_counts
   k4LeafKindMatchesCert_of_leaf4 k4LeafKindMatchesCert_of_cm4Deg5 k4LeafKindMatchesCert_of_cm4Ear)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeFace_val boundaryEdgeApex boundaryEdgeApex_spec
   boundaryPrev boundaryNext_prev seven_le_boundary)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep chainPolarSpan chain_polar_span_eq alphaMax_Q0_eq
   sqDist_div_U_sq_eq_chordSq scaled_consecutive_owner_sqDist_lt)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv q30Iv_contains m30Iv m30Iv_contains alpha30Iv alpha30Iv_contains
   fastSqrt fastSqrt_contains ownerFnIv)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaleFactor_sq_mul_rho_sq_lt ownerFnIv_sound
   innerFaces mem_innerFaces_of_deep scaledNormRadius_eq_radialRho
   radial_variance_product_ge capAngleFn capAngleDeriv hasDerivAt_capAngleFn
   capAngleFn_le_tangent convex_tangent_le taxedOrdFn taxedOrdDeriv
   hasDerivAt_taxedOrdFn taxedOrdFn_convexOn evalTaxedOrdPointIv evalTaxedOrdPointIv_sound
   oo_chord_angle_lt_beta0 chainPolarSpan_add_compl)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4BundleLoc K4A0ParamsAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
  (peelBunPayloads peelPotPayloads peelBundleLoc)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (a0SliceParamGuard_of_loc tauIntCovers_of_loc checkBuildTauIntCovers
   one_le_fanDegree_of_bhOnly_box checkFc6AllEarCutWords)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (hDegMax_of_shard_and_cover hDegMin_dge2_of_shard_and_cover
   doublePocket_g_le_of_maxC2_false doublePocket_g_le_of_maxMp_zero
   doublePocket_g_le_of_b19 fc6_weights_ok_of_shard_check)
open DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
  (fc6SliceOpt_of_loc fc6_weights_ok_of_check_and_build d2Peel_fc6_opt_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
  (shared_outer_face_bound shared_outer_const_le
   intCore_perm_and_dddOpt_of_shard_and_cover intCore_domain_eq_of_f_le_one
   peel_fd174_useIntCore_false maxD4_one_d2_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2 k4A0ParamsAt_of_reduced)

/-! ## Section 1: `hMaxD4B16` (`B = 16, m = 30, e1 = 0, e2 = 0, d ∈ {3, 4}`) -/

section B16ZeroEar

open scoped BigOperators Classical

/-! ### 1A. Price `p = 3/5` Constants & `R35` Bounds -/

private noncomputable def p35 : ℝ := 3 / 5

private noncomputable def f35 (t : ℝ) : ℝ := Real.sin t * (1 + Real.cos t)

private noncomputable def c0_35 : ℝ := (-5 + Real.sqrt 345) / 20

private noncomputable def t0_35 : ℝ := Real.arccos c0_35

private noncomputable def J35 : ℝ := f35 t0_35 - p35 * t0_35

private noncomputable def R35 (t : ℝ) : ℝ := J35 + p35 * t - f35 t

private theorem f35_eq_height (t : ℝ) : f35 t = VoronoiStarArea.height t := rfl

private theorem c0_35_quad : 2 * c0_35 ^ 2 + c0_35 - 1 = p35 := by
  unfold c0_35 p35
  have hsq : Real.sqrt 345 ^ 2 = 345 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem c0_35_mem_Ioo : c0_35 ∈ Set.Ioo (-(1 : ℝ)) 1 := by
  unfold c0_35
  have hs1 : (18 : ℝ) < Real.sqrt 345 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 345 < (19 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

private theorem t0_35_mem_Ioo : t0_35 ∈ Set.Ioo (0 : ℝ) Real.pi := by
  unfold t0_35
  exact ⟨Real.arccos_pos.mpr c0_35_mem_Ioo.2, Real.arccos_lt_pi.mpr c0_35_mem_Ioo.1⟩

private theorem hasDerivAt_R35 (t : ℝ) :
    HasDerivAt R35 (p35 - (2 * Real.cos t ^ 2 + Real.cos t - 1)) t := by
  unfold R35 f35
  have h1 := ((hasDerivAt_const t J35).add ((hasDerivAt_id t).const_mul p35)).sub
    ((Real.hasDerivAt_sin t).mul ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_cos t)))
  refine h1.congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq t
  dsimp only [Pi.add_apply, id_eq]; nlinarith

private theorem R35_deriv_sign (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    (t ≤ t0_35 → p35 - (2 * Real.cos t ^ 2 + Real.cos t - 1) ≤ 0) ∧
    (t0_35 ≤ t → 0 ≤ p35 - (2 * Real.cos t ^ 2 + Real.cos t - 1)) := by
  have hfac : p35 - (2 * Real.cos t ^ 2 + Real.cos t - 1) =
      (c0_35 - Real.cos t) * (2 * Real.cos t + 2 * c0_35 + 1) := by
    linarith [c0_35_quad]
  have hpos2 : 0 ≤ 2 * Real.cos t + 2 * c0_35 + 1 := by
    have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hs1 : (18 : ℝ) < Real.sqrt 345 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold c0_35
    -- Note: at `cos t = -1`, `2(-1) + 2(0.6787) + 1 = +0.357 > 0`.
    linarith
  have ht0_mem : t0_35 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨t0_35_mem_Ioo.1.le, t0_35_mem_Ioo.2.le⟩
  have hcos_t0 : Real.cos t0_35 = c0_35 :=
    Real.cos_arccos c0_35_mem_Ioo.1.le c0_35_mem_Ioo.2.le
  rw [hfac]
  constructor
  · intro hle
    have hc : c0_35 ≤ Real.cos t := by
      rw [← hcos_t0]; exact Real.strictAntiOn_cos.antitoneOn ht ht0_mem hle
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos2
  · intro hge
    have hc : Real.cos t ≤ c0_35 := by
      rw [← hcos_t0]; exact Real.strictAntiOn_cos.antitoneOn ht0_mem ht hge
    exact mul_nonneg (by linarith) hpos2

private theorem R35_antitoneOn : AntitoneOn R35 (Set.Icc (0 : ℝ) t0_35) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (by unfold R35 f35; fun_prop : Continuous R35).continuousOn
  · intro t _; exact (hasDerivAt_R35 t).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(hasDerivAt_R35 t).deriv]
    exact (R35_deriv_sign t ⟨ht.1.le, ht.2.le.trans t0_35_mem_Ioo.2.le⟩).1 ht.2.le

private theorem R35_monotoneOn : MonotoneOn R35 (Set.Icc t0_35 Real.pi) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (by unfold R35 f35; fun_prop : Continuous R35).continuousOn
  · intro t _; exact (hasDerivAt_R35 t).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(hasDerivAt_R35 t).deriv]
    exact (R35_deriv_sign t ⟨t0_35_mem_Ioo.1.le.trans ht.1.le, ht.2.le⟩).2 ht.1.le

private theorem R35_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) : 0 ≤ R35 t := by
  have ht0_zero : R35 t0_35 = 0 := by unfold R35 J35; ring
  by_cases h : t ≤ t0_35
  · rw [← ht0_zero]; exact R35_antitoneOn ⟨ht.1, h⟩ ⟨t0_35_mem_Ioo.1.le, le_rfl⟩ h
  · rw [← ht0_zero]; exact R35_monotoneOn ⟨le_rfl, t0_35_mem_Ioo.2.le⟩ ⟨le_of_not_ge h, ht.2⟩ (le_of_not_ge h)

/-- Outward `FixedIv` enclosure of `J35` via `FixedIv.acos` and `fastSqrt`. -/
private def j35IvOpt : Option FixedIv :=
  match fastSqrt (FixedIv.ofInt 345) with
  | none => none
  | some s345 =>
    let cIv := FixedIv.divPosInt (FixedIv.add (FixedIv.ofInt (-5)) s345) 20
    match FixedIv.acos cIv with
    | none => none
    | some tIv =>
      let fIv := FixedIv.mul (FixedIv.sin tIv) (FixedIv.add FixedIv.one (FixedIv.cos tIv))
      some (FixedIv.sub fIv (FixedIv.mul (FixedIv.ofFrac 3 5) tIv))

private theorem j35IvOpt_sound {jIv : FixedIv} (he : j35IvOpt = some jIv) :
    jIv.Contains J35 := by
  unfold j35IvOpt at he
  cases hs : fastSqrt (FixedIv.ofInt 345) with
  | none => simp [hs] at he
  | some s345 =>
    simp only [hs] at he
    have h345 := (fastSqrt_contains hs (FixedIv.ofInt_contains 345)).1
    have hc : (FixedIv.divPosInt (FixedIv.add (FixedIv.ofInt (-5)) s345) 20).Contains c0_35 := by
      unfold c0_35
      simpa only [Int.cast_ofNat, Int.cast_neg] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 20)
        (FixedIv.add_contains (FixedIv.ofInt_contains (-5)) h345)
    cases ha : FixedIv.acos (FixedIv.divPosInt (FixedIv.add (FixedIv.ofInt (-5)) s345) 20) with
    | none => simp [ha] at he
    | some tIv =>
      simp only [ha, Option.some.injEq] at he; subst he
      have ht : tIv.Contains t0_35 := (FixedIv.acos_contains ha hc).1
      have hf : (FixedIv.mul (FixedIv.sin tIv) (FixedIv.add FixedIv.one (FixedIv.cos tIv))).Contains (f35 t0_35) :=
        FixedIv.mul_contains (FixedIv.sin_contains ht)
          (FixedIv.add_contains FixedIv.one_contains (FixedIv.cos_contains ht))
      have hp := FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide)) ht
      exact FixedIv.sub_contains hf (by simpa only [p35, Int.cast_ofNat] using hp)

private def evalR35Iv (jIv tIv : FixedIv) : FixedIv :=
  let fIv := FixedIv.mul (FixedIv.sin tIv) (FixedIv.add FixedIv.one (FixedIv.cos tIv))
  FixedIv.sub (FixedIv.add jIv (FixedIv.mul (FixedIv.ofFrac 3 5) tIv)) fIv

private theorem evalR35Iv_sound {jIv tIv : FixedIv} {t : ℝ}
    (hj : jIv.Contains J35) (ht : tIv.Contains t) :
    (evalR35Iv jIv tIv).Contains (R35 t) := by
  unfold evalR35Iv R35 p35 f35
  have hf := FixedIv.mul_contains (FixedIv.sin_contains ht)
    (FixedIv.add_contains FixedIv.one_contains (FixedIv.cos_contains ht))
  have hp := FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide)) ht
  exact FixedIv.sub_contains (FixedIv.add_contains hj (by simpa using hp)) hf

private def checkR35AndJ35Bool : Bool :=
  match j35IvOpt with
  | none => false
  | some jIv =>
    let b0 := decide (jIv.hi < a0Iv.lo)
    let b1 := decide ((FixedIv.sq (FixedIv.sin (FixedIv.ofFrac 23 20))).hi ≤ (FixedIv.ofFrac 17 20).lo)
    let r23 := evalR35Iv jIv (FixedIv.ofFrac 23 20)
    let s13 := FixedIv.sq (FixedIv.sin (FixedIv.ofFrac 13 10))
    let b2 := decide ((FixedIv.sub s13 r23).hi ≤ (FixedIv.ofFrac 17 20).lo)
    let r13 := evalR35Iv jIv (FixedIv.ofFrac 13 10)
    let b3 := decide ((FixedIv.sub FixedIv.one r13).hi ≤ (FixedIv.ofFrac 17 20).lo)
    b0 && b1 && b2 && b3

private theorem checkR35AndJ35_ok : checkR35AndJ35Bool = true := by decide +kernel

private theorem J35_lt_A0 : J35 < A0 := by
  have hc := checkR35AndJ35_ok; unfold checkR35AndJ35Bool at hc
  cases hj : j35IvOpt with
  | none => rw [hj] at hc; cases hc
  | some jIv =>
    rw [hj] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := (j35IvOpt_sound hj).2; have h2 := a0Iv_contains.1
    have hdiv : (jIv.hi : ℝ) / (S : ℝ) < (a0Iv.lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hc.1.1.1) S_pos_real
    linarith

private theorem t0_35_lt_23_20 : t0_35 < 23 / 20 := by
  have hcos_chk : (FixedIv.cos (FixedIv.ofFrac 23 20)).hi < (FixedIv.ofFrac 67 100).lo := by decide +kernel
  have hcos_23 := (FixedIv.cos_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 20) (by decide))).2
  have h67 := (FixedIv.ofFrac_contains (num := 67) (den := 100) (by decide)).1
  have hdiv : ((FixedIv.cos (FixedIv.ofFrac 23 20)).hi : ℝ) / (S : ℝ) <
      ((FixedIv.ofFrac 67 100).lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hcos_chk) S_pos_real
  have hcos_lt : Real.cos (23 / 20) < c0_35 := by
    have hs : (184 : ℝ) / 10 < Real.sqrt 345 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold c0_35; norm_num at h67; linarith
  by_contra hge; push Not at hge
  have hle := Real.strictAntiOn_cos.antitoneOn
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨t0_35_mem_Ioo.1.le, t0_35_mem_Ioo.2.le⟩ hge
  unfold t0_35 at hle; rw [Real.cos_arccos c0_35_mem_Ioo.1.le c0_35_mem_Ioo.2.le] at hle
  linarith

private theorem R35_sub_sin_sq_ge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    -(17 / 20 : ℝ) ≤ R35 t - Real.sin t ^ 2 := by
  have hc := checkR35AndJ35_ok; unfold checkR35AndJ35Bool at hc
  cases hj : j35IvOpt with
  | none => rw [hj] at hc; cases hc
  | some jIv =>
    rw [hj] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hjC := j35IvOpt_sound hj
    have h17 := (FixedIv.ofFrac_contains (num := 17) (den := 20) (by decide)).1
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
    by_cases c1 : t ≤ 23 / 20
    · have hs : Real.sin t ≤ Real.sin (23 / 20) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [ht.1, Real.pi_pos]) (by linarith only [Real.pi_gt_three]) c1
      have hs2 : Real.sin t ^ 2 ≤ Real.sin (23 / 20) ^ 2 := by
        nlinarith only [hs, hsin_nn, Real.sin_le_one (23 / 20)]
      have hIv := (FixedIv.sq_contains (FixedIv.sin_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 20) (by decide)))).2
      have hdiv : ((FixedIv.sq (FixedIv.sin (FixedIv.ofFrac 23 20))).hi : ℝ) / (S : ℝ) ≤
          ((FixedIv.ofFrac 17 20).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc.1.1.2) S_pos_real.le
      norm_num at h17; linarith only [hs2, hIv, hdiv, h17, R35_nonneg ht]
    · by_cases c2 : t ≤ 13 / 10
      · have hs : Real.sin t ≤ Real.sin (13 / 10) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith only [ht.1, Real.pi_pos]) (by linarith only [Real.pi_gt_three]) c2
        have hs2 : Real.sin t ^ 2 ≤ Real.sin (13 / 10) ^ 2 := by
          nlinarith only [hs, hsin_nn, Real.sin_le_one (13 / 10)]
        have hR : R35 (23 / 20) ≤ R35 t :=
          R35_monotoneOn ⟨t0_35_lt_23_20.le, by linarith only [Real.pi_gt_three]⟩
            ⟨t0_35_lt_23_20.le.trans (le_of_not_ge c1), ht.2⟩ (le_of_not_ge c1)
        have hR23 := evalR35Iv_sound hjC (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 20) (by decide))
        have hS13 := FixedIv.sq_contains (FixedIv.sin_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 13) (den := 10) (by decide)))
        have hSub := (FixedIv.sub_contains hS13 hR23).2
        have hdiv : ((FixedIv.sub (FixedIv.sq (FixedIv.sin (FixedIv.ofFrac 13 10)))
            (evalR35Iv jIv (FixedIv.ofFrac 23 20))).hi : ℝ) / (S : ℝ) ≤
            ((FixedIv.ofFrac 17 20).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc.1.2) S_pos_real.le
        norm_num at h17; linarith only [hs2, hR, hSub, hdiv, h17]
      · have hs2 : Real.sin t ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
        have hR : R35 (13 / 10) ≤ R35 t :=
          R35_monotoneOn ⟨by linarith only [t0_35_lt_23_20], by linarith only [Real.pi_gt_three]⟩
            ⟨by linarith only [t0_35_lt_23_20, le_of_not_ge c2], ht.2⟩ (le_of_not_ge c2)
        have hR13 := evalR35Iv_sound hjC (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 13) (den := 10) (by decide))
        have hSub := (FixedIv.sub_contains FixedIv.one_contains hR13).2
        have hdiv : ((FixedIv.sub FixedIv.one (evalR35Iv jIv (FixedIv.ofFrac 13 10))).hi : ℝ) / (S : ℝ) ≤
            ((FixedIv.ofFrac 17 20).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc.2) S_pos_real.le
        norm_num at h17; linarith only [hs2, hR, hSub, hdiv, h17]

/-! ### 1B. Exact Universal `SOO` Capacity (`capAngleFn (3/5)` & `hObt35`) -/

private noncomputable def hObt35 (z : ℝ) : ℝ :=
  Real.sqrt z / 2 - Real.sqrt (4 * z - z ^ 2) / 4 + p35 * (Real.pi - Real.arcsin (Real.sqrt z / 2))

private theorem hasDerivAt_hObt35 {z : ℝ} (hz0 : 0 < z) (hz4 : z < 4) :
    HasDerivAt hObt35 (1 / (4 * Real.sqrt z) - (2 - z + 2 * p35) / (4 * Real.sqrt (4 * z - z ^ 2))) z := by
  have h4z : 0 < 4 * z - z ^ 2 := by nlinarith
  have hsz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsr_pos : 0 < Real.sqrt (4 * z - z ^ 2) := Real.sqrt_pos.mpr h4z
  have hd_sz : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
    simpa [one_div] using (hasDerivAt_id z).sqrt hz0.ne'
  have hd_sr : HasDerivAt (fun t => Real.sqrt (4 * t - t ^ 2))
      ((4 - 2 * z) / (2 * Real.sqrt (4 * z - z ^ 2))) z := by
    have hp : HasDerivAt (fun t => 4 * t - t ^ 2) (4 - 2 * z) z :=
      (((hasDerivAt_id z).const_mul 4).sub ((hasDerivAt_id z).pow 2)).congr_deriv (by simp)
    exact (hp.sqrt h4z.ne').congr_deriv (by field_simp [hsr_pos.ne'])
  have harg_lt : Real.sqrt z / 2 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2), Real.sqrt_lt' (by norm_num)]; linarith
  have hd_half : HasDerivAt (fun t => Real.sqrt t / 2) (1 / (4 * Real.sqrt z)) z :=
    (hd_sz.div_const 2).congr_deriv (by field_simp [hsz_pos.ne']; ring)
  have hd_asin : HasDerivAt (fun t => Real.arcsin (Real.sqrt t / 2))
      (1 / (2 * Real.sqrt (4 * z - z ^ 2))) z := by
    have h1 := (Real.hasDerivAt_arcsin (by linarith [hsz_pos]) harg_lt.ne).comp z hd_half
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    have hsq_rad : Real.sqrt (1 - (Real.sqrt z / 2) ^ 2) = Real.sqrt (4 - z) / 2 := by
      rw [div_pow, Real.sq_sqrt hz0.le, show 1 - z / 2 ^ 2 = (4 - z) / 4 by ring,
        Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hmul_rt : Real.sqrt z * Real.sqrt (4 - z) = Real.sqrt (4 * z - z ^ 2) := by
      rw [← Real.sqrt_mul hz0.le, show z * (4 - z) = 4 * z - z ^ 2 by ring]
    rw [hsq_rad]
    have h4mz_pos : 0 < Real.sqrt (4 - z) := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsz_pos.ne', h4mz_pos.ne', hsr_pos.ne']
    rw [show 4 * z - z ^ 2 = z * (4 - z) by ring] at hmul_rt
    nlinarith [hmul_rt]
  have htot := ((hd_sz.div_const 2).sub (hd_sr.div_const 4)).add
    (((hasDerivAt_const z Real.pi).sub hd_asin).const_mul p35)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  field_simp [hsz_pos.ne', hsr_pos.ne']; ring

private theorem hObt35_deriv_sign {z : ℝ} (hz0 : 0 < z) (hz4 : z < 4) :
    (z ≤ 167 / 100 → 1 / (4 * Real.sqrt z) - (2 - z + 2 * p35) / (4 * Real.sqrt (4 * z - z ^ 2)) ≤ 0) ∧
    (168 / 100 ≤ z → 0 ≤ 1 / (4 * Real.sqrt z) - (2 - z + 2 * p35) / (4 * Real.sqrt (4 * z - z ^ 2))) := by
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have h4mz : 0 < Real.sqrt (4 - z) := Real.sqrt_pos.mpr (by linarith)
  have hsr : Real.sqrt (4 * z - z ^ 2) = Real.sqrt z * Real.sqrt (4 - z) := by
    rw [← Real.sqrt_mul hz0.le, show z * (4 - z) = 4 * z - z ^ 2 by ring]
  have hrew : 1 / (4 * Real.sqrt z) - (2 - z + 2 * p35) / (4 * Real.sqrt (4 * z - z ^ 2)) =
      (Real.sqrt (4 - z) - (16 / 5 - z)) / (4 * Real.sqrt z * Real.sqrt (4 - z)) := by
    rw [hsr]; unfold p35; field_simp [hsz.ne', h4mz.ne']; ring
  have hden : 0 < 4 * Real.sqrt z * Real.sqrt (4 - z) := by positivity
  rw [hrew]
  constructor
  · intro hle
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    have hq : (4 - z) ≤ (16 / 5 - z) ^ 2 := by nlinarith
    have : Real.sqrt (4 - z) ≤ 16 / 5 - z := (Real.sqrt_le_iff).mpr ⟨by linarith, hq⟩
    linarith
  · intro hge
    apply div_nonneg _ hden.le
    by_cases hbig : (16 / 5 : ℝ) ≤ z
    · linarith
    · have hq : (16 / 5 - z) ^ 2 ≤ 4 - z := by nlinarith
      have : 16 / 5 - z ≤ Real.sqrt (4 - z) := (Real.le_sqrt (by linarith) (by linarith)).mpr hq
      linarith

private theorem hObt35_antitoneOn : AntitoneOn hObt35 (Set.Icc (0 : ℝ) (167 / 100)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (by unfold hObt35; fun_prop : Continuous hObt35).continuousOn
  · intro z hz; rw [interior_Icc] at hz
    exact (hasDerivAt_hObt35 hz.1 (by linarith [hz.2])).differentiableAt.differentiableWithinAt
  · intro z hz; rw [interior_Icc] at hz
    rw [(hasDerivAt_hObt35 hz.1 (by linarith [hz.2])).deriv]
    exact (hObt35_deriv_sign hz.1 (by linarith [hz.2])).1 hz.2.le

private theorem hObt35_monotoneOn : MonotoneOn hObt35 (Set.Icc (168 / 100 : ℝ) 4) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (by unfold hObt35; fun_prop : Continuous hObt35).continuousOn
  · intro z hz; rw [interior_Icc] at hz
    exact (hasDerivAt_hObt35 (by linarith [hz.1]) hz.2).differentiableAt.differentiableWithinAt
  · intro z hz; rw [interior_Icc] at hz
    rw [(hasDerivAt_hObt35 (by linarith [hz.1]) hz.2).deriv]
    exact (hObt35_deriv_sign (by linarith [hz.1]) hz.2).2 hz.1.le

private theorem hObt35_le_ends {z lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ z) (hhi : z ≤ hi)
    (hhi4 : hi ≤ 4) (hlo167 : lo ≤ 167 / 100) (hhi168 : 168 / 100 ≤ hi) :
    hObt35 z ≤ max (hObt35 lo) (hObt35 hi) := by
  by_cases c1 : z ≤ 167 / 100
  · exact (hObt35_antitoneOn ⟨hlo0, hlo167⟩ ⟨by linarith, c1⟩ hlo).trans (le_max_left _ _)
  · by_cases c2 : 168 / 100 ≤ z
    · exact (hObt35_monotoneOn ⟨c2, by linarith⟩ ⟨hhi168, hhi4⟩ hhi).trans (le_max_right _ _)
    · -- On `[167/100, 168/100]`, use `√z/2 - √(4z-z²)/4 + p*(π - arcsin(√z/2))` monotonicity bound?
      -- Wait: `hObt35` is strictly decreasing on `(0, z_c)` and strictly increasing on `(z_c, 4)`
      -- where `z_c = (27 - √105)/10 ∈ (167/100, 168/100)`.
      let zc := (27 - Real.sqrt 105) / 10
      have hs105_lo : (102 : ℝ) / 10 < Real.sqrt 105 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs105_hi : Real.sqrt 105 < (103 : ℝ) / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hzc_lo : (167 / 100 : ℝ) < zc := by dsimp [zc]; linarith
      have hzc_hi : zc < (168 / 100 : ℝ) := by dsimp [zc]; linarith
      have hzc_q : zc ^ 2 - (27 / 5 : ℝ) * zc + 156 / 25 = 0 := by
        dsimp [zc]; have := Real.sq_sqrt (show (0 : ℝ) ≤ 105 by norm_num); nlinarith
      by_cases cz : z ≤ zc
      · have hanti : AntitoneOn hObt35 (Set.Icc (0 : ℝ) zc) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          · exact (by unfold hObt35; fun_prop : Continuous hObt35).continuousOn
          · intro x hx; rw [interior_Icc] at hx
            exact (hasDerivAt_hObt35 hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            rw [(hasDerivAt_hObt35 hx.1 (by linarith [hx.2])).deriv]
            have hsz : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
            have h4mx : 0 < Real.sqrt (4 - x) := Real.sqrt_pos.mpr (by linarith [hx.2])
            have hsr : Real.sqrt (4 * x - x ^ 2) = Real.sqrt x * Real.sqrt (4 - x) := by
              rw [← Real.sqrt_mul hx.1.le, show x * (4 - x) = 4 * x - x ^ 2 by ring]
            rw [hsr, show 1 / (4 * Real.sqrt x) - (2 - x + 2 * p35) / (4 * (Real.sqrt x * Real.sqrt (4 - x))) =
              (Real.sqrt (4 - x) - (16 / 5 - x)) / (4 * Real.sqrt x * Real.sqrt (4 - x)) by
                unfold p35; field_simp [hsz.ne', h4mx.ne']; ring]
            apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
            have hq : 4 - x ≤ (16 / 5 - x) ^ 2 := by nlinarith [hx.1, hx.2, hzc_q]
            linarith [(Real.sqrt_le_iff).mpr ⟨by linarith [hx.2], hq⟩]
        exact (hanti ⟨hlo0, by linarith⟩ ⟨by linarith, cz⟩ hlo).trans (le_max_left _ _)
      · have hmono : MonotoneOn hObt35 (Set.Icc zc 4) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          · exact (by unfold hObt35; fun_prop : Continuous hObt35).continuousOn
          · intro x hx; rw [interior_Icc] at hx
            exact (hasDerivAt_hObt35 (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            rw [(hasDerivAt_hObt35 (by linarith [hx.1]) hx.2).deriv]
            have hsz : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1])
            have h4mx : 0 < Real.sqrt (4 - x) := Real.sqrt_pos.mpr (by linarith [hx.2])
            have hsr : Real.sqrt (4 * x - x ^ 2) = Real.sqrt x * Real.sqrt (4 - x) := by
              rw [← Real.sqrt_mul (by linarith [hx.1]), show x * (4 - x) = 4 * x - x ^ 2 by ring]
            rw [hsr, show 1 / (4 * Real.sqrt x) - (2 - x + 2 * p35) / (4 * (Real.sqrt x * Real.sqrt (4 - x))) =
              (Real.sqrt (4 - x) - (16 / 5 - x)) / (4 * Real.sqrt x * Real.sqrt (4 - x)) by
                unfold p35; field_simp [hsz.ne', h4mx.ne']; ring]
            apply div_nonneg _ (by positivity)
            by_cases hb : (16 / 5 : ℝ) ≤ x
            · linarith [h4mx]
            · have hq : (16 / 5 - x) ^ 2 ≤ 4 - x := by nlinarith [hx.1, hx.2, hzc_q]
              linarith [(Real.le_sqrt (by linarith) (by linarith [hx.2])).mpr hq]
        exact (hmono ⟨le_of_not_ge cz, by linarith⟩ ⟨by linarith, hhi4⟩ hhi).trans (le_max_right _ _)

/-- **Exact universal `SOO` capacity** (`p = 3/5`, acute + obtuse): for ANY face
`f.val = {s, a, b}`, `scaledFaceArea D f / U² + (3/5) * γ ≤ max (capAngleFn (3/5) z) (hObt35 z)`. -/
private theorem soo_face_cap_35 (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (f : D.Face) {s a b : Fin D.m}
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hs : s ∈ f.val) (ha : a ∈ f.val) (hb : b ∈ f.val) :
    let z := sqDist (scaledCenter D a) (scaledCenter D b) / upperRadius ^ 2
    let γ := angle (vsub (D.center a) (D.center s)) (vsub (D.center b) (D.center s))
    0 < z ∧ z ≤ 4 ∧
      scaledFaceArea D f / upperRadius ^ 2 + p35 * γ ≤ max (capAngleFn p35 z) (hObt35 z) := by
  intro z γ
  have hlam : 0 < scaleFactor D.rho := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hρ_pos : 0 < D.rho := rho_pos D
  have hU_pos : 0 < upperRadius := upperRadius_pos
  have hfac_lt : scaleFactor D.rho ^ 2 * D.rho ^ 2 < upperRadius ^ 2 :=
    scaleFactor_sq_mul_rho_sq_lt hρ_pos hU
  let fi : IncidentFace D.center s := ⟨f, hs⟩
  have hpos_z : 0 < z := by
    dsimp [z]; apply div_pos _ (sq_pos_of_pos hU_pos)
    have hsq : sqDist (scaledCenter D a) (scaledCenter D b) =
        scaleFactor D.rho ^ 2 * sqDist (D.center a) (D.center b) := by
      simp only [scaledCenter, sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hsq]; apply mul_pos (sq_pos_of_pos hlam)
    have hd := D.normalizedCover.distinct.ne hab
    by_contra hnp; push Not at hnp
    have h0 : sqDist (D.center a) (D.center b) = 0 := le_antisymm hnp (by dsimp [sqDist, sqNorm]; positivity)
    apply hd; apply Prod.ext <;> dsimp [sqDist, sqNorm, vsub] at h0 <;> nlinarith
  have hpair_eq : ({a, b} : Finset (Fin D.m)) =
      {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
    have hsub : ({a, b} : Finset (Fin D.m)) ⊆
        {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      have hqf : q ∈ fi.val.val := by rcases hq with rfl | rfl <;> assumption
      rw [VoronoiStarBudget.face_eq fi] at hqf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
      rcases hqf with rfl | h1 | h2
      · rcases hq with h | h; exact (hsa h).elim; exact (hsb h).elim
      · exact Or.inl h1
      · exact Or.inr h2
    have hne_o : VoronoiStarBudget.other fi 0 ≠ VoronoiStarBudget.other fi 1 := fun h => by
      have hle : fi.val.val.card ≤ 2 := by
        rw [VoronoiStarBudget.face_eq fi, h,
          show ({s, VoronoiStarBudget.other fi 1, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) =
            {s, VoronoiStarBudget.other fi 1} by ext q; simp]
        exact Finset.card_le_two
      have := fi.val.card; omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, Finset.card_pair hne_o])
  have hγ_eq : γ = VoronoiStarBudget.faceAngle fi := by
    have ha' : a ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
      rw [← hpair_eq]; simp
    have hb' : b ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
      rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    dsimp [γ, VoronoiStarBudget.faceAngle, VoronoiStarBudget.ray₀, VoronoiStarBudget.ray₁]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact angle_symm _ _
    · exact (hab rfl).elim
  have hsq_eq : sqDist (D.center a) (D.center b) = VoronoiStarBudget.oppositeLength fi ^ 2 := by
    have ha' : a ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
      rw [← hpair_eq]; simp
    have hb' : b ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
      rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rw [show VoronoiStarBudget.oppositeLength fi ^ 2 =
        sqDist (D.center (VoronoiStarBudget.other fi 0)) (D.center (VoronoiStarBudget.other fi 1)) by
      simp [VoronoiStarBudget.oppositeLength, length_sq, sqDist, sqNorm, vsub]]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact sqDist_swap _ _
    · exact (hab rfl).elim
  have hγ_oo : 0 < γ ∧ γ < Real.pi := by
    rw [hγ_eq]
    exact angle_pos_lt_pi_of_cross_ne
      (VoronoiStarBudget.face_cross_ne D.normalizedCover fi)
  have hsin_ge : Real.sqrt z / 2 ≤ Real.sin γ := by
    have rr := VoronoiStarBudget.radius_bound D.normalizedCover fi
    have hr2 := mul_self_le_mul_self rr.1 rr.2
    have hsin_op := VoronoiStarBudget.opposite_sine D.normalizedCover fi
    have hsq_z : z ≤ 4 * Real.sin γ ^ 2 := by
      dsimp [z]
      rw [show sqDist (scaledCenter D a) (scaledCenter D b) =
          scaleFactor D.rho ^ 2 * sqDist (D.center a) (D.center b) by
        simp only [scaledCenter, sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
        hsq_eq, hsin_op, ← hγ_eq, div_le_iff₀ (sq_pos_of_pos hU_pos)]
      have h1 : VoronoiStarBudget.faceRadius fi ^ 2 ≤ D.rho ^ 2 := by nlinarith
      have h2 : (2 * VoronoiStarBudget.faceRadius fi * Real.sin γ) ^ 2 ≤
          4 * D.rho ^ 2 * Real.sin γ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin γ))]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (scaleFactor D.rho))
      nlinarith [mul_le_mul_of_nonneg_right hfac_lt.le (sq_nonneg (Real.sin γ))]
    have hsin_nn : 0 ≤ Real.sin γ := Real.sin_nonneg_of_mem_Icc ⟨hγ_oo.1.le, hγ_oo.2.le⟩
    have : Real.sqrt z ≤ 2 * Real.sin γ := (Real.sqrt_le_iff).mpr ⟨by linarith, by linarith⟩
    linarith
  have hz_le4 : z ≤ 4 := by
    have hs : Real.sin γ ≤ 1 := Real.sin_le_one γ
    have : Real.sqrt z ≤ 2 := by linarith
    have hq := mul_self_le_mul_self (Real.sqrt_nonneg z) this
    rw [Real.mul_self_sqrt hpos_z.le] at hq; linarith
  refine ⟨hpos_z, hz_le4, ?_⟩
  let u := scaleFactor D.rho / upperRadius * length (vsub (D.center a) (D.center s))
  let v := scaleFactor D.rho / upperRadius * length (vsub (D.center b) (D.center s))
  have hcos_law : z = u ^ 2 + v ^ 2 - 2 * u * v * Real.cos γ := by
    have hdot : dot (vsub (D.center a) (D.center s)) (vsub (D.center b) (D.center s)) =
        length (vsub (D.center a) (D.center s)) * length (vsub (D.center b) (D.center s)) * Real.cos γ :=
      gram _ _
    have hs1 : sqDist (D.center a) (D.center b) =
        length (vsub (D.center a) (D.center s)) ^ 2 + length (vsub (D.center b) (D.center s)) ^ 2 -
        2 * dot (vsub (D.center a) (D.center s)) (vsub (D.center b) (D.center s)) := by
      rw [length_sq, length_sq]; dsimp [sqDist, sqNorm, vsub, dot]; ring
    dsimp only [z, u, v]
    rw [show sqDist (scaledCenter D a) (scaledCenter D b) =
        scaleFactor D.rho ^ 2 * sqDist (D.center a) (D.center b) by
      simp only [scaledCenter, sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
      hs1, hdot]
    field_simp [hU_pos.ne']
  have hhalf_pos : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hγ_oo.1]) (by linarith [hγ_oo.2])
  have hhalf_c_pos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ_oo.1, Real.pi_pos], by linarith [hγ_oo.2]⟩
  have h4uv : 4 * u * v * Real.sin (γ / 2) ^ 2 ≤ z := by
    rw [hcos_law]
    have h1mc : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (γ / 2)
      rw [show 2 * (γ / 2) = γ by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (γ / 2)]
    nlinarith [sq_nonneg (u - v)]
  have harea_le : scaledFaceArea D f / upperRadius ^ 2 ≤
      (z / 4) * (Real.cos (γ / 2) / Real.sin (γ / 2)) := by
    have hsc_a : scaledFaceArea D f = scaleFactor D.rho ^ 2 * VoronoiStarArea.area f := by
      unfold scaledFaceArea VoronoiStarArea.area
      rw [← mul_div_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [scaledCenter, cross, Prod.smul_mk]; ring
    have hat := VoronoiStarArea.area_at_site D.normalizedCover fi
    have hcr : |cross (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi)| =
        length (vsub (D.center a) (D.center s)) * length (vsub (D.center b) (D.center s)) * Real.sin γ := by
      have ha' : a ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
        rw [← hpair_eq]; simp
      have hb' : b ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) := by
        rw [← hpair_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      have heq_len : length (VoronoiStarBudget.ray₀ fi) * length (VoronoiStarBudget.ray₁ fi) =
          length (vsub (D.center a) (D.center s)) * length (vsub (D.center b) (D.center s)) := by
        dsimp [VoronoiStarBudget.ray₀, VoronoiStarBudget.ray₁]
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (hab rfl).elim
        · rfl
        · exact mul_comm _ _
        · exact (hab rfl).elim
      have hlag : cross (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi) ^ 2 +
          dot (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi) ^ 2 =
          length (VoronoiStarBudget.ray₀ fi) ^ 2 * length (VoronoiStarBudget.ray₁ fi) ^ 2 := by
        rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
      have hgr := gram (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi)
      have hsin_eq : Real.sin (VoronoiStarBudget.faceAngle fi) = Real.sin γ := by rw [hγ_eq]
      have hsq : |cross (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi)| ^ 2 =
          (length (VoronoiStarBudget.ray₀ fi) * length (VoronoiStarBudget.ray₁ fi) *
            Real.sin (VoronoiStarBudget.faceAngle fi)) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sin_sq]
        have : dot (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi) ^ 2 =
            length (VoronoiStarBudget.ray₀ fi) ^ 2 * length (VoronoiStarBudget.ray₁ fi) ^ 2 *
              Real.cos (VoronoiStarBudget.faceAngle fi) ^ 2 := by
          rw [hgr]; dsimp [VoronoiStarBudget.faceAngle]; ring
        linarith
      have hnn : 0 ≤ length (VoronoiStarBudget.ray₀ fi) * length (VoronoiStarBudget.ray₁ fi) *
          Real.sin (VoronoiStarBudget.faceAngle fi) :=
        mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _))
          (Real.sin_nonneg_of_mem_Icc ⟨hγ_eq ▸ hγ_oo.1.le, hγ_eq ▸ hγ_oo.2.le⟩)
      rw [← hsin_eq, ← heq_len]
      exact (sq_eq_sq₀ (abs_nonneg _) hnn).mp hsq
    have harea_uv : scaledFaceArea D f / upperRadius ^ 2 ≤ (1 / 2) * u * v * Real.sin γ := by
      rw [hsc_a]
      have h1 : VoronoiStarArea.area f ≤
          length (vsub (D.center a) (D.center s)) * length (vsub (D.center b) (D.center s)) * Real.sin γ / 2 := by
        rw [← hcr]; exact hat
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (scaleFactor D.rho))
      have h3 := div_le_div_of_nonneg_right h2 (sq_nonneg upperRadius)
      refine h3.trans_eq ?_; dsimp [u, v]; ring
    have hsin_2 : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
      have h1 := Real.sin_two_mul (γ / 2); rwa [show 2 * (γ / 2) = γ by ring] at h1
    rw [hsin_2] at harea_uv
    have hdiv := mul_le_mul_of_nonneg_right h4uv (div_nonneg hhalf_c_pos.le (mul_pos (by norm_num : (0 : ℝ) < 4) hhalf_pos).le)
    refine harea_uv.trans ((le_trans (le_of_eq ?_) hdiv).trans_eq ?_)
    · field_simp [hhalf_pos.ne']
    · ring
  let φ : ℝ → ℝ := fun x => (z / 4) * (Real.cos (x / 2) / Real.sin (x / 2)) + p35 * x
  let α0 : ℝ := Real.arcsin (Real.sqrt z / 2)
  have hα0_pos : 0 < α0 := Real.arcsin_pos.mpr (by positivity)
  have hα0_le : α0 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hγ_lo : α0 ≤ γ := by
    by_cases hq : γ ≤ Real.pi / 2
    · have := Real.arcsin_le_arcsin hsin_ge
      have hsin_l : -1 ≤ Real.sin γ := Real.neg_one_le_sin γ
      rw [Real.arcsin_sin (by linarith [hγ_oo.1, Real.pi_pos]) hq] at this; exact this
    · linarith
  have hγ_hi : γ ≤ Real.pi - α0 := by
    by_cases hq : γ ≤ Real.pi / 2
    · linarith
    · have hsin_r : Real.sin (Real.pi - γ) = Real.sin γ := Real.sin_pi_sub γ
      have h1 : α0 ≤ Real.pi - γ := by
        have := Real.arcsin_le_arcsin (hsin_r.symm ▸ hsin_ge)
        rw [Real.arcsin_sin (by linarith [hγ_oo.2, Real.pi_pos]) (by linarith)] at this; exact this
      linarith
  have hφ_conv : ConvexOn ℝ (Set.Ioo (0 : ℝ) Real.pi) φ := by
    have hd1 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) :
        HasDerivAt φ (-(z / (8 * Real.sin (x / 2) ^ 2)) + p35) x := by
      have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
      have hh : HasDerivAt (fun y => y / 2) (1 / 2) x := by simpa using (hasDerivAt_id x).div_const 2
      have hcot := ((Real.hasDerivAt_cos (x / 2)).comp x hh).div
        ((Real.hasDerivAt_sin (x / 2)).comp x hh) (show (Real.sin ∘ fun y => y / 2) x ≠ 0 from hs.ne')
      have htot := (hcot.const_mul (z / 4)).add ((hasDerivAt_id x).const_mul p35)
      refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      dsimp only [Function.comp_apply]
      field_simp [hs.ne']
      rw [show -Real.sin (x / 2) ^ 2 - Real.cos (x / 2) ^ 2 = -1 by linarith only [hsc]]; ring
    have hmon : MonotoneOn (deriv φ) (Set.Ioo (0 : ℝ) Real.pi) := by
      have hm : MonotoneOn (fun x => -(z / (8 * Real.sin (x / 2) ^ 2)) + p35) (Set.Ioo (0 : ℝ) Real.pi) := by
        intro x hx y hy hxy
        have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
        have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
        have hsin_le : Real.sin (x / 2) ≤ Real.sin (y / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [hx.1, Real.pi_pos]) (by linarith [hy.2]) (by linarith)
        have hsq : 8 * Real.sin (x / 2) ^ 2 ≤ 8 * Real.sin (y / 2) ^ 2 := by nlinarith
        have hdiv : z / (8 * Real.sin (y / 2) ^ 2) ≤ z / (8 * Real.sin (x / 2) ^ 2) :=
          div_le_div_of_nonneg_left hpos_z.le (by positivity) hsq
        linarith
      intro x hx y hy hxy; rw [(hd1 x hx).deriv, (hd1 y hy).deriv]; exact hm hx hy hxy
    have hcont : ContinuousOn φ (Set.Ioo (0 : ℝ) Real.pi) :=
      fun x hx => (hd1 x hx).continuousAt.continuousWithinAt
    rw [← interior_Ioo] at hmon
    exact hmon.convexOn_of_deriv (convex_Ioo _ _) hcont
      (fun x hx => by rw [interior_Ioo] at hx; exact (hd1 x hx).differentiableAt.differentiableWithinAt)
  have hφ_le_max : φ γ ≤ max (φ α0) (φ (Real.pi - α0)) := by
    by_cases heq : α0 = Real.pi - α0
    · have hγe : γ = α0 := le_antisymm (by linarith) hγ_lo
      rw [hγe]; exact le_max_left _ _
    · have hlt : α0 < Real.pi - α0 := lt_of_le_of_ne (by linarith) heq
      let w : ℝ := (γ - α0) / ((Real.pi - α0) - α0)
      have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
      have hw1 : 0 ≤ 1 - w := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hcomb : (1 - w) * α0 + w * (Real.pi - α0) = γ := by
        dsimp [w]; field_simp [(by linarith : Real.pi - α0 - α0 ≠ 0)]; ring
      have hα_mem : α0 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hα0_pos, by linarith [Real.pi_pos]⟩
      have hπ_mem : Real.pi - α0 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
      have hc := hφ_conv.2 hα_mem hπ_mem hw1 hw0 (by ring)
      simp only [smul_eq_mul, hcomb] at hc
      have hM1 : φ α0 ≤ max (φ α0) (φ (Real.pi - α0)) := le_max_left _ _
      have hM2 : φ (Real.pi - α0) ≤ max (φ α0) (φ (Real.pi - α0)) := le_max_right _ _
      calc φ γ ≤ (1 - w) * φ α0 + w * φ (Real.pi - α0) := hc
        _ ≤ (1 - w) * max (φ α0) (φ (Real.pi - α0)) + w * max (φ α0) (φ (Real.pi - α0)) :=
            add_le_add (mul_le_mul_of_nonneg_left hM1 hw1) (mul_le_mul_of_nonneg_left hM2 hw0)
        _ = max (φ α0) (φ (Real.pi - α0)) := by ring
  have hsin_α0 : Real.sin α0 = Real.sqrt z / 2 :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg z]) (by
      rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩)
  have hcos_α0 : Real.cos α0 = Real.sqrt (4 - z) / 2 := by
    rw [Real.cos_arcsin, div_pow, Real.sq_sqrt hpos_z.le,
      show 1 - z / 2 ^ 2 = (4 - z) / 4 by ring,
      Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul_rt : Real.sqrt z * Real.sqrt (4 - z) = Real.sqrt (4 * z - z ^ 2) := by
    rw [← Real.sqrt_mul hpos_z.le, show z * (4 - z) = 4 * z - z ^ 2 by ring]
  have hφ_ac : φ α0 = capAngleFn p35 z := by
    dsimp [φ]; unfold capAngleFn
    have hcot : Real.cos (α0 / 2) / Real.sin (α0 / 2) = (1 + Real.cos α0) / Real.sin α0 := by
      have hs : 0 < Real.sin (α0 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hsn : 0 < Real.sin α0 := by rw [hsin_α0]; positivity
      have hs2 : Real.sin α0 = 2 * Real.sin (α0 / 2) * Real.cos (α0 / 2) := by
        have h := Real.sin_two_mul (α0 / 2); rwa [show 2 * (α0 / 2) = α0 by ring] at h
      have hc2 : 1 + Real.cos α0 = 2 * Real.cos (α0 / 2) ^ 2 := by
        have h := Real.cos_two_mul (α0 / 2); rw [show 2 * (α0 / 2) = α0 by ring] at h; linarith
      rw [hs2, hc2]; field_simp [hs.ne', hsn.ne']
    rw [hcot, hsin_α0, hcos_α0]
    have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hpos_z).ne'
    have hsqz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hpos_z.le
    have hlhs : z / 4 * ((1 + Real.sqrt (4 - z) / 2) / (Real.sqrt z / 2)) =
        Real.sqrt z / 2 + Real.sqrt (4 * z - z ^ 2) / 4 := by
      rw [← hmul_rt]; field_simp [hsz]; rw [hsqz]; ring
    rw [hlhs]
  have hφ_ob : φ (Real.pi - α0) = hObt35 z := by
    dsimp [φ]; unfold hObt35
    have hcot : Real.cos ((Real.pi - α0) / 2) / Real.sin ((Real.pi - α0) / 2) =
        (1 - Real.cos α0) / Real.sin α0 := by
      rw [show (Real.pi - α0) / 2 = Real.pi / 2 - α0 / 2 by ring,
          Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      have hc : 0 < Real.cos (α0 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      have hsn : 0 < Real.sin α0 := by rw [hsin_α0]; positivity
      have hs2 : Real.sin α0 = 2 * Real.sin (α0 / 2) * Real.cos (α0 / 2) := by
        have h := Real.sin_two_mul (α0 / 2); rwa [show 2 * (α0 / 2) = α0 by ring] at h
      have hc2 : 1 - Real.cos α0 = 2 * Real.sin (α0 / 2) ^ 2 := by
        have h := Real.cos_two_mul' (α0 / 2); rw [show 2 * (α0 / 2) = α0 by ring] at h
        linarith only [h, Real.sin_sq_add_cos_sq (α0 / 2)]
      rw [hs2, hc2]; field_simp [hc.ne', hsn.ne']
    rw [hcot, hsin_α0, hcos_α0]
    have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hpos_z).ne'
    have hsqz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hpos_z.le
    have hlhs : z / 4 * ((1 - Real.sqrt (4 - z) / 2) / (Real.sqrt z / 2)) =
        Real.sqrt z / 2 - Real.sqrt (4 * z - z ^ 2) / 4 := by
      rw [← hmul_rt]; field_simp [hsz]; rw [hsqz]; ring
    rw [hlhs]
  rw [← hφ_ac, ← hφ_ob]
  exact (by dsimp [φ]; linarith [harea_le] : scaledFaceArea D f / upperRadius ^ 2 + p35 * γ ≤ φ γ).trans hφ_le_max

/-! ### 1C. Extended `taxedOrdFn_convexOn_35` (`b ≤ 249/1000, dMin = 23/100`) & Single-Edge Lower Bound -/

private theorem taxedOrd_bracket_nonneg_pos_35 {Q s c b bq bqp : ℝ}
    (hQ : (9 / 2 : ℝ) < Q) (hs0 : 114 / 1000 ≤ s) (hs1 : s ≤ 219 / 1000)
    (hc0 : 975 / 1000 ≤ c) (hc1 : c ≤ 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (_hb0 : 0 ≤ b) (hb249 : b ≤ 249 / 1000)
    (hbq : Q * s ≤ bq) (hbqp : Q * c ≤ bqp) :
    0 ≤ (bq ^ 2 + (1 / 2) * bqp) * (2 * s * (c - 4 * b * s)) +
        2 * bq * (1 - 2 * s ^ 2 - 8 * b * s * c) + (-2 * s * c - 4 * b * (1 - 2 * s ^ 2)) := by
  have hbs : b * s ≤ (249 / 1000 : ℝ) * (219 / 1000) := mul_le_mul hb249 hs1 (by linarith only [hs0]) (by norm_num)
  have hbsc : b * s * c ≤ (249 / 1000 : ℝ) * (219 / 1000) * 1 := mul_le_mul hbs hc1 (by linarith only [hc0]) (by norm_num)
  have hw_nn : 0 ≤ 2 * s * (c - 4 * b * s) := mul_nonneg (by linarith only [hs0]) (by linarith only [hc0, hbs])
  have hwp_nn : 0 ≤ 1 - 2 * s ^ 2 - 8 * b * s * c := by nlinarith only [hs0, hs1, hbsc]
  have hbq' : (9 / 2 : ℝ) * s ≤ bq := le_trans (mul_le_mul_of_nonneg_right hQ.le (by linarith only [hs0])) hbq
  have hbqp' : (9 / 2 : ℝ) * c ≤ bqp := le_trans (mul_le_mul_of_nonneg_right hQ.le (by linarith only [hc0])) hbqp
  have h1 : (((9 / 2 : ℝ) * s) ^ 2 + (1 / 2) * ((9 / 2 : ℝ) * c)) * (2 * s * (c - 4 * b * s)) ≤
      (bq ^ 2 + (1 / 2) * bqp) * (2 * s * (c - 4 * b * s)) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hbq', hbqp', hs0, hc0]) hw_nn
  have h2 : 2 * ((9 / 2 : ℝ) * s) * (1 - 2 * s ^ 2 - 8 * b * s * c) ≤
      2 * bq * (1 - 2 * s ^ 2 - 8 * b * s * c) :=
    mul_le_mul_of_nonneg_right (by linarith only [hbq']) hwp_nn
  have hmid : (23 / 2 - 45 / 2 * s ^ 2) * s +
      (81 / 2) * s ^ 3 * (c - 4 * b * s) - b * (90 * s ^ 2 * c + 4 - 8 * s ^ 2) ≤
      (((9 / 2 : ℝ) * s) ^ 2 + (1 / 2) * ((9 / 2 : ℝ) * c)) * (2 * s * (c - 4 * b * s)) +
      2 * ((9 / 2 : ℝ) * s) * (1 - 2 * s ^ 2 - 8 * b * s * c) + (-2 * s * c - 4 * b * (1 - 2 * s ^ 2)) := by
    have heq : (((9 / 2 : ℝ) * s) ^ 2 + (1 / 2) * ((9 / 2 : ℝ) * c)) * (2 * s * (c - 4 * b * s)) +
        2 * ((9 / 2 : ℝ) * s) * (1 - 2 * s ^ 2 - 8 * b * s * c) + (-2 * s * c - 4 * b * (1 - 2 * s ^ 2)) =
        (9 / 2 * c ^ 2 + 9 - 2 * c - 18 * s ^ 2) * s +
        (81 / 2) * s ^ 3 * (c - 4 * b * s) - b * (90 * s ^ 2 * c + 4 - 8 * s ^ 2) := by ring
    have hc2 : 9 / 2 * c ^ 2 + 9 - 2 * c - 18 * s ^ 2 ≥ 23 / 2 - 45 / 2 * s ^ 2 := by
      have : c ^ 2 = 1 - s ^ 2 := by linarith only [hsc]
      linarith only [this, hc1]
    have hm := mul_le_mul_of_nonneg_right hc2 (by linarith only [hs0])
    linarith only [heq, hm]
  have hterm2 : (81 / 2 : ℝ) * s ^ 3 * (975 / 1000 - 4 * (249 / 1000) * s) ≤
      (81 / 2) * s ^ 3 * (c - 4 * b * s) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hc0, hb249, hs0]) (by positivity)
  have hterm3 : b * (90 * s ^ 2 * c + 4 - 8 * s ^ 2) ≤
      (249 / 1000 : ℝ) * (82 * s ^ 2 + 4) := by
    have ha : 90 * s ^ 2 * c + 4 - 8 * s ^ 2 ≤ 82 * s ^ 2 + 4 := by nlinarith only [sq_nonneg s, hc1]
    have hb_nn : 0 ≤ 90 * s ^ 2 * c + 4 - 8 * s ^ 2 := by nlinarith only [sq_nonneg s, hc0, hs0, hs1]
    exact mul_le_mul hb249 ha hb_nn (by norm_num)
  have hquad_min (a b' : ℝ) (hsa : a ≤ s) (hsb : s ≤ b') (cs : ℝ) (hcs : cs ≤ 23 / 2 - 45 / 2 * s ^ 2)
      (cub : ℝ) (hcub : cub ≤ (81 / 2) * s ^ 3 * (975 / 1000 - 4 * (249 / 1000) * s))
      (he1 : 0 ≤ cs * a - (249 / 1000) * (82 * a ^ 2 + 4) + cub)
      (he2 : 0 ≤ cs * b' - (249 / 1000) * (82 * b' ^ 2 + 4) + cub) :
      0 ≤ (23 / 2 - 45 / 2 * s ^ 2) * s + (81 / 2) * s ^ 3 * (975 / 1000 - 4 * (249 / 1000) * s) -
          (249 / 1000) * (82 * s ^ 2 + 4) := by
    have hconc : (249 / 1000 : ℝ) * 82 * (s - a) * (b' - s) ≥ 0 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hsa])) (by linarith only [hsb])
    have ht1 := mul_le_mul_of_nonneg_right hcs (by linarith only [hs0])
    have hlin_s : 0 ≤ cs * s - (249 / 1000) * (82 * s ^ 2 + 4) + cub := by
      by_cases hab : a = b'
      · subst hab; have : s = a := le_antisymm hsb hsa; subst this; exact he1
      · have hpos : 0 < b' - a := sub_pos.mpr (lt_of_le_of_ne (hsa.trans hsb) hab)
        have hcomb := add_nonneg (mul_nonneg (sub_nonneg.mpr hsb) he1) (mul_nonneg (sub_nonneg.mpr hsa) he2)
        have hid : (b' - s) * (cs * a - (249 / 1000) * (82 * a ^ 2 + 4) + cub) +
            (s - a) * (cs * b' - (249 / 1000) * (82 * b' ^ 2 + 4) + cub) =
            (b' - a) * (cs * s - (249 / 1000) * (82 * s ^ 2 + 4) + cub - (249 / 1000) * 82 * (s - a) * (b' - s)) := by ring
        nlinarith only [hcomb, hid, hpos, hconc]
    linarith only [ht1, hcub, hlin_s]
  have hpoly : 0 ≤ (23 / 2 - 45 / 2 * s ^ 2) * s + (81 / 2) * s ^ 3 * (975 / 1000 - 4 * (249 / 1000) * s) -
      (249 / 1000) * (82 * s ^ 2 + 4) := by
    have hc3 : (975 / 1000 - 4 * (249 / 1000) * (219 / 1000) : ℝ) ≤
        975 / 1000 - 4 * (249 / 1000) * s := by linarith only [hs1]
    by_cases h1 : s ≤ 145 / 1000
    · have hs2 : s ^ 2 ≤ (145 / 1000 : ℝ) ^ 2 := by nlinarith only [hs0, h1]
      have hs2l : (114 / 1000 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [hs0]
      have hs3l : (114 / 1000 : ℝ) ^ 3 ≤ s ^ 3 := by nlinarith only [hs0, hs2l]
      exact hquad_min (114 / 1000) (145 / 1000) hs0 h1 (1102 / 100) (by linarith only [hs2])
        ((81 / 2) * (114 / 1000) ^ 3 * (975 / 1000 - 4 * (249 / 1000) * (219 / 1000)))
        (mul_le_mul (by linarith only [hs3l]) hc3 (by norm_num) (by positivity)) (by norm_num) (by norm_num)
    · have h1' : (145 / 1000 : ℝ) ≤ s := le_of_not_ge h1
      by_cases h2 : s ≤ 180 / 1000
      · have hs2 : s ^ 2 ≤ (180 / 1000 : ℝ) ^ 2 := by nlinarith only [h1', h2]
        have hs2l : (145 / 1000 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [h1']
        have hs3l : (145 / 1000 : ℝ) ^ 3 ≤ s ^ 3 := by nlinarith only [h1', hs2l]
        exact hquad_min (145 / 1000) (180 / 1000) h1' h2 (1077 / 100) (by linarith only [hs2])
          ((81 / 2) * (145 / 1000) ^ 3 * (975 / 1000 - 4 * (249 / 1000) * (219 / 1000)))
          (mul_le_mul (by linarith only [hs3l]) hc3 (by norm_num) (by positivity)) (by norm_num) (by norm_num)
      · have h2' : (180 / 1000 : ℝ) ≤ s := le_of_not_ge h2
        have hs2 : s ^ 2 ≤ (219 / 1000 : ℝ) ^ 2 := by nlinarith only [h2', hs1]
        have hs2l : (180 / 1000 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [h2']
        have hs3l : (180 / 1000 : ℝ) ^ 3 ≤ s ^ 3 := by nlinarith only [h2', hs2l]
        exact hquad_min (180 / 1000) (219 / 1000) h2' hs1 (1042 / 100) (by linarith only [hs2])
          ((81 / 2) * (180 / 1000) ^ 3 * (975 / 1000 - 4 * (249 / 1000) * (219 / 1000)))
          (mul_le_mul (by linarith only [hs3l]) hc3 (by norm_num) (by positivity)) (by norm_num) (by norm_num)
  linarith only [h1, h2, hmid, hterm2, hterm3, hpoly]

private theorem taxedOrdFn_convexOn_35 {b dMin : ℝ}
    (hb0 : 0 ≤ b) (hb249 : b ≤ 249 / 1000) (hdMin : dMin = 23 / 100) :
    ConvexOn ℝ (Set.Icc dMin (2 * Real.arcsin upperRadius)) (taxedOrdFn b) := by
  subst hdMin
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  have hQ_gt : (9 / 2 : ℝ) < Q0 := by unfold Q0 upperRadius upperRadiusQ; norm_num
  have hsin_115 : (114 / 1000 : ℝ) ≤ Real.sin (23 / 200) := by
    have hchk : (FixedIv.ofFrac 114 1000).hi ≤ (FixedIv.sin (FixedIv.ofFrac 23 200)).lo := by decide +kernel
    have h1 := (FixedIv.ofFrac_contains (num := 114) (den := 1000) (by decide)).2
    have h2 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 23) (den := 200) (by decide))).1
    have hdiv : ((FixedIv.ofFrac 114 1000).hi : ℝ) / (S : ℝ) ≤
        ((FixedIv.sin (FixedIv.ofFrac 23 200)).lo : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
    norm_num at h1 h2; linarith
  have hcont_f : ContinuousOn (taxedOrdFn b) (Set.Icc (23 / 100 : ℝ) (2 * Real.arcsin upperRadius)) := by
    have hcomp : ContinuousOn (fun d => radialRho upperRadius (d / 2))
        (Set.Icc (23 / 100 : ℝ) (2 * Real.arcsin upperRadius)) := by
      have hsub : ContinuousOn (fun t => (Real.cos t - Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) / upperRadius)
          (Set.Icc (0 : ℝ) (Real.arcsin upperRadius)) :=
        ((Real.continuous_cos.sub ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt)).div_const upperRadius).continuousOn
      exact (hsub.congr fun t _ => DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_cos_sub_sqrt upperRadius t).comp
        (continuous_id.div_const 2).continuousOn (fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩)
    exact ((continuousOn_const.mul (hcomp.pow 2)).mul
      (Real.continuous_sin.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn)
  have hder2 : ∀ d ∈ Set.Ioo (23 / 100 : ℝ) (2 * Real.arcsin upperRadius),
      ∃ f2 ≥ 0, HasDerivAt (taxedOrdDeriv b) f2 d := by
    intro d hd
    set t := d / 2
    have ht0 : 0 < t := by dsimp [t]; linarith [hd.1]
    have ht1 : t < Real.arcsin upperRadius := by dsimp [t]; linarith [hd.2]
    have ha_le : Real.arcsin upperRadius < Real.pi / 2 := by
      have := Real.arcsin_lt_arcsin (by linarith [hu]) upperRadius_lt_one le_rfl
      rwa [Real.arcsin_one] at this
    have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (ht1.le.trans (by linarith [Real.pi_pos]))
    have hct_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht1.trans ha_le⟩
    have hst_lt : Real.sin t < upperRadius := by
      have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ha_le.le ht1
      rwa [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at h
    have hrad : Real.sin t ^ 2 < upperRadius ^ 2 := by nlinarith
    have hrad_pos : 0 < upperRadius ^ 2 - Real.sin t ^ 2 := by linarith
    have hrt_pos : 0 < Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hrt_le : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤ upperRadius := by
      calc Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤ Real.sqrt (upperRadius ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = upperRadius := Real.sqrt_sq hu.le
    have hbq_ge : Q0 * Real.sin t ≤ radialLogDeriv upperRadius t := by
      unfold Q0 radialLogDeriv; rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hst_nn hrt_pos hrt_le
    have hd_rad : HasDerivAt (fun y => upperRadius ^ 2 - Real.sin y ^ 2) (-2 * Real.sin t * Real.cos t) t :=
      ((hasDerivAt_const t (upperRadius ^ 2)).sub ((Real.hasDerivAt_sin t).pow 2)).congr_deriv (by ring)
    have hd_rt : HasDerivAt (fun y => Real.sqrt (upperRadius ^ 2 - Real.sin y ^ 2))
        (-(Real.sin t * Real.cos t) / Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) t :=
      (hd_rad.sqrt hrad_pos.ne').congr_deriv (by field_simp [hrt_pos.ne'])
    set bqp := upperRadius ^ 2 * Real.cos t /
      ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))
    have hd_bq : HasDerivAt (radialLogDeriv upperRadius) bqp t := by
      have h := (Real.hasDerivAt_sin t).div hd_rt hrt_pos.ne'
      refine h.congr_deriv ?_
      have hsq : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ^ 2 = upperRadius ^ 2 - Real.sin t ^ 2 :=
        Real.sq_sqrt hrad_pos.le
      dsimp [bqp]; rw [hsq]; field_simp [hrad_pos.ne', hrt_pos.ne']; linarith [hsq]
    have hbqp_ge : Q0 * Real.cos t ≤ bqp := by
      unfold Q0; rw [one_div_mul_eq_div, div_le_div_iff₀ hu (mul_pos hrad_pos hrt_pos)]
      have hden_le : (upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤ upperRadius ^ 3 := by
        have := mul_le_mul (by nlinarith : upperRadius ^ 2 - Real.sin t ^ 2 ≤ upperRadius ^ 2) hrt_le hrt_pos.le (sq_nonneg upperRadius)
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hden_le hct_pos.le]
    have hhalf : HasDerivAt (fun y => y / 2) (1 / 2) d := by simpa using (hasDerivAt_id d).div_const 2
    have hdr := ((hasDerivAt_radialRho hu.ne' hrad).comp d hhalf).pow 2
    have hdw : HasDerivAt (fun y => Real.sin y - 4 * b * (1 - Real.cos y)) (Real.cos d - 4 * b * Real.sin d) d :=
      ((Real.hasDerivAt_sin d).sub (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * b))).congr_deriv (by ring)
    have hdwp : HasDerivAt (fun y => Real.cos y - 4 * b * Real.sin y) (-Real.sin d - 4 * b * Real.cos d) d :=
      ((Real.hasDerivAt_cos d).sub ((Real.hasDerivAt_sin d).const_mul (4 * b))).congr_deriv (by ring)
    have htot := (hdr.const_mul (1 / 2)).mul (((hd_bq.comp d hhalf).mul hdw).add hdwp)
    set rho := radialRho upperRadius t
    set bq := radialLogDeriv upperRadius t
    refine ⟨(1 / 2) * rho ^ 2 * ((bq ^ 2 + (1 / 2) * bqp) * (Real.sin d - 4 * b * (1 - Real.cos d)) +
      2 * bq * (Real.cos d - 4 * b * Real.sin d) + (-Real.sin d - 4 * b * Real.cos d)), ?_, ?_⟩
    · apply mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg rho))
      set s := Real.sin t; set c := Real.cos t
      have hs_lo : 114 / 1000 ≤ s := hsin_115.trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (ht1.trans ha_le).le (by dsimp [t]; linarith [hd.1]))
      have hs_hi : s ≤ 219 / 1000 := hst_lt.le.trans (by unfold upperRadius upperRadiusQ; norm_num)
      have hc_ge : 975 / 1000 ≤ c := by
        have hcsq : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        nlinarith [hct_pos]
      have hsd : Real.sin d = 2 * s * c := by rw [show d = 2 * t by dsimp [t]; ring, Real.sin_two_mul]
      have hcd : Real.cos d = 1 - 2 * s ^ 2 := by
        rw [show d = 2 * t by dsimp [t]; ring, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
      rw [hsd, hcd,
        show 2 * s * c - 4 * b * (1 - (1 - 2 * s ^ 2)) = 2 * s * (c - 4 * b * s) by ring,
        show 1 - 2 * s ^ 2 - 4 * b * (2 * s * c) = 1 - 2 * s ^ 2 - 8 * b * s * c by ring,
        show -(2 * s * c) - 4 * b * (1 - 2 * s ^ 2) = -2 * s * c - 4 * b * (1 - 2 * s ^ 2) by ring]
      exact taxedOrd_bracket_nonneg_pos_35 hQ_gt hs_lo hs_hi hc_ge (Real.cos_le_one t) (Real.sin_sq_add_cos_sq t) hb0 hb249 hbq_ge hbqp_ge
    · exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by
          dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Function.comp_def, rho, bq]
          rw [show d / 2 = t from rfl]
          ring)
  have hmon : MonotoneOn (deriv (taxedOrdFn b)) (interior (Set.Icc (23 / 100 : ℝ) (2 * Real.arcsin upperRadius))) := by
    rw [interior_Icc]
    have hm : MonotoneOn (taxedOrdDeriv b) (Set.Ioo (23 / 100 : ℝ) (2 * Real.arcsin upperRadius)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun d hd => (hder2 d hd).choose_spec.2.continuousAt.continuousWithinAt)
      · intro d hd; rw [interior_Ioo] at hd
        exact (hder2 d hd).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro d hd; rw [interior_Ioo] at hd
        obtain ⟨f2, hf2, hhd⟩ := hder2 d hd; rw [hhd.deriv]; exact hf2
    intro x hx y hy hxy
    rw [(hasDerivAt_taxedOrdFn (by linarith [hx.1]) hx.2).deriv,
        (hasDerivAt_taxedOrdFn (by linarith [hy.1]) hy.2).deriv]
    exact hm hx hy hxy
  exact hmon.convexOn_of_deriv (convex_Icc _ _) hcont_f
    (fun d hd => by rw [interior_Icc] at hd; exact (hasDerivAt_taxedOrdFn (by linarith [hd.1]) hd.2).differentiableAt.differentiableWithinAt)

/-- Outward `FixedIv` evaluators for `capAngleFn (3/5)`, `capAngleDeriv (3/5)`, and `hObt35`. -/
private def evalCapAngle35Iv (zIv : FixedIv) : Option (FixedIv × FixedIv) :=
  let rad := FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)
  if zIv.lo ≤ 0 || rad.lo ≤ 0 then none
  else
    match fastSqrt zIv, fastSqrt rad with
    | some rt, some r =>
      let halfRt := FixedIv.divPosInt rt 2
      match FixedIv.asin halfRt,
            FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt),
            FixedIv.div (FixedIv.sub (FixedIv.ofFrac 16 5) zIv) (FixedIv.scaleInt 4 r) with
      | some asIv, some t1, some t2 =>
        let val := FixedIv.add (FixedIv.add halfRt (FixedIv.divPosInt r 4))
          (FixedIv.mul (FixedIv.ofFrac 3 5) asIv)
        some (val, FixedIv.add t1 t2)
      | _, _, _ => none
    | _, _ => none

private theorem evalCapAngle35Iv_sound {zIv vIv dIv : FixedIv} {z : ℝ}
    (he : evalCapAngle35Iv zIv = some (vIv, dIv)) (hz : zIv.Contains z) :
    vIv.Contains (capAngleFn p35 z) ∧ dIv.Contains (capAngleDeriv p35 z) := by
  unfold evalCapAngle35Iv at he
  by_cases hbad : (zIv.lo ≤ 0 || (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo ≤ 0) = true
  · simp [hbad] at he
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he
  cases h1 : fastSqrt zIv with
  | none => simp [h1] at he
  | some rt =>
    cases h2 : fastSqrt (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)) with
    | none => simp [h1, h2] at he
    | some r =>
      simp only [h1, h2] at he
      have hrad : (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).Contains (4 * z - z ^ 2) :=
        FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hz)
          (FixedIv.sq_contains hz)
      have hrt := (fastSqrt_contains h1 hz).1
      have hr := (fastSqrt_contains h2 hrad).1
      have hhalf : (FixedIv.divPosInt rt 2).Contains (Real.sqrt z / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hrt
      cases ha : FixedIv.asin (FixedIv.divPosInt rt 2) with
      | none => simp [ha] at he
      | some asIv =>
        cases hd1 : FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt) with
        | none => simp [ha, hd1] at he
        | some t1 =>
          cases hd2 : FixedIv.div (FixedIv.sub (FixedIv.ofFrac 16 5) zIv) (FixedIv.scaleInt 4 r) with
          | none => simp [ha, hd1, hd2] at he
          | some t2 =>
            simp only [ha, hd1, hd2, Option.some.injEq, Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl⟩
            have has := (FixedIv.asin_contains ha hhalf).1
            have ht1 := (FixedIv.div_contains hd1 FixedIv.one_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hrt)).1
            have h16 := FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 16) (den := 5) (by decide)) hz
            have ht2 := (FixedIv.div_contains hd2 h16
              (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hr)).1
            refine ⟨?_, ?_⟩
            · unfold capAngleFn p35
              exact FixedIv.add_contains
                (FixedIv.add_contains hhalf
                  (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr))
                (by simpa using FixedIv.mul_contains (FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide)) has)
            · unfold capAngleDeriv p35
              rw [show 2 - z + 2 * (3 / 5 : ℝ) = 16 / 5 - z by ring]
              exact FixedIv.add_contains ht1 ht2

private def evalHObt35Iv (zIv : FixedIv) : Option FixedIv :=
  let rad := FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)
  if zIv.lo < 0 || rad.lo < 0 then none
  else
    match fastSqrt zIv, fastSqrt rad with
    | some rt, some r =>
      let halfRt := FixedIv.divPosInt rt 2
      match FixedIv.asin halfRt with
      | none => none
      | some asIv =>
        some (FixedIv.add (FixedIv.sub halfRt (FixedIv.divPosInt r 4))
          (FixedIv.mul (FixedIv.ofFrac 3 5) (FixedIv.sub FixedIv.pi asIv)))
    | _, _ => none

private theorem evalHObt35Iv_sound {zIv res : FixedIv} {z : ℝ}
    (he : evalHObt35Iv zIv = some res) (hz : zIv.Contains z) :
    res.Contains (hObt35 z) := by
  unfold evalHObt35Iv at he
  by_cases hbad : (zIv.lo < 0 || (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo < 0) = true
  · simp [hbad] at he
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he
  cases h1 : fastSqrt zIv with
  | none => simp [h1] at he
  | some rt =>
    cases h2 : fastSqrt (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)) with
    | none => simp [h1, h2] at he
    | some r =>
      simp only [h1, h2] at he
      have hrad : (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).Contains (4 * z - z ^ 2) :=
        FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hz)
          (FixedIv.sq_contains hz)
      have hrt := (fastSqrt_contains h1 hz).1
      have hr := (fastSqrt_contains h2 hrad).1
      have hhalf : (FixedIv.divPosInt rt 2).Contains (Real.sqrt z / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hrt
      cases ha : FixedIv.asin (FixedIv.divPosInt rt 2) with
      | none => simp [ha] at he
      | some asIv =>
        simp only [ha, Option.some.injEq] at he; subst he
        have has := (FixedIv.asin_contains ha hhalf).1
        unfold hObt35 p35
        have h35 : (FixedIv.ofFrac 3 5).Contains (3 / 5 : ℝ) := by
          simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide)
        exact FixedIv.add_contains
          (FixedIv.sub_contains hhalf
            (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr))
          (FixedIv.mul_contains h35 (FixedIv.sub_contains FixedIv.pi_contains has))

private def b16Z0Iv : FixedIv := FixedIv.ofFrac 2499142 1000000
private def b16D0Iv : FixedIv := FixedIv.divPosInt FixedIv.pi 8
private def b16S0Iv : FixedIv :=
  (fastSqrt (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one)).getD FixedIv.zero

private def checkB16MasterCertBool : Bool :=
  match j35IvOpt, evalCapAngle35Iv b16Z0Iv, fastSqrt (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one) with
  | some jIv, some (v0Iv, bIv), some s0Iv =>
    let aAcIv := FixedIv.sub v0Iv (FixedIv.mul bIv b16Z0Iv)
    match evalTaxedOrdPointIv bIv b16D0Iv,
          evalTaxedOrdPointIv FixedIv.zero (FixedIv.ofFrac 32 100) with
    | some (g0Iv, dgIv), some (g1Iv, g1pIv) =>
      let bDIv := FixedIv.sub (FixedIv.sub (FixedIv.mul dgIv b16D0Iv) g0Iv) (FixedIv.sub a0Iv aAcIv)
      let eMinIv := FixedIv.sub (FixedIv.mul dgIv FixedIv.twoPi) (FixedIv.scaleInt 16 bDIv)
      let c2Iv := FixedIv.add (FixedIv.ofFrac 3 2) (match fastSqrt (FixedIv.ofInt 2) with | some s => s | none => FixedIv.zero)
      let rhsIv := FixedIv.add
        (FixedIv.sub (FixedIv.add (FixedIv.scaleInt 18 a0Iv) (FixedIv.scaleInt 10 jIv))
          (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 3 5)))
        (FixedIv.add (FixedIv.scaleInt 6 (FixedIv.ofFrac 4301 2000)) (FixedIv.ofInt 2))
      let bMain := decide (rhsIv.hi < eMinIv.lo)
      let bDgGe9 := decide ((FixedIv.ofInt 9).hi ≤ dgIv.lo)
      let bSlope := decide (0 ≤ bIv.lo && bIv.hi ≤ (FixedIv.ofFrac 249 1000).lo)
      let twoA := FixedIv.scaleInt 2 alpha30Iv
      let bD0Dom := decide ((FixedIv.ofFrac 23 100).hi < b16D0Iv.lo && b16D0Iv.hi < twoA.lo && twoA.hi < (FixedIv.ofFrac 1 2).lo)
      let bRadW :=
        let s23 := FixedIv.sin (FixedIv.ofFrac 23 100)
        let c23 := FixedIv.cos (FixedIv.ofFrac 23 100)
        let w23 := FixedIv.sub s23 (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one c23)))
        let wHi := FixedIv.mul (FixedIv.ofFrac 9 5) w23
        decide (bIv.hi ≤ wHi.lo)
      let m2 := FixedIv.sq m30Iv
      let halfM2 := FixedIv.divPosInt m2 2
      let bDec :=
        let d23 := FixedIv.ofFrac 23 100
        decide ((FixedIv.mul dgIv d23).lo ≥ (FixedIv.mul halfM2 (FixedIv.sin d23)).hi)
      -- Acute small `d < 23/100`: `z ≤ (S0 - M0)^2 + 2 * S0^2 * (1 - cos(23/100)) < 2`
      let zSmIv := FixedIv.add (FixedIv.sq (FixedIv.sub s0Iv m30Iv))
        (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq s0Iv))
          (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 23 100))))
      let bZsmLe2 := decide (zSmIv.hi < (FixedIv.ofInt 2).lo)
      let bAcSm := match evalCapAngle35Iv zSmIv with
        | some (vSm, _) =>
          let d23 := FixedIv.ofFrac 23 100
          decide ((FixedIv.sub (FixedIv.mul dgIv d23) (FixedIv.mul halfM2 (FixedIv.sin d23))).hi ≤
            (FixedIv.add (FixedIv.sub a0Iv vSm) bDIv).lo)
        | none => false
      -- Obtuse small `d ∈ [0, 0.16], [0.16, 0.20], [0.20, 0.23]` (all have `z ≤ zSm < 2`!)
      let checkObtSm := fun (dhN : Int) (zLoOpt : Option FixedIv) =>
        let dh := FixedIv.ofFrac dhN 100
        let hIvOpt := match zLoOpt with
          | none => some (FixedIv.mul (FixedIv.ofFrac 3 5) FixedIv.pi)
          | some zLo => evalHObt35Iv zLo
        match hIvOpt, evalHObt35Iv (FixedIv.ofInt 2) with
        | some hIv, some h2Iv =>
          let h2Ok := match zLoOpt with
            | none => true
            | some zLo => decide (zLo.hi ≤ (FixedIv.ofFrac 167 100).lo)
          h2Ok && decide (h2Iv.hi ≤ hIv.hi &&
            (FixedIv.sub (FixedIv.mul dgIv dh) (FixedIv.mul halfM2 (FixedIv.sin dh))).hi ≤
            (FixedIv.add (FixedIv.sub a0Iv hIv) bDIv).lo)
        | _, _ => false
      let z16 := FixedIv.mul (FixedIv.scaleInt 2 m2) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 16 100)))
      let z20 := FixedIv.mul (FixedIv.scaleInt 2 m2) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 20 100)))
      let z23 := FixedIv.mul (FixedIv.scaleInt 2 m2) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 23 100)))
      let bObt1 := checkObtSm 16 none
      let bObt2 := checkObtSm 20 (some z16)
      let bObt3 := checkObtSm 23 (some z20)
      -- Obtuse `z ∈ [168/100, 4]` vs `a_ac + b * z` in 5 intervals
      let chkSeg := fun (zlN zlD zhN zhD : Int) =>
        match evalHObt35Iv (FixedIv.ofFrac zhN zhD) with
        | some hIv =>
          decide (hIv.hi ≤ (FixedIv.add aAcIv (FixedIv.mul bIv (FixedIv.ofFrac zlN zlD))).lo)
        | none => false
      let bSeg := chkSeg 168 100 175 100 && chkSeg 175 100 195 100 &&
        chkSeg 195 100 25 10 && chkSeg 25 10 32 10 && chkSeg 32 10 4 1
      -- Obtuse mid `z ∈ [z23, 168/100]` using `b = 0` tangent at `d1 = 32/100`
      let bMid := match evalHObt35Iv z23, evalHObt35Iv (FixedIv.ofFrac 168 100) with
        | some hL, some hR =>
          let hMax : FixedIv := ⟨min hL.lo hR.lo, max hL.hi hR.hi⟩
          let d1 := FixedIv.ofFrac 32 100
          let diffL := FixedIv.sub g1pIv dgIv
          let lhsAt := FixedIv.add (FixedIv.sub g1Iv (FixedIv.mul g1pIv d1)) (FixedIv.mul diffL twoA)
          decide (diffL.hi ≤ 0 &&
            hMax.hi ≤ (FixedIv.add (FixedIv.add lhsAt a0Iv) bDIv).lo &&
            (FixedIv.ofFrac 23 100).hi < d1.lo && d1.hi < twoA.lo &&
            z23.hi ≤ (FixedIv.ofFrac 167 100).lo)
        | _, _ => false
      let _ := c2Iv
      bMain && bDgGe9 && bSlope && bD0Dom && bRadW && bDec && bZsmLe2 && bAcSm && bObt1 && bObt2 && bObt3 && bSeg && bMid
    | _, _ => false
  | _, _, _ => false

private theorem checkB16MasterCert_ok : checkB16MasterCertBool = true := by decide +kernel

private theorem b16_E_min_gt_rhs :
    let b := capAngleDeriv p35 (2499142 / 1000000)
    let aAc := capAngleFn p35 (2499142 / 1000000) - b * (2499142 / 1000000)
    let dg := taxedOrdDeriv b (Real.pi / 8)
    let Bd := dg * (Real.pi / 8) - taxedOrdFn b (Real.pi / 8) - (A0 - aAc)
    18 * A0 + 10 * J35 - 2 * Real.pi * p35 + (6 * C1 + 2) < dg * (2 * Real.pi) - 16 * Bd := by
  have hc := checkB16MasterCert_ok
  unfold checkB16MasterCertBool at hc
  cases hj : j35IvOpt with
  | none => rw [hj] at hc; cases hc
  | some jIv =>
    cases hv0 : evalCapAngle35Iv b16Z0Iv with
    | none => rw [hj, hv0] at hc; cases hc
    | some p0 =>
      rcases p0 with ⟨v0Iv, bIv⟩
      cases hs0 : fastSqrt (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one) with
      | none => rw [hj, hv0, hs0] at hc; cases hc
      | some s0Iv =>
        cases hg0 : evalTaxedOrdPointIv bIv b16D0Iv with
        | none => rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0] at hc; cases hc
        | some q0 =>
          rcases q0 with ⟨g0Iv, dgIv⟩
          cases hg1 : evalTaxedOrdPointIv FixedIv.zero (FixedIv.ofFrac 32 100) with
          | none => rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0, hg1] at hc; cases hc
          | some q1 =>
            rcases q1 with ⟨g1Iv, g1pIv⟩
            rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0, hg1] at hc; dsimp only at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            have hMain := hc.1.1.1.1.1.1.1.1.1.1.1.1
            have hz0C : b16Z0Iv.Contains (2499142 / 1000000 : ℝ) := by
              simpa [b16Z0Iv] using FixedIv.ofFrac_contains (num := 2499142) (den := 1000000) (by decide)
            have hd0C : b16D0Iv.Contains (Real.pi / 8) := by
              simpa [b16D0Iv] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 8) FixedIv.pi_contains
            obtain ⟨hv0C, hbC⟩ := evalCapAngle35Iv_sound hv0 hz0C
            have haAcC := FixedIv.sub_contains hv0C (FixedIv.mul_contains hbC hz0C)
            obtain ⟨hg0C, hdgC⟩ := evalTaxedOrdPointIv_sound hg0 hbC hd0C
            have hBdC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hdgC hd0C) hg0C)
              (FixedIv.sub_contains a0Iv_contains haAcC)
            have heMinC := FixedIv.sub_contains (FixedIv.mul_contains hdgC FixedIv.twoPi_contains)
              (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 16 hBdC)
            have hjC := j35IvOpt_sound hj
            have hC1C : (FixedIv.ofFrac 4301 2000).Contains C1 := by
              simpa [C1] using FixedIv.ofFrac_contains (num := 4301) (den := 2000) (by decide)
            have hRhsC := FixedIv.add_contains
              (FixedIv.sub_contains
                (FixedIv.add_contains
                  (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 18 a0Iv_contains)
                  (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 10 hjC))
                (by simpa [p35] using FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide))))
              (FixedIv.add_contains
                (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 6 hC1C)
                (by simpa using FixedIv.ofInt_contains 2))
            have hdiv : (((((FixedIv.scaleInt 18 a0Iv).add (FixedIv.scaleInt 10 jIv)).sub (FixedIv.twoPi.mul (FixedIv.ofFrac 3 5))).add
                ((FixedIv.scaleInt 6 (FixedIv.ofFrac 4301 2000)).add (FixedIv.ofInt 2))).hi : ℝ) / (S : ℝ) <
                (((dgIv.mul FixedIv.twoPi).sub (FixedIv.scaleInt 16 (((dgIv.mul b16D0Iv).sub g0Iv).sub (a0Iv.sub (v0Iv.sub (bIv.mul b16Z0Iv)))))).lo : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr hMain) S_pos_real
            exact lt_of_le_of_lt hRhsC.2 (lt_of_lt_of_le hdiv heMinC.1)

private def checkB16RadWOk : Bool :=
  match evalCapAngle35Iv b16Z0Iv with
  | some (_, bIv) =>
    match fastSqrt (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one),
          evalTaxedOrdPointIv bIv b16D0Iv,
          evalTaxedOrdPointIv bIv (FixedIv.ofFrac 30 100),
          evalTaxedOrdPointIv bIv (FixedIv.ofFrac 35 100) with
    | some s0Iv, some (g0Iv, dgIv), some (g30Iv, _), some (g35Iv, _) =>
      let wOf (x : FixedIv) := FixedIv.sub x.sin (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one x.cos)))
      let w35 := FixedIv.mul (FixedIv.ofFrac 9 10) (wOf (FixedIv.ofFrac 35 100))
      let w23 := FixedIv.mul (FixedIv.ofFrac 9 10) (wOf (FixedIv.ofFrac 23 100))
      let w30 := FixedIv.mul (FixedIv.ofFrac 9 10) (wOf (FixedIv.ofFrac 30 100))
      let dSM2 := FixedIv.sq (FixedIv.sub s0Iv m30Iv)
      let tang (x : FixedIv) := FixedIv.add g0Iv (FixedIv.mul dgIv (FixedIv.sub x b16D0Iv))
      let pen (w : FixedIv) := FixedIv.mul (FixedIv.sub bIv w) dSM2
      decide (bIv.hi ≤ w35.lo) &&
      decide ((pen w23).hi ≤ (FixedIv.sub g30Iv (tang (FixedIv.ofFrac 30 100))).lo) &&
      decide ((pen w30).hi ≤ (FixedIv.sub g35Iv (tang (FixedIv.ofFrac 35 100))).lo) &&
      decide ((FixedIv.ofFrac 30 100).hi < (FixedIv.ofFrac 35 100).lo) &&
      decide ((FixedIv.ofFrac 35 100).hi < b16D0Iv.lo)
    | _, _, _, _ => false
  | none => false

private theorem checkB16RadWOk_ok : checkB16RadWOk = true := by decide +kernel

private lemma b16_small_mono {dg : ℝ} (hdg : 9 ≤ dg) {x dh : ℝ}
    (hx : 0 < x) (hxd : x ≤ dh) (hdh : dh ≤ 23 / 100) :
    (1 / 2) * M0 ^ 2 * Real.sin dh - dg * dh ≤ (1 / 2) * M0 ^ 2 * Real.sin x - dg * x := by
  have hM0_lt : M0 < 36 / 10 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
      Real.differentiable_sin.differentiableOn (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn)
    intro y hy; rw [interior_Icc] at hy; change deriv (deriv Real.sin) y ≤ 0
    rw [Real.deriv_sin, Real.deriv_cos]; exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ⟨hy.1.le, hy.2.le⟩)
  have hdh_pos : 0 < dh := by linarith only [hx, hxd]
  have hcv := hconc.2 ⟨le_rfl, Real.pi_pos.le⟩ ⟨hdh_pos.le, by linarith only [hdh, Real.pi_gt_three]⟩
    (by rw [sub_nonneg, div_le_one hdh_pos]; exact hxd) (div_nonneg hx.le hdh_pos.le) (sub_add_cancel 1 (x / dh))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hcv
  have harg : x / dh * dh = x := div_mul_cancel₀ x hdh_pos.ne'
  rw [harg] at hcv
  have hsec : (Real.sin dh / dh) * x ≤ Real.sin x := by
    have : Real.sin dh / dh * x = x / dh * Real.sin dh := by ring
    linarith only [hcv, this]
  have hcoef : 0 ≤ dg - (1 / 2) * M0 ^ 2 * (Real.sin dh / dh) := by
    have hsd : Real.sin dh / dh ≤ 1 := (div_le_one hdh_pos).mpr (Real.sin_le hdh_pos.le)
    nlinarith only [hsd, hdg, hM0_pos, hM0_lt]
  have hmul := mul_le_mul_of_nonneg_left hxd hcoef
  have hcancel : (1 / 2) * M0 ^ 2 * (Real.sin dh / dh) * dh = (1 / 2) * M0 ^ 2 * Real.sin dh := by
    field_simp [hdh_pos.ne']
  have hM2_nn : (0 : ℝ) ≤ (1 / 2) * M0 ^ 2 := by positivity
  have hsin_mul := mul_le_mul_of_nonneg_left hsec hM2_nn
  linarith only [hmul, hcancel, hsin_mul]

set_option maxHeartbeats 600000 in
private theorem b16_single_edge_lower_35 (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k : Fin D.B)
    {s : Fin D.m} (hs_a : s ≠ D.boundary.owner k) (hs_b : s ≠ D.boundary.owner (D.boundary.next k))
    (hs_mem : s ∈ (boundaryEdgeFace D k).val) :
    let b := capAngleDeriv p35 (2499142 / 1000000)
    let aAc := capAngleFn p35 (2499142 / 1000000) - b * (2499142 / 1000000)
    let dg := taxedOrdDeriv b (Real.pi / 8)
    let Bd := dg * (Real.pi / 8) - taxedOrdFn b (Real.pi / 8) - (A0 - aAc)
    let γ := angle (vsub (D.center (D.boundary.owner k)) (D.center s))
      (vsub (D.center (D.boundary.owner (D.boundary.next k))) (D.center s))
    dg * scaledPolarGap D k - Bd ≤
      (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 -
      p35 * γ + A0 := by
  intro b aAc dg Bd γ
  have hc := checkB16MasterCert_ok
  unfold checkB16MasterCertBool at hc
  cases hj : j35IvOpt with
  | none => rw [hj] at hc; cases hc
  | some jIv =>
    cases hv0 : evalCapAngle35Iv b16Z0Iv with
    | none => rw [hj, hv0] at hc; cases hc
    | some p0 =>
      rcases p0 with ⟨v0Iv, bIv⟩
      cases hs0 : fastSqrt (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one) with
      | none => rw [hj, hv0, hs0] at hc; cases hc
      | some s0Iv =>
        cases hg0 : evalTaxedOrdPointIv bIv b16D0Iv with
        | none => rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0] at hc; cases hc
        | some q0 =>
          rcases q0 with ⟨g0Iv, dgIv⟩
          cases hg1 : evalTaxedOrdPointIv FixedIv.zero (FixedIv.ofFrac 32 100) with
          | none => rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0, hg1] at hc; cases hc
          | some q1 =>
            rcases q1 with ⟨g1Iv, g1pIv⟩
            rw [hj, hv0, hs0] at hc; dsimp only at hc; rw [hg0, hg1] at hc; dsimp only at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hDgGe9⟩, hSlope⟩, hD0Dom⟩, hRadW⟩, hDec⟩, hZsmLe2⟩, hAcSm⟩, hObt1⟩, hObt2⟩, hObt3⟩, hSeg⟩, hMid⟩ := hc
            have hz0C : b16Z0Iv.Contains (2499142 / 1000000 : ℝ) := by
              simpa [b16Z0Iv] using FixedIv.ofFrac_contains (num := 2499142) (den := 1000000) (by decide)
            have hd0C : b16D0Iv.Contains (Real.pi / 8) := by
              simpa [b16D0Iv] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 8) FixedIv.pi_contains
            obtain ⟨hv0C, hbC⟩ := evalCapAngle35Iv_sound hv0 hz0C
            have haAcC : (FixedIv.sub v0Iv (FixedIv.mul bIv b16Z0Iv)).Contains aAc :=
              FixedIv.sub_contains hv0C (FixedIv.mul_contains hbC hz0C)
            obtain ⟨hg0C, hdgC⟩ := evalTaxedOrdPointIv_sound hg0 hbC hd0C
            obtain ⟨hg1C, hg1pC⟩ := evalTaxedOrdPointIv_sound hg1 FixedIv.zero_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 32) (den := 100) (by decide))
            have hBdC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hdgC hd0C) hg0C)
              (FixedIv.sub_contains a0Iv_contains haAcC)
            have hS0C : s0Iv.Contains S0 := (fastSqrt_contains hs0 (FixedIv.sub_contains (FixedIv.sq_contains q30Iv_contains) FixedIv.one_contains)).1
            have hM0C : m30Iv.Contains M0 := m30Iv_contains
            have hM2C := FixedIv.sq_contains hM0C
            have hHalfM2C : (FixedIv.divPosInt (FixedIv.sq m30Iv) 2).Contains ((1 / 2) * M0 ^ 2) := by
              have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hM2C
              convert h using 1; norm_num; ring
            have h2AC : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
              simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
            have h2A_lt : 2 * Real.arcsin upperRadius < 1 / 2 := by
              have h2 := (FixedIv.ofFrac_contains (num := 1) (den := 2) (by decide)).1
              have hlt := div_lt_div_of_pos_right ((Int.cast_lt (R := ℝ)).mpr hD0Dom.2) S_pos_real
              norm_num at h2; linarith [h2AC.2]
            have hdg_ge9 : (9 : ℝ) ≤ dg := by
              have h9 := (FixedIv.ofInt_contains 9).2
              have hdiv : ((FixedIv.ofInt 9).hi : ℝ) / (S : ℝ) ≤ (dgIv.lo : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (Int.cast_le.mpr hDgGe9) S_pos_real.le
              norm_num at h9; exact h9.trans (hdiv.trans hdgC.1)
            have hb0 : 0 ≤ b := by
              have hdiv : (0 : ℝ) ≤ (bIv.lo : ℝ) / (S : ℝ) :=
                div_nonneg (by have : (0 : Int) ≤ bIv.lo := hSlope.1; exact_mod_cast this) S_pos_real.le
              exact hdiv.trans hbC.1
            have hb249 : b ≤ 249 / 1000 := by
              have h2 := (FixedIv.ofFrac_contains (num := 249) (den := 1000) (by decide)).1
              have hdiv : (bIv.hi : ℝ) / (S : ℝ) ≤ ((FixedIv.ofFrac 249 1000).lo : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (Int.cast_le.mpr hSlope.2) S_pos_real.le
              norm_num at h2; exact hbC.2.trans (hdiv.trans h2)
            have hd0_mem : Real.pi / 8 ∈ Set.Ioo (23 / 100 : ℝ) (2 * Real.arcsin upperRadius) := by
              have h1 := (FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide)).2
              have hlt1 := div_lt_div_of_pos_right ((Int.cast_lt (R := ℝ)).mpr hD0Dom.1.1) S_pos_real
              have hlt2 := div_lt_div_of_pos_right ((Int.cast_lt (R := ℝ)).mpr hD0Dom.1.2) S_pos_real
              norm_num at h1; exact ⟨by linarith [hd0C.1], by linarith [hd0C.2, h2AC.1]⟩
            have hB4 := lemma_B4_ccw_order D hU
            have hB3 := lemma_B3_scaled D hU k
            have hd_pos := hB4.2.2.1 k
            set d := scaledPolarGap D k
            set t1 := scaledFootprintHalfAngle D (D.boundary.owner k)
            set t2 := scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k))
            have ht1 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaledFootprintHalfAngle_mem D hU k
            have ht2 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
            rw [alphaMax_Q0_eq] at ht1 ht2
            have hd_le_sum : d ≤ t1 + t2 := hB3.2
            have hd_le_2a : d ≤ 2 * Real.arcsin upperRadius := by linarith [ht1.2, ht2.2]
            set s1 := scaledNormRadius D (D.boundary.owner k)
            set s2 := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
            have hs1_eq : s1 = radialRho upperRadius t1 := scaledNormRadius_eq_radialRho D hU k
            have hs2_eq : s2 = radialRho upperRadius t2 := scaledNormRadius_eq_radialRho D hU (D.boundary.next k)
            have hsec_eq : scaledSectorArea D k / upperRadius ^ 2 = (1 / 2) * s1 * s2 * Real.sin d :=
              scaledSectorArea_normalized D k
            have hne_ab : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
              D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; omega) k
            set z := sqDist (scaledCenter D (D.boundary.owner k))
                (scaledCenter D (D.boundary.owner (D.boundary.next k))) / upperRadius ^ 2
            have hcap := soo_face_cap_35 D hU (boundaryEdgeFace D k) hs_a hs_b hne_ab hs_mem
              (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)
            have hz0 : 0 ≤ z := hcap.1.le
            have hz4 : z ≤ 4 := hcap.2.1
            have hface_cap : scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 + p35 * γ ≤
                max (capAngleFn p35 z) (hObt35 z) := hcap.2.2
            have hchain1 := chain_polar_span_eq D hU k (r := 1) le_rfl (by decide)
            have hang1 : angle (scaledCenter D (D.boundary.owner k))
                (scaledCenter D (D.boundary.owner (D.boundary.next k))) = d := by
              have hsp : chainPolarSpan D 1 k = d := by unfold chainPolarSpan; rw [Fin.sum_univ_one]; rfl
              simpa only [show ownerStep D 1 k = D.boundary.next k from rfl, hsp] using hchain1.2.2.1
            have hsq_chord : z = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
              dsimp [z]; rw [sqDist_div_U_sq_eq_chordSq, hang1, chordSq_eq_cos]
              dsimp only [s1, s2, scaledNormRadius]; ring
            have hband1 := lemma_B1_radial_band D hU k
            have hband2 := lemma_B1_radial_band D hU (D.boundary.next k)
            have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
            have hM0_lt : M0 < 36 / 10 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
            have hM2_le : M0 ^ 2 ≤ s1 * s2 := by rw [_root_.sq]; exact mul_le_mul hband1.1.le hband2.1.le hM0_pos.le (by linarith [hband1.1])
            have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_mem_Icc ⟨hd_pos.le, by linarith [Real.pi_gt_three]⟩
            have hsec_M2 : (1 / 2) * M0 ^ 2 * Real.sin d ≤ (1 / 2) * s1 * s2 * Real.sin d := by
              have hmul := mul_le_mul_of_nonneg_right hM2_le hsin_nn
              linarith only [hmul]
            have hc_le : ∀ {p q : Int}, p ≤ q → (p : ℝ) / (S : ℝ) ≤ (q : ℝ) / (S : ℝ) :=
              fun h => div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr h) S_pos_real.le
            have hc_lt : ∀ {p q : Int}, p < q → (p : ℝ) / (S : ℝ) < (q : ℝ) / (S : ℝ) :=
              fun h => div_lt_div_of_pos_right ((Int.cast_lt (R := ℝ)).mpr h) S_pos_real
            have hsmall_mono : ∀ {x dh : ℝ}, 0 < x → x ≤ dh → dh ≤ 23 / 100 →
                (1 / 2) * M0 ^ 2 * Real.sin dh - dg * dh ≤ (1 / 2) * M0 ^ 2 * Real.sin x - dg * x :=
              fun hx hxd hdh => b16_small_mono hdg_ge9 hx hxd hdh
            have hgoal_rew : (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 -
                p35 * γ + A0 =
                (1 / 2) * s1 * s2 * Real.sin d - (scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 + p35 * γ) + A0 := by
              rw [sub_div, hsec_eq]; ring
            rw [hgoal_rew]
            have htan_ac : capAngleFn p35 z ≤ aAc + b * z := by
              have h := capAngleFn_le_tangent (p := p35) (zr := 2499142 / 1000000) (z := z)
                (by unfold p35; norm_num) (by unfold p35; norm_num) (by norm_num) (by norm_num) hz0 hz4
              dsimp [aAc, b]; linarith
            have hlin_bd : ∀ {v : ℝ}, v ≤ aAc + b * z → (23 / 100 : ℝ) ≤ d →
                dg * d - Bd ≤ (1 / 2) * s1 * s2 * Real.sin d - v + A0 := by
              intro v hv hbig
              have hvar := radial_variance_product_ge ht1 ht2 hd_pos.le hd_le_sum
              rw [← hs1_eq, ← hs2_eq] at hvar
              have hw_mono : MonotoneOn (fun x => Real.sin x - 4 * b * (1 - Real.cos x))
                  (Set.Icc (23 / 100 : ℝ) (2 * Real.arcsin upperRadius)) := by
                apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
                · intro x _; exact ((Real.hasDerivAt_sin x).sub (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (4 * b))).differentiableAt.differentiableWithinAt
                · intro x hx; rw [interior_Icc] at hx
                  have hhd : HasDerivAt (fun x => Real.sin x - 4 * b * (1 - Real.cos x)) (Real.cos x - 4 * b * Real.sin x) x :=
                    ((Real.hasDerivAt_sin x).sub (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (4 * b))).congr_deriv (by ring)
                  rw [hhd.deriv]
                  have hsin_le : Real.sin x ≤ 1 / 2 := (Real.sin_le (by linarith only [hx.1])).trans (by linarith only [hx.2, h2A_lt])
                  have hcos_ge : (4 / 5 : ℝ) ≤ Real.cos x := by nlinarith only [Real.one_sub_sq_div_two_le_cos (x := x), hx.1, hx.2, h2A_lt]
                  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨by linarith only [hx.1], by linarith only [hx.2, h2A_lt, Real.pi_gt_three]⟩
                  nlinarith only [hb0, hb249, hsin_le, hcos_ge, hsin_nn]
              have hRW := checkB16RadWOk_ok
              unfold checkB16RadWOk at hRW
              rw [hv0] at hRW; dsimp only at hRW; rw [hs0, hg0] at hRW
              cases hg30 : evalTaxedOrdPointIv bIv (FixedIv.ofFrac 30 100) with
              | none => rw [hg30] at hRW; cases hRW
              | some p30 =>
                rcases p30 with ⟨g30Iv, g30pIv⟩; rw [hg30] at hRW
                cases hg35 : evalTaxedOrdPointIv bIv (FixedIv.ofFrac 35 100) with
                | none => rw [hg35] at hRW; cases hRW
                | some p35p =>
                  rcases p35p with ⟨g35Iv, g35pIv⟩; rw [hg35] at hRW
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRW
                  obtain ⟨⟨⟨⟨hW35Ok, hS30Ok⟩, hS35Ok⟩, h30lt35⟩, h35ltD0⟩ := hRW
                  have hc23 : (FixedIv.ofFrac 23 100).Contains (23 / 100 : ℝ) := by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide)
                  have hc30 : (FixedIv.ofFrac 30 100).Contains (30 / 100 : ℝ) := by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 30) (den := 100) (by decide)
                  have hc35 : (FixedIv.ofFrac 35 100).Contains (35 / 100 : ℝ) := by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 35) (den := 100) (by decide)
                  have hWofC : ∀ {x : ℝ} {xIv : FixedIv}, xIv.Contains x →
                      (FixedIv.mul (FixedIv.ofFrac 9 10) (FixedIv.sub xIv.sin (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one xIv.cos))))).Contains
                        ((9 / 10 : ℝ) * (Real.sin x - 4 * b * (1 - Real.cos x))) := fun {x} {xIv} hx => by
                    have h1 := FixedIv.sub_contains (FixedIv.sin_contains hx)
                      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hx))))
                    have h2 := FixedIv.mul_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 9) (den := 10) (by decide)) h1
                    have heq : (9 / 10 : ℝ) * (Real.sin x - 4 * (capAngleDeriv p35 (2499142 / 1000000) * (1 - Real.cos x))) =
                        (9 / 10 : ℝ) * (Real.sin x - 4 * b * (1 - Real.cos x)) := by dsimp [b]; ring
                    exact heq ▸ h2
                  have hgap_eq : ∀ {a : ℝ}, 0 ≤ (9 / 10 : ℝ) * (Real.sin d - 4 * b * (1 - Real.cos d)) - a →
                      taxedOrdFn b d + (a - b) * (s1 - s2) ^ 2 ≤ (1 / 2) * s1 * s2 * Real.sin d - b * z := fun {a} ha => by
                    unfold taxedOrdFn; rw [hsq_chord]
                    have hw_nn : 0 ≤ Real.sin d - 4 * b * (1 - Real.cos d) := by
                      have hsin23 : (2 / 10 : ℝ) ≤ Real.sin (23 / 100) := by
                        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 23 / 100)
                        linarith only [h]
                      have hcos23 : 1 - (23 / 100 : ℝ) ^ 2 / 2 ≤ Real.cos (23 / 100) := Real.one_sub_sq_div_two_le_cos
                      have hw23_nn : 0 ≤ Real.sin (23 / 100) - 4 * b * (1 - Real.cos (23 / 100)) := by nlinarith only [hb0, hb249, hsin23, hcos23]
                      exact hw23_nn.trans (hw_mono ⟨le_rfl, by linarith only [hd0_mem.1, hd0_mem.2]⟩ ⟨hbig, hd_le_2a⟩ hbig)
                    have hmul := mul_le_mul_of_nonneg_right hvar (by linarith only [hw_nn] : 0 ≤ (1 / 2) * (Real.sin d - 4 * b * (1 - Real.cos d)))
                    have hsq := mul_le_mul_of_nonneg_right ha (sq_nonneg (s1 - s2))
                    linarith only [hmul, hsq]
                  have hdiff_le : (s1 - s2) ^ 2 ≤ (S0 - M0) ^ 2 := by
                    have h1 : |s1 - s2| ≤ S0 - M0 := abs_le.mpr ⟨by linarith only [hband1.1, hband2.2], by linarith only [hband1.2, hband2.1]⟩
                    rw [← sq_abs (s1 - s2)]; exact sq_le_sq' (by linarith only [abs_nonneg (s1 - s2), h1]) h1
                  have hslack_anti : AntitoneOn (fun x => taxedOrdFn b x - (taxedOrdFn b (Real.pi / 8) + dg * (x - Real.pi / 8)))
                      (Set.Icc (23 / 100 : ℝ) (Real.pi / 8)) := by
                    have hconv := taxedOrdFn_convexOn_35 hb0 hb249 rfl
                    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                    · exact fun x hx => ((hasDerivAt_taxedOrdFn (by linarith only [hx.1, show (0 : ℝ) < 23 / 100 by norm_num]) (by linarith only [hx.2, hd0_mem.2])).sub
                        ((hasDerivAt_const x _).add (((hasDerivAt_id x).sub_const _).const_mul dg))).continuousAt.continuousWithinAt
                    · exact fun x hx => by
                        rw [interior_Icc] at hx
                        exact ((hasDerivAt_taxedOrdFn (by linarith only [hx.1, show (0 : ℝ) < 23 / 100 by norm_num]) (by linarith only [hx.2, hd0_mem.2])).sub
                          ((hasDerivAt_const x _).add (((hasDerivAt_id x).sub_const _).const_mul dg))).differentiableAt.differentiableWithinAt
                    · intro x hx; rw [interior_Icc] at hx
                      have hhd : HasDerivAt (fun x => taxedOrdFn b x - (taxedOrdFn b (Real.pi / 8) + dg * (x - Real.pi / 8))) (taxedOrdDeriv b x - dg) x :=
                        ((hasDerivAt_taxedOrdFn (by linarith only [hx.1, show (0 : ℝ) < 23 / 100 by norm_num]) (by linarith only [hx.2, hd0_mem.2])).sub
                          ((hasDerivAt_const x _).add (((hasDerivAt_id x).sub_const _).const_mul dg))).congr_deriv (by ring)
                      rw [hhd.deriv]
                      have h023 : (0 : ℝ) < 23 / 100 := by norm_num
                      have h1 := convex_tangent_le hconv
                        ⟨hx.1, by linarith only [hx.2, hd0_mem.2]⟩
                        (hasDerivAt_taxedOrdFn (by linarith only [h023, hx.1]) (by linarith only [hx.2, hd0_mem.2]))
                        ⟨hd0_mem.1.le, hd0_mem.2.le⟩
                      have h2 := convex_tangent_le hconv hd0_mem
                        (hasDerivAt_taxedOrdFn (by linarith only [h023, hd0_mem.1]) hd0_mem.2)
                        ⟨hx.1.le, by linarith only [hx.2, hd0_mem.2]⟩
                      have hsub_pos : 0 < Real.pi / 8 - x := by linarith only [hx.2]
                      have hprod : 0 ≤ (dg - taxedOrdDeriv b x) * (Real.pi / 8 - x) := by dsimp only [dg]; linarith only [h1, h2]
                      have := nonneg_of_mul_nonneg_left hprod hsub_pos
                      linarith only [this]
                  have htax_lb : taxedOrdFn b (Real.pi / 8) + dg * (d - Real.pi / 8) ≤ (1 / 2) * s1 * s2 * Real.sin d - b * z := by
                    have h35_lt_d0 : (35 / 100 : ℝ) < Real.pi / 8 := by linarith only [hc35.2, hd0C.1, hc_lt h35ltD0]
                    have h30_lt_35 : (30 / 100 : ℝ) < 35 / 100 := by norm_num
                    have hSM2C : (FixedIv.sq (FixedIv.sub s0Iv m30Iv)).Contains ((S0 - M0) ^ 2) := FixedIv.sq_contains (FixedIv.sub_contains hS0C hM0C)
                    have htangC (x : ℝ) (xIv : FixedIv) (hxC : xIv.Contains x) :
                        (FixedIv.add g0Iv (FixedIv.mul dgIv (FixedIv.sub xIv b16D0Iv))).Contains
                          (taxedOrdFn b (Real.pi / 8) + dg * (x - Real.pi / 8)) :=
                      FixedIv.add_contains hg0C (FixedIv.mul_contains hdgC (FixedIv.sub_contains hxC hd0C))
                    have hbd_step {a x : ℝ} (ha_le : a ≤ (9 / 10 : ℝ) * (Real.sin d - 4 * b * (1 - Real.cos d)))
                        (ha_le_b : a ≤ b) (hd_le_x : d ≤ x) (hx_mem : x ∈ Set.Icc (23 / 100 : ℝ) (Real.pi / 8))
                        (hok : (b - a) * (S0 - M0) ^ 2 ≤ taxedOrdFn b x - (taxedOrdFn b (Real.pi / 8) + dg * (x - Real.pi / 8))) :
                        taxedOrdFn b (Real.pi / 8) + dg * (d - Real.pi / 8) ≤ (1 / 2) * s1 * s2 * Real.sin d - b * z := by
                      have h1 := hgap_eq (sub_nonneg.mpr ha_le)
                      have h2 := hslack_anti ⟨hbig, hd_le_x.trans hx_mem.2⟩ hx_mem hd_le_x
                      have h3 := mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr ha_le_b)
                      linarith only [h1, h2, h3, hok]
                    by_cases hd30 : d ≤ 30 / 100
                    · have hW23 := hWofC hc23
                      have hW23_le_d : (9 / 10 : ℝ) * (Real.sin (23 / 100) - 4 * b * (1 - Real.cos (23 / 100))) ≤
                          (9 / 10 : ℝ) * (Real.sin d - 4 * b * (1 - Real.cos d)) :=
                        mul_le_mul_of_nonneg_left (hw_mono ⟨le_rfl, by linarith only [hd0_mem.1, hd0_mem.2]⟩ ⟨hbig, hd_le_2a⟩ hbig) (by norm_num)
                      have hg30C := (evalTaxedOrdPointIv_sound hg30 hbC hc30).1
                      have hpenC := (FixedIv.mul_contains (FixedIv.sub_contains hbC hW23) hSM2C).2
                      have hskC := (FixedIv.sub_contains hg30C (htangC _ _ hc30)).1
                      have hok := hpenC.trans ((hc_le hS30Ok).trans hskC)
                      by_cases hle_b : (9 / 10 : ℝ) * (Real.sin (23 / 100) - 4 * b * (1 - Real.cos (23 / 100))) ≤ b
                      · exact hbd_step hW23_le_d hle_b hd30 ⟨by norm_num, by linarith only [h30_lt_35, h35_lt_d0]⟩ hok
                      · have h1 := hgap_eq (sub_nonneg.mpr (le_of_not_ge hle_b |>.trans hW23_le_d))
                        have htan := convex_tangent_le (taxedOrdFn_convexOn_35 hb0 hb249 rfl) hd0_mem
                          (hasDerivAt_taxedOrdFn (by linarith only [hd0_mem.1]) hd0_mem.2) ⟨hbig, hd_le_2a⟩
                        have hzero : (b - b) * (s1 - s2) ^ 2 = 0 := by ring
                        linarith only [h1, htan, hzero]
                    · by_cases hd35 : d ≤ 35 / 100
                      · have hW30 := hWofC hc30
                        have hW30_le_d : (9 / 10 : ℝ) * (Real.sin (30 / 100) - 4 * b * (1 - Real.cos (30 / 100))) ≤
                            (9 / 10 : ℝ) * (Real.sin d - 4 * b * (1 - Real.cos d)) :=
                          mul_le_mul_of_nonneg_left (hw_mono ⟨by norm_num, by linarith only [h30_lt_35, h35_lt_d0, hd0_mem.2]⟩ ⟨hbig, hd_le_2a⟩ (le_of_not_ge hd30)) (by norm_num)
                        have hg35C := (evalTaxedOrdPointIv_sound hg35 hbC hc35).1
                        have hpenC := (FixedIv.mul_contains (FixedIv.sub_contains hbC hW30) hSM2C).2
                        have hskC := (FixedIv.sub_contains hg35C (htangC _ _ hc35)).1
                        have hok := hpenC.trans ((hc_le hS35Ok).trans hskC)
                        by_cases hle_b : (9 / 10 : ℝ) * (Real.sin (30 / 100) - 4 * b * (1 - Real.cos (30 / 100))) ≤ b
                        · exact hbd_step hW30_le_d hle_b hd35 ⟨by norm_num, h35_lt_d0.le⟩ hok
                        · have h1 := hgap_eq (sub_nonneg.mpr (le_of_not_ge hle_b |>.trans hW30_le_d))
                          have htan := convex_tangent_le (taxedOrdFn_convexOn_35 hb0 hb249 rfl) hd0_mem
                            (hasDerivAt_taxedOrdFn (by linarith only [hd0_mem.1]) hd0_mem.2) ⟨hbig, hd_le_2a⟩
                          have hzero : (b - b) * (s1 - s2) ^ 2 = 0 := by ring
                          linarith only [h1, htan, hzero]
                      · have hW35 := hWofC hc35
                        have hb_le_35 : b ≤ (9 / 10 : ℝ) * (Real.sin (35 / 100) - 4 * b * (1 - Real.cos (35 / 100))) :=
                          hbC.2.trans ((hc_le hW35Ok).trans hW35.1)
                        have h35_le_d := mul_le_mul_of_nonneg_left (hw_mono ⟨by norm_num, by linarith only [h35_lt_d0, hd0_mem.2]⟩ ⟨hbig, hd_le_2a⟩ (le_of_not_ge hd35)) (by norm_num : (0 : ℝ) ≤ 9 / 10)
                        have h1 := hgap_eq (sub_nonneg.mpr (hb_le_35.trans h35_le_d))
                        have htan := convex_tangent_le (taxedOrdFn_convexOn_35 hb0 hb249 rfl) hd0_mem
                          (hasDerivAt_taxedOrdFn (by linarith only [hd0_mem.1]) hd0_mem.2) ⟨hbig, hd_le_2a⟩
                        have hzero : (b - b) * (s1 - s2) ^ 2 = 0 := by ring
                        linarith only [h1, htan, hzero]
                  dsimp only [Bd, dg] at *; linarith only [htax_lb, hv]
            by_cases hbig : (23 / 100 : ℝ) ≤ d
            · rcases le_max_iff.mp hface_cap with hac | hob
              · exact hlin_bd (hac.trans htan_ac) hbig
              · by_cases hz168 : (168 / 100 : ℝ) ≤ z
                · have hh_le_tan : hObt35 z ≤ aAc + b * z := by
                    have hchk_seg : ∀ {zl zh : ℝ} {zlIv zhIv hIv : FixedIv},
                        zlIv.Contains zl → zhIv.Contains zh → evalHObt35Iv zhIv = some hIv →
                        zl ≤ z → z ≤ zh → zh ≤ 4 → 168 / 100 ≤ zl →
                        hIv.hi ≤ (FixedIv.add (FixedIv.sub v0Iv (FixedIv.mul bIv b16Z0Iv)) (FixedIv.mul bIv zlIv)).lo →
                        hObt35 z ≤ aAc + b * z := by
                      intro zl zh zlIv zhIv hIv hzlC hzhC heh h1 h2 h4 h168 hok
                      have hm := hObt35_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h4⟩ h2
                      have hhC := (evalHObt35Iv_sound heh hzhC).2
                      have hlC := (FixedIv.add_contains haAcC (FixedIv.mul_contains hbC hzlC)).1
                      have hdiv := hc_le hok
                      have hbm := mul_le_mul_of_nonneg_left h1 hb0
                      exact hm.trans (hhC.trans (hdiv.trans (hlC.trans (by change aAc + b * zl ≤ aAc + b * z; linarith only [hbm]))))
                    obtain ⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hSeg
                    by_cases c1 : z ≤ 175 / 100
                    · cases hh : evalHObt35Iv (FixedIv.ofFrac 175 100) with
                      | none => rw [hh] at hs1; cases hs1
                      | some hIv =>
                        rw [hh] at hs1
                        have ha : (FixedIv.ofFrac 168 100).Contains (168 / 100 : ℝ) := by
                          simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 168) (den := 100) (by decide)
                        have hb : (FixedIv.ofFrac 175 100).Contains (175 / 100 : ℝ) := by
                          simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 175) (den := 100) (by decide)
                        exact hchk_seg ha hb hh hz168 c1 (by norm_num) le_rfl (of_decide_eq_true hs1)
                    · by_cases c2 : z ≤ 195 / 100
                      · cases hh : evalHObt35Iv (FixedIv.ofFrac 195 100) with
                        | none => rw [hh] at hs2; cases hs2
                        | some hIv =>
                          rw [hh] at hs2
                          have ha : (FixedIv.ofFrac 175 100).Contains (175 / 100 : ℝ) := by
                            simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 175) (den := 100) (by decide)
                          have hb : (FixedIv.ofFrac 195 100).Contains (195 / 100 : ℝ) := by
                            simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 195) (den := 100) (by decide)
                          exact hchk_seg ha hb hh (le_of_not_ge c1) c2 (by norm_num) (by norm_num) (of_decide_eq_true hs2)
                      · by_cases c3 : z ≤ 25 / 10
                        · cases hh : evalHObt35Iv (FixedIv.ofFrac 25 10) with
                          | none => rw [hh] at hs3; cases hs3
                          | some hIv =>
                            rw [hh] at hs3
                            have ha : (FixedIv.ofFrac 195 100).Contains (195 / 100 : ℝ) := by
                              simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 195) (den := 100) (by decide)
                            have hb : (FixedIv.ofFrac 25 10).Contains (25 / 10 : ℝ) := by
                              simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 25) (den := 10) (by decide)
                            exact hchk_seg ha hb hh (le_of_not_ge c2) c3 (by norm_num) (by norm_num) (of_decide_eq_true hs3)
                        · by_cases c4 : z ≤ 32 / 10
                          · cases hh : evalHObt35Iv (FixedIv.ofFrac 32 10) with
                            | none => rw [hh] at hs4; cases hs4
                            | some hIv =>
                              rw [hh] at hs4
                              have ha : (FixedIv.ofFrac 25 10).Contains (25 / 10 : ℝ) := by
                                simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 25) (den := 10) (by decide)
                              have hb : (FixedIv.ofFrac 32 10).Contains (32 / 10 : ℝ) := by
                                simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 32) (den := 10) (by decide)
                              exact hchk_seg ha hb hh (le_of_not_ge c3) c4 (by norm_num) (by norm_num) (of_decide_eq_true hs4)
                          · cases hh : evalHObt35Iv (FixedIv.ofFrac 4 1) with
                            | none => rw [hh] at hs5; cases hs5
                            | some hIv =>
                              rw [hh] at hs5
                              have ha : (FixedIv.ofFrac 32 10).Contains (32 / 10 : ℝ) := by
                                simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 32) (den := 10) (by decide)
                              have hb : (FixedIv.ofFrac 4 1).Contains (4 : ℝ) := by
                                simpa only [Int.cast_ofNat, Int.cast_one, div_one] using FixedIv.ofFrac_contains (num := 4) (den := 1) (by decide)
                              exact hchk_seg ha hb hh (le_of_not_ge c4) hz4 le_rfl (by norm_num) (of_decide_eq_true hs5)
                  exact hlin_bd (hob.trans hh_le_tan) hbig
                · push Not at hz168
                  have hz_lo23 : 2 * M0 ^ 2 * (1 - Real.cos (23 / 100)) ≤ z := by
                    have hc : Real.cos d ≤ Real.cos (23 / 100) :=
                      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
                        ⟨hd_pos.le, by linarith only [hd_le_2a, h2A_lt, Real.pi_gt_three]⟩ hbig
                    rw [hsq_chord]; nlinarith only [sq_nonneg (s1 - s2), hM2_le, hc, Real.cos_le_one (23 / 100 : ℝ)]
                  have hz23C := FixedIv.mul_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hM2C)
                    (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide))))
                  cases hhL : evalHObt35Iv (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq m30Iv)) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 23 100)))) with
                  | none => rw [hhL] at hMid; cases hMid
                  | some hL =>
                    cases hhR : evalHObt35Iv (FixedIv.ofFrac 168 100) with
                    | none => rw [hhL, hhR] at hMid; cases hMid
                    | some hR =>
                      rw [hhL, hhR] at hMid; simp only [decide_eq_true_eq, and_assoc] at hMid
                      obtain ⟨hDiffLe, hMidOk, hd1Lo, hd1Hi, hz23_167⟩ := hMid
                      have hz23_le167 : 2 * M0 ^ 2 * (1 - Real.cos (23 / 100)) ≤ 167 / 100 := by
                        have h1 := (FixedIv.ofFrac_contains (num := 167) (den := 100) (by decide)).1
                        have hdiv := hc_le hz23_167
                        have h167 : ((167 : Int) : ℝ) / ((100 : Int) : ℝ) = (167 : ℝ) / 100 := by norm_num
                        rw [h167] at h1
                        exact hz23C.2.trans (hdiv.trans h1)
                      have hobt_le := hObt35_le_ends (mul_nonneg (by positivity) (by linarith [Real.cos_le_one (23 / 100 : ℝ)]))
                        hz_lo23 hz168.le (by norm_num) hz23_le167 le_rfl
                      have hhLC := evalHObt35Iv_sound hhL hz23C
                      have hhRC := evalHObt35Iv_sound hhR (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 168) (den := 100) (by decide))
                      have hmax_le : max (hObt35 (2 * M0 ^ 2 * (1 - Real.cos (23 / 100)))) (hObt35 (168 / 100)) ≤
                          ((max hL.hi hR.hi : Int) : ℝ) / (S : ℝ) :=
                        max_le (hhLC.2.trans (hc_le (le_max_left hL.hi hR.hi)))
                          (hhRC.2.trans (hc_le (le_max_right hL.hi hR.hi)))
                      have h0_le : taxedOrdFn 0 d ≤ (1 / 2) * s1 * s2 * Real.sin d := by
                        have hvar := radial_variance_product_ge ht1 ht2 hd_pos.le hd_le_sum
                        rw [← hs1_eq, ← hs2_eq] at hvar
                        unfold taxedOrdFn; simp only [mul_zero, zero_mul, sub_zero]
                        have hle_prod : radialRho upperRadius (d / 2) ^ 2 ≤ s1 * s2 := by
                          linarith only [hvar, sq_nonneg (s1 - s2)]
                        have hmul := mul_le_mul_of_nonneg_right hle_prod hsin_nn
                        linarith only [hmul]
                      have hd1_mem : (32 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin upperRadius) := by
                        have h1 := FixedIv.ofFrac_contains (num := 32) (den := 100) (by decide)
                        have hlt2 := hc_lt hd1Hi
                        norm_num at h1; exact ⟨by norm_num, by linarith only [h1.2, h2AC.1, hlt2]⟩
                      have htan0 := convex_tangent_le (taxedOrdFn_convexOn (Or.inl ⟨rfl, rfl⟩)) hd1_mem
                        (hasDerivAt_taxedOrdFn hd1_mem.1.le hd1_mem.2) ⟨hd_pos.le, hd_le_2a⟩
                      have hdiff_np : taxedOrdDeriv 0 (32 / 100) - dg ≤ 0 := by
                        have hsub := (FixedIv.sub_contains hg1pC hdgC).2
                        have hdiv : ((FixedIv.sub g1pIv dgIv).hi : ℝ) / (S : ℝ) ≤ 0 :=
                          div_nonpos_of_nonpos_of_nonneg (by simpa only [Int.cast_zero] using (Int.cast_le (R := ℝ)).mpr hDiffLe) S_pos_real.le
                        exact (hsub.trans hdiv)
                      have hlin_min : (taxedOrdFn 0 (32 / 100) - taxedOrdDeriv 0 (32 / 100) * (32 / 100)) +
                          (taxedOrdDeriv 0 (32 / 100) - dg) * (2 * Real.arcsin upperRadius) ≤
                          taxedOrdFn 0 (32 / 100) + taxedOrdDeriv 0 (32 / 100) * (d - 32 / 100) - dg * d := by
                        have hmul := mul_le_mul_of_nonpos_left hd_le_2a hdiff_np
                        linarith only [hmul]
                      have hd1C : (FixedIv.ofFrac 32 100).Contains (32 / 100 : ℝ) := by
                        simpa using FixedIv.ofFrac_contains (num := 32) (den := 100) (by decide)
                      have htotC := (FixedIv.add_contains (FixedIv.add_contains
                        (FixedIv.add_contains (FixedIv.sub_contains hg1C (FixedIv.mul_contains hg1pC hd1C))
                          (FixedIv.mul_contains (FixedIv.sub_contains hg1pC hdgC) h2AC)) a0Iv_contains) hBdC).1
                      have hdiv := hc_le hMidOk
                      have hchain : hObt35 z ≤ (taxedOrdFn 0 (32 / 100) - taxedOrdDeriv 0 (32 / 100) * (32 / 100)) +
                          (taxedOrdDeriv 0 (32 / 100) - dg) * (2 * Real.arcsin upperRadius) + A0 + Bd :=
                        (hobt_le.trans hmax_le).trans (hdiv.trans htotC)
                      linarith only [hchain, hlin_min, htan0, h0_le, hob]
            · push Not at hbig
              have hS0_ge : M0 ≤ S0 := by
                unfold M0 S0 Q0 upperRadius upperRadiusQ
                rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
              have hdiff_le : (s1 - s2) ^ 2 ≤ (S0 - M0) ^ 2 := by
                have h1 : |s1 - s2| ≤ S0 - M0 := abs_le.mpr ⟨by linarith [hband1.1, hband2.2], by linarith [hband1.2, hband2.1]⟩
                rw [← sq_abs (s1 - s2)]; exact sq_le_sq' (by linarith [abs_nonneg (s1 - s2)]) h1
              have hprod_le : s1 * s2 ≤ S0 ^ 2 := by rw [_root_.sq]; exact mul_le_mul hband1.2.le hband2.2.le (by linarith [hband2.1]) (by linarith)
              have hcos_ge : Real.cos (23 / 100) ≤ Real.cos d :=
                Real.strictAntiOn_cos.antitoneOn ⟨hd_pos.le, by linarith [Real.pi_gt_three]⟩
                  ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hbig.le
              have hz_hi : z ≤ (S0 - M0) ^ 2 + 2 * S0 ^ 2 * (1 - Real.cos (23 / 100)) := by
                rw [hsq_chord]
                have := mul_le_mul hprod_le (by linarith : 1 - Real.cos d ≤ 1 - Real.cos (23 / 100))
                  (by linarith [Real.cos_le_one d]) (sq_nonneg S0)
                linarith
              have hzSmC : (FixedIv.add (FixedIv.sq (FixedIv.sub s0Iv m30Iv))
                  (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq s0Iv))
                    (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 23 100))))).Contains
                  ((S0 - M0) ^ 2 + 2 * S0 ^ 2 * (1 - Real.cos (23 / 100))) :=
                FixedIv.add_contains (FixedIv.sq_contains (FixedIv.sub_contains hS0C hM0C))
                  (FixedIv.mul_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 (FixedIv.sq_contains hS0C))
                    (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide)))))
              have hzsm_lt2 : (S0 - M0) ^ 2 + 2 * S0 ^ 2 * (1 - Real.cos (23 / 100)) < 2 := by
                have h2 := (FixedIv.ofInt_contains 2).1
                have hlt := hc_lt hZsmLe2
                norm_num at h2; linarith only [hzSmC.2, hlt, h2]
              rcases le_max_iff.mp hface_cap with hac | hob
              · cases hvSm : evalCapAngle35Iv (FixedIv.add (FixedIv.sq (FixedIv.sub s0Iv m30Iv))
                    (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq s0Iv))
                      (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 23 100))))) with
                | none => rw [hvSm] at hAcSm; cases hAcSm
                | some p =>
                  rcases p with ⟨vSm, _⟩; rw [hvSm] at hAcSm
                  have hvSmC := (evalCapAngle35Iv_sound hvSm hzSmC).1
                  have hm : MonotoneOn (capAngleFn p35) (Set.Icc (0 : ℝ) 2) := by
                    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold capAngleFn; fun_prop)
                    · intro x hx; rw [interior_Icc] at hx
                      exact (hasDerivAt_capAngleFn hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
                    · intro x hx; rw [interior_Icc] at hx
                      rw [(hasDerivAt_capAngleFn hx.1 (by linarith [hx.2])).deriv]
                      unfold capAngleDeriv p35; apply add_nonneg <;> apply div_nonneg <;>
                        linarith [hx.2, Real.sqrt_nonneg x, Real.sqrt_nonneg (4 * x - x ^ 2)]
                  have hcap_le := hm ⟨hz0, by linarith⟩ ⟨by linarith, hzsm_lt2.le⟩ hz_hi
                  have hsm := hsmall_mono hd_pos hbig.le le_rfl
                  have d23C : (FixedIv.ofFrac 23 100).Contains (23 / 100 : ℝ) := by
                    simpa using FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide)
                  have hlC := (FixedIv.sub_contains (FixedIv.mul_contains hdgC d23C)
                    (FixedIv.mul_contains hHalfM2C (FixedIv.sin_contains d23C))).2
                  have hrC := (FixedIv.add_contains (FixedIv.sub_contains a0Iv_contains hvSmC) hBdC).1
                  have hdiv := hc_le (of_decide_eq_true hAcSm)
                  have hcap_hac : scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 + p35 * γ ≤
                      capAngleFn p35 ((S0 - M0) ^ 2 + 2 * S0 ^ 2 * (1 - Real.cos (23 / 100))) := hac.trans hcap_le
                  have hchain := hlC.trans (hdiv.trans hrC)
                  dsimp only [Bd, dg, aAc, b] at hchain hsm ⊢
                  linarith only [hsm, hsec_M2, hcap_hac, hchain]
              · have hobt_step : ∀ {dh : ℝ} {dhIv hIv h2Iv : FixedIv},
                    d ≤ dh → dh ≤ 23 / 100 → dhIv.Contains dh →
                    evalHObt35Iv (FixedIv.ofInt 2) = some h2Iv →
                    hObt35 z ≤ (hIv.hi : ℝ) / (S : ℝ) →
                    hIv.lo ≤ hIv.hi →
                    h2Iv.hi ≤ hIv.hi →
                    (FixedIv.sub (FixedIv.mul dgIv dhIv) (FixedIv.mul (FixedIv.divPosInt (FixedIv.sq m30Iv) 2) (FixedIv.sin dhIv))).hi ≤
                      (FixedIv.add (FixedIv.sub a0Iv hIv) (FixedIv.sub (FixedIv.sub (FixedIv.mul dgIv b16D0Iv) g0Iv)
                        (FixedIv.sub a0Iv (FixedIv.sub v0Iv (FixedIv.mul bIv b16Z0Iv))))).lo →
                    dg * d - Bd ≤ (1 / 2) * s1 * s2 * Real.sin d - hObt35 z + A0 := by
                  intro dh dhIv hIv h2Iv hddh hdh23 hdhC _ hhle hlo_hi _ hok
                  have hsm := hsmall_mono hd_pos hddh hdh23
                  have hlC := (FixedIv.sub_contains (FixedIv.mul_contains hdgC hdhC)
                    (FixedIv.mul_contains hHalfM2C (FixedIv.sin_contains hdhC))).2
                  have hdiv := hc_le hok
                  have hrC := (FixedIv.add_contains (FixedIv.sub_contains a0Iv_contains
                    (⟨hc_le hlo_hi, le_rfl⟩ : hIv.Contains ((hIv.hi : ℝ) / (S : ℝ)))) hBdC).1
                  have hchain := hlC.trans (hdiv.trans hrC)
                  dsimp only [Bd, dg, aAc, b] at hchain hsm ⊢
                  linarith only [hsm, hsec_M2, hhle, hchain]
                cases hh2 : evalHObt35Iv (FixedIv.ofInt 2) with
                | none => rw [hh2] at hObt1; cases hObt1
                | some h2Iv =>
                  have hh2C := (evalHObt35Iv_sound hh2 (by simpa using FixedIv.ofInt_contains 2)).2
                  by_cases c1 : d ≤ 16 / 100
                  · rw [hh2] at hObt1; simp only [Bool.true_and, decide_eq_true_eq] at hObt1
                    have hle := hObt35_le_ends le_rfl hz0 (hz_hi.trans hzsm_lt2.le) (by norm_num) (by norm_num) (by norm_num)
                    have h0_eq : hObt35 0 = p35 * Real.pi := by
                      unfold hObt35; simp only [Real.sqrt_zero, zero_div, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.arcsin_zero, zero_add]
                    have h0Civ := FixedIv.mul_contains (by simpa [p35] using FixedIv.ofFrac_contains (num := 3) (den := 5) (by decide)) FixedIv.pi_contains
                    have h0_lo_hi : (FixedIv.mul (FixedIv.ofFrac 3 5) FixedIv.pi).lo ≤ (FixedIv.mul (FixedIv.ofFrac 3 5) FixedIv.pi).hi :=
                      (Int.cast_le (R := ℝ)).mp ((div_le_div_iff_of_pos_right S_pos_real).mp (h0Civ.1.trans h0Civ.2))
                    have hh_ub : hObt35 z ≤ ((FixedIv.mul (FixedIv.ofFrac 3 5) FixedIv.pi).hi : ℝ) / (S : ℝ) :=
                      hle.trans (max_le (h0_eq ▸ h0Civ.2) (hh2C.trans (hc_le hObt1.1)))
                    exact (hobt_step c1 (by norm_num) (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 16) (den := 100) (by decide))
                      hh2 hh_ub h0_lo_hi hObt1.1 hObt1.2).trans (by linarith only [hob])
                  · by_cases c2 : d ≤ 20 / 100
                    · have hz16_lo : 2 * M0 ^ 2 * (1 - Real.cos (16 / 100)) ≤ z := by
                        have hc := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
                          ⟨hd_pos.le, by linarith only [hbig, Real.pi_gt_three]⟩ (le_of_not_ge c1)
                        rw [hsq_chord]; nlinarith only [sq_nonneg (s1 - s2), hM2_le, hc, Real.cos_le_one (16 / 100 : ℝ)]
                      have hz16C := FixedIv.mul_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hM2C)
                        (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 16) (den := 100) (by decide))))
                      cases hh : evalHObt35Iv (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq m30Iv)) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 16 100)))) with
                      | none => rw [hh, hh2] at hObt2; cases hObt2
                      | some hIv =>
                        rw [hh, hh2] at hObt2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hObt2
                        have hz16_167 : 2 * M0 ^ 2 * (1 - Real.cos (16 / 100)) ≤ 167 / 100 := by
                          have h1 := (FixedIv.ofFrac_contains (num := 167) (den := 100) (by decide)).1
                          have hdiv := hc_le hObt2.1
                          norm_num at h1; linarith only [hz16C.2, hdiv, h1]
                        have hle := hObt35_le_ends (mul_nonneg (by positivity) (by linarith only [Real.cos_le_one (16 / 100 : ℝ)]))
                          hz16_lo (hz_hi.trans hzsm_lt2.le) (by norm_num) hz16_167 (by norm_num)
                        have hh16C := evalHObt35Iv_sound hh hz16C
                        have hh16_lh : hIv.lo ≤ hIv.hi :=
                          (Int.cast_le (R := ℝ)).mp ((div_le_div_iff_of_pos_right S_pos_real).mp (hh16C.1.trans hh16C.2))
                        have hh_ub : hObt35 z ≤ (hIv.hi : ℝ) / (S : ℝ) :=
                          hle.trans (max_le hh16C.2 (hh2C.trans (hc_le hObt2.2.1)))
                        exact (hobt_step c2 (by norm_num) (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 20) (den := 100) (by decide))
                          hh2 hh_ub hh16_lh hObt2.2.1 hObt2.2.2).trans (by linarith only [hob])
                    · have hz20_lo : 2 * M0 ^ 2 * (1 - Real.cos (20 / 100)) ≤ z := by
                        have hc := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
                          ⟨hd_pos.le, by linarith only [hbig, Real.pi_gt_three]⟩ (le_of_not_ge c2)
                        rw [hsq_chord]; nlinarith only [sq_nonneg (s1 - s2), hM2_le, hc, Real.cos_le_one (20 / 100 : ℝ)]
                      have hz20C := FixedIv.mul_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hM2C)
                        (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 20) (den := 100) (by decide))))
                      cases hh : evalHObt35Iv (FixedIv.mul (FixedIv.scaleInt 2 (FixedIv.sq m30Iv)) (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 20 100)))) with
                      | none => rw [hh, hh2] at hObt3; cases hObt3
                      | some hIv =>
                        rw [hh, hh2] at hObt3; simp only [Bool.and_eq_true, decide_eq_true_eq] at hObt3
                        have hz20_167 : 2 * M0 ^ 2 * (1 - Real.cos (20 / 100)) ≤ 167 / 100 := by
                          have h1 := (FixedIv.ofFrac_contains (num := 167) (den := 100) (by decide)).1
                          have hdiv := hc_le hObt3.1
                          norm_num at h1; linarith only [hz20C.2, hdiv, h1]
                        have hle := hObt35_le_ends (mul_nonneg (by positivity) (by linarith only [Real.cos_le_one (20 / 100 : ℝ)]))
                          hz20_lo (hz_hi.trans hzsm_lt2.le) (by norm_num) hz20_167 (by norm_num)
                        have hh20C := evalHObt35Iv_sound hh hz20C
                        have hh20_lh : hIv.lo ≤ hIv.hi :=
                          (Int.cast_le (R := ℝ)).mp ((div_le_div_iff_of_pos_right S_pos_real).mp (hh20C.1.trans hh20C.2))
                        have hh_ub : hObt35 z ≤ (hIv.hi : ℝ) / (S : ℝ) :=
                          hle.trans (max_le hh20C.2 (hh2C.trans (hc_le hObt3.2.1)))
                        exact (hobt_step hbig.le le_rfl (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 23) (den := 100) (by decide))
                          hh2 hh_ub hh20_lh hObt3.2.1 hObt3.2.2).trans (by linarith only [hob])

/-! ### 1D. No Non-Edge `OO` Chord, Exact Face Partition, Angle Sum, & Outer Band Loss -/

private noncomputable def b16SOOFaces (D : RadialStrictVoronoiCover 30 radius) : Finset D.Face :=
  Finset.univ.image (boundaryEdgeFace D)

private noncomputable def b16SSOFaces (D : RadialStrictVoronoiCover 30 radius) : Finset D.Face :=
  (innerFaces D).filter fun f => (f.val ∩ BoundarySites D).card = 1

private noncomputable def b16HFaces (D : RadialStrictVoronoiCover 30 radius) : Finset D.Face :=
  (innerFaces D).filter fun f => (f.val ∩ BoundarySites D).card = 0

private theorem b16_cross_sin_and_pos_angle {p q : Point} (hc : 0 < cross p q) :
    0 < length p ∧ 0 < length q ∧
    cross p q = length p * length q * Real.sin (angle p q) ∧
    0 < angle p q ∧ angle p q < Real.pi := by
  have hlp : 0 < length p := by
    by_contra h; have h0 := le_antisymm (le_of_not_gt h) (length_nonneg p)
    have hs : sqNorm p = 0 := by rw [← length_sq, h0]; norm_num
    have hp0 : p = 0 := Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by dsimp [sqNorm] at hs; linarith only [hs, sq_nonneg p.2]) (sq_nonneg p.1))) (sq_eq_zero_iff.mp (le_antisymm (by dsimp [sqNorm] at hs; linarith only [hs, sq_nonneg p.1]) (sq_nonneg p.2)))
    rw [hp0] at hc; simp [cross] at hc
  have hlq : 0 < length q := by
    by_contra h; have h0 := le_antisymm (le_of_not_gt h) (length_nonneg q)
    have hs : sqNorm q = 0 := by rw [← length_sq, h0]; norm_num
    have hq0 : q = 0 := Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by dsimp [sqNorm] at hs; linarith only [hs, sq_nonneg q.2]) (sq_nonneg q.1))) (sq_eq_zero_iff.mp (le_antisymm (by dsimp [sqNorm] at hs; linarith only [hs, sq_nonneg q.1]) (sq_nonneg q.2)))
    rw [hq0] at hc; simp [cross] at hc
  have hlag : cross p q ^ 2 + dot p q ^ 2 = length p ^ 2 * length q ^ 2 := by
    rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
  have hg := gram p q
  have hsin_eq : cross p q = length p * length q * Real.sin (angle p q) := by
    have hsq : cross p q ^ 2 = (length p * length q * Real.sin (angle p q)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sin_sq]
      have hd2 : dot p q ^ 2 = length p ^ 2 * length q ^ 2 * Real.cos (angle p q) ^ 2 := by rw [hg]; ring
      linarith only [hlag, hd2]
    have hnn : 0 ≤ length p * length q * Real.sin (angle p q) :=
      mul_nonneg (mul_nonneg hlp.le hlq.le) (Real.sin_nonneg_of_mem_Icc (angle_mem_Icc p q))
    exact (sq_eq_sq₀ hc.le hnn).mp hsq
  have hsin_pos : 0 < Real.sin (angle p q) := by
    by_contra h; have hnp : length p * length q * Real.sin (angle p q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlp.le hlq.le) (le_of_not_gt h)
    linarith only [hc, hsin_eq, hnp]
  have hm := angle_mem_Icc p q
  refine ⟨hlp, hlq, hsin_eq, ?_, ?_⟩
  · exact lt_of_le_of_ne hm.1 fun h0 => by rw [← h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
  · exact lt_of_le_of_ne hm.2 fun hp => by rw [hp, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos

private theorem b16_positive_chain_angle_add :
    ∀ (r : ℕ) (p : ℕ → Point), 1 ≤ r →
      (∀ t < r, 0 < cross (p t) (p (t + 1))) →
      (∑ t : Fin r, angle (p t.val) (p (t.val + 1))) < Real.pi →
      0 < cross (p 0) (p r) ∧
      angle (p 0) (p r) = ∑ t : Fin r, angle (p t.val) (p (t.val + 1)) := by
  intro r; induction r with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro p _ hcr hsum
    cases m with
    | zero =>
      change 0 < cross (p 0) (p 1) ∧ angle (p 0) (p 1) = ∑ t : Fin 1, angle (p t.val) (p (t.val + 1))
      rw [Fin.sum_univ_one]; exact ⟨hcr 0 (by omega), rfl⟩
    | succ k =>
      have hsplit : (∑ t : Fin (k + 2), angle (p t.val) (p (t.val + 1))) =
          (∑ t : Fin (k + 1), angle (p t.val) (p (t.val + 1))) + angle (p (k + 1)) (p (k + 2)) :=
        Fin.sum_univ_castSucc _
      obtain ⟨hlm, hl2, hs2, hap2, _⟩ := b16_cross_sin_and_pos_angle (hcr (k + 1) (by omega))
      obtain ⟨hcr_prev, hang_prev⟩ := ih p (by omega) (fun t ht => hcr t (by omega)) (by linarith)
      obtain ⟨hl0, _, hs1, hap1, _⟩ := b16_cross_sin_and_pos_angle hcr_prev
      have hid_c : length (p (k + 1)) ^ 2 * cross (p 0) (p (k + 2)) =
          cross (p 0) (p (k + 1)) * dot (p (k + 1)) (p (k + 2)) +
          dot (p 0) (p (k + 1)) * cross (p (k + 1)) (p (k + 2)) := by
        rw [length_sq]; dsimp [cross, dot, sqNorm]; ring
      have hid_d : length (p (k + 1)) ^ 2 * dot (p 0) (p (k + 2)) =
          dot (p 0) (p (k + 1)) * dot (p (k + 1)) (p (k + 2)) -
          cross (p 0) (p (k + 1)) * cross (p (k + 1)) (p (k + 2)) := by
        rw [length_sq]; dsimp [cross, dot, sqNorm]; ring
      have hlm2 : length (p (k + 1)) ^ 2 ≠ 0 := (sq_pos_of_pos hlm).ne'
      have hcr_new_eq : cross (p 0) (p (k + 2)) =
          length (p 0) * length (p (k + 2)) * Real.sin (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) := by
        apply mul_left_cancel₀ hlm2
        rw [hid_c, hs1, hs2, gram (p 0) (p (k + 1)), gram (p (k + 1)) (p (k + 2)), Real.sin_add]; ring
      have hdot_new_eq : dot (p 0) (p (k + 2)) =
          length (p 0) * length (p (k + 2)) * Real.cos (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) := by
        apply mul_left_cancel₀ hlm2
        rw [hid_d, hs1, hs2, gram (p 0) (p (k + 1)), gram (p (k + 1)) (p (k + 2)), Real.cos_add]; ring
      have hcr_new : 0 < cross (p 0) (p (k + 2)) := by
        rw [hcr_new_eq]; exact mul_pos (mul_pos hl0 hl2) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      have hcos_eq : Real.cos (angle (p 0) (p (k + 2))) =
          Real.cos (angle (p 0) (p (k + 1)) + angle (p (k + 1)) (p (k + 2))) := by
        apply mul_left_cancel₀ (mul_pos hl0 hl2).ne'
        rw [← gram (p 0) (p (k + 2)), hdot_new_eq]
      have hang_new := Real.injOn_cos (angle_mem_Icc _ _) ⟨by linarith, by linarith⟩ hcos_eq
      exact ⟨hcr_new, by linarith⟩

private theorem b16_no_nonedge_oo_chord (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB16 : D.B = 16) (hOOO : oooBoundaryEdges D = ∅)
    {a b : Fin D.B} (hab : a ≠ b) (hnb1 : b ≠ D.boundary.next a) (hnb2 : a ≠ D.boundary.next b)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b)) : False := by
  have hspan_lt : ∃ (x : Fin D.B) (r : ℕ), 2 ≤ r ∧ r ≤ 14 ∧
      VoronoiAdjacent D.center (D.boundary.owner x) (D.boundary.owner (ownerStep D r x)) ∧
      chainPolarSpan D r x < 2 * Real.arcsin (1 / M0) := by
    have hval (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B := by
      induction t with
      | zero => simp [ownerStep, Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        rw [show ownerStep D (m + 1) x = D.boundary.next (ownerStep D m x) from
          Function.iterate_succ_apply' D.boundary.next m x]
        change ((ownerStep D m x).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
    let r0 := (b.val + D.B - a.val) % D.B
    have hr0_eq : ownerStep D r0 a = b := Fin.ext (by
      rw [hval]; dsimp [r0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + (b.val + D.B - a.val) = b.val + D.B by have := a.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
    have hr0_lt : r0 < D.B := Nat.mod_lt _ (by omega)
    have hr0_ge2 : 2 ≤ r0 := by
      by_contra h; push Not at h
      rcases (show r0 = 0 ∨ r0 = 1 by omega) with h0 | h1
      · rw [h0] at hr0_eq; exact hab hr0_eq
      · rw [h1] at hr0_eq; exact hnb1 hr0_eq.symm
    have hr0_le14 : r0 ≤ 14 := by
      by_contra h; push Not at h
      have h15 : r0 = 15 := by omega
      have : D.boundary.next b = a := by
        rw [← hr0_eq, h15]; apply Fin.ext; change ((ownerStep D 15 a).val + 1) % D.B = a.val
        rw [hval, Nat.mod_add_mod, show a.val + 15 + 1 = a.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact hnb2 this.symm
    have hcomp_eq : ownerStep D (16 - r0) b = a := Fin.ext (by
      rw [hval, ← hr0_eq, hval, Nat.mod_add_mod,
        show a.val + r0 + (16 - r0) = a.val + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
    have hang_lt := oo_chord_angle_lt_beta0 D hT.1 hadj
    have hsum_2pi := by
      have h := chainPolarSpan_add_compl D hT.1 a (r := r0) (by omega)
      rw [show D.B - r0 = 16 - r0 by omega, hr0_eq] at h; exact h
    have hspan_eq_lt (x : Fin D.B) (rx : ℕ) (hr1 : 1 ≤ rx)
        (hltpi : chainPolarSpan D rx x < Real.pi) :
        angle (scaledCenter D (D.boundary.owner x))
          (scaledCenter D (D.boundary.owner (ownerStep D rx x))) = chainPolarSpan D rx x := by
      have hB4 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hT.1
      let seq : ℕ → Point := fun t => scaledCenter D (D.boundary.owner (ownerStep D t x))
      have hstep_next (t : ℕ) : D.boundary.next (ownerStep D t x) = ownerStep D (t + 1) x :=
        (Function.iterate_succ_apply' D.boundary.next t x).symm
      have hcr_step (t : ℕ) : 0 < cross (seq t) (seq (t + 1)) := by
        dsimp [seq]; rw [← hstep_next t]; exact hB4.2.1 (ownerStep D t x)
      have hang_step (t : ℕ) : angle (seq t) (seq (t + 1)) = scaledPolarGap D (ownerStep D t x) := by
        dsimp [seq]; rw [← hstep_next t]
        unfold scaledPolarGap DiskCovering.Geometry.Basic.SignedAngle.value
        simp [(hB4.2.1 (ownerStep D t x)).le]
      have hsum_eq : (∑ t : Fin rx, angle (seq t.val) (seq (t.val + 1))) = chainPolarSpan D rx x := by
        unfold chainPolarSpan; exact Finset.sum_congr rfl fun t _ => hang_step t.val
      exact (b16_positive_chain_angle_add
        rx seq hr1 (fun t _ => hcr_step t) (hsum_eq.symm ▸ hltpi)).2.trans hsum_eq
    have hlt_pi : chainPolarSpan D r0 a < Real.pi ∨ chainPolarSpan D (16 - r0) b < Real.pi := by
      by_contra hnot; push Not at hnot
      have heq_pi : chainPolarSpan D r0 a = Real.pi := by linarith
      have hB4 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hT.1
      have hsum_step : chainPolarSpan D (r0 - 1) a + scaledPolarGap D (ownerStep D (r0 - 1) a) = Real.pi := by
        have : r0 = (r0 - 1) + 1 := by omega
        rw [← heq_pi]; conv_rhs => rw [this]
        unfold chainPolarSpan; rw [Fin.sum_univ_castSucc]; simp
      have hpos_m : 0 < scaledPolarGap D (ownerStep D (r0 - 1) a) := hB4.2.2.1 _
      have hprev_lt : chainPolarSpan D (r0 - 1) a < Real.pi := by linarith
      have hgap_pi := hspan_eq_lt a (r0 - 1) (by omega) hprev_lt
      have hb_next : ownerStep D r0 a = D.boundary.next (ownerStep D (r0 - 1) a) := by
        have : r0 = (r0 - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact Function.iterate_succ_apply' D.boundary.next (r0 - 1) a
      have hstep_gap : angle (scaledCenter D (D.boundary.owner (ownerStep D (r0 - 1) a)))
          (scaledCenter D (D.boundary.owner b)) = scaledPolarGap D (ownerStep D (r0 - 1) a) := by
        rw [← hr0_eq, hb_next]; unfold scaledPolarGap DiskCovering.Geometry.Basic.SignedAngle.value
        simp [(hB4.2.1 (ownerStep D (r0 - 1) a)).le]
      let u := scaledCenter D (D.boundary.owner a)
      let v := scaledCenter D (D.boundary.owner (ownerStep D (r0 - 1) a))
      let w := scaledCenter D (D.boundary.owner b)
      have hcr_uv : 0 < cross u v :=
        (b16_positive_chain_angle_add
          (r0 - 1) (fun t => scaledCenter D (D.boundary.owner (ownerStep D t a))) (by omega)
          (fun t _ => by
            rw [show ownerStep D (t + 1) a = D.boundary.next (ownerStep D t a) from
              Function.iterate_succ_apply' D.boundary.next t a]
            exact hB4.2.1 _)
          (by
            have hs : (∑ t : Fin (r0 - 1), angle (scaledCenter D (D.boundary.owner (ownerStep D t.val a)))
                (scaledCenter D (D.boundary.owner (ownerStep D (t.val + 1) a)))) =
                chainPolarSpan D (r0 - 1) a := by
              unfold chainPolarSpan; refine Finset.sum_congr rfl fun t _ => ?_
              rw [show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from
                Function.iterate_succ_apply' D.boundary.next t.val a]
              unfold scaledPolarGap DiskCovering.Geometry.Basic.SignedAngle.value
              simp [(hB4.2.1 _).le]
            linarith)).1
      have hcr_vw : 0 < cross v w := by
        dsimp [v, w]; rw [← hr0_eq, hb_next]; exact hB4.2.1 _
      obtain ⟨hlu, hlv, _, _, _⟩ := b16_cross_sin_and_pos_angle hcr_uv
      obtain ⟨_, hlw, _, _, _⟩ := b16_cross_sin_and_pos_angle hcr_vw
      have hdot_uv : dot u v = length u * length v * Real.cos (angle u v) := gram u v
      have hdot_vw : dot v w = length v * length w * Real.cos (angle v w) := gram v w
      have hcross_eq (p q : Point) (hc : 0 ≤ cross p q) :
          cross p q = length p * length q * Real.sin (angle p q) := by
        have hlag : cross p q ^ 2 + dot p q ^ 2 = length p ^ 2 * length q ^ 2 := by
          rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
        have hsq : cross p q ^ 2 = (length p * length q * Real.sin (angle p q)) ^ 2 := by
          have hg := gram p q
          have hd2 : dot p q ^ 2 = length p ^ 2 * length q ^ 2 * Real.cos (angle p q) ^ 2 := by rw [hg]; ring
          rw [mul_pow, mul_pow, Real.sin_sq]; linarith only [hlag, hd2]
        have hnn : 0 ≤ length p * length q * Real.sin (angle p q) :=
          mul_nonneg (mul_nonneg (length_nonneg p) (length_nonneg q))
            (Real.sin_nonneg_of_mem_Icc (angle_mem_Icc p q))
        exact (sq_eq_sq₀ hc hnn).mp hsq
      have hcr_uv_eq := hcross_eq u v hcr_uv.le
      have hcr_vw_eq := hcross_eq v w hcr_vw.le
      have hid_dot : length v ^ 2 * dot u w = dot u v * dot v w - cross u v * cross v w := by
        rw [length_sq]; dsimp [dot, cross, sqNorm]; ring
      have hdot_uw : dot u w = -(length u * length w) := by
        have hcos_pi : Real.cos (angle u v + angle v w) = -1 := by
          rw [hgap_pi, hstep_gap, hsum_step, Real.cos_pi]
        rw [Real.cos_add] at hcos_pi
        have hlv2 : length v ^ 2 ≠ 0 := (sq_pos_of_pos hlv).ne'
        apply mul_left_cancel₀ hlv2
        rw [hid_dot, hdot_uv, hdot_vw, hcr_uv_eq, hcr_vw_eq]
        calc length u * length v * Real.cos (angle u v) * (length v * length w * Real.cos (angle v w)) -
              length u * length v * Real.sin (angle u v) * (length v * length w * Real.sin (angle v w))
            = length v ^ 2 * (length u * length w *
                (Real.cos (angle u v) * Real.cos (angle v w) - Real.sin (angle u v) * Real.sin (angle v w))) := by ring
          _ = length v ^ 2 * -(length u * length w) := by rw [hcos_pi]; ring
      have hq_pi : angle u w = Real.pi := by
        have hgr := gram u w
        have hc : Real.cos (angle u w) = -1 := by
          have hmul : length u * length w * (Real.cos (angle u w) + 1) = 0 := by linarith only [hgr, hdot_uw]
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (mul_pos hlu hlw).ne')
        have hm := angle_mem_Icc u w
        exact Real.injOn_cos hm ⟨Real.pi_pos.le, le_rfl⟩ (hc.trans Real.cos_pi.symm)
      have h2b_lt : 2 * Real.arcsin (1 / M0) < Real.pi := by
        have hM : (2 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
        have h1 : 1 / M0 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hM
        have h2 : Real.arcsin (1 / M0) ≤ Real.pi / 6 := by
          rw [show Real.pi / 6 = Real.arcsin (1 / 2) by
            rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]]
          exact Real.arcsin_le_arcsin h1.le
        linarith [Real.pi_pos]
      linarith [hang_lt, hq_pi, h2b_lt]
    rcases hlt_pi with hpi | hpi2
    · have hang_eq := hspan_eq_lt a r0 (by omega) hpi
      rw [hr0_eq] at hang_eq
      exact ⟨a, r0, hr0_ge2, hr0_le14, hr0_eq.symm ▸ hadj, hang_eq ▸ hang_lt⟩
    · have hang_eq := hspan_eq_lt b (16 - r0) (by omega) hpi2
      rw [hcomp_eq] at hang_eq
      exact ⟨b, 16 - r0, by omega, by omega,
        hcomp_eq.symm ▸ ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩,
        by rw [← hang_eq, angle_symm]; exact hang_lt⟩
  obtain ⟨x, r, hr2, hr14, hadj_xr, hspan_x⟩ := hspan_lt
  have h2α_gap : 26 * Real.arcsin upperRadius < 2 * Real.pi - 2 * Real.arcsin (1 / M0) := by
    have h1M_iv := FixedIv.div FixedIv.one m30Iv
    have hchk : (match FixedIv.div FixedIv.one m30Iv with
      | some d => match FixedIv.asin d with
        | some as => decide ((FixedIv.add (FixedIv.scaleInt 26 alpha30Iv) (FixedIv.scaleInt 2 as)).hi < FixedIv.twoPi.lo)
        | none => false
      | none => false) = true := by decide +kernel
    cases hd : FixedIv.div FixedIv.one m30Iv with
    | none => rw [hd] at hchk; cases hchk
    | some dIv =>
      cases ha : FixedIv.asin dIv with
      | none => rw [hd] at hchk; dsimp only at hchk; rw [ha] at hchk; cases hchk
      | some asIv =>
        rw [hd] at hchk; dsimp only at hchk; rw [ha] at hchk
        have hdC := (FixedIv.div_contains hd FixedIv.one_contains m30Iv_contains).1
        have haC := (FixedIv.asin_contains ha hdC).1
        have hsumC := (FixedIv.add_contains
          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 26 alpha30Iv_contains)
          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 haC)).2
        have hdiv := div_lt_div_of_pos_right ((Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hchk)) S_pos_real
        linarith [FixedIv.twoPi_contains.1]
  have hval (t : ℕ) (y : Fin D.B) : (ownerStep D t y).val = (y.val + t) % D.B := by
    induction t with
    | zero => simp [ownerStep, Nat.mod_eq_of_lt y.isLt]
    | succ m ih =>
      rw [show ownerStep D (m + 1) y = D.boundary.next (ownerStep D m y) from
        Function.iterate_succ_apply' D.boundary.next m y]
      change ((ownerStep D m y).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
  have hsum_compl := chainPolarSpan_add_compl D hT.1 x (r := r) (by omega)
  have hcompl_ub : chainPolarSpan D (D.B - r) (ownerStep D r x) ≤ ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
    unfold chainPolarSpan
    calc ∑ j : Fin (D.B - r), scaledPolarGap D (ownerStep D j.val (ownerStep D r x))
        ≤ ∑ _j : Fin (D.B - r), 2 * Real.arcsin upperRadius := Finset.sum_le_sum fun j _ => by
          have hb1 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaledFootprintHalfAngle_mem D hT.1 (ownerStep D j.val (ownerStep D r x))
          have hb2 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next (ownerStep D j.val (ownerStep D r x)))
          rw [alphaMax_Q0_eq] at hb1 hb2
          linarith [(lemma_B3_scaled D hT.1 (ownerStep D j.val (ownerStep D r x))).2]
      _ = ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by simp
  have hr_eq2 : r = 2 := by
    by_contra hne2
    have hle13 : (D.B - r : ℕ) ≤ 13 := by omega
    have hpos_a : 0 ≤ 2 * Real.arcsin upperRadius := mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr upperRadius_pos.le)
    have hmul : ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤ 13 * (2 * Real.arcsin upperRadius) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle13) hpos_a
    linarith
  subst hr_eq2
  obtain ⟨S, hSubV, _, hArc, _, _, _, _⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT x le_rfl (by omega) hadj_xr
  have hmem0 : boundaryEdgeFace D x ∈ S := hArc ⟨0, by decide⟩
  have hsubB : (boundaryEdgeFace D x).val ⊆ BoundarySites D := fun w hw => by
    have hvr := hSubV _ hmem0 hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvr
    exact D.boundary.owner_boundary _
  have hapex_b : boundaryEdgeApex D x ∈ BoundarySites D := hsubB (boundaryEdgeApex_spec D x).1
  have hin : x ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hapex_b⟩
  rw [hOOO] at hin; exact Finset.notMem_empty x hin


/-! ### 1E. `b16TotalLoss`, Outer-Band Bound, Copied `Deg4Patch` Helpers, & Two-`deg=4` Exclusion -/

private noncomputable def b16SSOFaceLoss (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) : ℝ :=
  ∑ o ∈ f.val ∩ BoundarySites D,
    if h : o ∈ f.val then R35 (VoronoiStarBudget.faceAngle ⟨f, h⟩) * D.rho ^ 2 else 0

private noncomputable def b16OuterFaceLoss (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) : ℝ :=
  if f ∈ b16HFaces D then A0 * D.rho ^ 2 - VoronoiStarArea.area f else b16SSOFaceLoss D f

private noncomputable def b16TotalLoss (D : RadialStrictVoronoiCover 30 radius) : ℝ :=
  ∑ f ∈ innerFaces D, b16OuterFaceLoss D f

private theorem b16SSOFaceLoss_nonneg (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) :
    0 ≤ b16SSOFaceLoss D f := by
  unfold b16SSOFaceLoss
  refine Finset.sum_nonneg fun o _ => ?_
  by_cases h : o ∈ f.val
  · simp only [h, ↓reduceDIte]
    have ha := angle_mem_Icc
      (VoronoiStarBudget.ray₀ (⟨f, h⟩ : IncidentFace D.center o))
      (VoronoiStarBudget.ray₁ (⟨f, h⟩ : IncidentFace D.center o))
    exact mul_nonneg (R35_nonneg ha) (sq_nonneg D.rho)
  · simp only [h, ↓reduceDIte, le_rfl]

private theorem b16OuterFaceLoss_nonneg (D : RadialStrictVoronoiCover 30 radius)
    {f : D.Face} (_hf : f ∈ innerFaces D) : 0 ≤ b16OuterFaceLoss D f := by
  unfold b16OuterFaceLoss
  split_ifs
  · exact face_deficit_nonneg D.normalizedCover f
  · exact b16SSOFaceLoss_nonneg D f

private theorem face_exists_third {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) (a b : Fin D.m) : ∃ c ∈ f.val, c ≠ a ∧ c ≠ b := by
  have hlt : ({a, b} : Finset (Fin D.m)).card < f.val.card := by
    calc ({a, b} : Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
      _ < 3 := by omega
      _ = f.val.card := f.card.symm
  obtain ⟨c, hcf, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn
  exact ⟨c, hcf, hcn.1, hcn.2⟩

private theorem face_ne_of_not_mem {D : RadialStrictVoronoiCover 30 radius}
    {f g : D.Face} {x : Fin D.m} (hf : x ∈ f.val) (hg : x ∉ g.val) : f ≠ g :=
  fun h => hg (h ▸ hf)

private theorem mem_inner_of_two_int {D : RadialStrictVoronoiCover 30 radius}
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b)
    (ha : a ∈ h.val) (hb : b ∈ h.val)
    (hai : a ∈ D.interiorSites) (hbi : b ∈ D.interiorSites) :
    h ∈ innerFaces D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
  have hsub : h.val ∩ BoundarySites D ⊆ h.val \ {a, b} := by
    intro x hx; obtain ⟨hxh, hxb⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxh, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hxa => (mem_interiorSites_iff D a).mp hai (hxa ▸ hxb),
           fun hxb' => (mem_interiorSites_iff D b).mp hbi (hxb' ▸ hxb)⟩
  have h2sub : ({a, b} : Finset (Fin D.m)) ⊆ h.val := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset h2sub, Finset.card_pair hab, h.card] at hcard
  omega

private theorem external_face_edge_bound (D : RadialStrictVoronoiCover 30 radius)
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ h.val) (hb : b ∈ h.val) :
    sqDist (D.center a) (D.center b) / 4 + VoronoiStarArea.area h ≤ C1 * D.rho ^ 2 := by
  obtain ⟨c, hc, hca, hcb⟩ := face_exists_third h a b
  have hhv := face_vertices_of_three D.normalizedCover h hab hca.symm hcb.symm ha hb hc
  have ht := positiveTriangle_valid D.normalizedCover h
  have hpos := positiveTriangle_positive D.normalizedCover h
  have hma : (positiveTriangle h).a ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hmb : (positiveTriangle h).b ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hmc : (positiveTriangle h).c ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hperm : ∀ p q r : Fin D.m, 0 < orient (D.center p) (D.center q) (D.center r) →
      (orient (D.center p) (D.center q) (D.center r) = orient (D.center a) (D.center b) (D.center c) ∨
       orient (D.center p) (D.center q) (D.center r) = -orient (D.center a) (D.center b) (D.center c)) →
      orient (D.center p) (D.center q) (D.center r) = |orient (D.center a) (D.center b) (D.center c)| :=
    fun _ _ _ hp ho => by rcases ho with h1 | h1 <;> rw [h1] at hp ⊢
                          · exact (abs_of_pos hp).symm
                          · exact (abs_of_neg (by linarith)).symm
  have harea : VoronoiStarArea.area h = |orient (D.center a) (D.center b) (D.center c)| / 2 := by
    unfold VoronoiStarArea.area
    have hsum : (∑ e ∈ directedEdges (positiveTriangle h), cross (D.center e.1) (D.center e.2)) =
        orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
          (D.center (positiveTriangle h).c) := by
      have ab : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).b, (positiveTriangle h).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
      have ac : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
      have bc : ((positiveTriangle h).b, (positiveTriangle h).c) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        ab, ac, bc, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    rw [hsum]; congr 1
    rw [hhv] at hma hmb hmc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
    rcases hma with p | p | p <;> rcases hmb with q | q | q <;> rcases hmc with r | r | r
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl rfl)
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
  rw [harea]
  exact DiskCovering.N30.Lower.Geometry.StarAreaReduction.single_edge_external_face_bound (rho_pos D)
    (D.witness_equal_distance h ha hb) (D.witness_equal_distance h hc ha) (D.witness_rods h ha)

private theorem face_area_pos {D : RadialStrictVoronoiCover 30 radius} (f : D.Face) :
    0 < VoronoiStarArea.area f := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hpos := positiveTriangle_positive D.normalizedCover f
  unfold VoronoiStarArea.area
  have ab : ((positiveTriangle f).a, (positiveTriangle f).b) ≠
      ((positiveTriangle f).b, (positiveTriangle f).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
  have ac : ((positiveTriangle f).a, (positiveTriangle f).b) ≠
      ((positiveTriangle f).c, (positiveTriangle f).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
  have bc : ((positiveTriangle f).b, (positiveTriangle f).c) ≠
      ((positiveTriangle f).c, (positiveTriangle f).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
  have hsum : (∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2)) =
      orient (D.center (positiveTriangle f).a) (D.center (positiveTriangle f).b)
        (D.center (positiveTriangle f).c) := by
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      ab, ac, bc, or_self, not_false_eq_true, Finset.sum_singleton]
    dsimp [orient, cross, vsub]; ring
  rw [show (∑ e ∈ directedEdges (positiveTriangle f), cross (D.base.center e.1) (D.base.center e.2)) =
      ∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2) from rfl, hsum]
  linarith

private theorem directedEdges_no_opp {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) {a b : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f))
    (h2 : (b, a) ∈ directedEdges (positiveTriangle f)) : False := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have h12 := ht.1.ne; have h23 := ht.2.1.ne; have h31 := ht.2.2.ne
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact h12 p.symm
  · exact h31 q.symm
  · exact h23 p
  · exact h31 p
  · exact h23 p.symm
  · exact h12 q.symm
  · exact h23 q.symm
  · exact h12 p
  · exact h31 p.symm

private theorem next_edge_of_face {D : RadialStrictVoronoiCover 30 radius}
    (F : D.Face) {p q r : Fin D.m} (hF : F.val = {p, q, r})
    (hqr : q ≠ r) (hrp : r ≠ p)
    (hpq_in : (p, q) ∈ directedEdges (positiveTriangle F)) :
    (q, r) ∈ directedEdges (positiveTriangle F) ∧
    (r, p) ∈ directedEdges (positiveTriangle F) := by
  let t := positiveTriangle F
  have hv : t.vertices = {p, q, r} := (positiveTriangle_vertices F).trans hF
  have hr_mem : r ∈ t.vertices := by rw [hv]; simp
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpq_in ⊢
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,
    Finset.mem_insert, Finset.mem_singleton] at hr_mem
  rcases hpq_in with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
  · rcases hr_mem with h | h | h
    · exact (hrp (h.trans ha.symm)).elim
    · exact (hqr (hb.trans h.symm)).elim
    · exact ⟨Or.inr (Or.inl ⟨hb, h⟩), Or.inr (Or.inr ⟨h, ha⟩)⟩
  · rcases hr_mem with h | h | h
    · exact ⟨Or.inr (Or.inr ⟨hc, h⟩), Or.inl ⟨h, hb⟩⟩
    · exact (hrp (h.trans hb.symm)).elim
    · exact (hqr (hc.trans h.symm)).elim
  · rcases hr_mem with h | h | h
    · exact (hqr (ha.trans h.symm)).elim
    · exact ⟨Or.inl ⟨ha, h⟩, Or.inr (Or.inl ⟨h, hc⟩)⟩
    · exact (hrp (h.trans hc.symm)).elim

private theorem dir_share_edge {D : RadialStrictVoronoiCover 30 radius}
    {f g : D.Face} {z a b c : Fin D.m}
    (hf : f.val = {z, a, b}) (hg : g.val = {z, b, c})
    (hfg : f ≠ g) (hbc : b ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) :
    ((a, b) ∈ directedEdges (positiveTriangle f) → (b, c) ∈ directedEdges (positiveTriangle g)) ∧
    ((b, a) ∈ directedEdges (positiveTriangle f) → (c, b) ∈ directedEdges (positiveTriangle g)) := by
  have hrot3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₂, x₃, x₁} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hswp3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₃, x₂, x₁} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hswp23 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₁, x₃, x₂} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  constructor
  · intro habF
    have hbz := (next_edge_of_face f (hf.trans hrot3) hzb.symm hza habF).1
    have hzbG : (z, b) ∈ directedEdges (positiveTriangle g) := by
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) b z).mpr
        ⟨hzb.symm, by rw [positiveTriangle_vertices, hg]; simp,
          by rw [positiveTriangle_vertices, hg]; simp⟩
      rcases hor with hfor | hrev
      · exact (hfg (directed_edge_unique D.normalizedCover f g (b, z) hbz hfor)).elim
      · exact hrev
    exact (next_edge_of_face g hg hbc hzc.symm hzbG).1
  · intro hbaF
    have hzb_e := (next_edge_of_face f (hf.trans hswp3) hza.symm hzb hbaF).2
    have hbzG : (b, z) ∈ directedEdges (positiveTriangle g) := by
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) z b).mpr
        ⟨hzb, by rw [positiveTriangle_vertices, hg]; simp,
          by rw [positiveTriangle_vertices, hg]; simp⟩
      rcases hor with hfor | hrev
      · exact (hfg (directed_edge_unique D.normalizedCover f g (z, b) hzb_e hfor)).elim
      · exact hrev
    exact (next_edge_of_face g (hg.trans (hrot3.trans hswp23)) hzc hbc.symm hbzG).2

/-- **Stokes Closed-Complex Contradiction**: a nonempty finite set of Voronoi faces
whose every directed edge has its reverse inside another face of the set is impossible
in `ℝ²` (since `sum_faces_eq_boundary` forces `∑ area = 0 < area f₀`). -/
private theorem closed_face_set_false {D : RadialStrictVoronoiCover 30 radius}
    (S : Finset D.Face) (f₀ : D.Face) (hf₀ : f₀ ∈ S)
    (hClosed : ∀ f ∈ S, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      ∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val) : False := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
    (fun f => directedEdges (positiveTriangle f))
  have hsum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hemp : bndE = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heIn, heNot⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp heIn
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
    obtain ⟨g, hgS, hgf, hga, hgb⟩ := hClosed f hfS e.1 e.2 hab ha hb
    have hor := (directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
      ⟨hab, by rw [positiveTriangle_vertices]; exact hga,
        by rw [positiveTriangle_vertices]; exact hgb⟩
    rcases hor with hfor | hrev
    · exact hgf (directed_edge_unique D.normalizedCover g f e hfor hef)
    · exact heNot (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
  have hzero : (∑ f ∈ S, VoronoiStarArea.area f) = 0 := by
    unfold VoronoiStarArea.area
    rw [← Finset.sum_div, show (∑ i ∈ S, ∑ e ∈ directedEdges (positiveTriangle i),
        cross (D.base.center e.1) (D.base.center e.2)) = ∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), wt e from rfl,
      hsum, show (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
        fun f => directedEdges (positiveTriangle f)) = bndE from rfl, hemp, Finset.sum_empty, zero_div]
  have hpos : 0 < ∑ f ∈ S, VoronoiStarArea.area f :=
    Finset.sum_pos (fun f _ => face_area_pos f) ⟨f₀, hf₀⟩
  linarith

/-- **Stokes 4-Cycle Boundary Area Bound**: if every edge of `S` except the 4-cycle
`p₁ - p₂ - p₃ - p₄` is shared by two faces of `S`, and the 4 cycle edges lie on faces
whose orientations propagate cyclically around the 4-cycle, then
`∑ f ∈ S, area f ≤ (sqDist p₁ p₂ + sqDist p₂ p₃ + sqDist p₃ p₄ + sqDist p₄ p₁) / 4`. -/
private theorem quad_boundary_area_le {D : RadialStrictVoronoiCover 30 radius}
    (S : Finset D.Face) {p₁ p₂ p₃ p₄ : Fin D.m}
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h34 : p₃ ≠ p₄) (h41 : p₄ ≠ p₁)
    (h13 : p₁ ≠ p₃) (h24 : p₂ ≠ p₄)
    {f₁ f₂ f₃ f₄ : D.Face}
    (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hf₃ : f₃ ∈ S) (hf₄ : f₄ ∈ S)
    (honly₁ : ∀ g ∈ S, p₁ ∈ g.val → p₂ ∈ g.val → g = f₁)
    (honly₂ : ∀ g ∈ S, p₂ ∈ g.val → p₃ ∈ g.val → g = f₂)
    (honly₃ : ∀ g ∈ S, p₃ ∈ g.val → p₄ ∈ g.val → g = f₃)
    (honly₄ : ∀ g ∈ S, p₄ ∈ g.val → p₁ ∈ g.val → g = f₄)
    (hOnlySub : ∀ f ∈ S, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      (∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val) ∨
      (a, b) ∈ ({(p₁, p₂), (p₂, p₁), (p₂, p₃), (p₃, p₂),
                  (p₃, p₄), (p₄, p₃), (p₄, p₁), (p₁, p₄)} : Finset (Fin D.m × Fin D.m)))
    (hProp :
      ((p₁, p₂) ∈ directedEdges (positiveTriangle f₁) →
        (p₂, p₃) ∈ directedEdges (positiveTriangle f₂) ∧
        (p₃, p₄) ∈ directedEdges (positiveTriangle f₃) ∧
        (p₄, p₁) ∈ directedEdges (positiveTriangle f₄)) ∧
      ((p₂, p₁) ∈ directedEdges (positiveTriangle f₁) →
        (p₃, p₂) ∈ directedEdges (positiveTriangle f₂) ∧
        (p₄, p₃) ∈ directedEdges (positiveTriangle f₃) ∧
        (p₁, p₄) ∈ directedEdges (positiveTriangle f₄)))
    (hp₁f : p₁ ∈ f₁.val) (hp₂f : p₂ ∈ f₁.val) :
    (∑ f ∈ S, VoronoiStarArea.area f) ≤
      (sqDist (D.center p₁) (D.center p₂) + sqDist (D.center p₂) (D.center p₃) +
       sqDist (D.center p₃) (D.center p₄) + sqDist (D.center p₄) (D.center p₁)) / 4 := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
    (fun f => directedEdges (positiveTriangle f))
  have hS_sum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hsum_eq : (∑ f ∈ S, VoronoiStarArea.area f) = (∑ e ∈ bndE, wt e) / 2 := by
    unfold VoronoiStarArea.area
    rw [← Finset.sum_div, show (∑ i ∈ S, ∑ e ∈ directedEdges (positiveTriangle i),
        cross (D.base.center e.1) (D.base.center e.2)) = ∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), wt e from rfl,
      hS_sum]
  have hbnd_sub : bndE ⊆ {(p₁, p₂), (p₂, p₁), (p₂, p₃), (p₃, p₂),
      (p₃, p₄), (p₄, p₃), (p₄, p₁), (p₁, p₄)} := by
    intro e he
    obtain ⟨heIn, heNot⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp heIn
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
    rcases hOnlySub f hfS e.1 e.2 hab ha hb with ⟨g, hgS, hgf, hga, hgb⟩ | hmem
    · exfalso
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
        ⟨hab, by rw [positiveTriangle_vertices]; exact hga,
          by rw [positiveTriangle_vertices]; exact hgb⟩
      rcases hor with hfor | hrev
      · exact hgf (directed_edge_unique D.normalizedCover g f e hfor hef)
      · exact heNot (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
    · exact hmem
  have hmem_bnd {a b : Fin D.m} {f0 : D.Face} (hf0 : f0 ∈ S)
      (honly : ∀ g ∈ S, a ∈ g.val → b ∈ g.val → g = f0)
      (hdir : (a, b) ∈ directedEdges (positiveTriangle f0)) :
      (a, b) ∈ bndE ∧ (b, a) ∉ bndE := by
    have hba_not : (b, a) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
        (fun f => directedEdges (positiveTriangle f)) := by
      intro hm
      obtain ⟨g, hgS, hge⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨_, _, hb, ha, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hge
      have hgf := honly g hgS ha hb; subst hgf
      exact directedEdges_no_opp g hdir hge
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f0, hf0, hdir⟩, hba_not⟩,
      fun h => hba_not (Finset.mem_filter.mp h).1⟩
  have hor := (directed_or_swap_iff
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle f₁) (positiveTriangle_valid D.normalizedCover f₁) p₁ p₂).mpr
    ⟨h12, by rw [positiveTriangle_vertices]; exact hp₁f,
      by rw [positiveTriangle_vertices]; exact hp₂f⟩
  have hq := quad_shoelace_le_quarter_sum (D.center p₁) (D.center p₂) (D.center p₃) (D.center p₄)
  rw [hsum_eq]
  rcases hor with hfor | hrev
  · obtain ⟨hd2, hd3, hd4⟩ := hProp.1 hfor
    have m1 := hmem_bnd hf₁ honly₁ hfor
    have m2 := hmem_bnd hf₂ honly₂ hd2
    have m3 := hmem_bnd hf₃ honly₃ hd3
    have m4 := hmem_bnd hf₄ honly₄ hd4
    have hbe : bndE = {(p₁, p₂), (p₂, p₃), (p₃, p₄), (p₄, p₁)} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (m1.2 he).elim
        · exact Or.inr (Or.inl rfl)
        · exact (m2.2 he).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (m3.2 he).elim
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (m4.2 he).elim
      · rintro (rfl | rfl | rfl | rfl)
        exacts [m1.1, m2.1, m3.1, m4.1]
    rw [hbe, Finset.sum_insert (by simp [h12, h13, h41.symm]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    dsimp only [wt]
    linarith [le_abs_self (cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
      cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁))]
  · obtain ⟨hd2, hd3, hd4⟩ := hProp.2 hrev
    have m1 := hmem_bnd hf₁ (fun g hg hb ha => honly₁ g hg ha hb) hrev
    have m2 := hmem_bnd hf₂ (fun g hg hb ha => honly₂ g hg ha hb) hd2
    have m3 := hmem_bnd hf₃ (fun g hg hb ha => honly₃ g hg ha hb) hd3
    have m4 := hmem_bnd hf₄ (fun g hg hb ha => honly₄ g hg ha hb) hd4
    have hbe : bndE = {(p₂, p₁), (p₃, p₂), (p₄, p₃), (p₁, p₄)} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (m1.2 he).elim
        · exact Or.inl rfl
        · exact (m2.2 he).elim
        · exact Or.inr (Or.inl rfl)
        · exact (m3.2 he).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (m4.2 he).elim
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        exacts [m1.1, m2.1, m3.1, m4.1]
    rw [hbe, Finset.sum_insert (by simp [h12, h23, h13, h24, h12.symm, h41.symm]),
        Finset.sum_insert (by simp [h23, h34, h13.symm]),
        Finset.sum_insert (by simp [h34, h41]),
        Finset.sum_singleton]
    have hneg : cross (D.center p₂) (D.center p₁) + (cross (D.center p₃) (D.center p₂) +
        (cross (D.center p₄) (D.center p₃) + cross (D.center p₁) (D.center p₄))) =
        -(cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
          cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁)) := by
      dsimp only [cross]; ring
    dsimp only [wt]; rw [hneg]
    linarith [neg_le_abs (cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
      cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁))]

/-- **Structured 4-Star Patch** for any degree-4 deep site `z ∈ DeepSites D`. -/
private structure Deg4Patch (D : RadialStrictVoronoiCover 30 radius) (z : Fin D.m) where
  v : Fin 4 → Fin D.m
  finF : Fin 4 → D.Face
  extF : Fin 4 → D.Face
  v_nodup : Function.Injective v
  v_int : ∀ i : Fin 4, v i ∈ D.interiorSites
  v_ne_z : ∀ i : Fin 4, v i ≠ z
  finF_val : ∀ i : Fin 4, (finF i).val = {z, v i, v (finRotate 4 i)}
  finF_inj : Function.Injective finF
  finF_all : ∀ f : D.Face, z ∈ f.val → ∃ i : Fin 4, f = finF i
  extF_ne : ∀ i : Fin 4, extF i ≠ finF i
  extF_v1 : ∀ i : Fin 4, v i ∈ (extF i).val
  extF_v2 : ∀ i : Fin 4, v (finRotate 4 i) ∈ (extF i).val
  extF_not_z : ∀ i : Fin 4, z ∉ (extF i).val
  extF_inj : Function.Injective extF
  extF_inner : ∀ i : Fin 4, extF i ∈ innerFaces D
  finF_inner : ∀ i : Fin 4, finF i ∈ innerFaces D
  no_diag_02 : ¬ VoronoiAdjacent D.center (v 0) (v 2)
  no_diag_13 : ¬ VoronoiAdjacent D.center (v 1) (v 3)
  inner_area_le : (∑ i : Fin 4, VoronoiStarArea.area (finF i)) ≤
    (∑ i : Fin 4, sqDist (D.center (v i)) (D.center (v (finRotate 4 i)))) / 4

private theorem build_deg4_patch (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) (hdeg : siteDegree D z = 4) :
    Nonempty (Deg4Patch D z) := by
  have hz_int : z ∈ D.interiorSites := DeepSites_subset_interior D hz
  have hz_nb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz_int
  have hdeg_pos : 0 < (neighbors D.center z).card := by unfold siteDegree at hdeg; omega
  obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hdeg_pos
  have hzy : VoronoiAdjacent D.center z y := mem_neighbors.mp hy_mem
  have hpair_card : (Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover hz_nb hzy
  obtain ⟨fu, fv, hfuv_ne, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : z ∈ fu.val ∧ y ∈ fu.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : z ∈ fv.val ∧ y ∈ fv.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, huz, huy⟩ := face_exists_third fu z y
  obtain ⟨v, hv_fv, hvz, hvy⟩ := face_exists_third fv z y
  have hfu_val : fu.val = {z, y, u} :=
    face_vertices_of_three D.normalizedCover fu hzy.1 huz.symm huy.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {z, y, v} :=
    face_vertices_of_three D.normalizedCover fv hzy.1 hvz.symm hvy.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => hfuv_ne (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  have hzu : VoronoiAdjacent D.center z u :=
    adjacent_of_face D fu huz.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hzv : VoronoiAdjacent D.center z v :=
    adjacent_of_face D fv hvz.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  obtain ⟨w, hzw, hwy, hwu, hwv, hno_yw, hgu_mem, hgv_mem⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzy hzu hzv huy.symm hvy.symm huv
      (hfu_val ▸ fu.prop) (hfv_val ▸ fv.prop)
  let gu : D.Face := ⟨{z, u, w}, hgu_mem⟩
  let gv : D.Face := ⟨{z, v, w}, hgv_mem⟩
  have hgu_val : gu.val = {z, u, w} := rfl
  have hgv_val : gv.val = {z, v, w} := rfl
  have hgv_swp : gv.val = {z, w, v} := by
    rw [hgv_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hfv_swp : fv.val = {z, v, y} := by
    rw [hfv_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hfu_u : ({z, u, y} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({z, u, y} : Finset (Fin D.m)) = fu.val := by rw [hfu_val]; ext x; simp; tauto
    exact this ▸ fu.prop
  obtain ⟨v', _, hv'u, hv'y, hv'w, hno_uv', hfv'_m, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzu hzy hzw huy hwu.symm hwy.symm hfu_u hgu_mem
  have hv'_eq_v : v' = v := by
    have hfv' : (⟨{z, y, v'}, hfv'_m⟩ : D.Face) ∈
        Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩
    rw [hfuv_eq, Finset.mem_insert, Finset.mem_singleton] at hfv'
    rcases hfv' with h1 | h2
    · exfalso
      have hv'in : v' ∈ fu.val := by rw [← h1]; simp
      rw [hfu_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h, show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto] at hcard
        exact absurd (hcard ▸ Finset.card_le_two) (by omega)
      · exact hv'y h
      · exact hv'u h
    · have hv'in : v' ∈ fv.val := by rw [← h2]; simp
      rw [hfv_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h, show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto] at hcard
        exact absurd (hcard ▸ Finset.card_le_two) (by omega)
      · exact (hv'y h).elim
      · exact h
  have hno_uv : ¬ VoronoiAdjacent D.center u v := hv'_eq_v ▸ hno_uv'
  have hy_int := deep_neighbor_mem_interior D hz hzy
  have hu_int := deep_neighbor_mem_interior D hz hzu
  have hv_int := deep_neighbor_mem_interior D hz hzv
  have hw_int := deep_neighbor_mem_interior D hz hzw
  obtain ⟨h0, hh0_ne, hh0_y, hh0_u⟩ :=
    interior_edge_second_face_of_mem D hy_int fu (by rw [hfu_val]; simp) (by rw [hfu_val]; simp) huy.symm
  obtain ⟨h1, hh1_ne, hh1_u, hh1_w⟩ :=
    interior_edge_second_face_of_mem D hu_int gu (by rw [hgu_val]; simp) (by rw [hgu_val]; simp) hwu.symm
  obtain ⟨h2, hh2_ne, hh2_w, hh2_v⟩ :=
    interior_edge_second_face_of_mem D hw_int gv (by rw [hgv_val]; simp) (by rw [hgv_val]; simp) hwv
  obtain ⟨h3, hh3_ne, hh3_v, hh3_y⟩ :=
    interior_edge_second_face_of_mem D hv_int fv (by rw [hfv_val]; simp) (by rw [hfv_val]; simp) hvy
  have hz_not_h0 : z ∉ h0.val := fun hz0 =>
    hh0_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h0 hzy.1 huz.symm huy.symm hz0 hh0_y hh0_u).trans hfu_val.symm))
  have hz_not_h1 : z ∉ h1.val := fun hz1 =>
    hh1_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h1 huz.symm hzw.1 hwu.symm hz1 hh1_u hh1_w).trans hgu_val.symm))
  have hz_not_h2 : z ∉ h2.val := fun hz2 =>
    hh2_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h2 hvz.symm hzw.1 hwv.symm hz2 hh2_v hh2_w).trans hgv_val.symm))
  have hz_not_h3 : z ∉ h3.val := fun hz3 =>
    hh3_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h3 hzy.1 hvz.symm hvy.symm hz3 hh3_y hh3_v).trans hfv_val.symm))
  have hne_fugu : fu ≠ gu := face_ne_of_not_mem (x := y) (by rw [hfu_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fugv : fu ≠ gv := face_ne_of_not_mem (x := y) (by rw [hfu_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_fvgu : fv ≠ gu := face_ne_of_not_mem (x := y) (by rw [hfv_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fvgv : fv ≠ gv := face_ne_of_not_mem (x := y) (by rw [hfv_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_gugv : gu ≠ gv := face_ne_of_not_mem (x := u) (by rw [hgu_val]; simp) (by rw [hgv_val]; simp [huz, huv, hwu.symm])
  have hh01 : h0 ≠ h1 := fun h => hno_yw (adjacent_of_face D h0 hwy.symm hh0_y (h ▸ hh1_w))
  have hh12 : h1 ≠ h2 := fun h => hno_uv (adjacent_of_face D h1 huv hh1_u (h ▸ hh2_v))
  have hh23 : h2 ≠ h3 := fun h => hno_yw (adjacent_of_face D h2 hwy.symm (h ▸ hh3_y) hh2_w)
  have hh30 : h3 ≠ h0 := fun h => hno_uv (adjacent_of_face D h3 huv.symm hh3_v (h ▸ hh0_u)).symm
  have hh02 : h0 ≠ h2 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h0.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh0_y, hh0_u, h ▸ hh2_w, h ▸ hh2_v]
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h0.card] at this; omega
  have hh13 : h1 ≠ h3 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h1.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [h ▸ hh3_y, hh1_u, hh1_w, h ▸ hh3_v]
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h1.card] at this; omega
  have hall_n : neighbors D.center z = {y, u, w, v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mem_neighbors.mpr (by assumption)
    · have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
        simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
      unfold siteDegree at hdeg; omega
  let vs : Fin 4 → Fin D.m := ![y, u, w, v]
  let fs : Fin 4 → D.Face := ![fu, gu, gv, fv]
  let hs : Fin 4 → D.Face := ![h0, h1, h2, h3]
  let S4 : Finset D.Face := {fu, gu, gv, fv}
  have hS4_area : (∑ i : Fin 4, VoronoiStarArea.area (fs i)) ≤
      (∑ i : Fin 4, sqDist (D.center (vs i)) (D.center (vs (finRotate 4 i)))) / 4 := by
    have hsumF : (∑ i : Fin 4, VoronoiStarArea.area (fs i)) = ∑ f ∈ S4, VoronoiStarArea.area f := by
      rw [Fin.sum_univ_four]
      simp only [fs, S4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Finset.sum_insert (by simp [hne_fugu, hne_fugv, hfuv_ne]),
          Finset.sum_insert (by simp [hne_gugv, hne_fvgu.symm]),
          Finset.sum_insert (by simp [hne_fvgv.symm]),
          Finset.sum_singleton]; ring
    have hs1 := dir_share_edge hfu_val hgu_val hne_fugu hwu.symm hzy.1 huz.symm hzw.1
    have hs2 := dir_share_edge hgu_val hgv_swp hne_gugv hwv huz.symm hzw.1 hvz.symm
    have hs3 := dir_share_edge hgv_swp hfv_swp hne_fvgv.symm hvy hzw.1 hvz.symm hzy.1
    have hqb := quad_boundary_area_le S4 huy.symm hwu.symm hwv hvy hwy.symm huv
      (by simp [S4]) (by simp [S4]) (by simp [S4]) (by simp [S4])
      (fun g hg hy hu => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rfl
        · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
        · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
        · rw [hfv_val] at hu; simp [huz, huy, huv] at hu)
      (fun g hg hu hw => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
        · rfl
        · rw [hgv_val] at hu; simp [huz, huv, hwu.symm] at hu
        · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw)
      (fun g hg hw hv => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
        · rw [hgu_val] at hv; simp [hvz, huv.symm, hwv.symm] at hv
        · rfl
        · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw)
      (fun g hg hv hy => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hv; simp [hvz, hvy, huv.symm] at hv
        · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
        · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
        · rfl)
      (fun f hf a b hab ha hb => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, by simp [S4], hfuv_ne.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨gu, by simp [S4], hne_fugu.symm, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inl ⟨fv, by simp [S4], hfuv_ne.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gu, by simp [S4], hne_fugu.symm, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hgu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, by simp [S4], hne_fugu, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨gv, by simp [S4], hne_gugv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inl ⟨fu, by simp [S4], hne_fugu, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gv, by simp [S4], hne_gugv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hgv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, by simp [S4], hne_fvgv, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨gu, by simp [S4], hne_gugv, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inl ⟨fv, by simp [S4], hne_fvgv, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gu, by simp [S4], hne_gugv, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, by simp [S4], hfuv_ne, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨gv, by simp [S4], hne_fvgv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inl ⟨fu, by simp [S4], hfuv_ne, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gv, by simp [S4], hne_fvgv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim)
      ⟨fun h => ⟨hs1.1 h, hs2.1 (hs1.1 h), hs3.1 (hs2.1 (hs1.1 h))⟩,
       fun h => ⟨hs1.2 h, hs2.2 (hs1.2 h), hs3.2 (hs2.2 (hs1.2 h))⟩⟩
      (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
    rw [hsumF]
    have hrhs : (∑ i : Fin 4, sqDist (D.center (vs i)) (D.center (vs (finRotate 4 i)))) =
        sqDist (D.center y) (D.center u) + sqDist (D.center u) (D.center w) +
        sqDist (D.center w) (D.center v) + sqDist (D.center v) (D.center y) := by
      have r0 : finRotate 4 0 = 1 := rfl
      have r1 : finRotate 4 1 = 2 := rfl
      have r2 : finRotate 4 2 = 3 := rfl
      have r3 : finRotate 4 3 = 0 := rfl
      rw [Fin.sum_univ_four, r0, r1, r2, r3]
      dsimp [vs]
    rw [hrhs]; exact hqb
  refine ⟨⟨vs, fs, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hno_yw, hno_uv, hS4_area⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [vs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> simp [vs]
    exacts [hzy.1.symm, huz, hzw.1.symm, hvz]
  · intro i; fin_cases i <;> simp [fs, vs]
    exacts [hfu_val, hgu_val, hgv_swp, hfv_swp]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [fs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro f hzf
    obtain ⟨a, b, hab, hza, hzb, hfa⟩ : ∃ a b : Fin D.m, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ f.val = {z, a, b} := by
      have hsub : (f.val \ {z}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hzf),
          Finset.card_singleton, f.card]
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hsub
      have ma := Finset.mem_sdiff.mp (by rw [heq]; simp : a ∈ f.val \ {z})
      have mb := Finset.mem_sdiff.mp (by rw [heq]; simp : b ∈ f.val \ {z})
      have haz : a ≠ z := by simpa using ma.2
      have hbz : b ≠ z := by simpa using mb.2
      exact ⟨a, b, hab, haz, hbz,
        face_vertices_of_three D.normalizedCover f haz.symm hbz.symm hab hzf ma.1 mb.1⟩
    have haN : a ∈ neighbors D.center z := mem_neighbors.mpr (adjacent_of_face D f hza.symm (by rw [hfa]; simp) (by rw [hfa]; simp))
    have hbN : b ∈ neighbors D.center z := mem_neighbors.mpr (adjacent_of_face D f hzb.symm (by rw [hfa]; simp) (by rw [hfa]; simp))
    rw [hall_n] at haN hbN
    simp only [Finset.mem_insert, Finset.mem_singleton] at haN hbN
    have htri_swap : ∀ (x y' z' : Fin D.m), ({x, z', y'} : Finset (Fin D.m)) = {x, y', z'} :=
      fun x y' z' => by rw [Finset.pair_comm]
    rcases haN with ha_e | ha_e | ha_e | ha_e <;> rcases hbN with hb_e | hb_e | hb_e | hb_e <;>
      rw [ha_e, hb_e] at hfa hab
    · exact (hab rfl).elim
    · exact ⟨0, Subtype.ext (by dsimp [fs]; rw [hfa, hfu_val])⟩
    · exact (hno_yw (adjacent_of_face D f hwy.symm (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨3, Subtype.ext (by dsimp [fs]; rw [hfa, hfv_val, htri_swap])⟩
    · exact ⟨0, Subtype.ext (by dsimp [fs]; rw [hfa, hfu_val, htri_swap])⟩
    · exact (hab rfl).elim
    · exact ⟨1, Subtype.ext (by dsimp [fs]; rw [hfa, hgu_val])⟩
    · exact (hno_uv (adjacent_of_face D f huv (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact (hno_yw (adjacent_of_face D f hwy.symm (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨1, Subtype.ext (by dsimp [fs]; rw [hfa, hgu_val, htri_swap])⟩
    · exact (hab rfl).elim
    · exact ⟨2, Subtype.ext (by dsimp [fs]; rw [hfa, hgv_val, htri_swap])⟩
    · exact ⟨3, Subtype.ext (by dsimp [fs]; rw [hfa, hfv_val, htri_swap])⟩
    · exact (hno_uv (adjacent_of_face D f huv (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨2, Subtype.ext (by dsimp [fs]; rw [hfa, hgv_val])⟩
    · exact (hab rfl).elim
  · intro i; fin_cases i <;> simp [hs, fs] <;> assumption
  · intro i; fin_cases i <;> simp [hs, vs] <;> assumption
  · intro i; fin_cases i <;> simp [hs, vs] <;> assumption
  · intro i; fin_cases i <;> simp [hs] <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro i; fin_cases i <;> simp [hs]
    · exact mem_inner_of_two_int h0 huy.symm hh0_y hh0_u hy_int hu_int
    · exact mem_inner_of_two_int h1 hwu.symm hh1_u hh1_w hu_int hw_int
    · exact mem_inner_of_two_int h2 hwv hh2_w hh2_v hw_int hv_int
    · exact mem_inner_of_two_int h3 hvy hh3_v hh3_y hv_int hy_int
  · intro i; fin_cases i <;> simp [fs]
    · exact mem_innerFaces_of_deep D hz fu (by rw [hfu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gu (by rw [hgu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gv (by rw [hgv_val]; simp)
    · exact mem_innerFaces_of_deep D hz fv (by rw [hfv_val]; simp)

/-- Elementary upper bound on squared distance between any two vertices of a Voronoi face. -/
private theorem face_edge_sqDist_le_four_rho_sq (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) {a b : Fin D.m} (ha : a ∈ f.val) (hb : b ∈ f.val) :
    sqDist (D.center a) (D.center b) ≤ 4 * D.rho ^ 2 := by
  let w := D.witness f
  have h1 : sqDist (D.center a) w ≤ D.rho ^ 2 := by rw [sqDist_swap]; exact D.witness_rods f ha
  have h2 : sqDist (D.center b) w ≤ D.rho ^ 2 := by rw [sqDist_swap]; exact D.witness_rods f hb
  have htri : sqDist (D.center a) (D.center b) ≤
      2 * (sqDist (D.center a) w + sqDist (D.center b) w) := by
    dsimp [sqDist, sqNorm, vsub]
    nlinarith [sq_nonneg ((D.center a).1 - w.1 + ((D.center b).1 - w.1)),
               sq_nonneg ((D.center a).2 - w.2 + ((D.center b).2 - w.2))]
  linarith

/-- For any incident face `fi` at `v` with `fi.val = {v, x, y}`, the opposite edge `{x, y}`
has `sqDist x y / 4 ≤ sin²(faceAngle fi) * D.rho²`. -/
private theorem opposite_sqDist_div_four_le (D : RadialStrictVoronoiCover 30 radius)
    {v x y : Fin D.m} (fi : IncidentFace D.center v)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hx : x ∈ fi.val.val) (hy : y ∈ fi.val.val) :
    sqDist (D.center x) (D.center y) / 4 ≤
      Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 * D.rho ^ 2 := by
  have heq_f : fi.val.val = {v, VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} :=
    VoronoiStarBudget.face_eq fi
  have hsub : ({x, y} : Finset (Fin D.m)) ⊆
      {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    have hq_in : q ∈ fi.val.val := by rcases hq with rfl | rfl <;> assumption
    rw [heq_f] at hq_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
    rcases hq_in with rfl | h1 | h2
    · rcases hq with h | h; exact (hxv h.symm).elim; exact (hyv h.symm).elim
    · exact Or.inl h1
    · exact Or.inr h2
  have hne_o : VoronoiStarBudget.other fi 0 ≠ VoronoiStarBudget.other fi 1 := by
    intro h
    have hle : fi.val.val.card ≤ 2 := by
      rw [heq_f, h, show ({v, VoronoiStarBudget.other fi 1, VoronoiStarBudget.other fi 1} :
        Finset (Fin D.m)) = {v, VoronoiStarBudget.other fi 1} by ext q; simp]
      exact Finset.card_le_two
    have := fi.val.card; omega
  have hpair : ({x, y} : Finset (Fin D.m)) =
      {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, Finset.card_pair hne_o])
  have hsq_eq : sqDist (D.center x) (D.center y) = (VoronoiStarBudget.oppositeLength fi) ^ 2 := by
    have hx' : x ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) :=
      by rw [← hpair]; simp
    have hy' : y ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) :=
      by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    have hlen : (VoronoiStarBudget.oppositeLength fi) ^ 2 =
        sqDist (D.center (VoronoiStarBudget.other fi 0)) (D.center (VoronoiStarBudget.other fi 1)) := by
      simp [VoronoiStarBudget.oppositeLength,
        length_sq, sqDist, sqNorm, vsub]
    rw [hlen]
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact sqDist_swap _ _
    · exact (hxy rfl).elim
  have rr := VoronoiStarBudget.radius_bound D.normalizedCover fi
  have hr2 := mul_self_le_mul_self rr.1 rr.2
  rw [hsq_eq, VoronoiStarBudget.opposite_sine D.normalizedCover fi]
  have hs := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (Real.sin (VoronoiStarBudget.faceAngle fi)))
  nlinarith

private theorem b16OuterFaceLoss_edge_ge (D : RadialStrictVoronoiCover 30 radius)
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ h.val) (hb : b ∈ h.val)
    (hai : a ∈ D.interiorSites) (hbi : b ∈ D.interiorSites) :
    (A0 - C1) * D.rho ^ 2 ≤ b16OuterFaceLoss D h - sqDist (D.center a) (D.center b) / 4 := by
  have hin := mem_inner_of_two_int h hab ha hb hai hbi
  unfold b16OuterFaceLoss
  split_ifs with hH
  · have he := external_face_edge_bound D h hab ha hb; linarith
  · have hne0 : (h.val ∩ BoundarySites D).card ≠ 0 := fun h0 => hH (Finset.mem_filter.mpr ⟨hin, h0⟩)
    have hle1 : (h.val ∩ BoundarySites D).card ≤ 1 := (Finset.mem_filter.mp hin).2
    have hcard1 : (h.val ∩ BoundarySites D).card = 1 := by omega
    obtain ⟨o, hoEq⟩ := Finset.card_eq_one.mp hcard1
    have ho_mem : o ∈ h.val ∩ BoundarySites D := by rw [hoEq]; simp
    obtain ⟨hoh, hob⟩ := Finset.mem_inter.mp ho_mem
    have hoa : a ≠ o := fun heq => (mem_interiorSites_iff D a).mp hai (heq ▸ hob)
    have hob' : b ≠ o := fun heq => (mem_interiorSites_iff D b).mp hbi (heq ▸ hob)
    have hoss : b16SSOFaceLoss D h = R35 (VoronoiStarBudget.faceAngle ⟨h, hoh⟩) * D.rho ^ 2 := by
      unfold b16SSOFaceLoss; rw [hoEq, Finset.sum_singleton]; simp [hoh]
    rw [hoss]
    have hsq := opposite_sqDist_div_four_le D ⟨h, hoh⟩ hab hoa hob' ha hb
    have hθ := angle_mem_Icc
      (VoronoiStarBudget.ray₀ (⟨h, hoh⟩ : IncidentFace D.center o))
      (VoronoiStarBudget.ray₁ (⟨h, hoh⟩ : IncidentFace D.center o))
    have hR := R35_sub_sin_sq_ge hθ
    have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
    have hconst : A0 - C1 ≤ -(17 / 20 : ℝ) := by
      have hA := A0_bounds.2; unfold C1; linarith
    have hmul1 : (A0 - C1) * D.rho ^ 2 ≤ -(17 / 20 : ℝ) * D.rho ^ 2 := mul_le_mul_of_nonneg_right hconst hρ2
    have hmul2 : -(17 / 20 : ℝ) * D.rho ^ 2 ≤ (R35 (VoronoiStarBudget.faceAngle ⟨h, hoh⟩) -
        Real.sin (VoronoiStarBudget.faceAngle ⟨h, hoh⟩) ^ 2) * D.rho ^ 2 :=
      mul_le_mul_of_nonneg_right hR hρ2
    linarith

private theorem b16_face_inj (D : RadialStrictVoronoiCover 30 radius)
    (hB16 : D.B = 16) (hOOO : oooBoundaryEdges D = ∅) :
    Function.Injective (boundaryEdgeFace D) := by
  intro k1 k2 heq
  by_contra hne
  have hmem_l : D.boundary.owner k1 ∈ (boundaryEdgeFace D k2).val := heq ▸ boundaryEdgeFace_mem_left D k1
  have hmem_r : D.boundary.owner (D.boundary.next k1) ∈ (boundaryEdgeFace D k2).val := heq ▸ boundaryEdgeFace_mem_right D k1
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have hne_lr : D.boundary.owner k1 ≠ D.boundary.owner (D.boundary.next k1) := D.boundary.neighbor_labels_ne (by omega) k1
  have h3 : (boundaryEdgeFace D k2).val = {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2), boundaryEdgeApex D k2} :=
    boundaryEdgeFace_val D k2
  have hdup : boundaryEdgeApex D k2 ∈ BoundarySites D := by
    rw [h3] at hmem_l hmem_r
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_l hmem_r
    rcases hmem_l with h1 | h1 | h1
    · exact (hne (D.owner_injective h1)).elim
    · rcases hmem_r with h2 | h2 | h2
      · have h1' : k1 = D.boundary.next k2 := D.owner_injective h1
        have : D.boundary.next (D.boundary.next k2) = k2 := D.owner_injective (by rwa [← h1'])
        have hv := congrArg Fin.val this
        change ((k2.val + 1) % D.B + 1) % D.B = k2.val at hv
        rw [Nat.mod_add_mod] at hv; have := k2.isLt
        by_cases c : k2.val + 1 + 1 < D.B
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact (hne_lr (h1.trans h2.symm)).elim
      · rw [← h2]; exact D.boundary.owner_boundary _
    · rw [← h1]; exact D.boundary.owner_boundary _
  have hin : k2 ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdup⟩
  rw [hOOO] at hin; exact Finset.notMem_empty k2 hin

set_option maxHeartbeats 400000 in
private theorem b16_outer_band_loss_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0) (hd4 : deepCount D ≤ 4) :
    b16TotalLoss D < (14 * A0 - 6 * C1 - 2) * D.rho ^ 2 := by
  have hU : D.rho < upperRadius := hT.1
  have hρ_pos : 0 < D.rho := rho_pos D
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ_pos
  have hU2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
  have hOOO : oooBoundaryEdges D = ∅ :=
    DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.oooBoundaryEdges_empty_of_counts_zero D hT he1 he2
  let SOO := b16SOOFaces D
  let SSO := b16SSOFaces D
  let H := b16HFaces D
  have hinj_soo := b16_face_inj D hB16 hOOO
  have hSOO_card : SOO.card = 16 := by
    change (Finset.univ.image (boundaryEdgeFace D)).card = 16
    rw [Finset.card_image_of_injective _ hinj_soo, Finset.card_univ, Fintype.card_fin, hB16]
  have hapex_shell : ∀ k : Fin D.B, boundaryEdgeApex D k ∈ ShellSites D := fun k => by
    have hnb : boundaryEdgeApex D k ∉ BoundarySites D := fun hb => by
      have hin : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [hOOO] at hin; exact Finset.notMem_empty k hin
    have hint : boundaryEdgeApex D k ∈ D.interiorSites := (mem_interiorSites_iff D _).mpr hnb
    exact Finset.mem_filter.mpr ⟨hint, D.boundary.owner k, D.boundary.owner_boundary k,
      adjacent_of_face D (boundaryEdgeFace D k) (boundaryEdgeApex_spec D k).2.1
        (boundaryEdgeApex_spec D k).1 (boundaryEdgeFace_mem_left D k)⟩
  have hSOO_bcard : ∀ f ∈ SOO, (f.val ∩ BoundarySites D).card = 2 := by
    intro f hf; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    have heq : (boundaryEdgeFace D k).val ∩ BoundarySites D =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
      rw [boundaryEdgeFace_val D k]; ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have hnb : boundaryEdgeApex D k ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp (ShellSites_subset_interior D (hapex_shell k))
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hnb hb).elim
      · rintro (rfl | rfl) <;> exact ⟨by simp, D.boundary.owner_boundary _⟩
    rw [heq, Finset.card_pair (D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) k)]
  have hdisj_SOO_in : Disjoint SOO (innerFaces D) := Finset.disjoint_left.mpr fun f h1 h2 => by
    have := hSOO_bcard f h1; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_SSO_H : Disjoint SSO H := Finset.disjoint_left.mpr fun f h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hpart_in : innerFaces D = SSO ∪ H := by
    ext f; simp only [SSO, H, b16SSOFaces, b16HFaces, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf
      have hle : (f.val ∩ BoundarySites D).card ≤ 1 := (Finset.mem_filter.mp hf).2
      rcases (show (f.val ∩ BoundarySites D).card = 1 ∨ (f.val ∩ BoundarySites D).card = 0 by omega) with h1 | h0
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h0⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hpart_all : (Finset.univ : Finset D.Face) = SOO ∪ innerFaces D := by
    ext f; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases hle1 : (f.val ∩ BoundarySites D).card ≤ 1
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩)
    · left; push Not at hle1
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (f.val ∩ BoundarySites D).card)
      obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyf, hyb⟩ := Finset.mem_inter.mp hy
      obtain ⟨a, rfl⟩ := (D.boundary.owner_range x).mp hxb
      obtain ⟨b, rfl⟩ := (D.boundary.owner_range y).mp hyb
      have hab : a ≠ b := fun h => hxy (congrArg D.boundary.owner h)
      have hadj := adjacent_of_face D f hxy hxf hyf
      by_cases h1 : b = D.boundary.next a
      · subst h1; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
          (boundaryEdgeFace_unique D a hxf hyf).symm⟩
      · by_cases h2 : a = D.boundary.next b
        · subst h2; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
            (boundaryEdgeFace_unique D b hyf hxf).symm⟩
        · exact (b16_no_nonedge_oo_chord D hT hB16 hOOO hab h1 h2 hadj).elim
  have hfaces42 : D.faces.card = 42 := by have := face_count_euler D; omega
  have hSSO_H_card : SSO.card + H.card = 26 := by
    have h1 : SOO.card + (innerFaces D).card = (Finset.univ : Finset D.Face).card := by
      rw [← Finset.card_union_of_disjoint hdisj_SOO_in, ← hpart_all]
    have h2 : (Finset.univ : Finset D.Face).card = 42 := by
      rw [Finset.card_univ, Fintype.card_coe]; exact hfaces42
    have h3 : (innerFaces D).card = SSO.card + H.card := by
      rw [hpart_in, Finset.card_union_of_disjoint hdisj_SSO_H]
    omega
  have hShell_card : (ShellSites D).card = 14 - deepCount D := by
    have hdecomp := DiskCovering.N30.Lower.Geometry.GraphTopology.site_decomposition D
    have hsh : (ShellSites D).card = shellCount D := rfl
    omega
  have hShell_le_SSO : (ShellSites D).card ≤ SSO.card := by
    have h2_each : ∀ s ∈ ShellSites D, 2 ≤ (SSO.filter fun f => s ∈ f.val).card := fun s hs => by
      have hs_int : s ∈ D.interiorSites := ShellSites_subset_interior D hs
      have hs_nb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hs_int
      let k := (neighbors D.center s).card
      have hk4 : 4 ≤ k := interior_degree_ge_four D hs_int
      obtain ⟨u, F, hcyc⟩ := VoronoiFullStar.exists_cycle D.normalizedCover hs_nb (k := k) rfl
      have hF_verts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
        rw [(hcyc i).2, (VoronoiPositiveStar.step D.normalizedCover hs_nb (u i)).complete_faces, (hcyc i).1]
      have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i j h =>
        F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h])
      have hu_surj : ∀ w ∈ neighbors D.center s, ∃ i : Fin k, (u i).val = w := by
        have himg : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center s :=
          Finset.eq_of_subset_of_card_le
            (fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property)
            (by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin])
        intro w hw; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ hw); exact ⟨i, hi⟩
      obtain ⟨o, hoB, hso⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨iB, hiB⟩ := hu_surj o (mem_neighbors.mpr hso)
      have hex_int : ∃ iI : Fin k, (u iI).val ∉ BoundarySites D := by
        by_contra hall; push Not at hall
        -- Every face around `s` has 2 boundary vertices and `s`, so every face around `s` lies in `SOO`,
        -- making `innerFaces D` closed (impossible via `closed_face_set_false` since `(innerFaces D).card = 26`).
        let idx (i : Fin k) : Fin D.B := ((D.boundary.owner_range (u i).val).mp (hall i)).choose
        have hidx (i : Fin k) : D.boundary.owner (idx i) = (u i).val :=
          ((D.boundary.owner_range (u i).val).mp (hall i)).choose_spec
        have hidx_inj : Function.Injective idx := fun i j h => hu_inj (by change (u i).val = (u j).val; rw [← hidx i, ← hidx j, h])
        have hdir_cons (i : Fin k) : idx (finRotate k i) = D.boundary.next (idx i) ∨
            idx i = D.boundary.next (idx (finRotate k i)) := by
          have hne_u : (u i).val ≠ (u (finRotate k i)).val := fun h => by
            have hv := congrArg Fin.val (hu_inj h)
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
            have := i.isLt
            by_cases hlt : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show (i.val + 1) % k = 0 by rw [show i.val + 1 = k by omega, Nat.mod_self]] at hv; omega
          have hab : idx i ≠ idx (finRotate k i) := fun h => hne_u (by rw [← hidx i, ← hidx (finRotate k i), h])
          have hadj_ab : VoronoiAdjacent D.center (D.boundary.owner (idx i)) (D.boundary.owner (idx (finRotate k i))) := by
            rw [hidx i, hidx (finRotate k i)]
            exact adjacent_of_face D (F i).val hne_u (by rw [hF_verts i]; simp) (by rw [hF_verts i]; simp)
          by_cases h1 : idx (finRotate k i) = D.boundary.next (idx i)
          · exact Or.inl h1
          · by_cases h2 : idx i = D.boundary.next (idx (finRotate k i))
            · exact Or.inr h2
            · exact (b16_no_nonedge_oo_chord D hT hB16 hOOO hab h1 h2 hadj_ab).elim
        have hninj : ∀ a b c : Fin D.B, D.boundary.next a = b → D.boundary.next c = b → a = c := by
          intro a b c h1 h2
          have h := congrArg Fin.val (h1.trans h2.symm)
          change (a.val + 1) % D.B = (c.val + 1) % D.B at h
          apply Fin.ext; have ha := a.isLt; have hc := c.isLt
          by_cases h1' : a.val + 1 < D.B <;> by_cases h2' : c.val + 1 < D.B
          · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h; omega
          · rw [Nat.mod_eq_of_lt h1', show (c.val + 1) % D.B = 0 by rw [show c.val + 1 = D.B by omega, Nat.mod_self]] at h; omega
          · rw [show (a.val + 1) % D.B = 0 by rw [show a.val + 1 = D.B by omega, Nat.mod_self], Nat.mod_eq_of_lt h2'] at h; omega
          · omega
        have hpos_i : ∀ i : Fin k,
            (idx (finRotate k i) = D.boundary.next (idx i) ↔ idx (finRotate k (finRotate k i)) = D.boundary.next (idx (finRotate k i))) := fun i => by
          have hne_prev : idx (finRotate k (finRotate k i)) ≠ idx i := fun h => by
            have hv := congrArg Fin.val (hidx_inj h)
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
                DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_add_mod] at hv
            have := i.isLt
            by_cases c : i.val + 1 + 1 < k
            · rw [Nat.mod_eq_of_lt c] at hv; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          constructor
          · intro h1; rcases hdir_cons (finRotate k i) with h2 | h2
            · exact h2
            · exact (hne_prev (hninj _ _ _ h2.symm h1.symm)).elim
          · intro h2; rcases hdir_cons i with h1 | h1
            · exact h1
            · exact (hne_prev (h2.trans h1.symm)).elim
        have hiter_eq : ∀ t : ℕ, (idx ((finRotate k)^[t] ⟨0, by omega⟩)).val =
            if idx (finRotate k ⟨0, by omega⟩) = D.boundary.next (idx ⟨0, by omega⟩)
            then ((idx ⟨0, by omega⟩).val + t) % D.B
            else ((idx ⟨0, by omega⟩).val + t * (D.B - 1)) % D.B := fun t => by
          induction t with
          | zero => simp [Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
          | succ t ih =>
            have hstep_b : ∀ i : Fin k,
                (idx (finRotate k i) = D.boundary.next (idx i)) ↔
                (idx (finRotate k ⟨0, by omega⟩) = D.boundary.next (idx ⟨0, by omega⟩)) := fun i => by
              have hrot : ∀ m : ℕ, (idx (finRotate k ((finRotate k)^[m] ⟨0, by omega⟩)) = D.boundary.next (idx ((finRotate k)^[m] ⟨0, by omega⟩))) ↔
                  (idx (finRotate k ⟨0, by omega⟩) = D.boundary.next (idx ⟨0, by omega⟩)) := fun m => by
                induction m with
                | zero => rfl
                | succ m ihm => rw [Function.iterate_succ_apply', ← hpos_i, ihm]
              have heq_i : (finRotate k)^[i.val] ⟨0, by omega⟩ = i := Fin.ext (by
                have hv : ∀ m (x : Fin k), ((finRotate k)^[m] x).val = (x.val + m) % k := fun m => by
                  induction m with
                  | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
                  | succ m ihm => intro x; rw [Function.iterate_succ_apply',
                      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ihm,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                rw [hv]; simp [Nat.mod_eq_of_lt i.isLt])
              exact heq_i ▸ hrot i.val
            rw [Function.iterate_succ_apply']
            split_ifs with hp
            · have h1 := (hstep_b ((finRotate k)^[t] ⟨0, by omega⟩)).mpr hp
              rw [h1]; change ((idx ((finRotate k)^[t] ⟨0, by omega⟩)).val + 1) % D.B = _
              rw [ih, ite_eq_left hp, Nat.mod_add_mod, Nat.add_assoc]
            · have h1 := (hdir_cons ((finRotate k)^[t] ⟨0, by omega⟩)).resolve_left
                (mt (hstep_b ((finRotate k)^[t] ⟨0, by omega⟩)).mp hp)
              have hv := congrArg Fin.val h1
              change (idx ((finRotate k)^[t] ⟨0, by omega⟩)).val =
                ((idx (finRotate k ((finRotate k)^[t] ⟨0, by omega⟩))).val + 1) % D.B at hv
              rw [ih, ite_eq_right hp] at hv
              have hlt := (idx (finRotate k ((finRotate k)^[t] ⟨0, by omega⟩))).isLt
              have hmod_b : (idx (finRotate k ((finRotate k)^[t] ⟨0, by omega⟩))).val =
                  (((idx ⟨0, by omega⟩).val + t * (D.B - 1)) % D.B + (D.B - 1)) % D.B := by
                have hnx : (((idx ⟨0, by omega⟩).val + t * (D.B - 1)) % D.B + (D.B - 1)) % D.B =
                    (((idx (finRotate k ((finRotate k)^[t] ⟨0, by omega⟩))).val + 1) % D.B + (D.B - 1)) % D.B :=
                  congrArg (fun x => (x + (D.B - 1)) % D.B) hv
                conv_rhs at hnx =>
                  rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + (D.B - 1) = D.B by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
                exact hnx.symm
              rw [hmod_b, Nat.mod_add_mod]; congr 1; ring
        have hk_eq16 : k = D.B := by
          have hk_le : k ≤ D.B := by
            have := Fintype.card_le_of_injective idx hidx_inj; simp at this; exact this
          have hret : (finRotate k)^[k] ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
            have hv : ∀ m (x : Fin k), ((finRotate k)^[m] x).val = (x.val + m) % k := fun m => by
              induction m with
              | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
              | succ m ihm => intro x; rw [Function.iterate_succ_apply',
                  DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ihm,
                  Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rw [hv]; simp)
          have h0 := hiter_eq k; rw [hret] at h0
          have hmod_zero (c : ℕ) (he : ((idx ⟨0, by omega⟩).val + c) % D.B = (idx ⟨0, by omega⟩).val) :
              D.B ∣ c := by
            have hlt := (idx ⟨0, by omega⟩).isLt
            have h1 : (idx ⟨0, by omega⟩).val + c ≡ (idx ⟨0, by omega⟩).val + 0 [MOD D.B] := by
              change ((idx ⟨0, by omega⟩).val + c) % D.B = ((idx ⟨0, by omega⟩).val + 0) % D.B
              rw [Nat.add_zero, Nat.mod_eq_of_lt hlt, he]
            exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' _ h1)
          split_ifs at h0 with hp
          · exact Nat.le_antisymm hk_le (Nat.le_of_dvd (by omega) (hmod_zero k h0.symm))
          · have hdv := hmod_zero (k * (D.B - 1)) h0.symm
            have hcop : Nat.Coprime (D.B - 1) D.B := by
              rw [Nat.coprime_comm]; exact (Nat.coprime_self_sub_right (by omega : 1 ≤ D.B)).mpr (by simp)
            exact Nat.le_antisymm hk_le (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hdv))
        have hsurj_idx : Function.Surjective idx :=
          (Fintype.bijective_iff_injective_and_card idx |>.mpr ⟨hidx_inj, by simp [hk_eq16]⟩).2
        have hall_soo_s : ∀ j : Fin D.B, s ∈ (boundaryEdgeFace D j).val := fun j => by
          obtain ⟨i, hi⟩ := hsurj_idx j
          rcases hdir_cons i with h1 | h1
          · have hfeq : boundaryEdgeFace D j = (F i).val :=
              (boundaryEdgeFace_unique D j
                (by rw [hF_verts i]; simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; rw [← hi, hidx i])
                (by rw [hF_verts i]; simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; rw [← hi, ← h1, hidx (finRotate k i)])).symm
            rw [hfeq, hF_verts i]; simp
          · have hpr := hdir_cons ((finRotate k).symm i)
            have hbi : idx ((finRotate k).symm i) = D.boundary.next j := by
              rcases hpr with hp | hp
              · exfalso
                have hp' : j = D.boundary.next (idx ((finRotate k).symm i)) := by
                  simpa only [Equiv.apply_symm_apply, hi] using hp
                have heq_f : idx (finRotate k i) = idx ((finRotate k).symm i) :=
                  hninj _ _ _ (by rw [← h1, hi]) hp'.symm
                have hv := congrArg Fin.val (hidx_inj heq_f)
                have h2' : (finRotate k ((finRotate k).symm i)).val = i.val :=
                  congrArg Fin.val ((finRotate k).apply_symm_apply i)
                rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv h2'
                have hsi := ((finRotate k).symm i).isLt
                have hi' := i.isLt
                by_cases c1 : i.val + 1 < k <;> by_cases c2 : ((finRotate k).symm i).val + 1 < k
                · rw [Nat.mod_eq_of_lt c1] at hv; rw [Nat.mod_eq_of_lt c2] at h2'; omega
                · rw [Nat.mod_eq_of_lt c1] at hv
                  rw [show (((finRotate k).symm i).val + 1) % k = 0 by rw [show ((finRotate k).symm i).val + 1 = k by omega, Nat.mod_self]] at h2'; omega
                · rw [show (i.val + 1) % k = 0 by rw [show i.val + 1 = k by omega, Nat.mod_self]] at hv
                  rw [Nat.mod_eq_of_lt c2] at h2'; omega
                · rw [show (i.val + 1) % k = 0 by rw [show i.val + 1 = k by omega, Nat.mod_self]] at hv
                  rw [show (((finRotate k).symm i).val + 1) % k = 0 by rw [show ((finRotate k).symm i).val + 1 = k by omega, Nat.mod_self]] at h2'; omega
              · simpa only [Equiv.apply_symm_apply, hi] using hp
            have hfeq : boundaryEdgeFace D j = (F ((finRotate k).symm i)).val :=
              (boundaryEdgeFace_unique D j
                (by rw [hF_verts ((finRotate k).symm i)]; simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; rw [Equiv.apply_symm_apply, ← hi, hidx i])
                (by rw [hF_verts ((finRotate k).symm i)]; simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; rw [← hbi, hidx ((finRotate k).symm i)])).symm
            rw [hfeq, hF_verts ((finRotate k).symm i)]; simp
        have hno_s_in : ∀ f ∈ innerFaces D, s ∉ f.val := fun f hf hsf => by
          have hinjF : Function.Injective (fun j : Fin k => (F j).val) := fun _ _ h => F.injective (Subtype.ext h)
          have hsurjF : Finset.univ.image (fun j : Fin k => (F j).val) = Finset.univ.filter (fun g : D.Face => s ∈ g.val) :=
            Finset.eq_of_subset_of_card_le
              (fun g hg => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F j).property⟩)
              (by rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_fin]
                  have h1 := VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover hs_nb
                  have h2 : (Finset.univ.filter fun g : D.Face => s ∈ g.val).card = Fintype.card (IncidentFace D.center s) := by
                    rw [← Fintype.card_coe]; exact Fintype.card_congr {
                      toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
                      invFun := fun y => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  rw [h2, h1])
          have hmemF : f ∈ Finset.univ.image (fun j : Fin k => (F j).val) := by
            rw [hsurjF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmemF
          have h2b : ({(u t).val, (u (finRotate k t)).val} : Finset _) ⊆ f.val ∩ BoundarySites D := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by rw [← ht, hF_verts t]; simp, hall t⟩
            · exact Finset.mem_inter.mpr ⟨by rw [← ht, hF_verts t]; simp, hall (finRotate k t)⟩
          have hne_u : (u t).val ≠ (u (finRotate k t)).val := fun h => by
            have hv := congrArg Fin.val (hu_inj h)
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
            have := t.isLt
            by_cases c : t.val + 1 < k
            · rw [Nat.mod_eq_of_lt c] at hv; omega
            · rw [show (t.val + 1) % k = 0 by rw [show t.val + 1 = k by omega, Nat.mod_self]] at hv; omega
          have := Finset.card_le_card h2b; rw [Finset.card_pair hne_u] at this
          have := (Finset.mem_filter.mp hf).2; omega
        have hno_inner_b : ∀ f ∈ innerFaces D, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
            a ∈ D.interiorSites ∨ b ∈ D.interiorSites := fun f hf a b hab ha hb => by
          by_contra h; push Not at h
          have haB : a ∈ BoundarySites D := by
            by_contra hn; exact h.1 ((mem_interiorSites_iff D a).mpr hn)
          have hbB : b ∈ BoundarySites D := by
            by_contra hn; exact h.2 ((mem_interiorSites_iff D b).mpr hn)
          have hsub2 : ({a, b} : Finset _) ⊆ f.val ∩ BoundarySites D := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (fun e => Finset.mem_inter.mpr ⟨e ▸ ha, e ▸ haB⟩)
              (fun e => Finset.mem_inter.mpr ⟨e ▸ hb, e ▸ hbB⟩)
          have := Finset.card_le_card hsub2; rw [Finset.card_pair hab] at this
          have := (Finset.mem_filter.mp hf).2; omega
        obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (by
          rw [hpart_in, Finset.card_union_of_disjoint hdisj_SSO_H, hSSO_H_card]; decide : 0 < (innerFaces D).card)
        refine closed_face_set_false (innerFaces D) f0 hf0 fun f hf a b hab ha hb => ?_
        have ⟨g, hgf, hga, hgb⟩ : ∃ g : D.Face, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val := by
          rcases hno_inner_b f hf a b hab ha hb with hai | hbi
          · exact interior_edge_second_face_of_mem D hai f ha hb hab
          · obtain ⟨g, hgf, hgb, hga⟩ := interior_edge_second_face_of_mem D hbi f hb ha hab.symm
            exact ⟨g, hgf, hga, hgb⟩
        refine ⟨g, ?_, hgf, hga, hgb⟩
        rcases Finset.mem_union.mp (hpart_all ▸ Finset.mem_univ g) with hgS | hgIn
        · exfalso
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hgS
          have hfv := boundaryEdgeFace_val D j
          have hs_eq : boundaryEdgeApex D j = s := by
            have hsm := hall_soo_s j; rw [hfv] at hsm; simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
            rcases hsm with h | h | h
            · exact ((mem_interiorSites_iff D s).mp hs_int (h ▸ D.boundary.owner_boundary _)).elim
            · exact ((mem_interiorSites_iff D s).mp hs_int (h ▸ D.boundary.owner_boundary _)).elim
            · exact h.symm
          rw [hfv, hs_eq] at hga hgb; simp only [Finset.mem_insert, Finset.mem_singleton] at hga hgb
          rcases hga with rfl | rfl | rfl <;> rcases hgb with rfl | rfl | rfl
          · exact hab rfl
          · have hsub2 : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) ⊆ f.val ∩ BoundarySites D := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact hx.elim (fun e => Finset.mem_inter.mpr ⟨e ▸ ha, e ▸ D.boundary.owner_boundary _⟩)
                (fun e => Finset.mem_inter.mpr ⟨e ▸ hb, e ▸ D.boundary.owner_boundary _⟩)
            have := Finset.card_le_card hsub2; rw [Finset.card_pair hab] at this
            have := (Finset.mem_filter.mp hf).2; omega
          · exact hno_s_in f hf hb
          · have hsub2 : ({D.boundary.owner (D.boundary.next j), D.boundary.owner j} : Finset _) ⊆ f.val ∩ BoundarySites D := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact hx.elim (fun e => Finset.mem_inter.mpr ⟨e ▸ ha, e ▸ D.boundary.owner_boundary _⟩)
                (fun e => Finset.mem_inter.mpr ⟨e ▸ hb, e ▸ D.boundary.owner_boundary _⟩)
            have := Finset.card_le_card hsub2; rw [Finset.card_pair hab] at this
            have := (Finset.mem_filter.mp hf).2; omega
          · exact hab rfl
          · exact hno_s_in f hf hb
          · exact hno_s_in f hf ha
          · exact hno_s_in f hf ha
          · exact hab rfl
        · exact hgIn
      obtain ⟨iI, hiI⟩ := hex_int
      have hbi_eq : ∃ i1 i2 : Fin k, i1 ≠ i2 ∧
          (u i1).val ∈ BoundarySites D ∧ (u (finRotate k i1)).val ∉ BoundarySites D ∧
          (u i2).val ∉ BoundarySites D ∧ (u (finRotate k i2)).val ∈ BoundarySites D := by
        have hrot_val : ∀ m (x : Fin k), ((finRotate k)^[m] x).val = (x.val + m) % k := fun m => by
          induction m with
          | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
          | succ m ihm => intro x; rw [Function.iterate_succ_apply',
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ihm,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hfind1 : ∀ (n : ℕ) (x : Fin k), (u x).val ∈ BoundarySites D →
            (u ((finRotate k)^[n] x)).val ∉ BoundarySites D →
            ∃ y : Fin k, (u y).val ∈ BoundarySites D ∧ (u (finRotate k y)).val ∉ BoundarySites D := fun n => by
          induction n with
          | zero => intro x hx1 hx2; exact (hx2 hx1).elim
          | succ n ih =>
            intro x hx1 hx2
            by_cases hm : (u (finRotate k x)).val ∈ BoundarySites D
            · exact ih (finRotate k x) hm (by rwa [← Function.iterate_succ_apply])
            · exact ⟨x, hx1, hm⟩
        have hfind2 : ∀ (n : ℕ) (x : Fin k), (u x).val ∉ BoundarySites D →
            (u ((finRotate k)^[n] x)).val ∈ BoundarySites D →
            ∃ y : Fin k, (u y).val ∉ BoundarySites D ∧ (u (finRotate k y)).val ∈ BoundarySites D := fun n => by
          induction n with
          | zero => intro x hx1 hx2; exact (hx1 hx2).elim
          | succ n ih =>
            intro x hx1 hx2
            by_cases hm : (u (finRotate k x)).val ∈ BoundarySites D
            · exact ⟨x, hx1, hm⟩
            · exact ih (finRotate k x) hm (by rwa [← Function.iterate_succ_apply])
        have hreach : ∀ a b : Fin k, ∃ n : ℕ, (finRotate k)^[n] a = b := fun a b =>
          ⟨(b.val + k - a.val) % k, Fin.ext (by
            rw [hrot_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show a.val + (b.val + k - a.val) = b.val + k by have := a.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])⟩
        obtain ⟨n1, hn1⟩ := hreach iB iI
        obtain ⟨n2, hn2⟩ := hreach iI iB
        obtain ⟨y1, hy1a, hy1b⟩ := hfind1 n1 iB (hiB.symm ▸ hoB) (hn1.symm ▸ hiI)
        obtain ⟨y2, hy2a, hy2b⟩ := hfind2 n2 iI hiI (hn2.symm ▸ hiB.symm ▸ hoB)
        exact ⟨y1, y2, fun h => hy2a (h ▸ hy1a), hy1a, hy1b, hy2a, hy2b⟩
      obtain ⟨i1, i2, hne12, h1a, h1b, h2a, h2b⟩ := hbi_eq
      have hmem_sso (i : Fin k)
          (hxor : ((u i).val ∈ BoundarySites D ∧ (u (finRotate k i)).val ∉ BoundarySites D) ∨
                  ((u i).val ∉ BoundarySites D ∧ (u (finRotate k i)).val ∈ BoundarySites D)) :
          (F i).val ∈ SSO.filter fun f => s ∈ f.val := by
        have hcard1 : ((F i).val.val ∩ BoundarySites D).card = 1 := by
          rw [hF_verts i]
          rcases hxor with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have heq : ({s, (u i).val, (u (finRotate k i)).val} ∩ BoundarySites D) = {(u i).val} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx | hx | hx, hxb⟩
                · exact ((mem_interiorSites_iff D s).mp hs_int (hx ▸ hxb)).elim
                · exact hx
                · exact (hb (hx ▸ hxb)).elim
              · rintro rfl; exact ⟨by simp, ha⟩
            rw [heq, Finset.card_singleton]
          · have heq : ({s, (u i).val, (u (finRotate k i)).val} ∩ BoundarySites D) = {(u (finRotate k i)).val} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx | hx | hx, hxb⟩
                · exact ((mem_interiorSites_iff D s).mp hs_int (hx ▸ hxb)).elim
                · exact (ha (hx ▸ hxb)).elim
                · exact hx
              · rintro rfl; exact ⟨by simp, hb⟩
            rw [heq, Finset.card_singleton]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hcard1⟩,
          by rw [hF_verts i]; simp⟩
      have hneF : (F i1).val ≠ (F i2).val := fun h => hne12 (F.injective (Subtype.ext h))
      have hsub2 : ({(F i1).val, (F i2).val} : Finset D.Face) ⊆ SSO.filter fun f => s ∈ f.val := fun f hf => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact hmem_sso i1 (Or.inl ⟨h1a, h1b⟩)
        · exact hmem_sso i2 (Or.inr ⟨h2a, h2b⟩)
      have hc := Finset.card_le_card hsub2; rw [Finset.card_pair hneF] at hc; exact hc
    have hdbl : 2 * (ShellSites D).card ≤ 2 * SSO.card := by
      calc 2 * (ShellSites D).card
          = ∑ _s ∈ ShellSites D, 2 := by simp [mul_comm]
        _ ≤ ∑ s ∈ ShellSites D, (SSO.filter fun f => s ∈ f.val).card := Finset.sum_le_sum h2_each
        _ = ∑ s ∈ ShellSites D, ∑ f ∈ SSO, if s ∈ f.val then 1 else 0 := by
            refine Finset.sum_congr rfl fun s _ => by simp [Finset.sum_boole]
        _ = ∑ f ∈ SSO, ∑ s ∈ ShellSites D, if s ∈ f.val then 1 else 0 := Finset.sum_comm
        _ = ∑ f ∈ SSO, (f.val ∩ ShellSites D).card :=
            Finset.sum_congr rfl fun f _ => by rw [← Finset.card_filter]; congr 1; ext s; simp [and_comm]
        _ ≤ ∑ _f ∈ SSO, 2 := Finset.sum_le_sum fun f hf => by
            have hdisj_b : Disjoint (f.val ∩ ShellSites D) (f.val ∩ BoundarySites D) :=
              Finset.disjoint_left.mpr fun x h1 h2 =>
                (mem_interiorSites_iff D x).mp (ShellSites_subset_interior D (Finset.mem_inter.mp h1).2)
                  (Finset.mem_inter.mp h2).2
            have hun : (f.val ∩ ShellSites D) ∪ (f.val ∩ BoundarySites D) ⊆ f.val :=
              Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
            have hc := Finset.card_le_card hun
            have hf3 : f.val.card = 3 := by
              have hv : f.val = {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} :=
                (positiveTriangle_vertices f).symm
              have htv := positiveTriangle_valid D.normalizedCover f
              rw [hv, Finset.card_insert_of_notMem (by simp [htv.1.ne, htv.2.2.ne.symm]),
                  Finset.card_insert_of_notMem (by simp [htv.2.1.ne]), Finset.card_singleton]
            rw [Finset.card_union_of_disjoint hdisj_b, (Finset.mem_filter.mp hf).2, hf3] at hc; omega
        _ = 2 * SSO.card := by simp [mul_comm]
    omega
  let angAt (f : D.Face) (v : Fin D.m) : ℝ :=
    if h : v ∈ f.val then VoronoiStarBudget.faceAngle ⟨f, h⟩ else 0
  let γOf (k : Fin D.B) : ℝ :=
    angle (vsub (D.center (D.boundary.owner k)) (D.center (boundaryEdgeApex D k)))
      (vsub (D.center (D.boundary.owner (D.boundary.next k))) (D.center (boundaryEdgeApex D k)))
  have hγ_eq_ang (k : Fin D.B) : γOf k = angAt (boundaryEdgeFace D k) (boundaryEdgeApex D k) := by
    have hsp := boundaryEdgeApex_spec D k
    simp only [angAt, hsp.1, ↓reduceDIte]
    let fi : IncidentFace D.center (boundaryEdgeApex D k) := ⟨boundaryEdgeFace D k, hsp.1⟩
    have hne_ab : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
      D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) k
    have hpair : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) =
        {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
      have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
          {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        have hqf : q ∈ fi.val.val := by
          rcases hq with rfl | rfl
          · exact boundaryEdgeFace_mem_left D k
          · exact boundaryEdgeFace_mem_right D k
        rw [VoronoiStarBudget.face_eq fi] at hqf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
        rcases hqf with rfl | h1 | h2
        · rcases hq with h | h
          · exact (hsp.2.1 h).elim
          · exact (hsp.2.2 h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hno : VoronoiStarBudget.other fi 0 ≠ VoronoiStarBudget.other fi 1 := fun h => by
        have hle : fi.val.val.card ≤ 2 := by
          rw [VoronoiStarBudget.face_eq fi, h,
            show ({boundaryEdgeApex D k, VoronoiStarBudget.other fi 1, VoronoiStarBudget.other fi 1} : Finset _) =
              {boundaryEdgeApex D k, VoronoiStarBudget.other fi 1} by ext; simp]
          exact Finset.card_le_two
        have := fi.val.card; omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_ab, Finset.card_pair hno])
    have ha' : D.boundary.owner k ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset _) := by rw [← hpair]; simp
    have hb' : D.boundary.owner (D.boundary.next k) ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset _) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    dsimp [γOf, VoronoiStarBudget.faceAngle, VoronoiStarBudget.ray₀, VoronoiStarBudget.ray₁]
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact (hne_ab (ha'.trans hb'.symm)).elim
    · change angle (vsub (D.center (D.boundary.owner k)) (D.center (boundaryEdgeApex D k)))
        (vsub (D.center (D.boundary.owner (D.boundary.next k))) (D.center (boundaryEdgeApex D k))) =
        angle (vsub (D.center (VoronoiStarBudget.other fi 0)) (D.center (boundaryEdgeApex D k)))
        (vsub (D.center (VoronoiStarBudget.other fi 1)) (D.center (boundaryEdgeApex D k)))
      rw [ha', hb']
    · change angle (vsub (D.center (D.boundary.owner k)) (D.center (boundaryEdgeApex D k)))
        (vsub (D.center (D.boundary.owner (D.boundary.next k))) (D.center (boundaryEdgeApex D k))) =
        angle (vsub (D.center (VoronoiStarBudget.other fi 0)) (D.center (boundaryEdgeApex D k)))
        (vsub (D.center (VoronoiStarBudget.other fi 1)) (D.center (boundaryEdgeApex D k)))
      rw [ha', hb', angle_symm]
    · exact (hne_ab (ha'.trans hb'.symm)).elim
  have htri_sum : ∀ f : D.Face, ∑ v ∈ f.val, angAt f v = Real.pi := fun f => by
    let t := positiveTriangle f
    have hv := positiveTriangle_vertices f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hcr : cross (vsub (D.center t.b) (D.center t.a)) (vsub (D.center t.c) (D.center t.a)) ≠ 0 := by
      have hp := positiveTriangle_positive D.normalizedCover f; unfold orient at hp; linarith
    have hs := DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum hcr
    have hfv : f.val = {t.a, t.b, t.c} := hv.symm
    have heq_ang : ∀ {x y z : Fin D.m} (hx : x ∈ f.val), f.val = {x, y, z} → y ≠ z → x ≠ y → x ≠ z →
        angAt f x = angle (vsub (D.center y) (D.center x)) (vsub (D.center z) (D.center x)) :=
      fun {x y z} hx hfx hyz hxy hxz => by
        simp only [angAt, hx, ↓reduceDIte]
        let fi : IncidentFace D.center x := ⟨f, hx⟩
        have hpair : ({y, z} : Finset _) = {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
          have hsub : ({y, z} : Finset _) ⊆ {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := fun q hq => by
            have hqf : q ∈ fi.val.val := by rw [show fi.val.val = f.val from rfl, hfx]; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
            rw [VoronoiStarBudget.face_eq fi] at hqf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq hqf ⊢
            rcases hqf with rfl | h1 | h2
            · rcases hq with h | h; exact (hxy h).elim; exact (hxz h).elim
            · exact Or.inl h1
            · exact Or.inr h2
          have hno : VoronoiStarBudget.other fi 0 ≠ VoronoiStarBudget.other fi 1 := fun h => by
            have hle : fi.val.val.card ≤ 2 := by
              rw [VoronoiStarBudget.face_eq fi, h,
                show ({x, VoronoiStarBudget.other fi 1, VoronoiStarBudget.other fi 1} : Finset _) =
                  {x, VoronoiStarBudget.other fi 1} by ext; simp]
              exact Finset.card_le_two
            have := fi.val.card; omega
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyz, Finset.card_pair hno])
        have hy' : y ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset _) := by rw [← hpair]; simp
        have hz' : z ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset _) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hz'
        dsimp [VoronoiStarBudget.faceAngle, VoronoiStarBudget.ray₀, VoronoiStarBudget.ray₁]
        rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
        · exact (hyz (hy'.trans hz'.symm)).elim
        · rw [hy', hz']
        · rw [hy', hz', angle_symm]
        · exact (hyz (hy'.trans hz'.symm)).elim
    rw [hfv, Finset.sum_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with h | h; exact ht.1.ne h; exact ht.2.2.ne h.symm),
        Finset.sum_insert (by intro h; exact ht.2.1.ne (Finset.mem_singleton.mp h)), Finset.sum_singleton]
    have h1 := heq_ang (x := t.a) (y := t.b) (z := t.c) (by rw [hfv]; simp) hfv ht.2.1.ne ht.1.ne ht.2.2.ne.symm
    have h2 := heq_ang (x := t.b) (y := t.c) (z := t.a) (by rw [hfv]; simp) (by rw [hfv]; ext; simp; tauto) ht.2.2.ne ht.2.1.ne ht.1.ne.symm
    have h3 := heq_ang (x := t.c) (y := t.a) (z := t.b) (by rw [hfv]; simp) (by rw [hfv]; ext; simp; tauto) ht.1.ne ht.2.2.ne ht.2.1.ne.symm
    rw [h1, h2, h3]; linarith only [hs]
  have hsum_all_in : (∑ f ∈ innerFaces D, ∑ v ∈ f.val, angAt f v) = 26 * Real.pi := by
    calc _ = ∑ _f ∈ innerFaces D, Real.pi := Finset.sum_congr rfl fun f _ => htri_sum f
      _ = ((innerFaces D).card : ℝ) * Real.pi := by simp
      _ = 26 * Real.pi := by rw [hpart_in, Finset.card_union_of_disjoint hdisj_SSO_H, hSSO_H_card]; norm_num
  have hsum_swap : (∑ f ∈ innerFaces D, ∑ v ∈ f.val, angAt f v) =
      (∑ v ∈ D.interiorSites, ∑ f ∈ innerFaces D, angAt f v) +
      (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) := by
    have hsplit_f (f : D.Face) : (∑ v ∈ f.val, angAt f v) =
        (∑ v ∈ D.interiorSites, if v ∈ f.val then angAt f v else 0) +
        (∑ o ∈ f.val ∩ BoundarySites D, angAt f o) := by
      have h1 : ∑ v ∈ f.val, angAt f v = (∑ v ∈ f.val ∩ D.interiorSites, angAt f v) +
          (∑ o ∈ f.val ∩ BoundarySites D, angAt f o) := by
        have hdj : Disjoint (f.val ∩ D.interiorSites) (f.val ∩ BoundarySites D) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_interiorSites_iff D x).mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
        rw [← Finset.sum_union hdj]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => by
                 by_cases hb : x ∈ BoundarySites D
                 · exact Or.inr ⟨hx, hb⟩
                 · exact Or.inl ⟨hx, (mem_interiorSites_iff D x).mpr hb⟩,
               by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
      have h2 : ∑ v ∈ f.val ∩ D.interiorSites, angAt f v =
          ∑ v ∈ D.interiorSites, if v ∈ f.val then angAt f v else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext x; simp [and_comm]
      rw [h1, h2]
    calc (∑ f ∈ innerFaces D, ∑ v ∈ f.val, angAt f v)
        = (∑ f ∈ innerFaces D, ∑ v ∈ D.interiorSites, if v ∈ f.val then angAt f v else 0) +
          (∑ f ∈ innerFaces D, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => hsplit_f f
      _ = _ := by
          congr 1
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun f _ => by
              by_cases hvf : v ∈ f.val <;> simp [angAt, hvf]
          · rw [hpart_in, Finset.sum_union hdisj_SSO_H]
            have hH0 : ∑ f ∈ H, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o = 0 :=
              Finset.sum_eq_zero fun f hf => by rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hf).2]; simp
            rw [hH0, add_zero]
  have hsum_int_2pi : ∀ v ∈ D.interiorSites, ∑ f : D.Face, angAt f v = 2 * Real.pi := fun v hv => by
    have hnb := (mem_interiorSites_iff D v).mp hv
    have h2pi := VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover hnb
    have heq : (∑ f : D.Face, angAt f v) = ∑ f : IncidentFace D.center v, VoronoiStarBudget.faceAngle f := by
      have h1 : (∑ f : D.Face, angAt f v) = ∑ f ∈ Finset.univ.filter (fun f : D.Face => v ∈ f.val), angAt f v := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => by by_cases hvf : v ∈ f.val <;> simp [angAt, hvf]
      rw [h1]
      refine (Finset.sum_nbij (fun f : IncidentFace D.center v => f.val)
        (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun f hf => ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩)
        (fun f _ => by simp [angAt, f.property])).symm
    rw [heq]; exact h2pi
  have hsum_SOO_int : (∑ v ∈ D.interiorSites, ∑ f ∈ SOO, angAt f v) = ∑ k : Fin D.B, γOf k := by
    rw [Finset.sum_comm]
    change (∑ f ∈ Finset.univ.image (boundaryEdgeFace D), ∑ v ∈ D.interiorSites, angAt f v) = _
    rw [Finset.sum_image (fun a _ b _ h => hinj_soo h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hγ_eq_ang k]
    refine Finset.sum_eq_single (boundaryEdgeApex D k) (fun v hv hne => ?_) (fun h =>
      (h (ShellSites_subset_interior D (hapex_shell k))).elim)
    have hnot : v ∉ (boundaryEdgeFace D k).val := fun hvm => by
      rw [boundaryEdgeFace_val D k] at hvm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with rfl | rfl | rfl
      · exact (mem_interiorSites_iff D _).mp hv (D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D _).mp hv (D.boundary.owner_boundary _)
      · exact hne rfl
    simp [angAt, hnot]
  have hInt14 : D.interiorSites.card = 14 := by
    have hbi := DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
    have hBc : D.boundary.count = D.B := rfl
    omega
  have hangle_id : (∑ k : Fin D.B, γOf k) - (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) = 2 * Real.pi := by
    have hsplit_int (v : Fin D.m) (hv : v ∈ D.interiorSites) :
        (∑ f ∈ innerFaces D, angAt f v) + (∑ f ∈ SOO, angAt f v) = 2 * Real.pi := by
      rw [add_comm, ← Finset.sum_union hdisj_SOO_in, ← hpart_all]; exact hsum_int_2pi v hv
    have htot := Finset.sum_congr rfl hsplit_int
    rw [Finset.sum_add_distrib, Finset.sum_const, hInt14, nsmul_eq_mul, hsum_SOO_int] at htot
    push_cast at htot; linarith [hsum_all_in, hsum_swap, htot]
  let b := capAngleDeriv p35 (2499142 / 1000000)
  let aAc := capAngleFn p35 (2499142 / 1000000) - b * (2499142 / 1000000)
  let dg := taxedOrdDeriv b (Real.pi / 8)
  let Bd := dg * (Real.pi / 8) - taxedOrdFn b (Real.pi / 8) - (A0 - aAc)
  have hsum_edges : dg * (2 * Real.pi) - 16 * Bd ≤
      ((∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ SOO, scaledFaceArea D f) / upperRadius ^ 2 -
      p35 * (∑ k : Fin D.B, γOf k) + 16 * A0 := by
    have hB4 := lemma_B4_ccw_order D hU
    have heach (k : Fin D.B) := b16_single_edge_lower_35 D hU k
      (boundaryEdgeApex_spec D k).2.1
      (boundaryEdgeApex_spec D k).2.2
      (boundaryEdgeApex_spec D k).1
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => heach k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hB16, nsmul_eq_mul] at hsum
    rw [hB4.2.2.2] at hsum
    have hdiv_s : (∑ k : Fin D.B, scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2) =
        (∑ f ∈ SOO, scaledFaceArea D f) / upperRadius ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      change _ = ∑ f ∈ Finset.univ.image (boundaryEdgeFace D), scaledFaceArea D f
      exact (Finset.sum_image (fun a _ b _ h => hinj_soo h)).symm
    have hdiv_sec : (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) =
        (∑ k : Fin D.B, scaledSectorArea D k) / upperRadius ^ 2 := (Finset.sum_div _ _ _).symm
    have hrew : (∑ k : Fin D.B, (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2) =
        ((∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ SOO, scaledFaceArea D f) / upperRadius ^ 2 := by
      simp_rw [sub_div]; rw [Finset.sum_sub_distrib, hdiv_sec, hdiv_s]
    push_cast at hsum
    dsimp only [b, aAc, dg, Bd] at hsum hrew ⊢
    linarith only [hsum, hrew]
  have htel : (∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ SOO, scaledFaceArea D f =
      scaleFactor D.rho ^ 2 * ∑ f ∈ innerFaces D, VoronoiStarArea.area f := by
    rw [← lemma_B5_area_telescoping D, hpart_all, Finset.sum_union hdisj_SOO_in, add_sub_cancel_left,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold scaledFaceArea VoronoiStarArea.area; rw [← mul_div_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [scaledCenter, cross, Prod.smul_mk]; ring
  have harea_in_ge : ((∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ SOO, scaledFaceArea D f) / upperRadius ^ 2 ≤
      (∑ f ∈ innerFaces D, VoronoiStarArea.area f) / D.rho ^ 2 := by
    rw [htel, div_le_div_iff₀ hU2 hρ2]
    have hnn : 0 ≤ ∑ f ∈ innerFaces D, VoronoiStarArea.area f :=
      Finset.sum_nonneg fun f _ => (face_area_pos f).le
    have hmul := mul_le_mul_of_nonneg_left (scaleFactor_sq_mul_rho_sq_lt hρ_pos hU).le hnn
    linarith only [hmul]
  have hSSO_area_le : (∑ f ∈ SSO, VoronoiStarArea.area f) / D.rho ^ 2 ≤
      (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D,
        if h : o ∈ f.val then f35 (VoronoiStarBudget.faceAngle ⟨f, h⟩) else 0) := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨o, hoEq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2
    have hoh : o ∈ f.val := (Finset.mem_inter.mp (by rw [hoEq]; simp : o ∈ f.val ∩ BoundarySites D)).1
    rw [hoEq, Finset.sum_singleton]; simp only [hoh, ↓reduceDIte]
    have h1 := VoronoiStarArea.area_at_site D.normalizedCover (⟨f, hoh⟩ : IncidentFace D.center o)
    have h2 := VoronoiStarArea.one_triangle D.normalizedCover (⟨f, hoh⟩ : IncidentFace D.center o)
    rw [div_le_iff₀ hρ2]; dsimp [f35]; linarith
  have hSSO_id : (∑ f ∈ SSO, b16SSOFaceLoss D f) / D.rho ^ 2 =
      (SSO.card : ℝ) * J35 + p35 * (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) -
      (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D,
        if h : o ∈ f.val then f35 (VoronoiStarBudget.faceAngle ⟨f, h⟩) else 0) := by
    rw [Finset.sum_div]
    have hconv : ∀ f ∈ SSO, b16SSOFaceLoss D f / D.rho ^ 2 =
        J35 + p35 * (∑ o ∈ f.val ∩ BoundarySites D, angAt f o) -
        (∑ o ∈ f.val ∩ BoundarySites D, if h : o ∈ f.val then f35 (VoronoiStarBudget.faceAngle ⟨f, h⟩) else 0) :=
      fun f hf => by
        obtain ⟨o, hoEq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2
        have hoh : o ∈ f.val := (Finset.mem_inter.mp (by rw [hoEq]; simp : o ∈ f.val ∩ BoundarySites D)).1
        unfold b16SSOFaceLoss; rw [hoEq, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
        simp only [hoh, ↓reduceDIte, angAt, R35]; field_simp [hρ2.ne']
    rw [Finset.sum_congr rfl hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have htot_div : b16TotalLoss D / D.rho ^ 2 =
      (H.card : ℝ) * A0 - (∑ f ∈ H, VoronoiStarArea.area f) / D.rho ^ 2 +
      (∑ f ∈ SSO, b16SSOFaceLoss D f) / D.rho ^ 2 := by
    unfold b16TotalLoss; rw [hpart_in, Finset.sum_union hdisj_SSO_H, add_div]
    have hH_eq : ∑ f ∈ H, b16OuterFaceLoss D f = (H.card : ℝ) * (A0 * D.rho ^ 2) - ∑ f ∈ H, VoronoiStarArea.area f := by
      have := Finset.sum_congr rfl fun f hf => show b16OuterFaceLoss D f = A0 * D.rho ^ 2 - VoronoiStarArea.area f by
        unfold b16OuterFaceLoss; rw [ite_eq_left hf]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hS_eq : ∑ f ∈ SSO, b16OuterFaceLoss D f = ∑ f ∈ SSO, b16SSOFaceLoss D f :=
      Finset.sum_congr rfl fun f hf => by
        unfold b16OuterFaceLoss; rw [ite_eq_right (Finset.disjoint_left.mp hdisj_SSO_H hf)]
    rw [hH_eq, hS_eq, add_comm]; congr 1; rw [sub_div]; field_simp [hρ2.ne']
  have hK10 : (10 : ℝ) ≤ (SSO.card : ℝ) := by exact_mod_cast (by omega : 10 ≤ SSO.card)
  have hJ_lt := J35_lt_A0
  have hsum_in_split : (∑ f ∈ innerFaces D, VoronoiStarArea.area f) / D.rho ^ 2 =
      (∑ f ∈ H, VoronoiStarArea.area f) / D.rho ^ 2 + (∑ f ∈ SSO, VoronoiStarArea.area f) / D.rho ^ 2 := by
    rw [hpart_in, Finset.sum_union hdisj_SSO_H, add_div, add_comm]
  have hH_card_r : (H.card : ℝ) = 26 - (SSO.card : ℝ) := by
    have : (SSO.card : ℝ) + (H.card : ℝ) = 26 := by exact_mod_cast hSSO_H_card
    linarith
  have hloss_ub_div : b16TotalLoss D / D.rho ^ 2 ≤
      32 * A0 + 10 * J35 - 2 * Real.pi * p35 - (dg * (2 * Real.pi) - 16 * Bd) := by
    have hK_mono : (26 - (SSO.card : ℝ)) * A0 + (SSO.card : ℝ) * J35 ≤ 16 * A0 + 10 * J35 := by
      nlinarith only [hK10, hJ_lt]
    have hp35_eq : p35 * (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) =
        p35 * (∑ k : Fin D.B, γOf k) - 2 * Real.pi * p35 := by
      have : (∑ f ∈ SSO, ∑ o ∈ f.val ∩ BoundarySites D, angAt f o) = (∑ k : Fin D.B, γOf k) - 2 * Real.pi := by
        linarith only [hangle_id]
      rw [this]; ring
    rw [hH_card_r] at htot_div
    linarith only [htot_div, hSSO_id, hSSO_area_le, hsum_in_split, harea_in_ge, hsum_edges, hp35_eq, hK_mono]
  have hmain := b16_E_min_gt_rhs
  have hfin_div : b16TotalLoss D / D.rho ^ 2 < 14 * A0 - 6 * C1 - 2 := by
    dsimp only [b, aAc, dg, Bd] at hloss_ub_div hmain
    linarith only [hloss_ub_div, hmain]
  have hmul := mul_lt_mul_of_pos_right hfin_div hρ2
  rwa [div_mul_cancel₀ _ hρ2.ne'] at hmul

set_option maxHeartbeats 400000 in
private theorem b16_adj_deg4_total_loss_ge (D : RadialStrictVoronoiCover 30 radius)
    {d₁ d₂ : Fin D.m} (hd₁ : d₁ ∈ DeepSites D) (hd₂ : d₂ ∈ DeepSites D)
    (hadj : VoronoiAdjacent D.center d₁ d₂)
    (hdeg₁ : siteDegree D d₁ = 4) (hdeg₂ : siteDegree D d₂ = 4) :
    (10 * A0 - 4 * C1) * D.rho ^ 2 ≤ b16TotalLoss D := by
  have hd₁_int : d₁ ∈ D.interiorSites := DeepSites_subset_interior D hd₁
  have hd₂_int : d₂ ∈ D.interiorSites := DeepSites_subset_interior D hd₂
  have hd₁₂ : d₁ ≠ d₂ := hadj.1
  have hpair_card : (Finset.univ.filter (fun f : D.Face => d₁ ∈ f.val ∧ d₂ ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover ((mem_interiorSites_iff D d₁).mp hd₁_int) hadj
  obtain ⟨fu, fv, huv_face, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : d₁ ∈ fu.val ∧ d₂ ∈ fu.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : d₁ ∈ fv.val ∧ d₂ ∈ fv.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, hud₁, hud₂⟩ := face_exists_third fu d₁ d₂
  obtain ⟨v, hv_fv, hvd₁, hvd₂⟩ := face_exists_third fv d₁ d₂
  have hfu_val : fu.val = {d₁, d₂, u} :=
    face_vertices_of_three D.normalizedCover fu hd₁₂ hud₁.symm hud₂.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {d₁, d₂, v} :=
    face_vertices_of_three D.normalizedCover fv hd₁₂ hvd₁.symm hvd₂.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => huv_face (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  have hd₁u := adjacent_of_face D fu hud₁.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hd₁v := adjacent_of_face D fv hvd₁.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  have hd₂u := adjacent_of_face D fu hud₂.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hd₂v := adjacent_of_face D fv hvd₂.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  obtain ⟨w₁, hd₁w₁, hw₁d₂, hw₁u, hw₁v, hno_d₂w₁, hg₁u_m, hg₁v_m⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points ((mem_interiorSites_iff D d₁).mp hd₁_int)
      hdeg₁ hadj hd₁u hd₁v hud₂.symm hvd₂.symm huv (hfu_val ▸ fu.prop) (hfv_val ▸ fv.prop)
  have hfu_2 : ({d₂, d₁, u} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({d₂, d₁, u} : Finset (Fin D.m)) = fu.val := by rw [hfu_val]; ext x; simp; tauto
    exact this ▸ fu.prop
  have hfv_2 : ({d₂, d₁, v} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({d₂, d₁, v} : Finset (Fin D.m)) = fv.val := by rw [hfv_val]; ext x; simp; tauto
    exact this ▸ fv.prop
  obtain ⟨w₂, hd₂w₂, hw₂d₁, hw₂u, hw₂v, hno_d₁w₂, hg₂u_m, hg₂v_m⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points ((mem_interiorSites_iff D d₂).mp hd₂_int)
      hdeg₂ hadj.symm hd₂u hd₂v hud₁.symm hvd₁.symm huv hfu_2 hfv_2
  let g₁u : D.Face := ⟨{d₁, u, w₁}, hg₁u_m⟩
  let g₁v : D.Face := ⟨{d₁, v, w₁}, hg₁v_m⟩
  let g₂u : D.Face := ⟨{d₂, u, w₂}, hg₂u_m⟩
  let g₂v : D.Face := ⟨{d₂, v, w₂}, hg₂v_m⟩
  have hg₁u : g₁u.val = {d₁, u, w₁} := rfl
  have hg₁v : g₁v.val = {d₁, v, w₁} := rfl
  have hg₂u : g₂u.val = {d₂, u, w₂} := rfl
  have hg₂v : g₂v.val = {d₂, v, w₂} := rfl
  have h6_1 : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_2 : fu ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_3 : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_4 : fu ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_5 : fv ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_6 : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_7 : fv ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_8 : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_9 : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (by rw [hg₁u]; simp) (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm])
  have h6_10 : g₁u ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_11 : g₁u ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_12 : g₁v ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_13 : g₁v ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_14 : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (by rw [hg₂u]; simp) (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm])
  let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  have hw₁₂ : w₁ ≠ w₂ := fun heq => by
    subst heq
    refine closed_face_set_false S₆ fu (by simp [S₆]) fun f hf a b hab ha hb => ?_
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, by simp [S₆], huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, by simp [S₆], h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, by simp [S₆], huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, by simp [S₆], h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, by simp [S₆], h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, by simp [S₆], h6_10.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_10.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, by simp [S₆], h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, by simp [S₆], h6_13.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_13.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fu, by simp [S₆], h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₁u, by simp [S₆], h6_10, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_10, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fv, by simp [S₆], h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₁v, by simp [S₆], h6_13, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_13, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact (hab rfl).elim
  have hno_uv : ¬ VoronoiAdjacent D.center u v := by
    intro huv_adj
    obtain ⟨fuv, hfuv⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D hd₁u huv_adj hd₁v.symm
    obtain ⟨p1⟩ := build_deg4_patch D hd₁ hdeg₁
    obtain ⟨i0, hi0⟩ := p1.finF_all fu (by rw [hfu_val]; simp)
    obtain ⟨i1, hi1⟩ := p1.finF_all fv (by rw [hfv_val]; simp)
    obtain ⟨i2, hi2⟩ := p1.finF_all g₁u (by rw [hg₁u]; simp)
    obtain ⟨i3, hi3⟩ := p1.finF_all g₁v (by rw [hg₁v]; simp)
    obtain ⟨i4, hi4⟩ := p1.finF_all fuv (by rw [hfuv]; simp)
    -- 5 distinct faces in a 4-element `Fin 4`.
    have hf1 : fuv ≠ fu := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hfuv]; simp [hd₁₂.symm, hud₂.symm, hvd₂.symm]) |>.symm
    have hf2 : fuv ≠ fv := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hfuv]; simp [hd₁₂.symm, hud₂.symm, hvd₂.symm]) |>.symm
    have hf3 : fuv ≠ g₁u := face_ne_of_not_mem (x := w₁) (by rw [hg₁u]; simp) (by rw [hfuv]; simp [hd₁w₁.1.symm, hw₁u, hw₁v]) |>.symm
    have hf4 : fuv ≠ g₁v := face_ne_of_not_mem (x := w₁) (by rw [hg₁v]; simp) (by rw [hfuv]; simp [hd₁w₁.1.symm, hw₁u, hw₁v]) |>.symm
    have hc : ({fu, fv, g₁u, g₁v, fuv} : Finset D.Face).card = 5 := by
      simp [huv_face, h6_1, h6_2, h6_5, h6_6, h6_9, hf1.symm, hf2.symm, hf3.symm, hf4.symm]
    have hsub : ({fu, fv, g₁u, g₁v, fuv} : Finset D.Face) ⊆ Finset.univ.image p1.finF := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0.symm⟩
      · exact Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, hi1.symm⟩
      · exact Finset.mem_image.mpr ⟨i2, Finset.mem_univ _, hi2.symm⟩
      · exact Finset.mem_image.mpr ⟨i3, Finset.mem_univ _, hi3.symm⟩
      · exact Finset.mem_image.mpr ⟨i4, Finset.mem_univ _, hi4.symm⟩
    have hle := Finset.card_le_card hsub
    have himg : (Finset.univ.image p1.finF).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    omega
  have hno_w₁₂ : ¬ VoronoiAdjacent D.center w₁ w₂ := by
    intro hw_adj
    obtain ⟨fuw, hfuw⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
      (adjacent_of_face D g₁u hw₁u.symm (by rw [hg₁u]; simp) (by rw [hg₁u]; simp))
      hw_adj
      (adjacent_of_face D g₂u hw₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp))
    obtain ⟨fvw, hfvw⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
      (adjacent_of_face D g₁v hw₁v.symm (by rw [hg₁v]; simp) (by rw [hg₁v]; simp))
      hw_adj
      (adjacent_of_face D g₂v hw₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp))
    let S₈ : Finset D.Face := insert fuw (insert fvw S₆)
    have hne_uw_vw : fuw ≠ fvw := face_ne_of_not_mem (x := u) (by rw [hfuw]; simp) (by rw [hfvw]; simp [huv, hw₁u.symm, hw₂u.symm])
    have hnotS₆ (f : D.Face) (hw1 : w₁ ∈ f.val) (hw2 : w₂ ∈ f.val) : f ∉ S₆ := fun hm => by
      simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfu_val] at hw1; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw1
      · rw [hfv_val] at hw1; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw1
      · rw [hg₁u] at hw2; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw2
      · rw [hg₁v] at hw2; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw2
      · rw [hg₂u] at hw1; simp [hw₁d₂, hw₁u, hw₁₂] at hw1
      · rw [hg₂v] at hw1; simp [hw₁d₂, hw₁v, hw₁₂] at hw1
    have hnuw : fuw ∉ S₆ := hnotS₆ fuw (by rw [hfuw]; simp) (by rw [hfuw]; simp)
    have hnvw : fvw ∉ S₆ := hnotS₆ fvw (by rw [hfvw]; simp) (by rw [hfvw]; simp)
    have hm_uw : fuw ∈ S₈ := Finset.mem_insert_self _ _
    have hm_vw : fvw ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm_fu : fu ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hm_fv : fv ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hm_g1u : g₁u ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hm_g1v : g₁v ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
    have hm_g2u : g₂u ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
    have hm_g2v : g₂v ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
    have hs6_fu : fu ∈ S₆ := Finset.mem_insert_self _ _
    have hs6_fv : fv ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hs6_g1u : g₁u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hs6_g1v : g₁v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hs6_g2u : g₂u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hs6_g2v : g₂v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    refine closed_face_set_false S₈ fu hm_fu fun f hf a b hab ha hb => ?_
    simp only [S₈, S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfuw] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨g₁u, hm_g1u, fun h => hnuw (h ▸ hs6_g1u), by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, hm_g2u, fun h => hnuw (h ▸ hs6_g2u), by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, hm_g1u, fun h => hnuw (h ▸ hs6_g1u), by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, hne_uw_vw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₂u, hm_g2u, fun h => hnuw (h ▸ hs6_g2u), by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fvw, hm_vw, hne_uw_vw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
    · rw [hfvw] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨g₁v, hm_g1v, fun h => hnvw (h ▸ hs6_g1v), by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, hm_g2v, fun h => hnvw (h ▸ hs6_g2v), by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, hm_g1v, fun h => hnvw (h ▸ hs6_g1v), by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, hne_uw_vw, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₂v, hm_g2v, fun h => hnvw (h ▸ hs6_g2v), by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fuw, hm_uw, hne_uw_vw, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ hs6_g1u), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ hs6_g1u), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g1v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g1v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ by simp [S₆]), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ by simp [S₆]), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g2v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g2v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
  have hu_int := deep_neighbor_mem_interior D hd₁ hd₁u
  have hv_int := deep_neighbor_mem_interior D hd₁ hd₁v
  have hw₁_int := deep_neighbor_mem_interior D hd₁ hd₁w₁
  have hw₂_int := deep_neighbor_mem_interior D hd₂ hd₂w₂
  obtain ⟨h₁, hh₁_ne, hh₁_u, hh₁_w₁⟩ :=
    interior_edge_second_face_of_mem D hu_int g₁u (by rw [hg₁u]; simp) (by rw [hg₁u]; simp) hw₁u.symm
  obtain ⟨h₂, hh₂_ne, hh₂_v, hh₂_w₁⟩ :=
    interior_edge_second_face_of_mem D hv_int g₁v (by rw [hg₁v]; simp) (by rw [hg₁v]; simp) hw₁v.symm
  obtain ⟨h₃, hh₃_ne, hh₃_v, hh₃_w₂⟩ :=
    interior_edge_second_face_of_mem D hv_int g₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp) hw₂v.symm
  obtain ⟨h₄, hh₄_ne, hh₄_u, hh₄_w₂⟩ :=
    interior_edge_second_face_of_mem D hu_int g₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp) hw₂u.symm
  -- Distinctness of `h₁..h₄` and `S₆` (exact same as `StarAreaReduction.lemma_2B_adjacent_deg4_deep_deficit`)
  have hnotS₆_of_w₁ (h : D.Face) (hw : w₁ ∈ h.val) (hn1 : h ≠ g₁u) (hn2 : h ≠ g₁v) : h ∉ S₆ := fun hm => by
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
    · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
    · exact hn1 rfl
    · exact hn2 rfl
    · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
    · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw
  have hnotS₆_of_w₂ (h : D.Face) (hw : w₂ ∈ h.val) (hn1 : h ≠ g₂u) (hn2 : h ≠ g₂v) : h ∉ S₆ := fun hm => by
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
    · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
    · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
    · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
    · exact hn1 rfl
    · exact hn2 rfl
  have hh₁_nS6 := hnotS₆_of_w₁ h₁ hh₁_w₁ hh₁_ne (face_ne_of_not_mem hh₁_u (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm]))
  have hh₂_nS6 := hnotS₆_of_w₁ h₂ hh₂_w₁ (face_ne_of_not_mem hh₂_v (by rw [hg₁u]; simp [hvd₁, huv.symm, hw₁v.symm])) hh₂_ne
  have hh₃_nS6 := hnotS₆_of_w₂ h₃ hh₃_w₂ (face_ne_of_not_mem hh₃_v (by rw [hg₂u]; simp [hvd₂, huv.symm, hw₂v.symm])) hh₃_ne
  have hh₄_nS6 := hnotS₆_of_w₂ h₄ hh₄_w₂ hh₄_ne (face_ne_of_not_mem hh₄_u (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm]))
  have hh₁₂ : h₁ ≠ h₂ := fun h => hno_uv (adjacent_of_face D h₁ huv hh₁_u (h ▸ hh₂_v))
  have hh₃₄ : h₃ ≠ h₄ := fun h => hno_uv (adjacent_of_face D h₃ huv (h ▸ hh₄_u) hh₃_v)
  have hh₂₃ : h₂ ≠ h₃ := fun h => hno_w₁₂ (adjacent_of_face D h₂ hw₁₂ hh₂_w₁ (h ▸ hh₃_w₂))
  have hh₁₄ : h₁ ≠ h₄ := fun h => hno_w₁₂ (adjacent_of_face D h₁ hw₁₂ hh₁_w₁ (h ▸ hh₄_w₂))
  have hh₁₃ : h₁ ≠ h₃ := fun h => by
    have hsub : ({u, w₁, v, w₂} : Finset (Fin D.m)) ⊆ h₁.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh₁_u, hh₁_w₁, h ▸ hh₃_v, h ▸ hh₃_w₂]
    have h4c : ({u, w₁, v, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁u.symm, huv, hw₂u.symm, hw₁v, hw₁₂, hw₂v.symm]
    have := Finset.card_le_card hsub; rw [h4c, h₁.card] at this; omega
  have hh₂₄ : h₂ ≠ h₄ := fun h => by
    have hsub : ({v, w₁, u, w₂} : Finset (Fin D.m)) ⊆ h₂.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh₂_v, hh₂_w₁, h ▸ hh₄_u, h ▸ hh₄_w₂]
    have h4c : ({v, w₁, u, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁v.symm, huv.symm, hw₂v.symm, hw₁u, hw₁₂, hw₂u.symm]
    have := Finset.card_le_card hsub; rw [h4c, h₂.card] at this; omega
  -- `∑ S₆ area ≤ (|uw₁|² + |w₁v|² + |vw₂|² + |w₂u|²) / 4` via `quad_boundary_area_le`.
  have hS₆_area : (∑ f ∈ S₆, VoronoiStarArea.area f) ≤
      (sqDist (D.center u) (D.center w₁) + sqDist (D.center w₁) (D.center v) +
       sqDist (D.center v) (D.center w₂) + sqDist (D.center w₂) (D.center u)) / 4 := by
    have hrot_g₁u : g₁u.val = {d₁, u, w₁} := hg₁u
    have hswp_g₁v : g₁v.val = {d₁, w₁, v} := by rw [hg₁v, Finset.pair_comm]
    have hrot_g₂v : g₂v.val = {d₂, v, w₂} := hg₂v
    have hswp_g₂u : g₂u.val = {d₂, w₂, u} := by rw [hg₂u, Finset.pair_comm]
    have htri_s12 : ∀ (p q r : Fin D.m), ({p, q, r} : Finset (Fin D.m)) = {q, p, r} :=
      fun p q r => by rw [Finset.insert_comm]
    have htri_rotL : ∀ (p q r : Fin D.m), ({p, q, r} : Finset (Fin D.m)) = {r, q, p} :=
      fun p q r => by rw [Finset.pair_comm, Finset.insert_comm, Finset.pair_comm]
    have hs1 := dir_share_edge hrot_g₁u hswp_g₁v h6_9 hw₁v hud₁.symm hd₁w₁.1 hvd₁.symm
    have hstep23 :
        ((w₁, v) ∈ directedEdges (positiveTriangle g₁v) → (v, w₂) ∈ directedEdges (positiveTriangle g₂v)) ∧
        ((v, w₁) ∈ directedEdges (positiveTriangle g₁v) → (w₂, v) ∈ directedEdges (positiveTriangle g₂v)) := by
      have hg₁v_r1 : g₁v.val = {w₁, v, d₁} := by rw [hg₁v, htri_rotL]
      have hg₁v_r2 : g₁v.val = {v, w₁, d₁} := by rw [hg₁v_r1, htri_s12]
      have hfv_r1 : fv.val = {d₁, v, d₂} := by rw [hfv_val, Finset.pair_comm]
      have hfv_r2 : fv.val = {v, d₁, d₂} := by rw [hfv_r1, htri_s12]
      have hg₂v_r1 : g₂v.val = {d₂, v, w₂} := hg₂v
      have hg₂v_r2 : g₂v.val = {v, d₂, w₂} := by rw [hg₂v, htri_s12]
      constructor
      · intro hwv_g
        have hvd₁_g := (next_edge_of_face g₁v hg₁v_r1 hvd₁ hd₁w₁.1 hwv_g).1
        have hd₁v_f : (d₁, v) ∈ directedEdges (positiveTriangle fv) := by
          have hor := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle fv) (positiveTriangle_valid D.normalizedCover fv) v d₁).mpr
            ⟨hvd₁, by rw [positiveTriangle_vertices, hfv_val]; simp,
              by rw [positiveTriangle_vertices, hfv_val]; simp⟩
          rcases hor with hf | hr
          · exact (h6_6.symm (directed_edge_unique D.normalizedCover g₁v fv (v, d₁) hvd₁_g hf)).elim
          · exact hr
        have hvd₂_f := (next_edge_of_face fv hfv_r1 hvd₂ hd₁₂.symm hd₁v_f).1
        have hd₂v_g2 : (d₂, v) ∈ directedEdges (positiveTriangle g₂v) := by
          have hor := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle g₂v) (positiveTriangle_valid D.normalizedCover g₂v) v d₂).mpr
            ⟨hvd₂, by rw [positiveTriangle_vertices, hg₂v]; simp,
              by rw [positiveTriangle_vertices, hg₂v]; simp⟩
          rcases hor with hf | hr
          · exact (h6_8 (directed_edge_unique D.normalizedCover fv g₂v (v, d₂) hvd₂_f hf)).elim
          · exact hr
        exact (next_edge_of_face g₂v hg₂v_r1 hw₂v.symm hd₂w₂.1.symm hd₂v_g2).1
      · intro hvw_g
        have hd₁v_g := (next_edge_of_face g₁v hg₁v_r2 hd₁w₁.1.symm hvd₁.symm hvw_g).2
        have hvd₁_f : (v, d₁) ∈ directedEdges (positiveTriangle fv) := by
          have hm1 : d₁ ∈ (positiveTriangle fv).vertices := by
            rw [positiveTriangle_vertices, hfv_val]; exact Finset.mem_insert_self _ _
          have hm2 : v ∈ (positiveTriangle fv).vertices := by
            rw [positiveTriangle_vertices, hfv_val]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hpair := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle fv) (positiveTriangle_valid D.normalizedCover fv) d₁ v).mpr
            ⟨hvd₁.symm, hm1, hm2⟩
          rcases hpair with hf | hr
          · exact (h6_6.symm (directed_edge_unique D.normalizedCover g₁v fv (d₁, v) hd₁v_g hf)).elim
          · exact hr
        have hd₂v_f' : (d₂, v) ∈ directedEdges (positiveTriangle fv) :=
          (next_edge_of_face fv hfv_r2 hd₁₂ hvd₂.symm hvd₁_f).2
        have hvd₂_g2 : (v, d₂) ∈ directedEdges (positiveTriangle g₂v) := by
          have hm1 : d₂ ∈ (positiveTriangle g₂v).vertices := by
            rw [positiveTriangle_vertices, hg₂v]; exact Finset.mem_insert_self _ _
          have hm2 : v ∈ (positiveTriangle g₂v).vertices := by
            rw [positiveTriangle_vertices, hg₂v]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hpair := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle g₂v) (positiveTriangle_valid D.normalizedCover g₂v) d₂ v).mpr
            ⟨hvd₂.symm, hm1, hm2⟩
          rcases hpair with hf | hr
          · exact (h6_8 (directed_edge_unique D.normalizedCover fv g₂v (d₂, v) hd₂v_f' hf)).elim
          · exact hr
        exact (next_edge_of_face g₂v hg₂v_r2 hd₂w₂.1 hw₂v hvd₂_g2).2
    have hm_fu : fu ∈ S₆ := Finset.mem_insert_self _ _
    have hm_fv : fv ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm_g1u : g₁u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hm_g1v : g₁v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hm_g2u : g₂u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hm_g2v : g₂v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    exact quad_boundary_area_le S₆ hw₁u.symm hw₁v hw₂v.symm hw₂u huv hw₁₂
      hm_g1u hm_g1v hm_g2v hm_g2u
      (fun g hg hu hw => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
        · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
        · rfl
        · rw [hg₁v] at hu; simp [hud₁, huv, hw₁u.symm] at hu
        · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
        · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw)
      (fun g hg hw hv => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
        · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
        · rw [hg₁u] at hv; simp [hvd₁, huv.symm, hw₁v.symm] at hv
        · rfl
        · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
        · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw)
      (fun g hg hv hw => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
        · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
        · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
        · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
        · rw [hg₂u] at hv; simp [hvd₂, huv.symm, hw₂v.symm] at hv
        · rfl)
      (fun g hg hw hu => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
        · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
        · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
        · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
        · rfl
        · rw [hg₂v] at hu; simp [hud₂, huv, hw₂u.symm] at hu)
      (fun f hf a b hab ha hb => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inl ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact (hab rfl).elim
        · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inl ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact (hab rfl).elim
        · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim)
      ⟨fun h => ⟨hs1.1 h, hstep23.1 (hs1.1 h),
          (dir_share_edge hrot_g₂v hswp_g₂u h6_14.symm hw₂u hvd₂.symm hd₂w₂.1 hud₂.symm).1 (hstep23.1 (hs1.1 h))⟩,
       fun h => ⟨hs1.2 h, hstep23.2 (hs1.2 h),
          (dir_share_edge hrot_g₂v hswp_g₂u h6_14.symm hw₂u hvd₂.symm hd₂w₂.1 hud₂.symm).2 (hstep23.2 (hs1.2 h))⟩⟩
      (by rw [hg₁u]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [hg₁u]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have he1 := external_face_edge_bound D h₁ hw₁u.symm hh₁_u hh₁_w₁
  have he2 := external_face_edge_bound D h₂ hw₁v hh₂_w₁ hh₂_v
  have he3 := external_face_edge_bound D h₃ hw₂v.symm hh₃_v hh₃_w₂
  have he4 := external_face_edge_bound D h₄ hw₂u hh₄_w₂ hh₄_u
  let S₁₀ : Finset D.Face := insert h₁ (insert h₂ (insert h₃ (insert h₄ S₆)))
  have hS₆_card : S₆.card = 6 := by
    simp [S₆, huv_face, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, h6_13, h6_14]
  have hh₄_not : h₄ ∉ S₆ := hh₄_nS6
  have hh₃_not : h₃ ∉ insert h₄ S₆ := by simp [hh₃₄, hh₃_nS6]
  have hh₂_not : h₂ ∉ insert h₃ (insert h₄ S₆) := by simp [hh₂₃, hh₂₄, hh₂_nS6]
  have hh₁_not : h₁ ∉ insert h₂ (insert h₃ (insert h₄ S₆)) := by simp [hh₁₂, hh₁₃, hh₁₄, hh₁_nS6]
  have hS₁₀_card : S₁₀.card = 10 := by
    simp only [S₁₀, Finset.card_insert_of_notMem hh₁_not, Finset.card_insert_of_notMem hh₂_not,
      Finset.card_insert_of_notMem hh₃_not, Finset.card_insert_of_notMem hh₄_not, hS₆_card]
  have hS₁₀_sub : S₁₀ ⊆ innerFaces D := by
    intro f hf
    simp only [S₁₀, S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_inner_of_two_int f hw₁u.symm hh₁_u hh₁_w₁ hu_int hw₁_int
    · exact mem_inner_of_two_int f hw₁v hh₂_w₁ hh₂_v hw₁_int hv_int
    · exact mem_inner_of_two_int f hw₂v.symm hh₃_v hh₃_w₂ hv_int hw₂_int
    · exact mem_inner_of_two_int f hw₂u hh₄_w₂ hh₄_u hw₂_int hu_int
    · exact mem_innerFaces_of_deep D hd₁ f (by rw [hfu_val]; simp)
    · exact mem_innerFaces_of_deep D hd₁ f (by rw [hfv_val]; simp)
    · exact mem_innerFaces_of_deep D hd₁ g₁u (by rw [hg₁u]; simp)
    · exact mem_innerFaces_of_deep D hd₁ g₁v (by rw [hg₁v]; simp)
    · exact mem_innerFaces_of_deep D hd₂ g₂u (by rw [hg₂u]; simp)
    · exact mem_innerFaces_of_deep D hd₂ g₂v (by rw [hg₂v]; simp)
  have hS₁₀_area : (∑ f ∈ S₁₀, VoronoiStarArea.area f) =
      VoronoiStarArea.area h₁ + VoronoiStarArea.area h₂ +
        VoronoiStarArea.area h₃ + VoronoiStarArea.area h₄ +
        (∑ f ∈ S₆, VoronoiStarArea.area f) := by
    simp only [S₁₀, Finset.sum_insert hh₁_not, Finset.sum_insert hh₂_not,
      Finset.sum_insert hh₃_not, Finset.sum_insert hh₄_not]; ring
  have hS₆_H : ∀ f ∈ S₆, f ∈ b16HFaces D := fun f hf => by
    have hin : f ∈ innerFaces D := hS₁₀_sub (by simp [S₁₀, hf])
    refine Finset.mem_filter.mpr ⟨hin, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)⟩
    obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    have hnot : ∀ z ∈ DeepSites D, z ∈ f.val → False := fun z hz hzf =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, x, hxb,
        adjacent_of_face D f (fun h => (mem_interiorSites_iff D z).mp (DeepSites_subset_interior D hz) (h ▸ hxb)) hzf hxf⟩)
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot d₁ hd₁ (by rw [hfu_val]; simp)
    · exact hnot d₁ hd₁ (by rw [hfv_val]; simp)
    · exact hnot d₁ hd₁ (by rw [hg₁u]; simp)
    · exact hnot d₁ hd₁ (by rw [hg₁v]; simp)
    · exact hnot d₂ hd₂ (by rw [hg₂u]; simp)
    · exact hnot d₂ hd₂ (by rw [hg₂v]; simp)
  have hb_h1 := b16OuterFaceLoss_edge_ge D h₁ hw₁u.symm hh₁_u hh₁_w₁ hu_int hw₁_int
  have hb_h2 := b16OuterFaceLoss_edge_ge D h₂ hw₁v hh₂_w₁ hh₂_v hw₁_int hv_int
  have hb_h3 := b16OuterFaceLoss_edge_ge D h₃ hw₂v.symm hh₃_v hh₃_w₂ hv_int hw₂_int
  have hb_h4 := b16OuterFaceLoss_edge_ge D h₄ hw₂u hh₄_w₂ hh₄_u hw₂_int hu_int
  have hS₆_loss : (∑ f ∈ S₆, b16OuterFaceLoss D f) = 6 * A0 * D.rho ^ 2 - ∑ f ∈ S₆, VoronoiStarArea.area f := by
    have heq : ∑ f ∈ S₆, b16OuterFaceLoss D f = ∑ f ∈ S₆, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) :=
      Finset.sum_congr rfl fun f hf => by unfold b16OuterFaceLoss; rw [ite_eq_left (hS₆_H f hf)]
    rw [heq, Finset.sum_sub_distrib, Finset.sum_const, hS₆_card, nsmul_eq_mul]; push_cast; ring
  have hS₁₀_loss : (∑ f ∈ S₁₀, b16OuterFaceLoss D f) =
      b16OuterFaceLoss D h₁ + b16OuterFaceLoss D h₂ + b16OuterFaceLoss D h₃ +
      b16OuterFaceLoss D h₄ + ∑ f ∈ S₆, b16OuterFaceLoss D f := by
    simp only [S₁₀, Finset.sum_insert hh₁_not, Finset.sum_insert hh₂_not,
      Finset.sum_insert hh₃_not, Finset.sum_insert hh₄_not]; ring
  have hS₁₀_def : (10 * A0 - 4 * C1) * D.rho ^ 2 ≤ ∑ f ∈ S₁₀, b16OuterFaceLoss D f := by
    rw [hS₁₀_loss, hS₆_loss]; linarith
  exact hS₁₀_def.trans (Finset.sum_le_sum_of_subset_of_nonneg hS₁₀_sub
    fun f hf _ => b16OuterFaceLoss_nonneg D hf)

/-- Helper: `L` edge pair injectivity on a `Deg4Patch`. -/
private theorem deg4_link_inj {D : RadialStrictVoronoiCover 30 radius} {z : Fin D.m}
    (p : Deg4Patch D z) :
    Function.Injective (fun i : Fin 4 => ({p.v i, p.v (finRotate 4 i)} : Finset (Fin D.m))) := by
  intro i j hij
  dsimp only at hij
  have hmem' (k : Fin 4) (hk : p.v k ∈ ({p.v j, p.v (finRotate 4 j)} : Finset (Fin D.m))) :
      k = j ∨ k = finRotate 4 j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hk.imp (fun h => p.v_nodup h) (fun h => p.v_nodup h)
  have h1 := hmem' i (by rw [← hij]; simp)
  have h2 := hmem' (finRotate 4 i) (by rw [← hij]; simp)
  fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢

/-- Helper: for two non-adjacent degree-4 deep sites `z₁, z₂` with patches `p₁, p₂`,
`s:= #{i: Fin 4 | ∃ j: Fin 4, L₁ i = L₂ j} ≤ 2` (by `closed_face_set_false` on `S₄₁ ∪ S₄₂`). -/
private theorem deg4_nonadj_shared_links_le_two (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hneq : z₁ ≠ z₂) (hna : ¬ VoronoiAdjacent D.center z₁ z₂)
    (p₁ : Deg4Patch D z₁) (p₂ : Deg4Patch D z₂) :
    (Finset.univ.filter fun i : Fin 4 =>
      ∃ j : Fin 4, ({p₁.v i, p₁.v (finRotate 4 i)} : Finset (Fin D.m)) =
        {p₂.v j, p₂.v (finRotate 4 j)}).card ≤ 2 := by
  let L₁ (i : Fin 4) : Finset (Fin D.m) := {p₁.v i, p₁.v (finRotate 4 i)}
  let L₂ (j : Fin 4) : Finset (Fin D.m) := {p₂.v j, p₂.v (finRotate 4 j)}
  let sh₁ := Finset.univ.filter fun i : Fin 4 => ∃ j : Fin 4, L₁ i = L₂ j
  by_contra hgt
  have hge3 : 3 ≤ sh₁.card := Nat.lt_of_not_ge hgt
  -- If ≥ 3 edges of `L₁` are in `L₂`, then ALL 4 edges of `L₁` are in `L₂` (and vice versa).
  have hmiss : ∀ i₀ : Fin 4, (∀ i : Fin 4, i ≠ i₀ → ∃ j : Fin 4, L₁ i = L₂ j) →
      ∃ j₀ : Fin 4, L₁ i₀ = L₂ j₀ := by
    intro i₀ h3
    obtain ⟨j1, hj1⟩ := h3 (finRotate 4 i₀) (by fin_cases i₀ <;> decide)
    obtain ⟨j2, hj2⟩ := h3 (finRotate 4 (finRotate 4 i₀)) (by fin_cases i₀ <;> decide)
    obtain ⟨j3, hj3⟩ := h3 (finRotate 4 (finRotate 4 (finRotate 4 i₀))) (by fin_cases i₀ <;> decide)
    -- The three edges `L₂ j1, L₂ j2, L₂ j3` are distinct, so the unique remaining `j₀: Fin 4`
    -- has `L₂ j₀` equal to the unique edge joining the two degree-1 endpoints of the path.
    have hL1_inj := deg4_link_inj p₁
    have hL2_inj := deg4_link_inj p₂
    have hj12 : j1 ≠ j2 := fun h => by
      have : finRotate 4 i₀ = finRotate 4 (finRotate 4 i₀) := hL1_inj (hj1.trans (h ▸ hj2.symm))
      fin_cases i₀ <;> simp at this
    have hj23 : j2 ≠ j3 := fun h => by
      have : finRotate 4 (finRotate 4 i₀) = finRotate 4 (finRotate 4 (finRotate 4 i₀)) :=
        hL1_inj (hj2.trans (h ▸ hj3.symm))
      fin_cases i₀ <;> simp at this
    have hj13 : j1 ≠ j3 := fun h => by
      have : finRotate 4 i₀ = finRotate 4 (finRotate 4 (finRotate 4 i₀)) :=
        hL1_inj (hj1.trans (h ▸ hj3.symm))
      fin_cases i₀ <;> simp at this
    have hsum_rem : ∃ j₀ : Fin 4, j₀ ≠ j1 ∧ j₀ ≠ j2 ∧ j₀ ≠ j3 := by
      have hsub : ({j1, j2, j3} : Finset (Fin 4)).card = 3 := by simp [hj12, hj13, hj23]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {j1, j2, j3}) (t := Finset.univ) (by rw [hsub]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₀
      exact ⟨j₀, hj₀.1, hj₀.2.1, hj₀.2.2⟩
    obtain ⟨j₀, h01, h02, h03⟩ := hsum_rem
    -- Count how many of `{j1, j2, j3}` contain each vertex of `L₂ j₀` vs each vertex of `L₁ i₀`:
    -- A vertex `x` lies in `L₂ j₀` iff `x` belongs to `L₂ j1 ∪ L₂ j2 ∪ L₂ j3` and lies in exactly 1 of them.
    -- Wait: in `Fin 4`, every vertex `p₁.v k` is mapped to a unique `φ k: Fin 4` with `p₂.v (φ k) = p₁.v k`.
    have hmem_v (k : Fin 4) : ∃ r : Fin 4, p₂.v r = p₁.v k := by
      have hex_e : ∃ j : Fin 4, p₁.v k ∈ L₂ j := by
        by_cases hA : k = finRotate 4 i₀
        · exact ⟨j1, by rw [hA, ← hj1]; simp [L₁]⟩
        · by_cases hB : k = finRotate 4 (finRotate 4 i₀)
          · exact ⟨j2, by rw [hB, ← hj2]; simp [L₁]⟩
          · by_cases hC : k = finRotate 4 (finRotate 4 (finRotate 4 i₀))
            · exact ⟨j3, by rw [hC, ← hj3]; simp [L₁]⟩
            · have hk0 : k = i₀ := by fin_cases i₀ <;> fin_cases k <;> simp at hA hB hC ⊢
              exact ⟨j3, by rw [hk0, ← hj3]; simp [L₁]; right; congr 1; fin_cases i₀ <;> decide⟩
      obtain ⟨j, hj⟩ := hex_e
      simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h; exact ⟨j, h.symm⟩; exact ⟨finRotate 4 j, h.symm⟩
    choose φ hφ using hmem_v
    have hφ_inj : Function.Injective φ := fun a b h => p₁.v_nodup (by rw [← hφ a, ← hφ b, h])
    have he_iff (j : Fin 4) (i : Fin 4) :
        L₁ i = L₂ j ↔ ({φ i, φ (finRotate 4 i)} : Finset (Fin 4)) = {j, finRotate 4 j} := by
      constructor
      · intro heq; ext r
        have := Finset.ext_iff.mp heq (p₂.v r)
        simp only [L₁, L₂, Finset.mem_insert, Finset.mem_singleton, ← hφ] at this ⊢
        constructor
        · rintro (rfl | rfl)
          · have : p₂.v (φ i) = p₂.v j ∨ p₂.v (φ i) = p₂.v (finRotate 4 j) := this.mp (Or.inl rfl)
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
          · have : p₂.v (φ (finRotate 4 i)) = p₂.v j ∨
                p₂.v (φ (finRotate 4 i)) = p₂.v (finRotate 4 j) := this.mp (Or.inr rfl)
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
        · rintro (hr1 | hr2)
          · have : p₂.v r = p₂.v (φ i) ∨ p₂.v r = p₂.v (φ (finRotate 4 i)) := this.mpr (Or.inl (by rw [hr1]))
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
          · have : p₂.v r = p₂.v (φ i) ∨ p₂.v r = p₂.v (φ (finRotate 4 i)) := this.mpr (Or.inr (by rw [hr2]))
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
      · intro heq; ext x
        simp only [L₁, L₂, Finset.mem_insert, Finset.mem_singleton, ← hφ]
        constructor
        · rintro (rfl | rfl)
          · have : φ i = j ∨ φ i = finRotate 4 j := by
              simpa using (Finset.ext_iff.mp heq (φ i)).mp (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
          · have : φ (finRotate 4 i) = j ∨ φ (finRotate 4 i) = finRotate 4 j := by
              simpa using (Finset.ext_iff.mp heq (φ (finRotate 4 i))).mp (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
        · rintro (rfl | rfl)
          · have : j = φ i ∨ j = φ (finRotate 4 i) := by
              simpa using (Finset.ext_iff.mp heq j).mpr (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
          · have : finRotate 4 j = φ i ∨ finRotate 4 j = φ (finRotate 4 i) := by
              simpa using (Finset.ext_iff.mp heq (finRotate 4 j)).mpr (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
    have h1 := (he_iff j1 (finRotate 4 i₀)).mp hj1
    have h2 := (he_iff j2 (finRotate 4 (finRotate 4 i₀))).mp hj2
    have h3' := (he_iff j3 (finRotate 4 (finRotate 4 (finRotate 4 i₀)))).mp hj3
    refine ⟨j₀, (he_iff j₀ i₀).mpr ?_⟩
    -- Pure `Fin 4` fact: an injective `φ: Fin 4 → Fin 4` mapping 3 edges of `C₄` to 3 edges of `C₄` maps the 4th to the 4th.
    have hfin4 : ∀ (i0 j0 j1' j2' j3' : Fin 4) (f : Fin 4 → Fin 4),
        Function.Injective f →
        j0 ≠ j1' → j0 ≠ j2' → j0 ≠ j3' →
        ({f (finRotate 4 i0), f (finRotate 4 (finRotate 4 i0))} : Finset (Fin 4)) = {j1', finRotate 4 j1'} →
        ({f (finRotate 4 (finRotate 4 i0)), f (finRotate 4 (finRotate 4 (finRotate 4 i0)))} : Finset (Fin 4)) = {j2', finRotate 4 j2'} →
        ({f (finRotate 4 (finRotate 4 (finRotate 4 i0))), f i0} : Finset (Fin 4)) = {j3', finRotate 4 j3'} →
        ({f i0, f (finRotate 4 i0)} : Finset (Fin 4)) = {j0, finRotate 4 j0} := by
      intro i0 j0 j1' j2' j3' f hf a1 a2 a3 e1 e2 e3
      -- Distinctness of `j1', j2', j3'` follows from injectivity of `f` on `C₄`.
      have hpair_ne : ∀ u v : Fin 4, u ≠ v → ∀ p q : Fin 4,
          ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {p, finRotate 4 p} →
          ({f v, f (finRotate 4 v)} : Finset (Fin 4)) = {q, finRotate 4 q} → p ≠ q := by
        intro u v huv p q hp hq hpq
        subst hpq
        have heq_s : ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {f v, f (finRotate 4 v)} :=
          hp.trans hq.symm
        have hmu : f u ∈ ({f v, f (finRotate 4 v)} : Finset (Fin 4)) := by rw [← heq_s]; simp
        have hmr : f (finRotate 4 u) ∈ ({f v, f (finRotate 4 v)} : Finset (Fin 4)) := by rw [← heq_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff] at hmu hmr
        have hfin : ∀ a b : Fin 4, a ≠ b →
            (a = b ∨ a = finRotate 4 b) → (finRotate 4 a = b ∨ finRotate 4 a = finRotate 4 b) → False := by
          decide
        exact hfin u v huv hmu hmr
      have hr4 : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))) = i0 := by fin_cases i0 <;> decide
      have e3' : ({f (finRotate 4 (finRotate 4 (finRotate 4 i0))),
                   f (finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))))} : Finset (Fin 4)) =
          {j3', finRotate 4 j3'} := by rwa [hr4]
      have h12 : j1' ≠ j2' := hpair_ne (finRotate 4 i0) (finRotate 4 (finRotate 4 i0))
        (by fin_cases i0 <;> decide) j1' j2' e1 e2
      have h23 : j2' ≠ j3' := hpair_ne (finRotate 4 (finRotate 4 i0)) (finRotate 4 (finRotate 4 (finRotate 4 i0)))
        (by fin_cases i0 <;> decide) j2' j3' e2 e3'
      have h13 : j1' ≠ j3' := hpair_ne (finRotate 4 i0) (finRotate 4 (finRotate 4 (finRotate 4 i0)))
        (by fin_cases i0 <;> decide) j1' j3' e1 e3'
      -- In `C₄`, the 4th edge consists precisely of the vertices appearing in 1 of the other 3 edges.
      let inE (x p : Fin 4) : Nat := if x == p || x == finRotate 4 p then 1 else 0
      have hok : ∀ a b c d e : Fin 4,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (e == a || e == finRotate 4 a) = (inE e b + inE e c + inE e d == 1) := by
        intro a b c d e h1 h2 h3 h4 h5 h6
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim
                | exact (h4 rfl).elim | exact (h5 rfl).elim | exact (h6 rfl).elim
                | (fin_cases e <;> rfl)
      have hcntL : ∀ k : Fin 4,
          (f k ∈ ({f i0, f (finRotate 4 i0)} : Finset (Fin 4))) ↔
          (inE (f k) j1' + inE (f k) j2' + inE (f k) j3' == 1) = true := by
        intro k
        have hmem_eq : ∀ u q : Fin 4,
            ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {q, finRotate 4 q} →
            inE (f k) q = (if k == u || k == finRotate 4 u then 1 else 0) := by
          intro u q hq
          have hm : (f k ∈ ({q, finRotate 4 q} : Finset (Fin 4))) ↔
              (f k ∈ ({f u, f (finRotate 4 u)} : Finset (Fin 4))) := by rw [hq]
          have hm' : (f k = q ∨ f k = finRotate 4 q) ↔ (k = u ∨ k = finRotate 4 u) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff] at hm; exact hm
          dsimp only [inE]
          have hbe : (f k == q || f k == finRotate 4 q) = true ↔ (k == u || k == finRotate 4 u) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hm'
          by_cases hb : (k == u || k == finRotate 4 u) = true
          · rw [ite_eq_left (hbe.mpr hb), ite_eq_left hb]
          · rw [ite_eq_right (mt hbe.mp hb), ite_eq_right hb]
        rw [hmem_eq _ _ e1, hmem_eq _ _ e2, hmem_eq _ _ e3']
        simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff]
        have hl : ∀ p q : Fin 4,
            (q = p ∨ q = finRotate 4 p) ↔
            ((if (q == finRotate 4 p || q == finRotate 4 (finRotate 4 p)) = true then 1 else 0) +
             (if (q == finRotate 4 (finRotate 4 p) || q == finRotate 4 (finRotate 4 (finRotate 4 p))) = true then 1 else 0) +
             (if (q == finRotate 4 (finRotate 4 (finRotate 4 p)) || q == p) = true then 1 else 0) == 1) = true := by
          intro p q; fin_cases p <;> fin_cases q <;> decide
        have hl' := hl i0 k
        have hbool : ∀ a b : Bool, (a || b) = true ↔ a = true ∨ b = true := fun a b => by
          cases a <;> cases b <;> decide
        exact hl'.trans (by
          have hr4' : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))) = i0 := by
            fin_cases i0 <;> decide
          simp only [hbool, beq_iff_eq, hr4'])
      ext x
      have hsurj : ∀ y : Fin 4, ∃ k : Fin 4, f k = y := Finite.injective_iff_surjective.mp hf
      obtain ⟨k, rfl⟩ := hsurj x
      rw [hcntL k, ← hok j0 j1' j2' j3' (f k) a1 a2 a3 h12 h13 h23]
      simp [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    have hr4 : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i₀))) = i₀ := by fin_cases i₀ <;> decide
    exact hfin4 i₀ j₀ j1 j2 j3 φ hφ_inj h01 h02 h03 h1 h2 (by rwa [hr4] at h3')
  have hall₁ : ∀ i : Fin 4, ∃ j : Fin 4, L₁ i = L₂ j := fun i => by
    by_cases hi : i ∈ sh₁
    · exact (Finset.mem_filter.mp hi).2
    · exact hmiss i fun i' hi' => by
        by_contra hni'
        have hsub : sh₁ ⊆ Finset.univ \ {i, i'} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => hi (h ▸ hx), fun h => hni' ?_⟩
            have hxm : ∃ j : Fin 4, L₁ x = L₂ j := (Finset.mem_filter.mp hx).2
            rwa [h] at hxm⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hi'.symm] at hc
        simp at hc; omega
  have hall₂ : ∀ j : Fin 4, ∃ i : Fin 4, L₂ j = L₁ i := by
    let fMap : Fin 4 → Fin 4 := fun i => (hall₁ i).choose
    have hfSpec (i : Fin 4) : L₁ i = L₂ (fMap i) := (hall₁ i).choose_spec
    have hinj : Function.Injective fMap := fun a b h =>
      deg4_link_inj p₁ ((hfSpec a).trans (by rw [h, ← hfSpec b]))
    intro j
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj j
    exact ⟨i, by rw [← hi, ← hfSpec i]⟩
  -- Now `S₈:= image p₁.finF ∪ image p₂.finF` is closed → contradiction.
  let S₈ : Finset D.Face := (Finset.univ.image p₁.finF) ∪ (Finset.univ.image p₂.finF)
  have hne_12 (i j : Fin 4) : p₁.finF i ≠ p₂.finF j := fun h => by
    have hz1 : z₁ ∈ (p₂.finF j).val := by rw [← h, p₁.finF_val i]; simp
    rw [p₂.finF_val j] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
    rcases hz1 with h1 | h1 | h1
    · exact hneq h1
    · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
    · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
  have hspoke (z : Fin D.m) (p : Deg4Patch D z) (hsub : Finset.univ.image p.finF ⊆ S₈)
      (i : Fin 4) (k : Fin 4) (hk : k = i ∨ k = finRotate 4 i) :
      ∃ g ∈ S₈, g ≠ p.finF i ∧ z ∈ g.val ∧ p.v k ∈ g.val := by
    rcases hk with hk | hk
    · subst k
      refine ⟨p.finF (finRotate 4 (finRotate 4 (finRotate 4 i))),
        hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun h => ?_, by rw [p.finF_val]; simp,
        by rw [p.finF_val]; simp; right; right; congr 1; fin_cases i <;> decide⟩
      have := p.finF_inj h; fin_cases i <;> simp at this
    · subst k
      refine ⟨p.finF (finRotate 4 i), hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun h => ?_, by rw [p.finF_val]; simp, by rw [p.finF_val]; simp⟩
      have := p.finF_inj h; fin_cases i <;> simp at this
  refine closed_face_set_false S₈ (p₁.finF 0)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ?_
  have hmem_tri (z : Fin D.m) (p : Deg4Patch D z) (i : Fin 4) :
      z ∈ (p.finF i).val ∧ p.v i ∈ (p.finF i).val ∧ p.v (finRotate 4 i) ∈ (p.finF i).val := by
    rw [p.finF_val i]
    exact ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hside (z : Fin D.m) (p : Deg4Patch D z) (hsub : Finset.univ.image p.finF ⊆ S₈)
      (hlink : ∀ (i : Fin 4) (x y : Fin D.m),
        (x = p.v i ∨ x = p.v (finRotate 4 i)) → (y = p.v i ∨ y = p.v (finRotate 4 i)) →
        ∃ g ∈ S₈, g ≠ p.finF i ∧ x ∈ g.val ∧ y ∈ g.val)
      (i : Fin 4) (a b : Fin D.m) (hab : a ≠ b) (ha : a ∈ (p.finF i).val) (hb : b ∈ (p.finF i).val) :
      ∃ g ∈ S₈, g ≠ p.finF i ∧ a ∈ g.val ∧ b ∈ g.val := by
    rw [p.finF_val i] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
    · exact (hab rfl).elim
    · exact hspoke z p hsub i i (Or.inl rfl)
    · exact hspoke z p hsub i (finRotate 4 i) (Or.inr rfl)
    · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hspoke z p hsub i i (Or.inl rfl)
      exact ⟨g, hg1, hg2, hg4, hg3⟩
    · exact (hab rfl).elim
    · exact hlink i _ _ (Or.inl rfl) (Or.inr rfl)
    · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hspoke z p hsub i (finRotate 4 i) (Or.inr rfl)
      exact ⟨g, hg1, hg2, hg4, hg3⟩
    · exact hlink i _ _ (Or.inr rfl) (Or.inl rfl)
    · exact (hab rfl).elim
  intro f hf a b hab ha hb
  rcases Finset.mem_union.mp hf with h1 | h2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    refine hside z₁ p₁ Finset.subset_union_left (fun i' x y hx hy => ?_) i a b hab ha hb
    obtain ⟨j, hj⟩ := hall₁ i'
    have hx' : x ∈ L₂ j := hj ▸ by
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy' : y ∈ L₂ j := hj ▸ by
      rcases hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨p₂.finF j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (hne_12 i' j).symm,
      by rw [p₂.finF_val j]; exact Finset.mem_insert_of_mem hx',
      by rw [p₂.finF_val j]; exact Finset.mem_insert_of_mem hy'⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
    refine hside z₂ p₂ Finset.subset_union_right (fun j' x y hx hy => ?_) j a b hab ha hb
    obtain ⟨i, hi⟩ := hall₂ j'
    have hx' : x ∈ L₁ i := hi ▸ by
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy' : y ∈ L₁ i := hi ▸ by
      rcases hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨p₁.finF i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hne_12 i j',
      by rw [p₁.finF_val i]; exact Finset.mem_insert_of_mem hx',
      by rw [p₁.finF_val i]; exact Finset.mem_insert_of_mem hy'⟩

/-- For a non-adjacent pair `(z₁, z₂)` of degree-4 deep sites, if two adjacent edges of `L₁`
are shared with `L₂`, then the middle vertex `p₁.v (finRotate 4 i)` is a `deg = 4` deep site
adjacent to `z₁`. -/
private theorem deg4_nonadj_shared_adj_gives_deep4 (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hneq : z₁ ≠ z₂) (hna : ¬ VoronoiAdjacent D.center z₁ z₂)
    (p₁ : Deg4Patch D z₁) (p₂ : Deg4Patch D z₂)
    {i j1 j2 : Fin 4}
    (h1' : ({p₁.v i, p₁.v (finRotate 4 i)} : Finset (Fin D.m)) = {p₂.v j1, p₂.v (finRotate 4 j1)})
    (h2' : ({p₁.v (finRotate 4 i), p₁.v (finRotate 4 (finRotate 4 i))} : Finset (Fin D.m)) =
      {p₂.v j2, p₂.v (finRotate 4 j2)}) :
    let w := p₁.v (finRotate 4 i)
    w ∈ DeepSites D ∧ VoronoiAdjacent D.center z₁ w ∧ siteDegree D w = 4 := by
  intro w
  let a := p₁.v i
  let c := p₁.v (finRotate 4 (finRotate 4 i))
  have hw_in_1 : w ∈ ({p₂.v j1, p₂.v (finRotate 4 j1)} : Finset _) := by rw [← h1']; simp [w]
  have hw_in_2 : w ∈ ({p₂.v j2, p₂.v (finRotate 4 j2)} : Finset _) := by rw [← h2']; simp [w]
  have ha_in_1 : a ∈ ({p₂.v j1, p₂.v (finRotate 4 j1)} : Finset _) := by rw [← h1']; simp [a]
  have hc_in_2 : c ∈ ({p₂.v j2, p₂.v (finRotate 4 j2)} : Finset _) := by rw [← h2']; simp [c]
  have ha_ne_c : a ≠ c := fun h => by have := p₁.v_nodup h; fin_cases i <;> simp at this
  have ha_ne_w : a ≠ w := fun h => by have := p₁.v_nodup h; fin_cases i <;> simp at this
  have hw_ne_c : w ≠ c := fun h => by have := p₁.v_nodup h; fin_cases i <;> simp at this
  have hw_ne_z1 : w ≠ z₁ := p₁.v_ne_z _
  let S4 : Finset D.Face := {p₁.finF i, p₁.finF (finRotate 4 i), p₂.finF j1, p₂.finF j2}
  have h12 : p₁.finF i ≠ p₁.finF (finRotate 4 i) := fun h => by have := p₁.finF_inj h; fin_cases i <;> simp at this
  have hne_cross : ∀ i' j' : Fin 4, p₁.finF i' ≠ p₂.finF j' := fun i' j' h => by
    have hz : z₁ ∈ (p₂.finF j').val := by rw [← h, p₁.finF_val i']; simp
    rw [p₂.finF_val j'] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h' | h' | h'
    · exact hneq h'
    · exact hna (adjacent_of_face D (p₂.finF j') hneq (by rw [p₂.finF_val]; simp [h']) (by rw [p₂.finF_val]; simp))
    · exact hna (adjacent_of_face D (p₂.finF j') hneq (by rw [p₂.finF_val]; simp [h']) (by rw [p₂.finF_val]; simp))
  have h13 := hne_cross i j1
  have h14 := hne_cross i j2
  have h23 := hne_cross (finRotate 4 i) j1
  have h24 := hne_cross (finRotate 4 i) j2
  have h34 : p₂.finF j1 ≠ p₂.finF j2 := fun h => by
    have hj := p₂.finF_inj h; subst hj
    have : a ∈ ({w, c} : Finset _) := by rw [h2', ← h1']; simp [a]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim ha_ne_w ha_ne_c
  have hS4_card : S4.card = 4 := by
    dsimp only [S4]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h34),
        Finset.card_singleton]
  have hw_int : w ∈ D.interiorSites := p₁.v_int _
  have hw_nb : w ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D w).mp hw_int
  have hadj_z1w : VoronoiAdjacent D.center z₁ w :=
    adjacent_of_face D (p₁.finF i) hw_ne_z1.symm (by rw [p₁.finF_val]; simp) (by rw [p₁.finF_val]; simp [w])
  let k := siteDegree D w
  have hk4 : 4 ≤ k := interior_degree_ge_four D hw_int
  obtain ⟨nbr, F, hcyc⟩ := VoronoiFullStar.exists_cycle D.normalizedCover hw_nb (k := k) rfl
  have hF_verts (t : Fin k) : (F t).val.val = {w, (nbr t).val, (nbr (finRotate k t)).val} := by
    rw [(hcyc t).2, (VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr t)).complete_faces, (hcyc t).1]
  have hother_in : ∀ f ∈ S4, ∀ x ∈ f.val, x ≠ w →
      ∃ g ∈ S4, g ≠ f ∧ w ∈ g.val ∧ x ∈ g.val := fun f hf x hxf hxw => by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [p₁.finF_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
      rcases hxf with rfl | rfl | rfl
      · exact ⟨p₁.finF (finRotate 4 i), by simp [S4], h12.symm, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp⟩
      · exact ⟨p₂.finF j1, by simp [S4], h13.symm, by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem hw_in_1,
          by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem ha_in_1⟩
      · exact (hxw rfl).elim
    · rw [p₁.finF_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
      rcases hxf with rfl | rfl | rfl
      · exact ⟨p₁.finF i, by simp [S4], h12, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp⟩
      · exact (hxw rfl).elim
      · exact ⟨p₂.finF j2, by simp [S4], h24.symm, by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem hw_in_2,
          by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem hc_in_2⟩
    · rw [p₂.finF_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
      rcases hxf with rfl | hxf' | hxf'
      · exact ⟨p₂.finF j2, by simp [S4], h34.symm, by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem hw_in_2,
          by rw [p₂.finF_val]; simp⟩
      · have hx_aw : x ∈ ({a, w} : Finset _) := by rw [h1']; simp [hxf']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_aw
        rcases hx_aw with rfl | rfl
        · exact ⟨p₁.finF i, by simp [S4], h13, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp [a]⟩
        · exact (hxw rfl).elim
      · have hx_aw : x ∈ ({a, w} : Finset _) := by rw [h1']; simp [hxf']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_aw
        rcases hx_aw with rfl | rfl
        · exact ⟨p₁.finF i, by simp [S4], h13, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp [a]⟩
        · exact (hxw rfl).elim
    · rw [p₂.finF_val] at hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
      rcases hxf with rfl | hxf' | hxf'
      · exact ⟨p₂.finF j1, by simp [S4], h34, by rw [p₂.finF_val]; exact Finset.mem_insert_of_mem hw_in_1,
          by rw [p₂.finF_val]; simp⟩
      · have hx_wc : x ∈ ({w, c} : Finset _) := by rw [h2']; simp [hxf']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_wc
        rcases hx_wc with rfl | rfl
        · exact (hxw rfl).elim
        · exact ⟨p₁.finF (finRotate 4 i), by simp [S4], h24, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp [c]⟩
      · have hx_wc : x ∈ ({w, c} : Finset _) := by rw [h2']; simp [hxf']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_wc
        rcases hx_wc with rfl | rfl
        · exact (hxw rfl).elim
        · exact ⟨p₁.finF (finRotate 4 i), by simp [S4], h24, by rw [p₁.finF_val]; simp [w], by rw [p₁.finF_val]; simp [c]⟩
  have hstep_S4 : ∀ t : Fin k, (F t).val ∈ S4 → (F (finRotate k t)).val ∈ S4 := fun t ht => by
    have hmem_t : (nbr (finRotate k t)).val ∈ (F t).val.val := by rw [hF_verts t]; simp
    have hxw : (nbr (finRotate k t)).val ≠ w := (nbr (finRotate k t)).property.1.symm
    obtain ⟨g, hgS4, hgne, hgw, hgx⟩ := hother_in _ ht _ hmem_t hxw
    have hne_ft : (F (finRotate k t)).val ≠ (F t).val := fun h => by
      have hv := congrArg Fin.val (F.injective (Subtype.ext h))
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      have ht' := t.isLt
      by_cases hlt : t.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show (t.val + 1) % k = 0 by rw [show t.val + 1 = k by omega, Nat.mod_self]] at hv; omega
    have hcard2 := VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover hw_nb (nbr (finRotate k t)).property
    have hsub3 : ({(F t).val, (F (finRotate k t)).val} : Finset D.Face) ⊆
        Finset.univ.filter fun f : D.Face => w ∈ f.val ∧ (nbr (finRotate k t)).val ∈ f.val := fun f hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hF_verts t]; simp, by rw [hF_verts t]; simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hF_verts]; simp, by rw [hF_verts]; simp⟩
    have heq2 := Finset.eq_of_subset_of_card_le hsub3 (by rw [Finset.card_pair hne_ft.symm, hcard2])
    have hg_in : g ∈ ({(F t).val, (F (finRotate k t)).val} : Finset D.Face) :=
      heq2.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw, hgx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg_in
    exact hg_in.resolve_left hgne ▸ hgS4
  have hinjF : Function.Injective (fun t : Fin k => (F t).val) := fun _ _ h => F.injective (Subtype.ext h)
  have hsurjF : Finset.univ.image (fun t : Fin k => (F t).val) = Finset.univ.filter (fun f : D.Face => w ∈ f.val) :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F t).property⟩)
      (by rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_fin]
          have h1 := VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover hw_nb
          have h2 : (Finset.univ.filter fun f : D.Face => w ∈ f.val).card = Fintype.card (IncidentFace D.center w) := by
            rw [← Fintype.card_coe]; exact Fintype.card_congr {
              toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
              invFun := fun y => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [h2, h1]; rfl)
  have ht0_mem : p₁.finF i ∈ Finset.univ.image (fun t : Fin k => (F t).val) := by
    rw [hsurjF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p₁.finF_val i]; simp [w]⟩
  obtain ⟨t0, _, ht0⟩ := Finset.mem_image.mp ht0_mem
  have hall_S4 : ∀ t : Fin k, (F t).val ∈ S4 := fun t => by
    have hrot_val : ∀ m (x : Fin k), ((finRotate k)^[m] x).val = (x.val + m) % k := fun m => by
      induction m with
      | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
      | succ m ihm => intro x; rw [Function.iterate_succ_apply',
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ihm,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hiter : ∀ m : ℕ, (F ((finRotate k)^[m] t0)).val ∈ S4 := fun m => by
      induction m with
      | zero => simpa [ht0] using (by simp [S4] : p₁.finF i ∈ S4)
      | succ m ih => rw [Function.iterate_succ_apply']; exact hstep_S4 _ ih
    have heq_t : (finRotate k)^[(t.val + k - t0.val) % k] t0 = t := Fin.ext (by
      rw [hrot_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show t0.val + (t.val + k - t0.val) = t.val + k by have := t0.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt])
    exact heq_t ▸ hiter _
  have hdeg4 : k = 4 := by
    have hc := Finset.card_le_card (fun f hf => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf; exact hall_S4 t :
      Finset.univ.image (fun t : Fin k => (F t).val) ⊆ S4)
    rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_fin, hS4_card] at hc
    omega
  have hw_deep : w ∈ DeepSites D := by
    refine Finset.mem_sdiff.mpr ⟨hw_int, fun hsh => ?_⟩
    obtain ⟨b, hbB, hwb⟩ := (Finset.mem_filter.mp hsh).2
    have hpair := VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover hw_nb hwb
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by rw [hpair]; decide : 0 < (Finset.univ.filter fun g : D.Face => w ∈ g.val ∧ b ∈ g.val).card)
    have ⟨hfw, hfb⟩ := (Finset.mem_filter.mp hf).2
    have hfim : f ∈ S4 := by
      have hfm : f ∈ Finset.univ.image (fun t : Fin k => (F t).val) := by
        rw [hsurjF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hfm
      exact ht ▸ hall_S4 t
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hfim
    have hnot_b : ∀ x ∈ D.interiorSites, x ≠ b := fun x hx hxb => (mem_interiorSites_iff D x).mp hx (hxb ▸ hbB)
    rcases hfim with rfl | rfl | rfl | rfl
    · rw [p₁.finF_val] at hfb; simp only [Finset.mem_insert, Finset.mem_singleton] at hfb
      rcases hfb with rfl | rfl | rfl
      exacts [hnot_b _ (DeepSites_subset_interior D hz₁) rfl, hnot_b _ (p₁.v_int _) rfl, hnot_b _ (p₁.v_int _) rfl]
    · rw [p₁.finF_val] at hfb; simp only [Finset.mem_insert, Finset.mem_singleton] at hfb
      rcases hfb with rfl | rfl | rfl
      exacts [hnot_b _ (DeepSites_subset_interior D hz₁) rfl, hnot_b _ (p₁.v_int _) rfl, hnot_b _ (p₁.v_int _) rfl]
    · rw [p₂.finF_val] at hfb; simp only [Finset.mem_insert, Finset.mem_singleton] at hfb
      rcases hfb with rfl | rfl | rfl
      exacts [hnot_b _ (DeepSites_subset_interior D hz₂) rfl, hnot_b _ (p₂.v_int _) rfl, hnot_b _ (p₂.v_int _) rfl]
    · rw [p₂.finF_val] at hfb; simp only [Finset.mem_insert, Finset.mem_singleton] at hfb
      rcases hfb with rfl | rfl | rfl
      exacts [hnot_b _ (DeepSites_subset_interior D hz₂) rfl, hnot_b _ (p₂.v_int _) rfl, hnot_b _ (p₂.v_int _) rfl]
  exact ⟨hw_deep, hadj_z1w, hdeg4⟩

private theorem b16_deep_not_adj_boundary (D : RadialStrictVoronoiCover 30 radius)
    {z x : Fin D.m} (hz : z ∈ DeepSites D) (hx : x ∈ BoundarySites D)
    (ha : VoronoiAdjacent D.center z x) : False :=
  (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, x, hx, ha⟩)

private theorem b16_two_deg4_loss_ge (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hneq : z₁ ≠ z₂) (hd₁ : siteDegree D z₁ = 4) (hd₂ : siteDegree D z₂ = 4) :
    (14 * A0 - 6 * C1 - 2) * D.rho ^ 2 ≤ b16TotalLoss D := by
  have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
  have hadj_beats : (14 * A0 - 6 * C1 - 2) * D.rho ^ 2 ≤ (10 * A0 - 4 * C1) * D.rho ^ 2 := by
    have hA := A0_bounds.2; unfold C1; nlinarith only [hA, hρ2]
  by_cases hadj : VoronoiAdjacent D.center z₁ z₂
  · exact hadj_beats.trans (b16_adj_deg4_total_loss_ge D hz₁ hz₂ hadj hd₁ hd₂)
  · obtain ⟨p₁⟩ := build_deg4_patch D hz₁ hd₁
    obtain ⟨p₂⟩ := build_deg4_patch D hz₂ hd₂
    let L₁ (i : Fin 4) : Finset (Fin D.m) := {p₁.v i, p₁.v (finRotate 4 i)}
    let L₂ (j : Fin 4) : Finset (Fin D.m) := {p₂.v j, p₂.v (finRotate 4 j)}
    let sh₁ := Finset.univ.filter fun i : Fin 4 => ∃ j : Fin 4, L₁ i = L₂ j
    have hq_le2 : sh₁.card ≤ 2 := deg4_nonadj_shared_links_le_two D hneq hadj p₁ p₂
    by_cases hq2 : sh₁.card = 2
    · obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < sh₁.card)
      obtain ⟨j1, hj1⟩ := (Finset.mem_filter.mp hi1).2
      obtain ⟨j2, hj2⟩ := (Finset.mem_filter.mp hi2).2
      by_cases hrot12 : i2 = finRotate 4 i1
      · subst hrot12
        obtain ⟨hwD, hadj1, hdw4⟩ := deg4_nonadj_shared_adj_gives_deep4 D hz₁ hz₂ hneq hadj p₁ p₂ hj1 hj2
        exact hadj_beats.trans (b16_adj_deg4_total_loss_ge D hz₁ hwD hadj1 hd₁ hdw4)
      · by_cases hrot21 : i1 = finRotate 4 i2
        · subst hrot21
          obtain ⟨hwD, hadj1, hdw4⟩ := deg4_nonadj_shared_adj_gives_deep4 D hz₁ hz₂ hneq hadj p₁ p₂ hj2 hj1
          exact hadj_beats.trans (b16_adj_deg4_total_loss_ge D hz₁ hwD hadj1 hd₁ hdw4)
        · exfalso
          have hmem_v (k : Fin 4) : ∃ r : Fin 4, p₂.v r = p₁.v k := by
            have : ∀ k' a b : Fin 4, a ≠ b → b ≠ finRotate 4 a → a ≠ finRotate 4 b →
                (k' = a ∨ k' = finRotate 4 a ∨ k' = b ∨ k' = finRotate 4 b) := by decide
            rcases this k i1 i2 hi12 hrot12 hrot21 with hk | hk | hk | hk <;> rw [hk]
            · have hm : p₁.v i1 ∈ L₂ j1 := hj1 ▸ by simp [L₁]
              simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim (fun h => ⟨j1, h.symm⟩) (fun h => ⟨finRotate 4 j1, h.symm⟩)
            · have hm : p₁.v (finRotate 4 i1) ∈ L₂ j1 := hj1 ▸ by simp [L₁]
              simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim (fun h => ⟨j1, h.symm⟩) (fun h => ⟨finRotate 4 j1, h.symm⟩)
            · have hm : p₁.v i2 ∈ L₂ j2 := hj2 ▸ by simp [L₁]
              simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim (fun h => ⟨j2, h.symm⟩) (fun h => ⟨finRotate 4 j2, h.symm⟩)
            · have hm : p₁.v (finRotate 4 i2) ∈ L₂ j2 := hj2 ▸ by simp [L₁]
              simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim (fun h => ⟨j2, h.symm⟩) (fun h => ⟨finRotate 4 j2, h.symm⟩)
          choose φ hφ using hmem_v
          have hφ_inj : Function.Injective φ := fun a b h => p₁.v_nodup (by rw [← hφ a, ← hφ b, h])
          have hsurj_φ : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
          have hno_d : ∀ a b : Fin 4, b = finRotate 4 (finRotate 4 a) → ¬ VoronoiAdjacent D.center (p₁.v a) (p₁.v b) := by
            intro a b hb; subst hb
            fin_cases a
            · exact p₁.no_diag_02
            · exact p₁.no_diag_13
            · exact fun h => p₁.no_diag_02 ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩
            · exact fun h => p₁.no_diag_13 ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩
          have hno_any : ∀ j : Fin 4, ∃ i : Fin 4, L₂ j = L₁ i := fun j => by
            set a := (hsurj_φ j).choose; set b := (hsurj_φ (finRotate 4 j)).choose
            have ha' : p₂.v j = p₁.v a := by rw [← hφ a, (hsurj_φ j).choose_spec]
            have hb' : p₂.v (finRotate 4 j) = p₁.v b := by rw [← hφ b, (hsurj_φ (finRotate 4 j)).choose_spec]
            have heq : L₂ j = {p₁.v a, p₁.v b} := by dsimp only [L₂]; rw [ha', hb']
            have hadj_ab : VoronoiAdjacent D.center (p₁.v a) (p₁.v b) := by
              rw [← ha', ← hb']
              exact adjacent_of_face D (p₂.finF j) (fun h => by have h' := p₂.v_nodup h; fin_cases j <;> simp at h')
                (by rw [p₂.finF_val]; simp) (by rw [p₂.finF_val]; simp)
            have hab : a ≠ b := fun h => by
              have hjb : j = finRotate 4 j := by
                calc j = φ a := (hsurj_φ j).choose_spec.symm
                  _ = φ b := congrArg φ h
                  _ = finRotate 4 j := (hsurj_φ (finRotate 4 j)).choose_spec
              fin_cases j <;> simp at hjb
            by_cases h1 : b = finRotate 4 a
            · exact ⟨a, by simp only [L₂, L₁, ha', hb', h1]⟩
            · by_cases h2 : a = finRotate 4 b
              · exact ⟨b, by simp only [L₂, L₁, ha', hb', h2, Finset.pair_comm]⟩
              · exact (hno_d a b (by
                  have : ∀ x y : Fin 4, x ≠ y → y ≠ finRotate 4 x → x ≠ finRotate 4 y →
                      y = finRotate 4 (finRotate 4 x) := by decide
                  exact this a b hab h1 h2) hadj_ab).elim
          have hall_sh : sh₁ = Finset.univ := by
            ext i; simp only [sh₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            let fMap : Fin 4 → Fin 4 := fun j => (hno_any j).choose
            have hfS (j : Fin 4) : L₂ j = L₁ (fMap j) := (hno_any j).choose_spec
            have hfi : Function.Injective fMap := fun x y h => deg4_link_inj p₂ ((hfS x).trans (by rw [h, ← hfS y]))
            obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hfi i
            exact ⟨j, by rw [← hj, ← hfS j]⟩
          rw [hall_sh] at hq2; simp at hq2
    · have hq_le1 : sh₁.card ≤ 1 := by omega
      let S₄₁ : Finset D.Face := Finset.univ.image p₁.finF
      let S₄₂ : Finset D.Face := Finset.univ.image p₂.finF
      have hne_12 : ∀ i j : Fin 4, p₁.finF i ≠ p₂.finF j := fun i j h => by
        have hz : z₁ ∈ (p₂.finF j).val := by rw [← h, p₁.finF_val i]; simp
        rw [p₂.finF_val j] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h1 | h1 | h1
        · exact hneq h1
        · exact hadj (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
        · exact hadj (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
      have hdisj_S4 : Disjoint S₄₁ S₄₂ := Finset.disjoint_left.mpr fun f h1 h2 => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        exact hne_12 i j hj.symm
      have hS41_H : ∀ f ∈ S₄₁, f ∈ b16HFaces D := fun f hf => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        refine Finset.mem_filter.mpr ⟨p₁.finF_inner i, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)⟩
        obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
        exact b16_deep_not_adj_boundary D hz₁ hxb
          (adjacent_of_face D _ (fun h => (mem_interiorSites_iff D z₁).mp (DeepSites_subset_interior D hz₁) (h ▸ hxb))
            (by rw [p₁.finF_val i]; simp) hxf)
      have hS42_H : ∀ f ∈ S₄₂, f ∈ b16HFaces D := fun f hf => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        refine Finset.mem_filter.mpr ⟨p₂.finF_inner j, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)⟩
        obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
        exact b16_deep_not_adj_boundary D hz₂ hxb
          (adjacent_of_face D _ (fun h => (mem_interiorSites_iff D z₂).mp (DeepSites_subset_interior D hz₂) (h ▸ hxb))
            (by rw [p₂.finF_val j]; simp) hxf)
      have hcard_S8 : (S₄₁ ∪ S₄₂).card = 8 := by
        rw [Finset.card_union_of_disjoint hdisj_S4, Finset.card_image_of_injective _ p₁.finF_inj,
            Finset.card_image_of_injective _ p₂.finF_inj]; simp
      have hsum_S8_loss : (∑ f ∈ S₄₁ ∪ S₄₂, b16OuterFaceLoss D f) =
          8 * A0 * D.rho ^ 2 - (∑ i : Fin 4, VoronoiStarArea.area (p₁.finF i) +
            ∑ j : Fin 4, VoronoiStarArea.area (p₂.finF j)) := by
        have h1 : ∑ f ∈ S₄₁ ∪ S₄₂, b16OuterFaceLoss D f =
            ∑ f ∈ S₄₁ ∪ S₄₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) :=
          Finset.sum_congr rfl fun f hf => by
            unfold b16OuterFaceLoss
            rw [ite_eq_left (by rcases Finset.mem_union.mp hf with h | h; exact hS41_H f h; exact hS42_H f h)]
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, hcard_S8, nsmul_eq_mul,
            Finset.sum_union hdisj_S4, Finset.sum_image (fun a _ b _ h => p₁.finF_inj h),
            Finset.sum_image (fun a _ b _ h => p₂.finF_inj h)]; push_cast; ring
      let sh₂ := Finset.univ.filter fun j : Fin 4 => ∃ i : Fin 4, L₁ i = L₂ j
      have hsh_card : sh₂.card = sh₁.card :=
        Finset.card_bij (fun j hj => (Finset.mem_filter.mp hj).2.choose)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, (Finset.mem_filter.mp hj).2.choose_spec⟩⟩)
          (fun a ha b hb h => deg4_link_inj p₂ ((Finset.mem_filter.mp ha).2.choose_spec.symm.trans (by rw [h]; exact (Finset.mem_filter.mp hb).2.choose_spec)))
          (fun i hi => by
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
            have hjm : j ∈ sh₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hj⟩⟩
            exact ⟨j, hjm, deg4_link_inj p₁ ((Finset.mem_filter.mp hjm).2.choose_spec.trans hj.symm)⟩)
      have hext1_not_S8 : ∀ i ∈ Finset.univ \ sh₁, p₁.extF i ∉ S₄₁ ∪ S₄₂ := fun i hi hm => by
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
          have hsub : L₁ i ⊆ (p₁.finF k).val := fun x hx => by
            rw [hk]; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (fun h => h ▸ p₁.extF_v1 i) (fun h => h ▸ p₁.extF_v2 i)
          have hL_eq : L₁ i = L₁ k := Finset.eq_of_subset_of_card_le (fun x hx => by
            have := hsub hx; rw [p₁.finF_val k] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | h' | h'
            · simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
              exact (hx.elim (p₁.v_ne_z _).symm (p₁.v_ne_z _).symm).elim
            · simp [L₁, h']
            · simp [L₁, h'])
            (by rw [Finset.card_pair (fun h => by have h' := p₁.v_nodup h; fin_cases i <;> simp at h'),
                    Finset.card_pair (fun h => by have := p₁.v_nodup h; fin_cases k <;> simp at this)])
          exact p₁.extF_ne i (by rw [← deg4_link_inj p₁ hL_eq] at hk; exact hk.symm)
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
          have hsub : L₁ i ⊆ (p₂.finF j).val := fun x hx => by
            rw [hj]; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (fun h => h ▸ p₁.extF_v1 i) (fun h => h ▸ p₁.extF_v2 i)
          have hnz2 : z₂ ∉ L₁ i := fun hz => by
            simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h | h
            · exact hadj (adjacent_of_face D (p₁.finF i) hneq (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i, h]; simp))
            · exact hadj (adjacent_of_face D (p₁.finF i) hneq (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i, h]; simp))
          have hL_eq : L₁ i = L₂ j := Finset.eq_of_subset_of_card_le (fun x hx => by
            have := hsub hx; rw [p₂.finF_val j] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | h' | h'
            · exact (hnz2 hx).elim
            · simp [L₂, h']
            · simp [L₂, h'])
            (by rw [Finset.card_pair (fun h => by have h' := p₂.v_nodup h; fin_cases j <;> simp at h'),
                    Finset.card_pair (fun h => by have h' := p₁.v_nodup h; fin_cases i <;> simp at h')])
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hL_eq⟩⟩)
      have hext2_not_S8 : ∀ j ∈ Finset.univ \ sh₂, p₂.extF j ∉ S₄₁ ∪ S₄₂ := fun j hj hm => by
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
          have hsub : L₂ j ⊆ (p₁.finF i).val := fun x hx => by
            rw [hi]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (fun h => h ▸ p₂.extF_v1 j) (fun h => h ▸ p₂.extF_v2 j)
          have hnz1 : z₁ ∉ L₂ j := fun hz => by
            simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h | h
            · exact hadj (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j, h]; simp) (by rw [p₂.finF_val j]; simp))
            · exact hadj (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j, h]; simp) (by rw [p₂.finF_val j]; simp))
          have hL_eq : L₁ i = L₂ j := (Finset.eq_of_subset_of_card_le (fun x hx => by
            have := hsub hx; rw [p₁.finF_val i] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | h' | h'
            · exact (hnz1 hx).elim
            · simp [L₁, h']
            · simp [L₁, h'])
            (by rw [Finset.card_pair (fun h => by have h' := p₁.v_nodup h; fin_cases i <;> simp at h'),
                    Finset.card_pair (fun h => by have h' := p₂.v_nodup h; fin_cases j <;> simp at h')])).symm
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hL_eq⟩⟩)
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
          have hsub : L₂ j ⊆ (p₂.finF k).val := fun x hx => by
            rw [hk]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (fun h => h ▸ p₂.extF_v1 j) (fun h => h ▸ p₂.extF_v2 j)
          have hL_eq : L₂ j = L₂ k := Finset.eq_of_subset_of_card_le (fun x hx => by
            have := hsub hx; rw [p₂.finF_val k] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | h' | h'
            · simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
              exact (hx.elim (p₂.v_ne_z _).symm (p₂.v_ne_z _).symm).elim
            · simp [L₂, h']
            · simp [L₂, h'])
            (by rw [Finset.card_pair (fun h => by have h' := p₂.v_nodup h; fin_cases k <;> simp at h'),
                    Finset.card_pair (fun h => by have h' := p₂.v_nodup h; fin_cases j <;> simp at h')])
          exact p₂.extF_ne j (by rw [← deg4_link_inj p₂ hL_eq] at hk; exact hk.symm)
      let Ext₁ : Finset D.Face := (Finset.univ \ sh₁).image p₁.extF
      let Ext₂ : Finset D.Face := (Finset.univ \ sh₂).image p₂.extF
      let Ext : Finset D.Face := Ext₁ ∪ Ext₂
      have hdisj_S8_Ext : Disjoint (S₄₁ ∪ S₄₂) Ext := Finset.disjoint_right.mpr fun f hf hm => by
        rcases Finset.mem_union.mp hf with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1; exact hext1_not_S8 i hi hm
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact hext2_not_S8 j hj hm
      let wEdge₁ (i : Fin 4) : ℝ := sqDist (D.center (p₁.v i)) (D.center (p₁.v (finRotate 4 i))) / 4
      let wEdge₂ (j : Fin 4) : ℝ := sqDist (D.center (p₂.v j)) (D.center (p₂.v (finRotate 4 j))) / 4
      have hsh_sum : (∑ i ∈ sh₁, wEdge₁ i) + (∑ j ∈ sh₂, wEdge₂ j) ≤ 2 * (sh₁.card : ℝ) * D.rho ^ 2 := by
        have h1 : ∑ i ∈ sh₁, wEdge₁ i ≤ (sh₁.card : ℝ) * D.rho ^ 2 :=
          (Finset.sum_le_sum (g := fun _ => D.rho ^ 2) fun i _ => by
            have hle := face_edge_sqDist_le_four_rho_sq D (p₁.finF i) (a := p₁.v i) (b := p₁.v (finRotate 4 i)) (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i]; simp)
            dsimp [wEdge₁]; linarith only [hle]).trans_eq (by simp)
        have h2 : ∑ j ∈ sh₂, wEdge₂ j ≤ (sh₂.card : ℝ) * D.rho ^ 2 :=
          (Finset.sum_le_sum (g := fun _ => D.rho ^ 2) fun j _ => by
            have hle := face_edge_sqDist_le_four_rho_sq D (p₂.finF j) (a := p₂.v j) (b := p₂.v (finRotate 4 j)) (by rw [p₂.finF_val j]; simp) (by rw [p₂.finF_val j]; simp)
            dsimp [wEdge₂]; linarith only [hle]).trans_eq (by simp)
        rw [hsh_card] at h2; linarith
      have hext_each : ∀ f ∈ Ext,
          ((if f ∈ Ext₁ then 1 else 0) + (if f ∈ Ext₂ then 1 else 0) : ℝ) * (A0 - C1) * D.rho ^ 2 ≤
          b16OuterFaceLoss D f -
            ((∑ i ∈ (Finset.univ \ sh₁).filter (fun i => p₁.extF i = f), wEdge₁ i) +
             (∑ j ∈ (Finset.univ \ sh₂).filter (fun j => p₂.extF j = f), wEdge₂ j)) := by
        intro f hf
        have hsf₁ : (∑ i ∈ (Finset.univ \ sh₁).filter (fun i => p₁.extF i = f), wEdge₁ i) =
            if h : ∃ i ∈ Finset.univ \ sh₁, p₁.extF i = f then wEdge₁ h.choose else 0 := by
          split_ifs with h
          · rw [Finset.sum_eq_single h.choose]
            · intro i hi hne; exact (hne (p₁.extF_inj ((Finset.mem_filter.mp hi).2.trans h.choose_spec.2.symm))).elim
            · intro hno; exact (hno (Finset.mem_filter.mpr h.choose_spec)).elim
          · push Not at h; exact Finset.sum_eq_zero fun i hi => (h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).elim
        have hsf₂ : (∑ j ∈ (Finset.univ \ sh₂).filter (fun j => p₂.extF j = f), wEdge₂ j) =
            if h : ∃ j ∈ Finset.univ \ sh₂, p₂.extF j = f then wEdge₂ h.choose else 0 := by
          split_ifs with h
          · rw [Finset.sum_eq_single h.choose]
            · intro j hj hne; exact (hne (p₂.extF_inj ((Finset.mem_filter.mp hj).2.trans h.choose_spec.2.symm))).elim
            · intro hno; exact (hno (Finset.mem_filter.mpr h.choose_spec)).elim
          · push Not at h; exact Finset.sum_eq_zero fun j hj => (h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2).elim
        rw [hsf₁, hsf₂]
        by_cases h1 : f ∈ Ext₁ <;> by_cases h2 : f ∈ Ext₂
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp h2
          have hex1 : ∃ i' ∈ Finset.univ \ sh₁, p₁.extF i' = p₁.extF i := ⟨i, hi, rfl⟩
          have hex2 : ∃ j' ∈ Finset.univ \ sh₂, p₂.extF j' = p₁.extF i := ⟨j, hj, hjEq⟩
          simp only [h1, h2, hex1, hex2, ↓reduceIte, ↓reduceDIte]
          rw [p₁.extF_inj hex1.choose_spec.2, p₂.extF_inj (hex2.choose_spec.2.trans hjEq.symm)]
          have hLne : L₁ i ≠ L₂ j := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h⟩⟩)
          have hsub_L : L₁ i ∪ L₂ j ⊆ (p₁.extF i).val := Finset.union_subset
            (fun x hx => by simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (fun h => h ▸ p₁.extF_v1 i) (fun h => h ▸ p₁.extF_v2 i))
            (fun x hx => by rw [← hjEq]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (fun h => h ▸ p₂.extF_v1 j) (fun h => h ▸ p₂.extF_v2 j))
          have hc1 : (L₁ i).card = 2 := Finset.card_pair (fun h => by have h' := p₁.v_nodup h; fin_cases i <;> simp at h')
          have hc2 : (L₂ j).card = 2 := Finset.card_pair (fun h => by have h' := p₂.v_nodup h; fin_cases j <;> simp at h')
          have hcard3 : (L₁ i ∪ L₂ j).card = 3 := by
            have hf3 : (p₁.extF i).val.card = 3 := by
              have hv : (p₁.extF i).val = {(positiveTriangle (p₁.extF i)).a, (positiveTriangle (p₁.extF i)).b, (positiveTriangle (p₁.extF i)).c} :=
                (positiveTriangle_vertices (p₁.extF i)).symm
              have htv := positiveTriangle_valid D.normalizedCover (p₁.extF i)
              rw [hv, Finset.card_insert_of_notMem (by simp [htv.1.ne, htv.2.2.ne.symm]),
                  Finset.card_insert_of_notMem (by simp [htv.2.1.ne]), Finset.card_singleton]
            have hle3 : (L₁ i ∪ L₂ j).card ≤ 3 :=
              (Finset.card_le_card hsub_L).trans (le_of_eq hf3)
            have hgt2 : 2 < (L₁ i ∪ L₂ j).card := by
              by_contra hle2; push Not at hle2
              exact hLne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
                (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
            omega
          have hf3 : (p₁.extF i).val.card = 3 := by
            have hv : (p₁.extF i).val = {(positiveTriangle (p₁.extF i)).a, (positiveTriangle (p₁.extF i)).b, (positiveTriangle (p₁.extF i)).c} :=
              (positiveTriangle_vertices (p₁.extF i)).symm
            have htv := positiveTriangle_valid D.normalizedCover (p₁.extF i)
            rw [hv, Finset.card_insert_of_notMem (by simp [htv.1.ne, htv.2.2.ne.symm]),
                Finset.card_insert_of_notMem (by simp [htv.2.1.ne]), Finset.card_singleton]
          have hf_eq : (p₁.extF i).val = L₁ i ∪ L₂ j := (Finset.eq_of_subset_of_card_le hsub_L (by rw [hcard3, hf3])).symm
          have hf_H : p₁.extF i ∈ b16HFaces D := Finset.mem_filter.mpr ⟨p₁.extF_inner i,
            Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
              obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx; rw [hf_eq] at hxf
              rcases Finset.mem_union.mp hxf with hx1 | hx2
              · simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx1
                exact (mem_interiorSites_iff D x).mp (hx1.elim (fun h => h ▸ p₁.v_int _) (fun h => h ▸ p₁.v_int _)) hxb
              · simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx2
                exact (mem_interiorSites_iff D x).mp (hx2.elim (fun h => h ▸ p₂.v_int _) (fun h => h ▸ p₂.v_int _)) hxb)⟩
          have hinter_ne : (L₁ i ∩ L₂ j).Nonempty := Finset.card_pos.mp (by
            have := Finset.card_union_add_card_inter (L₁ i) (L₂ j); omega)
          obtain ⟨b, hb⟩ := hinter_ne
          obtain ⟨hb1, hb2⟩ := Finset.mem_inter.mp hb
          obtain ⟨a, ha1, hab⟩ : ∃ a ∈ L₁ i, a ≠ b := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < ((L₁ i).erase b).card by rw [Finset.card_erase_of_mem hb1, hc1]; decide)
            exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx⟩
          obtain ⟨c, hc2m, hcb⟩ : ∃ c ∈ L₂ j, c ≠ b := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < ((L₂ j).erase b).card by rw [Finset.card_erase_of_mem hb2, hc2]; decide)
            exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx⟩
          have hL1_eq : L₁ i = {a, b} := (Finset.eq_of_subset_of_card_le (fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; exact hy.elim (fun e => e ▸ ha1) (fun e => e ▸ hb1))
            (by rw [Finset.card_pair hab, hc1])).symm
          have hL2_eq : L₂ j = {b, c} := (Finset.eq_of_subset_of_card_le (fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy; exact hy.elim (fun e => e ▸ hb2) (fun e => e ▸ hc2m))
            (by rw [Finset.card_pair hcb.symm, hc2])).symm
          have hca : c ≠ a := fun h => hLne (by rw [hL1_eq, hL2_eq, h, Finset.pair_comm])
          have hw1_eq : wEdge₁ i = sqDist (D.center a) (D.center b) / 4 := by
            have h1m : p₁.v i ∈ ({a, b} : Finset _) := by rw [← hL1_eq]; simp [L₁]
            have h2m : p₁.v (finRotate 4 i) ∈ ({a, b} : Finset _) := by rw [← hL1_eq]; simp [L₁]
            have hne : p₁.v i ≠ p₁.v (finRotate 4 i) := fun e => by have h' := p₁.v_nodup e; fin_cases i <;> simp at h'
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
            dsimp [wEdge₁]; rcases h1m with h | h <;> rcases h2m with h' | h'
            · exact (hne (h.trans h'.symm)).elim
            · rw [h, h']
            · rw [h, h', sqDist_swap]
            · exact (hne (h.trans h'.symm)).elim
          have hw2_eq : wEdge₂ j = sqDist (D.center b) (D.center c) / 4 := by
            have h1m : p₂.v j ∈ ({b, c} : Finset _) := by rw [← hL2_eq]; simp [L₂]
            have h2m : p₂.v (finRotate 4 j) ∈ ({b, c} : Finset _) := by rw [← hL2_eq]; simp [L₂]
            have hne : p₂.v j ≠ p₂.v (finRotate 4 j) := fun e => by have h' := p₂.v_nodup e; fin_cases j <;> simp at h'
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
            dsimp [wEdge₂]; rcases h1m with h | h <;> rcases h2m with h' | h'
            · exact (hne (h.trans h'.symm)).elim
            · rw [h, h']
            · rw [h, h', sqDist_swap]
            · exact (hne (h.trans h'.symm)).elim
          have hsh_bd := shared_outer_face_bound D (p₁.extF i) hab hcb.symm hca
            (hsub_L (Finset.mem_union_left _ ha1)) (hsub_L (Finset.mem_union_left _ hb1)) (hsub_L (Finset.mem_union_right _ hc2m))
          have hconst := shared_outer_const_le
          unfold b16OuterFaceLoss; rw [ite_eq_left hf_H, hw1_eq, hw2_eq]; nlinarith
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          have hex1 : ∃ i' ∈ Finset.univ \ sh₁, p₁.extF i' = p₁.extF i := ⟨i, hi, rfl⟩
          have hno2 : ¬ ∃ j ∈ Finset.univ \ sh₂, p₂.extF j = p₁.extF i := fun ⟨j, hj, hjEq⟩ => h2 (Finset.mem_image.mpr ⟨j, hj, hjEq⟩)
          simp only [h1, h2, hex1, hno2, ↓reduceIte, ↓reduceDIte, add_zero]
          rw [p₁.extF_inj hex1.choose_spec.2]
          have hge := b16OuterFaceLoss_edge_ge D (p₁.extF i)
            (fun e => by have h' := p₁.v_nodup e; fin_cases i <;> simp at h')
            (p₁.extF_v1 i) (p₁.extF_v2 i) (p₁.v_int _) (p₁.v_int _)
          dsimp only [wEdge₁]; linarith only [hge]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
          have hno1 : ¬ ∃ i ∈ Finset.univ \ sh₁, p₁.extF i = p₂.extF j := fun ⟨i, hi, hiEq⟩ => h1 (Finset.mem_image.mpr ⟨i, hi, hiEq⟩)
          have hex2 : ∃ j' ∈ Finset.univ \ sh₂, p₂.extF j' = p₂.extF j := ⟨j, hj, rfl⟩
          simp only [h1, h2, hno1, hex2, ↓reduceIte, ↓reduceDIte, zero_add]
          rw [p₂.extF_inj hex2.choose_spec.2]
          have hge := b16OuterFaceLoss_edge_ge D (p₂.extF j)
            (fun e => by have h' := p₂.v_nodup e; fin_cases j <;> simp at h')
            (p₂.extF_v1 j) (p₂.extF_v2 j) (p₂.v_int _) (p₂.v_int _)
          dsimp only [wEdge₂]; linarith only [hge]
        · exact (Finset.mem_union.mp hf |>.elim h1 h2).elim
      have hExt_sum := Finset.sum_le_sum hext_each
      have hcnt₁ : ∑ f ∈ Ext, (if f ∈ Ext₁ then (1 : ℝ) else 0) = ((4 - sh₁.card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, show Ext.filter (· ∈ Ext₁) = Ext₁ by ext f; simp [Ext],
            Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_image_of_injective _ p₁.extF_inj, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
      have hcnt₂ : ∑ f ∈ Ext, (if f ∈ Ext₂ then (1 : ℝ) else 0) = ((4 - sh₁.card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, show Ext.filter (· ∈ Ext₂) = Ext₂ by ext f; simp [Ext],
            Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_image_of_injective _ p₂.extF_inj, Finset.card_sdiff_of_subset (Finset.subset_univ _), hsh_card]; simp
      have hw₁_sum : ∑ f ∈ Ext, ∑ i ∈ (Finset.univ \ sh₁).filter (fun i => p₁.extF i = f), wEdge₁ i =
          ∑ i ∈ Finset.univ \ sh₁, wEdge₁ i := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hi => ⟨p₁.extF i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩), hi, rfl⟩⟩
        · intro f _ g _ hne; exact Finset.disjoint_left.mpr fun i h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hw₂_sum : ∑ f ∈ Ext, ∑ j ∈ (Finset.univ \ sh₂).filter (fun j => p₂.extF j = f), wEdge₂ j =
          ∑ j ∈ Finset.univ \ sh₂, wEdge₂ j := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hj => ⟨p₂.extF j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩), hj, rfl⟩⟩
        · intro f _ g _ hne; exact Finset.disjoint_left.mpr fun j h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hw₁_sum, hw₂_sum] at hExt_sum
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hcnt₁, hcnt₂] at hExt_sum
      have htot_sub : (S₄₁ ∪ S₄₂) ∪ Ext ⊆ innerFaces D := Finset.union_subset
        (Finset.union_subset (fun f hf => (Finset.mem_filter.mp (hS41_H f hf)).1)
          (fun f hf => (Finset.mem_filter.mp (hS42_H f hf)).1))
        (fun f hf => by
          rcases Finset.mem_union.mp hf with h1 | h2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact p₁.extF_inner i
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact p₂.extF_inner j)
      have hloss_ge := Finset.sum_le_sum_of_subset_of_nonneg htot_sub fun f hf _ => b16OuterFaceLoss_nonneg D hf
      rw [Finset.sum_union hdisj_S8_Ext, hsum_S8_loss] at hloss_ge
      have hsplit₁ : (∑ i ∈ sh₁, wEdge₁ i) + (∑ i ∈ Finset.univ \ sh₁, wEdge₁ i) = ∑ i : Fin 4, wEdge₁ i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)]; congr 1; simp
      have hsplit₂ : (∑ j ∈ sh₂, wEdge₂ j) + (∑ j ∈ Finset.univ \ sh₂, wEdge₂ j) = ∑ j : Fin 4, wEdge₂ j := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)]; congr 1; simp
      have hS₄₁_area : ∑ i : Fin 4, VoronoiStarArea.area (p₁.finF i) ≤ ∑ i : Fin 4, wEdge₁ i := by
        simpa [wEdge₁, Finset.sum_div] using p₁.inner_area_le
      have hS₄₂_area : ∑ j : Fin 4, VoronoiStarArea.area (p₂.finF j) ≤ ∑ j : Fin 4, wEdge₂ j := by
        simpa [wEdge₂, Finset.sum_div] using p₂.inner_area_le
      have hq_cast : ((4 - sh₁.card : ℕ) : ℝ) = 4 - (sh₁.card : ℝ) := by
        rw [Nat.cast_sub (by omega : sh₁.card ≤ 4)]; norm_num
      have hcoef_q : 14 * A0 - 6 * C1 - 2 ≤
          (16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ) := by
        have hqR : (sh₁.card : ℝ) ≤ 1 := by exact_mod_cast hq_le1
        have hA := A0_bounds.1; unfold C1; nlinarith only [hA, hqR]
      have hcoef_qρ := mul_le_mul_of_nonneg_right hcoef_q hρ2
      rw [hq_cast] at hExt_sum
      have hExt_sum' : (4 - (sh₁.card : ℝ)) * (A0 - C1) * D.rho ^ 2 +
          (4 - (sh₁.card : ℝ)) * (A0 - C1) * D.rho ^ 2 ≤
          ∑ f ∈ Ext, b16OuterFaceLoss D f -
            ((∑ i ∈ Finset.univ \ sh₁, wEdge₁ i) + (∑ j ∈ Finset.univ \ sh₂, wEdge₂ j)) := by
        simpa only [mul_assoc] using hExt_sum
      have htot_eq : (4 - (sh₁.card : ℝ)) * (A0 - C1) * D.rho ^ 2 + (4 - (sh₁.card : ℝ)) * (A0 - C1) * D.rho ^ 2 +
          8 * A0 * D.rho ^ 2 - 2 * (sh₁.card : ℝ) * D.rho ^ 2 =
          ((16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ)) * D.rho ^ 2 := by ring
      unfold b16TotalLoss
      linarith only [hExt_sum', hloss_ge, hsh_sum, hsplit₁, hsplit₂, hS₄₁_area, hS₄₂_area, hcoef_qρ, htot_eq]

/-- **Main Task 1 Theorem (`hMaxD4B16`, `16/16` slices, `0` extra premises, pure kernel!)**:
every `m = 30, B = 16, e1 = 0, e2 = 0, d ≤ 4` strict residual cover has AT MOST ONE
degree-4 deep site. -/
theorem b16_zero_ear_maxD4_le_one (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0) (hd4 : deepCount D ≤ 4) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
  by_contra hgt
  obtain ⟨z₁, hz₁m, z₂, hz₂m, hneq⟩ :=
    Finset.one_lt_card.mp (show 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card by omega)
  obtain ⟨hz₁, hd₁⟩ := Finset.mem_filter.mp hz₁m
  obtain ⟨hz₂, hd₂⟩ := Finset.mem_filter.mp hz₂m
  linarith [b16_outer_band_loss_le D hT hm30 hB16 he1 he2 hd4,
            b16_two_deg4_loss_ge D hz₁ hz₂ hneq hd₁ hd₂]

end B16ZeroEar

/-! ## Section 2: `d2Peel` (`fd[149, 150, 181, 201, 174]`) -/

section D2Peel

/-- Exact 5-slice profile check for `fd[149, 150, 181, 201, 174]`. -/
def checkD2PeelExactProfiles : Bool :=
  let chk := fun (fd : Nat) (B K e1 mc2 mp fc6 ic gM s1g : Nat) (excl : List (List Nat)) =>
    match peelBundleLoc fd with
    | some (pi, bi) =>
      match (peelBunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | some bun =>
        bun.kind != 103 &&
        bun.slices.size == 1 &&
        let sl := bun.slices.getD 0 default
        sl.B == B && sl.K == K && sl.d == 2 && sl.e1 == e1 && sl.a == 0 && sl.e2 == 0 &&
        sl.fLo == 0 && sl.fHi == 0 && sl.maxC2 == mc2 && sl.maxMp == mp &&
        sl.factoredC6 == fc6 && sl.useIc == ic && sl.gMax == gM && sl.s1gMax == s1g &&
        sl.reg == 1 && sl.degDMin == 4 && sl.degDMax == sl.degCap && sl.degDMax == (if B == 18 then 8 else 9) &&
        sl.exclCore.toList.map Array.toList == excl
      | none => false
    | none => false
  chk 149 18 10 1 1 0 1 1 2 0 [[0, 4, 4]] &&
  chk 150 17 11 0 1 0 1 1 3 0 [[0, 4, 5]] &&
  chk 181 18 10 0 0 0 0 1 4 4 [[0, 4, 5]] &&
  chk 201 17 11 0 1 0 1 1 3 3 [[0, 4, 4], [0, 3, 5]] &&
  chk 174 18 10 1 1 0 1 0 4 3 []

theorem d2Peel_5_exact_profile_ok : checkD2PeelExactProfiles = true := by native_decide

/-- Alignment between `TwoDeep.PeeledSlices.peelBundleLoc` and `FlowDuality.DispatchTable.k4BundleLoc`. -/
theorem peelLoc_eq_k4Loc (fdIdx : Nat) (hfd : fdIdx ∈ ([149, 150, 181, 201, 174] : List Nat)) :
    ∃ (pi : Fin 4) (pk : Fin 20) (bi : Nat),
      peelBundleLoc fdIdx = some (pi, bi) ∧
      k4BundleLoc fdIdx = some (pk, bi) ∧
      peelBunPayloads pi = k4BunPayloads pk ∧
      peelPotPayloads pi = k4PotPayloads pk := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨2, by decide⟩, ⟨5, by decide⟩, 12, rfl, by decide +kernel, rfl, rfl⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, 4, rfl, by decide +kernel, rfl, rfl⟩
  · exact ⟨⟨3, by decide⟩, ⟨14, by decide⟩, 18, rfl, by decide +kernel, rfl, rfl⟩
  · exact ⟨⟨2, by decide⟩, ⟨5, by decide⟩, 21, rfl, by decide +kernel, rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, ⟨4, by decide⟩, 7, rfl, by decide +kernel, rfl, rfl⟩

/-- **Shared builder for `K4SliceParamBoundsA0` + `hIcDddOpt` on any `d = 2, fHi = 0, a = 0` shard slice.** -/
private theorem d2_a0_slice_bounds_and_dddOpt
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pk : Fin 20} {bi : Nat} (hbi : bi < (k4BunPayloads pk).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pk)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (h0lt : 0 < bun.slices.size)
    {env : SliceEnv} (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) pot none = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      CD.sCount CD.c2Count)
    (hd2Sl : (bun.slices.getD 0 default).d = 2)
    (ha0Sl : (bun.slices.getD 0 default).a = 0)
    (hfLo0Sl : (bun.slices.getD 0 default).fLo = 0)
    (hfHi0Sl : (bun.slices.getD 0 default).fHi = 0)
    (hmp0Sl : (bun.slices.getD 0 default).maxMp = 0)
    (hregNe0Sl : (bun.slices.getD 0 default).reg ≠ 0)
    (hDegMaxSl : ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax)
    (hTipG : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True)
    (hDpG : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True)
    (hFc6Bld : env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hDomMem : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True)
    (hC2Eq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.maxC2 = true → CD.c2Count = 1)
    (hShellEq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K)
    (hNotExcl : ∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) :
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) E env entries CD ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  have hGuard := a0SliceParamGuard_of_loc hbi hdB hB h0lt
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks.checkA0SliceParamGuard at hGuard
  simp only [ha0Sl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hGuard
  have hCapGe4 : 4 ≤ env.p.degCap := by
    have := hGuard.1.1.2
    have hEq := congrArg (·.degCap) hpEq
    simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, hEq] using this
  have hRegNe0 : env.p.reg ≠ 0 := by
    intro h0; exact absurd h0 (by rw [congrArg (·.reg) hpEq]; exact hregNe0Sl)
  have hd2E : env.c.d = 2 := hwfF.2.2.2.2.2.2.2.2.1.trans hd2Sl
  have ha0E : env.c.a = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.1.trans ha0Sl
  have hfHi0E : env.c.fHi = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfHi0Sl
  have hmp0E : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmp0Sl
  have hfLo0E : env.c.fLo = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfLo0Sl
  have hd2D : deepCount D = 2 := hMatch.d_eq.trans hd2E
  have hdddEmp : dddFaces D = ∅ := dddFaces_empty_of_deepCount_le_two D (by omega)
  have hBrPos : ∀ v ∈ DeepSites D, 0 < deepBranchCount D v := fun v hv => by
    rw [(DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.d2_branch_and_dss_of_cover D hT hm30 hd2D v hv).2.1]; decide
  have hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := fun v hv => by
    by_cases hgt4 : 4 < env.p.degDMin
    · exact hDegMin_dge2_of_shard_and_cover hcache hbi hdB hB h0lt hinit D hT hm30 hMatch
        (by rw [hd2Sl]) hgt4 v hv
    · have h4 : 4 ≤ siteDegree D v := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DeepSites_subset_interior D hv); omega
  have hDegLeCap : ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := hDegMaxSl
  have hIcEq := intCore_domain_eq_of_f_le_one hcache hbi hdB hB h0lt hinit hSlOk (by omega) D hT hm30
    E CD hMatch hGuards (by rw [hdddEmp]; simp [hfLo0E]) (by rw [hdddEmp]; simp)
    hDegMin (fun _ => hDegLeCap) (fun hIc _ hmc => hC2Eq hIc hmc) hShellEq
    (fun _ _ _ _ hd3 => by omega) hNotExcl (fun _ => hBrPos)
  refine ⟨⟨hCoreG, fun hr => (hRegNe0 hr).elim,
    fun j => by
      have h := hTipG j
      cases hst : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => simpa only [hst] using h
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial,
    ?_, ?_, ?_, fun hIc => by
      obtain ⟨r, e, h1, h2, h3, h4, h5, h6⟩ := hIcEq.1 hIc
      exact ⟨r, e, h1, h2, h3, h4, List.Perm.of_eq h5, h6⟩⟩,
    fun _ f hf => by rw [hdddEmp] at hf; cases hf⟩
  · intro j
    have h := doublePocket_g_le_of_maxMp_zero CD hmp0E
      (fun j' => by
        have hg := hDpG j'
        cases hst' : CD.step j' with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => simpa only [hst'] using hg) j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      rw [hst] at h; simp [hmp0E] at h ⊢; exact ⟨h.1, h.2, by omega⟩
  · intro v hv
    refine ⟨hDegMin v hv, fun _ => by
      rcases hGuard.1.2 with hnd2 | hle
      · exfalso; rw [hd2Sl] at hnd2; simp at hnd2
      · have h1 := congrArg (·.degDMin) hpEq; have h2 := congrArg (·.degCap) hpEq
        simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, h1, h2] using hle,
      hCapGe4,
      fun _ => (min_le_left _ _).trans (hDegLeCap v hv),
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun _ hb0 => by have := hBrPos v hv; omega⟩
  · intro hFac j
    have h := fc6_weights_ok_of_check_and_build hcache hinit
      (fc6SliceOpt_of_loc hbi hdB hB h0lt) (hFc6Bld hFac) E CD hDomMem hFac j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => simpa only [hst] using h

private theorem pf_ne_v4fCm4_of_ne_103
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hne103 : bun.kind ≠ 103)
    {pi1 : Array Int} {entries : List Fc6PortEntry} :
    (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
  have ⟨hwf, hbunE, _⟩ := initSliceEnv_wf hcache hinit
  have hk := hwf.kind_eq
  rw [hbunE] at hk
  intro heq
  change env.knd = .v4fCm4 at heq
  rw [heq] at hk
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
  split at hk <;> simp_all

/-- **Task 2A (`#26 d2PeelFd174Params`)**:
Closes `fd[174]` (`useIc = 0` via `peel_fd174_useIntCore_false`, `maxMp = 0`, `d = 2`,
`deg ≤ 8` unconditionally via `deep_star_deg_cap_unconditional_of_cover`, and `fc6 = 1` via
`fd174_fc6_opt_ok`), honestly parameterized ONLY over the minimal missing upstream inputs
(`hBuild` from `FlowDuality.FrontendExclusion:7082`, `hG` for `gCore`/`s1gMax = 3`, and `hDomMem`). -/
theorem d2PeelFd174Params_of_fc6Build
    (hG : ∀ (D : RadialStrictVoronoiCover 30 radius) (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
      (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E),
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
             DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
             orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
            gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
        | _ => True)) :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
      {cache : K2VerifiedCache}
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (_h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
      (_h7P : 7 < (peelPotPayloads ⟨1, by decide⟩).size)
      (_hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
      (_hdP : (peelPotPayloads ⟨1, by decide⟩)[7].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
      (_hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
      (_hSlOk : checkK4OnlineSliceEnv env = true)
      (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketCount D) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketCount D))
      (hConn : DeepGraphConnected D)
      (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false),
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
        hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
      K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  intro D hT hm30 cache hcache rawBun rawPot bun pots h7B h7P hdB hdP hB hP env pi1 entries hwf hinit hSlOk
    hEntSpec hchk hMatch hGuards hConn ha0 hNo00
  have hUseIcF := peel_fd174_useIntCore_false (eval := nkK2Evaluator actualK4_hK2) hcache h7B hdB hB (pi1 := pi1) (entries := entries) hinit
  have hPr := d2Peel_5_exact_profile_ok
  unfold checkD2PeelExactProfiles at hPr
  simp only [Bool.and_eq_true] at hPr
  have h174 := hPr.2
  rw [show peelBundleLoc 174 = some (⟨1, by decide⟩, 7) from rfl] at h174
  have h7eq : ((peelBunPayloads ⟨1, by decide⟩)[7]?.bind Payload.decode |>.bind decodeK4RawBundle) = some bun := by
    rw [Array.getElem?_eq_getElem h7B]
    exact (congrArg (Option.bind · decodeK4RawBundle) (show (some (peelBunPayloads ⟨1, by decide⟩)[7]).bind Payload.decode = some rawBun from hdB)).trans hB
  change (match ((peelBunPayloads ⟨1, by decide⟩)[7]?.bind Payload.decode |>.bind decodeK4RawBundle) with
    | some bun' => _ | none => false) = true at h174
  rw [h7eq] at h174
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at h174
  obtain ⟨hkNe103, hsz, hB18Sl, _, hd2Sl, he1Sl, ha0Sl, he2Sl, _, _, hmc1Sl, hmp0Sl, hfac1Sl, _, _, _, hreg1, hdMin4, hdMaxCap, _, _⟩ := h174
  have ⟨_, _, _, _, hpEq, _, hBE, _, hdE, he1E, _, he2E, _, _, _, _, _, hmc2E, _, _⟩ := initSliceEnv_wf hcache hinit
  have hNotCm4 := pf_ne_v4fCm4_of_ne_103 hcache hinit hkNe103 (pi1 := pi1) (entries := entries)
  have h0lt : 0 < bun.slices.size := by omega
  have hfac1 : env.p.factoredC6 = 1 := (congrArg (·.factoredC6) hpEq).trans hfac1Sl
  have hmc1 : env.c.maxC2 = true := by rw [hmc2E, hmc1Sl]; rfl
  have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hmp0Sl
  have hRegNe0 : env.p.reg ≠ 0 := by rw [congrArg (·.reg) hpEq]; change (bun.slices.getD 0 default).reg ≠ 0; rw [hreg1]; decide
  have hd2E : env.c.d = 2 := hdE.trans hd2Sl
  have hB18D : D.B = 18 := by
    have hm := hMatch.B_eq; simp only [hNotCm4, ↓reduceIte] at hm
    exact hm.symm.trans (hBE.trans hB18Sl)
  have he1D : singleEarCount D = 1 := by
    have hm := hMatch.e1_eq; simp only [hNotCm4, ↓reduceIte] at hm
    exact hm.trans (he1E.trans he1Sl)
  have he2D : quadCapCount D = 0 := hMatch.e2_eq.trans (he2E.trans he2Sl)
  have hd2D : deepCount D = 2 := hMatch.d_eq.trans hd2E
  have hGuard := a0SliceParamGuard_of_loc (pi := ⟨4, by decide⟩) (bi := 7) (si := 0) h7B hdB hB h0lt
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks.checkA0SliceParamGuard at hGuard
  simp only [ha0Sl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hGuard
  have hCapGe4 : 4 ≤ env.p.degCap := by
    have := hGuard.1.1.2; have hEq := congrArg (·.degCap) hpEq
    simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, hEq] using this
  let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
    (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
  let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
    (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
  let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
    (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
    (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
  let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
  let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
    hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
  have hGd := hG D env pi1 entries ec.E CDsub.val
  refine ⟨⟨hGd.1, fun hr => (hRegNe0 hr).elim,
    fun j => by have h := hGd.2.1 j; cases hst : CDsub.val.step j <;> simp only [hst] at h ⊢; exact h,
    ?_, ?_, ?_, fun h => by rw [hUseIcF] at h; cases h⟩,
    fun h => by rw [hUseIcF] at h; cases h⟩
  · intro j
    have h := doublePocket_g_le_of_maxMp_zero CDsub.val hmp0
      (fun j' => by have hg := hGd.2.2.1 j'; cases hst' : CDsub.val.step j' <;> simp only [hst'] at hg ⊢; exact hg) j
    cases hst : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => rw [hst] at h; simp [hmp0] at h ⊢; exact ⟨h.1, h.2, by omega⟩
  · intro v hv
    refine ⟨by rw [congrArg (·.degDMin) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ _; rw [hdMin4]; exact DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DeepSites_subset_interior D hv),
      fun _ => by rw [congrArg (·.degDMin) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ _; rw [hdMin4]; exact hCapGe4,
      hCapGe4,
      fun _ => by
        rw [congrArg (·.degDMax) hpEq]; change min _ _ ≤ (bun.slices.getD 0 default).degDMax
        rw [hdMaxCap, congrArg (·.degCap) hpEq]; exact min_le_right _ _,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun _ hb0 => by
        rw [(DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.d2_branch_and_dss_of_cover D hT hm30 hd2D v hv).2.1] at hb0; cases hb0⟩
  · intro hFac j
    have h := fc6_weights_ok_of_check_and_build hcache hinit
      (fc6SliceOpt_of_loc (pi := ⟨4, by decide⟩) (bi := 7) (si := 0) h7B hdB hB h0lt)
      (hEntSpec hmc1 hfac1) ec.E CDsub.val
      (fun j' => by have hd := hGd.2.2.2 j'; cases hst' : CDsub.val.step j' <;> simp only [hst'] at hd ⊢; exact hd)
      hFac j
    cases hst : CDsub.val.step j <;> simp only [hst] at h ⊢; exact h

set_option maxHeartbeats 800000 in
/-- **Task 2B (`#25 d2PeelBoxedParams`, `fd[149, 150, 181, 201]`)** (pointwise form):
Closes all parameter guards, `maxMp = 0`, `deg ≤ degDMax`, `fc6 = 1`, and `intCore` `=` (`fHi = 0`),
taking `hBG` for the exact single `(fdIdx, D, env...)` tuple at hand. -/
theorem d2PeelBoxedParams_of_single_geom
    (fdIdx : Nat) (hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {pi : Fin 4} {bi : Nat} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hLoc : peelBundleLoc fdIdx = some (pi, bi))
    (hbi : bi < (peelBunPayloads pi).size) (hpi : bi < (peelPotPayloads pi).size)
    (hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
    (hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (hBG :
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        env.c.maxC2 = true → CD.c2Count = 1) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        ec.E.survivingShell.card = env.c.K) ∧
      (∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
        (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
        (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
             DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
             orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
            gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
        | _ => True)) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  let _ := hpi; let _ := hdP; let _ := hP
  obtain ⟨pi', pk, bi', hPL, _, hBP, _⟩ := peelLoc_eq_k4Loc fdIdx (by simp at hfd ⊢; tauto)
  have hpiEq : pi = pi' ∧ bi = bi' := by rw [hLoc] at hPL; exact Prod.mk.inj (Option.some.inj hPL)
  rcases hpiEq with ⟨rfl, rfl⟩
  have hbiK : bi < (k4BunPayloads pk).size := hBP ▸ hbi
  have hdBK : (k4BunPayloads pk)[bi].decode = some rawBun := by simpa [hBP] using hdB
  have hPr := d2Peel_5_exact_profile_ok
  unfold checkD2PeelExactProfiles at hPr; simp only [Bool.and_eq_true] at hPr
  have ⟨_, _, _, _, hpEq, _, hBE, _, hdE, he1E, _, he2E, _, _, _, _, _, hmc2E, _, _⟩ := initSliceEnv_wf hcache hinit
  have hcap := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hSliceProp : 0 < bun.slices.size ∧
      (bun.slices.getD 0 default).d = 2 ∧ (bun.slices.getD 0 default).a = 0 ∧
      (bun.slices.getD 0 default).fLo = 0 ∧ (bun.slices.getD 0 default).fHi = 0 ∧ (bun.slices.getD 0 default).maxMp = 0 ∧
      (bun.slices.getD 0 default).reg ≠ 0 ∧
      (∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) ∧
      ((bun.slices.getD 0 default).factoredC6 = 1 →
        fdIdx ∈ ([149, 150, 201] : List Nat) ∧ (bun.slices.getD 0 default).maxC2 = 1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
    have hUnpack {B K e1 mc2 mp fc6 ic gM s1g : Nat} {excl : List (List Nat)}
        (hb : (match peelBundleLoc fdIdx with
          | some (pi', bi') =>
            match (peelBunPayloads pi')[bi']?.bind Payload.decode |>.bind decodeK4RawBundle with
            | some bun' =>
              bun'.kind != 103 &&
              bun'.slices.size == 1 &&
              let sl := bun'.slices.getD 0 default
              sl.B == B && sl.K == K && sl.d == 2 && sl.e1 == e1 && sl.a == 0 && sl.e2 == 0 &&
              sl.fLo == 0 && sl.fHi == 0 && sl.maxC2 == mc2 && sl.maxMp == mp &&
              sl.factoredC6 == fc6 && sl.useIc == ic && sl.gMax == gM && sl.s1gMax == s1g &&
              sl.reg == 1 && sl.degDMin == 4 && sl.degDMax == sl.degCap &&
              sl.degDMax == (if B == 18 then 8 else 9) &&
              sl.exclCore.toList.map Array.toList == excl
            | none => false
          | none => false) = true) :
        bun.kind ≠ 103 ∧ 0 < bun.slices.size ∧
        (bun.slices.getD 0 default).B = B ∧ (bun.slices.getD 0 default).d = 2 ∧
        (bun.slices.getD 0 default).e1 = e1 ∧ (bun.slices.getD 0 default).a = 0 ∧
        (bun.slices.getD 0 default).e2 = 0 ∧ (bun.slices.getD 0 default).fLo = 0 ∧
        (bun.slices.getD 0 default).fHi = 0 ∧ (bun.slices.getD 0 default).maxC2 = mc2 ∧
        (bun.slices.getD 0 default).maxMp = mp ∧ (bun.slices.getD 0 default).factoredC6 = fc6 ∧
        (bun.slices.getD 0 default).reg = 1 ∧
        (bun.slices.getD 0 default).degDMax = (if B == 18 then 8 else 9) := by
      rw [hLoc] at hb; dsimp only at hb
      rw [Array.getElem?_eq_getElem hbi] at hb
      dsimp only [Option.bind] at hb; rw [hdB] at hb; dsimp only [Option.bind] at hb; rw [hB] at hb; dsimp only at hb
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb
      obtain ⟨hk', hsz, hB', _, hd', he1', ha', he2', hfl', hfh', hmc', hmp', hfc', _, _, _, hreg', _, _, hdM', _⟩ := hb
      exact ⟨hk', by omega, hB', hd', he1', ha', he2', hfl', hfh', hmc', hmp', hfc', hreg', by simpa only [beq_iff_eq] using hdM'⟩
    have hBeq_of (hk : bun.kind ≠ 103) {B : Nat} (hBs : (bun.slices.getD 0 default).B = B) : D.B = B := by
      have hN := pf_ne_v4fCm4_of_ne_103 hcache hinit hk (pi1 := pi1) (entries := entries)
      have hm := hMatch.B_eq; simp only [hN, ↓reduceIte] at hm; exact hm.symm.trans (hBE.trans hBs)
    have he1_of (hk : bun.kind ≠ 103) {e1 : Nat} (he1s : (bun.slices.getD 0 default).e1 = e1) : singleEarCount D = e1 := by
      have hN := pf_ne_v4fCm4_of_ne_103 hcache hinit hk (pi1 := pi1) (entries := entries)
      have hm := hMatch.e1_eq; simp only [hN, ↓reduceIte] at hm; exact hm.trans (he1E.trans he1s)
    rcases hfd with rfl | rfl | rfl | rfl
    · obtain ⟨hk, hsz, hB18s, hd2s, he1s, ha0s, he2s, hfl, hfh, hmc, hmp, _, hreg, hdM⟩ := hUnpack hPr.1.1.1.1
      refine ⟨hsz, hd2s, ha0s, hfl, hfh, hmp, by rw [hreg]; decide, fun v hv => ?_, fun _ => ⟨by simp, hmc⟩⟩
      have hd8 : env.p.degDMax = 8 := (congrArg (·.degDMax) hpEq).trans hdM
      rw [hd8]; exact hcap.2.2.2.2.2.2.2 (hBeq_of hk hB18s) (hMatch.e2_eq.trans (he2E.trans he2s)) (he1_of hk he1s) v hv
    · obtain ⟨hk, hsz, hB17s, hd2s, he1s, ha0s, _, hfl, hfh, hmc, hmp, _, hreg, hdM⟩ := hUnpack hPr.1.1.1.2
      refine ⟨hsz, hd2s, ha0s, hfl, hfh, hmp, by rw [hreg]; decide, fun v hv => ?_, fun _ => ⟨by simp, hmc⟩⟩
      have hd9 : env.p.degDMax = 9 := (congrArg (·.degDMax) hpEq).trans hdM
      rw [hd9]; exact hcap.2.2.2.1 (hBeq_of hk hB17s) (he1_of hk he1s) v hv
    · obtain ⟨hk, hsz, hB18s, hd2s, he1s, ha0s, he2s, hfl, hfh, _, hmp, hfc, hreg, hdM⟩ := hUnpack hPr.1.1.2
      refine ⟨hsz, hd2s, ha0s, hfl, hfh, hmp, by rw [hreg]; decide, fun v hv => ?_, fun hf => by omega⟩
      have hd8 : env.p.degDMax = 8 := (congrArg (·.degDMax) hpEq).trans hdM
      rw [hd8]; exact hcap.2.2.2.2.2.2.1 (hBeq_of hk hB18s) (hMatch.e2_eq.trans (he2E.trans he2s)) (he1_of hk he1s) v hv
    · obtain ⟨hk, hsz, hB17s, hd2s, he1s, ha0s, _, hfl, hfh, hmc, hmp, _, hreg, hdM⟩ := hUnpack hPr.1.2
      refine ⟨hsz, hd2s, ha0s, hfl, hfh, hmp, by rw [hreg]; decide, fun v hv => ?_, fun _ => ⟨by simp, hmc⟩⟩
      have hd9 : env.p.degDMax = 9 := (congrArg (·.degDMax) hpEq).trans hdM
      rw [hd9]; exact hcap.2.2.2.1 (hBeq_of hk hB17s) (he1_of hk he1s) v hv
  let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
    (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
  let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
    (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
  let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
    (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
    (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
  let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
  let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
    ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0))
  have hCntEq := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CDsub.val.sCount CDsub.val.c2Count :=
    (hGuards.toAt hMatch ha0).castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
  exact d2_a0_slice_bounds_and_dddOpt hcache hbiK hdBK hB hSliceProp.1 hinit hSlOk D hT hm30
    ec.E CDsub.val hMatch hGuardsAt
    hSliceProp.2.1 hSliceProp.2.2.1 hSliceProp.2.2.2.1 hSliceProp.2.2.2.2.1 hSliceProp.2.2.2.2.2.1
    hSliceProp.2.2.2.2.2.2.1 hSliceProp.2.2.2.2.2.2.2.1
    hBG.1
    (fun j => by
      have h := hBG.2.1 j
      cases hst : CDsub.val.step j <;>
        (have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j = _ := hst;
         rw [hst'] at h; exact h))
    (fun j => by
      have h := hBG.2.2.1 j
      cases hst : CDsub.val.step j <;>
        (have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j = _ := hst;
         rw [hst'] at h; exact h))
    (fun hFac => by
      have hfSl : (bun.slices.getD 0 default).factoredC6 = 1 :=
        (congrArg (·.factoredC6) hpEq).symm.trans hFac
      obtain ⟨_, hmc1⟩ := hSliceProp.2.2.2.2.2.2.2.2 hfSl
      exact hEntSpec (by rw [hmc2E, hmc1]; rfl) hFac)
    (fun j => by
      have h := hBG.2.2.2.2.2.2 j
      cases hst : CDsub.val.step j <;>
        (have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j = _ := hst;
         rw [hst'] at h; exact h))
    hBG.2.2.2.1 hBG.2.2.2.2.1 hBG.2.2.2.2.2.1

set_option maxHeartbeats 800000 in
theorem d2PeelBoxedParams_of_remaining
    (hBoxG : ∀ (fdIdx : Nat) (_hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
      (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
      {pi : Fin 4} {bi : Nat} {cache : K2VerifiedCache}
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (_hLoc : peelBundleLoc fdIdx = some (pi, bi))
      (_hbi : bi < (peelBunPayloads pi).size) (_hpi : bi < (peelPotPayloads pi).size)
      (_hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
      (_hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
      (_hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
      (hConn : DeepGraphConnected D)
      (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4)),
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        env.c.maxC2 = true → CD.c2Count = 1) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        ec.E.survivingShell.card = env.c.K) ∧
      (∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
        (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
        (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
             DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
             orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
            gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
        | _ => True)) :
    ∀ (fdIdx : Nat) (_hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
      (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
      {pi : Fin 4} {bi : Nat} {cache : K2VerifiedCache}
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (_hLoc : peelBundleLoc fdIdx = some (pi, bi))
      (_hbi : bi < (peelBunPayloads pi).size) (_hpi : bi < (peelPotPayloads pi).size)
      (_hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
      (_hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
      (_hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
      (_hSlOk : checkK4OnlineSliceEnv env = true)
      (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
      (hConn : DeepGraphConnected D)
      (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4)),
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
        (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
      let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) :=
  fun fdIdx hfd D hT hm30 {_ _ _} hcache {_ _ _ _} hLoc hbi hpi hdB hdP hB hP
      env pi1 entries hwf hinit hSlOk hEntSpec hchk hMatch hGuards hConn ha0 hNo00Case =>
    d2PeelBoxedParams_of_single_geom fdIdx hfd D hT hm30 hcache hLoc hbi hpi hdB hdP hB hP
      env pi1 entries hwf hinit hSlOk hEntSpec hchk hMatch hGuards hConn ha0 hNo00Case
      (hBoxG fdIdx hfd D hT hm30 hcache hLoc hbi hpi hdB hdP hB hP
        env pi1 entries hwf hinit hchk hMatch hGuards hConn ha0 hNo00Case)

end D2Peel

/-! ## Section 3: `k4A0BundleOk` (#2) Assembler & Tiny `a = 1` Helpers -/

section FinalAssembly

/-- **Task 3 (Master `#2 k4A0BundleOk` Assembler)**:
Wires ALL already-closed engines (`FlowDuality.SliceParams`, `FlowDuality.Cutoffs`,
`FlowDuality.FactoredC6Check`, `FlowDuality.IntCore`, and Task 1 `b16_zero_ear_maxD4_le_one`),
honestly parameterized ONLY over the exact minimal unclosed sub-hypotheses (`hBuild`,
`hBoxCutoffs`, `hCoreExtras`, and `hm30: D.m = 30`). -/
theorem k4A0BundleOk_of_remaining
    (hBoxCutoffs : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
      {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size)
      (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hsi : si < bun.slices.size)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (_hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
      (_hSlOk : checkK4OnlineSliceEnv env = true)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
      (hCoreE : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.ExcisedCoreBlockCover D E)
      (hWF : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
      (hConn : DeepGraphConnected D)
      (_ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
      (box : DomainBox) (_hMem : extractDomainPoint D ∈ box),
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (env.p.reg = 0 →
        (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
        (∀ j : Fin CD.R, match CD.step j with
          | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
          | _ => True)) ∧
      ((materializeK4SliceCert env pi1 entries).maxC2 = true → ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) ∧
      ((materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 → ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5
        | _ => True) ∧
      ((materializeK4SliceCert env pi1 entries).d = 1 →
        ∀ v ∈ DeepSites D, siteDegree D v ≤
          if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) ∧
      ((materializeK4SliceCert env pi1 entries).d = 1 → env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
        DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax))
    (hCoreExtras : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
      {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
      (_hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
      {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size)
      (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hsi : si < bun.slices.size)
      (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
      (_hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
      (_hSlOk : checkK4OnlineSliceEnv env = true)
      (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
      (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
      (hCoreE : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.ExcisedCoreBlockCover D E)
      (hWF : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
      (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
      (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
      (hConn : DeepGraphConnected D)
      (_ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
      (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
        D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
      (box : DomainBox) (_hMem : extractDomainPoint D ∈ box),
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        env.c.maxC2 = true → CD.c2Count = 1) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        E.survivingShell.card = env.c.K) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        ∀ v ∈ DeepSites D, 0 < deepBranchCount D v) ∧
      (∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
        (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
        (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
             DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
             orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
            gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
        | _ => True) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        2 ≤ env.c.fHi →
        ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
          r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
          r.fv = (dddFaces D).card ∧
          r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
          (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
            r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
            r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
            r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
          List.Perm (r.dddFs.toList.map env.faceSlotOf) ((dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
          ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
            (if isXb0 then 2 else 1) ≤ deepDssCount D v →
            (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
              (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
              ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)) ∧
      (env.c.fLo ≤ (dddFaces D).card ∧ (dddFaces D).card ≤ env.c.fHi) ∧
      ((materializeK4SliceCert env pi1 entries).useIntCore = true →
        D.B = 16 → singleEarCount D = 0 → quadCapCount D = 0 ∧ deepCount D ≤ 4) ∧
      (4 < env.p.degDMin → env.c.d = 1 → ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v) ∧
      (env.p.factoredC6 = 1 → env.c.maxC2 = true) ∧
      (∀ v ∈ DeepSites D, 2 ≤ env.c.d → deepBranchCount D v = 0 →
        onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
        (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome)) :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (_hm30 : D.m = 30)
      {pi : Fin 20} {bi si : Nat} {cache : K2VerifiedCache}
      {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
      (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
      (_hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
      (_hB : decodeK4RawBundle rawBun = some bun)
      (_hP : decodeK4Pot rawPot = some pots)
      (_hsi : si < bun.slices.size)
      (box : DomainBox)
      (_hMem : extractDomainPoint D ∈ box)
      (_ha0 : (bun.slices.getD si default).a = 0),
      @K4A0ParamsAt D hT (nkK2Evaluator actualK4_hK2) cache bun
        (bun.slices.getD si default) (pots.getD si default) := by
  intro D hT hm30 pi bi si cache rawBun rawPot bun pots hbi _hpi hdB _hdP hB _hP hsi box hMem ha0Sl env
    pi1 entries hwf hinit hSlOk hcache hEntSpec hchk hMatch hGuards hConn ha0 hNo00Case _hNoP3M29
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  have hGuard := a0SliceParamGuard_of_loc hbi hdB hB hsi
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks.checkA0SliceParamGuard at hGuard
  simp only [ha0Sl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hGuard
  have hCapGe4 : 4 ≤ env.p.degCap := by
    have := hGuard.1.1.2; have hEq := congrArg (·.degCap) hpEq
    simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, hEq] using this
  let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
    (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
  let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
    (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
  let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
    (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
    (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
  let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
  let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
  have hBC := hBoxCutoffs D hT hm30 hcache hbi hdB hB hsi env pi1 entries hinit hSlOk hchk
    ec.E hCoreE hWF hMatch hGuards hConn ha0 hNo00Case box hMem
  have hCE := hCoreExtras D hT hm30 hcache hbi hdB hB hsi env pi1 entries hinit hSlOk hchk
    ec.E hCoreE hWF hMatch hGuards hConn ha0 hNo00Case box hMem
  have hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := fun v hv => by
    by_cases h4 : 4 < env.p.degDMin
    · by_cases hd1 : env.c.d = 1
      · exact hCE.2.2.2.2.2.2.2.2.1 h4 hd1 v hv
      · exact hDegMin_dge2_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch
          (by
            have hdEqS : env.c.d = (bun.slices.getD si default).d := hwfF.2.2.2.2.2.2.2.2.1
            have hmd : deepCount D = env.c.d := hMatch.d_eq
            have hcard : (DeepSites D).card = deepCount D := DeepSites_card D
            have hposD : 0 < (DeepSites D).card := Finset.card_pos.mpr ⟨v, hv⟩
            omega) h4 v hv
    · have h4d : 4 ≤ siteDegree D v := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DeepSites_subset_interior D hv); omega
  have hDegMaxLt : 0 < env.p.degDMax → env.p.degDMax < env.p.degCap →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun hpos hlt v hv => by
    have hmin := hDegMax_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch hpos hlt v hv
    have hBi := (allIdx_iff _ _).mp (DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.all_20_degMax_profile_ok pi) bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
    have hPr := (allIdx_iff _ _).mp hBi si hsi
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.checkDegMaxSliceProfile at hPr
    have h1 : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
    have h2 : env.p.degCap = (bun.slices.getD si default).degCap := congrArg (·.degCap) hpEq
    have hcond : (!(decide (0 < (bun.slices.getD si default).degDMax) &&
        decide ((bun.slices.getD si default).degDMax < (bun.slices.getD si default).degCap))) = false := by
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_assoc] at hPr
    have h7 := hPr.2.2.2.1
    have h8 := hPr.2.2.2.2.1
    omega
  have hDegMaxIc : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax := fun hIc hpos v hv => by
    by_cases hlt : env.p.degDMax < env.p.degCap
    · exact hDegMaxLt hpos hlt v hv
    · exact hBC.2.2.2.2.2.2.2 hIc hpos (by omega) v hv
  have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
    ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0))
  have hCntEq := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
  have hCDcnt := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
  have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count :=
    (hGuards.toAt hMatch ha0).castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
  have hIcPerm := fun (hIc : (materializeK4SliceCert env pi1 entries).useIntCore = true) =>
    intCore_perm_and_dddOpt_of_shard_and_cover hcache hbi hdB hB hsi hinit hSlOk
      D hT hm30 ec.E CD hMatch hGuardsAt
      hCE.2.2.2.2.2.2.1.1 hCE.2.2.2.2.2.2.1.2 hDegMin (hDegMaxIc hIc)
      (fun hIc' _ hmc => hCE.1 hIc' hmc) hCE.2.1
      (fun hIc' _ hB16 hE10 _ => b16_zero_ear_maxD4_le_one D hT hm30 hB16 hE10
        (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).1 (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).2)
      hCE.2.2.2.1 hCE.2.2.1
  exact ⟨⟨hBC.1,
    fun hr => ⟨(hBC.2.2.1 hr).1, fun j => by
      have h := (hBC.2.2.1 hr).2 j
      cases hst : CD.step j <;>
        (have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
            (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
         rw [hst'] at h; exact h)⟩,
    fun j => by
      have h := hBC.2.1 j
      cases hst : CD.step j <;>
        (have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
            (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
         rw [hst'] at h; exact h),
    fun j => by
      cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
      | false =>
        have h := doublePocket_g_le_of_maxC2_false CD (env := env) hGuardsAt.c2_zero hmc j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          rw [hst] at h; exact ⟨h.1, h.2.1, by split_ifs with hp; exact h.2.2 hp; omega⟩
      | true =>
        by_cases hmp0 : env.p.maxMp = 0
        · have h := doublePocket_g_le_of_maxMp_zero CD hmp0 (fun j' => by
            have h0 := hBC.2.2.2.1 hmc j'
            cases hst' : CD.step j' <;>
              (have h1 : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
                  (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j' = _ := hst'
               rw [h1] at h0; exact h0)) j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => rw [hst] at h; simp [hmp0] at h ⊢; exact ⟨h.1, h.2, by omega⟩
        · have hMpPr := DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.maxMp_profile_of_loc hbi hdB hB hsi
          unfold DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs.checkMaxMpProfile at hMpPr
          have h1 : env.p.maxMp = (bun.slices.getD si default).maxMp := congrArg (·.maxMp) hpEq
          have hne : ((bun.slices.getD si default).maxMp == 0) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_assoc] at hMpPr
          have hmp5 : env.p.maxMp = 5 := h1.trans hMpPr.2.2.2.2.2.2.2.2.2.1
          have h := hBC.2.2.2.1 hmc j
          have h5 := hBC.2.2.2.2.1 hmc hmp5 j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => trivial
          | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
            have hst' : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
                (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j = _ := hst
            rw [hst'] at h h5; simp only [hmp5, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte]
            exact ⟨h.1, h.2, h5⟩,
    fun v hv => ⟨hDegMin v hv,
      fun hd2 => by
        rcases hGuard.1.2 with hnd2 | hle
        · exfalso; have hdEq : env.c.d = (bun.slices.getD si default).d := hwfF.2.2.2.2.2.2.2.2.1; change 2 ≤ env.c.d at hd2; exact (of_decide_eq_false hnd2) (by omega)
        · have h1 := congrArg (·.degDMin) hpEq; have h2 := congrArg (·.degCap) hpEq
          simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams, h1, h2] using hle,
      hCapGe4,
      fun hpos => by
        by_cases hlt : env.p.degDMax < env.p.degCap
        · exact (min_le_left _ _).trans (hDegMaxLt hpos hlt v hv)
        · exact (min_le_right _ _).trans (by omega),
      fun hd1 => hBC.2.2.2.2.2.1 hd1 v hv,
      fun hd1 hp => hBC.2.2.2.2.2.2.1 hd1 hp v hv,
      fun hd2 hb0 => hCE.2.2.2.2.2.2.2.2.2.2 v hv hd2 hb0⟩,
    fun hFac j => by
      have h := fc6_weights_ok_of_check_and_build hcache hinit
        (fc6SliceOpt_of_loc hbi hdB hB hsi)
        (hEntSpec (hCE.2.2.2.2.2.2.2.2.2.1 hFac) hFac) ec.E CD
        (fun j' => by
          have hd := hCE.2.2.2.2.1 j'
          cases hst' : CD.step j' <;>
            (have h1 : (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF
                (noP3_survivingPureShell_of_m30 D hT hm30 ec.E) hNo00Case).val.step j' = _ := hst'
             rw [h1] at hd; exact hd)) hFac j
      cases hst : CD.step j <;> simp only [hst] at h ⊢; exact h,
    fun hIc => by
      by_cases hf2 : 2 ≤ env.c.fHi
      · exact hCE.2.2.2.2.2.1 hIc hf2
      · obtain ⟨r, e, hmem, hfv, hne, hv, hddd, hmt⟩ :=
          (intCore_domain_eq_of_f_le_one hcache hbi hdB hB hsi hinit hSlOk (by omega)
            D hT hm30 ec.E CD hMatch hGuardsAt
            hCE.2.2.2.2.2.2.1.1 hCE.2.2.2.2.2.2.1.2 hDegMin (hDegMaxIc hIc)
            (fun hIc' _ hmc => hCE.1 hIc' hmc) hCE.2.1
            (fun hIc' _ hB16 hE10 _ => b16_zero_ear_maxD4_le_one D hT hm30 hB16 hE10
              (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).1 (hCE.2.2.2.2.2.2.2.1 hIc' hB16 hE10).2)
            hCE.2.2.2.1 hCE.2.2.1).1 hIc
        exact ⟨r, e, hmem, hfv, hne, hv, List.Perm.of_eq hddd, hmt⟩⟩,
    fun hIc => (hIcPerm hIc).2 hIc⟩

/-- **Task 3A — `a = 1, fd[215, 220]` `maxD4 = 1` Closure** (directly via
`FlowDuality.IntCore.maxD4_one_d2_of_cover`!). -/
theorem a1_fd215_220_maxD4_one_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2 : deepCount D = 2) (he2 : quadCapCount D = 0)
    (hBe1 : (D.B = 17 ∧ singleEarCount D = 1) ∨ (D.B = 18 ∧ singleEarCount D = 0)) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 :=
  maxD4_one_d2_of_cover D hT hm30 hd2 he2
    (hBe1.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl))

/-- **Task 3B — `a = 1, d = 1, fd[199][3]` `siteDegree ≤ 9` Closure** (`BFull = 17, e1 ≤ 1`). -/
theorem a1_d1_fd199_3_deg_le_nine
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (he1 : singleEarCount D ≤ 1) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ 9 :=
  DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.a1_d1_fd197_3_deg_le_nine D hT hm30 hB17 he1

/-- **Task 3C — `a = 1, d = 1, fd[196][6]` `siteDegree ≤ 8` Closure when `e1 = 1`** (`BFull = 17, e1 = 1`). -/
theorem a1_d1_fd196_6_deg_le_eight_of_e1_one
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB17 : D.B = 17) (he1 : singleEarCount D = 1) :
    ∀ v ∈ DeepSites D, siteDegree D v ≤ 8 := fun v hv =>
  (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 he1 v hv

/-- **Task 3D — `K4LeafKindMatchesCert` Dispatcher for `a = 1`**. -/
theorem a1_leafKind_of_deg_eq (D : RadialStrictVoronoiCover 30 radius) {cert : K4SliceCert}
    (h : (cert.kind ≠ .v4fCm4 ∧ ∀ x ∈ attachedLeafSites D, fanDegree D x = 2) ∨
         (cert.kind = .v4fCm4 ∧ singleEarCount D = cert.e1 ∧ ∀ x ∈ attachedLeafSites D, fanDegree D x = 3) ∨
         (cert.kind = .v4fCm4 ∧ singleEarCount D = cert.e1 + 1 ∧ ∀ x ∈ attachedLeafSites D, fanDegree D x = 1)) :
    K4LeafKindMatchesCert D cert := by
  rcases h with ⟨hn, h2⟩ | ⟨hc, he, h3⟩ | ⟨hc, he, h1⟩
  · exact k4LeafKindMatchesCert_of_leaf4 D hn h2
  · exact k4LeafKindMatchesCert_of_cm4Deg5 D hc he h3
  · exact k4LeafKindMatchesCert_of_cm4Ear D hc he h1

end FinalAssembly

end DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
