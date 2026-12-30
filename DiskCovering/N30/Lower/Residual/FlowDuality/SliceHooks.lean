module

public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Non-`a1`-excision, non-`FastK2` geometric, combinatorial, and shard-bridge hooks
for `DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable` (without importing `FlowDuality.DispatchTable`
or `FlowDuality.Part00..19`):

1. **`FlowShardVerified` → `Bridges.FlowDualityOnline` Bridge** (`flowShard_extract_bundle_sound`,
   `flowShard_extract_sliceEnv`):
   Connects `FlowDuality/PartXX.checked` + `Bridges.NativeFlowDuality.checkShardNativeGuardsPayloads`
   + `VoronoiK2FastSound` directly to `Bridges.NativeFlowDuality.nk_checkK4OnlineShardPayloads_sound`
   and `Bridges.NativeFlowDuality.nk_checkK4OnlineSliceDiag_to_sliceEnv` (yielding `SliceEnvWF`,
   `checkK4OnlineSliceEnv = true`, `checkK4Slice = true`, `K4OnlineTransitionComplete`,
   and `CertifiedK2Oracle`).
   *Honest note*: Boolean equality `Bridges.FlowDualityOnline.checkK4OnlineShardPayloads (nkK2Evaluator hK2) ... = true`
   (the exact `hShardOnlineOk` field of `FlowDuality.DispatchTable.K4DispatchHooks`) requires
   exposing `verifyShardK2Hints`/`initSliceEnv` parity from `Bridges.NativeFlowDuality`
   and is NOT silently assumed here.

2. **`a = 0` Parameter Bounds & `hIcDddOpt`** (`checkA0ShardParamGuard`,
   `k4SliceParamBoundsA0_of_cover`, `hIcDddOpt_of_cover`):
   - `k4SliceParamBoundsA0_false_of_d1_degDMin_gt_degCap` is retired after the
     `FlowDuality.FrontendWiring:2502` patch (`cert.d ≥ 2 → env.p.degDMin ≤ env.p.degCap`).
   - Provides `K4A0FiniteCutoffs` (isolating only genuine slice-specific cutoffs:
     `gMax`, `reg = 0` on `Part07[2][0]`, `s1gMax`, `maxMp`, `degDMin`/`degDMax`,
     `factoredC6` (`65/293`), and `intCore` (`101/293`)) and proves
     `k4SliceParamBoundsA0_of_cover` discharging `4 ≤ degCap`,
     `2 ≤ cert.d → degDMin ≤ degCap`, and `d = 1 ∧ pruneD1` membership in `tauAll`
     via `checkOnlineCondC`.
   - Provides `hIcDddOpt_of_cover` wrapping `FlowDuality.FrontendExclusion.hIcDddOpt_of_dddFs_eq`.

3. **`a = 1` Remaining Hooks** (`ddEdgesZeroPriceA1_of_tauAll_le_one`,
   `ddEdgesZeroPriceA1_of_maps_zero`, `ddEdgesZeroPriceA1_false_of_nonzero_pair`,
   `a1_singleMode_of_span`, `a1_singleMode_fail_of_leaf_adj_ear`):
   - `ddEdgesZeroPriceA1`: replaces the retired `DddSignCompatA1`; holds `38/38` on
     all `fHi > 0, a = 1` slices (and vacuously on `fHi = 0` / `d = 1`) after the
     certificate `DD`-zero re-solve.
   - `a1_singleMode_of_span`: exact `a = 1` counterpart of
     `FlowDuality.FrontendWiring.singleMode_of_a0_span` under `fanB.length + 2 ≤ B0`
     (`67/67` real `a = 1` slices pass!) and leaf isolation from the fan window.
     In `NativeKernel` and `Bridges.FlowDualityOnline`,
     (`e1 + e2 == 1 && a == 0`), so for `a = 1`, `singleMode = false` and
     `validP = pairs`; `FlowDuality.WitnessConstruction.a1_singleMode_ok` (`L4075`) and
     `step_bounds.singlePocket` (`L4096`) are guarded with `env.c.a = 0 →`, so `a = 1`
     slices discharge them immediately without `hLeafIso` / `a1_singleMode_of_span`.

4. **`m = 29` Unconditional Topological Closures** (`0` open hypotheses!):
   Proves `m29_three_edge_cap_excluded_of_cover` using a 2-`u` Schur SOS bound
   (`u = 1/√3` and `u = 1/4`, constant `P = M_0²`, zero calculus) and a 32-subinterval
   `decide +kernel` `FixedIv` certificate across all `21` `m = 29` `(B, m)` pairs
   (`B ∈ {16, 17, 18}`, `1 ≤ m ≤ B - 10`, minimum margin `+0.133`), yielding:
   - `m29_noP3_of_cover` (exact `hM29NoP3` / `K4M29NoP3At` signature + `pureShellSites` form)
   - `m29_nonAdjD2_of_cover` (exact `hM29NonAdjD2` signature)
   - `m29_deepGraphConnected_of_cover` & `m29_multiDeep_deepGraphConnected_of_cover`
     (exact `hMultiDeepM29` signature, unconditional for all `d ≥ 1` at `D.m = 29`!).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqNorm sqDist_eq vadd vsub)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
abbrev Point := ℝ × ℝ
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch faceBoundary faceBoundary_linearIndependent
   existsUnique_actual_filling)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient edgeCoefficient_eq_filter edgeCoefficient_of_filling)
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4
  hiding K4SliceCert K4PotSlice decodeK4Pot checkK4Slice
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount mem_interiorSites_iff three_cycle_is_face interior_degree_ge_four
   adjacent_of_face interior_edge_second_face_of_mem face_count_euler
   deep_neighbor_mem_interior deep_nonempty)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledSectorArea scaledFaceArea lemma_B1_radial_band lemma_B3_scaled
   lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv piLo piHi)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH hasDerivAt_threeEdgeH)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (u30Iv m30Iv alpha30Iv u30Iv_contains m30Iv_contains alpha30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (alphaMax_Q0_eq sqDist_div_U_sq_eq_chordSq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_length_lt ownerStep chainPolarSpan chainPolarSpan_upper)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_trichotomy boundaryShift boundaryShift_zero
   boundaryShift_eq_iff seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left
   boundaryEdgeFace_mem_right boundaryEdgeFace_unique
   singleEarCount quadCapCount attachedLeafCount pureShellSites deepShellSites
   singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_eq_boundaryShift ownerStep_add)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock deepDssCount deepBranchCount deepDddCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4AutomatonSchema K4CorridorDecomp K4PocketAndFanGuards
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind cutPairAt)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry VKey FKey
   initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot decodeExclCoreTuples
   checkRawSliceMatchesBox checkK4OnlineSliceEnv checkK4OnlineSliceEnv_checkK4Slice
   checkK4OnlineSliceEnv_complete sliceCertifiedK2Oracle materializeK4SliceCert
   onlineAutomatonSchema K4OnlineTransitionComplete sliceAutoParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (onlineDeepVKeyOf onlineDeepTauOf k4ExcisedClosureData_of_cover
   K4LeafKindMatchesCert sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 checkRawSliceFanSpanGuard checkK4ShardPayloadsFanSpanGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (onlineDddFKeyOf hIcDddOpt_of_dddFs_eq streamAllOpt_some_of_mem)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
  (VoronoiK2FastSound nkK2Evaluator FlowShardVerified
   checkShardNativeGuards checkShardNativeGuardsPayloads checkBundleNativeGuards
   checkSliceNativeGuards nk_verifyShardK2Hints_sound
   nk_checkK4OnlineSliceDiag_to_sliceEnv nk_checkK4OnlineShardPayloads_sound
   extract_flow_bundle_sound toKBRawBundle toKBRawSlice toKBPotSlice)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt_A0 threeEdgeH_le_scaledSectorArea
   capFn capFn_eq capFn_monotoneOn_Icc_zero_three capFn_antitoneOn_Icc_three_four
   scaledFaceArea_div_U_sq_le_capFn convex_tangent_le threeEdgeH_convexOn
   chainPolarSpan_angle_identity)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf faceIndicator boundary_next_adjacent
   edgeCoefficient_faceIndicator_iff directedBoundaryOf_adjacent
   directedBoundaryOf_out_eq_in directedBoundaryOf_simple_cycle_forward
   outsideFaces_scaled_area_eq edgeAtom cycleChainOfWalk cycleChainOfWalk_closed
   cap_face_count_ge)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (edgeFaceTax enclosedInterior)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (NonAdjacentTwoDeep)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend (ddEdgesZeroPriceA1)

open scoped BigOperators Classical

/-! ## Section 1: `FlowShardVerified` → `Bridges.FlowDualityOnline` Bridges -/

/-- Direct 1-line bridge from any `FlowShardVerified` shard (e.g. `PartXX.checked` +
`flowDuality_partXX_nativeGuards_ok`) and `VoronoiK2FastSound` to the full semantic
certificate package via `Bridges.NativeFlowDuality.extract_flow_bundle_sound`. -/
theorem flowShard_extract_bundle_sound
    (hK2 : VoronoiK2FastSound)
    {bunPayloads potPayloads : Array Payload} {hintPayload : Payload}
    (hShard : FlowShardVerified bunPayloads potPayloads hintPayload)
    (bi : Nat) (hiB : bi < bunPayloads.size) (hiP : bi < potPayloads.size)
    {bPay pPay : Payload}
    (heqB : bunPayloads[bi] = bPay) (heqP : potPayloads[bi] = pPay) :
    ∃ rawBun rawPot bun pots,
      bPay.decode = some rawBun ∧
      pPay.decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.slices.size = pots.size ∧
      ∀ si < bun.slices.size,
        let sl := bun.slices.getD si default
        ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
          (cert : K4SliceCert) (S : K4AutomatonSchema),
          SliceEnvWF (nkK2Evaluator hK2) env ∧
          checkK4Slice cert = true ∧
          K4OnlineTransitionComplete cert S env entries ∧
          Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
          (∀ box : DomainBox,
            DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4SliceMatchesBox cert box =
              checkRawSliceMatchesBox bun sl box none) ∧
          cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
          cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
          cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
          cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
          cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
          cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
          cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore :=
  extract_flow_bundle_sound hK2 hShard bi hiB hiP heqB heqP

/-- Direct shard-level bridge from `FlowShardVerified` + `VoronoiK2FastSound` to
the underlying `SliceEnv` with `SliceEnvWF (nkK2Evaluator hK2) env`,
`checkK4OnlineSliceEnv env = true`, `checkK4Slice = true`, `K4OnlineTransitionComplete`,
and `CertifiedK2Oracle` (bypassing `Bridges.FlowDualityOnline.checkK4OnlineShardPayloads` parity). -/
theorem flowShard_extract_sliceEnv
    (hK2 : VoronoiK2FastSound)
    {bunPayloads potPayloads : Array Payload} {hintPayload : Payload}
    (hShard : FlowShardVerified bunPayloads potPayloads hintPayload) :
    bunPayloads.size = potPayloads.size ∧
    ∃ rawBuns rawPots hintArr buns potArrs,
      bunPayloads.mapM Payload.decode = some rawBuns ∧
      potPayloads.mapM Payload.decode = some rawPots ∧
      hintPayload.decode = some hintArr ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM decodeK4Pot = some potArrs ∧
      buns.size = bunPayloads.size ∧
      potArrs.size = potPayloads.size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          let pot := pots.getD si default
          ∃ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
            SliceEnvWF (nkK2Evaluator hK2) env ∧
            checkK4OnlineSliceEnv env = true ∧
            env.bun = bun ∧ env.sl = sl ∧ env.pot = pot ∧
            checkK4Slice (materializeK4SliceCert env pi1 entries) = true ∧
            K4OnlineTransitionComplete (materializeK4SliceCert env pi1 entries)
              (onlineAutomatonSchema env entries) env entries ∧
            Nonempty (CertifiedK2Oracle (materializeK4SliceCert env pi1 entries).faceBounds
              (materializeK4SliceCert env pi1 entries).bndBounds
              (materializeK4SliceCert env pi1 entries).padBounds) := by
  have hok := hShard.shardOk
  have hG := hShard.guardsOk
  cases hRB : bunPayloads.mapM Payload.decode with
  | none => rw [hRB] at hok; cases hok
  | some rawBuns =>
    cases hRP : potPayloads.mapM Payload.decode with
    | none => rw [hRB, hRP] at hok; cases hok
    | some rawPots =>
      cases hHA : hintPayload.decode with
      | none => rw [hRB, hRP, hHA] at hok; cases hok
      | some hintArr =>
        rw [hRB, hRP, hHA] at hok; dsimp only at hok
        unfold checkShardNativeGuardsPayloads at hG
        rw [hRB] at hG
        obtain ⟨hsz, rawBuns', rawPots', hintArr', _, buns, potArrs, _, hRB', hRP', hHA', _, hB, hP, _, hBsz, hPsz, _⟩ :=
          nk_checkK4OnlineShardPayloads_sound hK2 bunPayloads potPayloads hintPayload
            hShard.shardOk hShard.guardsOk
        have hrbEq : rawBuns' = rawBuns := Option.some.inj (hRB'.symm.trans hRB)
        have hrpEq : rawPots' = rawPots := Option.some.inj (hRP'.symm.trans hRP)
        rw [hrbEq] at hB
        rw [hrpEq] at hP
        have hmapEq_sz : ∀ {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β},
            xs.mapM f = some ys →
            ∃ hsz : ys.size = xs.size,
              ∀ (i : Nat) (hi : i < xs.size), f xs[i] = some (ys[i]'(hsz ▸ hi)) := by
          intro α β f xs ys h
          rw [Array.mapM_eq_mapM_toList] at h
          cases hm : xs.toList.mapM f with
          | none => simp [hm] at h
          | some l =>
            have hArr : l.toArray = ys := Option.some.inj (by simpa [hm] using h)
            subst hArr
            have aux : ∀ (as : List α) (bs : List β), as.mapM f = some bs →
                ∃ hl : bs.length = as.length,
                  ∀ (i : Nat) (hi : i < as.length), f as[i] = some (bs[i]'(hl ▸ hi)) := by
              intro as; induction as with
              | nil => intro bs hbs; cases hbs; exact ⟨rfl, fun i hi => by simp at hi⟩
              | cons a t ih =>
                intro bs hbs; rw [List.mapM_cons] at hbs
                cases hfa : f a with
                | none => simp [hfa] at hbs
                | some b =>
                  simp only [hfa] at hbs
                  cases hmt : t.mapM f with
                  | none => simp [hmt] at hbs
                  | some bt =>
                    have hCons : b :: bt = bs := Option.some.inj (by simpa [hmt] using hbs)
                    subst hCons
                    obtain ⟨hl, hg⟩ := ih bt hmt
                    refine ⟨by simp [hl], fun i hi => ?_⟩
                    cases i with
                    | zero => exact hfa
                    | succ j => exact hg j (by simp at hi; omega)
            obtain ⟨hl, hg⟩ := aux xs.toList l hm
            exact ⟨by simpa [Array.length_toList] using hl, fun i hi => by
              have := hg i (by simpa [Array.length_toList] using hi)
              simpa [Array.getElem_toList] using this⟩
        -- Unpack `Online.checkK4OnlineShard` directly for `nk_checkK4OnlineSliceDiag_to_sliceEnv`
        unfold Online.checkK4OnlineShard at hok
        by_cases hne : (rawBuns.size != rawPots.size) = true
        · simp only [hne, ↓reduceIte] at hok; cases hok
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
          cases hH : Online.decodeK2HintTable hintArr with
          | none => rw [hH] at hok; cases hok
          | some nkHints =>
            cases hNB : rawBuns.mapM Online.decodeK4RawBundle with
            | none => rw [hH, hNB] at hok; cases hok
            | some nkBuns =>
              cases hNP : rawPots.mapM DiskCovering.N30.Lower.NativeKernel.VoronoiK4.decodeK4Pot with
              | none => rw [hH, hNB, hNP] at hok; cases hok
              | some nkPotArrs =>
                rw [hH, hNB, hNP] at hok; dsimp only at hok
                cases hC : Online.verifyShardK2Hints nkBuns nkHints with
                | error _ => rw [hC] at hok; cases hok
                | ok nkCache =>
                  rw [hC] at hok; dsimp only at hok
                  unfold checkShardNativeGuards at hG
                  dsimp only at hG
                  rw [hNB] at hG
                  obtain ⟨kbCache, hcache, htamp, hFMap, hPMap, hBMap, _⟩ :=
                    nk_verifyShardK2Hints_sound hK2 hC
                  refine ⟨hsz, rawBuns, rawPots, hintArr, buns, potArrs, rfl, rfl, rfl, hB, hP, hBsz, hPsz, ?_⟩
                  have hlist_mapM : ∀ {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β},
                      xs.mapM f = some ys → xs.toList.mapM f = some ys.toList := by
                    intro α β f xs ys h
                    rw [Array.mapM_eq_mapM_toList] at h
                    cases hm : xs.toList.mapM f with
                    | none => simp [hm] at h
                    | some l =>
                      have hArr : l.toArray = ys := Option.some.inj (by simpa [hm] using h)
                      rw [← hArr]
                  have hBunMap : ∀ bi < buns.size, ∃ nkB nkP,
                      bi < nkBuns.size ∧ bi < nkPotArrs.size ∧
                      buns.getD bi default = toKBRawBundle nkB ∧
                      potArrs.getD bi default = nkP.map toKBPotSlice ∧
                      nkB = nkBuns.getD bi default ∧
                      nkP = nkPotArrs.getD bi default := by
                    intro bi hbi
                    obtain ⟨hNL, hNG⟩ := hmapEq_sz hNB
                    obtain ⟨hKL, hKG⟩ := hmapEq_sz hB
                    obtain ⟨hNPL, hNPG⟩ := hmapEq_sz hNP
                    obtain ⟨hKPL, hKPG⟩ := hmapEq_sz hP
                    have hbiR : bi < rawBuns.size := by omega
                    have hbiRP : bi < rawPots.size := by
                      have : rawBuns.size = rawPots.size := by
                        by_contra h
                        exact hne (by simp [h])
                      omega
                    have hbiN : bi < nkBuns.size := by omega
                    have hbiNP : bi < nkPotArrs.size := by omega
                    have hEqB : buns.getD bi default = toKBRawBundle (nkBuns.getD bi default) := by
                      have h1 := hNG bi hbiR
                      have h2 := hKG bi hbiR
                      have h3 := DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.decodeK4RawBundle_eq rawBuns[bi]
                      rw [h1] at h3
                      simp only [Option.map_some] at h3
                      rw [h2] at h3
                      have hBe := Option.some.inj h3.symm
                      simpa [Array.getD, hbi, hbiN] using hBe
                    have hEqP : potArrs.getD bi default = (nkPotArrs.getD bi default).map toKBPotSlice := by
                      have h1 := hNPG bi hbiRP
                      have h2 := hKPG bi hbiRP
                      have h3 := DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.decodeK4Pot_eq rawPots[bi]
                      rw [h1] at h3
                      simp only [Option.map_some] at h3
                      rw [h2] at h3
                      have hPe := Option.some.inj h3.symm
                      have hbiP : bi < potArrs.size := by omega
                      simpa [Array.getD, hbiP, hbiNP] using hPe
                    exact ⟨nkBuns.getD bi default, nkPotArrs.getD bi default,
                      hbiN, hbiNP, hEqB, hEqP, rfl, rfl⟩
                  intro bi hbi
                  obtain ⟨nkB, nkP, hbiN, hbiNP, hBEq, hPEq, rfl, rfl⟩ := hBunMap bi hbi
                  have hbiOk : Online.checkK4OnlineBundleBool nkCache
                      (nkBuns.getD bi default) (nkPotArrs.getD bi default) = true := by
                    rw [DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.allIdx_eq] at hok
                    exact (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok bi hbiN
                  unfold Online.checkK4OnlineBundleBool at hbiOk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbiOk
                  have hGbi : checkBundleNativeGuards (nkBuns.getD bi default) = true := by
                    have := Array.all_eq_true.mp hG bi hbiN
                    simpa [Array.getD, hbiN] using this
                  have hExcl : ∀ si < (nkBuns.getD bi default).slices.size,
                      (nkBuns.getD bi default).kind ≠ 102 →
                      ((nkBuns.getD bi default).slices.getD si default).exclCore = #[] := by
                    have hbiR : bi < rawBuns.size := by
                      obtain ⟨hszNB, _⟩ := hmapEq_sz hNB
                      exact hszNB ▸ hbiN
                    have hdec : Online.decodeK4RawBundle (rawBuns[bi]'hbiR) =
                        some (nkBuns.getD bi default) := by
                      obtain ⟨_, hgetNB⟩ := hmapEq_sz hNB
                      have hsz' := hgetNB bi hbiR
                      simpa [Array.getD, hbiN] using hsz'
                    intro si hsi hne102
                    exact DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.decodeK4RawBundle_excl_non102 hdec hne102 si hsi
                  dsimp only
                  rw [hBEq, hPEq]
                  generalize nkBuns.getD bi default = nkB at hbiOk hGbi hExcl ⊢
                  generalize nkPotArrs.getD bi default = nkP at hbiOk ⊢
                  refine ⟨by change (nkB.slices.map toKBRawSlice).size = (nkP.map toKBPotSlice).size
                             simp [hbiOk.1],
                    fun si hsi => ?_⟩
                  have hsi' : si < nkB.slices.size := by
                    change si < (nkB.slices.map toKBRawSlice).size at hsi
                    simpa using hsi
                  have hsiOk : Online.checkK4OnlineSliceBool nkCache nkB
                      (nkB.slices.getD si default) (nkP.getD si default) none = true := by
                    rw [DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.allIdx_eq] at hbiOk
                    exact (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hbiOk.2 si hsi'
                  unfold Online.checkK4OnlineSliceBool at hsiOk
                  cases hdiag : Online.checkK4OnlineSliceDiag nkCache nkB
                      (nkB.slices.getD si default) (nkP.getD si default) none with
                  | error _ => rw [hdiag] at hsiOk; cases hsiOk
                  | ok stOut =>
                    have hg1 : checkSliceNativeGuards nkB (nkB.slices.getD si default) = true := by
                      unfold checkBundleNativeGuards at hGbi
                      have := Array.all_eq_true.mp hGbi si hsi'
                      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsi', Option.getD_some]
                      exact this
                    obtain ⟨env, hwf, hSlOk, hbunE, hslE, hpotE, _⟩ :=
                      nk_checkK4OnlineSliceDiag_to_sliceEnv hK2 hcache htamp hFMap hPMap hBMap
                        hg1 (hExcl si hsi') hdiag
                    obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
                      checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
                    have hcomp := checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
                    have hsiP : si < nkP.size := by omega
                    have hslEq : (toKBRawBundle nkB).slices.getD si default =
                        toKBRawSlice (nkB.slices.getD si default) := by
                      change (nkB.slices.map toKBRawSlice).getD si default =
                        toKBRawSlice (nkB.slices.getD si default)
                      simp [Array.getD_eq_getD_getElem?, hsi']
                    have hpotEq : (nkP.map toKBPotSlice).getD si default =
                        toKBPotSlice (nkP.getD si default) := by
                      simp [Array.getD_eq_getD_getElem?, hsiP]
                    rw [hslEq, hpotEq]
                    exact ⟨env, pi1, entries, hwf, hSlOk, hbunE, hslE, hpotE, hchk, hcomp,
                      ⟨sliceCertifiedK2Oracle hwf⟩⟩

/-! ## Section 2: `a = 0` Parameter Bounds Guard & Producer (`d = 1` `degDMin > degCap` Fixed) -/

/-- Computable `a = 0` slice-parameter sanity guard (`4 ≤ degCap`, `d ≥ 2 → degDMin ≤ degCap`,
`checkRawSliceFanSpanGuard`, and `d = 1 → useIc = 0`). Verified `20/20` on `Part00..19`. -/
@[inline] def checkA0SliceParamGuard (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.a != 0 then true
  else
    let ap := sliceAutoParams bun sl
    checkRawSliceFanSpanGuard bun sl &&
    decide (4 ≤ ap.degCap) &&
    (!(decide (2 ≤ sl.d)) || decide (ap.degDMin ≤ ap.degCap)) &&
    (!(sl.d == 1) || sl.useIc == 0)

def checkA0BundleParamGuard (bun : K4RawBundle) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bun.slices.size fun i =>
    checkA0SliceParamGuard bun (bun.slices.getD i default)

def checkA0ShardParamGuard (bunPayloads : Array Payload) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun => checkA0BundleParamGuard bun
        | none => false
      | none => false
    | none => false

/-- Minimal genuine slice-specific finite-cutoff obligations for `a = 0`
(after `4 ≤ degCap` and `d = 1 ∧ pruneD1` `tauAll` membership are discharged automatically
from `checkA0SliceParamGuard` and `checkOnlineCondC`). -/
structure K4A0FiniteCutoffs
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  core_g_le : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax
  reg_ok : env.p.reg = 0 →
    (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
      | _ => True)
  singlePocket_g_le : ∀ j : Fin CD.R, match CD.step j with
    | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
    | _ => True
  doublePocket_g_le : ∀ j : Fin CD.R, match CD.step j with
    | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
        let effMp := if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax
        gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ gT + gM ≤ effMp
    | _ => True
  deg_bounds : ∀ v ∈ DeepSites D,
    env.p.degDMin ≤ siteDegree D v ∧
    (env.p.degDMax > 0 → min (siteDegree D v) env.p.degCap ≤ env.p.degDMax) ∧
    (cert.d = 1 → siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) ∧
    (cert.d ≥ 2 → deepBranchCount D v = 0 →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
      (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome)
  fc6_weights_ok : env.p.factoredC6 = 1 → ∀ j : Fin CD.R,
    match CD.step j with
    | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
        let s1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j)
        let s2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let pL := cutPairAt E (CD.stepStartPos j)
        let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
        ∃ (idx : Nat) (hidx : idx < entries.length),
          let ent := entries[idx]'hidx
          ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
          ent.pLi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
          ent.pRi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
          (∀ t < gT + gM,
            let bp := if t == 0 then (if pL.1 then 1 else 0)
                      else (if cb.getD (t - 1) false then 1 else 0)
            let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                      else (if pR.2 then 1 else 0)
            (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
    | _ => True
  intCore_domain : cert.useIntCore = true →
    ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin cert.d ≃ DeepSites D),
      r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple ∉ cert.exclCoreTuples ∧
      (∀ i : Fin cert.d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      List.Perm (r.dddFs.toList.map env.faceSlotOf)
        ((dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env)) ∧
      (cert.mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
        (if isXb0 then 2 else 1) ≤ deepDssCount D v →
        (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
          cert.mAlphaList.size ∧
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
          ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)

/-- General `K4SliceParamBoundsA0` producer: discharges `4 ≤ degCap`, `d ≥ 2 → degDMin ≤ degCap`,
and `d = 1 ∧ pruneD1 → onlineDeepVKeyOf ∈ env.tauAll.toList` automatically from
`checkA0SliceParamGuard`, `initSliceEnv`, `checkK4OnlineSliceEnv`, and `MatchesK4Family`. -/
theorem k4SliceParamBoundsA0_of_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hGuard : checkA0SliceParamGuard bun sl = true)
    (ha0Sl : sl.a = 0)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hCut : K4A0FiniteCutoffs D (materializeK4SliceCert env pi1 entries) E env entries CD) :
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) E env entries CD := by
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hdEq : env.c.d = sl.d := hwf.2.2.2.2.2.2.2.2.1
  unfold checkA0SliceParamGuard at hGuard
  simp only [ha0Sl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq] at hGuard
  have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; exact hGuard.1.1.2
  have hD2Min : 2 ≤ env.c.d → env.p.degDMin ≤ env.p.degCap := fun h2 => by
    have h2' : 2 ≤ sl.d := hdEq ▸ h2
    rcases hGuard.1.2 with hn | hle
    · exact (hn h2').elim
    · rw [hpEq]; exact hle
  have hD1NoIc : env.c.d = 1 → env.c.useIc = false := fun h1 => by
    have hh := hwf.1.hdr_ok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
    simp only [Bool.and_eq_true, h1, beq_self_eq_true, ↓reduceIte] at hh
    have hnoic : (!env.c.useIc) = true := by tauto
    simpa using hnoic
  refine {
    core_g_le := hCut.core_g_le
    reg_ok := hCut.reg_ok
    singlePocket_g_le := hCut.singlePocket_g_le
    doublePocket_g_le := hCut.doublePocket_g_le
    deep_deg_bounds := fun v hv => by
      have hd := hCut.deg_bounds v hv
      refine ⟨hd.1, hD2Min, hCap4, hd.2.1, hd.2.2.1, fun hd1 _ => ?_, hd.2.2.2⟩
      have hd1' : env.c.d = 1 := hd1
      have hIcF := hD1NoIc hd1'
      have hCOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env = true := by
        unfold checkK4OnlineSliceEnv at hSlOk
        simp only [hIcF, Bool.false_eq_true, ↓reduceIte] at hSlOk
        cases hc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env with
        | false => rw [hc] at hSlOk; cases hSlOk
        | true => exact (Bool.and_eq_true _ _ |>.mp hc).2
      have htvLo := hd.1
      have htvHi := hd.2.2.1 hd1
      have hMemC : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap),
          siteDegree D v, 0, 0) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems env := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems
        simp only [hIcF, Bool.false_eq_true, ↓reduceIte, hd1', beq_self_eq_true,
          List.mem_map, List.mem_range]
        refine ⟨siteDegree D v - env.p.degDMin, by omega, ?_⟩
        rw [show env.p.degDMin + (siteDegree D v - env.p.degDMin) = siteDegree D v by omega]
      obtain ⟨row, hrow, _⟩ := streamAllOpt_some_of_mem hCOk hMemC
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCRowOf at hrow
      cases hget : env.getTauAllI (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)) with
      | none => simp [hget] at hrow
      | some ti =>
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getTauAllI at hget
        have hti : ∃ idx, env.tauAllIdx.getOpt
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)) = some idx ∧
            0 ≤ idx ∧ idx.toNat < env.tauAll.size ∧
            env.tauAll.getD idx.toNat default =
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
          cases hg : env.tauAllIdx.getOpt
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)) with
          | none => simp [hg] at hget
          | some idx =>
            have hval := hwf.1.tauAllIdx_wf.getOpt_sound hg
            exact ⟨idx, rfl, hval.1, hval.2.1, hval.2.2⟩
        obtain ⟨_, _, _, hlt, hvk⟩ := hti
        have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
        have hVkEq : onlineDeepVKeyOf D env.p env.c.d v =
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
          unfold onlineDeepVKeyOf
          simp only [hd1', true_or, ↓reduceIte, hpart.2.2]
        rw [hVkEq, ← hvk]
        simp [Array.getD, hlt]
    fc6_weights_ok := hCut.fc6_weights_ok
    intCore_domain := hCut.intCore_domain
  }

/-- Clean `hIcDddOpt` producer wrapping `FlowDuality.FrontendExclusion.hIcDddOpt_of_dddFs_eq`. -/
theorem hIcDddOpt_of_cover
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hEx : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env,
        r.dddFs.toList = (dddFaces D).toList.map (onlineDddFKeyOf D env)) :
    (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) :=
  hIcDddOpt_of_dddFs_eq hSlOk D hEx

/-! ## Section 3: `a = 1` Remaining Hooks (`ddEdgesZeroPriceA1`, `a1_singleMode_ok`) -/

/-- Vacuous `ddEdgesZeroPriceA1` whenever `env.tauAll.size ≤ 1` (no distinct pair exists). -/
theorem ddEdgesZeroPriceA1_of_tauAll_le_one (env : SliceEnv) (hle : env.tauAll.size ≤ 1) :
    ddEdgesZeroPriceA1 env = true := by
  unfold ddEdgesZeroPriceA1
  rw [List.all_eq_true]; intro i hi
  rw [List.all_eq_true]; intro dj hdj
  have hiS := List.mem_range.mp hi
  have hdjS := List.mem_range.mp hdj
  have hi0 : i = 0 := by omega
  have hdj0 : dj = 0 := by omega
  subst hi0; subst hdj0; simp

/-- Sufficient producer for `ddEdgesZeroPriceA1 env = true`: holds whenever every `DD`
edge key `ek` (`ek.tag = tDD`) in `env.dm.lxMap` / `env.dm.leMap` evaluates to `0`
(defaulting to `0` when absent). -/
theorem ddEdgesZeroPriceA1_of_maps_zero (env : SliceEnv)
    (hZero : ∀ ek : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.EKey, ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDD →
      (env.dm.lxMap.getOpt ek).getD 0 = 0 ∧ (env.dm.leMap.getOpt ek).getD 0 = 0) :
    ddEdgesZeroPriceA1 env = true := by
  unfold ddEdgesZeroPriceA1
  rw [List.all_eq_true]; intro i _
  rw [List.all_eq_true]; intro dj _
  dsimp only
  by_cases heq : (env.tauAll.getD i default == env.tauAll.getD (i + dj) default) = true
  · simp only [heq, ↓reduceIte]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    exact hZero (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDD
      (.vtx (if DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey (env.tauAll.getD i default) (env.tauAll.getD (i + dj) default) = .gt
        then env.tauAll.getD (i + dj) default else env.tauAll.getD i default))
      (.vtx (if DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey (env.tauAll.getD i default) (env.tauAll.getD (i + dj) default) = .gt
        then env.tauAll.getD i default else env.tauAll.getD (i + dj) default))) rfl

/-- Exact failure witness for `ddEdgesZeroPriceA1`: if any pair `(i, j)` with `i ≤ j`
and distinct keys `env.tauAll.getD i default ≠ env.tauAll.getD j default` carries a
nonzero `DD` `lx` or `le` price, then `ddEdgesZeroPriceA1 env = false`. -/
theorem ddEdgesZeroPriceA1_false_of_nonzero_pair (env : SliceEnv)
    {i j : Nat} (hi : i < env.tauAll.size) (hj : j < env.tauAll.size) (hij : i ≤ j)
    (hne : env.tauAll.getD i default ≠ env.tauAll.getD j default)
    (hNz :
      let t1 := env.tauAll.getD i default
      let t2 := env.tauAll.getD j default
      let lo := if DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey t1 t2 == .gt then t2 else t1
      let hiK := if DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey t1 t2 == .gt then t1 else t2
      let ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDD (.vtx lo) (.vtx hiK)
      (env.dm.lxMap.getOpt ek).getD 0 ≠ 0 ∨ (env.dm.leMap.getOpt ek).getD 0 ≠ 0) :
    ddEdgesZeroPriceA1 env = false := by
  by_contra hT
  have hTrue : ddEdgesZeroPriceA1 env = true := Bool.eq_true_of_not_eq_false hT
  unfold ddEdgesZeroPriceA1 at hTrue
  have hA := List.all_eq_true.mp hTrue i (List.mem_range.mpr hi)
  have hB := List.all_eq_true.mp hA (j - i) (List.mem_range.mpr (by omega))
  dsimp only at hB
  rw [show i + (j - i) = j by omega,
    ite_eq_right (show ¬((env.tauAll.getD i default == env.tauAll.getD j default) = true) from
      fun hb => hne (beq_iff_eq.mp hb))] at hB
  dsimp only at hNz
  simp only [Bool.and_eq_true, beq_iff_eq] at hB hNz
  rcases hNz with hx | he
  · exact hx hB.1
  · exact he hB.2

/-- Exact `a = 1` counterpart of `FlowDuality.FrontendWiring.singleMode_of_a0_span`:
for any fan `fanB` of length `len` with `len + 2 ≤ B0` (`67/67` real `a = 1` slices pass!)
on an `a = 1, e1 + e2 = 1` excised complex `E`, if the unique leaf block does not sit at
`prev` or `endPos` alongside an ear/quad cut block inside the closed window
`[prev, fanB..., endPos]`, then ALL single-mode clauses (matching both `a1_singleMode_ok`
and `step_singleMode_ok` in `FlowDuality.OneCapFrontend.K4SliceParamBoundsA1`) hold unconditionally. -/
theorem a1_singleMode_of_span {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) {e1 e2 : ℕ}
    (hE1 : (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true).card = e1)
    (hE2 : (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true).card = e2)
    (hSum1 : e1 + e2 = 1)
    (startPos : Fin B0) (fanB : List (Fin B0))
    (hFanGet : ∀ (t : ℕ) (ht : t < fanB.length), fanB[t]'ht = (finRotate B0)^[t] startPos)
    (hSpan : fanB.length + 2 ≤ B0)
    (hNoLeafInFan : ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false)
    (hLeafIso :
      let endPos := (finRotate B0)^[fanB.length] startPos
      let prevPos := (finRotate B0).symm startPos
      (isLeafBlock (E.blocks prevPos) = false ∨
        (E.cutBit endPos = false ∧ ∀ i ∈ fanB, E.cutBit i = false)) ∧
      (isLeafBlock (E.blocks endPos) = false ∨
        (E.cutBit prevPos = false ∧ ∀ i ∈ fanB, E.cutBit i = false))) :
    let endPos := (finRotate B0)^[fanB.length] startPos
    let pL := cutPairAt E startPos
    let pR := cutPairAt E endPos
    let ck := fanB.map fun i => blockCutKind (E.blocks i)
    let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
    (fanB.length = 0 → pL ≠ (true, true)) ∧
    (0 < fanB.length →
      ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
      ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
      ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true))) := by
  set prevPos : Fin B0 := (finRotate B0).symm startPos
  set endPos : Fin B0 := (finRotate B0)^[fanB.length] startPos
  let isEarQuad : Fin B0 → Bool := fun i => isSingleEarBlock (E.blocks i) || isQuadBlock (E.blocks i)
  have hEQ_eq : (Finset.univ.filter fun i : Fin B0 => isEarQuad i = true) =
      (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true) ∪
      (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true) := by
    ext i; simp [isEarQuad, Bool.or_eq_true]
  have hDisj : Disjoint
      (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true)
      (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    cases hb : E.blocks i <;> simp [isSingleEarBlock, isQuadBlock, hb] at h1' h2'
  have hEQCard : (Finset.univ.filter fun i : Fin B0 => isEarQuad i = true).card = 1 := by
    rw [hEQ_eq, Finset.card_union_of_disjoint hDisj, hE1, hE2, hSum1]
  have hEQUniq : ∀ i j : Fin B0, isEarQuad i = true → isEarQuad j = true → i = j := by
    intro i j hi hj
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hEQCard
    have hi' : i ∈ ({x} : Finset (Fin B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hj' : j ∈ ({x} : Finset (Fin B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm
  have hCutEq : ∀ i : Fin B0, E.cutBit i = true → isLeafBlock (E.blocks i) = true ∨ isEarQuad i = true := by
    intro i hi
    cases hb : E.blocks i <;>
      simp [K4ExcisedComplex.cutBit, K4ExcisionBlock.isCut, isLeafBlock, isEarQuad,
        isSingleEarBlock, isQuadBlock, hb] at hi ⊢
  have hRotNe : ∀ (a b : ℕ), a < b → b - a < B0 →
      (finRotate B0)^[a] prevPos ≠ (finRotate B0)^[b] prevPos := by
    intro a b hab hdiff hEq
    have hv := congrArg Fin.val hEq
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
    have hp := prevPos.isLt
    have hsub : (prevPos.val + b) % B0 = (prevPos.val + a) % B0 := hv.symm
    have h0 : (b - a) % B0 = 0 := by
      have h1 : ((prevPos.val + b) + (B0 - (prevPos.val + a) % B0)) % B0 =
          ((prevPos.val + a) + (B0 - (prevPos.val + a) % B0)) % B0 := by
        rw [Nat.add_mod, hsub, ← Nat.add_mod]
      have hR : ((prevPos.val + a) + (B0 - (prevPos.val + a) % B0)) % B0 = 0 := by
        have hlt := Nat.mod_lt (prevPos.val + a) (by omega : 0 < B0)
        rw [Nat.add_mod (prevPos.val + a)]
        by_cases hz : (prevPos.val + a) % B0 = 0
        · simp [hz]
        · rw [show (B0 - (prevPos.val + a) % B0) % B0 = B0 - (prevPos.val + a) % B0 from
              Nat.mod_eq_of_lt (by omega),
            show (prevPos.val + a) % B0 + (B0 - (prevPos.val + a) % B0) = B0 by omega, Nat.mod_self]
      have hL : ((prevPos.val + b) + (B0 - (prevPos.val + a) % B0)) % B0 = (b - a) % B0 := by
        have hEq1 : prevPos.val + b + (B0 - (prevPos.val + a) % B0) =
            (b - a) + ((prevPos.val + a) + (B0 - (prevPos.val + a) % B0)) := by omega
        rw [hEq1, Nat.add_mod, hR, Nat.add_zero, Nat.mod_mod]
      rwa [hL, hR] at h1
    rw [Nat.mod_eq_of_lt hdiff] at h0; omega
  have hSucc : ∀ t : ℕ, (finRotate B0)^[t + 1] prevPos = (finRotate B0)^[t] startPos := fun t => by
    rw [Function.iterate_succ_apply]; dsimp only [prevPos]; rw [(finRotate B0).apply_symm_apply]
  have hPrevNeEnd : prevPos ≠ endPos := by
    have := hRotNe 0 (fanB.length + 1) (by omega) (by omega)
    simpa [Function.iterate_zero_apply, hSucc] using this
  have hFanMemEQ : ∀ (t : ℕ) (ht : t < fanB.length),
      (blockCutKind (E.blocks (fanB[t]'ht)) == .ear1 || blockCutKind (E.blocks (fanB[t]'ht)) == .quad2) = true →
      E.cutBit (fanB[t]'ht) = true ∧ isEarQuad (fanB[t]'ht) = true := by
    intro t ht hk
    have hnl := hNoLeafInFan _ (List.getElem_mem ht)
    cases hb : E.blocks (fanB[t]'ht) <;>
      simp [blockCutKind, isLeafBlock, K4ExcisedComplex.cutBit, K4ExcisionBlock.isCut,
        isEarQuad, isSingleEarBlock, isQuadBlock, hb] at hk hnl ⊢
  have hCTotEx : 1 ≤ ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length +
      ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length →
      ∃ i ∈ fanB, E.cutBit i = true ∧ isEarQuad i = true := by
    intro h1
    by_cases hE : 0 < ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length
    · obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.mp hE
      obtain ⟨hkM, hkEq⟩ := List.mem_filter.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hkM
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
      exact ⟨fanB[t]'ht, hi, hFanMemEQ t ht (by simp [hkEq])⟩
    · have hQ : 0 < ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length := by omega
      obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.mp hQ
      obtain ⟨hkM, hkEq⟩ := List.mem_filter.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hkM
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
      exact ⟨fanB[t]'ht, hi, hFanMemEQ t ht (by simp [hkEq])⟩
  have hNoLeafAtPrev_or_clean : ∀ i ∈ fanB, E.cutBit prevPos = true → E.cutBit i = true → False := by
    intro i hi hprev hc
    rcases hLeafIso.1 with hnl | ⟨_, hcl⟩
    · have hprevEQ := (hCutEq prevPos hprev).resolve_left (by simp [hnl])
      have hiEQ := (hCutEq i hc).resolve_left (by simp [hNoLeafInFan i hi])
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
      have hEq := hEQUniq prevPos (fanB[t]'ht) hprevEQ hiEQ
      rw [hFanGet t ht, ← hSucc t] at hEq
      exact hRotNe 0 (t + 1) (by omega) (by omega) hEq
    · rw [hcl i hi] at hc; cases hc
  have hNoLeafAtEnd_or_clean : ∀ i ∈ fanB, E.cutBit endPos = true → E.cutBit i = true → False := by
    intro i hi hend hc
    rcases hLeafIso.2 with hnl | ⟨_, hcl⟩
    · have hendEQ := (hCutEq endPos hend).resolve_left (by simp [hnl])
      have hiEQ := (hCutEq i hc).resolve_left (by simp [hNoLeafInFan i hi])
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
      have hEq := hEQUniq (fanB[t]'ht) endPos hiEQ hendEQ
      dsimp only [endPos] at hEq
      rw [hFanGet t ht, ← hSucc t, ← hSucc fanB.length] at hEq
      exact hRotNe (t + 1) (fanB.length + 1) (by omega) (by omega) hEq
    · rw [hcl i hi] at hc; cases hc
  have hNoPrevEnd : ¬(E.cutBit prevPos = true ∧ E.cutBit endPos = true) := by
    rintro ⟨hp, he⟩
    rcases hLeafIso.1 with hnlP | ⟨heF, _⟩
    · rcases hLeafIso.2 with hnlE | ⟨hpF, _⟩
      · have h1 := (hCutEq prevPos hp).resolve_left (by simp [hnlP])
        have h2 := (hCutEq endPos he).resolve_left (by simp [hnlE])
        exact hPrevNeEnd (hEQUniq prevPos endPos h1 h2)
      · rw [hpF] at hp; cases hp
    · rw [heF] at he; cases he
  refine ⟨fun hlen0 hEq => ?_, fun hpos => ?_⟩
  · have h1 : E.cutBit prevPos = true := congrArg Prod.fst hEq
    have h2 : E.cutBit startPos = true := congrArg Prod.snd hEq
    have hEnd : endPos = startPos := by dsimp [endPos]; rw [hlen0, Function.iterate_zero_apply]
    exact hNoPrevEnd ⟨h1, hEnd.symm ▸ h2⟩
  · have hprev_eq_L : (cutPairAt E startPos).1 = E.cutBit prevPos := rfl
    have hcur_eq_L : (cutPairAt E startPos).2 = E.cutBit startPos := rfl
    have hprev_eq_R : (cutPairAt E endPos).1 = E.cutBit ((finRotate B0).symm endPos) := rfl
    have hcur_eq_R : (cutPairAt E endPos).2 = E.cutBit endPos := rfl
    have hStartIn : startPos ∈ fanB := by
      have : fanB[0]'hpos = startPos := by rw [hFanGet 0 hpos]; rfl
      rw [← this]; exact List.getElem_mem hpos
    have hLastIn : (finRotate B0).symm endPos ∈ fanB := by
      have hlt : fanB.length - 1 < fanB.length := by omega
      have : fanB[fanB.length - 1]'hlt = (finRotate B0).symm endPos := by
        rw [hFanGet (fanB.length - 1) hlt]
        have heq : fanB.length = (fanB.length - 1) + 1 := by omega
        dsimp only [endPos]
        conv_rhs => rw [heq, Function.iterate_succ_apply']
        rw [(finRotate B0).symm_apply_apply]
      rw [← this]; exact List.getElem_mem hlt
    refine ⟨fun ⟨hp, hc⟩ => ?_, fun ⟨he, hor⟩ => ?_, fun hor => ?_⟩
    · obtain ⟨i, hi, hci, _⟩ := hCTotEx hc
      exact hNoLeafAtPrev_or_clean i hi (hprev_eq_L ▸ hp) hci
    · rcases hor with hp | hc
      · exact hNoPrevEnd ⟨hprev_eq_L ▸ hp, hcur_eq_R ▸ he⟩
      · obtain ⟨i, hi, hci, _⟩ := hCTotEx hc
        exact hNoLeafAtEnd_or_clean i hi (hcur_eq_R ▸ he) hci
    · rcases hor with ⟨hp, hc⟩ | ⟨hp, hc⟩
      · exact hNoLeafAtPrev_or_clean startPos hStartIn (hprev_eq_L ▸ hp) (hcur_eq_L ▸ hc)
      · exact hNoLeafAtEnd_or_clean _ hLastIn (hcur_eq_R ▸ hc) (hprev_eq_R ▸ hp)

/-- Exact defect witness showing why `hLeafIso` is necessary in `a1_singleMode_of_span`:
while `K4ExcisionBlock.isCut` returns `true` for `.leaf4` and `.leaf4Cm4`, a leaf block at
`prevPos` next to a single-ear block at `startPos` makes `cutPairAt E startPos = (true, true)`. -/
theorem a1_singleMode_fail_of_leaf_adj_ear {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (startPos : Fin B0)
    (hLeaf : isLeafBlock (E.blocks ((finRotate B0).symm startPos)) = true)
    (hEar : isSingleEarBlock (E.blocks startPos) = true) :
    cutPairAt E startPos = (true, true) := by
  have h1 : E.cutBit ((finRotate B0).symm startPos) = true := by
    unfold K4ExcisedComplex.cutBit
    generalize E.blocks ((finRotate B0).symm startPos) = b at hLeaf ⊢
    cases b <;> simp [isLeafBlock, K4ExcisionBlock.isCut] at hLeaf ⊢
  have h2 : E.cutBit startPos = true := by
    unfold K4ExcisedComplex.cutBit
    generalize E.blocks startPos = b at hEar ⊢
    cases b <;> simp [isSingleEarBlock, K4ExcisionBlock.isCut] at hEar ⊢
  exact Prod.ext h1 h2

/-! ## Section 4: Unconditional `m = 29` `three_edge_cap`, `noP3`, `nonAdjD2`, & `DeepGraphConnected` -/

section M29Topology

private theorem m29_zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact (h rfl).elim

private theorem m29_zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

private theorem m29_triangle_le (a b : Point) : length (vadd a b) ≤ length a + length b := by
  have hdot : dot a b ≤ length a * length b := by
    have hid : (length a * length b) ^ 2 - (dot a b) ^ 2 = (cross a b) ^ 2 := by
      rw [mul_pow, length_sq, length_sq]; dsimp [sqNorm, dot, cross]; ring
    have hnn : 0 ≤ (length a * length b) ^ 2 - (dot a b) ^ 2 := by rw [hid]; exact sq_nonneg _
    by_contra hlt; push Not at hlt
    have hpos : 0 ≤ length a * length b := mul_nonneg (length_nonneg a) (length_nonneg b)
    nlinarith
  have hsq : length (vadd a b) ^ 2 ≤ (length a + length b) ^ 2 := by
    rw [length_sq]
    have h1 : sqNorm (vadd a b) = sqNorm a + sqNorm b + 2 * dot a b := by
      dsimp [sqNorm, vadd, dot]; ring
    rw [h1, ← length_sq a, ← length_sq b]; linarith
  nlinarith [length_nonneg (vadd a b), length_nonneg a, length_nonneg b]

private theorem m29_scaleNat_contains (n : ℕ) {iv : FixedIv} {x : ℝ} (h : iv.Contains x) :
    (FixedIv.scaleInt (n : Int) iv).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) h

private theorem m29_ownerStep_val (D : RadialStrictVoronoiCover 30 radius) (s : ℕ) (x : Fin D.B) :
    (ownerStep D s x).val = (x.val + s) % D.B := by
  dsimp only [ownerStep]
  induction s with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    change ((D.boundary.next^[s] x).val + 1) % D.B = (x.val + (s + 1)) % D.B
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem m29_sin1_gt : (838 / 1000 : ℝ) < Real.sin 1 := by
  have hs14_lt : Real.sin (1 / 4) < 1 / 4 := Real.sin_lt (by norm_num)
  have hs14_nn : 0 ≤ Real.sin (1 / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc12_gt : (7 / 8 : ℝ) < Real.cos (1 / 2) := by
    have h := Real.cos_two_mul' (1 / 4)
    have hsc := Real.sin_sq_add_cos_sq (1 / 4)
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h; nlinarith
  have hs12_gt : (23 / 48 : ℝ) < Real.sin (1 / 2) := by
    linarith [Real.sin_gt_sub_cube (x := (1 / 2 : ℝ)) (by norm_num)]
  have h := Real.sin_two_mul (1 / 2)
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h; nlinarith

/-- Exact 4-square Schur SOS bound for a 3-edge chain (no derivatives, no `x ≤ 6` cap). -/
private theorem m29_three_edge_schur_sos {u : ℝ} (hu0 : 0 < u) (hu3 : u ^ 2 < 3)
    (v1 v2 v3 : Point) :
    let b3 : ℝ := (1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))
    (cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 ≤
      (sqNorm v1 + sqNorm v2 + sqNorm v3) / (4 * u) -
        b3 * sqNorm (vadd (vadd v1 v2) v3) := by
  intro b3
  set x1 := v1.1; set y1 := v1.2; set x2 := v2.1; set y2 := v2.2; set x3 := v3.1; set y3 := v3.2
  set A1 := 2 * (1 + u ^ 2) * x1 - (1 - 3 * u ^ 2) * (x2 + x3) - u * (3 - u ^ 2) * (y2 + y3)
  set B1 := 2 * (1 + u ^ 2) * y1 - (1 - 3 * u ^ 2) * (y2 + y3) + u * (3 - u ^ 2) * (x2 + x3)
  set A2 := (1 + u ^ 2) * x2 + (u ^ 2 - 1) * x3 - 2 * u * y3
  set B2 := (1 + u ^ 2) * y2 + (u ^ 2 - 1) * y3 + 2 * u * x3
  have h3u_pos : 0 < 3 - u ^ 2 := by linarith
  have hden_pos : 0 < 8 * u * (3 - u ^ 2) * (1 + u ^ 2) := by positivity
  have hsos :
      8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
        ((sqNorm v1 + sqNorm v2 + sqNorm v3) / (4 * u) -
          (cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 -
          b3 * sqNorm (vadd (vadd v1 v2) v3)) =
      A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
    dsimp only [b3, sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
    field_simp [hu0.ne', h3u_pos.ne']; ring
  have hrhs_nn : 0 ≤ A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by positivity
  nlinarith

/-- Single-edge shared-chain half-tax bound: for `0 < u ≤ 1 / √3` and `0 ≤ l ≤ 2`,
`l² / (4u) - (1/2) edgeFaceTax l ≤ 1 / u - 7 / 60`. -/
private theorem m29_three_edge_half_tax_single {u l : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / Real.sqrt 3) (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    l ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l ≤ 1 / u - 7 / 60 := by
  have hu7 : u ≤ 7 / 12 := by
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 / Real.sqrt 3 ≤ 7 / 12 := by
      rw [div_le_div_iff₀ hsq3 (by norm_num)]
      have hsq : (12 : ℝ) ^ 2 ≤ (7 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    exact hu.trans h1
  have hdiff_le : (l ^ 2 - 4) / (4 * u) ≤ (3 / 7 : ℝ) * (l ^ 2 - 4) := by
    have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : (l ^ 2 - 4) * (1 / (4 * u)) ≤ (l ^ 2 - 4) * (1 / (4 * (7 / 12))) :=
      mul_le_mul_of_nonpos_left h1 (by nlinarith)
    have heq1 : (l ^ 2 - 4) / (4 * u) = (l ^ 2 - 4) * (1 / (4 * u)) := by ring
    have heq2 : (l ^ 2 - 4) * (1 / (4 * (7 / 12))) = (3 / 7 : ℝ) * (l ^ 2 - 4) := by ring
    linarith
  set s : ℝ := l / 2
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs_ub : s ≤ 1 - c ^ 2 / 2 := by
    have hsq : s ^ 2 ≤ (1 - c ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (c ^ 2)]
    have hnn : 0 ≤ 1 - c ^ 2 / 2 := by nlinarith
    nlinarith
  have hquad : -(24 / 7 : ℝ) * c ^ 2 + s + s * c ≤ 117 / 110 := by
    have hsq : 0 ≤ (c - 7 / 55) ^ 2 := sq_nonneg _
    nlinarith
  have htax_eq : edgeFaceTax l = A0 - (s + s * c) := by
    unfold edgeFaceTax
    rw [capFn_eq, Real.sqrt_sq hl0]
    have hfac : 4 * l ^ 2 - (l ^ 2) ^ 2 = l ^ 2 * (4 - l ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]
    have h4 : 4 - l ^ 2 = 4 * (1 - s ^ 2) := by dsimp [s]; ring
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
  have h117 : (117 / 110 : ℝ) ≤ A0 - 7 / 30 := by linarith [A0_bounds.1]
  have hsplit : l ^ 2 / (4 * u) = 1 / u + (l ^ 2 - 4) / (4 * u) := by
    field_simp [hu0.ne']; ring
  have hc2 : l ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; nlinarith
  rw [hsplit, htax_eq]; nlinarith

/-- Two-`u` constant-`M_0²` lower bound on the 3-edge chain area+tax (NO derivatives!):
for ANY 4 points `q0, q1, q2, q3` with step lengths `≤ 2`, chord `d = angle q0 q3 ∈ (0, 2)`,
and `|q0|, |q3| ≥ M0`:
- `g1`: `M0² * (sin d / 2) - 3√3 + 7/20 ≤ capArea`, and
- `g2`: `M0² * (sin d / 2 + (26/47) * (1 - cos d)) - 12 + 7/20 ≤ capArea`. -/
private theorem m29_three_edge_two_u_lb (q0 q1 q2 q3 : Point)
    (hl1 : length (vsub q1 q0) ≤ 2) (hl2 : length (vsub q2 q1) ≤ 2) (hl3 : length (vsub q3 q2) ≤ 2)
    {d : ℝ} (_hd0 : 0 < d) (_hd2 : d < 2)
    (hcr03 : cross q0 q3 / 2 ≥ M0 ^ 2 * Real.sin d / 2)
    (hxsq : sqNorm (vsub q0 q3) ≥ 2 * M0 ^ 2 * (1 - Real.cos d)) :
    let capArea :=
      (cross q0 q1 + cross q1 q2 + cross q2 q3) / 2 +
      (1 / 2) * (edgeFaceTax (length (vsub q1 q0)) +
        edgeFaceTax (length (vsub q2 q1)) + edgeFaceTax (length (vsub q3 q2)))
    M0 ^ 2 * (Real.sin d / 2) - 3 * Real.sqrt 3 + 7 / 20 ≤ capArea ∧
    M0 ^ 2 * (Real.sin d / 2 + (26 / 47 : ℝ) * (1 - Real.cos d)) - 12 + 7 / 20 ≤ capArea := by
  intro capArea
  set w1 : Point := vsub q2 q3
  set w2 : Point := vsub q1 q2
  set w3 : Point := vsub q0 q1
  have hw1 : sqNorm w1 = length (vsub q3 q2) ^ 2 := by
    rw [length_sq]; dsimp [sqNorm, w1, vsub]; ring
  have hw2 : sqNorm w2 = length (vsub q2 q1) ^ 2 := by
    rw [length_sq]; dsimp [sqNorm, w2, vsub]; ring
  have hw3 : sqNorm w3 = length (vsub q1 q0) ^ 2 := by
    rw [length_sq]; dsimp [sqNorm, w3, vsub]; ring
  have hsum : vadd (vadd w1 w2) w3 = vsub q0 q3 := by
    ext <;> dsimp [w1, w2, w3, vadd, vsub] <;> ring
  have hcr : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross q0 q3 - cross q0 q1 - cross q1 q2 - cross q2 q3 := by
    dsimp [w1, w2, w3, cross, vsub]; ring
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 / Real.sqrt 3 →
      3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * (2 * M0 ^ 2 * (1 - Real.cos d)) - 7 / 20 ≥
        cross q0 q3 / 2 - capArea := by
    intro u hu0 hu
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hu2_le : u ^ 2 ≤ 1 / 3 := by
      have h1 : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    have hsos := m29_three_edge_schur_sos hu0 (by linarith) w1 w2 w3
    dsimp only at hsos
    rw [hcr, hw1, hw2, hw3, hsum] at hsos
    have ht1 := m29_three_edge_half_tax_single hu0 hu (length_nonneg _) hl1
    have ht2 := m29_three_edge_half_tax_single hu0 hu (length_nonneg _) hl2
    have ht3 := m29_three_edge_half_tax_single hu0 hu (length_nonneg _) hl3
    have hb_nn : 0 ≤ (1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2)) :=
      div_nonneg (by linarith) (by nlinarith)
    have hbx := mul_le_mul_of_nonneg_left hxsq hb_nn
    dsimp only [capArea]
    have hsd : (length (vsub q3 q2) ^ 2 + length (vsub q2 q1) ^ 2 + length (vsub q1 q0) ^ 2) / (4 * u) =
        length (vsub q1 q0) ^ 2 / (4 * u) + length (vsub q2 q1) ^ 2 / (4 * u) +
        length (vsub q3 q2) ^ 2 / (4 * u) := by ring
    have h3u : 3 / u = 1 / u + 1 / u + 1 / u := by ring
    linarith
  constructor
  · have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hb0 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    have h3u : 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 := by field_simp [hsq3.ne']
    rw [hb0, zero_div, zero_mul, sub_zero, h3u] at h
    linarith
  · have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hle : (1 / 4 : ℝ) ≤ 1 / Real.sqrt 3 := by
      rw [div_le_div_iff₀ (by norm_num) hsq3]
      have : (Real.sqrt 3) ^ 2 ≤ (4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have h := hgen (1 / 4) (by norm_num) hle
    norm_num at h
    linarith

/-- Shared 12-interval certified grid on `[0, 2]` with exact endpoints `{0.44, 0.88, 1.32, 1.76, 2.00}`,
storing integer lower bounds `(g1M, g2M)` (scaled by `1/1000`). -/
def m29ThreeEdgeGrid : List (Nat × Nat × Int × Int) := [
  (0, 34, -4849, -11653), (34, 44, -2704, -9101), (44, 74, -2109, -8236),
  (74, 88, -512, -5455), (88, 117, 108, -4114), (117, 132, 1073, -1392),
  (132, 158, 1381, -74), (158, 164, 1567, 1943), (164, 170, 1529, 2332),
  (170, 176, 1467, 2695), (176, 186, 1315, 2964), (186, 200, 999, 3339)
]

/-- Certified `21` `m = 29` `(B, m, sMax, dVN, dVD, dMaxN)` rows (`dMax = dMaxN / 100`,
`B ∈ {16, 17, 18}`, `1 ≤ m ≤ B - 10`, with `sMax ≤ 2` on every row). -/
def m29ThreeEdgeRows : List (Nat × Nat × Int × Int × Int × Nat) := [
  (16, 1, 2, 491, 1250, 44), (16, 2, 2, 8029, 10000, 88), (16, 3, 2, 243, 200, 132),
  (16, 4, 2, 15693, 10000, 176), (16, 5, 2, 2327, 1250, 200), (16, 6, 0, 9829, 5000, 200),
  (17, 1, 2, 231, 625, 44), (17, 2, 2, 7751, 10000, 88), (17, 3, 2, 5971, 5000, 132),
  (17, 4, 2, 3861, 2500, 176), (17, 5, 2, 9193, 5000, 200), (17, 6, 1, 19279, 10000, 200),
  (17, 7, -1, 9829, 5000, 200),
  (18, 1, 2, 873, 2500, 44), (18, 2, 2, 301, 400, 88), (18, 3, 2, 5899, 5000, 132),
  (18, 4, 2, 7641, 5000, 176), (18, 5, 2, 9123, 5000, 200), (18, 6, 1, 19047, 10000, 200),
  (18, 7, 0, 19279, 10000, 200), (18, 8, -2, 9829, 5000, 200)
]

def checkM29GridEntry (loN hiN : Nat) (g1M g2M : Int) : Bool :=
  let m0sq := FixedIv.mul m30Iv m30Iv
  let loIv := FixedIv.ofFrac (loN : Int) 100
  let hiIv := FixedIv.ofFrac (hiN : Int) 100
  let dIv : FixedIv := ⟨loIv.lo, hiIv.hi⟩
  let sHalfIv := FixedIv.divPosInt (FixedIv.sin dIv) 2
  let g1 := FixedIv.add (FixedIv.sub (FixedIv.mul m0sq sHalfIv) (FixedIv.scaleInt 3 sqrt3Iv))
    (FixedIv.ofFrac 7 20)
  let g2 := FixedIv.add (FixedIv.sub
    (FixedIv.mul m0sq (FixedIv.add sHalfIv
      (FixedIv.mul (FixedIv.ofFrac 26 47) (FixedIv.sub (FixedIv.ofInt 1) (FixedIv.cos dIv)))))
    (FixedIv.ofInt 12)) (FixedIv.ofFrac 7 20)
  decide ((FixedIv.ofFrac g1M 1000).hi ≤ g1.lo) &&
  decide ((FixedIv.ofFrac g2M 1000).hi ≤ g2.lo)

/-- Pure `FixedIv` verifier for one `m = 29` row against the certified 12-entry grid. -/
def checkM29ThreeEdgeRow (B m : Nat) (sMax dVN dVD : Int) (dMaxN : Nat) : Bool :=
  if B ≤ m || dVD ≤ 0 || dMaxN == 0 then false
  else
    let n := B - m
    let d0 := FixedIv.ofFrac dVN dVD
    let dl0 := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi d0) (n : Int)
    let dlHalf := FixedIv.divPosInt dl0 2
    let sHalf := FixedIv.sin dlHalf
    let cHalf := FixedIv.cos dlHalf
    let rad := FixedIv.sub (FixedIv.mul u30Iv u30Iv) (FixedIv.mul sHalf sHalf)
    if dl0.lo ≤ 0 || 2 * alpha30Iv.lo ≤ dl0.hi || rad.lo ≤ 0 then false
    else
      match FixedIv.sqrt rad with
      | none => false
      | some sq =>
        match FixedIv.div (FixedIv.sub cHalf sq) u30Iv, FixedIv.div sHalf sq with
        | some rho, some rld =>
          let rho2 := FixedIv.mul rho rho
          let hVal := FixedIv.divPosInt (FixedIv.mul rho2 (FixedIv.sin dl0)) 2
          let hDer := FixedIv.divPosInt
            (FixedIv.mul rho2 (FixedIv.add (FixedIv.cos dl0) (FixedIv.mul (FixedIv.sin dl0) rld))) 2
          if hDer.lo < 0 then false
          else
            let bIv := FixedIv.sub hVal (FixedIv.mul hDer dl0)
            let cLoIv : FixedIv := ⟨hDer.lo, hDer.lo⟩
            let budget := FixedIv.scaleInt (58 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv
            let nBIv := FixedIv.scaleInt (n : Int) bIv
            let domOk := decide (dMaxN ≤ 200) &&
              (if m ≤ 4 then (FixedIv.sub (FixedIv.ofFrac (dMaxN : Int) 100)
                (FixedIv.scaleInt (2 * m : Int) alpha30Iv)).lo > 0
               else decide (dMaxN = 200))
            domOk && m29ThreeEdgeGrid.all fun (_, hiN, g1M, g2M) =>
              if dMaxN < hiN then true
              else
                let hiIv := FixedIv.ofFrac (hiN : Int) 100
                let base := FixedIv.add nBIv (FixedIv.mul cLoIv (FixedIv.sub FixedIv.twoPi hiIv))
                let bestG := FixedIv.ofFrac (max g1M g2M) 1000
                budget.hi < (FixedIv.add base bestG).lo
        | _, _ => false

def checkM29ThreeEdgeGrid : Bool :=
  m29ThreeEdgeGrid.all fun (loN, hiN, g1M, g2M) => checkM29GridEntry loN hiN g1M g2M

def checkM29ThreeEdgeAll21 : Bool :=
  m29ThreeEdgeRows.all fun (B, m, sMax, dVN, dVD, dMaxN) =>
    checkM29ThreeEdgeRow B m sMax dVN dVD dMaxN

theorem checkM29ThreeEdgeGrid_ok : checkM29ThreeEdgeGrid = true := by
  decide +kernel

theorem checkM29ThreeEdgeAll21_ok : checkM29ThreeEdgeAll21 = true := by
  decide +kernel

private theorem m29ThreeEdgeGrid_cover {d : ℝ} {dMaxN : ℕ}
    (hd0 : 0 ≤ d) (hdMax : d ≤ (dMaxN : ℝ) / 100)
    (hD : dMaxN = 44 ∨ dMaxN = 88 ∨ dMaxN = 132 ∨ dMaxN = 176 ∨ dMaxN = 200) :
    ∃ loN hiN g1M g2M,
      (loN, hiN, g1M, g2M) ∈ m29ThreeEdgeGrid ∧ hiN ≤ dMaxN ∧
      (loN : ℝ) / 100 ≤ d ∧ d ≤ (hiN : ℝ) / 100 := by
  by_cases h1 : d ≤ 34 / 100
  · exact ⟨0, 34, -4849, -11653, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h2 : d ≤ 44 / 100
  · exact ⟨34, 44, -2704, -9101, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  have hgt44 : 44 < dMaxN := by
    by_contra hc; have : dMaxN = 44 := by omega
    rw [this] at hdMax; exact h2 (by norm_num at hdMax; linarith)
  by_cases h3 : d ≤ 74 / 100
  · exact ⟨44, 74, -2109, -8236, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h4 : d ≤ 88 / 100
  · exact ⟨74, 88, -512, -5455, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  have hgt88 : 88 < dMaxN := by
    by_contra hc; have : dMaxN = 88 := by omega
    rw [this] at hdMax; exact h4 (by norm_num at hdMax; linarith)
  by_cases h5 : d ≤ 117 / 100
  · exact ⟨88, 117, 108, -4114, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h6 : d ≤ 132 / 100
  · exact ⟨117, 132, 1073, -1392, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  have hgt132 : 132 < dMaxN := by
    by_contra hc; have : dMaxN = 132 := by omega
    rw [this] at hdMax; exact h6 (by norm_num at hdMax; linarith)
  by_cases h7 : d ≤ 158 / 100
  · exact ⟨132, 158, 1381, -74, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h8 : d ≤ 164 / 100
  · exact ⟨158, 164, 1567, 1943, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h9 : d ≤ 170 / 100
  · exact ⟨164, 170, 1529, 2332, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  by_cases h10 : d ≤ 176 / 100
  · exact ⟨170, 176, 1467, 2695, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  have hgt176 : 176 < dMaxN := by
    by_contra hc; have : dMaxN = 176 := by omega
    rw [this] at hdMax; exact h10 (by norm_num at hdMax; linarith)
  have hd200 : dMaxN = 200 := by omega
  by_cases h11 : d ≤ 186 / 100
  · exact ⟨176, 186, 1315, 2964, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩
  · rw [hd200] at hdMax; norm_num at hdMax
    exact ⟨186, 200, 999, 3339, by decide, by omega, by norm_num; linarith, by norm_num; linarith⟩

private theorem m29ThreeEdgeRows_exists {B m : ℕ}
    (hB : B ∈ ({16, 17, 18} : Finset ℕ)) (hm1 : 1 ≤ m) (hmHi : m ≤ B - 10) :
    ∃ (sMax dVN dVD : ℤ) (dMaxN : ℕ),
      (B, m, sMax, dVN, dVD, dMaxN) ∈ m29ThreeEdgeRows ∧ sMax ≤ 2 ∧
      (dMaxN = 44 ∨ dMaxN = 88 ∨ dMaxN = 132 ∨ dMaxN = 176 ∨ dMaxN = 200) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl
  · interval_cases m
    · exact ⟨2, 491, 1250, 44, by decide, by omega, by omega⟩
    · exact ⟨2, 8029, 10000, 88, by decide, by omega, by omega⟩
    · exact ⟨2, 243, 200, 132, by decide, by omega, by omega⟩
    · exact ⟨2, 15693, 10000, 176, by decide, by omega, by omega⟩
    · exact ⟨2, 2327, 1250, 200, by decide, by omega, by omega⟩
    · exact ⟨0, 9829, 5000, 200, by decide, by omega, by omega⟩
  · interval_cases m
    · exact ⟨2, 231, 625, 44, by decide, by omega, by omega⟩
    · exact ⟨2, 7751, 10000, 88, by decide, by omega, by omega⟩
    · exact ⟨2, 5971, 5000, 132, by decide, by omega, by omega⟩
    · exact ⟨2, 3861, 2500, 176, by decide, by omega, by omega⟩
    · exact ⟨2, 9193, 5000, 200, by decide, by omega, by omega⟩
    · exact ⟨1, 19279, 10000, 200, by decide, by omega, by omega⟩
    · exact ⟨-1, 9829, 5000, 200, by decide, by omega, by omega⟩
  · interval_cases m
    · exact ⟨2, 873, 2500, 44, by decide, by omega, by omega⟩
    · exact ⟨2, 301, 400, 88, by decide, by omega, by omega⟩
    · exact ⟨2, 5899, 5000, 132, by decide, by omega, by omega⟩
    · exact ⟨2, 7641, 5000, 176, by decide, by omega, by omega⟩
    · exact ⟨2, 9123, 5000, 200, by decide, by omega, by omega⟩
    · exact ⟨1, 19047, 10000, 200, by decide, by omega, by omega⟩
    · exact ⟨0, 19279, 10000, 200, by decide, by omega, by omega⟩
    · exact ⟨-2, 9829, 5000, 200, by decide, by omega, by omega⟩

/-- Soundness of `checkM29ThreeEdgeRow` directly on any cover `D`. -/
private theorem m29_threeEdgeRow_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B m : ℕ} {sMax dVN dVD : ℤ} {dMaxN : ℕ}
    (hRow : (B, m, sMax, dVN, dVD, dMaxN) ∈ m29ThreeEdgeRows)
    (hD : dMaxN = 44 ∨ dMaxN = 88 ∨ dMaxN = 132 ∨ dMaxN = 176 ∨ dMaxN = 200)
    {remE : Finset (Fin D.B)} (hrem_card : remE.card = B - m)
    {capArea dCap : ℝ} (hdCap_nn : 0 ≤ dCap) (hdCap_le2 : dCap ≤ 2)
    (hdCap_leM : dCap ≤ 2 * (m : ℝ) * Real.arcsin upperRadius)
    (hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + dCap = 2 * Real.pi)
    (hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
      ((58 - (B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0)
    (hg1 : M0 ^ 2 * (Real.sin dCap / 2) - 3 * Real.sqrt 3 + 7 / 20 ≤ capArea)
    (hg2 : M0 ^ 2 * (Real.sin dCap / 2 + (26 / 47 : ℝ) * (1 - Real.cos dCap)) - 12 + 7 / 20 ≤ capArea) :
    False := by
  have hchk := List.all_eq_true.mp checkM29ThreeEdgeAll21_ok _ hRow
  unfold checkM29ThreeEdgeRow at hchk
  by_cases hbad : (decide (B ≤ m) || decide (dVD ≤ 0) || dMaxN == 0) = true
  · simp [hbad] at hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad
  rcases hbad with ⟨⟨hm_lt_B, hdVD_pos⟩, hdMaxN_ne⟩
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  set n : ℕ := B - m
  have hn_pos : 0 < n := by omega
  set d0Iv := FixedIv.ofFrac dVN dVD
  set d0V : ℝ := (dVN : ℝ) / (dVD : ℝ)
  have hd0C : d0Iv.Contains d0V := FixedIv.ofFrac_contains hdVD_pos.ne'
  set dl0Iv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi d0Iv) (n : Int)
  set dl0V : ℝ := (2 * Real.pi - d0V) / (n : ℝ)
  have hdl0C : dl0Iv.Contains dl0V := by
    have h := FixedIv.divPosInt_contains (d := (n : Int)) (by exact_mod_cast hn_pos)
      (FixedIv.sub_contains FixedIv.twoPi_contains hd0C)
    simpa only [Int.cast_natCast] using h
  set dlHalfIv := FixedIv.divPosInt dl0Iv 2
  set dlHalfV : ℝ := dl0V / 2
  have hdlHalfC : dlHalfIv.Contains dlHalfV := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hdl0C
  set sHalfIv := FixedIv.sin dlHalfIv
  set cHalfIv := FixedIv.cos dlHalfIv
  have hsHalfC : sHalfIv.Contains (Real.sin dlHalfV) := FixedIv.sin_contains hdlHalfC
  have hcHalfC : cHalfIv.Contains (Real.cos dlHalfV) := FixedIv.cos_contains hdlHalfC
  set u30sqIv := FixedIv.mul u30Iv u30Iv
  set radIv := FixedIv.sub u30sqIv (FixedIv.mul sHalfIv sHalfIv)
  have hradC : radIv.Contains (upperRadius ^ 2 - Real.sin dlHalfV ^ 2) := by
    simpa only [_root_.sq] using FixedIv.sub_contains (FixedIv.mul_contains u30Iv_contains u30Iv_contains)
      (FixedIv.mul_contains hsHalfC hsHalfC)
  by_cases hdom1 : (decide (dl0Iv.lo ≤ 0) || decide (2 * alpha30Iv.lo ≤ dl0Iv.hi) || decide (radIv.lo ≤ 0)) = true
  · simp [hdom1] at hchk
  simp only [hdom1, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdom1
  rcases hdom1 with ⟨⟨hdl0_pos_i, hdl0_hi_i⟩, hrad_pos_i⟩
  have hdl0_pos : 0 < dl0V :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hdl0_pos_i) hSR) hdl0C.1
  have hdl0_lt : dl0V < 2 * Real.arcsin upperRadius := by
    have h1 : (dl0Iv.hi : ℝ) / (S : ℝ) < (2 * alpha30Iv.lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hdl0_hi_i) hSR
    have h2 : (2 * alpha30Iv.lo : ℝ) / (S : ℝ) = 2 * ((alpha30Iv.lo : ℝ) / (S : ℝ)) := by ring
    linarith [hdl0C.2, alpha30Iv_contains.1]
  have hrad_pos : 0 < upperRadius ^ 2 - Real.sin dlHalfV ^ 2 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hrad_pos_i) hSR) hradC.1
  cases hsq : FixedIv.sqrt radIv with
  | none => simp [hsq] at hchk
  | some sqIv =>
    simp only [hsq] at hchk
    have hsqC : sqIv.Contains (Real.sqrt (upperRadius ^ 2 - Real.sin dlHalfV ^ 2)) :=
      (FixedIv.sqrt_contains hsq hradC).1
    cases hrho : FixedIv.div (FixedIv.sub cHalfIv sqIv) u30Iv with
    | none => simp [hrho] at hchk
    | some rhoIv =>
      cases hrld : FixedIv.div sHalfIv sqIv with
      | none => simp [hrho, hrld] at hchk
      | some rldIv =>
        simp only [hrho, hrld] at hchk
        have hrhoC : rhoIv.Contains (radialRho upperRadius dlHalfV) := by
          rw [DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_cos_sub_sqrt]
          exact (FixedIv.div_contains hrho (FixedIv.sub_contains hcHalfC hsqC)
            u30Iv_contains).1
        have hrldC : rldIv.Contains (radialLogDeriv upperRadius dlHalfV) := by
          unfold radialLogDeriv
          exact (FixedIv.div_contains hrld hsHalfC hsqC).1
        set rho2Iv := FixedIv.mul rhoIv rhoIv
        set hValIv := FixedIv.divPosInt (FixedIv.mul rho2Iv (FixedIv.sin dl0Iv)) 2
        set hDerIv := FixedIv.divPosInt
          (FixedIv.mul rho2Iv (FixedIv.add (FixedIv.cos dl0Iv) (FixedIv.mul (FixedIv.sin dl0Iv) rldIv))) 2
        have hhValC : hValIv.Contains (threeEdgeH upperRadius dl0V) := by
          have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.mul_contains (FixedIv.mul_contains hrhoC hrhoC) (FixedIv.sin_contains hdl0C))
          have hEq : (radialRho upperRadius dlHalfV * radialRho upperRadius dlHalfV * Real.sin dl0V) / (2 : Int) =
              threeEdgeH upperRadius dl0V := by
            unfold threeEdgeH; dsimp [dlHalfV]; norm_num; ring
          rwa [hEq] at h1
        set hDerV : ℝ := (1 / 2) * radialRho upperRadius dlHalfV ^ 2 *
          (Real.cos dl0V + Real.sin dl0V * radialLogDeriv upperRadius dlHalfV)
        have hhDerC : hDerIv.Contains hDerV := by
          have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.mul_contains (FixedIv.mul_contains hrhoC hrhoC)
              (FixedIv.add_contains (FixedIv.cos_contains hdl0C)
                (FixedIv.mul_contains (FixedIv.sin_contains hdl0C) hrldC)))
          have hEq : (radialRho upperRadius dlHalfV * radialRho upperRadius dlHalfV *
              (Real.cos dl0V + Real.sin dl0V * radialLogDeriv upperRadius dlHalfV)) / (2 : Int) =
              hDerV := by dsimp [hDerV]; norm_num; ring
          rwa [hEq] at h1
        by_cases hder_nn_i : hDerIv.lo < 0
        · simp [hder_nn_i] at hchk
        simp only [hder_nn_i, ↓reduceIte] at hchk
        have hder_nn : 0 ≤ (hDerIv.lo : ℝ) / (S : ℝ) :=
          div_nonneg (by exact_mod_cast (not_lt.mp hder_nn_i)) hSR.le
        have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dl0V - hDerV * dl0V) +
            ((hDerIv.lo : ℝ) / (S : ℝ)) * (2 * Real.pi - dCap) ≤
            (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          have hderiv := hasDerivAt_threeEdgeH (d := dl0V) upperRadius_pos.ne' (sub_pos.mp hrad_pos)
          have hsum_ge : ∑ j ∈ remE, (threeEdgeH upperRadius dl0V +
                hDerV * (scaledPolarGap D j - dl0V)) ≤
              ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hd_pos := (lemma_B4_ccw_order D hT.1).2.2.1 j
            have hd_le : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
              have hb3 := (lemma_B3_scaled D hT.1 j).2
              have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
              have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
              rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
            have htan := convex_tangent_le threeEdgeH_convexOn ⟨hdl0_pos, hdl0_lt⟩ hderiv
              ⟨hd_pos.le, hd_le⟩
            exact htan.trans (threeEdgeH_le_scaledSectorArea D hT.1 j)
          rw [Finset.sum_div]
          have hlhs : ∑ j ∈ remE, (threeEdgeH upperRadius dl0V +
                hDerV * (scaledPolarGap D j - dl0V)) =
              (n : ℝ) * (threeEdgeH upperRadius dl0V - hDerV * dl0V) +
              hDerV * (∑ j ∈ remE, scaledPolarGap D j) := by
            rw [Finset.sum_congr rfl (fun j _ => show
                threeEdgeH upperRadius dl0V + hDerV * (scaledPolarGap D j - dl0V) =
                (threeEdgeH upperRadius dl0V - hDerV * dl0V) + hDerV * scaledPolarGap D j by ring),
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hrem_card]
          rw [hlhs] at hsum_ge
          have hgap_eq : ∑ j ∈ remE, scaledPolarGap D j = 2 * Real.pi - dCap := by linarith
          rw [hgap_eq] at hsum_ge
          have hgap_nn : 0 ≤ 2 * Real.pi - dCap := by linarith [Real.pi_gt_three]
          have hc_le := mul_le_mul_of_nonneg_right hhDerC.1 hgap_nn
          linarith
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        have hdCap_le_max : dCap ≤ (dMaxN : ℝ) / 100 := by
          by_cases hm4 : m ≤ 4
          · have hdm := hchk.1.2
            simp only [hm4, ↓reduceIte, decide_eq_true_eq] at hdm
            have h1 : (0 : ℝ) < ((FixedIv.sub (FixedIv.ofFrac (dMaxN : Int) 100)
                (FixedIv.scaleInt (2 * m : Int) alpha30Iv)).lo : ℝ) / (S : ℝ) :=
              div_pos (by exact_mod_cast (show (0 : Int) < _ from hdm)) hSR
            have h2 := FixedIv.sub_contains
              (FixedIv.ofFrac_contains (show (100 : Int) ≠ 0 by decide) :
                (FixedIv.ofFrac (dMaxN : Int) 100).Contains ((dMaxN : ℝ) / 100))
              (FixedIv.scaleInt_contains (2 * m : Int) alpha30Iv_contains)
            have h2' : ((FixedIv.sub (FixedIv.ofFrac (dMaxN : Int) 100)
                (FixedIv.scaleInt (2 * m : Int) alpha30Iv)).lo : ℝ) / (S : ℝ) ≤
                (dMaxN : ℝ) / 100 - 2 * (m : ℝ) * Real.arcsin upperRadius := by
              have hlo := h2.1
              push_cast at hlo
              linarith
            linarith [h1, h2']
          · have hdm := hchk.1.2
            simp only [hm4, ↓reduceIte, decide_eq_true_eq] at hdm
            rw [hdm]; norm_num; exact hdCap_le2
        obtain ⟨loN, hiN, g1M, g2M, hMem, hhiLe, hloD, hhiD⟩ :=
          m29ThreeEdgeGrid_cover hdCap_nn hdCap_le_max hD
        have hbox := hchk.2 (loN, hiN, g1M, g2M) hMem
        have hnotlt : ¬ dMaxN < hiN := by omega
        simp only [hnotlt, ↓reduceIte, decide_eq_true_eq] at hbox
        have hgc := List.all_eq_true.mp checkM29ThreeEdgeGrid_ok (loN, hiN, g1M, g2M) hMem
        unfold checkM29GridEntry at hgc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgc
        set loIv := FixedIv.ofFrac (loN : Int) 100
        set hiIv := FixedIv.ofFrac (hiN : Int) 100
        set dIv : FixedIv := ⟨loIv.lo, hiIv.hi⟩
        have hloC : loIv.Contains ((loN : ℝ) / 100) := by
          simpa using FixedIv.ofFrac_contains (num := (loN : Int)) (den := 100) (by decide)
        have hhiC : hiIv.Contains ((hiN : ℝ) / 100) := by
          simpa using FixedIv.ofFrac_contains (num := (hiN : Int)) (den := 100) (by decide)
        have hdC : dIv.Contains dCap := ⟨hloC.1.trans hloD, hhiD.trans hhiC.2⟩
        have hsC := FixedIv.sin_contains hdC
        have hcC := FixedIv.cos_contains hdC
        have hm0sqC : (FixedIv.mul m30Iv m30Iv).Contains (M0 ^ 2) := by
          simpa only [_root_.sq] using FixedIv.mul_contains m30Iv_contains m30Iv_contains
        have hsHalfC' : (FixedIv.divPosInt (FixedIv.sin dIv) 2).Contains (Real.sin dCap / 2) := by
          simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hsC
        have hc720C : (FixedIv.ofFrac 7 20).Contains ((7 / 20 : ℝ)) := by
          simpa using FixedIv.ofFrac_contains (num := 7) (den := 20) (by decide)
        have h3sr3C : (FixedIv.scaleInt 3 sqrt3Iv).Contains (3 * Real.sqrt 3) := by
          simpa using FixedIv.scaleInt_contains 3 sqrt3Iv_contains
        have hq26C : (FixedIv.ofFrac 26 47).Contains ((26 / 47 : ℝ)) := by
          simpa using FixedIv.ofFrac_contains (num := 26) (den := 47) (by decide)
        have h1C : (FixedIv.ofInt 1).Contains (1 : ℝ) := by simpa using FixedIv.ofInt_contains 1
        have h12C : (FixedIv.ofInt 12).Contains (12 : ℝ) := by simpa using FixedIv.ofInt_contains 12
        have hg1C := FixedIv.add_contains
          (FixedIv.sub_contains (FixedIv.mul_contains hm0sqC hsHalfC') h3sr3C) hc720C
        have hg2C := FixedIv.add_contains
          (FixedIv.sub_contains
            (FixedIv.mul_contains hm0sqC
              (FixedIv.add_contains hsHalfC'
                (FixedIv.mul_contains hq26C (FixedIv.sub_contains h1C hcC)))) h12C) hc720C
        have hg1M_C : (FixedIv.ofFrac g1M 1000).Contains ((g1M : ℝ) / 1000) := by
          simpa using FixedIv.ofFrac_contains (num := g1M) (den := 1000) (by decide)
        have hg2M_C : (FixedIv.ofFrac g2M 1000).Contains ((g2M : ℝ) / 1000) := by
          simpa using FixedIv.ofFrac_contains (num := g2M) (den := 1000) (by decide)
        have hg1_lb : (g1M : ℝ) / 1000 ≤ capArea := by
          have h1 : ((FixedIv.ofFrac g1M 1000).hi : ℝ) / (S : ℝ) ≤
              (((FixedIv.add (FixedIv.sub (FixedIv.mul (FixedIv.mul m30Iv m30Iv)
                (FixedIv.divPosInt (FixedIv.sin dIv) 2)) (FixedIv.scaleInt 3 sqrt3Iv))
                (FixedIv.ofFrac 7 20)).lo : Int) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hgc.1) hSR.le
          linarith [hg1M_C.2, hg1C.1, hg1, h1]
        have hg2_lb : (g2M : ℝ) / 1000 ≤ capArea := by
          have h2 : ((FixedIv.ofFrac g2M 1000).hi : ℝ) / (S : ℝ) ≤
              (((FixedIv.add (FixedIv.sub (FixedIv.mul (FixedIv.mul m30Iv m30Iv)
                (FixedIv.add (FixedIv.divPosInt (FixedIv.sin dIv) 2)
                  (FixedIv.mul (FixedIv.ofFrac 26 47) (FixedIv.sub (FixedIv.ofInt 1) (FixedIv.cos dIv)))))
                (FixedIv.ofInt 12)) (FixedIv.ofFrac 7 20)).lo : Int) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hgc.2) hSR.le
          linarith [hg2M_C.2, hg2C.1, hg2, h2]
        have hbest_lb : ((max g1M g2M : Int) : ℝ) / 1000 ≤ capArea := by
          rcases max_choice g1M g2M with hm | hm <;> rw [hm]
          · exact hg1_lb
          · exact hg2_lb
        have hbestC : (FixedIv.ofFrac (max g1M g2M) 1000).Contains (((max g1M g2M : Int) : ℝ) / 1000) := by
          simpa using FixedIv.ofFrac_contains (num := max g1M g2M) (den := 1000) (by decide)
        have hbudC : (FixedIv.scaleInt (58 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv).Contains
            (((58 - (B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0) := by
          simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
            Int.cast_one] using
            FixedIv.scaleInt_contains (58 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv_contains
        have hbC := FixedIv.sub_contains hhValC (FixedIv.mul_contains hhDerC hdl0C)
        have hloC_d : (⟨hDerIv.lo, hDerIv.lo⟩ : FixedIv).Contains ((hDerIv.lo : ℝ) / (S : ℝ)) :=
          ⟨le_rfl, le_rfl⟩
        have hbaseC := FixedIv.add_contains (m29_scaleNat_contains n hbC)
          (FixedIv.mul_contains hloC_d
            (FixedIv.sub_contains FixedIv.twoPi_contains hhiC))
        have htotC := FixedIv.add_contains hbaseC hbestC
        have hbase_le : (n : ℝ) * (threeEdgeH upperRadius dl0V - hDerV * dl0V) +
            ((hDerIv.lo : ℝ) / (S : ℝ)) * (2 * Real.pi - (hiN : ℝ) / 100) ≤
            (n : ℝ) * (threeEdgeH upperRadius dl0V - hDerV * dl0V) +
            ((hDerIv.lo : ℝ) / (S : ℝ)) * (2 * Real.pi - dCap) := by
          have := mul_le_mul_of_nonneg_left (show 2 * Real.pi - (hiN : ℝ) / 100 ≤ 2 * Real.pi - dCap by linarith) hder_nn
          linarith
        have hlt : ((FixedIv.scaleInt (58 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv).hi : ℝ) / (S : ℝ) <
            ((FixedIv.add
              (FixedIv.add (FixedIv.scaleInt (n : Int) (FixedIv.sub hValIv (FixedIv.mul hDerIv dl0Iv)))
                (FixedIv.mul ⟨hDerIv.lo, hDerIv.lo⟩ (FixedIv.sub FixedIv.twoPi hiIv)))
              (FixedIv.ofFrac (max g1M g2M) 1000)).lo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hbox) hSR
        linarith [hbudC.2, htotC.1, hbase_le, hrem_lb, hgeom, hbest_lb, hlt]

private theorem m29_threeEdge_dCap_lt_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    chainPolarSpan D m a < 2 := by
  have hu := upperRadius_pos
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hα_lt : Real.arcsin upperRadius < 22 / 100 := by
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
    have h2 : (alpha30Iv.hi : ℝ) / (S : ℝ) < 22 / 100 := by
      rw [div_lt_div_iff₀ hSR (by norm_num)]
      exact_mod_cast (show 100 * alpha30Iv.hi < 22 * S by decide)
    exact lt_of_le_of_lt alpha30Iv_contains.2 h2
  set d := chainPolarSpan D m a
  have hd_le : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1
    rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      cases m with | zero => omega | succ k => push_cast; ring
    have h2m : 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius + 2 * Real.arcsin upperRadius =
        2 * (m : ℝ) * Real.arcsin upperRadius := by rw [← hm_sub]; ring
    linarith
  have hd_lt4 : d < 428 / 100 := by
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    nlinarith [Real.arcsin_nonneg.mpr hu.le]
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
  have hl1 := scaled_voronoiAdjacent_length_lt D hT.1 hadj1
  have hl2 := scaled_voronoiAdjacent_length_lt D hT.1 hadj2
  have hl3 := scaled_voronoiAdjacent_length_lt D hT.1 hadj3
  have hx_lt6 : length (vsub p3 p0) / upperRadius < 6 := by
    have htri : length (vsub p3 p0) ≤ length (vsub p1 p0) + length (vsub p2 p1) + length (vsub p3 p2) := by
      have heq : vsub p3 p0 = vadd (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2) := by
        ext <;> dsimp [vsub, vadd] <;> ring
      rw [heq]
      linarith [m29_triangle_le (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2),
        m29_triangle_le (vsub p1 p0) (vsub p2 p1)]
    rw [div_lt_iff₀ hu]; linarith
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hang_eq : angle p0 p3 = min d (2 * Real.pi - d) := hid.2.2.2.2
  by_contra hge; push Not at hge
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hang_ge2 : 2 ≤ angle p0 p3 := by rw [hang_eq]; exact le_min hge (by linarith)
  have hang_le_pi : angle p0 p3 ≤ Real.pi := (angle_mem_Icc p0 p3).2
  have hsin_ge : (838 / 1000 : ℝ) < Real.sin (angle p0 p3 / 2) := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (show (1 : ℝ) ≤ angle p0 p3 / 2 by linarith)
    linarith [m29_sin1_gt]
  have hr1 : M0 < length p0 / upperRadius := (lemma_B1_radial_band D hT.1 a).1
  have hr2 : M0 < length p3 / upperRadius := (lemma_B1_radial_band D hT.1 (ownerStep D m a)).1
  have hsq_eq := sqDist_div_U_sq_eq_chordSq p0 p3
  unfold DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.chordSq at hsq_eq
  have hsq_len : sqDist p0 p3 / upperRadius ^ 2 = (length (vsub p3 p0) / upperRadius) ^ 2 := by
    rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  rw [hsq_len] at hsq_eq
  have h4M2 : 4 * M0 ^ 2 * Real.sin (angle p0 p3 / 2) ^ 2 ≤ (length (vsub p3 p0) / upperRadius) ^ 2 := by
    have hprod : M0 ^ 2 ≤ (length p0 / upperRadius) * (length p3 / upperRadius) := by
      rw [show M0 ^ 2 = M0 * M0 by ring]
      exact mul_le_mul hr1.le hr2.le (by linarith) (by linarith)
    have hsq_nn := sq_nonneg (length p0 / upperRadius - length p3 / upperRadius)
    nlinarith [sq_nonneg (Real.sin (angle p0 p3 / 2))]
  have h2M_gt6 : 6 < 2 * M0 * Real.sin (angle p0 p3 / 2) := by nlinarith
  have hx_nn : 0 ≤ length (vsub p3 p0) / upperRadius := div_nonneg (length_nonneg _) hu.le
  nlinarith

private theorem m29_enclosedInterior_swap (D : RadialStrictVoronoiCover 30 radius)
    (u v : Fin D.m) (S : Finset D.Face) :
    enclosedInterior D v u S = enclosedInterior D u v S := by
  ext z; simp only [enclosedInterior, Finset.mem_filter, Finset.mem_sdiff, Finset.pair_comm]

/-- Exact `ZMod 2` cycle filling for ANY 3-edge chain `O_a — u — v — O_{a+m}` (independent of `D.m`). -/
private theorem m29_three_edge_cap_cycle_filling (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    ∃ S : Finset D.Face,
      let I : Finset (Fin D.m) := enclosedInterior D u v S
      (∀ z ∈ I, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin m)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
      m + 1 + 2 * I.card ≤ S.card ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  let L := m + 3
  let w : Fin L → Fin D.m := fun t =>
    if t.val ≤ m then D.boundary.owner (ownerStep D t.val a)
    else if t.val = m + 1 then v
    else u
  have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
  have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
  have hwInj : Function.Injective w := by
    intro x y h; dsimp only [w] at h
    split_ifs at h with hx hy hy hx1 hy1 hy1 hx1 hy1
    · have hsh : boundaryShift D a x.val = boundaryShift D a y.val := by
        rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h
      exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh)
    · exact (hvNotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (huNotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hvNotB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact Fin.ext (by omega)
    · exact (huv h.symm).elim
    · exact (huNotB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact (huv h).elim
    · exact Fin.ext (by dsimp [L] at *; omega)
  have hadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t)) := by
    intro t
    have hrot_val : (finRotate L t).val = (t.val + 1) % L := finRotate_val t
    by_cases hlt : t.val < m
    · have hr : (finRotate L t).val = t.val + 1 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
        Function.iterate_succ_apply' D.boundary.next t.val a
      have hw1 : w t = D.boundary.owner (ownerStep D t.val a) := by dsimp [w]; rw [ite_eq_left (by omega)]
      have hw2 : w (finRotate L t) = D.boundary.owner (D.boundary.next (ownerStep D t.val a)) := by
        dsimp [w]; rw [hr, ite_eq_left (by omega), hstep]
      rw [hw1, hw2]; exact boundary_next_adjacent D _
    · by_cases hm_eq : t.val = m
      · have hr : (finRotate L t).val = m + 1 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
        have hw1 : w t = D.boundary.owner (ownerStep D m a) := by dsimp [w]; rw [hm_eq, ite_eq_left le_rfl]
        have hw2 : w (finRotate L t) = v := by dsimp [w]; rw [hr, ite_eq_right (by omega), ite_eq_left rfl]
        rw [hw1, hw2]; exact hadj3.symm
      · by_cases hm1_eq : t.val = m + 1
        · have hr : (finRotate L t).val = m + 2 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          have hw1 : w t = v := by dsimp [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl]
          have hw2 : w (finRotate L t) = u := by dsimp [w]; rw [hr, ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hw1, hw2]; exact hadj2.symm
        · have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
          have hr : (finRotate L t).val = 0 := by rw [hrot_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
          have hw1 : w t = u := by dsimp [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hw2 : w (finRotate L t) = D.boundary.owner a := by dsimp [w]; rw [hr, ite_eq_left (by omega)]; rfl
          rw [hw1, hw2]; exact hadj1.symm
  let cyc := cycleChainOfWalk D w hadjW
  have hcl := cycleChainOfWalk_closed D w hadjW
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cyc hcl
  let S : Finset D.Face := Finset.univ.filter (fun f => coeff f ≠ 0)
  have hcoeff_eq_ind : coeff = faceIndicator D S := by
    funext f; simp only [faceIndicator, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : coeff f = 0
    · simp [h0]
    · simp [m29_zmod2_eq_one_of_ne_zero h0]
  have hfillS : (∑ f, faceIndicator D S f • faceBoundary f) = cyc := hcoeff_eq_ind ▸ hfill
  have hWalkEdge_inj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hadjW t)) := by
    intro x y h
    have hval := congrArg Subtype.val h
    change ({w x, w (finRotate L x)} : Finset (Fin D.m)) = {w y, w (finRotate L y)} at hval
    have hxMem : w x ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    have hx1Mem : w (finRotate L x) ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hx1Mem
    rcases hxMem with h1 | h1
    · exact hwInj h1
    · rcases hx1Mem with h2 | h2
      · exfalso
        have h2rot : finRotate L (finRotate L y) = y := by rw [← hwInj h1, hwInj h2]
        have hv := congrArg Fin.val h2rot
        rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
        have hyLt := y.isLt
        by_cases hlt : y.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hmod : (y.val + 1 + 1) % L = y.val + 2 - L := by
            have h1' : y.val + 1 + 1 = (y.val + 2 - L) + L := by dsimp [L]; omega
            calc (y.val + 1 + 1) % L = ((y.val + 2 - L) + L) % L := congrArg (· % L) h1'
              _ = (y.val + 2 - L) % L := Nat.add_mod_right _ _
              _ = y.val + 2 - L := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          rw [hmod] at hv; dsimp [L] at *; omega
      · exact (finRotate L).injective (hwInj h2)
  have hcyc_eval : ∀ e : Edge D.center,
      cyc e = if ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) then 1 else 0 := by
    intro e; unfold cyc cycleChainOfWalk; rw [Finset.sum_apply]
    by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
    · rw [ite_eq_left hex]; obtain ⟨t, rfl⟩ := hex
      rw [Finset.sum_eq_single t]
      · simp [edgeAtom]
      · intro s _ hst; unfold edgeAtom; exact ite_eq_right (hWalkEdge_inj.ne hst.symm)
      · intro h; exact (h (Finset.mem_univ t)).elim
    · rw [ite_eq_right hex]
      exact Finset.sum_eq_zero fun s _ => by unfold edgeAtom; exact ite_eq_right (fun h => hex ⟨s, h⟩)
  have hEdgeWalk_iff : ∀ e : Edge D.center,
      (∃ t : Fin L, e = edgeOfAdjacent (hadjW t)) ↔
      (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
        ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
    intro e; constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · right; right; right; refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        have hr : (finRotate L t).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
          {D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · by_cases hm_eq : t.val = m
        · right; right; left; apply Subtype.ext
          have hr : (finRotate L t).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {v, D.boundary.owner (ownerStep D m a)}
          dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
        · by_cases hm1_eq : t.val = m + 1
          · right; left; apply Subtype.ext
            have hr : (finRotate L t).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {u, v}
            dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr,
              ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm]
          · left; apply Subtype.ext
            have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (finRotate L t).val = 0 := by rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {D.boundary.owner a, u}
            dsimp only [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega), hr,
              ite_eq_left (by omega), Finset.pair_comm]; rfl
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · refine ⟨⟨m + 2, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show m + 2 + 1 = L from rfl, Nat.mod_self]
        change ({D.boundary.owner a, u} : Finset (Fin D.m)) = {w ⟨m + 2, _⟩, w (finRotate L ⟨m + 2, _⟩)}
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr,
          ite_eq_left (Nat.zero_le m), Finset.pair_comm]; rfl
      · refine ⟨⟨m + 1, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        change ({u, v} : Finset (Fin D.m)) = {w ⟨m + 1, _⟩, w (finRotate L ⟨m + 1, _⟩)}
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr,
          ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm]
      · refine ⟨⟨m, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m, by dsimp [L]; omega⟩).val = m + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        change ({v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)) =
          {w ⟨m, _⟩, w (finRotate L ⟨m, _⟩)}
        dsimp only [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        change ({D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset (Fin D.m)) =
          {w ⟨t.val, _⟩, w (finRotate L ⟨t.val, _⟩)}
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
  have hCoeff_eval : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0 := fun e => by
    rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]; simp only [hEdgeWalk_iff]
  have hArc_in : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := by
    intro t
    have h1 : edgeCoefficient (faceIndicator D S)
        (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) =
        faceIndicator D S (boundaryEdgeFace D (ownerStep D t.val a)) := by
      rw [edgeCoefficient_eq_filter]
      have hfilt : Finset.univ.filter (fun f : D.Face =>
          touch f (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)))) =
          {boundaryEdgeFace D (ownerStep D t.val a)} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, touch,
          edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun ⟨h1, h2⟩ => boundaryEdgeFace_unique D _ h1 h2,
          fun h => h ▸ ⟨boundaryEdgeFace_mem_left D _, boundaryEdgeFace_mem_right D _⟩⟩
      rw [hfilt, Finset.sum_singleton]
    rw [hCoeff_eval, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))] at h1
    by_contra hnot; simp [faceIndicator, hnot] at h1
  have hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} := by
    have hSupp : ∀ x y : Fin D.m,
        ((x, y) ∈ directedBoundaryOf D S ∨ (y, x) ∈ directedBoundaryOf D S) ↔
        ∃ t : Fin L, ({x, y} : Finset (Fin D.m)) = {w t, w (finRotate L t)} := by
      intro x y; constructor
      · intro hor
        have hadjXY : VoronoiAdjacent D.center x y := by
          rcases hor with h | h
          · exact directedBoundaryOf_adjacent D h
          · exact (directedBoundaryOf_adjacent D h).symm
        let e := edgeOfAdjacent hadjXY
        have h1 := (edgeCoefficient_faceIndicator_iff D S e hadjXY.1 rfl).1.mpr hor
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e] at h1
        by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, ht⟩ := hex; exact ⟨t, congrArg Subtype.val ht⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 (by decide)
      · rintro ⟨t, hEq⟩
        let e := edgeOfAdjacent (hadjW t)
        have hne : x ≠ y := by
          intro hxy; subst hxy
          have hc := congrArg Finset.card hEq
          have htne : t ≠ finRotate L t := by
            intro h; have := congrArg Fin.val h; rw [finRotate_val] at this
            by_cases hlt : t.val + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show t.val + 1 = L by dsimp [L] at t ⊢; omega, Nat.mod_self] at this
              dsimp [L] at *; omega
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair (hwInj.ne htne)] at hc; omega
        have h1 : edgeCoefficient (faceIndicator D S) e = 1 := by
          rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e, ite_eq_left ⟨t, rfl⟩]
        exact (edgeCoefficient_faceIndicator_iff D S e hne hEq.symm).1.mp h1
    let t0 : Fin L := ⟨0, by dsimp [L]; omega⟩
    have hfwd0 : (w t0, w (finRotate L t0)) ∈ directedBoundaryOf D S := by
      have hrot0 : (finRotate L t0).val = 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L, t0]; omega)]
      have hw0 : w t0 = D.boundary.owner a := by dsimp [w, t0]; rfl
      have hw1 : w (finRotate L t0) = D.boundary.owner (D.boundary.next a) := by
        dsimp only [w]; rw [hrot0, ite_eq_left hm1]; rfl
      rw [hw0, hw1]
      obtain ⟨f0, hf0⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half a
      obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f0 hf0
      rw [boundaryEdgeFace_unique D a h1 h2] at hf0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D a, hArc_in ⟨0, by omega⟩, hf0⟩, ?_⟩
      intro hrev; obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
      have hfull := full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hmemOut : (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈ outerEdges D.boundary :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      rw [← hfull] at hmemOut
      exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hg⟩)
    rw [directedBoundaryOf_simple_cycle_forward D S (by dsimp [L]; omega) w hwInj hSupp t0 hfwd0]
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · left; refine ⟨⟨t.val, hlt⟩, ?_⟩
        have hr : (finRotate L t).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · by_cases hm_eq : t.val = m
        · right; left
          have hr : (finRotate L t).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]
        · by_cases hm1_eq : t.val = m + 1
          · right; right; left
            have hr : (finRotate L t).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr,
              ite_eq_right (by omega), ite_eq_right (by omega)]
          · right; right; right
            have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (finRotate L t).val = 0 := by rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            dsimp only [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega), hr,
              ite_eq_left (by omega)]; rfl
    · rintro (⟨t, rfl⟩ | rfl | rfl | rfl)
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · refine ⟨⟨m, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m, by dsimp [L]; omega⟩).val = m + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        dsimp only [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]
      · refine ⟨⟨m + 1, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr,
          ite_eq_right (by omega), ite_eq_right (by omega)]
      · refine ⟨⟨m + 2, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show m + 2 + 1 = L from rfl, Nat.mod_self]
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr,
          ite_eq_left (Nat.zero_le m)]; rfl
  let V_rim : Finset (Fin D.m) :=
    ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u}
  let I : Finset (Fin D.m) := enclosedInterior D u v S
  have hVrim_eq : V_rim = Finset.univ.image w := by
    ext z; simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨t, rfl⟩ | rfl | rfl)
      · exact ⟨⟨t.val, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_left (by omega)]⟩
      · exact ⟨⟨m + 1, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl]⟩
      · exact ⟨⟨m + 2, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    · rintro ⟨t, rfl⟩; dsimp only [w]; split_ifs with h1 h2
      · exact Or.inl ⟨⟨t.val, by omega⟩, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ I := by
    intro f hfS z hzf
    by_cases hzI : z ∈ D.interiorSites
    · by_cases hzuv : z = u ∨ z = v
      · rcases hzuv with rfl | rfl <;> exact Finset.mem_union_left I (by simp [V_rim])
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hzI, by simp [hzuv]⟩, f, hfS, hzf⟩)
    · refine Finset.mem_union_left I ?_
      have hzB : z ∈ BoundarySites D := not_not.mp ((mem_interiorSites_iff D z).not.mp hzI)
      by_contra hzNotRim; rw [hVrim_eq] at hzNotRim
      have hzero : ∀ e : Edge D.center, z ∈ e.val → edgeCoefficient (faceIndicator D S) e = 0 := by
        intro e hze; rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        refine ite_eq_right fun ⟨t, ht⟩ => ?_
        rw [ht] at hze; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with rfl | rfl
        · exact hzNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        · exact hzNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
      have hf0 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.boundary_site_faces_zero
        D.normalizedCover (faceIndicator D S) z hzB hzero f hzf
      simp [faceIndicator, hfS] at hf0
  have hI_closed : ∀ z ∈ I, ∀ f : D.Face, z ∈ f.val → f ∈ S := by
    intro z hzI
    obtain ⟨hzSdiff, f0, hf0S, hzf0⟩ := Finset.mem_filter.mp hzI
    obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
    have hzNotRim : z ∉ Finset.univ.image w := by
      rw [← hVrim_eq]; intro h
      simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at h
      rcases h with ⟨t, _, rfl⟩ | rfl | rfl
      · exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
      · exact hzNotUV (by simp)
      · exact hzNotUV (by simp)
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, z ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hze
      have hnoCyc : edgeCoefficient (faceIndicator D S) e = 0 := by
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        refine ite_eq_right fun ⟨t, ht⟩ => ?_
        rw [ht] at hze; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with rfl | rfl
        · exact hzNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        · exact hzNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
      have hzNeB : z ∉ BoundarySites D := (mem_interiorSites_iff D z).mp hzInt
      have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        unfold directedBoundaryOf at h1
        rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1
        apply m29_zmod2_eq_zero_of_ne_one; intro hc
        rcases h1.mp hc with hm | hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm <;>
          rcases (e.mem_iff z).mp hze with rfl | rfl
        · exact hzNeB (by rw [show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
        · exact hzNeB (by rw [show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hzNeB (by rw [show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hzNeB (by rw [show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd, hfull0, hnoCyc, add_zero]
    have hbf0 : bInd f0 = 0 := by simp [bInd, faceIndicator, hf0S]
    intro f hzf
    have hbf := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.incident_faces_zero_of_one_zero
      D.normalizedCover bInd z hb_zero f0 hzf0 hbf0 f hzf
    by_contra hnot; simp [bInd, faceIndicator, hnot] at hbf
  have hCard : m + 1 + 2 * I.card ≤ S.card := by
    let E_rim : Finset (Edge D.center) := Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hadjW t))
    have hDisjVI : Disjoint V_rim I := by
      rw [Finset.disjoint_left]; intro z hzR hzI
      obtain ⟨hzSdiff, _⟩ := Finset.mem_filter.mp hzI
      obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
      simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hzR
      rcases hzR with ⟨t, _, rfl⟩ | rfl | rfl
      · exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
      · exact hzNotUV (by simp)
      · exact hzNotUV (by simp)
    have hVrim_card : V_rim.card = L := by
      rw [hVrim_eq, Finset.card_image_of_injective _ hwInj, Finset.card_univ, Fintype.card_fin]
    have hErim_card : E_rim.card = L := by
      rw [Finset.card_image_of_injective _ hWalkEdge_inj, Finset.card_univ, Fintype.card_fin]
    have hRim_edges : ∀ e : Edge D.center, e ∈ E_rim ↔ (S.filter (fun f => touch f e)).card = 1 := by
      intro e
      rw [← (edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).2.1,
        edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
      simp only [E_rim, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact ite_eq_left ⟨t, rfl⟩
      · intro h1; by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, rfl⟩ := hex; exact ⟨t, rfl⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 zero_ne_one
    have hRim_conn : ∀ x : Fin D.m → ZMod 2,
        (∀ e ∈ E_rim, x e.src = x e.dst) → ∀ p ∈ V_rim, ∀ q ∈ V_rim, x p = x q := by
      intro x hx
      have hstep : ∀ t : Fin L, x (w t) = x (w (finRotate L t)) := fun t => by
        let e := edgeOfAdjacent (hadjW t)
        have hEq := hx e (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
        have h1 : w t = e.src ∨ w t = e.dst := (e.mem_iff _).mp (by simp [e, edgeOfAdjacent])
        have h2 : w (finRotate L t) = e.src ∨ w (finRotate L t) = e.dst :=
          (e.mem_iff _).mp (by simp [e, edgeOfAdjacent])
        have hrot_ne : finRotate L t ≠ t := fun h => by
          have hv := congrArg Fin.val h; rw [finRotate_val] at hv
          have htL : t.val < L := t.isLt; dsimp [L] at htL
          by_cases hlast : t.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · rw [show t.val + 1 = L by omega, Nat.mod_self] at hv; omega
        have hne_w : w t ≠ w (finRotate L t) := fun h => hrot_ne (hwInj h).symm
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne_w (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hEq
        · rw [h1, h2]; exact hEq.symm
        · exact (hne_w (h1.trans h2.symm)).elim
      have hiter : ∀ k : ℕ, x (w ⟨0, by dsimp [L]; omega⟩) =
          x (w ((finRotate L)^[k] ⟨0, by dsimp [L]; omega⟩)) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ← hstep, ih]
      have hrot_k (t : Fin L) : (finRotate L)^[t.val] ⟨0, by dsimp [L]; omega⟩ = t := by
        have hval (k : ℕ) : ((finRotate L)^[k] ⟨0, by dsimp [L]; omega⟩).val = k % L := by
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod]
        exact Fin.ext ((hval t.val).trans (Nat.mod_eq_of_lt t.isLt))
      intro p hp q hq; rw [hVrim_eq] at hp hq
      obtain ⟨tp, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨tq, _, rfl⟩ := Finset.mem_image.mp hq
      rw [← hrot_k tp, ← hrot_k tq, ← hiter tp.val, ← hiter tq.val]
    have hcap := cap_face_count_ge D S V_rim I E_rim hDisjVI
      ⟨v, by simp [V_rim]⟩ (by rw [hErim_card, hVrim_card]) hSub hI_closed hRim_edges hRim_conn
    rw [hVrim_card] at hcap; dsimp [L] at hcap; omega
  exact ⟨S, hI_closed, hDir, hCard, hCoeff_eval⟩

private theorem m29_threeEdge_half_tax_on_Fout (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (S : Finset D.Face)
    {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (hdir1 : (u, D.boundary.owner a) ∈ directedBoundaryOf D S)
    (hdir2 : (v, u) ∈ directedBoundaryOf D S)
    (hdir3 : (D.boundary.owner (ownerStep D m a), v) ∈ directedBoundaryOf D S) :
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius) +
        edgeFaceTax (length (vsub p3 p2) / upperRadius)) ≤
      ((Finset.univ \ S).card : ℝ) * A0 := by
  intro p0 p1 p2 p3
  have hex_out : ∀ {x y : Fin D.m}, x ∈ D.interiorSites ∨ y ∈ D.interiorSites →
      (x, y) ∈ directedBoundaryOf D S → ∃ g ∈ Finset.univ \ S, x ∈ g.val ∧ y ∈ g.val := by
    intro x y hint hdir
    obtain ⟨f, hfS, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdir).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    have h2nd : ∃ g : D.Face, g ≠ f ∧ x ∈ g.val ∧ y ∈ g.val := by
      rcases hint with hxI | hyI
      · exact interior_edge_second_face_of_mem D hxI f hx hy hxy
      · obtain ⟨g, hgf, hyg, hxg⟩ := interior_edge_second_face_of_mem D hyI f hy hx hxy.symm
        exact ⟨g, hgf, hxg, hyg⟩
    obtain ⟨g, hgf, hxg, hyg⟩ := h2nd
    have hgNotS : g ∉ S := fun hgS => by
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
        (positiveTriangle_valid D.normalizedCover g) x y).mpr
        ⟨hxy, (positiveTriangle_vertices g).symm ▸ hxg, (positiveTriangle_vertices g).symm ▸ hyg⟩
      rcases hor with hfg | hrev
      · exact hgf (directed_edge_unique D.normalizedCover g f (x, y) hfg hfd)
      · exact (Finset.mem_filter.mp hdir).2 (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
    exact ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgNotS⟩, hxg, hyg⟩
  obtain ⟨g1, hg1Out, hu_g1, hoa_g1⟩ := hex_out (Or.inl huInt) hdir1
  obtain ⟨g2, hg2Out, hv_g2, hu_g2⟩ := hex_out (Or.inl hvInt) hdir2
  obtain ⟨g3, hg3Out, hob_g3, hv_g3⟩ := hex_out (Or.inr hvInt) hdir3
  have hnot_all_eq : ¬ (g1 = g2 ∧ g2 = g3) := by
    rintro ⟨rfl, rfl⟩
    have h4sub : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)) ⊆ g1.val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hoa_ne_ob : D.boundary.owner a ≠ D.boundary.owner (ownerStep D m a) := fun h => by
      have hsh : boundaryShift D a 0 = boundaryShift D a m := by
        rw [boundaryShift_zero, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h
      have := (boundaryShift_eq_iff D a (by omega) hmB).mp hsh; omega
    have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
    have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
    have hcard4 : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [show D.boundary.owner a ≠ u from fun h => huNotB (h ▸ D.boundary.owner_boundary a),
            show D.boundary.owner a ≠ v from fun h => hvNotB (h ▸ D.boundary.owner_boundary a), hoa_ne_ob]),
        Finset.card_insert_of_notMem (by simp [huv, show u ≠ D.boundary.owner (ownerStep D m a) from fun h => huNotB (h.symm ▸ D.boundary.owner_boundary _)]),
        Finset.card_pair (show v ≠ D.boundary.owner (ownerStep D m a) from fun h => hvNotB (h.symm ▸ D.boundary.owner_boundary _))]
    have hle3 : g1.val.card ≤ 3 := by rw [← positiveTriangle_vertices g1]; exact Finset.card_le_three
    have := Finset.card_le_card h4sub; omega
  have hdef_face : ∀ (g : D.Face) {x y : Fin D.m}, x ≠ y → x ∈ g.val → y ∈ g.val →
      edgeFaceTax (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ≤
        A0 - scaledFaceArea D g / upperRadius ^ 2 := fun g x y hxy hx hy => by
    unfold edgeFaceTax
    have hsq : (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 =
        sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 := by
      rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
    rw [hsq]; linarith [scaledFaceArea_div_U_sq_le_capFn D hT.1 g hxy hx hy]
  have hq1 := hdef_face g1 hadj1.1 hoa_g1 hu_g1
  have hq2 := hdef_face g2 hadj2.1 hu_g2 hv_g2
  have hq3 := hdef_face g3 hadj3.1 hv_g3 hob_g3
  set Fout : Finset D.Face := Finset.univ \ S
  set defF : D.Face → ℝ := fun f => A0 - scaledFaceArea D f / upperRadius ^ 2
  have hdef_nn : ∀ f : D.Face, 0 ≤ defF f := fun f =>
    sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  have hsum3 : defF g1 + defF g2 + defF g3 ≤ 2 * ∑ f ∈ Fout, defF f := by
    have hind : ∀ g ∈ Fout, defF g = ∑ f ∈ Fout, if g = f then defF f else 0 := fun g hg => by
      rw [Finset.sum_ite_eq Fout g]; simp [hg]
    rw [hind g1 hg1Out, hind g2 hg2Out, hind g3 hg3Out,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases h1 : g1 = f <;> by_cases h2 : g2 = f <;> by_cases h3 : g3 = f
    · exact (hnot_all_eq ⟨h1.trans h2.symm, h2.trans h3.symm⟩).elim
    all_goals simp only [h1, h2, h3, ↓reduceIte]; linarith [hdef_nn f]
  have hsum_def : ∑ f ∈ Fout, defF f =
      (Fout.card : ℝ) * A0 - ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    unfold defF; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem m29_three_edge_cap_short_side_bound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmHi : m ≤ D.B - 10)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)})
    (hCard : m + 1 + 2 * (enclosedInterior D u v S).card ≤ S.card) :
    (enclosedInterior D u v S).card ≤ 2 := by
  have hBmem := hT.2.2.2.1 hm29
  have hB_bounds : 16 ≤ D.B ∧ D.B ≤ 18 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with h | h | h <;> omega
  have hm8 : m ≤ 8 := by omega
  have hmB : m < D.B := by omega
  obtain ⟨sMax, dVN, dVD, dMaxN, hRow, hsMax2, hD⟩ := m29ThreeEdgeRows_exists hBmem hm1 hmHi
  suffices hle : ((enclosedInterior D u v S).card : ℤ) ≤ sMax by omega
  by_contra hgt; push Not at hgt
  have hu := upperRadius_pos
  let arcE : Finset (Fin D.B) := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
  let remE : Finset (Fin D.B) := Finset.univ \ arcE
  have harc_inj : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h =>
    Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp
      (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h))
  have harc_card : arcE.card = m := by
    rw [Finset.card_image_of_injective _ harc_inj, Finset.card_univ, Fintype.card_fin]
  have hrem_card : remE.card = D.B - m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcE)
    simp only [Finset.card_univ, Fintype.card_fin] at h; dsimp only [remE]; omega
  set dCap : ℝ := chainPolarSpan D m a
  have hdCap_pos : 0 < dCap := Finset.sum_pos
    (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdCap_lt2 : dCap < 2 := m29_threeEdge_dCap_lt_two D hT hm1 (by omega) hmB hadj1 hadj2 hadj3
  have hdCap_leM : dCap ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1
    rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      cases m with | zero => omega | succ k => push_cast; ring
    have h2m : 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius + 2 * Real.arcsin upperRadius =
        2 * (m : ℝ) * Real.arcsin upperRadius := by rw [← hm_sub]; ring
    linarith
  have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + dCap = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE ∪ arcE := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left,
      Finset.sum_image (fun _ _ _ _ h => harc_inj h)] at h2pi
    exact h2pi
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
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
  have hl1 : length (vsub q1 q0) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  have hl3 : length (vsub q3 q2) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hr1 := lemma_B1_radial_band D hT.1 a
  have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D m a)
  have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hprod : M0 ^ 2 ≤ r1 * r2 := by
    rw [show M0 ^ 2 = M0 * M0 by ring]; exact mul_le_mul hr1.1.le hr2.1.le hM0_pos.le (by linarith)
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hang_eq : angle p0 p3 = dCap := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith [Real.pi_gt_three])] at h; exact h
  have hcr03 : cross q0 q3 / 2 ≥ M0 ^ 2 * Real.sin dCap / 2 := by
    rw [hcr_div, hid.2.2.2.1]
    have hsin_nn : 0 ≤ Real.sin dCap := Real.sin_nonneg_of_nonneg_of_le_pi hdCap_pos.le (by linarith [Real.pi_gt_three])
    have heq : (length p0 * length p3 * Real.sin dCap) / upperRadius ^ 2 / 2 = (r1 * r2) * Real.sin dCap / 2 := by
      dsimp only [p0, p3, r1, r2, scaledNormRadius]; field_simp [hu.ne']
    rw [heq]; linarith [mul_le_mul_of_nonneg_right hprod hsin_nn]
  have hxsq : sqNorm (vsub q0 q3) ≥ 2 * M0 ^ 2 * (1 - Real.cos dCap) := by
    have h1 : sqNorm (vsub q0 q3) = sqDist p0 p3 / upperRadius ^ 2 := by
      rw [sqDist_eq]; dsimp [sqNorm, vsub, dot, q0, q3]; field_simp [hu.ne']; ring
    rw [h1, sqDist_div_U_sq_eq_chordSq p0 p3, hang_eq, chordSq_eq_cos]
    have hsq_nn := sq_nonneg (r1 - r2)
    have h1mc_nn : 0 ≤ 1 - Real.cos dCap := by linarith [Real.cos_le_one dCap]
    have h2 : r1 * r2 * (1 - Real.cos dCap) ≥ M0 ^ 2 * (1 - Real.cos dCap) :=
      mul_le_mul_of_nonneg_right hprod h1mc_nn
    change r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos dCap ≥ _
    linarith
  obtain ⟨hg1, hg2⟩ := m29_three_edge_two_u_lb q0 q1 q2 q3 hl1 hl2 hl3 hdCap_pos hdCap_lt2 hcr03 hxsq
  set capArea : ℝ :=
    (cross q0 q1 + cross q1 q2 + cross q2 q3) / 2 +
    (1 / 2) * (edgeFaceTax (length (vsub q1 q0)) +
      edgeFaceTax (length (vsub q2 q1)) + edgeFaceTax (length (vsub q3 q2)))
  have hFout_eq : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      (cross q0 q1 + cross q1 q2 + cross q2 q3) / 2 := by
    rw [outsideFaces_scaled_area_eq D S, hDir]
    let arcDir : Finset (Fin D.m × Fin D.m) :=
      (Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))
    let chDir : Finset (Fin D.m × Fin D.m) :=
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}
    have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
    have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
    have hdisjAC : Disjoint arcDir chDir := by
      rw [Finset.disjoint_left]; intro e heA heC
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp heA
      simp only [chDir, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at heC
      rcases heC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvNotB (h ▸ D.boundary.owner_boundary _)
      · exact hvNotB (h ▸ D.boundary.owner_boundary _)
      · exact huNotB (h ▸ D.boundary.owner_boundary _)
    have harcD_inj : Function.Injective (fun t : Fin m =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := fun x y h =>
      harc_inj (D.owner_injective (congrArg Prod.fst h))
    have hsum_arc : (∑ e ∈ arcDir, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        ∑ j ∈ arcE, scaledSectorArea D j / upperRadius ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => harcD_inj h),
        Finset.sum_image (fun _ _ _ _ h => harc_inj h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross]; ring
    have hsum_ch : (∑ e ∈ chDir, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        -(cross q0 q1 + cross q1 q2 + cross q2 q3) / 2 := by
      dsimp only [chDir]
      rw [Finset.sum_insert (by simp [show (D.boundary.owner (ownerStep D m a), v) ≠ (v, u) from fun h => hvNotB ((Prod.mk.inj h).1 ▸ D.boundary.owner_boundary _),
            show (D.boundary.owner (ownerStep D m a), v) ≠ (u, D.boundary.owner a) from fun h => huNotB ((Prod.mk.inj h).1 ▸ D.boundary.owner_boundary _)]),
        Finset.sum_insert (by simp [show (v, u) ≠ (u, D.boundary.owner a) from fun h => huv (Prod.mk.inj h).1.symm]),
        Finset.sum_singleton]
      rw [hcr_div p0 p1, hcr_div p1 p2, hcr_div p2 p3]; dsimp only [p0, p1, p2, p3, cross]; ring
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE ∪ arcE := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    rw [Finset.sum_union hdisjAC, hsum_arc, hsum_ch, Finset.sum_div]
    conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left]
    ring
  have hhtax := m29_threeEdge_half_tax_on_Fout D hT S hm1 hmB huInt hvInt huv hadj1 hadj2 hadj3
    (by rw [hDir]; simp) (by rw [hDir]; simp) (by rw [hDir]; simp)
  dsimp only at hhtax
  rw [← hlen_div p0 p1, ← hlen_div p1 p2, ← hlen_div p2 p3] at hhtax
  have hFout_card : ((Finset.univ \ S).card : ℝ) ≤
      ((58 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) := by
    have hf_eul := face_count_euler D
    have hcard_sd : (Finset.univ \ S).card + S.card = D.faces.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rwa [Finset.card_univ, Fintype.card_coe] at h
    have hZ : ((Finset.univ \ S).card : ℤ) ≤ 58 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1) := by
      omega
    exact_mod_cast hZ
  have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
      ((58 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0 :=
    (show (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
        ((Finset.univ \ S).card : ℝ) * A0 by dsimp only [capArea]; linarith).trans
      (mul_le_mul_of_nonneg_right hFout_card A0_pos.le)
  exact m29_threeEdgeRow_excluded D hT hRow hD hrem_card hdCap_pos.le hdCap_lt2.le hdCap_leM
    hgap_sum hgeom hg1 hg2

/-- **Unconditional `m = 29` `three_edge_cap` Exclusion Theorem**:
mirrors `Frontend.OverflowBounds.three_edge_cap_excluded_of_cover` for `D.m = 29`
(`B ∈ {16, 17, 18}`), with zero calculus and zero open hypotheses. -/
theorem m29_three_edge_cap_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    ∃ S : Finset D.Face,
      let I1 : Finset (Fin D.m) := enclosedInterior D u v S
      let I2 : Finset (Fin D.m) := enclosedInterior D u v (Finset.univ \ S)
      (∀ z ∈ I1, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
      (∀ z ∈ I2, ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
      (I1.card ≤ 2 ∨ I2.card ≤ 2) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  obtain ⟨S, hI1_cl, hDir1, hCard1, hCoeff1⟩ :=
    m29_three_edge_cap_cycle_filling D a hm1 hmB huInt hvInt huv hadj1 hadj2 hadj3
  let a' := ownerStep D m a
  let m' := D.B - m
  have hm'1 : 1 ≤ m' := by omega
  have hm'B : m' < D.B := by omega
  have hstep_back : ownerStep D m' a' = a := by
    dsimp only [a', m']; rw [ownerStep_add, ownerStep_eq_boundaryShift,
      show m + (D.B - m) = D.B by omega]
    apply Fin.ext; rw [← ownerStep_eq_boundaryShift, m29_ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') v := hadj3.symm
  have hadj2' : VoronoiAdjacent D.center v u := hadj2.symm
  have hadj3' : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a')) := by
    rw [hstep_back]; exact hadj1.symm
  obtain ⟨S2, hI2_cl, hDir2, hCard2, hCoeff2⟩ :=
    m29_three_edge_cap_cycle_filling D a' hm'1 hm'B hvInt huInt huv.symm hadj1' hadj2' hadj3'
  have hS2_eq : S2 = Finset.univ \ S := by
    have hdiff0 : (∑ f : D.Face, (faceIndicator D S f + faceIndicator D S2 f +
        faceIndicator D Finset.univ f) • faceBoundary f) = 0 := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      change edgeCoefficient (faceIndicator D S) e + edgeCoefficient (faceIndicator D S2) e +
        edgeCoefficient (faceIndicator D Finset.univ) e = 0
      rw [hCoeff1 e, hCoeff2 e]
      have hfull_eq : edgeCoefficient (faceIndicator D Finset.univ) e =
          if ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k) then 1 else 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        unfold directedBoundaryOf at h1
        rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1
        by_cases hex : ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k)
        · rw [ite_eq_left hex]; obtain ⟨k, rfl⟩ := hex; apply h1.mpr
          have hmem : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ outerEdges D.boundary :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          have hsrc := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inl rfl)
          have hdst := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inr rfl)
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hsrc hdst
          rcases hsrc with hs | hs <;> rcases hdst with hd | hd
          · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
          · exact Or.inl (by
              have hp : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
                  ((edgeOfAdjacent (boundary_next_adjacent D k)).src,
                   (edgeOfAdjacent (boundary_next_adjacent D k)).dst) :=
                Prod.ext hs.symm hd.symm
              exact hp ▸ hmem)
          · exact Or.inr (by
              have hp : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
                  ((edgeOfAdjacent (boundary_next_adjacent D k)).dst,
                   (edgeOfAdjacent (boundary_next_adjacent D k)).src) :=
                Prod.ext hd.symm hs.symm
              exact hp ▸ hmem)
          · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
        · rw [ite_eq_right hex]; apply m29_zmod2_eq_zero_of_ne_one; intro hc
          rcases h1.mp hc with hm | hm <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
          · apply hex; refine ⟨k, Subtype.ext ?_⟩
            rw [e.val_eq, show e.src = D.boundary.owner k from (congrArg Prod.fst hk).symm,
              show e.dst = D.boundary.owner (D.boundary.next k) from (congrArg Prod.snd hk).symm]; rfl
          · apply hex; refine ⟨k, Subtype.ext ?_⟩
            rw [e.val_eq, show e.dst = D.boundary.owner k from (congrArg Prod.fst hk).symm,
              show e.src = D.boundary.owner (D.boundary.next k) from (congrArg Prod.snd hk).symm,
              Finset.pair_comm]; rfl
      rw [hfull_eq]
      have he1_eq : edgeOfAdjacent hadj1 = edgeOfAdjacent hadj3' := Subtype.ext (by
        change ({D.boundary.owner a, u} : Finset (Fin D.m)) =
          {u, D.boundary.owner (ownerStep D m' a')}; rw [hstep_back, Finset.pair_comm])
      have he2_eq : edgeOfAdjacent hadj2 = edgeOfAdjacent hadj2' := Subtype.ext (Finset.pair_comm _ _)
      have he3_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hadj1' := Subtype.ext (Finset.pair_comm _ _)
      have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
      have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
      have hch_not_bnd : ∀ k : Fin D.B,
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj1 ∧
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj2 ∧
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj3 := fun k => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hm' : u ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {D.boundary.owner a, u} from congrArg Subtype.val h]; simp
          rcases Finset.mem_insert.mp hm' with h | h
          · exact huNotB (h ▸ D.boundary.owner_boundary _)
          · exact huNotB (Finset.mem_singleton.mp h ▸ D.boundary.owner_boundary _)
        · have hm' : u ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {u, v} from congrArg Subtype.val h]; simp
          rcases Finset.mem_insert.mp hm' with h | h
          · exact huNotB (h ▸ D.boundary.owner_boundary _)
          · exact huNotB (Finset.mem_singleton.mp h ▸ D.boundary.owner_boundary _)
        · have hm' : v ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {v, D.boundary.owner (ownerStep D m a)} from congrArg Subtype.val h]; simp
          rcases Finset.mem_insert.mp hm' with h | h
          · exact hvNotB (h ▸ D.boundary.owner_boundary _)
          · exact hvNotB (Finset.mem_singleton.mp h ▸ D.boundary.owner_boundary _)
      have hkb_split : ∀ k : Fin D.B,
          (∃ t : Fin m, k = ownerStep D t.val a) ↔ ¬ (∃ t : Fin m', k = ownerStep D t.val a') := fun k => by
        let d := (k.val + D.B - a.val) % D.B
        have hd_lt : d < D.B := Nat.mod_lt _ D.boundary.count_pos
        have hk_eq : k = ownerStep D d a := by
          apply Fin.ext; rw [m29_ownerStep_val]
          have ha := a.isLt; have hk := k.isLt
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a.val + (k.val + D.B - a.val) = k.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        constructor
        · rintro ⟨t1, ht1⟩ ⟨t2, ht2⟩
          have h1 : boundaryShift D a t1.val = boundaryShift D a (m + t2.val) := by
            rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift, ← ownerStep_add]
            exact ht1.symm.trans ht2
          have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp h1; omega
        · intro hno
          by_cases hlt : d < m
          · exact ⟨⟨d, hlt⟩, hk_eq⟩
          · exfalso; apply hno; refine ⟨⟨d - m, by omega⟩, ?_⟩
            dsimp only [a']; rw [ownerStep_add, show m + (d - m) = d by omega]; exact hk_eq
      have hpair_bnd : ∀ k1 k2 : Fin D.B,
          edgeOfAdjacent (boundary_next_adjacent D k1) = edgeOfAdjacent (boundary_next_adjacent D k2) →
          k1 = k2 := fun k1 k2 h => by
        have hval : ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} : Finset (Fin D.m)) =
            {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} := congrArg Subtype.val h
        have h7 := seven_le_boundary D
        have hm' : D.boundary.owner k1 ∈ ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) := by
          rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with h1 | h1
        · exact D.owner_injective h1
        · exfalso
          have hk1 : k1 = D.boundary.next k2 := D.owner_injective h1
          have hm2 : D.boundary.owner (D.boundary.next k1) ∈
              ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) := by
            rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h2 | h2
          · have h2' : D.boundary.next (D.boundary.next k2) = k2 := hk1 ▸ D.owner_injective h2
            have hsh : boundaryShift D k2 2 = boundaryShift D k2 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact h2'
            have := (boundaryShift_eq_iff D k2 (by omega) (by omega)).mp hsh; omega
          · have h2'' := D.boundary.next_injective (hk1 ▸ D.owner_injective h2)
            exact (boundary_next_adjacent D k2).1 (congrArg D.boundary.owner h2''.symm)
      by_cases hch : e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3
      · have hnb : ¬ ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k) := fun ⟨k, hk⟩ => by
          rw [hk] at hch; rcases hch with h | h | h
          · exact (hch_not_bnd k).1 h
          · exact (hch_not_bnd k).2.1 h
          · exact (hch_not_bnd k).2.2 h
        have hch2 : e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨ e = edgeOfAdjacent hadj3' := by
          rcases hch with h | h | h
          · exact Or.inr (Or.inr (h.trans he1_eq))
          · exact Or.inr (Or.inl (h.trans he2_eq))
          · exact Or.inl (h.trans he3_eq)
        rw [ite_eq_left (by tauto), ite_eq_left (by tauto), ite_eq_right hnb]; decide
      · by_cases hbnd : ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k)
        · obtain ⟨k, rfl⟩ := hbnd
          have hch2 : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1' ∨
              edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2' ∨
              edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3') := by
            rw [← he1_eq, ← he2_eq, ← he3_eq]; rintro (h | h | h)
            · exact hch (Or.inr (Or.inr h))
            · exact hch (Or.inr (Or.inl h))
            · exact hch (Or.inl h)
          by_cases hin1 : ∃ t : Fin m, k = ownerStep D t.val a
          · have h1 : ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) :=
              let ⟨t, ht⟩ := hin1; ⟨t, by rw [ht]⟩
            have h2 : ¬ ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) := fun ⟨t, ht⟩ =>
              (hkb_split k).mp hin1 ⟨t, hpair_bnd _ _ ht⟩
            rw [ite_eq_left (Or.inr (Or.inr (Or.inr h1))),
              ite_eq_right (by rintro (h | h | h | h); exact hch2 (Or.inl h); exact hch2 (Or.inr (Or.inl h)); exact hch2 (Or.inr (Or.inr h)); exact h2 h),
              ite_eq_left ⟨k, rfl⟩]; decide
          · have hin2 : ∃ t : Fin m', k = ownerStep D t.val a' :=
              not_not.mp ((hkb_split k).not.mp hin1)
            have h1 : ¬ ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := fun ⟨t, ht⟩ =>
              hin1 ⟨t, hpair_bnd _ _ ht⟩
            have h2 : ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) :=
              let ⟨t, ht⟩ := hin2; ⟨t, by rw [ht]⟩
            rw [ite_eq_right (by rintro (h | h | h | h); exact hch (Or.inl h); exact hch (Or.inr (Or.inl h)); exact hch (Or.inr (Or.inr h)); exact h1 h),
              ite_eq_left (Or.inr (Or.inr (Or.inr h2))), ite_eq_left ⟨k, rfl⟩]; decide
        · have hch2 : ¬ (e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨ e = edgeOfAdjacent hadj3') := by
            rw [← he1_eq, ← he2_eq, ← he3_eq]; rintro (h | h | h)
            · exact hch (Or.inr (Or.inr h))
            · exact hch (Or.inr (Or.inl h))
            · exact hch (Or.inl h)
          rw [ite_eq_right (by rintro (h | h | h | ⟨t, ht⟩); exact hch (Or.inl h); exact hch (Or.inr (Or.inl h)); exact hch (Or.inr (Or.inr h)); exact hbnd ⟨_, ht⟩),
            ite_eq_right (by rintro (h | h | h | ⟨t, ht⟩); exact hch2 (Or.inl h); exact hch2 (Or.inr (Or.inl h)); exact hch2 (Or.inr (Or.inr h)); exact hbnd ⟨_, ht⟩),
            ite_eq_right hbnd]; decide
    have hlin := Fintype.linearIndependent_iff.mp
      (faceBoundary_linearIndependent D.normalizedCover) _ hdiff0
    ext f; have hf0 := hlin f
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hfS : f ∈ S <;> by_cases hfS2 : f ∈ S2 <;> simp [faceIndicator, hfS, hfS2] at hf0 ⊢
  rw [hS2_eq, m29_enclosedInterior_swap] at hI2_cl
  have hno_mid : ¬ (D.B - 10 < m ∧ D.B - 10 < m') := by
    rintro ⟨h1, h2⟩
    have hBmem := hT.2.2.2.1 hm29
    have hB_bounds : 16 ≤ D.B ∧ D.B ≤ 18 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
      rcases hBmem with h | h | h <;> omega
    have hd1 := m29_threeEdge_dCap_lt_two D hT hm1 (by omega) hmB hadj1 hadj2 hadj3
    have hd2 := m29_threeEdge_dCap_lt_two D hT hm'1 (by omega) hm'B hadj1' hadj2' hadj3'
    have hsum : chainPolarSpan D m a + chainPolarSpan D m' a' = 2 * Real.pi := by
      have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
      let A1 := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
      let A2 := (Finset.univ : Finset (Fin m')).image (fun t => ownerStep D t.val a')
      have hinj1 : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h =>
        Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp
          (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h))
      have hinj2 : Function.Injective (fun t : Fin m' => ownerStep D t.val a') := fun x y h =>
        Fin.ext ((boundaryShift_eq_iff D a' (by omega) (by omega)).mp
          (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h))
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hk1
        obtain ⟨t2, _, ht2⟩ := Finset.mem_image.mp hk2
        have hsh : boundaryShift D a t1.val = boundaryShift D a (m + t2.val) := by
          rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift, ← ownerStep_add]; exact ht2.symm
        have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh; omega
      have hunion : A1 ∪ A2 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
        Finset.sum_image (fun _ _ _ _ h => hinj2 h)] at h2pi
      exact h2pi
    linarith [Real.pi_gt_three]
  refine ⟨S, hI1_cl, hI2_cl, ?_, hCoeff1⟩
  by_cases hm_lo : m ≤ D.B - 10
  · exact Or.inl (m29_three_edge_cap_short_side_bound D hT hm29 a hm1 hm_lo huInt hvInt huv
      hadj1 hadj2 hadj3 S hDir1 hCard1)
  · by_cases hm_hi : m' ≤ D.B - 10
    · right
      have h := m29_three_edge_cap_short_side_bound D hT hm29 a' hm'1 hm_hi hvInt huInt huv.symm
        hadj1' hadj2' hadj3' S2 hDir2 hCard2
      rwa [hS2_eq, m29_enclosedInterior_swap] at h
    · exact (hno_mid ⟨by omega, by omega⟩).elim

private theorem m29_exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ D.interiorSites) : ∃ f : D.Face, v ∈ f.val := by
  have h4 := interior_degree_ge_four D hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center v).card by omega)
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  rcases ((edgeOfAdjacent hadj).mem_iff v).mp (by simp [edgeOfAdjacent]) with h | h
  · exact ⟨f, h ▸ hf1⟩
  · exact ⟨f, h ▸ hf2⟩

private theorem m29_deep_site_forces_three_inside (D : RadialStrictVoronoiCover 30 radius)
    {S : Finset D.Face} {x y z : Fin D.m} {f : D.Face}
    (hzD : z ∈ DeepSites D) (hzf : z ∈ f.val) (hfS : f ∈ S)
    (hxNotD : x ∉ DeepSites D) (hyNotD : y ∉ DeepSites D)
    (hI_cl : ∀ w ∈ enclosedInterior D x y S, ∀ g : D.Face, w ∈ g.val → g ∈ S) :
    3 ≤ (enclosedInterior D x y S).card := by
  let I := enclosedInterior D x y S
  have hzNotXY : z ∉ ({x, y} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxNotD (h ▸ hzD), fun h => hyNotD (h ▸ hzD)⟩
  have hzI : z ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨DeepSites_subset_interior D hzD, hzNotXY⟩, f, hfS, hzf⟩
  have hsub : insert z (neighbors D.center z \ {x, y}) ⊆ I := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hzI
    · obtain ⟨hwn, hwNotXY⟩ := Finset.mem_sdiff.mp hwN
      have hadj : VoronoiAdjacent D.center z w := mem_neighbors.mp hwn
      have hwInt := deep_neighbor_mem_interior D hzD hadj
      obtain ⟨g, hzg, hwg⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have hz_in : z ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff z).mp (by simp [edgeOfAdjacent]) with hs | hd
        · exact hs ▸ hzg
        · exact hd ▸ hwg
      have hw_in : w ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with hs | hd
        · exact hs ▸ hzg
        · exact hd ▸ hwg
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwInt, hwNotXY⟩, g, hI_cl z hzI g hz_in, hw_in⟩
  have hzNotN : z ∉ neighbors D.center z \ {x, y} := fun h =>
    (mem_neighbors.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have h4 := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
  have hcard_sd : (neighbors D.center z).card - 2 ≤ (neighbors D.center z \ {x, y}).card := by
    have h1 := Finset.card_sdiff_add_card_inter (neighbors D.center z) {x, y}
    have h2 : (neighbors D.center z ∩ {x, y}).card ≤ ({x, y} : Finset (Fin D.m)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ({x, y} : Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzNotN] at hle
  change 3 ≤ I.card; omega

/-- Universal `m = 29` `ZMod 2` core-boundary telescoping into 3-edge caps. -/
private theorem m29_deep_core_telescoping (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    (Q : Finset D.Face) (f0 : D.Face) (hf0Q : f0 ∈ Q)
    (hf0_deep : ∃ z0 ∈ DeepSites D, z0 ∈ f0.val)
    (hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D) :
    ∀ g : D.Face, g ∉ Q →
      ∃ e ∈ directedBoundaryOf D Q,
        ∃ (k1 k2 : Fin D.B),
          VoronoiAdjacent D.center e.1 (D.boundary.owner k1) ∧
          VoronoiAdjacent D.center e.2 (D.boundary.owner k2) ∧
          ((k1 = k2 ∧ g.val = {D.boundary.owner k1, e.1, e.2}) ∨
           ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmB : m < D.B) (S : Finset D.Face),
             ownerStep D m k1 = k2 ∧
             (∀ z ∈ enclosedInterior D e.1 e.2 S, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
             (∀ z ∈ enclosedInterior D e.1 e.2 (Finset.univ \ S), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
             ((enclosedInterior D e.1 e.2 S).card ≤ 2 ∨
               (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 2) ∧
             ((f0 ∉ S ∧ g ∈ S) ∨ (f0 ∈ S ∧ g ∈ Finset.univ \ S))) := by
  have hexB : ∀ s : Fin D.m, s ∈ ShellSites D →
      ∃ k : Fin D.B, VoronoiAdjacent D.center s (D.boundary.owner k) := fun s hs => by
    obtain ⟨_, o, hoB, hadj⟩ := (mem_ShellSites_iff D s).mp hs
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp hoB
    exact ⟨k, hadj⟩
  let bIdx (s : Fin D.m) : Fin D.B :=
    if hs : s ∈ ShellSites D then (hexB s hs).choose else ⟨0, D.boundary.count_pos⟩
  have hbAdj : ∀ s : Fin D.m, s ∈ ShellSites D →
      VoronoiAdjacent D.center s (D.boundary.owner (bIdx s)) := fun s hs => by
    dsimp only [bIdx]; rw [dite_eq_left hs]; exact (hexB s hs).choose_spec
  let dQ := directedBoundaryOf D Q
  have hCap_ex : ∀ (e : Fin D.m × Fin D.m) (he : e ∈ dQ),
      ∃ C : Finset D.Face,
        f0 ∉ C ∧
        (∀ E : Edge D.center,
          (¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)) →
          edgeCoefficient (faceIndicator D C) E =
            edgeAtom (edgeOfAdjacent (directedBoundaryOf_adjacent D he)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.1 (hQ_shell e he).1)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.2 (hQ_shell e he).2)) E) ∧
        (∀ g ∈ C,
          (bIdx e.1 = bIdx e.2 ∧ g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
          ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmB : m < D.B) (S : Finset D.Face),
            ownerStep D m (bIdx e.1) = bIdx e.2 ∧
            (∀ z ∈ enclosedInterior D e.1 e.2 S, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
            (∀ z ∈ enclosedInterior D e.1 e.2 (Finset.univ \ S), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
            ((enclosedInterior D e.1 e.2 S).card ≤ 2 ∨
              (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 2) ∧
            ((f0 ∉ S ∧ g ∈ S) ∨ (f0 ∈ S ∧ g ∈ Finset.univ \ S))) := by
    intro e he
    have hsh1 := (hQ_shell e he).1
    have hsh2 := (hQ_shell e he).2
    have hadjE := directedBoundaryOf_adjacent D he
    have hb1 := hbAdj e.1 hsh1
    have hb2 := hbAdj e.2 hsh2
    have h12_ne : e.1 ≠ e.2 := hadjE.1
    by_cases hbk : bIdx e.1 = bIdx e.2
    · have hb2' : VoronoiAdjacent D.center e.2 (D.boundary.owner (bIdx e.1)) := hbk ▸ hb2
      obtain ⟨fe, hfeVal⟩ := three_cycle_is_face D hb1.symm hadjE hb2'
      have hf0_ne : f0 ≠ fe := fun hEq => by
        obtain ⟨z0, hz0D, hz0f⟩ := hf0_deep
        rw [hEq, hfeVal] at hz0f; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0f
        rcases hz0f with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1 hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2 hz0D
      refine ⟨{fe}, by simp [hf0_ne], fun E _ => ?_,
        fun g hg => Or.inl ⟨hbk, (Finset.mem_singleton.mp hg) ▸ hfeVal⟩⟩
      have hcoeff_single : edgeCoefficient (faceIndicator D {fe}) E = faceBoundary fe E := by
        unfold edgeCoefficient; rw [Finset.sum_eq_single fe]
        · simp [faceIndicator]
        · intro g _ hne; simp [faceIndicator, hne]
        · intro h; exact (h (Finset.mem_univ fe)).elim
      rw [hcoeff_single]
      have hne_ob1 := hb1.1.symm
      have hne_ob2 := hb2'.1.symm
      have he12_ne_1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
        have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by
          rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact hne_ob1 h'
        · exact hne_ob2 (Finset.mem_singleton.mp h')
      have he12_ne_2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
        have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by
          rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
        rw [← hbk] at hm
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact hne_ob1 h'
        · exact hne_ob2 (Finset.mem_singleton.mp h')
      have he1_ne_2 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
        have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset (Fin D.m)) =
            {e.2, D.boundary.owner (bIdx e.2)} := congrArg Subtype.val h
        rw [← hbk] at hval
        have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.1)} : Finset _) := by rw [← hval]; simp
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact h12_ne h'
        · exact hne_ob1 (Finset.mem_singleton.mp h').symm
      unfold faceBoundary touch; rw [hfeVal]; unfold edgeAtom
      by_cases h1 : E = edgeOfAdjacent hadjE
      · rw [h1]; simp only [he12_ne_1, he12_ne_2, ↓reduceIte, add_zero]
        apply ite_eq_left; simp [edgeOfAdjacent]
      · by_cases h2 : E = edgeOfAdjacent hb1
        · rw [h2]; simp only [he12_ne_1.symm, he1_ne_2, ↓reduceIte, add_zero]
          apply ite_eq_left; intro x hx
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · by_cases h3 : E = edgeOfAdjacent hb2
          · rw [h3]; simp only [he12_ne_2.symm, he1_ne_2.symm, ↓reduceIte, add_zero]
            apply ite_eq_left; intro x hx
            simp only [edgeOfAdjacent, ← hbk, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · simp only [h1, h2, h3, ↓reduceIte, add_zero]
            refine ite_eq_right fun hsub => ?_
            have hsrc := hsub ((E.mem_iff E.src).mpr (Or.inl rfl))
            have hdst := hsub ((E.mem_iff E.dst).mpr (Or.inr rfl))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc hdst
            rcases hsrc with hs | hs | hs <;> rcases hdst with hd | hd | hd
            · exact E.src_ne_dst (hs.trans hd.symm)
            · exact h2 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.1, _}; rw [Finset.pair_comm]))
            · exact h3 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.2, _}; rw [← hbk, Finset.pair_comm]))
            · exact h2 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.1, _}; rfl))
            · exact E.src_ne_dst (hs.trans hd.symm)
            · exact h1 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.1, e.2}; rfl))
            · exact h3 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.2, _}; rw [← hbk]))
            · exact h1 (Subtype.ext (by rw [E.val_eq, hs, hd]; change _ = {e.1, _}; rw [Finset.pair_comm]))
            · exact E.src_ne_dst (hs.trans hd.symm)
    · let m := ((bIdx e.2).val + D.B - (bIdx e.1).val) % D.B
      have hmB : m < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hstep : ownerStep D m (bIdx e.1) = bIdx e.2 := by
        apply Fin.ext; rw [m29_ownerStep_val]; dsimp only [m]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (bIdx e.1).val + ((bIdx e.2).val + D.B - (bIdx e.1).val) = (bIdx e.2).val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (bIdx e.2).isLt]
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hstep; exact hbk hstep
      have hadj3 : VoronoiAdjacent D.center e.2 (D.boundary.owner (ownerStep D m (bIdx e.1))) := by
        rw [hstep]; exact hb2
      obtain ⟨S, hI1, hI2, hle2, hCoeff⟩ :=
        m29_three_edge_cap_excluded_of_cover D hT hm29 (bIdx e.1) hm1 hmB
          (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) h12_ne
          hb1.symm hadjE hadj3
      let C : Finset D.Face := if f0 ∈ S then Finset.univ \ S else S
      refine ⟨C, by dsimp [C]; split_ifs with h <;> simp [h], fun E hEnotBnd => ?_, fun g hg => ?_⟩
      · have hC_coeff : edgeCoefficient (faceIndicator D C) E = edgeCoefficient (faceIndicator D S) E := by
          dsimp [C]; split_ifs with hf0S
          · have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) E = 0 := by
              have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ E E.src_ne_dst E.val_eq).1
              unfold directedBoundaryOf at h1
              rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1
              apply m29_zmod2_eq_zero_of_ne_one; intro hc
              rcases h1.mp hc with hm | hm <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
              · exact hEnotBnd ⟨k, Subtype.ext (by
                  rw [E.val_eq, show E.src = D.boundary.owner k from (congrArg Prod.fst hk).symm,
                    show E.dst = D.boundary.owner (D.boundary.next k) from (congrArg Prod.snd hk).symm]; rfl)⟩
              · exact hEnotBnd ⟨k, Subtype.ext (by
                  rw [E.val_eq, show E.dst = D.boundary.owner k from (congrArg Prod.fst hk).symm,
                    show E.src = D.boundary.owner (D.boundary.next k) from (congrArg Prod.snd hk).symm,
                    Finset.pair_comm]; rfl)⟩
            have hind : faceIndicator D (Finset.univ \ S) =
                fun f => faceIndicator D Finset.univ f + faceIndicator D S f := by
              funext f; by_cases hf : f ∈ S <;> simp [faceIndicator, hf]
            have hadd : edgeCoefficient (faceIndicator D (Finset.univ \ S)) E =
                edgeCoefficient (faceIndicator D Finset.univ) E + edgeCoefficient (faceIndicator D S) E := by
              rw [hind]; simp only [edgeCoefficient, add_mul, Finset.sum_add_distrib]
            rw [hfull0, zero_add] at hadd
            exact hadd
          · rfl
        rw [hC_coeff, hCoeff E]
        have hno_t : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) :=
          fun ⟨t, ht⟩ => hEnotBnd ⟨_, ht⟩
        have he1_eq : edgeOfAdjacent hb1.symm = edgeOfAdjacent hb1 := Subtype.ext (Finset.pair_comm _ _)
        have he3_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hb2 := Subtype.ext (by
          change ({e.2, D.boundary.owner (ownerStep D m (bIdx e.1))} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)}
          rw [hstep])
        have he12_ne_1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
          have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset _) := by
            rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
          rcases Finset.mem_insert.mp hm with h' | h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh1)
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (Finset.mem_singleton.mp h' ▸ hsh2)
        have he12_ne_2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
          have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset _) := by
            rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
          rcases Finset.mem_insert.mp hm with h' | h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh1)
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (Finset.mem_singleton.mp h' ▸ hsh2)
        have he1_ne_2 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
          have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} :=
            congrArg Subtype.val h
          have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset _) := by rw [← hval]; simp
          rcases Finset.mem_insert.mp hm with h' | h'
          · exact h12_ne h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _)
              ((Finset.mem_singleton.mp h').symm ▸ hsh1)
        rw [he1_eq, he3_eq]; unfold edgeAtom
        by_cases h1 : E = edgeOfAdjacent hadjE
        · rw [h1]; simp [he12_ne_1, he12_ne_2]
        · by_cases h2 : E = edgeOfAdjacent hb1
          · rw [h2]; simp [he12_ne_1.symm, he1_ne_2]
          · by_cases h3 : E = edgeOfAdjacent hb2
            · rw [h3]; simp [he12_ne_2.symm, he1_ne_2.symm]
            · simp [h1, h2, h3, hno_t]
      · right; refine ⟨m, hm1, hmB, S, hstep, hI1, hI2, hle2, ?_⟩
        dsimp only [C] at hg; split_ifs at hg with hf0S
        · exact Or.inr ⟨hf0S, hg⟩
        · exact Or.inl ⟨hf0S, hg⟩
  let capOf (e : Fin D.m × Fin D.m) : Finset D.Face :=
    if he : e ∈ dQ then (hCap_ex e he).choose else ∅
  let F : D.Face → ZMod 2 := fun f =>
    faceIndicator D Q f + ∑ e ∈ dQ, faceIndicator D (capOf e) f
  let T : Finset D.Face := Finset.univ.filter (fun f => F f ≠ 0)
  have hF_eq_ind : F = faceIndicator D T := by
    funext f; simp only [faceIndicator, T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : F f = 0
    · simp [h0]
    · rw [ite_eq_left h0]; exact m29_zmod2_eq_one_of_ne_zero h0
  have hf0T : f0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, by
    have hsum0 : (∑ e ∈ dQ, faceIndicator D (capOf e) f0) = 0 :=
      Finset.sum_eq_zero fun e he => by
        have hnot : f0 ∉ capOf e := by dsimp [capOf]; rw [dite_eq_left he]; exact (hCap_ex e he).choose_spec.1
        simp [faceIndicator, hnot]
    dsimp only [F]; rw [hsum0, add_zero]; simp [faceIndicator, hf0Q]⟩
  have hT_sub_outer : directedBoundaryOf D T ⊆ outerEdges D.boundary := by
    intro uv huv; by_contra hnotOut
    have hadjUV := directedBoundaryOf_adjacent D huv
    let E := edgeOfAdjacent hadjUV
    have hEnotBnd : ¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) := fun ⟨k, hk⟩ => by
      have hval : ({uv.1, uv.2} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} :=
        congrArg Subtype.val hk
      have hm1 : uv.1 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      have hm2 : uv.2 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact hadjUV.1 (h1.trans h2.symm)
      · exact hnotOut (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1.symm h2.symm⟩)
      · obtain ⟨f, _, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp huv).1
        have hmemOut : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ outerEdges D.boundary :=
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
        rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hmemOut
        exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, by rwa [← h2, ← h1]⟩)
      · exact hadjUV.1 (h1.trans h2.symm)
    have hcoeff1 : edgeCoefficient (faceIndicator D T) E = 1 :=
      (edgeCoefficient_faceIndicator_iff D T E hadjUV.1 rfl).1.mpr (Or.inl huv)
    rw [← hF_eq_ind] at hcoeff1
    have hcoeff_expand : edgeCoefficient F E =
        edgeCoefficient (faceIndicator D Q) E + ∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E := by
      unfold edgeCoefficient; simp only [F, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
    rw [hcoeff_expand] at hcoeff1
    have hsum_cap : (∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E) =
        edgeCoefficient (faceIndicator D Q) E := by
      have hterm : ∀ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E =
          (if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) +
          ((if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
           (if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0)) := fun e he => by
        have hspec := (hCap_ex e he).choose_spec.2.1 E hEnotBnd
        have hcap_eq : capOf e = (hCap_ex e he).choose := by dsimp [capOf]; rw [dite_eq_left he]
        rw [hcap_eq, hspec]; unfold edgeAtom; simp only [Subtype.ext_iff, edgeOfAdjacent, add_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hpartA : (∑ e ∈ dQ, if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) =
          edgeCoefficient (faceIndicator D Q) E := by
        have hno_rev : ∀ x y : Fin D.m, (x, y) ∈ dQ → (y, x) ∉ dQ := fun x y h hrev =>
          (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hrev).1
        have hiff := (edgeCoefficient_faceIndicator_iff D Q E E.src_ne_dst E.val_eq).1
        by_cases h1 : (E.src, E.dst) ∈ dQ
        · rw [hiff.mpr (Or.inl h1), Finset.sum_eq_single (E.src, E.dst)]
          · exact ite_eq_left E.val_eq
          · intro e he hne; refine ite_eq_right fun hEq => ?_
            have h1' : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have h2' : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
            rcases h1' with ha | ha <;> rcases h2' with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact hne (Prod.ext ha hb)
            · exact hno_rev E.src E.dst h1 ((Prod.ext ha hb : e = (E.dst, E.src)) ▸ he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
          · intro h; exact (h h1).elim
        · by_cases h2 : (E.dst, E.src) ∈ dQ
          · rw [hiff.mpr (Or.inr h2), Finset.sum_eq_single (E.dst, E.src)]
            · exact ite_eq_left (E.val_eq.trans (Finset.pair_comm _ _))
            · intro e he hne; refine ite_eq_right fun hEq => ?_
              have h1' : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              have h2' : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
              rcases h1' with ha | ha <;> rcases h2' with hb | hb
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
              · exact h1 ((Prod.ext ha hb : e = (E.src, E.dst)) ▸ he)
              · exact hne (Prod.ext ha hb)
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · intro h; exact (h h2).elim
          · have hzero : edgeCoefficient (faceIndicator D Q) E = 0 :=
              m29_zmod2_eq_zero_of_ne_one fun hc => by rcases hiff.mp hc with h | h; exact h1 h; exact h2 h
            rw [hzero]
            refine Finset.sum_eq_zero fun e he => ite_eq_right fun hEq => ?_
            have h1' : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have h2' : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
            rcases h1' with ha | ha <;> rcases h2' with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact h1 ((Prod.ext ha hb : e = (E.src, E.dst)) ▸ he)
            · exact h2 ((Prod.ext ha hb : e = (E.dst, E.src)) ▸ he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
      have hpartB : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
          (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) = 0 := by
        by_cases hexS : ∃ s ∈ ShellSites D, E.val = {s, D.boundary.owner (bIdx s)}
        · obtain ⟨s, hsSh, hEs⟩ := hexS
          have huniq : ∀ x ∈ ShellSites D, E.val = {x, D.boundary.owner (bIdx x)} ↔ x = s := fun x hxSh =>
            ⟨fun hEx => by
              have hm : x ∈ ({s, D.boundary.owner (bIdx s)} : Finset _) := by rw [← hEs, hEx]; simp
              rcases Finset.mem_insert.mp hm with rfl | hB
              · rfl
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
                  (D.boundary.owner_boundary _) ((Finset.mem_singleton.mp hB) ▸ hxSh)).elim,
             fun hx => hx ▸ hEs⟩
          have hS1 : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.1 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [huniq e.1 (hQ_shell e he).1]
          have hS2 : (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.2 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [huniq e.2 (hQ_shell e he).2]
          rw [hS1, hS2, directedBoundaryOf_out_eq_in D Q s]; exact CharTwo.add_self_eq_zero _
        · rw [Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.1, (hQ_shell e he).1, h⟩,
            Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.2, (hQ_shell e he).2, h⟩,
            add_zero]
      rw [hpartA, hpartB, add_zero]
    rw [hsum_cap, CharTwo.add_self_eq_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  have hT_univ : T = Finset.univ := by
    by_contra hne
    exact DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0T⟩ hne hT_sub_outer
  intro g hgNotQ
  have hFg : F g ≠ 0 := (Finset.mem_filter.mp (show g ∈ T from hT_univ ▸ Finset.mem_univ g)).2
  have hsum_ne : (∑ e ∈ dQ, faceIndicator D (capOf e) g) ≠ 0 := by
    simpa [F, faceIndicator, hgNotQ] using hFg
  have hex : ∃ e ∈ dQ, g ∈ capOf e := by
    by_contra hnone; push Not at hnone
    exact hsum_ne (Finset.sum_eq_zero fun e he => by simp [faceIndicator, hnone e he])
  obtain ⟨e, he, hgC⟩ := hex
  rw [show capOf e = (hCap_ex e he).choose by dsimp [capOf]; rw [dite_eq_left he]] at hgC
  exact ⟨e, he, bIdx e.1, bIdx e.2, hbAdj e.1 (hQ_shell e he).1, hbAdj e.2 (hQ_shell e he).2,
    (hCap_ex e he).choose_spec.2.2 g hgC⟩

end M29Topology

/-- **Unconditional `m = 29` `noP3` on `pureShellSites D` (`hM29NoP3` core)**:
no pure-shell vertex on any `m = 29` competitor `D` (`ResidualTarget D`) has `≥ 2`
pure-shell neighbors. -/
theorem m29_noP3_pureShell_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    ∀ s ∈ pureShellSites D,
      (neighbors D.center s ∩ pureShellSites D).card ≤ 1 ∧
      (∀ t ∈ neighbors D.center s ∩ pureShellSites D,
        neighbors D.center t ∩ pureShellSites D = {s}) := by
  intro s hs
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ DeepSites D, z ∈ f.val)
  have hdeep_pos : 0 < (DeepSites D).card := by
    rw [DeepSites_card]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0D⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hz0f0⟩ := m29_exists_face_of_interior D (DeepSites_subset_interior D hz0D)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0D, hz0f0⟩
  have hsSh : s ∈ ShellSites D := (Finset.mem_filter.mp hs).1
  obtain ⟨gs, hsgs⟩ := m29_exists_face_of_interior D (ShellSites_subset_interior D hsSh)
  have hgsNotQ : gs ∉ Q := fun hQ => by
    obtain ⟨z, hzD, hzg⟩ := (Finset.mem_filter.mp hQ).2
    have hne : z ≠ s := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hsSh (h ▸ hzD)
    exact (Finset.mem_filter.mp hs).2 z hzD (adjacent_of_face D gs hne hzg hsgs).symm
  have hQ_deepShell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hnotD : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ DeepSites D := fun w hw hwD => by
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hwD) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hwD) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', w, hwD, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hds : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ deepShellSites D := fun w hw hwf => by
      have hwNotD := hnotD w hw
      have hne : z ≠ w := fun h => hwNotD (h ▸ hzD)
      have hadj : VoronoiAdjacent D.center z w := adjacent_of_face D f hne hzf hwf
      have hwInt := deep_neighbor_mem_interior D hzD hadj
      have hwSh : w ∈ ShellSites D := by
        rcases site_trichotomy D w with hb | hsh | hd
        · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
        · exact hsh
        · exact (hwNotD hd).elim
      exact Finset.mem_filter.mpr ⟨hwSh, z, hzD, hadj.symm⟩
    exact ⟨hds e.1 (Or.inl rfl) hx, hds e.2 (Or.inr rfl) hy⟩
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D := fun e he =>
    ⟨(Finset.mem_filter.mp (hQ_deepShell e he).1).1, (Finset.mem_filter.mp (hQ_deepShell e he).2).1⟩
  obtain ⟨e, he, k1, _, _, _, hcase⟩ :=
    m29_deep_core_telescoping D hT hm29 Q f0 hf0Q ⟨z0, hz0D, hz0f0⟩ hQ_shell gs hgsNotQ
  have hds1 := (hQ_deepShell e he).1
  have hds2 := (hQ_deepShell e he).2
  have hpure_not_xy : ∀ t ∈ pureShellSites D, t ∉ ({e.1, e.2} : Finset (Fin D.m)) := fun t ht hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds1
      exact (Finset.mem_filter.mp ht).2 z hzD hadj
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds2
      exact (Finset.mem_filter.mp ht).2 z hzD hadj
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).2
  have hCap : ∃ I : Finset (Fin D.m),
      s ∈ I ∧ (∀ w ∈ I, ∀ t ∈ pureShellSites D, VoronoiAdjacent D.center w t → t ∈ I) ∧ I.card ≤ 2 := by
    rcases hcase with ⟨_, hgsVal⟩ | ⟨_, _, _, S, _, hI1, hI2, hle2, hside⟩
    · rw [hgsVal] at hsgs; simp only [Finset.mem_insert, Finset.mem_singleton] at hsgs
      rcases hsgs with h | h | h
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary k1) hsSh).elim
      · exact (hpure_not_xy s hs (by simp [h])).elim
      · exact (hpure_not_xy s hs (by simp [h])).elim
    · have hstep_in : ∀ (A : Finset D.Face),
          (∀ w ∈ enclosedInterior D e.1 e.2 A, ∀ g : D.Face, w ∈ g.val → g ∈ A) →
          gs ∈ A →
          let IA := enclosedInterior D e.1 e.2 A
          s ∈ IA ∧ ∀ w ∈ IA, ∀ t ∈ pureShellSites D, VoronoiAdjacent D.center w t → t ∈ IA := by
        intro A hAcl hgsA IA
        refine ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hsSh, hpure_not_xy s hs⟩, gs, hgsA, hsgs⟩,
          fun w hw t ht hadj => ?_⟩
        obtain ⟨g, hg1, hg2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
        have hw_g : w ∈ g.val := by
          rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with h | h
          · exact h ▸ hg1
          · exact h ▸ hg2
        have ht_g : t ∈ g.val := by
          rcases ((edgeOfAdjacent hadj).mem_iff t).mp (by simp [edgeOfAdjacent]) with h | h
          · exact h ▸ hg1
          · exact h ▸ hg2
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨ShellSites_subset_interior D (Finset.mem_filter.mp ht).1, hpure_not_xy t ht⟩,
          g, hAcl w hw g hw_g, ht_g⟩
      rcases hside with ⟨hf0NotS, hgsS⟩ | ⟨hf0S, hgsNotS⟩
      · have h2 := m29_deep_site_forces_three_inside D hz0D hz0f0
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩) hxNotD hyNotD hI2
        obtain ⟨hsI, hcl⟩ := hstep_in S hI1 hgsS
        exact ⟨_, hsI, hcl, hle2.resolve_right (fun h => absurd (Nat.le_trans h2 h) (by decide))⟩
      · have h1 := m29_deep_site_forces_three_inside D hz0D hz0f0 hf0S hxNotD hyNotD hI1
        obtain ⟨hsI, hcl⟩ := hstep_in (Finset.univ \ S) hI2 hgsNotS
        exact ⟨_, hsI, hcl, hle2.resolve_left (fun h => absurd (Nat.le_trans h1 h) (by decide))⟩
  obtain ⟨I, hsI, hcl, hI2⟩ := hCap
  have hsub1 : insert s (neighbors D.center s ∩ pureShellSites D) ⊆ I := fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hsI
    · obtain ⟨hwn, hwp⟩ := Finset.mem_inter.mp hw'
      exact hcl s hsI w hwp (mem_neighbors.mp hwn)
  have hsNotN : s ∉ neighbors D.center s ∩ pureShellSites D := fun h =>
    (mem_neighbors.mp (Finset.mem_inter.mp h).1).1 rfl
  refine ⟨by have h := Finset.card_le_card hsub1; rw [Finset.card_insert_of_notMem hsNotN] at h; omega,
    fun t ht => ?_⟩
  obtain ⟨htn, htp⟩ := Finset.mem_inter.mp ht
  have hadj_st := mem_neighbors.mp htn
  have htI : t ∈ I := hcl s hsI t htp hadj_st
  have hI_eq : I = {s, t} := by
    apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair hadj_st.1]; exact hI2)).symm
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hwn, hwp⟩
    have hadj_tw := mem_neighbors.mp hwn
    have hwI : w ∈ I := hcl t htI w hwp hadj_tw
    rw [hI_eq] at hwI; simp only [Finset.mem_insert, Finset.mem_singleton] at hwI
    exact hwI.resolve_right (fun h => hadj_tw.1 h.symm)
  · rintro rfl; exact ⟨mem_neighbors.mpr hadj_st.symm, hs⟩

/-- **Unconditional `m = 29` `hM29NoP3` (`survivingPureShell` form)**:
matches the exact `hM29NoP3` / `K4M29NoP3At` signature in `FlowDuality.DispatchTable`. -/
theorem m29_noP3_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) {B0 : ℕ} (E : K4ExcisedComplex D B0) :
    ∀ v ∈ survivingPureShell D E,
      (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1 := by
  intro v hv
  have hvP : v ∈ pureShellSites D := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E hv
  have hsub : neighbors D.center v ∩ survivingPureShell D E ⊆
      neighbors D.center v ∩ pureShellSites D :=
    Finset.inter_subset_inter_left (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_subset_pureShell E)
  exact (Finset.card_le_card hsub).trans (m29_noP3_pureShell_of_cover D hT hm29 v hvP).1

/-- **Unconditional `m = 29` `hM29NonAdjD2` Closure**:
no `m = 29, d = 2` competitor `D` (`ResidualTarget D`) can have two non-adjacent deep sites. -/
theorem m29_nonAdjD2_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (N : NonAdjacentTwoDeep D) : False := by
  have hz₁ : N.d0 ∈ DeepSites D := by rw [N.deep_eq]; simp
  have hz₂ : N.d1 ∈ DeepSites D := by rw [N.deep_eq]; simp
  have hne : N.d0 ≠ N.d1 := N.d0_ne_d1
  have hnotAdj := N.not_adj
  let Q : Finset D.Face := Finset.univ.filter (fun f => N.d0 ∈ f.val)
  obtain ⟨f0, hz1f0⟩ := m29_exists_face_of_interior D (DeepSites_subset_interior D hz₁)
  obtain ⟨g0, hz2g0⟩ := m29_exists_face_of_interior D (DeepSites_subset_interior D hz₂)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, hz1f0⟩
  have hg0NotQ : g0 ∉ Q := fun hgQ =>
    hnotAdj (adjacent_of_face D g0 hne (Finset.mem_filter.mp hgQ).2 hz2g0)
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    have hz1f : N.d0 ∈ f.val := (Finset.mem_filter.mp hfQ).2
    have hnot_z1 : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ≠ N.d0 := fun w hw hEq => by
      subst hEq
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hz₁) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hz₁) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hsh : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ ShellSites D := fun w hw hwf => by
      have hne1 := hnot_z1 w hw
      have hadj1 : VoronoiAdjacent D.center N.d0 w := adjacent_of_face D f hne1.symm hz1f hwf
      have hwInt := deep_neighbor_mem_interior D hz₁ hadj1
      rcases site_trichotomy D w with hb | hsh | hd
      · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
      · exact hsh
      · rw [N.deep_eq] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact (hne1 rfl).elim
        · exact (hnotAdj hadj1).elim
    exact ⟨hsh e.1 (Or.inl rfl) hx, hsh e.2 (Or.inr rfl) hy⟩
  obtain ⟨e, he, k1, _, _, _, hcase⟩ :=
    m29_deep_core_telescoping D hT hm29 Q f0 hf0Q ⟨N.d0, hz₁, hz1f0⟩ hQ_shell g0 hg0NotQ
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).2
  rcases hcase with ⟨_, hg0Val⟩ | ⟨_, _, _, S, _, hI1, hI2, hle2, hside⟩
  · rw [hg0Val] at hz2g0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz2g0
    rcases hz2g0 with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary k1) hz₂
    · exact hxNotD (h ▸ hz₂)
    · exact hyNotD (h ▸ hz₂)
  · rcases hside with ⟨hf0NotS, hg0S⟩ | ⟨hf0S, hg0NotS⟩
    · have h1 := m29_deep_site_forces_three_inside D hz₂ hz2g0 hg0S hxNotD hyNotD hI1
      have h2 := m29_deep_site_forces_three_inside D hz₁ hz1f0
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩) hxNotD hyNotD hI2
      rcases hle2 with h | h <;> exact absurd (Nat.le_trans (by assumption) h) (by decide)
    · have h1 := m29_deep_site_forces_three_inside D hz₁ hz1f0 hf0S hxNotD hyNotD hI1
      have h2 := m29_deep_site_forces_three_inside D hz₂ hz2g0 hg0NotS hxNotD hyNotD hI2
      rcases hle2 with h | h <;> exact absurd (Nat.le_trans (by assumption) h) (by decide)

/-- **Unconditional All-`d` `m = 29` `DeepGraphConnected D` Theorem**:
mirrors `Frontend.GeometricBounds.deepGraphConnected_of_m30` for every `m = 29` competitor `D`. -/
theorem m29_deepGraphConnected_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    DeepGraphConnected D := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hnotReach
  let Reach : Fin D.m → Fin D.m → Prop :=
    Relation.ReflTransGen (fun a b => a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ VoronoiAdjacent D.center a b)
  let C₁ : Finset (Fin D.m) := (DeepSites D).filter (fun z => Reach z₁ z)
  have hz₁C₁ : z₁ ∈ C₁ := Finset.mem_filter.mpr ⟨hz₁, Relation.ReflTransGen.refl⟩
  have hz₂NotC₁ : z₂ ∉ C₁ := fun h => hnotReach (Finset.mem_filter.mp h).2
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ C₁, z ∈ f.val)
  obtain ⟨f0, hz₁f0⟩ := m29_exists_face_of_interior D (DeepSites_subset_interior D hz₁)
  obtain ⟨g0, hz₂g0⟩ := m29_exists_face_of_interior D (DeepSites_subset_interior D hz₂)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z₁, hz₁C₁, hz₁f0⟩
  have hg0NotQ : g0 ∉ Q := fun hgQ => by
    obtain ⟨z, hzC₁, hzg0⟩ := (Finset.mem_filter.mp hgQ).2
    have hne : z ≠ z₂ := fun h => hz₂NotC₁ (h ▸ hzC₁)
    exact hnotReach ((Finset.mem_filter.mp hzC₁).2.tail
      ⟨(Finset.mem_filter.mp hzC₁).1, hz₂, adjacent_of_face D g0 hne hzg0 hz₂g0⟩)
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzC₁, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hzD : z ∈ DeepSites D := (Finset.mem_filter.mp hzC₁).1
    have hnotC₁ : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ C₁ := fun w hw hwC₁ => by
      have hwInt := DeepSites_subset_interior D (Finset.mem_filter.mp hwC₁).1
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ hwInt) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ hwInt) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', w, hwC₁, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hsh : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ ShellSites D := fun w hw hwf => by
      have hwNotC₁ := hnotC₁ w hw
      have hne : z ≠ w := fun h => hwNotC₁ (h ▸ hzC₁)
      have hadj : VoronoiAdjacent D.center z w := adjacent_of_face D f hne hzf hwf
      have hwInt := deep_neighbor_mem_interior D hzD hadj
      rcases site_trichotomy D w with hb | hsh | hd
      · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
      · exact hsh
      · exfalso; exact hwNotC₁ (Finset.mem_filter.mpr
          ⟨hd, (Finset.mem_filter.mp hzC₁).2.tail ⟨hzD, hd, hadj⟩⟩)
    exact ⟨hsh e.1 (Or.inl rfl) hx, hsh e.2 (Or.inr rfl) hy⟩
  obtain ⟨e, he, k1, _, _, _, hcase⟩ :=
    m29_deep_core_telescoping D hT hm29 Q f0 hf0Q ⟨z₁, hz₁, hz₁f0⟩ hQ_shell g0 hg0NotQ
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).2
  rcases hcase with ⟨_, hg0Val⟩ | ⟨_, _, _, S, _, hI1, hI2, hle2, hside⟩
  · rw [hg0Val] at hz₂g0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂g0
    rcases hz₂g0 with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary k1) hz₂
    · exact hxNotD (h ▸ hz₂)
    · exact hyNotD (h ▸ hz₂)
  · rcases hside with ⟨hf0NotS, hg0S⟩ | ⟨hf0S, hg0NotS⟩
    · have h1 := m29_deep_site_forces_three_inside D hz₂ hz₂g0 hg0S hxNotD hyNotD hI1
      have h2 := m29_deep_site_forces_three_inside D hz₁ hz₁f0
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩) hxNotD hyNotD hI2
      rcases hle2 with h | h <;> exact absurd (Nat.le_trans (by assumption) h) (by decide)
    · have h1 := m29_deep_site_forces_three_inside D hz₁ hz₁f0 hf0S hxNotD hyNotD hI1
      have h2 := m29_deep_site_forces_three_inside D hz₂ hz₂g0 hg0NotS hxNotD hyNotD hI2
      rcases hle2 with h | h <;> exact absurd (Nat.le_trans (by assumption) h) (by decide)

/-- **Unconditional `hMultiDeepM29` Closure** (exact `FlowDuality.DispatchTable` signature!). -/
theorem m29_multiDeep_deepGraphConnected_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    3 ≤ deepCount D → DeepGraphConnected D :=
  fun _ => m29_deepGraphConnected_of_cover D hT hm29

end DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
