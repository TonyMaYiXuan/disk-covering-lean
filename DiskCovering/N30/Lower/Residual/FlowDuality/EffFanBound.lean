module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups
public import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroEarParams
public import DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
public import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups

@[expose] public section

/-!
Eliminates the LAST geometric residual (`hEffLe2`) across ALL `a = 0` `K4` slices
(`fd[147, 149, 188, 202]`, the unique `4` slices with `gMax = 2, d = 2, e1 = 1, e2 = 0,
c2 = 1, n = 30`) by closing their `gThrPrice = 3` partners directly inside `k4BunPayloads`:

- **`fd[165]`** = `k4BunPayloads[4][5]` (`Part04[5]`, `B = 17, K = 11, d = 2, e1 = 1, e2 = 0,
  a = 0, f = 0, sMin = 0, exactS = 0, allowS1 = 1, maxC2 = 1, gMax = 4, s1gMax = 3, gThr = 3,
  useIc = 0, factoredC6 = 1, degDMin = 4, degDMax = 8, degCap = 8, maxMp = 0, reg = 1, no00 = 0,
  exclCore = []`) covers `fd[147]` (`c1 = 0`) and `fd[202]` (`c1 ≥ 1`).
- **`fd[174]`** = `k4BunPayloads[4][7]` (`Part04[7]`, `B = 18, K = 10`, identical remaining
  header fields) covers `fd[149]` (`c1 = 0`) and `fd[188]` (`c1 = 1`).

Key theorems:
1. `fd165_loc`, `fd174_loc`, `fd165_and_fd174_headers_ok`, `fd165_fc6_opt_ok`,
   `all_20_a0_e1e2_gMax2_exact_audit_ok`.
2. `k4GThr3_matches_and_guards`, `k4GThr3_params_closed`, `refute_k4GThr3_of_effFan3`
   (unified for both `fd[165]` and `fd[174]` and ALL `c1`, discharging `s1gMax = 3` via
   `FlowDuality.ZeroCapEdgeGroups.a0_fanBnds_len_le_max_three_fanDegree` from `∀ tip ∈ singlePocketSites D,
   fanDegree D tip ≤ 3`, which holds vacuously when `c1 = 0` and from `box.gTip.hi ≤ 2` when
   `c1 ≥ 1`).
3. Concrete specializations: `fd165_params_closed`, `refute_fd165_of_effFan3`,
   `fd174_k4_params_closed`, `refute_fd174_k4_of_effFan3`.
4. Unified `by_cases hEff` wrappers for all four `fd ∈ {147, 149, 188, 202}`:
   - `gMax2_four_effFan_le_two` (explicit `fd ∈ [147, 149, 188, 202]` closure).
   - `d2PeelBoxedParams_geom_closed_noEff149` (drops `hEff149` from
     `FlowDuality.BoxAdapter.d2PeelBoxedParams_geom_closed`).
   - `a0_all_159_e1e2_hE1G_fully_closed` (drops `hEffLe2` from
     `FlowDuality.ZeroCapEdgeGroups.a0_all_159_e1e2_hE1G_closed`).
   - `k4A0BundleOk_hBoxCutoffs_e1e2_fully_closed` (drops `hEffLe2` from
     `FlowDuality.ZeroCapEdgeGroups.k4A0BundleOk_hBoxCutoffs_e1e2_closed`).
   - `gMax2_box_invariants_of_partition_mem` (derives the `fd[147, 188, 202]` box invariants
     automatically from `FlowDuality.ZeroCapEdgeGroups.all_20_a0_e1e2_gMax2_boxes_ok`).

Remaining patch-only upstream parameters (both disappear in Patch #7):
- `hShardOnlineOk4: checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2) (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true`
- `hBuild: ∀ (env: SliceEnv) (entries: List Fc6PortEntry), env.c.maxC2 = true → env.p.factoredC6 = 1 → checkK4OnlineSliceEnv env = true → buildFc6Entries env = some entries`
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_degree_ge_four site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites DeepSites_subset_interior siteDegree fanDegree
   singleEarCount quadCapCount attachedLeafCount singlePocketSites singlePocketCount
   doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox MultiDeepCellSpec WitnessKernel gReqByB extractDomainPoint maxTipFanDegree
   multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (CellSubBoxSpec actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert IntCoreTuple checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dddFaces_empty_of_deepCount_le_two TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (TwoDeepSectorData)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (physicalEffFan)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring (d2OuterBoundaryRegime_of_quadCap_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4PocketAndFanGuards K4PocketGuardsAt coreTupleOfEuler)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepVoronoiEdges)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell survivingPocketCounts_eq_of_noLeaf
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry DPState
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   ear2DomainItems checkK4OnlineSliceEnv checkK4OnlineShardPayloads
   materializeK4SliceCert buildFc6Entries)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert K4LeafExcisionStable k4ExcisedClosureData_of_cover
   k4ExcisedClosureData_core_and_wf sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (K4SliceParamBoundsA0 hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   canonicalizeCorridorDecomp_sameCert_gThr)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (onlineDddFKeyOf checkK4BundlePayloadAllGuards_of_shard
   k4_slice_payload_final_closed_a0_effFan)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc actualK4AllShardGuards
   decodeFdBundlePair)
open DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
  (peelBunPayloads peelPotPayloads peelBundleLoc d2PeelBox149 d2PeelBox150
   d2PeelBox181 d2PeelBox201A d2PeelBox201B fd174_gThr_deg_witness)
open DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
  (checkShardFc6Opt all_20_fc6_opt_ok fc6SliceOpt_of_loc fc6_weights_ok_of_check_and_build)
open DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch (actualK4_hK2)
open DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
  (ear2DomainItems_mem_of_a0 a0_canon_fan_length_bridge d2PeelBoxedParams_geom_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups
  (all_20_a0_e1e2_gMax2_boxes_ok a0_fanBnds_len_le_max_three_fanDegree
   a0_fanBnds_len_le_gReqByB_all_B a0_all_159_e1e2_hE1G_closed
   k4A0BundleOk_hBoxCutoffs_e1e2_closed)

open scoped Classical

/-! ## Section 1: Exact Locations & Header Audits for `fd[165]`, `fd[174]`, & `fd[147, 149, 188, 202]` -/

/-- Exact `(pi, bi)` location of `fd[165]` in `k4BunPayloads`: `Part04[5]`. -/
theorem fd165_loc : k4BundleLoc 165 = some (⟨4, by decide⟩, 5) := by
  decide +kernel

/-- Exact `(pi, bi)` location of `fd[174]` in `k4BunPayloads`: `Part04[7]`. -/
theorem fd174_loc : k4BundleLoc 174 = some (⟨4, by decide⟩, 7) := by
  decide +kernel

/-- Exact `fd[165]` `fc6` shard-check export (`Part04[5]`, zero extra `native_decide`). -/
theorem fd165_fc6_opt_ok :
    k4BundleLoc 165 = some (⟨4, by decide⟩, 5) ∧
    checkShardFc6Opt (k4BunPayloads ⟨4, by decide⟩) = true :=
  ⟨fd165_loc, all_20_fc6_opt_ok ⟨4, by decide⟩⟩

/-- Exact `fd[174]` `fc6` shard-check export inside `k4BunPayloads` (`Part04[7]`). -/
theorem fd174_k4_fc6_opt_ok :
    k4BundleLoc 174 = some (⟨4, by decide⟩, 7) ∧
    checkShardFc6Opt (k4BunPayloads ⟨4, by decide⟩) = true :=
  ⟨fd174_loc, all_20_fc6_opt_ok ⟨4, by decide⟩⟩

/-- Exact header predicate for the two `gThr = 3, a = 0, d = 2, e1 = 1, e2 = 0, c2 = 1`
fallback bundles `fd[165]` (`B = 17, K = 11`) and `fd[174]` (`B = 18, K = 10`). -/
def checkK4GThr3Header (fdIdx B K : Nat) : Bool :=
  match decodeFdBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    bun.kind == 101 && bun.nTarget == 30 && bun.slices.size == 1 && pots.size == 1 &&
    let sl := bun.slices.getD 0 default
    sl.B == B && sl.K == K && sl.d == 2 && sl.e1 == 1 && sl.e2 == 0 && sl.a == 0 &&
    sl.fLo == 0 && sl.fHi == 0 && sl.sMin == 0 && sl.exactS == 0 && sl.allowS1 == 1 &&
    sl.maxC2 == 1 && sl.gMax == 4 && sl.s1gMax == 3 && sl.gThrPrice == 3 &&
    sl.useIc == 0 && sl.factoredC6 == 1 &&
    sl.degDMin == 4 && sl.degDMax == 8 && sl.degCap == 8 &&
    sl.maxMp == 0 && sl.reg == 1 && sl.no00 == 0 && sl.exclCore.isEmpty

/-- Both `fd[165]` (`B = 17, K = 11`) and `fd[174]` (`B = 18, K = 10`) satisfy the exact
`checkK4GThr3Header` profile inside `k4BunPayloads`. -/
theorem fd165_and_fd174_headers_ok :
    checkK4GThr3Header 165 17 11 = true ∧
    checkK4GThr3Header 174 18 10 = true := by
  native_decide

/-- Exact `(pi, bi)` locations of the `4` `gMax = 2, a = 0` slices `fd[147, 149, 188, 202]`. -/
theorem gMax2_four_locs_ok :
    k4BundleLoc 147 = some (⟨13, by decide⟩, 13) ∧
    k4BundleLoc 149 = some (⟨5, by decide⟩, 12) ∧
    k4BundleLoc 188 = some (⟨6, by decide⟩, 19) ∧
    k4BundleLoc 202 = some (⟨6, by decide⟩, 21) := by
  decide +kernel

/-- Exhaustive audit across all `20/20` `FlowDuality` shards confirming that EVERY
`a = 0, e1 + e2 > 0, gMax = 2` slice is one of `fd[147, 149, 188, 202]` with `kind ≠ 103`,
`d = 2`, `e1 = 1`, `e2 = 0`, `si = 0`, and exact `(pi, bi, B)`. -/
def checkShardA0E1E2GMax2Exact (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) && sl.gMax == 2 then
          bun.kind != 103 && bun.nTarget == 30 && si == 0 &&
          sl.d == 2 && sl.e1 == 1 && sl.e2 == 0 &&
          ((pi.val == 13 && bi == 13 && sl.B == 17) ||
           (pi.val == 5 && bi == 12 && sl.B == 18) ||
           (pi.val == 6 && bi == 19 && sl.B == 18) ||
           (pi.val == 6 && bi == 21 && sl.B == 17))
        else true

theorem all_20_a0_e1e2_gMax2_exact_audit_ok :
    (List.finRange 20).all checkShardA0E1E2GMax2Exact = true := by
  native_decide

private theorem a0_e1e2_gMax2_exact_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (he : 0 < (bun.slices.getD si default).e1 ∨ 0 < (bun.slices.getD si default).e2)
    (hgm2 : (bun.slices.getD si default).gMax = 2) :
    let sl := bun.slices.getD si default
    bun.kind ≠ 103 ∧ sl.d = 2 ∧ sl.e1 = 1 ∧ sl.e2 = 0 ∧
    (sl.B = 17 ∨ sl.B = 18) := by
  have hSh := List.all_eq_true.mp all_20_a0_e1e2_gMax2_exact_audit_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  have heB : (decide (0 < (bun.slices.getD si default).e1) ||
      decide (0 < (bun.slices.getD si default).e2)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact he
  simp only [ha0, beq_self_eq_true, heB, hgm2, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, and_assoc] at hSl
  rcases hSl with ⟨hK, _, _, hd2, he1, he2, hLocB⟩
  refine ⟨hK, hd2, he1, he2, ?_⟩
  rcases hLocB with ((⟨_, _, h17⟩ | ⟨_, _, h18⟩) | ⟨_, _, h18⟩) | ⟨_, _, h17⟩
  · exact Or.inl h17
  · exact Or.inr h18
  · exact Or.inr h18
  · exact Or.inl h17

private theorem unpack_k4GThr3Header {fdIdx B K : Nat} {pi : Fin 20} {bi : Nat}
    (hLoc : k4BundleLoc fdIdx = some (pi, bi))
    (hChk : checkK4GThr3Header fdIdx B K = true) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.kind = 101 ∧ bun.nTarget = 30 ∧ bun.slices.size = 1 ∧ pots.size = 1 ∧
      let sl := bun.slices.getD 0 default
      sl.B = B ∧ sl.K = K ∧ sl.d = 2 ∧ sl.e1 = 1 ∧ sl.e2 = 0 ∧ sl.a = 0 ∧
      sl.fLo = 0 ∧ sl.fHi = 0 ∧ sl.sMin = 0 ∧ sl.exactS = 0 ∧ sl.allowS1 = 1 ∧
      sl.maxC2 = 1 ∧ sl.gMax = 4 ∧ sl.s1gMax = 3 ∧ sl.gThrPrice = 3 ∧
      sl.useIc = 0 ∧ sl.factoredC6 = 1 ∧
      sl.degDMin = 4 ∧ sl.degDMax = 8 ∧ sl.degCap = 8 ∧
      sl.maxMp = 0 ∧ sl.reg = 1 ∧ sl.no00 = 0 ∧ sl.exclCore.isEmpty = true := by
  unfold checkK4GThr3Header decodeFdBundlePair at hChk
  rw [hLoc] at hChk; dsimp only at hChk
  cases hBOpt : (k4BunPayloads pi)[bi]? with
  | none => rw [hBOpt] at hChk; cases hChk
  | some bPay =>
    cases hPOpt : (k4PotPayloads pi)[bi]? with
    | none => rw [hBOpt, hPOpt] at hChk; cases hChk
    | some pPay =>
      rw [hBOpt, hPOpt] at hChk; dsimp only at hChk
      cases hdB : bPay.decode with
      | none => rw [hdB] at hChk; cases hChk
      | some rawBun =>
        cases hdP : pPay.decode with
        | none => rw [hdB, hdP] at hChk; cases hChk
        | some rawPot =>
          rw [hdB, hdP] at hChk; dsimp only at hChk
          cases hB : decodeK4RawBundle rawBun with
          | none => rw [hB] at hChk; cases hChk
          | some bun =>
            cases hP : decodeK4Pot rawPot with
            | none => rw [hB, hP] at hChk; cases hChk
            | some pots =>
              rw [hB, hP] at hChk
              simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hChk
              obtain ⟨hbi, hBEl⟩ := Array.getElem?_eq_some_iff.mp hBOpt
              obtain ⟨hpi, hPEl⟩ := Array.getElem?_eq_some_iff.mp hPOpt
              rw [← hBEl] at hdB; rw [← hPEl] at hdP
              exact ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, hChk⟩

private theorem initSliceEnv_useIc_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.useIc = (sl.useIc == 1) := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      generalize hsz : ((((if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)).foldl
        (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s => acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey).size != pr.pot.nBlk) = bsz at hinit
      cases bsz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinit
        split at hinit
        · simp only [Option.some.injEq] at hinit; subst hinit
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
          split at hpr
          · cases hpr
          · split at hpr
            · cases hpr
            · cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
              | none => simp [hk] at hpr
              | some knd =>
                cases hds : bun.donors[sl.pid]? with
                | none => simp [hk, hds] at hpr
                | some ds =>
                  cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                  | none => simp [hk, hds, hdm] at hpr
                  | some dm =>
                    simp only [hk, hds, hdm] at hpr
                    generalize hb1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards _ || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget _) = b1 at hpr
                    cases b1
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                      generalize hb2 : (pot.nPB != _ || pot.nQ != _ || pot.nT != _) = b2 at hpr
                      cases b2
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                        cases hpr; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                      · simp only [↓reduceIte] at hpr; cases hpr
                    · simp only [↓reduceIte] at hpr; cases hpr
        · cases hinit
      · simp only [↓reduceIte] at hinit; cases hinit

/-! ## Section 2: Unified `gThr = 3` Closure for `fd[165]` (`B = 17`) & `fd[174]` (`B = 18`) -/

/-- Direct `MatchesK4Family` + `K4PocketGuardsAt` constructor for BOTH `fd[165]` (`B = 17, K = 11`)
and `fd[174]` (`B = 18, K = 10`) with NO restriction on `singlePocketCount D` (`sMin = 0,
exactS = 0, allowS1 = 1`). -/
theorem k4GThr3_matches_and_guards
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B K : Nat} (hBK : B + K = 28)
    (hm30 : D.m = 30) (hB : D.B = B) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 1)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot none = some env)
    (hKind101 : bun.kind = 101) (hN30 : bun.nTarget = 30)
    (hBS : sl.B = B) (hKS : sl.K = K) (hDS : sl.d = 2)
    (hE1S : sl.e1 = 1) (hAS : sl.a = 0) (hE2S : sl.e2 = 0)
    (hFLo : sl.fLo = 0) (hFHi : sl.fHi = 0) (hSMin : sl.sMin = 0) (hExS : sl.exactS = 0)
    (hAllowS1 : sl.allowS1 = 1) (hMaxC2 : sl.maxC2 = 1) (hGThr : sl.gThrPrice = 3)
    (pi1 : Array Int) (entries : List Fc6PortEntry) :
    let cert := materializeK4SliceCert env pi1 entries
    MatchesK4Family D cert ∧
    K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D) := by
  intro cert
  obtain ⟨hwf, hbun, _, _, _, hBF, hBc, hKc, hdc, he1c, hac, he2c, hfLo, hfHi, hsMin,
    hexS, hallowS1, hmaxC2, hgThr, hnTgt⟩ := initSliceEnv_wf hcache hinit
  have hKD : shellCount D = K := by have := site_decomposition D; omega
  have hddd0 : (dddFaces D).card = 0 := by
    rw [dddFaces_empty_of_deepCount_le_two D (by omega)]; simp
  have hKnd : cert.kind = .v4f := by
    have hk := hwf.kind_eq
    rw [hbun, hKind101] at hk
    simpa [cert, materializeK4SliceCert, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] using hk.symm
  have hMatch : MatchesK4Family D cert := {
    m_eq := by change D.m = env.c.nTarget; rw [hnTgt, hN30, hm30]
    BFull_eq := by change D.B = env.c.BFull; rw [hBF, hKind101, hBS, hB]; rfl
    B_eq := by
      simp only [hKnd, reduceCtorEq, ↓reduceIte]
      change env.c.B = D.B; rw [hBc, hBS, hB]
    d_eq := by change deepCount D = env.c.d; rw [hdc, hDS, hd2]
    e1_eq := by
      simp only [hKnd, reduceCtorEq, ↓reduceIte]
      change singleEarCount D = env.c.e1; rw [he1c, hE1S, he1]
    e2_eq := by change quadCapCount D = env.c.e2; rw [he2c, hE2S, hq0]
    a_eq := by change attachedLeafCount D = env.c.a; rw [hac, hAS, ha0]
    K_eq := by change shellCount D = env.c.K + env.c.a; rw [hKc, hac, hKS, hAS, hKD]; omega
    f_ge := by change env.c.fLo ≤ (dddFaces D).card; rw [hfLo, hFLo, hddd0]
    f_le := by change (dddFaces D).card ≤ env.c.fHi; rw [hfHi, hFHi, hddd0]
    c2_zero := fun h _ => by
      change env.c.maxC2 = false at h; rw [hmaxC2, hMaxC2] at h; cases h
    c2_le_one := fun _ => by omega
  }
  have hGuards : K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D) := {
    sMin_le := by change env.c.sMin ≤ singlePocketCount D; rw [hsMin, hSMin]; omega
    exactS_eq := fun h => by
      change env.c.exactS = true at h; rw [hexS, hExS] at h; cases h
    allowS1_false := fun h => by
      change env.c.allowS1 = false at h; rw [hallowS1, hAllowS1] at h; cases h
    c2_zero := fun h => hMatch.c2_zero h (by change env.c.a = 0; rw [hac, hAS])
    c2_le_one := hMatch.c2_le_one
    gThr_witness := fd174_gThr_deg_witness D hT hq0 ha0 he1
      (by change env.c.a = 0; rw [hac, hAS])
      (by change env.c.gThr = 3; rw [hgThr, hGThr]) hEff3
    c2_price_guard := fun _ h0 => by omega
  }
  exact ⟨hMatch, hGuards⟩

/-- Unified `K4SliceParamBoundsA0` closure for `fd[165]` (`B = 17, K = 11`) and `fd[174]`
(`B = 18, K = 10`) directly inside `k4BunPayloads`, working for ALL `c1` under
`hTipLe3: ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3`. -/
theorem k4GThr3_params_closed
    {fdIdx B K : Nat} {pi : Fin 20} {bi : Nat}
    (hB17 : 17 ≤ B) (hB18 : B ≤ 18)
    (hbi : bi < (k4BunPayloads pi).size)
    {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hKind101 : bun.kind = 101) (hN30 : bun.nTarget = 30) (hSz1 : bun.slices.size = 1)
    (hBS : (bun.slices.getD 0 default).B = B)
    (hDS : (bun.slices.getD 0 default).d = 2)
    (hE2S : (bun.slices.getD 0 default).e2 = 0)
    (hMaxC2 : (bun.slices.getD 0 default).maxC2 = 1)
    (hGMax4 : (bun.slices.getD 0 default).gMax = 4)
    (hS1G3 : (bun.slices.getD 0 default).s1gMax = 3)
    (hUseIc0 : (bun.slices.getD 0 default).useIc = 0)
    (hFac1 : (bun.slices.getD 0 default).factoredC6 = 1)
    (hDegMin4 : (bun.slices.getD 0 default).degDMin = 4)
    (hDegMax8 : (bun.slices.getD 0 default).degDMax = 8)
    (hDegCap8 : (bun.slices.getD 0 default).degCap = 8)
    (hMaxMp0 : (bun.slices.getD 0 default).maxMp = 0)
    (hReg1 : (bun.slices.getD 0 default).reg = 1)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false) :
    let _ := (fdIdx, K)
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hm30 : D.m = 30 :=
      hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  intro _ ec hCoreE hWF hm30 hNoP3 CDsub
  have hwfF := initSliceEnv_wf hcache hinit
  have hpEq := hwfF.2.2.2.2.1
  have h0lt : 0 < bun.slices.size := by omega
  have hUseIcF : (materializeK4SliceCert env pi1 entries).useIntCore = false := by
    have hic := initSliceEnv_useIc_eq hinit
    change env.c.useIc = false
    rw [hic, hUseIc0]; rfl
  have hNotCm4 : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwf.kind_eq; rw [hwfF.2.1, hKind101] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
  have hBD : D.B = B := by
    have hm := hMatch.B_eq; simp only [hNotCm4, ↓reduceIte] at hm
    exact hm.symm.trans (hwfF.2.2.2.2.2.2.1.trans hBS)
  have hgM4 : env.p.gMax = 4 := (congrArg (·.gMax) hpEq).trans hGMax4
  have hs1g3 : env.p.s1gMax = 3 := (congrArg (·.s1gMax) hpEq).trans hS1G3
  have hmp0 : env.p.maxMp = 0 := (congrArg (·.maxMp) hpEq).trans hMaxMp0
  have hfac1 : env.p.factoredC6 = 1 := (congrArg (·.factoredC6) hpEq).trans hFac1
  have hmc1 : env.c.maxC2 = true := by
    rw [hwfF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMaxC2]; rfl
  have hRegNe0 : env.p.reg ≠ 0 := by
    rw [congrArg (·.reg) hpEq]; change (bun.slices.getD 0 default).reg ≠ 0; rw [hReg1]; decide
  have hd2E : env.c.d = 2 := hwfF.2.2.2.2.2.2.2.2.1.trans hDS
  have hd2D : deepCount D = 2 := hMatch.d_eq.trans hd2E
  have he2c : (materializeK4SliceCert env pi1 entries).e2 = 0 :=
    hwfF.2.2.2.2.2.2.2.2.2.2.2.1.trans hE2S
  have hgReq4 : gReqByB D.B ≤ 4 := by
    rw [hBD]
    have hcases : B = 17 ∨ B = 18 := by omega
    rcases hcases with rfl | rfl <;> decide
  have hBr := a0_canon_fan_length_bridge D hT hchk hMatch ec.E
    hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00) ha0
  have hFanLe4 (idx) :=
    (a0_fanBnds_len_le_gReqByB_all_B D hT hm30 hConn ec.E hCoreE hWF ha0 (Or.inl he2c) idx).trans hgReq4
  have hCoreG : ∀ j : Fin CDsub.val.R, (CDsub.val.core_sig j).g ≤ env.p.gMax := fun j => by
    obtain ⟨idx, _, _, hEq⟩ := hBr.2.1 j
    rw [hEq, hgM4]; exact hFanLe4 idx
  have hTipG : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True := fun j => by
    have hstep := hBr.2.2 j
    cases hst : CDsub.val.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket tip tipSig _ _ _ _ _ _ =>
      have hstep' := hstep
      have hst' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
          hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)).val.step j = _ := hst
      rw [hst'] at hstep'
      obtain ⟨idx, hV, hSng, hEq⟩ := hstep'
      have hM3 := a0_fanBnds_len_le_max_three_fanDegree D hT hm30 hConn ec.E hCoreE hWF ha0
        (Or.inl he2c) (by omega) idx
      dsimp only at hM3; rw [hV] at hM3
      have hle3 : fanDegree D tip ≤ 3 := hTipLe3 tip hSng
      dsimp only
      rw [hEq, hgM4, hs1g3]
      exact hM3.trans (max_le (by omega) hle3)
  have hDpG : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True := fun j => by
    have hstep := hBr.2.2 j
    cases hst : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      have hstep' := hstep
      have hst' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
          hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)).val.step j = _ := hst
      rw [hst'] at hstep'
      obtain ⟨idxT, idxM, _, _, _, _, hEqT, hEqM⟩ := hstep'
      exact ⟨by rw [hEqT, hgM4]; exact hFanLe4 idxT,
             by rw [hEqM, hgM4]; exact hFanLe4 idxM⟩
  have hLeafEmp : ec.E.excisedLeafSites = ∅ :=
    ec.leafEq.trans (Finset.card_eq_zero.mp (hMatch.a_eq.trans ha0))
  have hCntEq := survivingPocketCounts_eq_of_noLeaf ec.E hLeafEmp
  have hCDcnt := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
    hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
  have hGuardsAt : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CDsub.val.sCount CDsub.val.c2Count :=
    hGuards.castCounts (hCDcnt.1.trans hCntEq.2.2.1) (hCDcnt.2.trans hCntEq.2.2.2)
  have hDom : ∀ j : Fin CDsub.val.R, match CDsub.val.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CDsub.val.core_sig j),
           DPState.ofShellSig (CDsub.val.core_sig (finRotate CDsub.val.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True := by
    have hE := ear2DomainItems_mem_of_a0 hcache hbi hdB hB h0lt hinit CDsub.val hMatch ha0 hGuardsAt.c2_zero
      hCoreG hBr.1 (fun j => by
        have hdp := hDpG j
        cases hst : CDsub.val.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          have hst' : CDsub.val.step j = _ := hst; rw [hst'] at hdp
          exact ⟨hdp.1, hdp.2, by rw [hmp0]; simp; omega⟩)
    intro j; have hj := hE j; cases hst : CDsub.val.step j <;> simp only [hst] at hj ⊢; exact hj
  refine ⟨⟨hCoreG, fun hr => (hRegNe0 hr).elim,
    fun j => by
      have h := hTipG j
      cases hst : CDsub.val.step j <;> simp only [hst] at h ⊢; exact h,
    ?_, ?_, ?_, fun h => by rw [hUseIcF] at h; cases h⟩,
    fun h => by rw [hUseIcF] at h; cases h⟩
  · intro j
    have h := hDpG j
    cases hst : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
      have hst' : CDsub.val.step j = _ := hst; rw [hst'] at h
      simp only [hmp0, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h.1, h.2, by omega⟩
  · intro v hv
    refine ⟨by rw [congrArg (·.degDMin) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ _; rw [hDegMin4]; exact interior_degree_ge_four D (DeepSites_subset_interior D hv),
      fun _ => by rw [congrArg (·.degDMin) hpEq, congrArg (·.degCap) hpEq]; change (bun.slices.getD 0 default).degDMin ≤ (bun.slices.getD 0 default).degCap; omega,
      by rw [congrArg (·.degCap) hpEq]; change 4 ≤ (bun.slices.getD 0 default).degCap; omega,
      fun _ => by rw [congrArg (·.degDMax) hpEq, congrArg (·.degCap) hpEq]; change min _ (bun.slices.getD 0 default).degCap ≤ (bun.slices.getD 0 default).degDMax; rw [hDegMax8, hDegCap8]; exact min_le_right _ _,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun hd1 => by change env.c.d = 1 at hd1; omega,
      fun _ hb0 => by rw [(DiskCovering.N30.Lower.Residual.FlowDuality.OneCapRemainder.d2_branch_and_dss_of_cover D hT hm30 hd2D v hv).2.1] at hb0; cases hb0⟩
  · intro hFac j
    have h := fc6_weights_ok_of_check_and_build hcache hinit
      (fc6SliceOpt_of_loc hbi hdB hB h0lt)
      (hEntSpec hmc1 hfac1) ec.E CDsub.val
      (fun j' => by have hj := hDom j'; cases hs' : CDsub.val.step j' <;> simp only [hs'] at hj ⊢; exact hj)
      hFac j
    cases hst : CDsub.val.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hst' : CDsub.val.step j = _ := hst; rw [hst'] at h; exact h

/-- Unified refutation theorem for `fd[165]` (`B = 17, K = 11`) and `fd[174]` (`B = 18, K = 10`)
directly from `k4BunPayloads` (`Part04`). Works for ANY `c1` under `hTipLe3`. -/
theorem refute_k4GThr3_of_effFan3
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    {fdIdx B K bi : Nat}
    (hB17 : 17 ≤ B) (hB18 : B ≤ 18) (hBK : B + K = 28)
    (hLoc : k4BundleLoc fdIdx = some (⟨4, by decide⟩, bi))
    (hChk : checkK4GThr3Header fdIdx B K = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB : D.B = B) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 1)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) :
    False := by
  let pi : Fin 20 := ⟨4, by decide⟩
  obtain ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hBun, hPots,
    hKind101, hN30, hSz1, _, hBS, hKS, hDS, hE1S, hE2S, hAS, hFLo, hFHi, hSMin, hExS,
    hAllowS1, hMaxC2, hGMax4, hS1G3, hGThr, hUseIc0, hFac1, hDegMin4, hDegMax8, hDegCap8,
    hMaxMp0, hReg1, _, _⟩ := unpack_k4GThr3Header hLoc hChk
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) hShardOnlineOk4
  exact k4_slice_payload_final_closed_a0_effFan D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
    hcache (hBunOk bi hbi hpi)
    (checkK4BundlePayloadAllGuards_of_shard (actualK4AllShardGuards.allGuards pi) hbi)
    hdB hdP hBun hPots 0 (by omega) hAS
    (fun env pi1 entries hinit => by
      have hwf := initSliceEnv_wf hcache hinit
      have hmaxC2 : env.c.maxC2 = true := by
        rw [hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMaxC2]; rfl
      have hh := hwf.1.hdr_ok
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hh
      change env.c.no00 = false
      cases hn : env.c.no00 with
      | false => rfl
      | true =>
        simp only [hn, hmaxC2, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.and_false] at hh
        cases hh)
    (fun h3 => by omega)
    (fun hm29 _ => by omega)
    (fun env pi1 entries _hwf hinit _hchk =>
      k4GThr3_matches_and_guards D hT hBK hm30 hB hd2 he1 hq0 ha0 hc2 hEff3
        hcache hinit hKind101 hN30 hBS hKS hDS hE1S hAS hE2S hFLo hFHi hSMin hExS
        hAllowS1 hMaxC2 hGThr pi1 entries)
    (fun env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0' hNo00 _ =>
      k4GThr3_params_closed (fdIdx := fdIdx) (B := B) (K := K) (pi := pi) (bi := bi)
        hB17 hB18 hbi hcache' hdB hBun hKind101 hN30 hSz1 hBS hDS hE2S hMaxC2 hGMax4 hS1G3
        hUseIc0 hFac1 hDegMin4 hDegMax8 hDegCap8 hMaxMp0 hReg1
        D hT hTipLe3 env pi1 entries hwf hinit hSlOk hEntSpec hchk hMatch hGuards hConn ha0' hNo00)
    (fun _ _ _ _ _ _ _ hm29 => by omega)

/-- Concrete `fd[165]` (`Part04[5]`, `B = 17, K = 11`) parameter closure theorem. -/
theorem fd165_params_closed
    {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h5B : 5 < (k4BunPayloads ⟨4, by decide⟩).size)
    (hdB : (k4BunPayloads ⟨4, by decide⟩)[5].decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false) :
    let _ := rawPot
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hN30 : bun.nTarget = 30 := by
      obtain ⟨h5B', _, rB', _, b', _, hdB', _, hB', _, _, hN30', _⟩ :=
        unpack_k4GThr3Header fd165_loc fd165_and_fd174_headers_ok.1
      have : rB' = rawBun := Option.some.inj (hdB'.symm.trans hdB)
      subst this
      have : b' = bun := Option.some.inj (hB'.symm.trans hBun)
      subst this; exact hN30'
    let hm30 : D.m = 30 :=
      hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  obtain ⟨_, _, rB', rP', b', _, hdB', _, hB', _,
    hKind101, hN30, hSz1, _, hBS, _, hDS, _, hE2S, _, _, _, _, _,
    _, hMaxC2, hGMax4, hS1G3, _, hUseIc0, hFac1, hDegMin4, hDegMax8, hDegCap8,
    hMaxMp0, hReg1, _, _⟩ := unpack_k4GThr3Header fd165_loc fd165_and_fd174_headers_ok.1
  have hrEq : rB' = rawBun := Option.some.inj (hdB'.symm.trans hdB)
  subst hrEq
  have hbEq : b' = bun := Option.some.inj (hB'.symm.trans hBun)
  subst hbEq
  exact k4GThr3_params_closed (fdIdx := 165) (B := 17) (K := 11) (pi := ⟨4, by decide⟩) (bi := 5)
    (by decide) (by decide) h5B hcache hdB hBun hKind101 hN30 hSz1 hBS hDS hE2S hMaxC2 hGMax4 hS1G3
    hUseIc0 hFac1 hDegMin4 hDegMax8 hDegCap8 hMaxMp0 hReg1
    D hT hTipLe3 env pi1 entries hwf hinit _hSlOk hEntSpec hchk hMatch hGuards hConn ha0 hNo00

/-- Concrete `fd[174]` (`Part04[7]`, `B = 18, K = 10`) parameter closure theorem directly inside
`k4BunPayloads` (works for ALL `c1`, covering both `fd[149]` and `fd[188]`). -/
theorem fd174_k4_params_closed
    {cache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator actualK4_hK2) cache)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h7B : 7 < (k4BunPayloads ⟨4, by decide⟩).size)
    (hdB : (k4BunPayloads ⟨4, by decide⟩)[7].decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator actualK4_hK2) env)
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false) :
    let _ := rawPot
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hN30 : bun.nTarget = 30 := by
      obtain ⟨_, _, rB', _, b', _, hdB', _, hB', _, _, hN30', _⟩ :=
        unpack_k4GThr3Header fd174_loc fd165_and_fd174_headers_ok.2
      have : rB' = rawBun := Option.some.inj (hdB'.symm.trans hdB)
      subst this
      have : b' = bun := Option.some.inj (hB'.symm.trans hBun)
      subst this; exact hN30'
    let hm30 : D.m = 30 :=
      hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
    let hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 ec.E
    let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  obtain ⟨_, _, rB', rP', b', _, hdB', _, hB', _,
    hKind101, hN30, hSz1, _, hBS, _, hDS, _, hE2S, _, _, _, _, _,
    _, hMaxC2, hGMax4, hS1G3, _, hUseIc0, hFac1, hDegMin4, hDegMax8, hDegCap8,
    hMaxMp0, hReg1, _, _⟩ := unpack_k4GThr3Header fd174_loc fd165_and_fd174_headers_ok.2
  have hrEq : rB' = rawBun := Option.some.inj (hdB'.symm.trans hdB)
  subst hrEq
  have hbEq : b' = bun := Option.some.inj (hB'.symm.trans hBun)
  subst hbEq
  exact k4GThr3_params_closed (fdIdx := 174) (B := 18) (K := 10) (pi := ⟨4, by decide⟩) (bi := 7)
    (by decide) (by decide) h7B hcache hdB hBun hKind101 hN30 hSz1 hBS hDS hE2S hMaxC2 hGMax4 hS1G3
    hUseIc0 hFac1 hDegMin4 hDegMax8 hDegCap8 hMaxMp0 hReg1
    D hT hTipLe3 env pi1 entries hwf hinit _hSlOk hEntSpec hchk hMatch hGuards hConn ha0 hNo00

/-- Concrete `fd[165]` refutation for `B = 17, d = 2, e1 = 1, e2 = 0, a = 0, c2 = 1`
(covers both `fd[147]` at `c1 = 0` and `fd[202]` at `c1 ≥ 1`). -/
theorem refute_fd165_of_effFan3
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB17 : D.B = 17) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 1)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) :
    False :=
  refute_k4GThr3_of_effFan3 hShardOnlineOk4 (by decide) (by decide) (by decide)
    fd165_loc fd165_and_fd174_headers_ok.1 D hT hm30 hB17 hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3

/-- Concrete `fd[174]` refutation directly inside `k4BunPayloads` for
`B = 18, d = 2, e1 = 1, e2 = 0, a = 0, c2 = 1` (covers both `fd[149]` at `c1 = 0`
and `fd[188]` at `c1 = 1`). -/
theorem refute_fd174_k4_of_effFan3
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB18 : D.B = 18) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 1)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) :
    False :=
  refute_k4GThr3_of_effFan3 hShardOnlineOk4 (by decide) (by decide) (by decide)
    fd174_loc fd165_and_fd174_headers_ok.2 D hT hm30 hB18 hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3

/-! ## Section 3: Helper Dischargers for `hTipLe3`, `c2 = 1`, & Unified `by_cases hEff` Wrappers -/

/-- Discharges `hTipLe3` vacuously when `singlePocketCount D = 0` (`fd[147]` and `fd[149]`). -/
theorem tipLe3_of_c1_zero {D : RadialStrictVoronoiCover 30 radius}
    (hc1 : singlePocketCount D = 0) :
    ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3 := by
  intro tip htip
  have hEmp : singlePocketSites D = ∅ := Finset.card_eq_zero.mp hc1
  rw [hEmp] at htip; cases htip

/-- Discharges `hTipLe3` directly from `extractDomainPoint D ∈ box` and `box.gTip.hi ≤ 3`
(covers `fd[188]` and `fd[202]`, where `box.gTip.hi = 2`). -/
theorem tipLe3_of_mem_box_gTip_le_3 {D : RadialStrictVoronoiCover 30 radius} {box : DomainBox}
    (hMem : extractDomainPoint D ∈ box) (hHi : box.gTip.hi ≤ 3) :
    ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3 := by
  intro tip htip
  have hTipM := ((DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.2.2.2.1
  unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hTipM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTipM
  have hSup : maxTipFanDegree D ≤ 3 := by
    have hhi : (maxTipFanDegree D : Int) ≤ box.gTip.hi := hTipM.2
    omega
  exact (Finset.le_sup (f := fanDegree D) htip).trans hSup

private theorem c1_zero_of_mem_box {D : RadialStrictVoronoiCover 30 radius} {box : DomainBox}
    (hMem : extractDomainPoint D ∈ box) (hHi : box.c1.hi = 0) :
    singlePocketCount D = 0 := by
  have hM := ((DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.1
  unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
  change box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi at hM
  omega

private theorem c2_one_of_mem_box {D : RadialStrictVoronoiCover 30 radius} {box : DomainBox}
    (hMem : extractDomainPoint D ∈ box) (hLo : box.c2.lo = 1) (hHi : box.c2.hi = 1) :
    doublePocketCount D = 1 := by
  have hM := ((DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.2.1
  unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
  change box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi at hM
  omega

/-- Automatic extractor of the `gMax = 2` box invariants (`c2 = [1, 1]` and `c1.hi = 0 ∨ gTip.hi ≤ 2`)
for all `3` boxed `gMax = 2` slices `fd[147, 188, 202]` directly from
`FlowDuality.ZeroCapEdgeGroups.all_20_a0_e1e2_gMax2_boxes_ok`. -/
theorem gMax2_box_invariants_of_partition_mem
    {spec : MultiDeepCellSpec} {ent : DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.K4SliceBoxSpec}
    (hIt : DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBox : (box, WitnessKernel.k4Flow) ∈ (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    {pi : Fin 20} {bi : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hLoc : k4BundleLoc s.bundleIdx = some (pi, bi))
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (ha0 : (bun.slices.getD s.sliceIdx default).a = 0)
    (he : 0 < (bun.slices.getD s.sliceIdx default).e1 ∨ 0 < (bun.slices.getD s.sliceIdx default).e2)
    (hgm2 : (bun.slices.getD s.sliceIdx default).gMax = 2) :
    box.c2.lo = 1 ∧ box.c2.hi = 1 ∧ (box.c1.hi = 0 ∨ box.gTip.hi ≤ 2) := by
  have h1 := List.all_eq_true.mp all_20_a0_e1e2_gMax2_boxes_ok (spec, ent) hPair
  have h2 := List.all_eq_true.mp h1 (.k4Slice s) hIt
  dsimp only at h2
  have hDec : (DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.decodeFdBundlePair s.bundleIdx).isSome = true := by
    have hb := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.all_249_k4Slices_a_le_one (spec, ent) hPair
    have hi := List.all_eq_true.mp hb (.k4Slice s) hIt
    dsimp only at hi
    cases hD : DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.decodeFdBundlePair s.bundleIdx with
    | none => rw [hD] at hi; cases hi
    | some _ => rfl
  cases hD : DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.decodeFdBundlePair s.bundleIdx with
  | none => rw [hD] at hDec; cases hDec
  | some tup =>
    rcases tup with ⟨pi', bi', rb', rp', bun', pots'⟩
    have hEq := hD
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.decodeFdBundlePair at hEq
    rw [hLoc] at hEq; dsimp only at hEq
    rw [Array.getElem?_eq_getElem hbi] at hEq
    cases hPOpt : (k4PotPayloads pi)[bi]? with
    | none => rw [hPOpt] at hEq; cases hEq
    | some pPay =>
      rw [hPOpt] at hEq; dsimp only at hEq; rw [hdB] at hEq
      cases hdp : pPay.decode with
      | none => rw [hdp] at hEq; cases hEq
      | some rp =>
        rw [hdp] at hEq; dsimp only at hEq; rw [hB] at hEq
        cases hP : decodeK4Pot rp with
        | none => rw [hP] at hEq; cases hEq
        | some pots =>
          rw [hP] at hEq
          have hBunEq : bun' = bun := congrArg (fun x => x.2.2.2.2.1) (Option.some.inj hEq).symm
          rw [hD] at h2; dsimp only at h2
          rw [hBunEq] at h2
          have heB : (decide (0 < (bun.slices.getD s.sliceIdx default).e1) ||
              decide (0 < (bun.slices.getD s.sliceIdx default).e2)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact he
          simp only [ha0, beq_self_eq_true, heB, hgm2, Bool.and_self, ↓reduceIte] at h2
          have h3 := List.all_eq_true.mp h2 (box, WitnessKernel.k4Flow) hBox
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h3
          refine ⟨h3.1.1.1.1, h3.1.1.1.2, ?_⟩
          by_cases h147 : s.bundleIdx = 147
          · have h3b := h3.2
            rw [ite_eq_left (by simp [h147])] at h3b
            simp only [Bool.and_eq_true, beq_iff_eq] at h3b
            exact Or.inl h3b.2
          · have h3b := h3.2
            rw [ite_eq_right (by simp [h147])] at h3b
            simp only [Bool.and_eq_true, beq_iff_eq] at h3b
            exact Or.inr h3b.2.le

/-- **Unified `by_cases hEff` Closure for ALL FOUR `gMax = 2` Slices `fd ∈ {147, 149, 188, 202}`**:
Discharges `physicalEffFan ... s ≤ 2` by splitting on `∀ s ∈ ShellSites D, physicalEffFan ... s ≤ 2`
and immediately refuting the `∃ s, 3 ≤ physicalEffFan ... s` branch via `fd[165]` (`fd[147, 202]`)
or `fd[174]` (`fd[149, 188]`). -/
theorem gMax2_four_effFan_le_two
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    {fdIdx : Nat} (hfd : fdIdx ∈ ([147, 149, 188, 202] : List Nat))
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (hB : (fdIdx = 147 ∨ fdIdx = 202 → D.B = 17) ∧ (fdIdx = 149 ∨ fdIdx = 188 → D.B = 18))
    (hq0 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (he1 : singleEarCount D = 1)
    (hc2 : doublePocketCount D = 1)
    (hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3) :
    ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s ≤ 2 := by
  by_cases hEff : ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s ≤ 2
  · exact hEff
  · exfalso
    push Not at hEff
    obtain ⟨s, hsS, hsGt⟩ := hEff
    have hEff3 : ∃ s ∈ ShellSites D,
        3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s :=
      ⟨s, hsS, hsGt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl | rfl | rfl
    · exact refute_fd165_of_effFan3 hShardOnlineOk4 D hT hm30 (hB.1 (Or.inl rfl))
        hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3
    · exact refute_fd174_k4_of_effFan3 hShardOnlineOk4 D hT hm30 (hB.2 (Or.inl rfl))
        hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3
    · exact refute_fd174_k4_of_effFan3 hShardOnlineOk4 D hT hm30 (hB.2 (Or.inr rfl))
        hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3
    · exact refute_fd165_of_effFan3 hShardOnlineOk4 D hT hm30 (hB.1 (Or.inr rfl))
        hd2 he1 hq0 ha0 hc2 hTipLe3 hEff3

/-- **Drop-in `d2PeelBoxedParams_geom_closed` with `hEff149` completely eliminated**
via `refute_fd174_k4_of_effFan3` (`fd[174]` in `k4BunPayloads`). -/
theorem d2PeelBoxedParams_geom_closed_noEff149
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    (fdIdx : Nat) (hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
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
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    {box : DomainBox} (hMem : extractDomainPoint D ∈ box)
    (hBoxOk : (fdIdx = 149 → box = d2PeelBox149) ∧
              (fdIdx = 150 → box = d2PeelBox150) ∧
              (fdIdx = 181 → box = d2PeelBox181) ∧
              (fdIdx = 201 → box = d2PeelBox201A ∨ box = d2PeelBox201B))
    (hPairOk : ∃ b : TwoDeepBridge D,
      let S := TwoDeepSectorData.ofBridge D b
      let pr := (min S.a0 S.a1, max S.a0 S.a1)
      (fdIdx = 149 → pr ∈ ([(2, 6), (3, 5)] : List (Nat × Nat))) ∧
      (fdIdx = 150 → pr ∈ ([(2, 7), (3, 6)] : List (Nat × Nat))) ∧
      (fdIdx = 181 → pr = (3, 6)) ∧
      (fdIdx = 201 → pr = (2, 6))) :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
      (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
    let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 := by
      have hm30' : D.m = 30 := by
        have hPr := DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.d2Peel_5_slices_decoded_ok
        have hN30 : bun.nTarget = 30 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
          have hunp {boxes : List DomainBox}
              (hc : DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd fdIdx boxes = true) : bun.nTarget = 30 := by
            unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkBoxedPeelFd DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.decodePeelBundlePair at hc
            rw [hLoc] at hc; dsimp only at hc
            rw [Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi] at hc
            simp only [hdB, hdP, hB, hP, Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
            exact hc.1
          rcases hfd with rfl | rfl | rfl | rfl
          · exact hunp hPr.1
          · exact hunp hPr.2.1
          · exact hunp hPr.2.2.1
          · exact hunp hPr.2.2.2.1
        exact hMatch.m_eq.trans ((initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hN30)
      exact noP3_survivingPureShell_of_m30 D hT hm30' ec.E
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    D.m = 30 ∧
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
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) := by
  refine d2PeelBoxedParams_geom_closed fdIdx hfd D hT hcache hLoc hbi hpi hdB hdP hB hP
    env pi1 entries hwf hinit hchk hMatch hGuards hConn ha0 hNo00Case hMem hBoxOk ?_ hPairOk
  intro h149 hq0 ha0D he1D
  subst h149
  have h149Box : box = d2PeelBox149 := hBoxOk.1 rfl
  subst h149Box
  have hM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff d2PeelBox149 _).mp hMem
  have hm30 : D.m = 30 := by
    have h := hM.1; unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change (30 : Int) ≤ (D.m : Int) ∧ (D.m : Int) ≤ (30 : Int) at h; omega
  have hB18 : D.B = 18 := by
    have h := hM.2.1; unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change (18 : Int) ≤ (D.B : Int) ∧ (D.B : Int) ≤ (18 : Int) at h; omega
  have hd2 : deepCount D = 2 := by
    have h := hM.2.2.2.1; unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change (2 : Int) ≤ (deepCount D : Int) ∧ (deepCount D : Int) ≤ (2 : Int) at h; omega
  have hc1 : singlePocketCount D = 0 := c1_zero_of_mem_box hMem (by decide)
  have hc2 : doublePocketCount D = 1 := c2_one_of_mem_box hMem (by decide) (by decide)
  exact gMax2_four_effFan_le_two hShardOnlineOk4 (fdIdx := 149) (by simp)
    D hT hm30 hd2 ⟨(fun h => by rcases h with h | h <;> cases h), (fun _ => hB18)⟩
    hq0 ha0D he1D hc2 (tipLe3_of_c1_zero hc1)

/-- **Master Unification Theorem (`a0_all_159_e1e2_hE1G_fully_closed`)**:
Eliminates `hEffLe2` completely from `FlowDuality.ZeroCapEdgeGroups.a0_all_159_e1e2_hE1G_closed`,
closing all `159/159` `a = 0, e1 + e2 > 0` `K4` slices (`139` `B ≤ 18` + `16` `B = 19` +
`4` `gMax = 2` via `fd[165]` / `fd[174]`). -/
theorem a0_all_159_e1e2_hE1G_fully_closed
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hBoxGTip : (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hAllowS1Zero : (bun.slices.getD si default).allowS1 = 0 → box.c1.hi = 0)
    (hGMax2Box : (bun.slices.getD si default).gMax = 2 →
      box.c2.lo = 1 ∧ box.c2.hi = 1 ∧ (box.c1.hi = 0 ∨ box.gTip.hi ≤ 2)) :
    0 < env.c.e1 ∨ 0 < env.c.e2 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) := by
  intro he
  refine a0_all_159_e1e2_hE1G_closed hcache hbi hdB hB hsi hinit hchk D hT hm30 E hCoreE hWF
    hMatch hGuards hConn ha0 hNo00Case box hMem hBoxGTip hAllowS1Zero ?_ he
  intro hgm2 hq0D ha0D he1D
  have hwfF := initSliceEnv_wf hcache hinit
  have ha0Sl : (bun.slices.getD si default).a = 0 := hwfF.2.2.2.2.2.2.2.2.2.2.1.symm.trans ha0
  have heSl : 0 < (bun.slices.getD si default).e1 ∨ 0 < (bun.slices.getD si default).e2 := by
    rcases he with h1 | h2
    · exact Or.inl (hwfF.2.2.2.2.2.2.2.2.2.1 ▸ h1)
    · exact Or.inr (hwfF.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2)
  obtain ⟨hNotCm4, hd2Sl, _, _, hB1718⟩ :=
    a0_e1e2_gMax2_exact_of_loc hbi hdB hB hsi ha0Sl heSl hgm2
  have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hwfF.1.kind_eq; rw [hwfF.2.1] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
    split at hk
    · cases hk
    · cases hk
    · exact hNotCm4 (by assumption)
    · cases hk
  have hBD : D.B = (bun.slices.getD si default).B := by
    have hm := hMatch.B_eq; simp only [hNC, ↓reduceIte] at hm
    exact (hwfF.2.2.2.2.2.2.1.symm.trans hm).symm
  have hd2D : deepCount D = 2 := hMatch.d_eq.trans (hwfF.2.2.2.2.2.2.2.2.1.trans hd2Sl)
  obtain ⟨hc2Lo, hc2Hi, hC1OrTip⟩ := hGMax2Box hgm2
  have hc2D : doublePocketCount D = 1 := c2_one_of_mem_box hMem hc2Lo hc2Hi
  have hTipLe3 : ∀ tip ∈ singlePocketSites D, fanDegree D tip ≤ 3 :=
    hC1OrTip.elim (fun h0 => tipLe3_of_c1_zero (c1_zero_of_mem_box hMem h0))
      (fun h2 => tipLe3_of_mem_box_gTip_le_3 hMem (by omega))
  by_cases hEff : ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0D true (by simpa using he1D)) s ≤ 2
  · exact hEff
  · exfalso
    push Not at hEff
    obtain ⟨s, hsS, hsGt⟩ := hEff
    have hEff3 : ∃ s ∈ ShellSites D,
        3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0D true (by simpa using he1D)) s :=
      ⟨s, hsS, hsGt⟩
    rcases hB1718 with h17 | h18
    · exact refute_fd165_of_effFan3 hShardOnlineOk4 D hT hm30 (hBD.trans h17)
        hd2D he1D hq0D ha0D hc2D hTipLe3 hEff3
    · exact refute_fd174_k4_of_effFan3 hShardOnlineOk4 D hT hm30 (hBD.trans h18)
        hd2D he1D hq0D ha0D hc2D hTipLe3 hEff3

/-- **Direct plug-in into `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed` with BOTH
`hE1G` AND `hEffLe2` completely eliminated across all `159/159` `a = 0, e1 + e2 > 0` slices!** -/
theorem k4A0BundleOk_hBoxCutoffs_e1e2_fully_closed
    (hShardOnlineOk4 : checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
      (k4BunPayloads ⟨4, by decide⟩) (k4PotPayloads ⟨4, by decide⟩) (k4HintPayload ⟨4, by decide⟩) = true)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hBoxGCore : box.gCore.hi ≤ (env.p.gMax : Int))
    (hBoxGTip : (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hBhOnlyOfReg0 : env.p.reg = 0 → box.regime = DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.bhOnly)
    (hMp5 : (materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True)
    (hAllowS1Zero : (bun.slices.getD si default).allowS1 = 0 → box.c1.hi = 0)
    (hGMax2Box : (bun.slices.getD si default).gMax = 2 →
      box.c2.lo = 1 ∧ box.c2.hi = 1 ∧ (box.c1.hi = 0 ∨ box.gTip.hi ≤ 2))
    (hD1Exact : env.c.d = 1 → ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin)
    (hD1PruneTau : env.c.d = 1 → env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hDegCapMax : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) :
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
    ((materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → ∀ v ∈ DeepSites D,
      siteDegree D v ≤ if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → env.p.pruneD1 = true →
      ∀ v ∈ DeepSites D, DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) :=
  DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed hcache hbi hdB hB hsi hinit hchk
    D hT hm30 E hCoreE hWF hMatch hGuards hConn ha0 hNo00Case box hMem hBoxGCore hBoxGTip
    hBhOnlyOfReg0 hMp5
    (a0_all_159_e1e2_hE1G_fully_closed hShardOnlineOk4 hcache hbi hdB hB hsi hinit hchk
      D hT hm30 E hCoreE hWF hMatch hGuards hConn ha0 hNo00Case box hMem hBoxGTip
      hAllowS1Zero hGMax2Box)
    hD1Exact hD1PruneTau hDegCapMax

end DiskCovering.N30.Lower.Residual.FlowDuality.EffFanBound
