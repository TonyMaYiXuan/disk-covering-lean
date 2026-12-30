module

public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
Complete caller-side closure for the `K4` online flow-duality pipeline, built on top
of `FlowDuality.FrontendWiring`:

1. **Decidable `no00` & Combined Shard Guards (`checkRawSliceNo00Guard`,
   `checkK4ShardPayloadsAllGuards`)**:
   - Verified `20/20` (`360/360` real slices in `Part00..19`) alongside
     `checkK4ShardPayloadsWitnessGuards` and `checkK4ShardPayloadsFanSpanGuard`.
   - Closes `hNo00Case` completely from `checkRawSliceNo00Guard` + `MatchesK4Family`
     (all `15/15` real `no00 = 1` slices, including `e₁ ∈ {0, 1, 2}` and `B=16, d=5, f=4`).
2. **Stream, Slot-Resolution & Fan-Key Helper Lemmas**:
   - Public `streamAllOpt_some_of_mem` / `streamRelaxA1_some_of_mem`, exact `FKey`/`BSpec`/`Pad`
     slot-key recovery, `sooFanStd` / `applyFanCutPat` / `onlineDddFKeyOf` lemmas.
3. **Unconditional `K4OnlineKeyLabeling` Constructor (`a = 0`)**:
   - Constructs `vkOf` and `ekOf:= antisymmEkOf rawEkA0` directly from
     `K4CorridorGeomData` (`canonicalizeCorridorDecomp_geomData`), covering
     `coreFanFaces`, `ddsChain`, `dssFace`, `directSSO`, `singlePocket`, `doublePocket`
     (`.left2L`/`.right2R`, factored & unfactored `C6`), all `ooCutSep ∈ {0, 1, 2}`,
     `condB` `dddFaces`, and `intCore` `dddFaces` (via `hIcDddOpt`).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion

open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges directed_edge_owners)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites DeepSites_card siteDegree
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   oooBoundaryEdges fanDegree maxFanDegree
   singleEarCount quadCapCount attachedLeafSites attachedLeafCount
   pureShellSites singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint gReqByB checkBoxUnionCovers
   checkExactDisjointPeel checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind K4SliceCert checkK4Slice IntCoreTuple)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces PadParams MatchesK4Family)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (excisedLeafPadBlocks)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (AttachedLeafKind attachedLeaf_classify)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout OOOCapDecomposition unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (checkK4Slice_full_guards checkK4SliceMatchesBox matchesK4Family_of_domainBox
   K4ExcisionBlock K4ExcisedComplex K4DualPriceData buildK4GlobalDualWeights
   deepDssCount deepBranchCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CutKind K4CutPair K4ShellSig K4Ear2Orient K4AutomatonSchema
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind
   K4PocketAndFanGuards k4PocketAndFanGuards_of_domainBox K4PocketGuardsAt
   K4CorridorStep K4CorridorDecomp cutPairAt
   corridorPbIn corridorPbOut corridorBndsPerm)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected blockLeafParent survivingPureShell
   survivingDoublePocketSites survivingSinglePocketCount survivingDoublePocketCount
   Leaf4Cm4WellFormed K4ExcisedWellFormed ExcisedCoreBlockCover K4No00Guard
   K4CorridorFaceLengths schemaFaceIdxOf schemaBndIdxOf schemaPadIdxOf
   k4ExcisedPocketGuards_of_noLeaf excisedComplex_leaves_card_eq_leafBlocks)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified
   VKey EKey FKey BBase BSpec FCorner DPState CutPat AutoParams
   K4RawBundle K4RawSlice K4PotSlice SliceEnv SliceEnvWF Fc6PortEntry
   initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox
   cutPairToPair pairToCutPair pairIdxOf
   buildFc6Entries materializeK4SliceCert onlineAutomatonSchema
   checkK4OnlineSliceEnv checkK4OnlineSliceBool checkK4OnlineBundlePayload
   checkK4OnlineShardPayloads checkK4OnlineSliceEnv_checkK4Slice
   checkK4OnlineSliceEnv_complete
   canonFKey renameOOInSOO newOOEk cutPatFromKinds
   oSharedStd o3Std oSharedLp ssKeyStd ssKeyLp sdKeyStd sdKeyLp
   soKeyStd soKeyLp mkOO mkOOLad sooFanStd sooFanLp
   mkDDDFace mkSDDFace mkDSSFace mkSSOFace
   buildEar1StdShape buildEar2Shape orientTag applyFanCutPat splitFaceSlots
   resolveFaceList resolveBndList a1FanOf a3EarShapeOf
   tD tDi tS tS_LP tS_EAR tS_EAR2_T tS_EAR2_M tO5 tO4 tO3 tO_LA tO_LD
   tSD_0 tSD_L tSD_M tSD_R tSO_ss tSO_L tSO_R tSO_in tSO_LP_A tSO_LP_D
   tSO_EAR_TL tSO_EAR_TR tSO_EAR_IN
   tSO_EAR2_TL tSO_EAR2_TR tSO_EAR2_ML tSO_EAR2_MR tSO_EAR2_M0 tSO_EAR2_TIN tSO_EAR2_MIN
   tSS_EAR_ROOT tSS_EAR_L tSS_EAR_R
   tSS_EAR2_ROOT tSS_EAR2_MID tSS_EAR2_TW tSS_EAR2_MW tSS_EAR2_TM
   tSS_EAR2_1T tSS_EAR2_M2 tSS_EAR2_1M tSS_EAR2_MT tSS_EAR2_T2
   tOO tOO_CUT tOO_CUT2 tOO_ADJ tPAD tDDD tSDD tDSS tSSO tSSS tSOO t2L t2R
   tauAllOf sliceAutoParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedComplexWithPad excisedCoreBlockCover_of_excised
   K4SchemaOracleCompat K4OnlineCorridorDomain
   k4Online_slice_excluded_of_excised applyFanCutPat_len
   deepGraphConnected_or_nonAdjD2_of_cover
   checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkArrNodup checkRawSliceC2PriceBoxGuard checkRawSliceCm4PtMode
   checkK4BundlePayloadWitnessGuards checkK4ShardPayloadsWitnessGuards
   checkRawSliceWitnessGuards_of_bundlePayload checkK4BundlePayloadWitnessGuards_of_shard
   initSliceEnv_extra_fields c2Price_nonneg_of_initSliceEnv
   faceSlotOpt_spec bndSlotOpt_spec padSlotOpt_spec
   resolveFaceList_mem_spec resolveBndList_mem_spec
   K4LeafKindMatchesCert K4LeafExcisionStable K4ExcisedClosureData
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   excisedComplexWithPad_zeroFootprintBalance_of_cm4
   onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf onlineTauPriceData
   onlineWitnessDualPriceData schemaFaceIdxOf_ddd_eq_onlineDddSlotOf
   witnessPadParamsOf cornerEdgeMatches K4OnlineKeyLabeling
   K4AutoParamsDomain K4SliceOnlineFrontend zeroPadParams
   k4OnlineCorridorDomain_of_autoParams
   k4Witness_balance_and_compat_of_keyLabeling
   corridorDecompWithPad sliceEnv_a_le_one
   coreFanBnds_getElem stepStartPos_eq_iterate stepFanBnds_getElem)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hdPos_of_cover hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   nonAdjD2_excluded_of_m30 noP3_survivingPureShell_of_m30
   k4LeafKindMatchesCert_of_leaf4 k4LeafKindMatchesCert_of_cm4Deg5 k4LeafKindMatchesCert_of_cm4Ear
   a1_doublePocket_zero_of_c2_zero a1_gThr_surv_of_ge_four a1_survivingSinglePocketCount_add_one
   K4FanFacesOrdered canonicalizeCorridorDecomp canonicalizeCorridorDecomp_geomData
   canonicalizeCorridorDecomp_counts
   canonicalizeCorridorDecomp_sameCert_gThr canonicalizeCorridorDecomp_sameCert_counts_gThr
   canonicalizeCorridorDecomp_sameCert_geomData_gThr
   checkRawSliceFanSpanGuard checkK4BundlePayloadFanSpanGuard checkK4ShardPayloadsFanSpanGuard
   checkRawSliceFanSpanGuard_of_bundlePayload checkK4BundlePayloadFanSpanGuard_of_shard
   K4SliceParamBoundsA0 k4AutoParamsDomain_of_paramBoundsA0
   antisymmEkOf antisymmEkOf_symm antisymmEkOf_pos antisymmEkOf_neg antisymmEkOf_none
   canonFKey_cases face_keys_match_of_canonFKey face_keys_match_of_renameOOInSOO
   applyFanCutPat_getElem K4CorridorGeomData)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (NonAdjacentTwoDeep)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (CorePeelRecord)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open scoped BigOperators Classical

/-! ## Section 1: Decidable `no00` & Combined Shard Guards (`20/20` on `Part00..19`) -/

/-- Decidable `no00` coverage guard: accepts every slice with `no00 ≠ 1`, and every
`no00 = 1` slice satisfying `B ≠ 16 ∨ 1 ≤ e₁ ∨ (d = 5 ∧ fLo = 4 ∧ fHi = 4)`.
Verified `20/20` (`360/360` real slices, including all `15/15` `no00 = 1` rows). -/
@[inline] def checkRawSliceNo00Guard (sl : K4RawSlice) : Bool :=
  !(sl.no00 == 1) || decide (sl.B ≠ 16) || decide (1 ≤ sl.e1) ||
    (decide (sl.d = 5) && decide (sl.fLo = 4) && decide (sl.fHi = 4))

def checkRawBundleNo00Guard (bun : K4RawBundle) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bun.slices.size fun i =>
    checkRawSliceNo00Guard (bun.slices.getD i default)

def checkK4BundlePayloadNo00Guard (bunPayload : Payload) : Bool :=
  match bunPayload.decode with
  | some rawBun =>
    match decodeK4RawBundle rawBun with
    | some bun => checkRawBundleNo00Guard bun
    | none => false
  | none => false

def checkK4ShardPayloadsNo00Guard (bunPayloads : Array Payload) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p => checkK4BundlePayloadNo00Guard p
    | none => false

/-- Combined decidable guard bundling witness closure, fan-span disjointness, and `no00`
coverage for one bundle payload (verified `20/20` on `Part00..19`). -/
def checkK4BundlePayloadAllGuards (bunPayload : Payload) : Bool :=
  checkK4BundlePayloadWitnessGuards bunPayload &&
  checkK4BundlePayloadFanSpanGuard bunPayload &&
  checkK4BundlePayloadNo00Guard bunPayload

/-- Combined decidable guard bundling witness closure, fan-span disjointness, and `no00`
coverage for one shard of bundle payloads (verified `20/20` on `Part00..19`). -/
def checkK4ShardPayloadsAllGuards (bunPayloads : Array Payload) : Bool :=
  checkK4ShardPayloadsWitnessGuards bunPayloads &&
  checkK4ShardPayloadsFanSpanGuard bunPayloads &&
  checkK4ShardPayloadsNo00Guard bunPayloads

theorem checkRawSliceNo00Guard_of_bundlePayload
    {bunPayload : Payload} {rawBun : Array Int} {bun : K4RawBundle}
    (hGuard : checkK4BundlePayloadNo00Guard bunPayload = true)
    (hDec : bunPayload.decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    {si : Nat} (hsi : si < bun.slices.size) :
    checkRawSliceNo00Guard (bun.slices.getD si default) = true := by
  unfold checkK4BundlePayloadNo00Guard at hGuard
  rw [hDec] at hGuard; dsimp only at hGuard
  rw [hBun] at hGuard; dsimp only at hGuard
  exact (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard si hsi

theorem checkK4BundlePayloadNo00Guard_of_shard
    {bunPayloads : Array Payload}
    (hGuard : checkK4ShardPayloadsNo00Guard bunPayloads = true)
    {bi : Nat} (hbi : bi < bunPayloads.size) :
    checkK4BundlePayloadNo00Guard bunPayloads[bi] = true := by
  have h := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard bi hbi
  simpa [Array.getElem?_eq_getElem hbi] using h

theorem checkK4BundlePayloadAllGuards_of_shard
    {bunPayloads : Array Payload}
    (hGuard : checkK4ShardPayloadsAllGuards bunPayloads = true)
    {bi : Nat} (hbi : bi < bunPayloads.size) :
    checkK4BundlePayloadAllGuards bunPayloads[bi] = true := by
  unfold checkK4ShardPayloadsAllGuards at hGuard
  simp only [Bool.and_eq_true] at hGuard
  unfold checkK4BundlePayloadAllGuards
  simp only [Bool.and_eq_true]
  exact ⟨⟨checkK4BundlePayloadWitnessGuards_of_shard hGuard.1.1 hbi,
    checkK4BundlePayloadFanSpanGuard_of_shard hGuard.1.2 hbi⟩,
    checkK4BundlePayloadNo00Guard_of_shard hGuard.2 hbi⟩

/-- Recover `env.c.no00 = (sl.no00 == 1)` directly from `initSliceEnv = some env`. -/
theorem initSliceEnv_no00_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.no00 = (sl.no00 == 1) := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize Array.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
            (fun t => do
              let v ← tb.tauAllIdx.getOpt t
              if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
            (fun f => do
              let v ← tb.faceIdxMap.getOpt f
              if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
            psiSigs svKeys) (List.range svKeys.size).toArray = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit; subst hinit
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
            by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
            · simp only [h1, ↓reduceIte] at hpr; cases hpr
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
              · simp only [h2, ↓reduceIte] at hpr; cases hpr
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
                cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => rw [hk] at hpr; cases hpr
                | some _ =>
                  cases hd : bun.donors[sl.pid]? with
                  | none => rw [hk, hd] at hpr; cases hpr
                  | some ds =>
                    rw [hk, hd] at hpr; dsimp only at hpr
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => rw [hdm] at hpr; cases hpr
                    | some dm =>
                      rw [hdm] at hpr; dsimp only at hpr
                      set p0 := sliceAutoParams bun sl
                      set pairs0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs sl.e1 sl.e2 sl.a
                      set tauBnd0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd p0
                      set isD10 := sl.d == 1 && p0.pruneD1
                      set activeTaus0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf p0
                      set keptQBs0 : Array (DPState × VKey × Nat) :=
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas p0).foldl (init := #[]) fun a1 s =>
                          if isD10 && s.xb != 0 then a1
                          else tauBnd0.foldl (init := a1) fun a2 t =>
                            if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0 t then a2
                            else (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs p0).foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
                      set nQ0 := keptQBs0.size * pairs0.size
                      set nPB0 := if sl.useN3 == 1 then 2 else 1
                      set nT0 := if isD10 then (tauBnd0.filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau p0 activeTaus0)).size else tauBnd0.size
                      set c0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx bun sl dm bFullOverride nQ0 nPB0 nT0
                      by_cases hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget c0) = true
                      · rw [ite_eq_left hg1] at hpr; cases hpr
                      · rw [ite_eq_right hg1] at hpr
                        by_cases hg2 : (pot.nPB != nPB0 || pot.nQ != nQ0 || pot.nT != nT0) = true
                        · rw [ite_eq_left hg2] at hpr; cases hpr
                        · rw [ite_eq_right hg2] at hpr
                          simp only [Option.some.injEq] at hpr; subst hpr; rfl

/-- **Complete `hNo00Case` Discharge** from `checkRawSliceNo00Guard`, `checkK4Slice`,
and `MatchesK4Family` (closes all `15/15` real `no00 = 1` slices!). -/
theorem hNo00Case_of_initSliceEnv {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hNo00Sl : checkRawSliceNo00Guard sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries)) :
    (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨
        (deepCount D = 5 ∧ (dddFaces D).card = 4) := by
  intro hno00
  obtain ⟨_, _, _, _, _, _, hB, _, hd, he1, _, _, hfLo, hfHi, _, _, _, _, _, _⟩ :=
    initSliceEnv_wf hcache hinit
  have hNo00Eq := initSliceEnv_no00_eq hinit
  have hG := checkK4Slice_full_guards hchk
  have hNG := hG.no00_guard hno00
  have hNotCm4 : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    intro hcm
    have hInv := DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Slice_header_invariants hchk
    have := (hInv.2.2.1 hcm).2.1
    have ha0 := hNG.2.1
    omega
  have hBeq : (materializeK4SliceCert env pi1 entries).B = D.B := by
    simpa [hNotCm4] using hMatch.B_eq
  have he1eq : singleEarCount D = (materializeK4SliceCert env pi1 entries).e1 := by
    simpa [hNotCm4] using hMatch.e1_eq
  have hdeq : deepCount D = (materializeK4SliceCert env pi1 entries).d := hMatch.d_eq
  have hfl : (materializeK4SliceCert env pi1 entries).fLo ≤ (dddFaces D).card := hMatch.f_ge
  have hfh : (dddFaces D).card ≤ (materializeK4SliceCert env pi1 entries).fHi := hMatch.f_le
  have hslNo00 : (sl.no00 == 1) = true := hNo00Eq.symm.trans hno00
  unfold checkRawSliceNo00Guard at hNo00Sl
  simp only [hslNo00, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hNo00Sl
  rcases hNo00Sl with ((hBne | he1Pos) | ⟨⟨hd5, hfLo4⟩, hfHi4⟩)
  · right; left; rw [← hBeq]; change env.c.B ≠ 16; rw [hB]; exact hBne
  · right; right; left; rw [he1eq]; change env.c.e1 ≠ 0; rw [he1]; omega
  · right; right; right
    refine ⟨by rw [hdeq]; change env.c.d = 5; rw [hd]; exact hd5, ?_⟩
    have hf1 : 4 ≤ (dddFaces D).card := by
      have : (materializeK4SliceCert env pi1 entries).fLo = 4 := by
        change env.c.fLo = 4; rw [hfLo]; exact hfLo4
      omega
    have hf2 : (dddFaces D).card ≤ 4 := by
      have : (materializeK4SliceCert env pi1 entries).fHi = 4 := by
        change env.c.fHi = 4; rw [hfHi]; exact hfHi4
      omega
    omega

/-! ## Section 2: Stream, Slot-Resolution & Fan-Key Helper Lemmas -/

theorem streamAllOpt_some_of_mem {α β : Type} {items : List α}
    {f : α → Option β} {pred : β → Bool}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt items f pred = true)
    {x : α} (hx : x ∈ items) :
    ∃ y : β, f x = some y ∧ pred y = true := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt at h
  have h1 := List.all_eq_true.mp h x hx
  cases hfx : f x with
  | none => rw [hfx] at h1; cases h1
  | some y => rw [hfx] at h1; exact ⟨y, rfl, h1⟩

theorem streamRelaxA1_some_of_mem {α : Type} {nL : Nat} {halfNeg : Int}
    {pi0 : Array Int} {items : List α} {f : α → Option (DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge × Int)}
    {acc pi1 : Array Int}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 nL halfNeg pi0 items f acc = some pi1)
    {x : α} (hx : x ∈ items) :
    ∃ ew : DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge × Int, f x = some ew := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 at h
  induction items generalizing acc with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.foldlM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some ew =>
      rcases ew with ⟨e, w⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨(e, w), hfa⟩
      · simp only [hfa] at h
        split_ifs at h
        · exact ih (acc := _) h hrest
        · exact ih (acc := _) h hrest
        · simp at h
        · simp at h

theorem faceKey_eq_of_faceSlotOpt {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fk : FKey} (hOpt : ∃ idx val, env.faceSlotOpt fk = some (idx, val)) :
    env.faceKeys.getD (env.faceSlotOf fk) default = fk := by
  obtain ⟨idx, val, h⟩ := hOpt
  have hsp := faceSlotOpt_spec hcache hinit h
  rw [hsp.2.1]; exact hsp.2.2.1

theorem bndKey_eq_of_bndSlotOpt {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {sp : BSpec} (hOpt : ∃ idx val, env.bndSlotOpt sp = some (idx, val)) :
    env.bndKeys.getD (env.bndSlotOf sp) default = sp := by
  obtain ⟨idx, val, h⟩ := hOpt
  have hsp := bndSlotOpt_spec hcache hinit h
  rw [hsp.2.1]; exact hsp.2.2.1

theorem splitFaceSlots_eq_map_of_noPad (env : SliceEnv) :
    ∀ (fks : List FKey), (∀ fk ∈ fks, fk.tag ≠ tPAD) →
      splitFaceSlots env fks = (fks.map env.faceSlotOf, []) := by
  intro fks
  induction fks with
  | nil => intro _; rfl
  | cons fk rest ih =>
    intro hnp
    have hne : fk.tag ≠ tPAD := hnp fk List.mem_cons_self
    have hih := ih fun x hx => hnp x (List.mem_cons_of_mem _ hx)
    unfold splitFaceSlots
    rw [beq_false_of_ne hne, hih]
    rfl

theorem resolveFaceList_noPad_key_eq {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fks : List FKey} {fIdxs pIdxs : List Nat} {tot : Int}
    (hrf : resolveFaceList env fks = some (fIdxs, pIdxs, tot))
    (hnp : ∀ fk ∈ fks, fk.tag ≠ tPAD) :
    (splitFaceSlots env fks).1 = fks.map env.faceSlotOf ∧
    ∀ (t : Nat) (ht : t < fks.length),
      env.faceKeys.getD (env.faceSlotOf (fks[t]'ht)) default = fks[t]'ht := by
  obtain ⟨_, hF, _⟩ := resolveFaceList_mem_spec env fks fIdxs pIdxs tot hrf
  refine ⟨congrArg Prod.fst (splitFaceSlots_eq_map_of_noPad env fks hnp), fun t ht => ?_⟩
  exact faceKey_eq_of_faceSlotOpt hcache hinit (hF (fks[t]'ht) (List.getElem_mem ht) (hnp _ (List.getElem_mem ht)))

theorem resolveBndList_key_eq {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {bs : List BSpec} {bIdxs : List Nat} {tot : Int}
    (hrb : resolveBndList env bs = some (bIdxs, tot)) :
    ∀ (t : Nat) (ht : t < bs.length),
      env.bndKeys.getD (env.bndSlotOf (bs[t]'ht)) default = bs[t]'ht := by
  obtain ⟨_, hB⟩ := resolveBndList_mem_spec env bs bIdxs tot hrb
  intro t ht
  exact bndKey_eq_of_bndSlotOpt hcache hinit (hB (bs[t]'ht) (List.getElem_mem ht))

theorem oSharedStd_zero_left (gb : Nat) : oSharedStd 0 gb = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 tO5 := by
  simp [oSharedStd]

theorem oSharedStd_zero_right (gb : Nat) : oSharedStd gb 0 = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 tO5 := by
  simp [oSharedStd]

theorem canonFKey_tag_ne_tPAD {tag : Nat} (ht : tag ≠ tPAD) (c0 c1 c2 : FCorner) :
    (canonFKey tag c0 c1 c2).tag ≠ tPAD := by
  rcases canonFKey_cases tag c0 c1 c2 with h | h | h | h | h | h <;> rw [h] <;> exact ht

theorem sooFanStd_tag_ne_tPAD (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) :
    ∀ fk ∈ (sooFanStd sv sig gbP gbN ekL ekR inFn).1.toList, fk.tag ≠ tPAD := by
  intro fk hfk
  unfold sooFanStd at hfk
  by_cases hg : sig.g = 0
  · simp [hg] at hfk
  · simp only [hg, beq_iff_eq, ↓reduceIte, Array.mem_toList_iff, Array.mem_ofFn] at hfk
    obtain ⟨i, rfl⟩ := hfk
    exact canonFKey_tag_ne_tPAD (by decide) _ _ _

theorem renameOOInSOO_tag_ne_tPAD (fk : FKey) (old nek : EKey) :
    (renameOOInSOO fk old nek).tag ≠ tPAD := by
  unfold renameOOInSOO
  exact canonFKey_tag_ne_tPAD (by decide) _ _ _

theorem applyFanCutPat_tag_ne_tPAD (ooCutSep off : Nat) (fs : Array FKey) (bs : Array BBase)
    (pat : CutPat) (hnp : ∀ fk ∈ fs.toList, fk.tag ≠ tPAD) :
    ∀ fk ∈ (applyFanCutPat ooCutSep off fs bs pat).1, fk.tag ≠ tPAD := by
  intro fk hfk
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hfk
  have htfs : t < fs.size := by
    rwa [(applyFanCutPat_len ooCutSep off fs bs pat).1] at ht
  by_cases hlt : t < off
  · rw [(applyFanCutPat_getElem ooCutSep off fs bs pat).1 t hlt htfs]
    exact hnp _ (Array.mem_toList_iff.mpr (Array.getElem_mem htfs))
  · by_cases hrt : t - off < bs.size
    · have h1 := ((applyFanCutPat_getElem ooCutSep off fs bs pat).2 (t - off) hrt).2 (by omega)
      have hcast : (applyFanCutPat ooCutSep off fs bs pat).1[t]'ht =
          (applyFanCutPat ooCutSep off fs bs pat).1[off + (t - off)]'(by omega) := by
        congr 1; omega
      rw [hcast, h1]
      split_ifs
      · exact hnp _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
      · exact renameOOInSOO_tag_ne_tPAD _ _ _
      · exact hnp _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
    · have hFoldNe : ∀ (step : Array FKey → Nat → Array FKey) (l : List Nat) (arr : Array FKey)
          (hSz : ∀ a idx, (step a idx).size = a.size),
          (∀ a idx i (hi : i < a.size), i ≠ off + idx →
            (step a idx)[i]'(by rw [hSz]; exact hi) = a[i]'hi) →
          ∀ (i : Nat) (hi : i < arr.size), (∀ idx ∈ l, i ≠ off + idx) →
            (l.foldl step arr)[i]'(by
              have hsz : ∀ (l' : List Nat) (a' : Array FKey), (l'.foldl step a').size = a'.size := by
                intro l'; induction l' with
                | nil => intro a'; rfl
                | cons _ rs ih => intro a'; simp only [List.foldl_cons, ih, hSz]
              rw [hsz]; exact hi) = arr[i]'hi := by
        intro step l arr hSz hNe
        induction l generalizing arr with
        | nil => intro i hi _; rfl
        | cons j rest ih =>
          intro i hi hne
          simp only [List.foldl_cons]
          rw [ih (step arr j) i (by rw [hSz]; exact hi) (fun x hx => hne x (List.mem_cons_of_mem j hx))]
          exact hNe arr j i hi (hne j List.mem_cons_self)
      unfold applyFanCutPat at ht ⊢
      by_cases h0 : ooCutSep == 0
      · simp only [h0, ↓reduceIte] at ht ⊢
        exact hnp _ (Array.mem_toList_iff.mpr (Array.getElem_mem htfs))
      · have h0F : (ooCutSep == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0F, Bool.false_eq_true, ↓reduceIte, Array.getElem_toList] at ht ⊢
        let stFn (a : Array FKey) (idx : Nat) : Array FKey :=
          let sp := pat.specs.getD idx (0, 0, 0)
          let oldB := bs.getD idx default
          let nek := newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
          if nek != oldB.ek then a.set! (off + idx) (renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)
          else a
        have hSetNe : ∀ (a : Array FKey) (pos i : Nat) (v : FKey) (hi : i < a.size),
            i ≠ pos → (a.set! pos v)[i]'(by simpa using hi) = a[i]'hi := by
          intro a pos i v hi hne
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.getElem_setIfInBounds_ne hi (Ne.symm hne)
        have hEq := hFoldNe stFn (List.range bs.size) fs
          (fun a idx => by dsimp only [stFn]; split_ifs <;> simp)
          (fun a idx i hi hne => by
            dsimp only [stFn]
            split_ifs
            · exact hSetNe a (off + idx) i _ hi hne
            · rfl)
          t htfs (fun idx hidx => by have := List.mem_range.mp hidx; omega)
        rw [hEq]; exact hnp _ (Array.mem_toList_iff.mpr (Array.getElem_mem htfs))

theorem sooFanStd_getElem (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) :
    let (fs, bs) := sooFanStd sv sig gbP gbN ekL ekR inFn
    fs.size = sig.g ∧ bs.size = sig.g ∧
    ∀ (t : Nat) (_ht : t < sig.g) (htf : t < fs.size) (htb : t < bs.size),
      let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
      let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
      let eka := if t = 0 then ekL else inFn oa
      let ekb := if t + 1 = sig.g then ekR else inFn ob
      fs[t]'htf =
        canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
      bs[t]'htb =
        ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  have hgNe : sig.g ≠ 0 → (sig.g == 0) = false := fun h => beq_false_of_ne h
  by_cases hg : sig.g = 0
  · dsimp only [sooFanStd]; simp only [hg, beq_self_eq_true, ↓reduceIte, Array.size_empty, true_and]
    intro t ht; omega
  · have hF : (sig.g == 0) = false := hgNe hg
    dsimp only [sooFanStd]; simp only [hF, Bool.false_eq_true, ↓reduceIte, Array.size_ofFn, true_and]
    intro t ht _ _
    set oL := oSharedStd gbP (min sig.g 2)
    set oR := oSharedStd (min sig.g 2) gbN
    set mid : Array VKey := #[oL] ++ (List.range (sig.g - 1)).toArray.map (o3Std sig.g)
    set oSeq : Array VKey := mid.push oR
    have hSz1 : (#[oL] : Array VKey).size = 1 := rfl
    have hSzMid : mid.size = sig.g := by
      show (#[oL] ++ (List.range (sig.g - 1)).toArray.map (o3Std sig.g)).size = sig.g
      rw [Array.size_append, hSz1, Array.size_map, List.size_toArray, List.length_range]; omega
    have hSz : oSeq.size = sig.g + 1 := by
      show (mid.push oR).size = sig.g + 1
      rw [Array.size_push, hSzMid]
    have hGet : ∀ (k : Nat) (hk : k ≤ sig.g),
        oSeq.getD k default =
          if k = 0 then oL else if k = sig.g then oR else o3Std sig.g (k - 1) := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      by_cases h0 : k = 0
      · subst h0
        simp only [↓reduceIte, oSeq]
        rw [Array.getElem_push_lt (by rw [hSzMid]; omega)]
        change (#[oL] ++ (List.range (sig.g - 1)).toArray.map (o3Std sig.g))[0]'_ = oL
        rw [Array.getElem_append_left (by rw [hSz1]; omega)]
        rfl
      · by_cases hEnd : k = sig.g
        · subst hEnd
          simp only [h0, ↓reduceIte, oSeq]
          have hEq := Array.getElem_push_eq (xs := mid) (x := oR)
          convert hEq using 2; exact hSzMid.symm
        · simp only [h0, hEnd, ↓reduceIte, oSeq]
          rw [Array.getElem_push_lt (by rw [hSzMid]; omega)]
          change (#[oL] ++ (List.range (sig.g - 1)).toArray.map (o3Std sig.g))[k]'_ = o3Std sig.g (k - 1)
          rw [Array.getElem_append_right (by rw [hSz1]; omega)]
          simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range, hSz1]
    have hA : oSeq.getD t default = if t = 0 then oL else o3Std sig.g (t - 1) := by
      rw [hGet t (by omega)]
      by_cases h0 : t = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (show t ≠ sig.g by omega)]
    have hB : oSeq.getD (t + 1) default = if t + 1 = sig.g then oR else o3Std sig.g t := by
      rw [hGet (t + 1) (by omega), ite_eq_right (Nat.succ_ne_zero t)]
      by_cases hE : t + 1 = sig.g
      · rw [ite_eq_left hE, ite_eq_left hE]
      · rw [ite_eq_right hE, ite_eq_right hE, Nat.add_sub_cancel]
    have h0eq : (t == 0) = decide (t = 0) := by cases t <;> rfl
    have hEeq : (t + 1 == sig.g) = decide (t + 1 = sig.g) := by
      by_cases h : t + 1 = sig.g <;> simp [h]
    constructor
    · simp only [Array.getElem_ofFn, hA, hB, h0eq, hEeq]
      by_cases h0 : t = 0 <;> by_cases hE : t + 1 = sig.g <;> simp [h0, hE]
    · simp only [Array.getElem_ofFn, hA, hB]

/-- Canonical `tDDD` `FKey` for a face `f` under `onlineDeepTauOf`. -/
noncomputable def onlineDddFKeyOf (D : RadialStrictVoronoiCover 30 radius) (env : SliceEnv)
    (f : D.Face) : FKey :=
  let t0 := onlineDeepTauOf D env (positiveTriangle f).a
  let t1 := onlineDeepTauOf D env (positiveTriangle f).b
  let t2 := onlineDeepTauOf D env (positiveTriangle f).c
  let (s0, s1, s2) :=
    if t0 ≤ t1 then
      if t1 ≤ t2 then (t0, t1, t2)
      else if t0 ≤ t2 then (t0, t2, t1)
      else (t2, t0, t1)
    else
      if t0 ≤ t2 then (t1, t0, t2)
      else if t1 ≤ t2 then (t1, t2, t0)
      else (t2, t1, t0)
  mkDDDFace env.c.a
    (env.tauAll.getD s0 default) (env.tauAll.getD s1 default) (env.tauAll.getD s2 default)

theorem onlineDddFKeyOf_eq_sorted {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {f : D.Face} {v0 v1 v2 : Fin D.m}
    (hf : f.val = {v0, v1, v2})
    (hle01 : onlineDeepTauOf D env v0 ≤ onlineDeepTauOf D env v1)
    (hle12 : onlineDeepTauOf D env v1 ≤ onlineDeepTauOf D env v2) :
    onlineDddFKeyOf D env f = mkDDDFace env.c.a
      (env.tauAll.getD (onlineDeepTauOf D env v0) default)
      (env.tauAll.getD (onlineDeepTauOf D env v1) default)
      (env.tauAll.getD (onlineDeepTauOf D env v2) default) := by
  have hTri : ∀ {a b c x y z : Nat},
      a ≤ b → b ≤ c → ({a, b, c} : Multiset Nat) = {x, y, z} →
      (a, b, c) =
        if x ≤ y then
          if y ≤ z then (x, y, z)
          else if x ≤ z then (x, z, y)
          else (z, x, y)
        else
          if x ≤ z then (y, x, z)
          else if y ≤ z then (y, z, x)
          else (z, y, x) := by
    intro a b c x y z hab hbc hms
    have hPermMs : ∀ u v w : Nat,
        ([x, y, z].Perm [u, v, w]) → u ≤ v → v ≤ w → (a, b, c) = (u, v, w) := by
      intro u v w hp huv hvw
      have h1 : [a, b, c].Perm [u, v, w] := (Multiset.coe_eq_coe.mp hms).trans hp
      have hS1 : List.Pairwise (· ≤ ·) [a, b, c] := by simp [hab, hbc, le_trans hab hbc]
      have hS2 : List.Pairwise (· ≤ ·) [u, v, w] := by simp [huv, hvw, le_trans huv hvw]
      have hEqL : [a, b, c] = [u, v, w] := List.Perm.eq_of_pairwise' hS1 hS2 h1
      cases hEqL; rfl
    split_ifs
    · exact hPermMs x y z (List.Perm.refl _) (by assumption) (by assumption)
    · exact hPermMs x z y (List.Perm.cons x (List.Perm.swap z y [])) (by omega) (by omega)
    · exact hPermMs z x y ((List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y])) (by omega) (by omega)
    · exact hPermMs y x z (List.Perm.swap y x [z]) (by omega) (by omega)
    · exact hPermMs y z x ((List.Perm.swap y x [z]).trans (List.Perm.cons y (List.Perm.swap z x []))) (by omega) (by omega)
    · exact hPermMs z y x (((List.Perm.swap y x [z]).trans (List.Perm.cons y (List.Perm.swap z x []))).trans (List.Perm.swap z y [x])) (by omega) (by omega)
  have hTriVal := positiveTriangle_valid D.normalizedCover f
  have hPosSet : f.val = {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} :=
    (positiveTriangle_vertices f).symm
  have hcard3 (x y z : Fin D.m) (h : f.val = {x, y, z}) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    have h3 := f.card; rw [h] at h3
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [h1, show ({y, y, z} : Finset _) = {y, z} by ext w; simp] at h3
      have := Finset.card_le_two (a := y) (b := z); omega
    · rw [h1, show ({x, z, z} : Finset _) = {x, z} by ext w; simp] at h3
      have := Finset.card_le_two (a := x) (b := z); omega
    · rw [h1, show ({z, y, z} : Finset _) = {z, y} by ext w; simp [or_comm]] at h3
      have := Finset.card_le_two (a := z) (b := y); omega
  have hNe := hcard3 _ _ _ hPosSet
  have hvNe := hcard3 _ _ _ hf
  have hFinsetVal : ∀ x y z : Fin D.m, x ≠ y → y ≠ z → x ≠ z →
      ({x, y, z} : Finset (Fin D.m)).val = x ::ₘ y ::ₘ {z} := by
    intro x y z hxy hyz hxz
    rw [Finset.insert_val_of_notMem (by simp [hxy, hxz]),
      Finset.insert_val_of_notMem (by simp [hyz]), Finset.singleton_val]
  have hEqF : ({v0, v1, v2} : Finset (Fin D.m)) =
      {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} := hf.symm.trans hPosSet
  have hMsEq : ({v0, v1, v2} : Multiset (Fin D.m)) =
      {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} := by
    have h1 := congrArg Finset.val hEqF
    rw [hFinsetVal v0 v1 v2 hvNe.1 hvNe.2.1 hvNe.2.2,
      hFinsetVal _ _ _ hNe.1 hNe.2.1 hNe.2.2] at h1
    exact h1
  have hTauMs := congrArg (Multiset.map (onlineDeepTauOf D env)) hMsEq
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hTauMs
  have hSort := hTri hle01 hle12 hTauMs
  unfold onlineDddFKeyOf; dsimp only; rw [← hSort]

theorem dddFace_slotOpt_of_condB {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hIcF : env.c.useIc = false)
    {f : D.Face} (hf : f ∈ dddFaces D) :
    ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hCondB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env = true := by
    have hCoreF : (!(if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env)) = false := by
      unfold checkK4OnlineSliceEnv at hSlOk
      cases hb : (if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
          else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env) with
      | true => rfl
      | false =>
        simp [hb] at hSlOk
    simp only [hIcF, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false',
      Bool.and_eq_true] at hCoreF
    exact hCoreF.1
  let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
  set hTri := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P0 hf
  set v0 := hTri.choose
  set v1 := hTri.choose_spec.choose
  set v2 := hTri.choose_spec.choose_spec.choose
  obtain ⟨h01, h12, h20, hv0, hv1, hv2, hfv, hle01, hle12⟩ := hTri.choose_spec.choose_spec.choose_spec
  change v0 ≠ v1 at h01; change v1 ≠ v2 at h12; change v2 ≠ v0 at h20
  change v0 ∈ DeepSites D at hv0; change v1 ∈ DeepSites D at hv1; change v2 ∈ DeepSites D at hv2
  change onlineDeepTauOf D env v0 ≤ onlineDeepTauOf D env v1 at hle01
  change onlineDeepTauOf D env v1 ≤ onlineDeepTauOf D env v2 at hle12
  rw [onlineDddFKeyOf_eq_sorted hfv hle01 hle12]
  have hdGe3 : 3 ≤ env.c.d := by
    have hsub : ({v0, v1, v2} : Finset (Fin D.m)) ⊆ DeepSites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({v0, v1, v2} : Finset (Fin D.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm]), Finset.card_pair h12]
    have hle := Finset.card_le_card hsub
    rw [hc3, DeepSites_card, hMatch.d_eq] at hle; exact hle
  have hfHiGe1 : 1 ≤ env.c.fHi := by
    have h1 : 1 ≤ (dddFaces D).card := Finset.card_pos.mpr ⟨f, hf⟩
    have h2 := hMatch.f_le; change (dddFaces D).card ≤ env.c.fHi at h2; omega
  have hNotPrune : env.isD1Prune = false := by
    have hex := (initSliceEnv_extra_fields hinit).2.2.2.1
    rw [hex]
    have hnotLe : ¬ (env.c.d = 1) := by omega
    have hne : sl.d ≠ 1 := by
      have h2 := (initSliceEnv_wf hcache hinit).2.2.2.2.2.2.2.2.1; omega
    simp [beq_false_of_ne hne]
  have ht0 : onlineDeepTauOf D env v0 < env.tauAll.size := by
    have h := (P0.tau_lt v0 hv0).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
  have ht1 : onlineDeepTauOf D env v1 < env.tauAll.size := by
    have h := (P0.tau_lt v1 hv1).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
  have ht2 : onlineDeepTauOf D env v2 < env.tauAll.size := by
    have h := (P0.tau_lt v2 hv2).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
  have hInB : (onlineDeepTauOf D env v0, onlineDeepTauOf D env v1, onlineDeepTauOf D env v2) ∈
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBItems env := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBItems
    have hCond : (!env.c.useIc && decide (1 < env.c.d) &&
        (env.c.a == 0 || decide (1 ≤ env.c.fHi)) && !env.isD1Prune) = true := by
      simp [hIcF, hNotPrune, show 1 < env.c.d by omega, hfHiGe1]
    simp only [hCond, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨onlineDeepTauOf D env v0, ht0,
      onlineDeepTauOf D env v1 - onlineDeepTauOf D env v0, by omega,
      onlineDeepTauOf D env v2 - onlineDeepTauOf D env v1, by omega, ?_⟩
    simp [show onlineDeepTauOf D env v0 + (onlineDeepTauOf D env v1 - onlineDeepTauOf D env v0) =
        onlineDeepTauOf D env v1 by omega,
      show onlineDeepTauOf D env v1 + (onlineDeepTauOf D env v2 - onlineDeepTauOf D env v1) =
        onlineDeepTauOf D env v2 by omega]
  obtain ⟨row, hRow, _⟩ := streamAllOpt_some_of_mem hCondB hInB
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBRowOf at hRow; dsimp only [bind, Option.bind] at hRow
  cases hfs : env.faceSlotOpt (mkDDDFace env.c.a
      (env.tauAll.getD (onlineDeepTauOf D env v0) default)
      (env.tauAll.getD (onlineDeepTauOf D env v1) default)
      (env.tauAll.getD (onlineDeepTauOf D env v2) default)) with
  | none => rw [hfs] at hRow; cases hRow
  | some p => rcases p with ⟨i, v⟩; exact ⟨i, v, rfl⟩

/-! ### 2B. Fan Block Indexing & Uniqueness Helpers -/

private theorem startIdx_mem_excisedBndEdges {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) :
    blk.startIdx ∈ blk.excisedBndEdges := by
  cases blk <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]

theorem bndOwner_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) :
    Function.Injective (fun i : Fin B0 => D.boundary.owner (E.blocks i).startIdx) := by
  intro i j h
  have hs := D.owner_injective h
  by_contra hne
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ i) (Finset.mem_univ j) hne)
    (startIdx_mem_excisedBndEdges (E.blocks i)) (hs ▸ startIdx_mem_excisedBndEdges (E.blocks j))

theorem finRotate_finRotate_ne {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at hv; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem finRotate_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega

theorem finRotate_iterate_inj_lt {n : Nat} (p : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n) (hEq : (finRotate n)^[a] p = (finRotate n)^[b] p) : a = b := by
  have hv := congrArg Fin.val hEq
  rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
  have hp := p.isLt
  by_contra hne
  have haux (x y : Nat) (hxy : x < y) (hy : y < n)
      (hm : (p.val + x) % n = (p.val + y) % n) : False := by
    have h1 : (p.val + y + (n - (p.val + x) % n)) % n =
        (p.val + x + (n - (p.val + x) % n)) % n := by
      rw [Nat.add_mod, ← hm, ← Nat.add_mod]
    have hR : (p.val + x + (n - (p.val + x) % n)) % n = 0 := by
      have hlt := Nat.mod_lt (p.val + x) (by omega : 0 < n)
      rw [Nat.add_mod (p.val + x)]
      by_cases hz : (p.val + x) % n = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : n - (p.val + x) % n < n),
          show (p.val + x) % n + (n - (p.val + x) % n) = n by omega, Nat.mod_self]
    have hL : (p.val + y + (n - (p.val + x) % n)) % n = (y - x) % n := by
      have heq : p.val + y + (n - (p.val + x) % n) =
          (y - x) + (p.val + x + (n - (p.val + x) % n)) := by omega
      rw [heq, Nat.add_mod, hR, Nat.add_zero, Nat.mod_mod]
    rw [hL, hR, Nat.mod_eq_of_lt (by omega)] at h1; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux a b hlt hb hv
  · exact haux b a hgt ha hv.symm

theorem step_end_eq_next_core {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    (finRotate cert.B0)^[(CD.step j).fanBnds.length] (CD.stepStartPos j) =
      CD.coreStartPos (finRotate CD.R j) := by
  have htot : (((List.finRange CD.R).map fun j' =>
      (CD.coreFanBnds j').length + (CD.step j').fanBnds.length).sum) = cert.B0 := by
    have hlen := congrArg List.length CD.bnds_cyclic
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map, List.length_map, List.length_finRange] at hlen
    simpa only [List.length_append] using hlen
  dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.stepStartPos, K4CorridorDecomp.coreBndOffset]
  rw [← Function.iterate_add_apply, Nat.add_comm ((CD.step j).fanBnds.length), Nat.add_assoc]
  by_cases hlt : j.val + 1 < CD.R
  · have hrotVal : (finRotate CD.R j).val = j.val + 1 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_eq_of_lt hlt]
    rw [hrotVal, List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
      List.map_append, List.sum_append]
    simp [List.getElem_finRange, Fin.eta]
  · have hjLast : j.val + 1 = CD.R := by have := j.isLt; omega
    have hrotVal : (finRotate CD.R j).val = 0 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hjLast, Nat.mod_self]
    rw [hrotVal, List.take_zero, List.map_nil, List.sum_nil, Function.iterate_zero_apply]
    have hfull : ((List.finRange CD.R).take j.val).map (fun j' => (CD.coreFanBnds j').length + (CD.step j').fanBnds.length) ++
        [(CD.coreFanBnds j).length + (CD.step j).fanBnds.length] =
        (List.finRange CD.R).map (fun j' => (CD.coreFanBnds j').length + (CD.step j').fanBnds.length) := by
      have ht1 := List.take_add_one (l := List.finRange CD.R) (i := j.val)
      rw [hjLast, List.take_of_length_le (by simp), List.getElem?_eq_getElem (by simp),
        Option.toList_some] at ht1
      conv_rhs => rw [ht1]
      simp [List.getElem_finRange, Fin.eta]
    have hsumEq : (((List.finRange CD.R).take j.val).map fun j' =>
          (CD.coreFanBnds j').length + (CD.step j').fanBnds.length).sum +
          ((CD.coreFanBnds j).length + (CD.step j).fanBnds.length) = cert.B0 := by
      have := congrArg List.sum hfull
      simpa [List.sum_append, htot] using this
    rw [hsumEq]
    apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt CD.bnds_start.isLt]

/-- Uniqueness of fan membership in `bnds_cyclic` (`2 * j` = core fan `j`, `2 * j + 1` = step fan `j`). -/
def corridorFanBndsAt {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (k : Fin (2 * CD.R)) :
    List (Fin cert.B0) :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then CD.coreFanBnds j else (CD.step j).fanBnds

theorem corridorFanBndsAt_flatMap {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) :
    (List.finRange (2 * CD.R)).flatMap (corridorFanBndsAt CD) =
      (List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] CD.bnds_start := by
  have hPair : ∀ (n : Nat) (f g : Fin n → List (Fin cert.B0)),
      (List.finRange (2 * n)).flatMap (fun k => if k.val % 2 = 0 then f ⟨k.val / 2, by omega⟩ else g ⟨k.val / 2, by omega⟩) =
        (List.finRange n).flatMap (fun j => f j ++ g j) := by
    intro n f g
    suffices ∀ m (hm : m ≤ n),
        ((List.finRange (2 * n)).take (2 * m)).flatMap
          (fun k => if k.val % 2 = 0 then f ⟨k.val / 2, by omega⟩ else g ⟨k.val / 2, by omega⟩) =
        ((List.finRange n).take m).flatMap (fun j => f j ++ g j) by
      have h := this n le_rfl
      simpa only [List.take_of_length_le (by simp : (List.finRange (2 * n)).length ≤ 2 * n),
        List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using h
    intro m
    induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 : (List.finRange (2 * n)).take (2 * (r + 1)) =
          (List.finRange (2 * n)).take (2 * r) ++ [⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩] := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange, List.append_assoc]
      have h2 : (List.finRange n).take (r + 1) =
          (List.finRange n).take r ++ [⟨r, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [h1, h2, List.flatMap_append, List.flatMap_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      simp [show (2 * r) % 2 = 0 by omega,
        show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega]
  rw [← CD.bnds_cyclic]
  exact hPair CD.R CD.coreFanBnds (fun j => (CD.step j).fanBnds)

theorem flatMap_mem_unique {α β : Type} {l : List α} {f : α → List β}
    (hnd : (l.flatMap f).Nodup) {a1 a2 : α} (ha1 : a1 ∈ l) (ha2 : a2 ∈ l)
    (hlnd : l.Nodup) {x : β} (h1 : x ∈ f a1) (h2 : x ∈ f a2) :
    a1 = a2 := by
  induction l with
  | nil => cases ha1
  | cons a rest ih =>
    rw [List.nodup_cons] at hlnd
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp ha1 with rfl | h1r <;> rcases List.mem_cons.mp ha2 with rfl | h2r
    · rfl
    · exact (hnd.2.2 x h1 x (List.mem_flatMap.mpr ⟨a2, h2r, h2⟩) rfl).elim
    · exact (hnd.2.2 x h2 x (List.mem_flatMap.mpr ⟨a1, h1r, h1⟩) rfl).elim
    · exact ih hnd.2.1 h1r h2r hlnd.2

theorem exists_unique_fan_of_pos {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (pos : Fin cert.B0) :
    ∃! p : Fin (2 * CD.R) × Nat, ∃ ht : p.2 < (corridorFanBndsAt CD p.1).length,
      (corridorFanBndsAt CD p.1)[p.2]'ht = pos := by
  have hFlat := corridorFanBndsAt_flatMap CD
  have hB0nd : ((List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] CD.bnds_start).Nodup :=
    List.Nodup.map (fun a b h => Fin.ext (finRotate_iterate_inj_lt CD.bnds_start a.isLt b.isLt h))
      (List.nodup_finRange cert.B0)
  have hFlatNd : ((List.finRange (2 * CD.R)).flatMap (corridorFanBndsAt CD)).Nodup := by rwa [hFlat]
  have hMem : pos ∈ (List.finRange (2 * CD.R)).flatMap (corridorFanBndsAt CD) := by
    rw [hFlat]
    have hPerm : ((List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] CD.bnds_start).Perm
        (Finset.univ : Finset (Fin cert.B0)).toList := by
      rw [← CD.bnds_cyclic]; exact corridorBndsPerm CD
    exact hPerm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ pos))
  obtain ⟨k, _, hkMem⟩ := List.mem_flatMap.mp hMem
  obtain ⟨t, ht, hEq⟩ := List.mem_iff_getElem.mp hkMem
  refine ⟨(k, t), ⟨ht, hEq⟩, ?_⟩
  rintro ⟨k', t'⟩ ⟨ht', hEq'⟩
  have hkEq : k' = k := flatMap_mem_unique hFlatNd (List.mem_finRange k') (List.mem_finRange k)
    (List.nodup_finRange _) (hEq' ▸ List.getElem_mem ht') (hEq ▸ List.getElem_mem ht)
  subst hkEq
  have hkNd : (corridorFanBndsAt CD k').Nodup :=
    (List.nodup_flatMap.mp hFlatNd).1 k' (List.mem_finRange k')
  have htEq : t' = t := (List.Nodup.getElem_inj_iff hkNd).mp (hEq'.trans hEq.symm)
  subst htEq; rfl

theorem corridorFanBndsAt_startPos {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (k : Fin (2 * CD.R))
    (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    let j : Fin CD.R := ⟨k.val / 2, by omega⟩
    (corridorFanBndsAt CD k)[t]'ht =
      (finRotate cert.B0)^[t] (if k.val % 2 = 0 then CD.coreStartPos j else CD.stepStartPos j) := by
  dsimp only [corridorFanBndsAt] at ht ⊢
  by_cases h : k.val % 2 = 0
  · simp only [h, ↓reduceIte] at ht ⊢; exact coreFanBnds_getElem CD _ t ht
  · simp only [h, ↓reduceIte] at ht ⊢; exact stepFanBnds_getElem CD _ t ht

theorem shell_step_unique {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) :
    Function.Injective CD.core ∧
    (∀ (j1 j2 : Fin CD.R), ∀ v, v ∈ (CD.step j1).shellSites → v ∈ (CD.step j2).shellSites → j1 = j2) ∧
    (∀ (j1 j2 : Fin CD.R), CD.core j1 ∉ (CD.step j2).shellSites) ∧
    (∀ j : Fin CD.R, ((CD.step j).shellSites).Nodup) := by
  have hNd : ((List.finRange CD.R).flatMap fun j => CD.core j :: (CD.step j).shellSites).Nodup :=
    CD.shell_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hEach (j : Fin CD.R) : CD.core j ∉ (CD.step j).shellSites ∧ (CD.step j).shellSites.Nodup :=
    List.nodup_cons.mp ((List.nodup_flatMap.mp hNd).1 j (List.mem_finRange j))
  refine ⟨fun j1 j2 hEq => flatMap_mem_unique hNd (List.mem_finRange j1) (List.mem_finRange j2)
      (List.nodup_finRange _) (x := CD.core j1) List.mem_cons_self (hEq ▸ List.mem_cons_self),
    fun j1 j2 v h1 h2 => flatMap_mem_unique hNd (List.mem_finRange j1) (List.mem_finRange j2)
      (List.nodup_finRange _) (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2),
    fun j1 j2 hMem => by
      have hj := flatMap_mem_unique hNd (List.mem_finRange j1) (List.mem_finRange j2)
        (List.nodup_finRange _) List.mem_cons_self (List.mem_cons_of_mem _ hMem)
      subst hj; exact (hEach j1).1 hMem,
    fun j => (hEach j).2⟩

/-! ## Section 3: Unconditional `K4OnlineKeyLabeling` Constructor (`a = 0`) -/

/-- Exact `VKey` assigned to a boundary block endpoint inside fan `k` at local offset `t`. -/
def fanBndVKeyA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (k : Fin (2 * CD.R)) (t : Nat) : VKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  let s1 := DPState.ofShellSig (CD.core_sig j)
  if k.val % 2 = 0 then
    if t = 0 then oSharedStd (CD.gbPrev j) s1.gbStd else o3Std s1.g (t - 1)
  else
    match CD.step j with
    | .directSSO _ => default
    | .singlePocket _ tipSig .. =>
      let tip := DPState.ofShellSig tipSig
      if t = 0 then oSharedStd s1.gbStd tip.gbStd else o3Std tip.g (t - 1)
    | .doublePocket orient _ _ gT gM .. =>
      let gbT := min gT 2; let gbM := min gM 2
      match orient with
      | .left2L =>
        if t = 0 then oSharedStd s1.gbStd gbT
        else if t < gT then o3Std gT (t - 1)
        else if t = gT then oSharedStd gbT gbM
        else o3Std gM (t - gT - 1)
      | .right2R =>
        if t = 0 then oSharedStd s1.gbStd gbM
        else if t < gM then o3Std gM (t - 1)
        else if t = gM then oSharedStd gbM gbT
        else o3Std gT (t - gM - 1)

/-- Canonical `a = 0` `VKey` at the left endpoint of fan slot `k: Fin (2 * CD.R)`. -/
def fanStartVKeyA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (k : Fin (2 * CD.R)) : VKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then oSharedStd (CD.gbPrev j) (DPState.ofShellSig (CD.core_sig j)).gbStd
  else oSharedStd (DPState.ofShellSig (CD.core_sig j)).gbStd (CD.gbNext j)

theorem fanStartVKeyA0_of_empty {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (ha0 : cert.a = 0)
    (k : Fin (2 * CD.R)) (hemp : corridorFanBndsAt CD k = []) :
    fanStartVKeyA0 CD k = fanStartVKeyA0 CD (finRotate (2 * CD.R) k) := by
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  have hlen0 : (corridorFanBndsAt CD k).length = 0 := by rw [hemp]; rfl
  unfold corridorFanBndsAt at hlen0
  unfold fanStartVKeyA0
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte] at hlen0 ⊢
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R)]; dsimp [j]; omega
    have hrotE : (finRotate (2 * CD.R) k).val % 2 ≠ 0 := by rw [hrotVal]; omega
    have hrotD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = j.val; rw [hrotVal]; omega
    have hNLp : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0 j
    have hg0 : (CD.core_sig j).g = 0 := by
      rw [CD.coreFanBnds_len j] at hlen0
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] at hlen0; exact hlen0
    have hgb0 : (DPState.ofShellSig (CD.core_sig j)).gbStd = 0 := by
      dsimp only [DPState.gbStd, DPState.ofShellSig]; rw [hg0]; rfl
    simp only [hrotE, hrotD, ↓reduceIte]
    change oSharedStd (CD.gbPrev j) (DPState.ofShellSig (CD.core_sig j)).gbStd =
      oSharedStd (DPState.ofShellSig (CD.core_sig j)).gbStd (CD.gbNext j)
    rw [hgb0, oSharedStd_zero_right, oSharedStd_zero_left]
  · simp only [hev, ↓reduceIte] at hlen0 ⊢
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hkEq : k.val = 2 * j.val + 1 := by dsimp [j]; omega
      by_cases hlast : j.val + 1 = CD.R
      · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
          Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
    have hrotE : (finRotate (2 * CD.R) k).val % 2 = 0 := by rw [hrotVal]; omega
    have hrotD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val; rw [hrotVal]; omega
    simp only [hrotE, hrotD, ↓reduceIte]
    have hSL := CD.step_len_ok j
    cases hst : CD.step j with
    | directSSO _ =>
      have h1 : CD.gbNext j = (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbStd := by
        unfold K4CorridorDecomp.gbNext; rw [hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha0,
          DPState.gbStd, DPState.ofShellSig]
      have h2 : CD.gbPrev (finRotate CD.R j) = (DPState.ofShellSig (CD.core_sig j)).gbStd := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha0,
          DPState.gbStd, DPState.ofShellSig]
      rw [h1, h2]
    | singlePocket _ tipSig _ _ _ _ fanB _ =>
      rw [hst] at hlen0 hSL
      have hNLp : tipSig.isLp = false := hSL.2.2 ha0
      have hg0 : tipSig.g = 0 := by
        have hL : fanB.length = tipSig.fanBlocks := hSL.1
        change fanB.length = 0 at hlen0
        rw [hL] at hlen0; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] at hlen0; exact hlen0
      have h1 : CD.gbNext j = 0 := by
        unfold K4CorridorDecomp.gbNext; rw [hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha0, hg0]
      have h2 : CD.gbPrev (finRotate CD.R j) = 0 := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha0, hg0]
      rw [h1, h2, oSharedStd_zero_right, oSharedStd_zero_left]
    | doublePocket _ _ _ gT gM hgT _ _ _ _ _ _ fanB =>
      rw [hst] at hlen0 hSL
      change fanB.length = 0 at hlen0
      change fanB.length = gT + gM at hSL
      omega

theorem fanBndVKeyA0_zero_eq_start {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (ha0 : cert.a = 0)
    (k : Fin (2 * CD.R)) (hpos : 0 < (corridorFanBndsAt CD k).length) :
    fanBndVKeyA0 CD k 0 = fanStartVKeyA0 CD k := by
  unfold fanBndVKeyA0 fanStartVKeyA0
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · simp [hev]
  · simp only [hev, ↓reduceIte]
    unfold corridorFanBndsAt at hpos; simp only [hev, ↓reduceIte] at hpos
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at hpos; simp [K4CorridorStep.fanBnds] at hpos
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      unfold K4CorridorDecomp.gbNext; rw [hst]
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha0,
        DPState.gbStd, DPState.ofShellSig]
    | doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
      cases orient <;>
        (unfold K4CorridorDecomp.gbNext; rw [hst]
         simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.ga1])

theorem fanStartVKeyA0_eq_unique {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (ha0 : cert.a = 0)
    (k k' : Fin (2 * CD.R)) (t' : Nat) (ht' : t' < (corridorFanBndsAt CD k').length)
    (hPos : (corridorFanBndsAt CD k')[t']'ht' =
      (if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
       else CD.stepStartPos ⟨k.val / 2, by omega⟩)) :
    fanBndVKeyA0 CD k' t' = fanStartVKeyA0 CD k := by
  have hEx : ∃ m : Nat, 0 < (corridorFanBndsAt CD ((finRotate (2 * CD.R))^[m] k)).length := by
    let dist := (k'.val + 2 * CD.R - k.val) % (2 * CD.R)
    have hreach : (finRotate (2 * CD.R))^[dist] k = k' := by
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
      have h1 := k.isLt; have h2 := k'.isLt
      dsimp [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.val + (k'.val + 2 * CD.R - k.val) = k'.val + 2 * CD.R by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    exact ⟨dist, by rw [hreach]; omega⟩
  let mMin := Nat.find hEx
  have hmPos : 0 < (corridorFanBndsAt CD ((finRotate (2 * CD.R))^[mMin] k)).length := Nat.find_spec hEx
  have hmEmp : ∀ r < mMin, corridorFanBndsAt CD ((finRotate (2 * CD.R))^[r] k) = [] := fun r hr =>
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos (Nat.find_min hEx hr))
  have hChain : ∀ r ≤ mMin,
      fanStartVKeyA0 CD k = fanStartVKeyA0 CD ((finRotate (2 * CD.R))^[r] k) ∧
      (if ((finRotate (2 * CD.R))^[r] k).val % 2 = 0 then
        CD.coreStartPos ⟨((finRotate (2 * CD.R))^[r] k).val / 2, by omega⟩
       else CD.stepStartPos ⟨((finRotate (2 * CD.R))^[r] k).val / 2, by omega⟩) =
      (if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
       else CD.stepStartPos ⟨k.val / 2, by omega⟩) := by
    intro r; induction r with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ s ih =>
      intro hs
      obtain ⟨hvk, hposEq⟩ := ih (by omega)
      let ks := (finRotate (2 * CD.R))^[s] k
      have hksEmp : corridorFanBndsAt CD ks = [] := hmEmp s (by omega)
      have hstepK : (finRotate (2 * CD.R))^[s + 1] k = finRotate (2 * CD.R) ks :=
        Function.iterate_succ_apply' _ s k
      have hStepPosEq : ∀ (a b : Fin (2 * CD.R)), a = b →
          (if a.val % 2 = 0 then CD.coreStartPos ⟨a.val / 2, by omega⟩
           else CD.stepStartPos ⟨a.val / 2, by omega⟩) =
          (if b.val % 2 = 0 then CD.coreStartPos ⟨b.val / 2, by omega⟩
           else CD.stepStartPos ⟨b.val / 2, by omega⟩) := by
        rintro a _ rfl; rfl
      have hvkStep : fanStartVKeyA0 CD ks = fanStartVKeyA0 CD (finRotate (2 * CD.R) ks) :=
        fanStartVKeyA0_of_empty CD ha0 ks hksEmp
      refine ⟨hvk.trans (by rw [hstepK]; exact hvkStep), ?_⟩
      refine (hStepPosEq _ _ hstepK).trans ?_
      rw [← hposEq]
      let js : Fin CD.R := ⟨ks.val / 2, by omega⟩
      have hlen0 : (corridorFanBndsAt CD ks).length = 0 := by rw [hksEmp]; rfl
      unfold corridorFanBndsAt at hlen0
      by_cases hev : ks.val % 2 = 0
      · simp only [hev, ↓reduceIte] at hlen0 ⊢
        have hrotVal : (finRotate (2 * CD.R) ks).val = 2 * js.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt (by have := ks.isLt; omega : ks.val + 1 < 2 * CD.R)]
          change ks.val + 1 = 2 * (ks.val / 2) + 1; omega
        have hNE : (finRotate (2 * CD.R) ks).val % 2 ≠ 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) ks).val / 2, by omega⟩ : Fin CD.R) = js := by
          apply Fin.ext; change (finRotate (2 * CD.R) ks).val / 2 = js.val; rw [hrotVal]; omega
        simp only [hNE, hD, ↓reduceIte]
        change CD.stepStartPos js =
          if ks.val % 2 = 0 then CD.coreStartPos js else CD.stepStartPos js
        rw [ite_eq_left hev]
        rw [stepStartPos_eq_iterate, hlen0, Function.iterate_zero_apply]
      · simp only [hev, ↓reduceIte] at hlen0 ⊢
        have hrotVal : (finRotate (2 * CD.R) ks).val = 2 * (finRotate CD.R js).val := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          have hkEq : ks.val = 2 * js.val + 1 := by change ks.val = 2 * (ks.val / 2) + 1; omega
          by_cases hlast : js.val + 1 = CD.R
          · rw [show ks.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by have := js.isLt; omega : ks.val + 1 < 2 * CD.R),
              Nat.mod_eq_of_lt (by have := js.isLt; omega : js.val + 1 < CD.R)]; omega
        have hE : (finRotate (2 * CD.R) ks).val % 2 = 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) ks).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R js := by
          apply Fin.ext; change (finRotate (2 * CD.R) ks).val / 2 = (finRotate CD.R js).val; rw [hrotVal]; omega
        simp only [hE, hD, ↓reduceIte]
        have hEnd := step_end_eq_next_core CD js
        rw [hlen0, Function.iterate_zero_apply] at hEnd
        change CD.coreStartPos (finRotate CD.R js) =
          if ks.val % 2 = 0 then CD.coreStartPos js else CD.stepStartPos js
        rw [ite_eq_right hev]
        exact hEnd.symm
  obtain ⟨hvkM, hposM⟩ := hChain mMin le_rfl
  let km := (finRotate (2 * CD.R))^[mMin] k
  have hEqAt0 : (corridorFanBndsAt CD km)[0]'hmPos = (corridorFanBndsAt CD k')[t']'ht' := by
    rw [corridorFanBndsAt_startPos CD km 0 hmPos, Function.iterate_zero_apply, hposM, hPos]
  have hUniq : (k', t') = (km, 0) :=
    (exists_unique_fan_of_pos CD ((corridorFanBndsAt CD k')[t']'ht')).unique
      ⟨ht', rfl⟩ ⟨hmPos, hEqAt0⟩
  have hkEq : k' = km := congrArg Prod.fst hUniq
  have htEq : t' = 0 := congrArg Prod.snd hUniq
  subst hkEq; subst htEq
  rw [fanBndVKeyA0_zero_eq_start CD ha0 km hmPos, ← hvkM]

/-- Canonical `a = 0` `VKey` labeling of `Fin D.m`. -/
noncomputable def witnessVkA0
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (v : Fin D.m) : VKey :=
  if v ∈ DeepSites D then
    onlineDeepVKeyOf D env.p env.c.d v
  else if v ∈ ShellSites D then
    if hC : ∃ j : Fin CD.R, CD.core j = v then
      (DPState.ofShellSig (CD.core_sig hC.choose)).svStd
    else if hSt : ∃ j : Fin CD.R, v ∈ (CD.step j).shellSites then
      match CD.step hSt.choose with
      | .directSSO _ => default
      | .singlePocket _ tipSig .. =>
        let t := DPState.ofShellSig tipSig
        if env.p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR t.g else t.svStd
      | .doublePocket _ sT _ gT gM .. =>
        if v = sT then
          if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gT
        else
          if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gM
    else default
  else if hB : ∃ pos : Fin (materializeK4SliceCert env pi1 entries).B0,
      D.boundary.owner (E.blocks pos).startIdx = v then
    let ex := exists_unique_fan_of_pos CD hB.choose
    fanBndVKeyA0 CD ex.choose.1 ex.choose.2
  else default

/-- Exact `EKey` of the `OO` boundary block edge at fan position `(k, t)`. -/
def fanBndEKeyA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (k : Fin (2 * CD.R)) (t : Nat) : EKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  let pos := (corridorFanBndsAt CD k).getD t CD.bnds_start
  let ck := (blockCutKind (E.blocks pos)).toNat
  let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
  let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
  let oa := fanBndVKeyA0 CD k t
  let ob :=
    if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
    else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)
  let cutSep :=
    if k.val % 2 = 0 then env.p.ooCutSep
    else match CD.step j with
      | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
      | _ => env.p.ooCutSep
  newOOEk (mkOO oa ob) ck cutSep ci cj

/-- Helper: `doublePocket` spoke `EKey` for one sub-fan `(g, tagL, tagR, tagIn, tag0...)` -/
def ear2SpokeEk (e2es gT gM kindTag : Nat) (isM : Bool) (g t : Nat) (oV : VKey) : EKey :=
  if isM then
    if g = 0 then
      if e2es == 0 then soKeyStd tSO_ss 0 oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_M0 (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_M0 (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
    else if t = 0 then
      if e2es == 0 then soKeyStd tSO_L g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_ML (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_ML (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
    else if t = g then
      if e2es == 0 then soKeyStd tSO_R g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MR (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MR (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
    else
      if e2es == 0 then soKeyStd tSO_in g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
  else
    if t = 0 then
      if e2es == 0 then soKeyStd tSO_L g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
    else if t = g then
      if e2es == 0 then soKeyStd tSO_R g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx oV)
    else
      if e2es == 0 then soKeyStd tSO_in g oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx oV)

theorem ear2SpokeEk_tag_ne_tOO (e2es gT gM kindTag : Nat) (isM : Bool) (g t : Nat) (oV : VKey) :
    (ear2SpokeEk e2es gT gM kindTag isM g t oV).tag ≠ tOO := by
  have h3 (tgA tgB tgC : Nat) (hA : tgA ≠ tOO) (hB : tgB ≠ tOO) (hC : tgC ≠ tOO) :
      (if (e2es == 0) = true then soKeyStd tgA g oV
       else if (e2es == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tgB (.vtx oV)
       else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tgC (.int gT) (.int gM) (.tag kindTag) (.vtx oV)).tag ≠ tOO := by
    by_cases h0 : (e2es == 0) = true
    · simp only [h0, ↓reduceIte]; exact hA
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (e2es == 1) = true
      · simp only [h1, ↓reduceIte]; exact hB
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact hC
  unfold ear2SpokeEk
  cases isM
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]; exact h3 tSO_L tSO_EAR2_TL tSO_EAR2_TL (by decide) (by decide) (by decide)
    · simp only [h0, ↓reduceIte]
      by_cases h1 : t = g
      · simp only [h1, ↓reduceIte]; exact h3 tSO_R tSO_EAR2_TR tSO_EAR2_TR (by decide) (by decide) (by decide)
      · simp only [h1, ↓reduceIte]; exact h3 tSO_in tSO_EAR2_TIN tSO_EAR2_TIN (by decide) (by decide) (by decide)
  · simp only [↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0; simp only [↓reduceIte]
      exact h3 tSO_ss tSO_EAR2_M0 tSO_EAR2_M0 (by decide) (by decide) (by decide)
    · simp only [hg0, ↓reduceIte]
      by_cases h0 : t = 0
      · simp only [h0, ↓reduceIte]; exact h3 tSO_L tSO_EAR2_ML tSO_EAR2_ML (by decide) (by decide) (by decide)
      · simp only [h0, ↓reduceIte]
        by_cases h1 : t = g
        · simp only [h1, ↓reduceIte]; exact h3 tSO_R tSO_EAR2_MR tSO_EAR2_MR (by decide) (by decide) (by decide)
        · simp only [h1, ↓reduceIte]; exact h3 tSO_in tSO_EAR2_MIN tSO_EAR2_MIN (by decide) (by decide) (by decide)

def ear1SpokeEk (ees gT t : Nat) (oV : VKey) : EKey :=
  let tg := if ees == 1 then
      if t = 0 then tSO_EAR_TL else if t = gT then (if gT == 0 then tSO_EAR_TL else tSO_EAR_TR) else tSO_EAR_IN
    else
      if gT == 0 then tSO_ss else if t = 0 then tSO_L else if t = gT then tSO_R else tSO_in
  if ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tg (.int gT) (.vtx oV) else soKeyStd tg gT oV

theorem ear1SpokeEk_tag_ne_tOO (ees gT t : Nat) (oV : VKey) :
    (ear1SpokeEk ees gT t oV).tag ≠ tOO := by
  unfold ear1SpokeEk; dsimp only
  by_cases h1 : ees == 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    change (if t = 0 then tSO_EAR_TL else if t = gT then (if gT == 0 then tSO_EAR_TL else tSO_EAR_TR) else tSO_EAR_IN) ≠ tOO
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0]; decide
    · rw [ite_eq_right ht0]; by_cases htg : t = gT
      · rw [ite_eq_left htg]; by_cases hg0 : gT == 0
        · rw [ite_eq_left hg0]; decide
        · rw [ite_eq_right hg0]; decide
      · rw [ite_eq_right htg]; decide
  · rw [ite_eq_right h1, ite_eq_right h1]
    change (if gT == 0 then tSO_ss else if t = 0 then tSO_L else if t = gT then tSO_R else tSO_in) ≠ tOO
    by_cases hg0 : gT == 0
    · rw [ite_eq_left hg0]; decide
    · rw [ite_eq_right hg0]; by_cases ht0 : t = 0
      · rw [ite_eq_left ht0]; decide
      · rw [ite_eq_right ht0]; by_cases htg : t = gT
        · rw [ite_eq_left htg]; decide
        · rw [ite_eq_right htg]; decide

/-- Exact `EKey` of a directed `(Shell, Boundary)` spoke `(s, o)` at `a = 0`. -/
noncomputable def witnessSpokeEkA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (s o : Fin D.m) : Option (EKey × Int) :=
  if hC : ∃ j : Fin CD.R, CD.core j = s then
    let j := hC.choose
    let sig := DPState.ofShellSig (CD.core_sig j)
    let ov := fanStartVKeyA0 CD ⟨2 * j.val, by omega⟩
    let ovR := fanStartVKeyA0 CD ⟨2 * j.val + 1, by omega⟩
    if sig.g = 0 then
      if o = D.boundary.owner (E.blocks (CD.coreStartPos j)).startIdx then
        some (soKeyStd tSO_ss 0 ov, 1)
      else none
    else if hB : ∃ t : Nat, t ≤ sig.g ∧
        o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.coreStartPos j))).startIdx then
      let t := hB.choose
      let oV := if t = 0 then ov else if t = sig.g then ovR else o3Std sig.g (t - 1)
      let tg := if t = 0 then tSO_L else if t = sig.g then tSO_R else tSO_in
      some (soKeyStd tg sig.g oV, 1)
    else none
  else if hSt : ∃ j : Fin CD.R, s ∈ (CD.step j).shellSites then
    let j := hSt.choose
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    match CD.step j with
    | .directSSO _ => none
    | .singlePocket tip tipSig .. =>
      if s = tip then
        let gT := tipSig.g; let gbT := min gT 2
        let oL := oSharedStd s1.gbStd gbT; let oR := oSharedStd gbT s2.gbStd
        if hB : ∃ t : Nat, t ≤ gT ∧
            o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
          let t := hB.choose
          let oV := if t = 0 then oL else if t = gT then oR else o3Std gT (t - 1)
          some (ear1SpokeEk env.p.ees gT t oV, 1)
        else none
      else none
    | .doublePocket orient sT sM gT gM .. =>
      let gbT := min gT 2; let gbM := min gM 2; let kt := orientTag orient
      match orient with
      | .left2L =>
        let o1 := oSharedStd s1.gbStd gbT; let o2 := oSharedStd gbT gbM; let o3 := oSharedStd gbM s2.gbStd
        if s = sT then
          if hB : ∃ t : Nat, t ≤ gT ∧
              o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
            let t := hB.choose
            let oV := if t = 0 then o1 else if t = gT then o2 else o3Std gT (t - 1)
            some (ear2SpokeEk env.p.e2es gT gM kt false gT t oV, 1)
          else none
        else if s = sM then
          if hB : ∃ t : Nat, gT ≤ t ∧ t ≤ gT + gM ∧
              o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
            let t := hB.choose - gT
            let oV := if t = 0 then o2 else if t = gM then o3 else o3Std gM (t - 1)
            some (ear2SpokeEk env.p.e2es gT gM kt true gM t oV, 1)
          else none
        else none
      | .right2R =>
        let o1 := oSharedStd s1.gbStd gbM; let o2 := oSharedStd gbM gbT; let o3 := oSharedStd gbT s2.gbStd
        if s = sM then
          if hB : ∃ t : Nat, t ≤ gM ∧
              o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
            let t := hB.choose
            let oV := if t = 0 then o1 else if t = gM then o2 else o3Std gM (t - 1)
            some (ear2SpokeEk env.p.e2es gT gM kt true gM t oV, 1)
          else none
        else if s = sT then
          if hB : ∃ t : Nat, gM ≤ t ∧ t ≤ gM + gT ∧
              o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
            let t := hB.choose - gM
            let oV := if t = 0 then o2 else if t = gT then o3 else o3Std gT (t - 1)
            some (ear2SpokeEk env.p.e2es gT gM kt false gT t oV, 1)
          else none
        else none
  else none

/-- Predicate classifying the forward-oriented `(Shell, Shell)` edges belonging to step `j`. -/
def isForwardSSEdge {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R)
    (a b : Fin D.m) : Prop :=
  let c1 := CD.core j
  let c2 := CD.core (finRotate CD.R j)
  match CD.step j with
  | .directSSO _ => a = c1 ∧ b = c2
  | .singlePocket tip .. =>
      (a = c1 ∧ b = c2) ∨ (a = c1 ∧ b = tip) ∨ (a = tip ∧ b = c2)
  | .doublePocket orient sT sM .. =>
      match orient with
      | .left2L =>
          (a = c1 ∧ b = c2) ∨ (a = c1 ∧ b = sM) ∨ (a = c1 ∧ b = sT) ∨
          (a = sT ∧ b = sM) ∨ (a = sM ∧ b = c2)
      | .right2R =>
          (a = c1 ∧ b = c2) ∨ (a = c1 ∧ b = sM) ∨ (a = sM ∧ b = sT) ∨
          (a = sT ∧ b = c2) ∨ (a = sM ∧ b = c2)

/-- Exact forward `(Shell, Shell)` `EKey` for step `j` at `a = 0`. -/
noncomputable def stepSSEkA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (a b : Fin D.m) : Option (EKey × Int) :=
  let c1 := CD.core j
  let c2 := CD.core (finRotate CD.R j)
  let s1 := DPState.ofShellSig (CD.core_sig j)
  let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
  let xb1b := min s1.xb 1; let xb2b := min s2.xb 1
  match CD.step j with
  | .directSSO _ => if a = c1 ∧ b = c2 then some (ssKeyStd s1 s2, 1) else none
  | .singlePocket tip tipSig .. =>
    let sT : DPState := ⟨false, 0, tipSig.g, 0, 0⟩
    let ekSS := if env.p.ees == 1 then
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR_ROOT (.int tipSig.g) (.int xb1b) (.int xb2b)
      else ssKeyStd s1 s2
    let ekL := if env.p.ees == 1 then
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_L (.int tipSig.g) (.int xb1b)
      else ssKeyStd s1 sT
    let ekR := if env.p.ees == 1 then
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_R (.int tipSig.g) (.int xb2b)
      else ssKeyStd sT s2
    if a = c1 ∧ b = c2 then some (ekSS, 1)
    else if a = c1 ∧ b = tip then some (ekL, 1)
    else if a = tip ∧ b = c2 then some (ekR, 1)
    else none
  | .doublePocket orient sT sM gT gM .. =>
    let sTd : DPState := ⟨false, 0, gT, 0, 0⟩
    let sMd : DPState := ⟨false, 0, gM, 0, 0⟩
    let kt := orientTag orient
    let ekRoot :=
      if env.p.e2es == 0 then ssKeyStd s1 s2
      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_ROOT
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE5 tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kt) (.int xb1b) (.int xb2b)
    let ekMid :=
      if env.p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag kt)
      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_MID
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag kt)
    match orient with
    | .left2L =>
      let ek1T :=
        if env.p.e2es == 0 then ssKeyStd s1 sTd
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int xb1b)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag kt) (.int xb1b)
      let ekTM :=
        if env.p.e2es == 0 then ssKeyStd sTd sMd
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag kt)
      let ekM2 :=
        if env.p.e2es == 0 then ssKeyStd sMd s2
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int xb2b)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag kt) (.int xb2b)
      if a = c1 ∧ b = c2 then some (ekRoot, 1)
      else if a = c1 ∧ b = sM then some (ekMid, 1)
      else if a = c1 ∧ b = sT then some (ek1T, 1)
      else if a = sT ∧ b = sM then some (ekTM, 1)
      else if a = sM ∧ b = c2 then some (ekM2, 1)
      else none
    | .right2R =>
      let ek1M :=
        if env.p.e2es == 0 then ssKeyStd s1 sMd
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int xb1b)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag kt) (.int xb1b)
      let ekMT :=
        if env.p.e2es == 0 then ssKeyStd sMd sTd
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag kt)
      let ekT2 :=
        if env.p.e2es == 0 then ssKeyStd sTd s2
        else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int xb2b)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag kt) (.int xb2b)
      if a = c1 ∧ b = c2 then some (ekRoot, 1)
      else if a = c1 ∧ b = sM then some (ek1M, 1)
      else if a = sM ∧ b = sT then some (ekMT, 1)
      else if a = sT ∧ b = c2 then some (ekT2, 1)
      else if a = sM ∧ b = c2 then some (ekMid, 1)
      else none

/-- Exact `EKey` of a directed `(Shell, Shell)` edge `(a, b)` at `a = 0`. -/
noncomputable def witnessSSEkA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (a b : Fin D.m) : Option (EKey × Int) :=
  if hSt : ∃ j : Fin CD.R, isForwardSSEdge CD j a b then
    stepSSEkA0 env CD hSt.choose a b
  else none

/-- Exact `EKey` of a directed `(Shell, Deep)` edge `(s, d)` at `a = 0`. -/
noncomputable def witnessSDEkA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (s d : Fin D.m) : Option (EKey × Int) :=
  if hC : ∃ j : Fin CD.R, CD.core j = s then
    let j := hC.choose
    if hV : ∃ r : Nat, ∃ hr : r < (CD.ddsVerts j).length, (CD.ddsVerts j)[r]'hr = d then
      let r := hV.choose
      let L := (CD.ddsChain j).length
      let tg := if L = 0 then tSD_0 else if r = 0 then tSD_L else if r = L then tSD_R else tSD_M
      some (sdKeyStd tg (onlineDeepVKeyOf D env.p env.c.d d), 1)
    else none
  else none

/-- Raw collision-free directed edge-key table for `a = 0` (`antisymmEkOf rawEkA0`). -/
noncomputable def rawEkA0 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (e : Fin D.m × Fin D.m) : Option (EKey × Int) :=
  if e.1 ∈ BoundarySites D ∧ e.2 ∈ BoundarySites D then
    if hB : ∃ pos : Fin cert.B0,
        D.boundary.owner (E.blocks pos).startIdx = e.1 ∧
        D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx = e.2 then
      let ex := exists_unique_fan_of_pos CD hB.choose
      some (fanBndEKeyA0 env CD ex.choose.1 ex.choose.2, 1)
    else none
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ BoundarySites D then
    witnessSpokeEkA0 env CD e.1 e.2
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D then
    witnessSSEkA0 env CD e.1 e.2
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ DeepSites D then
    witnessSDEkA0 env CD e.1 e.2
  else none

private theorem isForwardSSEdge_mem {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) {j : Fin CD.R} {a b : Fin D.m}
    (h : isForwardSSEdge CD j a b) :
    (a = CD.core j ∨ a ∈ (CD.step j).shellSites) ∧
    (b = CD.core (finRotate CD.R j) ∨ b ∈ (CD.step j).shellSites) := by
  unfold isForwardSSEdge at h
  cases hst : CD.step j with
  | directSSO _ => rw [hst] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩
  | singlePocket tip _ _ _ _ _ _ _ =>
    rw [hst] at h; simp only [K4CorridorStep.shellSites, List.mem_singleton]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | doublePocket orient sT sM _ _ _ _ _ _ _ _ _ _ =>
    rw [hst] at h; cases orient <;> simp only [K4CorridorStep.shellSites, List.mem_cons]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem isForwardSSEdge_unique {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) {j1 j2 : Fin CD.R} {a b : Fin D.m}
    (h1 : isForwardSSEdge CD j1 a b) (h2 : isForwardSSEdge CD j2 a b) : j1 = j2 := by
  obtain ⟨hcInj, hsUniq, hcsDisj, _⟩ := shell_step_unique CD
  obtain ⟨h1a, _⟩ := isForwardSSEdge_mem CD h1
  obtain ⟨h2a, _⟩ := isForwardSSEdge_mem CD h2
  rcases h1a with ha1 | ha1 <;> rcases h2a with ha2 | ha2
  · exact hcInj (ha1.symm.trans ha2)
  · exact (hcsDisj j1 j2 (ha1 ▸ ha2)).elim
  · exact (hcsDisj j2 j1 (ha2 ▸ ha1)).elim
  · exact hsUniq j1 j2 a ha1 ha2

private theorem isForwardSSEdge_noOpp {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) {j1 j2 : Fin CD.R} {a b : Fin D.m}
    (h1 : isForwardSSEdge CD j1 a b) (h2 : isForwardSSEdge CD j2 b a) : False := by
  obtain ⟨hcInj, hsUniq, hcsDisj, hsNd⟩ := shell_step_unique CD
  obtain ⟨h1a, h1b⟩ := isForwardSSEdge_mem CD h1
  obtain ⟨h2b, h2a⟩ := isForwardSSEdge_mem CD h2
  have hSame : j1 = j2 → False := fun hj => by
    subst hj
    have hne : CD.core j1 ≠ CD.core (finRotate CD.R j1) := fun h =>
      finRotate_ne_self (by omega) j1 (hcInj h).symm
    let rk : Fin D.m → Nat :=
      match CD.step j1 with
      | .directSSO _ => fun v => if v = CD.core j1 then 0 else 3
      | .singlePocket tip .. => fun v => if v = CD.core j1 then 0 else if v = tip then 1 else 3
      | .doublePocket orient sT sM .. =>
        match orient with
        | .left2L => fun v => if v = CD.core j1 then 0 else if v = sT then 1 else if v = sM then 2 else 3
        | .right2R => fun v => if v = CD.core j1 then 0 else if v = sM then 1 else if v = sT then 2 else 3
    have hLt : ∀ {x y : Fin D.m}, isForwardSSEdge CD j1 x y → rk x < rk y := by
      intro x y h
      unfold isForwardSSEdge at h; dsimp only [rk]
      cases hst : CD.step j1 with
      | directSSO _ => rw [hst] at h; rcases h with ⟨rfl, rfl⟩; simp only [↓reduceIte, hne.symm]; decide
      | singlePocket tip _ _ _ _ _ _ _ =>
        have hnt : tip ≠ CD.core j1 := fun hc => hcsDisj j1 j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        have hnt2 : tip ≠ CD.core (finRotate CD.R j1) := fun hc => hcsDisj _ j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        rw [hst] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [↓reduceIte, hne.symm, hnt, hnt2.symm] <;> decide
      | doublePocket orient sT sM _ _ _ _ _ _ _ _ _ _ =>
        have hTM : sT ≠ sM := by
          have := hsNd j1; rw [hst] at this
          unfold K4CorridorStep.shellSites at this
          rw [List.nodup_cons, List.mem_singleton] at this; exact this.1
        have hT1 : sT ≠ CD.core j1 := fun hc => hcsDisj j1 j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        have hM1 : sM ≠ CD.core j1 := fun hc => hcsDisj j1 j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        have hT2 : sT ≠ CD.core (finRotate CD.R j1) := fun hc => hcsDisj _ j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        have hM2 : sM ≠ CD.core (finRotate CD.R j1) := fun hc => hcsDisj _ j1 (by rw [← hc]; simp [hst, K4CorridorStep.shellSites])
        rw [hst] at h; cases orient
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [↓reduceIte, hne.symm, hTM.symm, hT1, hM1, hT2.symm, hM2.symm] <;> decide
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [↓reduceIte, hne.symm, hTM, hT1, hM1, hT2.symm, hM2.symm] <;> decide
    exact Nat.lt_asymm (hLt h1) (hLt h2)
  rcases h1a with rfl | ha1
  · rcases h2a with ha2 | ha2
    · have hjA : j1 = finRotate CD.R j2 := hcInj ha2
      rcases h1b with rfl | hb1
      · rcases h2b with hb2 | hb2
        · have hjB : finRotate CD.R j1 = j2 := hcInj hb2
          rw [← hjB] at hjA; exact finRotate_finRotate_ne (by omega) j1 hjA.symm
        · exact hcsDisj (finRotate CD.R j1) j2 hb2
      · rcases h2b with hb2 | hb2
        · exact hcsDisj j2 j1 (hb2 ▸ hb1)
        · exact hSame (hsUniq j1 j2 _ hb1 hb2)
    · exact hcsDisj j1 j2 ha2
  · rcases h2a with ha2 | ha2
    · exact hcsDisj (finRotate CD.R j2) j1 (ha2 ▸ ha1)
    · exact hSame (hsUniq j1 j2 _ ha1 ha2)

theorem rawEkA0_noOpp {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0) :
    ∀ e : Fin D.m × Fin D.m, rawEkA0 env CD e ≠ none → rawEkA0 env CD e.swap = none := by
  intro ⟨a, b⟩ hne
  have hDisjBS := disjoint_boundary_shell D
  have hDisjBD := disjoint_boundary_deep D
  have hDisjSD := disjoint_shell_deep D
  unfold rawEkA0 at hne ⊢; dsimp only [Prod.swap]
  by_cases h1 : a ∈ BoundarySites D ∧ b ∈ BoundarySites D
  · rw [ite_eq_left h1] at hne
    rw [ite_eq_left ⟨h1.2, h1.1⟩]
    by_cases hB1 : ∃ pos : Fin cert.B0,
        D.boundary.owner (E.blocks pos).startIdx = a ∧
        D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx = b
    · obtain ⟨pos1, hp1a, hp1b⟩ := hB1
      rw [dite_eq_right]; rintro ⟨pos2, hp2b, hp2a⟩
      have hInj := bndOwner_inj E
      have hEq1 : pos2 = finRotate cert.B0 pos1 := hInj (hp2b.trans hp1b.symm)
      have hEq2 : finRotate cert.B0 pos2 = pos1 := hInj (hp2a.trans hp1a.symm)
      rw [hEq1] at hEq2; exact finRotate_finRotate_ne hB0 pos1 hEq2
    · rw [dite_eq_right hB1] at hne; exact (hne rfl).elim
  · rw [ite_eq_right h1] at hne
    by_cases h2 : a ∈ ShellSites D ∧ b ∈ BoundarySites D
    · have hbNS : b ∉ ShellSites D := Finset.disjoint_left.mp hDisjBS h2.2
      have haNB : a ∉ BoundarySites D := Finset.disjoint_left.mp hDisjBS.symm h2.1
      simp [hbNS, haNB]
    · rw [ite_eq_right h2] at hne
      by_cases h3 : a ∈ ShellSites D ∧ b ∈ ShellSites D
      · have hbNB : b ∉ BoundarySites D := Finset.disjoint_left.mp hDisjBS.symm h3.2
        have haNB : a ∉ BoundarySites D := Finset.disjoint_left.mp hDisjBS.symm h3.1
        have haND : a ∉ DeepSites D := Finset.disjoint_left.mp hDisjSD h3.1
        rw [ite_eq_right (fun h => hbNB h.1), ite_eq_right (fun h => haNB h.2),
          ite_eq_left ⟨h3.2, h3.1⟩]
        rw [ite_eq_left h3] at hne
        unfold witnessSSEkA0 at hne ⊢
        by_cases hEx1 : ∃ j : Fin CD.R, isForwardSSEdge CD j a b
        · rw [dite_eq_right]
          rintro ⟨j2, hj2⟩; obtain ⟨j1, hj1⟩ := hEx1
          exact isForwardSSEdge_noOpp CD hR4 hj1 hj2
        · rw [dite_eq_right hEx1] at hne; exact (hne rfl).elim
      · rw [ite_eq_right h3] at hne
        by_cases h4 : a ∈ ShellSites D ∧ b ∈ DeepSites D
        · have hbNB : b ∉ BoundarySites D := Finset.disjoint_left.mp hDisjBD.symm h4.2
          have hbNS : b ∉ ShellSites D := Finset.disjoint_left.mp hDisjSD.symm h4.2
          have haND : a ∉ DeepSites D := Finset.disjoint_left.mp hDisjSD h4.1
          simp [hbNB, hbNS, haND]
        · rw [ite_eq_right h4] at hne; exact (hne rfl).elim

/-! ### 3B. Modular Key-Matching Lemmas for `k4OnlineKeyLabeling_a0` -/

private theorem ek_rev_of_pos {n : Nat} {raw : Fin n × Fin n → Option (EKey × Int)}
    (hNoOpp : ∀ e, raw e ≠ none → raw e.swap = none)
    {a b : Fin n} {ekV : EKey} (h : antisymmEkOf raw (a, b) = some (ekV, 1)) :
    antisymmEkOf raw (b, a) = some (ekV, -1) := by
  have hs := antisymmEkOf_symm raw hNoOpp (a, b)
  change antisymmEkOf raw (b, a) = _ at hs
  rw [hs, h]; rfl

private theorem directed_edge_verts_of_triple {D : RadialStrictVoronoiCover 30 radius}
    {f : D.Face} {a b c : Fin D.m}
    (hDir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    a ∈ f.val ∧ b ∈ f.val ∧ c ∈ f.val := by
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f (a := a) (b := b) (by rw [hDir]; simp)
  obtain ⟨_, _, _, hc, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f (a := b) (b := c) (by rw [hDir]; simp)
  exact ⟨ha, hb, hc⟩

private theorem tSO_tag_ne_tOO_std (tg g : Nat) (oV : VKey) (h : tg ≠ tOO) :
    (soKeyStd tg g oV).tag ≠ tOO := h

private theorem mkOO_tag : ∀ (oa ob : VKey), (mkOO oa ob).tag = tOO := fun _ _ => rfl

private theorem a0_fanFace_match {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} {env : SliceEnv}
    (CD : K4CorridorDecomp D cert E) (hB0 : 3 ≤ cert.B0)
    (vk : Fin D.m → VKey) (ek : Fin D.m × Fin D.m → Option (EKey × Int))
    (hEkSym : ∀ e, ek e.swap = (ek e).map fun p => (p.1, -p.2))
    (hEkOO : ∀ (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length),
      let pos := (corridorFanBndsAt CD k)[t]'ht
      ek (D.boundary.owner (E.blocks pos).startIdx,
          D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx) =
        some (fanBndEKeyA0 env CD k t, 1))
    (hFanBndEq : ∀ (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length),
      let pos := (corridorFanBndsAt CD k)[t]'ht
      let ck := (blockCutKind (E.blocks pos)).toNat
      let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
      let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
      let cutSep := if k.val % 2 = 0 then env.p.ooCutSep else
        match CD.step ⟨k.val / 2, by omega⟩ with
        | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
        | _ => env.p.ooCutSep
      fanBndEKeyA0 env CD k t =
        newOOEk (mkOO (vk (D.boundary.owner (E.blocks pos).startIdx))
          (vk (D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx))) ck cutSep ci cj)
    (k : Fin (2 * CD.R)) (off t : Nat) (ht : t < (corridorFanBndsAt CD k).length)
    (f : D.Face) (apex : Fin D.m) (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) (fs : Array FKey) (bs : Array BBase)
    (pat : CutPat) (cutSep : Nat)
    (hcutEq : cutSep = (if k.val % 2 = 0 then env.p.ooCutSep else
        match CD.step ⟨k.val / 2, by omega⟩ with
        | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
        | _ => env.p.ooCutSep))
    (hDir : let pos := (corridorFanBndsAt CD k)[t]'ht
            let u := D.boundary.owner (E.blocks pos).startIdx
            let v := D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx
            directedEdges (positiveTriangle f) = {(u, v), (v, apex), (apex, u)})
    (hApexNe : let pos := (corridorFanBndsAt CD k)[t]'ht
               apex ≠ D.boundary.owner (E.blocks pos).startIdx ∧
               apex ≠ D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx)
    (hVkApex : vk apex = sv)
    (hIdxFs : off + t < fs.size) (hIdxBs : t < bs.size)
    (hFsEq : let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
             let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
             let eka := if t = 0 then ekL else inFn oa
             let ekb := if t + 1 = sig.g then ekR else inFn ob
             fs[off + t]'hIdxFs =
               canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩)
    (hBsEq : let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
             let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
             bs.getD t default = ⟨oa, ob, mkOO oa ob, false, 0⟩)
    (hVkU : vk (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[t]'ht)).startIdx) =
      (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)))
    (hVkV : vk (D.boundary.owner (E.blocks (finRotate cert.B0 ((corridorFanBndsAt CD k)[t]'ht))).startIdx) =
      (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t))
    (hEkU : ek (apex, D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[t]'ht)).startIdx) =
      some (if t = 0 then ekL else inFn (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)), 1))
    (hEkV : ek (apex, D.boundary.owner (E.blocks (finRotate cert.B0 ((corridorFanBndsAt CD k)[t]'ht))).startIdx) =
      some (if t + 1 = sig.g then ekR else inFn (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t), 1))
    (hTagU : (if t = 0 then ekL else inFn (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1))).tag ≠ tOO)
    (hTagV : (if t + 1 = sig.g then ekR else inFn (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t)).tag ≠ tOO)
    (hPatEq : let pos := (corridorFanBndsAt CD k)[t]'ht
              let ck := (blockCutKind (E.blocks pos)).toNat
              let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
              let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
              pat.specs.getD t (0, 0, 0) = (ck, ci, cj)) :
    let fk := (applyFanCutPat cutSep off fs bs pat).1[off + t]'(by
      rw [(applyFanCutPat_len cutSep off fs bs pat).1]; exact hIdxFs)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  let pos := (corridorFanBndsAt CD k)[t]'ht
  let u := D.boundary.owner (E.blocks pos).startIdx
  let v := D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx
  have huv : u ≠ v := fun h => finRotate_ne_self (by omega) pos (bndOwner_inj E h).symm
  have hDir' : directedEdges (positiveTriangle f) = {(apex, u), (u, v), (v, apex)} := by
    rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨hMemA, hMemU, hMemV⟩ := directed_edge_verts_of_triple hDir'
  let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
  let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
  let eka := if t = 0 then ekL else inFn oa
  let ekb := if t + 1 = sig.g then ekR else inFn ob
  let oldEk := mkOO oa ob
  let ck := (blockCutKind (E.blocks pos)).toNat
  let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
  let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
  let nek := newOOEk oldEk ck cutSep ci cj
  have hNekEq : nek = fanBndEKeyA0 env CD k t := by
    rw [hFanBndEq k t ht, ← hcutEq]
    dsimp only [nek, oldEk, pos, ck, ci, cj, oa, ob]
    rw [hVkU, hVkV]
  have hEkUV : ek (u, v) = some (nek, 1) := by rw [hNekEq]; exact hEkOO k t ht
  have hEkVU : ek (v, apex) = some (ekb, -1) := by
    have h := hEkSym (apex, v); change ek (v, apex) = _ at h; rw [h, hEkV]; rfl
  have hGet := ((applyFanCutPat_getElem cutSep off fs bs pat).2 t hIdxBs).2 hIdxFs
  have hAux : ∀ (oa' ob' : VKey) (eka' ekb' : EKey) (ck' : Nat) (ci' cj' : Int)
      (hFs' : fs[off + t]'hIdxFs =
        canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
      (hBs' : bs.getD t default = ⟨oa', ob', mkOO oa' ob', false, 0⟩)
      (hPat' : pat.specs.getD t (0, 0, 0) = (ck', ci', cj'))
      (hVkU' : vk u = oa') (hVkV' : vk v = ob')
      (hEkUV' : ek (u, v) = some (newOOEk (mkOO oa' ob') ck' cutSep ci' cj', 1))
      (hEkVU' : ek (v, apex) = some (ekb', -1))
      (hEkU' : ek (apex, u) = some (eka', 1))
      (hTagU' : eka'.tag ≠ tOO) (hTagV' : ekb'.tag ≠ tOO),
      let fk := (applyFanCutPat cutSep off fs bs pat).1[off + t]'(by
        rw [(applyFanCutPat_len cutSep off fs bs pat).1]; exact hIdxFs)
      ∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
        vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
        cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
        cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
        cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
    intro oa' ob' eka' ekb' ck' ci' cj' hFs' hBs' hPat' hVkU' hVkV' hEkUV' hEkVU' hEkU' hTagU' hTagV'
    dsimp only
    rw [hGet]
    simp only [hBs', hFs']
    have hStepEq : ∀ (fk' : FKey),
        fk' = (if cutSep == 0 then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if newOOEk (mkOO oa' ob') ck' cutSep ci' cj' != mkOO oa' ob' then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) →
        ∃ (v0 v1 v2 : Fin D.m),
          v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
          vk v0 = fk'.c0.v ∧ vk v1 = fk'.c1.v ∧ vk v2 = fk'.c2.v ∧
          cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk'.c0 ∧
          cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk'.c1 ∧
          cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk'.c2 := by
      intro fk' hfk'; rw [hfk']
      split
      · rename_i h0
        have hNekOld : newOOEk (mkOO oa' ob') ck' cutSep ci' cj' = mkOO oa' ob' := by
          simp [newOOEk, h0]
        exact face_keys_match_of_canonFKey vk ek f apex u v hApexNe.1 huv hApexNe.2
          hMemA hMemU hMemV hDir' tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
          hVkApex hVkU' hVkV' (by change ek (u, v) = _; rw [← hNekOld]; exact hEkUV') hEkVU' hEkU'
      · split
        · have hN1 : eka' ≠ mkOO oa' ob' := fun h => hTagU' (by rw [h]; rfl)
          have hN2 : ekb' ≠ mkOO oa' ob' := fun h => hTagV' (by rw [h]; rfl)
          have hB1 : ((some ekb' : Option EKey) == some (mkOO oa' ob')) = false :=
            beq_false_of_ne (fun h => hN2 (Option.some.inj h))
          have hB2 : ((some eka' : Option EKey) == some (mkOO oa' ob')) = false :=
            beq_false_of_ne (fun h => hN1 (Option.some.inj h))
          exact face_keys_match_of_renameOOInSOO vk ek f apex u v hApexNe.1 huv hApexNe.2
            hMemA hMemU hMemV hDir' (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
            ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
            hVkApex hVkU' hVkV'
            (by change cornerEdgeMatches ek (u, v) (if (some (mkOO oa' ob') == some (mkOO oa' ob')) = true then _ else _)
                rw [beq_self_eq_true]; exact hEkUV')
            (by change cornerEdgeMatches ek (v, apex) (if (some ekb' == some (mkOO oa' ob')) = true then _ else _)
                rw [hB1]; exact hEkVU')
            (by change cornerEdgeMatches ek (apex, u) (if (some eka' == some (mkOO oa' ob')) = true then _ else _)
                rw [hB2]; exact hEkU')
        · rename_i _ hne
          have hEqOld : newOOEk (mkOO oa' ob') ck' cutSep ci' cj' = mkOO oa' ob' :=
            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
          exact face_keys_match_of_canonFKey vk ek f apex u v hApexNe.1 huv hApexNe.2
            hMemA hMemU hMemV hDir' tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
            hVkApex hVkU' hVkV' (by change ek (u, v) = _; rw [← hEqOld]; exact hEkUV') hEkVU' hEkU'
    have hPatEq' : pat.specs.getD t (0, 0, 0) = (ck', ci', cj') := hPat'
    have hGoalEq :
        (if (cutSep == 0) = true then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if ((let (ck, ci, cj) := pat.specs.getD t (0, 0, 0); newOOEk (mkOO oa' ob') ck cutSep ci cj) != mkOO oa' ob') = true then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (let (ck, ci, cj) := pat.specs.getD t (0, 0, 0); newOOEk (mkOO oa' ob') ck cutSep ci cj)
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) =
        (if cutSep == 0 then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if newOOEk (mkOO oa' ob') ck' cutSep ci' cj' != mkOO oa' ob' then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) := by
      rw [hPatEq']
    exact hStepEq _ hGoalEq
  exact hAux oa ob eka ekb ck ci cj hFsEq hBsEq hPatEq hVkU hVkV hEkUV hEkVU hEkU hTagU hTagV

private theorem a0_fanFace_match_off {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} {env : SliceEnv}
    (CD : K4CorridorDecomp D cert E) (hB0 : 3 ≤ cert.B0)
    (vk : Fin D.m → VKey) (ek : Fin D.m × Fin D.m → Option (EKey × Int))
    (hEkSym : ∀ e, ek e.swap = (ek e).map fun p => (p.1, -p.2))
    (hEkOO : ∀ (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length),
      let pos := (corridorFanBndsAt CD k)[t]'ht
      ek (D.boundary.owner (E.blocks pos).startIdx,
          D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx) =
        some (fanBndEKeyA0 env CD k t, 1))
    (hFanBndEq : ∀ (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length),
      let pos := (corridorFanBndsAt CD k)[t]'ht
      let ck := (blockCutKind (E.blocks pos)).toNat
      let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
      let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
      let cutSep := if k.val % 2 = 0 then env.p.ooCutSep else
        match CD.step ⟨k.val / 2, by omega⟩ with
        | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
        | _ => env.p.ooCutSep
      fanBndEKeyA0 env CD k t =
        newOOEk (mkOO (vk (D.boundary.owner (E.blocks pos).startIdx))
          (vk (D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx))) ck cutSep ci cj)
    (k : Fin (2 * CD.R)) (bOff off t : Nat) (ht : bOff + t < (corridorFanBndsAt CD k).length)
    (f : D.Face) (apex : Fin D.m) (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) (fs : Array FKey) (bs : Array BBase)
    (pat : CutPat) (cutSep : Nat)
    (hcutEq : cutSep = (if k.val % 2 = 0 then env.p.ooCutSep else
        match CD.step ⟨k.val / 2, by omega⟩ with
        | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
        | _ => env.p.ooCutSep))
    (hDir : let pos := (corridorFanBndsAt CD k)[bOff + t]'ht
            let u := D.boundary.owner (E.blocks pos).startIdx
            let v := D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx
            directedEdges (positiveTriangle f) = {(u, v), (v, apex), (apex, u)})
    (hApexNe : let pos := (corridorFanBndsAt CD k)[bOff + t]'ht
               apex ≠ D.boundary.owner (E.blocks pos).startIdx ∧
               apex ≠ D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx)
    (hVkApex : vk apex = sv)
    (hIdxFs : off + t < fs.size) (hIdxBs : t < bs.size)
    (hFsEq : let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
             let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
             let eka := if t = 0 then ekL else inFn oa
             let ekb := if t + 1 = sig.g then ekR else inFn ob
             fs[off + t]'hIdxFs =
               canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩)
    (hBsEq : let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
             let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
             bs.getD t default = ⟨oa, ob, mkOO oa ob, false, 0⟩)
    (hVkU : vk (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[bOff + t]'ht)).startIdx) =
      (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)))
    (hVkV : vk (D.boundary.owner (E.blocks (finRotate cert.B0 ((corridorFanBndsAt CD k)[bOff + t]'ht))).startIdx) =
      (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t))
    (hEkU : ek (apex, D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[bOff + t]'ht)).startIdx) =
      some (if t = 0 then ekL else inFn (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)), 1))
    (hEkV : ek (apex, D.boundary.owner (E.blocks (finRotate cert.B0 ((corridorFanBndsAt CD k)[bOff + t]'ht))).startIdx) =
      some (if t + 1 = sig.g then ekR else inFn (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t), 1))
    (hTagU : (if t = 0 then ekL else inFn (if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1))).tag ≠ tOO)
    (hTagV : (if t + 1 = sig.g then ekR else inFn (if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t)).tag ≠ tOO)
    (hPatEq : let pos := (corridorFanBndsAt CD k)[bOff + t]'ht
              let ck := (blockCutKind (E.blocks pos)).toNat
              let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
              let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
              pat.specs.getD t (0, 0, 0) = (ck, ci, cj)) :
    let fk := (applyFanCutPat cutSep off fs bs pat).1[off + t]'(by
      rw [(applyFanCutPat_len cutSep off fs bs pat).1]; exact hIdxFs)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  let pos := (corridorFanBndsAt CD k)[bOff + t]'ht
  let u := D.boundary.owner (E.blocks pos).startIdx
  let v := D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx
  have huv : u ≠ v := fun h => finRotate_ne_self (by omega) pos (bndOwner_inj E h).symm
  have hDir' : directedEdges (positiveTriangle f) = {(apex, u), (u, v), (v, apex)} := by
    rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨hMemA, hMemU, hMemV⟩ := directed_edge_verts_of_triple hDir'
  let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
  let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
  let eka := if t = 0 then ekL else inFn oa
  let ekb := if t + 1 = sig.g then ekR else inFn ob
  let oldEk := mkOO oa ob
  let ck := (blockCutKind (E.blocks pos)).toNat
  let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate cert.B0).symm pos) then 1 else 0)
  let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate cert.B0 pos) then 1 else 0)
  let nek := newOOEk oldEk ck cutSep ci cj
  have hNekEq : nek = fanBndEKeyA0 env CD k (bOff + t) := by
    rw [hFanBndEq k (bOff + t) ht, ← hcutEq]
    dsimp only [nek, oldEk, pos, ck, ci, cj, oa, ob]
    rw [hVkU, hVkV]
  have hEkUV : ek (u, v) = some (nek, 1) := by rw [hNekEq]; exact hEkOO k (bOff + t) ht
  have hEkVU : ek (v, apex) = some (ekb, -1) := by
    have h := hEkSym (apex, v); change ek (v, apex) = _ at h; rw [h, hEkV]; rfl
  have hGet := ((applyFanCutPat_getElem cutSep off fs bs pat).2 t hIdxBs).2 hIdxFs
  have hAux : ∀ (oa' ob' : VKey) (eka' ekb' : EKey) (ck' : Nat) (ci' cj' : Int)
      (hFs' : fs[off + t]'hIdxFs =
        canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
      (hBs' : bs.getD t default = ⟨oa', ob', mkOO oa' ob', false, 0⟩)
      (hPat' : pat.specs.getD t (0, 0, 0) = (ck', ci', cj'))
      (hVkU' : vk u = oa') (hVkV' : vk v = ob')
      (hEkUV' : ek (u, v) = some (newOOEk (mkOO oa' ob') ck' cutSep ci' cj', 1))
      (hEkVU' : ek (v, apex) = some (ekb', -1))
      (hEkU' : ek (apex, u) = some (eka', 1))
      (hTagU' : eka'.tag ≠ tOO) (hTagV' : ekb'.tag ≠ tOO),
      let fk := (applyFanCutPat cutSep off fs bs pat).1[off + t]'(by
        rw [(applyFanCutPat_len cutSep off fs bs pat).1]; exact hIdxFs)
      ∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
        vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
        cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
        cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
        cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
    intro oa' ob' eka' ekb' ck' ci' cj' hFs' hBs' hPat' hVkU' hVkV' hEkUV' hEkVU' hEkU' hTagU' hTagV'
    dsimp only
    rw [hGet]
    simp only [hBs', hFs']
    have hStepEq : ∀ (fk' : FKey),
        fk' = (if cutSep == 0 then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if newOOEk (mkOO oa' ob') ck' cutSep ci' cj' != mkOO oa' ob' then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) →
        ∃ (v0 v1 v2 : Fin D.m),
          v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
          vk v0 = fk'.c0.v ∧ vk v1 = fk'.c1.v ∧ vk v2 = fk'.c2.v ∧
          cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk'.c0 ∧
          cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk'.c1 ∧
          cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk'.c2 := by
      intro fk' hfk'; rw [hfk']
      split
      · rename_i h0
        have hNekOld : newOOEk (mkOO oa' ob') ck' cutSep ci' cj' = mkOO oa' ob' := by simp [newOOEk, h0]
        exact face_keys_match_of_canonFKey vk ek f apex u v hApexNe.1 huv hApexNe.2
          hMemA hMemU hMemV hDir' tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
          hVkApex hVkU' hVkV' (by change ek (u, v) = _; rw [← hNekOld]; exact hEkUV') hEkVU' hEkU'
      · split
        · have hN1 : eka' ≠ mkOO oa' ob' := fun h => hTagU' (by rw [h]; rfl)
          have hN2 : ekb' ≠ mkOO oa' ob' := fun h => hTagV' (by rw [h]; rfl)
          have hB1 : ((some ekb' : Option EKey) == some (mkOO oa' ob')) = false :=
            beq_false_of_ne (fun h => hN2 (Option.some.inj h))
          have hB2 : ((some eka' : Option EKey) == some (mkOO oa' ob')) = false :=
            beq_false_of_ne (fun h => hN1 (Option.some.inj h))
          exact face_keys_match_of_renameOOInSOO vk ek f apex u v hApexNe.1 huv hApexNe.2
            hMemA hMemU hMemV hDir' (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
            ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
            hVkApex hVkU' hVkV'
            (by change cornerEdgeMatches ek (u, v) (if (some (mkOO oa' ob') == some (mkOO oa' ob')) = true then _ else _)
                rw [beq_self_eq_true]; exact hEkUV')
            (by change cornerEdgeMatches ek (v, apex) (if (some ekb' == some (mkOO oa' ob')) = true then _ else _)
                rw [hB1]; exact hEkVU')
            (by change cornerEdgeMatches ek (apex, u) (if (some eka' == some (mkOO oa' ob')) = true then _ else _)
                rw [hB2]; exact hEkU')
        · rename_i _ hne
          have hEqOld : newOOEk (mkOO oa' ob') ck' cutSep ci' cj' = mkOO oa' ob' :=
            bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
          exact face_keys_match_of_canonFKey vk ek f apex u v hApexNe.1 huv hApexNe.2
            hMemA hMemU hMemV hDir' tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
            hVkApex hVkU' hVkV' (by change ek (u, v) = _; rw [← hEqOld]; exact hEkUV') hEkVU' hEkU'
    have hGoalEq :
        (if (cutSep == 0) = true then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if ((let (ck, ci, cj) := pat.specs.getD t (0, 0, 0); newOOEk (mkOO oa' ob') ck cutSep ci cj) != mkOO oa' ob') = true then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (let (ck, ci, cj) := pat.specs.getD t (0, 0, 0); newOOEk (mkOO oa' ob') ck cutSep ci cj)
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) =
        (if cutSep == 0 then
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩
        else if newOOEk (mkOO oa' ob') ck' cutSep ci' cj' != mkOO oa' ob' then
          renameOOInSOO (canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩)
            (mkOO oa' ob') (newOOEk (mkOO oa' ob') ck' cutSep ci' cj')
        else
          canonFKey tSOO ⟨sv, some (mkOO oa' ob'), 1⟩ ⟨oa', some ekb', -1⟩ ⟨ob', some eka', 1⟩) := by
      rw [hPat']
    exact hStepEq _ hGoalEq
  exact hAux oa ob eka ekb ck ci cj hFsEq hBsEq hPatEq hVkU hVkV hEkUV hEkVU hEkU hTagU hTagV

private theorem cutPat_specs_getD {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (fanB : List (Fin B0)) (pL pR : K4CutPair)
    (hNoLeaf : ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false)
    (hLen : 0 < fanB.length)
    (hGet : ∀ (t : Nat) (ht : t < fanB.length), fanB[t]'ht = (finRotate B0)^[t] (fanB[0]'hLen))
    (hpL1 : pL.1 = E.cutBit ((finRotate B0).symm (fanB[0]'hLen)))
    (hpR2 : pR.2 = E.cutBit ((finRotate B0)^[fanB.length] (fanB[0]'hLen)))
    (t : Nat) (ht : t < fanB.length) :
    let pos := fanB[t]'ht
    let ck := (blockCutKind (E.blocks pos)).toNat
    let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate B0).symm pos) then 1 else 0)
    let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate B0 pos) then 1 else 0)
    (cutPatFromKinds false 0 (fanB.map fun i => blockCutKind (E.blocks i)) pL pR).specs.getD t (0, 0, 0) =
      (ck, ci, cj) := by
  intro pos ck ci cj
  unfold cutPatFromKinds
  dsimp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht]), Option.getD_some,
    Array.getElem_ofFn]
  have hck : (fanB.map fun i => (blockCutKind (E.blocks i)).toNat).toArray.getD t 0 = ck := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht]), Option.getD_some]
    simp [ck, pos]
  have hbit : ∀ r (hr : r < fanB.length),
      (fanB.map fun i => if E.cutBit i then 1 else 0).toArray.getD r 0 = if E.cutBit (fanB[r]'hr) then 1 else 0 := by
    intro r hr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hr]), Option.getD_some]
    simp
  have hbp : (if t == 0 then (if pL.1 then 1 else 0)
      else (fanB.map fun i => if E.cutBit i then 1 else 0).toArray.getD (t - 1) 0) =
      if E.cutBit ((finRotate B0).symm pos) then 1 else 0 := by
    by_cases h0 : t = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, hpL1, pos]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hbit (t - 1) (by omega)]
      have hprev : fanB[t - 1]'(by omega) = (finRotate B0).symm pos := by
        dsimp only [pos]; rw [hGet (t - 1) (by omega), hGet t ht]
        have : (finRotate B0)^[t] (fanB[0]'hLen) = finRotate B0 ((finRotate B0)^[t - 1] (fanB[0]'hLen)) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega]
          exact Function.iterate_succ_apply' _ (t - 1) _
        rw [this, Equiv.symm_apply_apply]
      rw [hprev]
  have hbn : (if t + 1 == fanB.length then (if pR.2 then 1 else 0)
      else (fanB.map fun i => if E.cutBit i then 1 else 0).toArray.getD (t + 1) 0) =
      if E.cutBit (finRotate B0 pos) then 1 else 0 := by
    by_cases hE : t + 1 = fanB.length
    · simp only [hE, beq_self_eq_true, ↓reduceIte, hpR2]
      have hnxt : finRotate B0 pos = (finRotate B0)^[fanB.length] (fanB[0]'hLen) := by
        dsimp only [pos]; rw [hGet t ht, ← Function.iterate_succ_apply' (finRotate B0) t (fanB[0]'hLen)]
        rw [show t.succ = fanB.length from hE]
      rw [hnxt]
    · simp only [beq_false_of_ne hE, Bool.false_eq_true, ↓reduceIte, hbit (t + 1) (by omega)]
      have hnxt : fanB[t + 1]'(by omega) = finRotate B0 pos := by
        dsimp only [pos]; rw [hGet (t + 1) (by omega), hGet t ht, Function.iterate_succ_apply']
      rw [hnxt]
  have hckEq : (fanB.map fun i => (blockCutKind (E.blocks i)).toNat).toArray.getD t 0 = ck := hck
  have hbeEq : (fanB.map fun i => if E.cutBit i then 1 else 0).toArray.getD t 0 =
      if E.cutBit pos then 1 else 0 := hbit t ht
  have hK : Array.map K4CutKind.toNat (fanB.map fun i => blockCutKind (E.blocks i)).toArray =
      (fanB.map fun i => (blockCutKind (E.blocks i)).toNat).toArray := by
    apply Array.ext
    · simp
    · intro i hi1 hi2; simp
  have hB : Array.map (fun k => if 0 < k then 1 else 0)
      (fanB.map fun i => (blockCutKind (E.blocks i)).toNat).toArray =
      (fanB.map fun i => if E.cutBit i then 1 else 0).toArray := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map]
      have hnl := hNoLeaf _ (List.getElem_mem (by simpa using hi2))
      cases hk : E.blocks (fanB[i]'(by simpa using hi2)) <;>
        simp [blockCutKind, K4ExcisedComplex.cutBit, K4ExcisionBlock.isCut, isLeafBlock, hk,
          DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CutKind.toNat] at hnl ⊢
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hK, hB,
    List.size_toArray, List.length_map, hckEq, hbeEq, hbp, hbn]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only [ci, cj]; cases E.cutBit pos <;> split_ifs <;> decide)

/-! ### 3C. Helper Lemmas for `a = 0` Slot Lengths, `Psi` Face Lookup, and `Fc6` Boundary Lookup -/

private theorem finRotate_iter_owner_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (p : Fin B0) {t1 t2 : Nat} (h1 : t1 < B0) (h2 : t2 < B0)
    (hEq : D.boundary.owner (E.blocks ((finRotate B0)^[t1] p)).startIdx =
           D.boundary.owner (E.blocks ((finRotate B0)^[t2] p)).startIdx) : t1 = t2 :=
  finRotate_iterate_inj_lt p h1 h2 (bndOwner_inj E hEq)

private theorem a0_schemaSlotLengths
    {eval : K2EvaluatorSpec} {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E CD) :
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.K4SchemaSlotLengths D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) CD := by
  refine DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.k4SchemaSlotLengths_of_online D _ E P env entries CD ?_ ?_
  · intro j
    have hNLp : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0 j
    have hBL : (CD.coreFanBnds j).length = (CD.core_sig j).g := by
      rw [CD.coreFanBnds_len j]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp]
    have hFL : (CD.coreFanFaces j).length = (CD.core_sig j).g := by
      have := hFaceLens.core_faces_len j
      simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hNLp] using this
    have hPL : (CD.coreFanPads j).length = 0 := by
      rw [CD.coreFanPads_len j]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hNLp]
    have ha1F : (env.c.a == 1) = false := by simp [ha0]
    dsimp only [a1FanOf]
    simp only [ha1F, Bool.false_eq_true, ↓reduceIte]
    set s := DPState.ofShellSig (CD.core_sig j)
    set eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd (CD.gbPrev j) s.gbStd)
    set eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd (CD.gbNext j))
    set pair := sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)
    have hSz := sooFanStd_getElem s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)
    have hNpBase : ∀ fk ∈ pair.1.toList, fk.tag ≠ tPAD :=
      sooFanStd_tag_ne_tPAD s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)
    have hNp := applyFanCutPat_tag_ne_tPAD env.p.ooCutSep 0 pair.1 pair.2
      (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
        (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j))) hNpBase
    have hLenF := (applyFanCutPat_len env.p.ooCutSep 0 pair.1 pair.2
      (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
        (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))).1
    refine ⟨?_, ?_, ?_⟩
    · rw [List.filter_eq_self.mpr (fun fk hfk => bne_iff_ne.mpr (hNp fk hfk)), hLenF]
      exact hSz.1.trans hFL.symm
    · exact hSz.2.1.trans hBL.symm
    · rw [List.filter_eq_nil_iff.mpr (fun fk hfk => by simp [beq_false_of_ne (hNp fk hfk)])]
      exact hPL.symm
  · intro j
    have ha1F : (env.c.a == 1) = false := by simp [ha0]
    have hSL := CD.step_len_ok j
    have hFL := hFaceLens.step_faces_len j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at hSL hFL
      have hNLp : tipSig.isLp = false := hSL.2.2 ha0
      have hBL : fanB.length = tipSig.g := by
        have h := hSL.1; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] at h; exact h
      have hPL : fanP.length = 0 := by
        have h := hSL.2.1; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hNLp] at h; rw [h]; rfl
      have hFL' : fanF.length = tipSig.g := by
        simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hNLp] using hFL
      dsimp only [a3EarShapeOf]
      simp only [ha1F, Bool.false_eq_true, ↓reduceIte]
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set sh := buildEar1StdShape env.p s1 s2 tipSig.g
      have hShSz : sh.fsBase.size = 3 + tipSig.g ∧ sh.bsBase.size = tipSig.g := by
        dsimp only [sh, buildEar1StdShape]
        have hFsz : ∀ (sv : VKey) (sg : DPState) (gbP gbN : Nat) (eL eR : EKey) (inF : VKey → EKey),
            (sooFanStd sv sg gbP gbN eL eR inF).1.size = sg.g ∧
            (sooFanStd sv sg gbP gbN eL eR inF).2.size = sg.g :=
          fun sv sg gbP gbN eL eR inF => by
            have h := sooFanStd_getElem sv sg gbP gbN eL eR inF; exact ⟨h.1, h.2.1⟩
        exact ⟨by simp [Array.size_append, (hFsz _ ⟨false, 0, tipSig.g, 0, 0⟩ _ _ _ _ _).1],
               (hFsz _ ⟨false, 0, tipSig.g, 0, 0⟩ _ _ _ _ _).2⟩
      have hNpBase : ∀ fk ∈ sh.fsBase.toList, fk.tag ≠ tPAD := by
        intro fk hfk
        dsimp only [sh, buildEar1StdShape] at hfk
        rw [Array.toList_append, List.mem_append] at hfk
        rcases hfk with h3 | hFan
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl | rfl <;> exact canonFKey_tag_ne_tPAD (by decide) _ _ _
        · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hFan
      have hNpTail := applyFanCutPat_tag_ne_tPAD env.p.ooCutSep 3 sh.fsBase sh.bsBase
        (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
          (fanB.map fun i => blockCutKind (E.blocks i))
          (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
        hNpBase
      have hDssNe : (mkDSSFace env.p s1 s2
          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) sh.ekSS).tag ≠ tPAD := by
        unfold mkDSSFace
        have hpa0 : env.p.a = 0 := by rw [hwf.p_a_eq]; exact ha0
        simp [hpa0]; exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      have hNpAll : ∀ fk ∈ mkDSSFace env.p s1 s2
          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) sh.ekSS ::
          (applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase
            (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
              (fanB.map fun i => blockCutKind (E.blocks i))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1,
          fk.tag ≠ tPAD := fun fk hfk => by
        rcases List.mem_cons.mp hfk with rfl | hrest
        · exact hDssNe
        · exact hNpTail fk hrest
      have hLenTail := (applyFanCutPat_len env.p.ooCutSep 3 sh.fsBase sh.bsBase
        (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
          (fanB.map fun i => blockCutKind (E.blocks i))
          (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1
      refine ⟨?_, ?_, ?_⟩
      · change ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) sh.ekSS ::
          (applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase
            (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
              (fanB.map fun i => blockCutKind (E.blocks i))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1).filter
          fun fk => fk.tag != tPAD).length = fanF.length + 4
        rw [List.filter_eq_self.mpr (fun fk hfk => bne_iff_ne.mpr (hNpAll fk hfk)),
          List.length_cons, hLenTail, hShSz.1, hFL']; omega
      · change sh.bsBase.size = fanB.length
        rw [hShSz.2, hBL]
      · change ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) sh.ekSS ::
          (applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase
            (cutPatFromKinds (DPState.ofShellSig tipSig).isLp (DPState.ofShellSig tipSig).gL
              (fanB.map fun i => blockCutKind (E.blocks i))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1).filter
          fun fk => fk.tag == tPAD).length = fanP.length
        rw [List.filter_eq_nil_iff.mpr (fun fk hfk => by simp [beq_false_of_ne (hNpAll fk hfk)]), hPL]; rfl
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      rw [hst] at hSL hFL
      dsimp only
      have hSzB := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size env.p
        (DPState.ofShellSig (CD.core_sig j))
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
        (orientTag orient) gT gM
      have hSzF : (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
          (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))) (orientTag orient) gT gM).fsBase.size =
          5 + (gT + gM) := by
        have hFsz : ∀ (sv : VKey) (sg : DPState) (gbP gbN : Nat) (eL eR : EKey) (inF : VKey → EKey),
            (sooFanStd sv sg gbP gbN eL eR inF).1.size = sg.g :=
          fun sv sg gbP gbN eL eR inF => (sooFanStd_getElem sv sg gbP gbN eL eR inF).1
        unfold buildEar2Shape
        cases orient
        · simp only [orientTag, beq_self_eq_true, ↓reduceIte, Array.size_append, hFsz]
          change 5 + gT + gM = 5 + (gT + gM); omega
        · have hne : (t2R == t2L) = false := by decide
          simp only [orientTag, hne, Bool.false_eq_true, ↓reduceIte, Array.size_append, hFsz]
          change 5 + gM + gT = 5 + (gT + gM); omega
      change fanB.length = gT + gM at hSL
      dsimp only at hFL
      exact ⟨by omega, by omega⟩

private theorem buildPsiStageEdges_face_some' {p : AutoParams} {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceCtx}
    {tauBnd : Array VKey} {getTauAllI : VKey → Option Nat} {getFaceVal : FKey → Option Int}
    {psiSigs : Array DPState} {sk : VKey} {tagL tagR : Nat}
    {res : Array (Nat × Nat × Int)}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tagL tagR = some res)
    {s : DPState} (hs : s ∈ psiSigs.toList)
    (hsk : (if c.a == 1 then s.sv else s.svStd) = sk)
    {u v : Nat} (hu : u < tauBnd.size) (hv : v < tauBnd.size) :
    ∃ val : Int, getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) = some val := by
  have hfold {α β : Type} (l : List α) (f : β → α → Option β) (init out : β)
      (hf : l.foldlM f init = some out) {x : α} (hx : x ∈ l) :
      ∃ a b, f a x = some b := by
    induction l generalizing init with
    | nil => cases hx
    | cons hd tl ih =>
      rw [List.foldlM_cons] at hf
      cases h1 : f init hd with
      | none => simp [h1] at hf
      | some nxt =>
        simp only [h1] at hf
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨init, nxt, h1⟩
        · exact ih nxt hf htl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges at h
  have hMemM : s ∈ (psiSigs.filter fun x => (if c.a == 1 then x.sv else x.svStd) == sk).toList := by
    rw [Array.mem_toList_iff, Array.mem_filter]
    exact ⟨Array.mem_toList_iff.mp hs, by rw [hsk]; exact beq_self_eq_true sk⟩
  rw [← Array.foldlM_toList] at h
  obtain ⟨acc1, acc2, hS⟩ := hfold _ _ _ _ h hMemM
  obtain ⟨b1, b2, hU⟩ := hfold _ _ _ _ hS (List.mem_range.mpr hu)
  dsimp only [bind, Option.bind] at hU
  cases htL : getTauAllI (tauBnd.getD u default) with
  | none => rw [htL] at hU; cases hU
  | some _ =>
    rw [htL] at hU
    obtain ⟨c1, c2, hV⟩ := hfold _ _ _ _ hU (List.mem_range.mpr hv)
    cases htR : getTauAllI (tauBnd.getD v default) with
    | none => rw [htR] at hV; cases hV
    | some _ =>
      rw [htR] at hV
      cases hfv : getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) with
      | none => rw [hfv] at hV; cases hV
      | some val => exact ⟨val, rfl⟩

private theorem buildFc6Entries_mem_spec
    {env : SliceEnv} {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    {ent : Fc6PortEntry} (hent : ent ∈ entries) :
    ent.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env ent.sh.bsBase ∧
    ent.sh = buildEar2Shape env.p ent.s1 ent.s2 (orientTag ent.orient) ent.gT ent.gM ∧
    ∃ fIdxs tot, resolveFaceList env ent.sh.fsBase.toList = some (fIdxs, [], tot) := by
  have hStep : ∀ (a : List Fc6PortEntry) (it : DPState × DPState × K4Ear2Orient × Nat × Nat)
      (a' : List Fc6PortEntry),
      let (s1, s2, orient, gT, gM) := it
      (do
        let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
        let psvT ← env.dm.pMap.getOpt sh.svT
        let psvM ← env.dm.pMap.getOpt sh.svM
        let (fBaseIdxs, pBaseIdxs, fBaseSum) ← resolveFaceList env sh.fsBase.toList
        if !pBaseIdxs.isEmpty then none
        let gCnt := gT + gM
        if gCnt == 0 then none
        let edgeW := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env sh.bsBase
        if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
        let dpM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
        let added := (List.range env.c.nP).flatMap fun pLi =>
          (List.range env.c.nP).filterMap fun pRi =>
            let dvm := DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM pLi pRi env.c.negInf
            if env.c.halfNeg < dvm && !(env.c.e1 + env.c.e2 == 1 && pLi / 2 == 1 && pLi % 2 == 1) then
              some { s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM,
                     fBaseIdxs, fBaseSum, edgeW, dvm }
            else none
        some (a ++ added)) = some a' →
      (∀ x ∈ a, x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
        x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
        ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot)) →
      ∀ x ∈ a', x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
        x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
        ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot) := by
    intro a ⟨s1, s2, orient, gT, gM⟩ a' hEq ha x hx
    cases h1 : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).svT with
    | none => simp only [h1] at hEq; cases hEq
    | some psvT =>
      simp only [h1] at hEq
      cases h2 : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).svM with
      | none => simp only [h2] at hEq; cases hEq
      | some psvM =>
        simp only [h2] at hEq
        cases h3 : resolveFaceList env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).fsBase.toList with
        | none => simp only [h3] at hEq; cases hEq
        | some rf =>
          rcases rf with ⟨fi, pi, fs⟩
          simp only [h3, bind, Option.bind] at hEq
          by_cases hpi : (!pi.isEmpty) = true
          · rw [ite_eq_left hpi] at hEq; cases hEq
          · have hpiNil : pi = [] := List.isEmpty_iff.mp (by simpa using Bool.eq_false_iff.mpr hpi)
            subst hpiNil
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
            by_cases hg0 : (gT + gM == 0) = true
            · simp only [hg0, ↓reduceIte] at hEq; cases hEq
            · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hEq
              by_cases huf : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
                  (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase)) = true
              · simp only [huf, ↓reduceIte] at hEq; cases hEq
              · simp only [huf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEq
                subst hEq
                rcases List.mem_append.mp hx with hA | hAdd
                · exact ha x hA
                · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hAdd
                  obtain ⟨pLi, _, pRi, _, hS⟩ := hAdd
                  split at hS
                  · cases hS; exact ⟨rfl, rfl, fi, fs, h3⟩
                  · cases hS
  have hFold : ∀ (l : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
      (fn : List Fc6PortEntry → (DPState × DPState × K4Ear2Orient × Nat × Nat) → Option (List Fc6PortEntry))
      (acc out : List Fc6PortEntry)
      (hfn : ∀ a it a', fn a it = some a' →
        (∀ x ∈ a, x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
          x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
          ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot)) →
        ∀ x ∈ a', x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
          x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
          ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot)),
      l.foldlM fn acc = some out →
      (∀ x ∈ acc, x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
        x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
        ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot)) →
      ∀ x ∈ out, x.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env x.sh.bsBase ∧
        x.sh = buildEar2Shape env.p x.s1 x.s2 (orientTag x.orient) x.gT x.gM ∧
        ∃ fIdxs tot, resolveFaceList env x.sh.fsBase.toList = some (fIdxs, [], tot) := by
    intro l fn; induction l with
    | nil => intro acc out _ hEq ha; cases hEq; exact ha
    | cons hd tl ih =>
      intro acc out hfn hEq ha
      rw [List.foldlM_cons] at hEq
      cases h1 : fn acc hd with
      | none => simp only [h1] at hEq; cases hEq
      | some nxt => simp only [h1] at hEq; exact ih nxt out hfn hEq (hfn acc hd nxt h1 ha)
  unfold buildFc6Entries at hbuild
  by_cases hcond : (!(env.c.maxC2 && env.p.factoredC6 == 1)) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hbuild; subst hbuild; cases hent
  · rw [ite_eq_right hcond] at hbuild; dsimp only at hbuild
    by_cases hnp : env.c.nP > (if (env.c.e1 + env.c.e2 == 1) = true then 3 else 4)
    · rw [ite_eq_left hnp] at hbuild; cases hbuild
    · rw [ite_eq_right hnp] at hbuild
      exact hFold _ _ [] entries hStep hbuild (fun _ h => by cases h) ent hent

private theorem buildFc6Entries_entry_bndSlotOpt
    {eval : K2EvaluatorSpec} {env : SliceEnv} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hbuild : buildFc6Entries env = some entries)
    {ent : Fc6PortEntry} (hent : ent ∈ entries)
    {t : Nat} (ht : t < ent.sh.bsBase.size)
    {kd bp bn : Nat} (hkd : kd < 3) (hbp : bp < 2) (hbn : bn < 2)
    (hgt : env.c.halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t kd bp bn (env.c.halfNeg * 2)) :
    ∃ idx val, env.bndSlotOpt
      ⟨ent.sh.bsBase.getD t default, kd, (if 0 < kd then 1 else 0) - (bp : Int),
        (if 0 < kd then 1 else 0) - (bn : Int)⟩ = some (idx, val) := by
  have hedgeW := (buildFc6Entries_mem_spec hbuild hent).1
  have hltNegInf : env.c.negInf < env.c.halfNeg := by
    rw [hwf.negInf_eq, hwf.halfNeg_eq]
    change -(10 ^ 27 : Int) < -(10 ^ 27 : Int) / 2
    omega
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW at hgt
  rw [hedgeW] at hgt
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW at hgt
  have ht1 : t < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env ent.sh.bsBase).size := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW; rw [Array.size_map]; exact ht
  have hGetD3 : ∀ {α : Type} (arr : Array α) (i : Nat) (d : α) (hi : i < arr.size),
      arr.getD i d = arr[i]'hi := fun arr i d hi => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  dsimp only at hgt
  rw [hGetD3 _ t _ (by simpa using ht)] at hgt
  simp only [Array.getElem_map] at hgt
  rw [hGetD3 _ kd _ (by simpa using hkd)] at hgt
  simp only [Array.getElem_ofFn] at hgt
  rw [hGetD3 _ bp _ (by simpa using hbp)] at hgt
  simp only [Array.getElem_ofFn] at hgt
  rw [hGetD3 _ bn _ (by simpa using hbn)] at hgt
  simp only [Array.getElem_ofFn] at hgt
  have hgetB : ent.sh.bsBase.getD t default = ent.sh.bsBase[t]'ht := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  rw [hgetB]
  cases hopt : env.bndSlotOpt ⟨ent.sh.bsBase[t]'ht, kd,
      (if 0 < kd then 1 else 0) - ↑bp, (if 0 < kd then 1 else 0) - ↑bn⟩ with
  | none =>
    simp only [hopt] at hgt
    split_ifs at hgt <;> omega
  | some p => exact ⟨p.1, p.2, rfl⟩

private theorem buildFc6Entries_fBase_resolve
    {env : SliceEnv} {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    {ent : Fc6PortEntry} (hent : ent ∈ entries) :
    ∃ fIdxs tot, resolveFaceList env ent.sh.fsBase.toList = some (fIdxs, [], tot) :=
  (buildFc6Entries_mem_spec hbuild hent).2.2

private theorem ear2_fsBase_tag_ne_tPAD (p : AutoParams) (s1 s2 : DPState)
    (orient : K4Ear2Orient) (gT gM : Nat) :
    ∀ fk ∈ (buildEar2Shape p s1 s2 (orientTag orient) gT gM).fsBase.toList, fk.tag ≠ tPAD := by
  intro fk hfk
  unfold buildEar2Shape at hfk
  cases orient
  · simp only [orientTag, beq_self_eq_true, ↓reduceIte, Array.toList_append, List.mem_append] at hfk
    rcases hfk with h1 | hM
    · rcases h1 with h5 | hT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hT
    · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hM
  · have hne : (t2R == t2L) = false := by decide
    simp only [orientTag, hne, Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.mem_append] at hfk
    rcases hfk with h1 | hT
    · rcases h1 with h5 | hM
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hM
    · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hT

/-! ### 3D. Exact `a = 0` Labeling Constructor (`k4OnlineKeyLabeling_a0`) -/

private theorem owner_mem_bnd {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (pos : Fin B0) :
    D.boundary.owner (E.blocks pos).startIdx ∈ BoundarySites D :=
  (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩

private theorem cd_core_mem_shell {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    CD.core j ∈ ShellSites D :=
  (Finset.mem_sdiff.mp (Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp
    (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_self⟩)))).1

private theorem cd_step_shell_mem {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R)
    {v : Fin D.m} (hv : v ∈ (CD.step j).shellSites) :
    v ∈ ShellSites D :=
  (Finset.mem_sdiff.mp (Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp
    (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ hv⟩)))).1

theorem witnessVkA0_deep {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    witnessVkA0 D E CD v = onlineDeepVKeyOf D env.p env.c.d v := by
  unfold witnessVkA0; rw [ite_eq_left hv]

theorem witnessVkA0_core {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (j : Fin CD.R) :
    witnessVkA0 D E CD (CD.core j) = (DPState.ofShellSig (CD.core_sig j)).svStd := by
  have hS : CD.core j ∈ ShellSites D := cd_core_mem_shell CD j
  have hND : CD.core j ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hS
  have hEx : ∃ j' : Fin CD.R, CD.core j' = CD.core j := ⟨j, rfl⟩
  unfold witnessVkA0; rw [ite_eq_right hND, ite_eq_left hS, dite_eq_left hEx]
  have hEq : hEx.choose = j := (shell_step_unique CD).1 hEx.choose_spec
  rw [hEq]

theorem witnessVkA0_step_single {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (j : Fin CD.R) {tip : Fin D.m} {tipSig : K4ShellSig}
    {fSss fSsoL fSsoR : D.Face} {fanF : List D.Face}
    {fanB fanP : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP) :
    witnessVkA0 D E CD tip =
      if env.p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR tipSig.g
      else (DPState.ofShellSig tipSig).svStd := by
  obtain ⟨_, hsUniq, hcsDisj, _⟩ := shell_step_unique CD
  have hMem : tip ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hS : tip ∈ ShellSites D := cd_step_shell_mem CD j hMem
  have hND : tip ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hS
  have hNC : ¬ ∃ j' : Fin CD.R, CD.core j' = tip := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMem)
  have hEx : ∃ j' : Fin CD.R, tip ∈ (CD.step j').shellSites := ⟨j, hMem⟩
  unfold witnessVkA0; rw [ite_eq_right hND, ite_eq_left hS, dite_eq_right hNC, dite_eq_left hEx]
  have hEq : hEx.choose = j := hsUniq hEx.choose j tip hEx.choose_spec hMem
  rw [hEq, hst]; rfl

theorem witnessVkA0_step_double {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (j : Fin CD.R) {orient : K4Ear2Orient} {sT sM : Fin D.m} {gT gM : Nat} {hgT : 1 ≤ gT}
    {f1 f2 s1f s2f s3f : D.Face} {fanF : List D.Face}
    {fanB : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB) :
    witnessVkA0 D E CD sT =
      (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gT) ∧
    witnessVkA0 D E CD sM =
      (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gM) := by
  obtain ⟨_, hsUniq, hcsDisj, hsNd⟩ := shell_step_unique CD
  have hMT : sT ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hMM : sM ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hTM : sT ≠ sM := by
    have := hsNd j; rw [hst] at this; unfold K4CorridorStep.shellSites at this
    rw [List.nodup_cons, List.mem_singleton] at this; exact this.1
  constructor
  · have hS := cd_step_shell_mem CD j hMT
    have hND := Finset.disjoint_left.mp (disjoint_shell_deep D) hS
    have hNC : ¬ ∃ j', CD.core j' = sT := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMT)
    have hEx : ∃ j', sT ∈ (CD.step j').shellSites := ⟨j, hMT⟩
    unfold witnessVkA0; rw [ite_eq_right hND, ite_eq_left hS, dite_eq_right hNC, dite_eq_left hEx]
    rw [hsUniq hEx.choose j sT hEx.choose_spec hMT, hst]; simp
  · have hS := cd_step_shell_mem CD j hMM
    have hND := Finset.disjoint_left.mp (disjoint_shell_deep D) hS
    have hNC : ¬ ∃ j', CD.core j' = sM := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMM)
    have hEx : ∃ j', sM ∈ (CD.step j').shellSites := ⟨j, hMM⟩
    unfold witnessVkA0; rw [ite_eq_right hND, ite_eq_left hS, dite_eq_right hNC, dite_eq_left hEx]
    rw [hsUniq hEx.choose j sM hEx.choose_spec hMM, hst]; simp [hTM.symm]

private theorem witnessVkA0_bnd_at {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    witnessVkA0 D E CD (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[t]'ht)).startIdx) =
      fanBndVKeyA0 CD k t := by
  let pos := (corridorFanBndsAt CD k)[t]'ht
  have hB : D.boundary.owner (E.blocks pos).startIdx ∈ BoundarySites D := owner_mem_bnd E pos
  have hND : _ ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_boundary_deep D) hB
  have hNS : _ ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_boundary_shell D) hB
  have hEx : ∃ p, D.boundary.owner (E.blocks p).startIdx = D.boundary.owner (E.blocks pos).startIdx := ⟨pos, rfl⟩
  unfold witnessVkA0; rw [ite_eq_right hND, ite_eq_right hNS, dite_eq_left hEx]
  have hpEq : hEx.choose = pos := bndOwner_inj E hEx.choose_spec
  have hUniq : (exists_unique_fan_of_pos CD hEx.choose).choose = (k, t) :=
    ((exists_unique_fan_of_pos CD hEx.choose).choose_spec.2 (k, t) ⟨ht, hpEq.symm⟩).symm
  dsimp only
  rw [hUniq]

private theorem witnessVkA0_bnd_next {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    let pos := (corridorFanBndsAt CD k)[t]'ht
    witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate (materializeK4SliceCert env pi1 entries).B0 pos)).startIdx) =
      if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
      else fanStartVKeyA0 CD (finRotate (2 * CD.R) k) := by
  intro pos
  by_cases hlt : t + 1 < (corridorFanBndsAt CD k).length
  · rw [ite_eq_left hlt]
    have hEq : finRotate _ pos = (corridorFanBndsAt CD k)[t + 1]'hlt := by
      dsimp only [pos]
      rw [corridorFanBndsAt_startPos CD k t ht, corridorFanBndsAt_startPos CD k (t + 1) hlt,
        Function.iterate_succ_apply']
    rw [hEq]; exact witnessVkA0_bnd_at E CD k (t + 1) hlt
  · rw [ite_eq_right hlt]
    have hEndEq : t + 1 = (corridorFanBndsAt CD k).length := by omega
    have hPosNext : finRotate _ pos =
        (if (finRotate (2 * CD.R) k).val % 2 = 0 then
          CD.coreStartPos ⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩
         else CD.stepStartPos ⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩) := by
      dsimp only [pos]
      rw [corridorFanBndsAt_startPos CD k t ht, ← Function.iterate_succ_apply' (finRotate _) t _,
        show t.succ = (corridorFanBndsAt CD k).length from hEndEq]
      let j : Fin CD.R := ⟨k.val / 2, by omega⟩
      by_cases hev : k.val % 2 = 0
      · have hrotVal : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt (by have := k.isLt; omega : k.val + 1 < 2 * CD.R)]
          change k.val + 1 = 2 * (k.val / 2) + 1; omega
        have hNE : (finRotate (2 * CD.R) k).val % 2 ≠ 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j := by
          apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = j.val; rw [hrotVal]; omega
        simp only [hev, hNE, hD, ↓reduceIte]
        have hlenC : (corridorFanBndsAt CD k).length = (CD.coreFanBnds j).length := by
          simp [corridorFanBndsAt, hev, j]
        rw [hlenC, ← stepStartPos_eq_iterate]
      · have hrotVal : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          have hkEq : k.val = 2 * j.val + 1 := by change k.val = 2 * (k.val / 2) + 1; omega
          by_cases hlast : j.val + 1 = CD.R
          · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by have := j.isLt; omega : k.val + 1 < 2 * CD.R),
              Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val + 1 < CD.R)]; omega
        have hE : (finRotate (2 * CD.R) k).val % 2 = 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
          apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val; rw [hrotVal]; omega
        simp only [hev, hE, hD, ↓reduceIte]
        have hlenS : (corridorFanBndsAt CD k).length = (CD.step j).fanBnds.length := by
          simp [corridorFanBndsAt, hev, j]
        rw [hlenS, step_end_eq_next_core CD j]
    obtain ⟨⟨k', t'⟩, ⟨ht', hEqKT⟩, _⟩ := exists_unique_fan_of_pos CD
      (finRotate (materializeK4SliceCert env pi1 entries).B0 pos)
    rw [← hEqKT, witnessVkA0_bnd_at E CD k' t' ht']
    exact fanStartVKeyA0_eq_unique CD ha0 (finRotate (2 * CD.R) k) k' t' ht' (hEqKT.trans hPosNext)

private theorem witnessVkA0_start_pos {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0) (k : Fin (2 * CD.R)) :
    let p0 := if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
              else CD.stepStartPos ⟨k.val / 2, by omega⟩
    witnessVkA0 D E CD (D.boundary.owner (E.blocks p0).startIdx) = fanStartVKeyA0 CD k := by
  intro p0
  obtain ⟨⟨k', t'⟩, ⟨ht', hEqKT⟩, _⟩ := exists_unique_fan_of_pos CD p0
  rw [show p0 = (corridorFanBndsAt CD k')[t']'ht' from hEqKT.symm, witnessVkA0_bnd_at E CD k' t' ht']
  exact fanStartVKeyA0_eq_unique CD ha0 k k' t' ht' hEqKT

private theorem fanBndEKeyA0_eq_newOOEk {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0) (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    let pos := (corridorFanBndsAt CD k)[t]'ht
    let ck := (blockCutKind (E.blocks pos)).toNat
    let ci : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit ((finRotate _).symm pos) then 1 else 0)
    let cj : Int := (if E.cutBit pos then 1 else 0) - (if E.cutBit (finRotate _ pos) then 1 else 0)
    let cutSep := if k.val % 2 = 0 then env.p.ooCutSep else
      match CD.step ⟨k.val / 2, by omega⟩ with
      | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
      | _ => env.p.ooCutSep
    fanBndEKeyA0 env CD k t =
      newOOEk (mkOO (witnessVkA0 D E CD (D.boundary.owner (E.blocks pos).startIdx))
        (witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate _ pos)).startIdx))) ck cutSep ci cj := by
  intro pos ck ci cj cutSep
  rw [witnessVkA0_bnd_at E CD k t ht, witnessVkA0_bnd_next E CD ha0 k t ht]
  unfold fanBndEKeyA0
  have hget : (corridorFanBndsAt CD k).getD t CD.bnds_start = pos := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  dsimp only [pos, ck, ci, cj, cutSep]
  simp only [hget]
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte]; rfl
  · simp only [hev, ↓reduceIte]
    cases hst : CD.step ⟨k.val / 2, by omega⟩ with
    | directSSO _ => rfl
    | singlePocket _ _ _ _ _ _ _ _ => rfl
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem ek_a0_oo {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    let pos := (corridorFanBndsAt CD k)[t]'ht
    antisymmEkOf (rawEkA0 env CD)
      (D.boundary.owner (E.blocks pos).startIdx,
       D.boundary.owner (E.blocks (finRotate _ pos)).startIdx) =
      some (fanBndEKeyA0 env CD k t, 1) := by
  intro pos
  apply antisymmEkOf_pos
  have hB1 := owner_mem_bnd E pos
  have hB2 := owner_mem_bnd E (finRotate _ pos)
  have hEx : ∃ p, D.boundary.owner (E.blocks p).startIdx = D.boundary.owner (E.blocks pos).startIdx ∧
      D.boundary.owner (E.blocks (finRotate _ p)).startIdx =
      D.boundary.owner (E.blocks (finRotate _ pos)).startIdx := ⟨pos, rfl, rfl⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_left ⟨hB1, hB2⟩, dite_eq_left hEx]
  have hpEq : hEx.choose = pos := bndOwner_inj E hEx.choose_spec.1
  have hUniq : (exists_unique_fan_of_pos CD hEx.choose).choose = (k, t) :=
    ((exists_unique_fan_of_pos CD hEx.choose).choose_spec.2 (k, t) ⟨ht, hpEq.symm⟩).symm
  rw [hUniq]

private theorem ek_a0_spoke_core {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (_ha0 : env.c.a = 0) (j : Fin CD.R) (hgLt : (CD.core_sig j).g < (materializeK4SliceCert env pi1 entries).B0)
    (t : Nat) (ht : t ≤ (CD.core_sig j).g) :
    let s := DPState.ofShellSig (CD.core_sig j)
    let o := D.boundary.owner (E.blocks ((finRotate _)^[t] (CD.coreStartPos j))).startIdx
    let oV := if t = 0 then oSharedStd (CD.gbPrev j) s.gbStd
              else if t = s.g then oSharedStd s.gbStd (CD.gbNext j)
              else o3Std s.g (t - 1)
    let tg := if s.g = 0 then tSO_ss else if t = 0 then tSO_L else if t = s.g then tSO_R else tSO_in
    antisymmEkOf (rawEkA0 env CD) (CD.core j, o) = some (soKeyStd tg s.g oV, 1) := by
  intro s o oV tg
  apply antisymmEkOf_pos
  have hS := cd_core_mem_shell CD j
  have hB := owner_mem_bnd E ((finRotate _)^[t] (CD.coreStartPos j))
  have hNB : CD.core j ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hS
  have hExC : ∃ j', CD.core j' = CD.core j := ⟨j, rfl⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_right (fun h => hNB h.1), ite_eq_left ⟨hS, hB⟩]
  unfold witnessSpokeEkA0
  rw [dite_eq_left hExC]
  have hjEq : hExC.choose = j := (shell_step_unique CD).1 hExC.choose_spec
  simp only [hjEq]
  have hovL : fanStartVKeyA0 CD ⟨2 * j.val, by have := j.isLt; omega⟩ = oSharedStd (CD.gbPrev j) s.gbStd := by
    simp [fanStartVKeyA0, show (2 * j.val) % 2 = 0 by omega, show (2 * j.val) / 2 = j.val by omega, s]
  have hovR : fanStartVKeyA0 CD ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = oSharedStd s.gbStd (CD.gbNext j) := by
    simp [fanStartVKeyA0, show (2 * j.val + 1) / 2 = j.val by omega, s]
  by_cases hg0 : s.g = 0
  · have hsg0 : (DPState.ofShellSig (CD.core_sig j)).g = 0 := hg0
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero (hg0 ▸ ht)
    subst ht0
    simp only [hsg0, ↓reduceIte, hovL, tg, oV, s]
    exact ite_eq_left rfl
  · have hsgNe' : (DPState.ofShellSig (CD.core_sig j)).g ≠ 0 := hg0
    have hExT : ∃ t' : Nat, t' ≤ (DPState.ofShellSig (CD.core_sig j)).g ∧
        o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.coreStartPos j))).startIdx := ⟨t, ht, rfl⟩
    rw [ite_eq_right hsgNe', dite_eq_left hExT]
    have htEq : hExT.choose = t :=
      finRotate_iter_owner_inj E (CD.coreStartPos j)
        (lt_of_le_of_lt hExT.choose_spec.1 hgLt) (lt_of_le_of_lt ht hgLt) hExT.choose_spec.2.symm
    simp only [htEq, hovL, hovR, hsgNe', tg, oV, s, ↓reduceIte]

private theorem ek_a0_spoke_single {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) {tip : Fin D.m} {tipSig : K4ShellSig}
    {fSss fSsoL fSsoR : D.Face} {fanF : List D.Face}
    {fanB fanP : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP)
    (hgLt : tipSig.g < (materializeK4SliceCert env pi1 entries).B0)
    (t : Nat) (ht : t ≤ tipSig.g) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let o := D.boundary.owner (E.blocks ((finRotate _)^[t] (CD.stepStartPos j))).startIdx
    let oV := if t = 0 then oSharedStd s1.gbStd (min tipSig.g 2)
              else if t = tipSig.g then oSharedStd (min tipSig.g 2) s2.gbStd
              else o3Std tipSig.g (t - 1)
    antisymmEkOf (rawEkA0 env CD) (tip, o) = some (ear1SpokeEk env.p.ees tipSig.g t oV, 1) := by
  intro s1 s2 o oV
  apply antisymmEkOf_pos
  obtain ⟨_, hsUniq, hcsDisj, _⟩ := shell_step_unique CD
  have hMem : tip ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hS := cd_step_shell_mem CD j hMem
  have hB := owner_mem_bnd E ((finRotate _)^[t] (CD.stepStartPos j))
  have hNB : tip ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hS
  have hNC : ¬ ∃ j', CD.core j' = tip := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMem)
  have hExS : ∃ j', tip ∈ (CD.step j').shellSites := ⟨j, hMem⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_right (fun h => hNB h.1), ite_eq_left ⟨hS, hB⟩]
  unfold witnessSpokeEkA0
  rw [dite_eq_right hNC, dite_eq_left hExS]
  have hjS : hExS.choose = j := hsUniq hExS.choose j tip hExS.choose_spec hMem
  dsimp only; rw [hjS, hst]
  have hExT : ∃ t' : Nat, t' ≤ tipSig.g ∧
      o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.stepStartPos j))).startIdx := ⟨t, ht, rfl⟩
  simp only [↓reduceIte, dite_eq_left hExT]
  have htEq : hExT.choose = t :=
    finRotate_iter_owner_inj E (CD.stepStartPos j) (by omega) (by omega) hExT.choose_spec.2.symm
  simp [htEq, s1, s2, oV]

private theorem ek_a0_spoke_double_T {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) {orient : K4Ear2Orient} {sT sM : Fin D.m} {gT gM : Nat} {hgT : 1 ≤ gT}
    {f1 f2 s1f s2f s3f : D.Face} {fanF : List D.Face}
    {fanB : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    (hgLt : gT + gM < (materializeK4SliceCert env pi1 entries).B0)
    (t : Nat) (ht : t ≤ gT) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let off := match orient with | .left2L => 0 | .right2R => gM
    let oL := match orient with | .left2L => oSharedStd s1.gbStd (min gT 2) | .right2R => oSharedStd (min gM 2) (min gT 2)
    let oR := match orient with | .left2L => oSharedStd (min gT 2) (min gM 2) | .right2R => oSharedStd (min gT 2) s2.gbStd
    let o := D.boundary.owner (E.blocks ((finRotate _)^[off + t] (CD.stepStartPos j))).startIdx
    let oV := if t = 0 then oL else if t = gT then oR else o3Std gT (t - 1)
    antisymmEkOf (rawEkA0 env CD) (sT, o) =
      some (ear2SpokeEk env.p.e2es gT gM (orientTag orient) false gT t oV, 1) := by
  intro s1 s2 off oL oR o oV
  apply antisymmEkOf_pos
  obtain ⟨_, hsUniq, hcsDisj, hsNd⟩ := shell_step_unique CD
  have hMT : sT ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hTM : sT ≠ sM := by
    have := hsNd j; rw [hst] at this; unfold K4CorridorStep.shellSites at this
    rw [List.nodup_cons, List.mem_singleton] at this; exact this.1
  have hS := cd_step_shell_mem CD j hMT
  have hB := owner_mem_bnd E ((finRotate _)^[off + t] (CD.stepStartPos j))
  have hNB : sT ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hS
  have hNC : ¬ ∃ j', CD.core j' = sT := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMT)
  have hExS : ∃ j', sT ∈ (CD.step j').shellSites := ⟨j, hMT⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_right (fun h => hNB h.1), ite_eq_left ⟨hS, hB⟩]
  unfold witnessSpokeEkA0
  rw [dite_eq_right hNC, dite_eq_left hExS]
  have hjS : hExS.choose = j := hsUniq hExS.choose j sT hExS.choose_spec hMT
  dsimp only; rw [hjS, hst]
  cases orient
  · have hExT : ∃ t' : Nat, t' ≤ gT ∧
        o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.stepStartPos j))).startIdx :=
      ⟨t, ht, by simp [o, off]⟩
    simp only [↓reduceIte, dite_eq_left hExT]
    have htEq : hExT.choose = t :=
      finRotate_iter_owner_inj E (CD.stepStartPos j) (by omega) (by omega)
        (by simpa [o, off] using hExT.choose_spec.2.symm)
    simp [htEq, s1, oL, oR, oV]
  · have hExT : ∃ t' : Nat, gM ≤ t' ∧ t' ≤ gM + gT ∧
        o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.stepStartPos j))).startIdx :=
      ⟨gM + t, by omega, by omega, by simp [o, off]⟩
    simp only [hTM, ↓reduceIte, dite_eq_left hExT]
    have htEq : hExT.choose = gM + t :=
      finRotate_iter_owner_inj E (CD.stepStartPos j) (by omega) (by omega)
        (by simpa [o, off] using hExT.choose_spec.2.2.symm)
    simp [htEq, s2, oL, oR, oV]

private theorem ek_a0_spoke_double_M {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) {orient : K4Ear2Orient} {sT sM : Fin D.m} {gT gM : Nat} {hgT : 1 ≤ gT}
    {f1 f2 s1f s2f s3f : D.Face} {fanF : List D.Face}
    {fanB : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    (hgLt : gT + gM < (materializeK4SliceCert env pi1 entries).B0)
    (t : Nat) (ht : t ≤ gM) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let off := match orient with | .left2L => gT | .right2R => 0
    let oL := match orient with | .left2L => oSharedStd (min gT 2) (min gM 2) | .right2R => oSharedStd s1.gbStd (min gM 2)
    let oR := match orient with | .left2L => oSharedStd (min gM 2) s2.gbStd | .right2R => oSharedStd (min gM 2) (min gT 2)
    let o := D.boundary.owner (E.blocks ((finRotate _)^[off + t] (CD.stepStartPos j))).startIdx
    let oV := if t = 0 then oL else if t = gM then oR else o3Std gM (t - 1)
    antisymmEkOf (rawEkA0 env CD) (sM, o) =
      some (ear2SpokeEk env.p.e2es gT gM (orientTag orient) true gM t oV, 1) := by
  intro s1 s2 off oL oR o oV
  apply antisymmEkOf_pos
  obtain ⟨_, hsUniq, hcsDisj, hsNd⟩ := shell_step_unique CD
  have hMM : sM ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hTM : sT ≠ sM := by
    have := hsNd j; rw [hst] at this; unfold K4CorridorStep.shellSites at this
    rw [List.nodup_cons, List.mem_singleton] at this; exact this.1
  have hS := cd_step_shell_mem CD j hMM
  have hB := owner_mem_bnd E ((finRotate _)^[off + t] (CD.stepStartPos j))
  have hNB : sM ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hS
  have hNC : ¬ ∃ j', CD.core j' = sM := fun ⟨j', hj'⟩ => hcsDisj j' j (hj' ▸ hMM)
  have hExS : ∃ j', sM ∈ (CD.step j').shellSites := ⟨j, hMM⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_right (fun h => hNB h.1), ite_eq_left ⟨hS, hB⟩]
  unfold witnessSpokeEkA0
  rw [dite_eq_right hNC, dite_eq_left hExS]
  have hjS : hExS.choose = j := hsUniq hExS.choose j sM hExS.choose_spec hMM
  dsimp only; rw [hjS, hst]
  cases orient
  · have hExT : ∃ t' : Nat, gT ≤ t' ∧ t' ≤ gT + gM ∧
        o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.stepStartPos j))).startIdx :=
      ⟨gT + t, by omega, by omega, by simp [o, off]⟩
    simp only [hTM.symm, ↓reduceIte, dite_eq_left hExT]
    have htEq : hExT.choose = gT + t :=
      finRotate_iter_owner_inj E (CD.stepStartPos j) (by omega) (by omega)
        (by simpa [o, off] using hExT.choose_spec.2.2.symm)
    simp [htEq, s2, oL, oR, oV]
  · have hExT : ∃ t' : Nat, t' ≤ gM ∧
        o = D.boundary.owner (E.blocks ((finRotate _)^[t'] (CD.stepStartPos j))).startIdx :=
      ⟨t, ht, by simp [o, off]⟩
    simp only [↓reduceIte, dite_eq_left hExT]
    have htEq : hExT.choose = t :=
      finRotate_iter_owner_inj E (CD.stepStartPos j) (by omega) (by omega)
        (by simpa [o, off] using hExT.choose_spec.2.symm)
    simp [htEq, s1, oL, oR, oV]

private theorem ek_a0_ss {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) {a b : Fin D.m} (ha : a ∈ ShellSites D) (hb : b ∈ ShellSites D)
    (hfwd : isForwardSSEdge CD j a b) :
    antisymmEkOf (rawEkA0 env CD) (a, b) = stepSSEkA0 env CD j a b := by
  have hEx : ∃ j', isForwardSSEdge CD j' a b := ⟨j, hfwd⟩
  have hNB1 : a ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm ha
  have hNB2 : b ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hb
  have hRaw : rawEkA0 env CD (a, b) = stepSSEkA0 env CD j a b := by
    unfold rawEkA0; dsimp only
    rw [ite_eq_right (fun h => hNB1 h.1), ite_eq_right (fun h => hNB2 h.2), ite_eq_left ⟨ha, hb⟩]
    unfold witnessSSEkA0; rw [dite_eq_left hEx, isForwardSSEdge_unique CD hEx.choose_spec hfwd]
  have hSwap := antisymmEkOf_symm (rawEkA0 env CD) (rawEkA0_noOpp env CD hR4 hB0) (b, a)
  change antisymmEkOf (rawEkA0 env CD) (a, b) = _
  rw [← hRaw]
  cases hr : rawEkA0 env CD (a, b) with
  | none =>
    apply antisymmEkOf_none
    · exact hr
    · unfold rawEkA0; dsimp only [Prod.swap]
      rw [ite_eq_right (fun h => hNB2 h.1), ite_eq_right (fun h => hNB1 h.2), ite_eq_left ⟨hb, ha⟩]
      unfold witnessSSEkA0; rw [dite_eq_right]
      rintro ⟨j2, hj2⟩; exact isForwardSSEdge_noOpp CD hR4 hfwd hj2
  | some p => exact antisymmEkOf_pos hr

private theorem ek_a0_sd {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hR4 : 4 ≤ CD.R) (_hB0 : 3 ≤ (materializeK4SliceCert env pi1 entries).B0)
    (hNdD : ∀ j : Fin CD.R, (CD.ddsVerts j).Nodup)
    (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsVerts j).length) :
    let d := (CD.ddsVerts j)[r]'hr
    let L := (CD.ddsChain j).length
    let tg := if L = 0 then tSD_0 else if r = 0 then tSD_L else if r = L then tSD_R else tSD_M
    antisymmEkOf (rawEkA0 env CD) (CD.core j, d) =
      some (sdKeyStd tg (onlineDeepVKeyOf D env.p env.c.d d), 1) := by
  intro d L tg
  apply antisymmEkOf_pos
  have hS := cd_core_mem_shell CD j
  have hD := CD.ddsVerts_mem j d (List.getElem_mem hr)
  have hNB : CD.core j ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hS
  have hNBD : d ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_deep D).symm hD
  have hNS : d ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_shell_deep D).symm hD
  have hExC : ∃ j', CD.core j' = CD.core j := ⟨j, rfl⟩
  have hExV : ∃ r' : Nat, ∃ hr' : r' < (CD.ddsVerts j).length, (CD.ddsVerts j)[r']'hr' = d :=
    ⟨r, hr, rfl⟩
  unfold rawEkA0; dsimp only
  rw [ite_eq_right (fun h => hNB h.1), ite_eq_right (fun h => hNBD h.2),
    ite_eq_right (fun h => hNS h.2), ite_eq_left ⟨hS, hD⟩]
  unfold witnessSDEkA0; rw [dite_eq_left hExC]
  have hjEq : hExC.choose = j := (shell_step_unique CD).1 hExC.choose_spec
  simp only [hjEq, dite_eq_left hExV]
  obtain ⟨hr', hEqR⟩ := hExV.choose_spec
  have hrEq : hExV.choose = r := (List.Nodup.getElem_inj_iff (hNdD j)).mp hEqR
  simp [hrEq, d, L, tg]

private theorem ek_a0_dd_none {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    {d1 d2 : Fin D.m} (h1 : d1 ∈ DeepSites D) (h2 : d2 ∈ DeepSites D) :
    antisymmEkOf (rawEkA0 env CD) (d1, d2) = none := by
  have hNone : ∀ a b, a ∈ DeepSites D → b ∈ DeepSites D → rawEkA0 env CD (a, b) = none := by
    intro a b ha hb
    have hNB : a ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_deep D).symm ha
    have hNS : a ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_shell_deep D).symm ha
    unfold rawEkA0; dsimp only; simp [hNB, hNS]
  exact antisymmEkOf_none (hNone d1 d2 h1 h2) (hNone d2 d1 h2 h1)

theorem a0_coreFan_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignA1 : ∀ j : Fin CD.R,
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      (CD.coreFanFaces j).map (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)) =
        ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1)
    (hFanLt : ∀ j : Fin CD.R, (CD.core_sig j).g < (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) (t : Nat) (ht : t < (CD.coreFanFaces j).length) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.coreFanFaces j)[t]'ht)) default
    let f := (CD.coreFanFaces j)[t]'ht
    let vk := witnessVkA0 D E CD
    let ek := antisymmEkOf (rawEkA0 env CD)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have ha1F : (env.c.a == 1) = false := by simp [ha0]
  have hNLp : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0 j
  have hBL : (CD.coreFanBnds j).length = (CD.core_sig j).g := by
    rw [CD.coreFanBnds_len j]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp]
  obtain ⟨ew, hA1E⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hA1E
  dsimp only [bind, Option.bind] at hA1E
  set s := DPState.ofShellSig (CD.core_sig j)
  set ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  set pL := cutPairAt E (CD.coreStartPos j)
  set pR := cutPairAt E (CD.stepStartPos j)
  set pat := cutPatFromKinds s.isLp s.gL ck pL pR
  set eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd (CD.gbPrev j) s.gbStd)
  set eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd (CD.gbNext j))
  set fs := (sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)).1
  set bs := (sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)).2
  have ha1FanEq : a1FanOf env s (CD.gbPrev j) (CD.gbNext j) =
      (fs, bs, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bs.size env.c.e1 env.c.e2 0, s.g, 0) := by
    unfold a1FanOf; simp [ha1F, s, eL, eR, fs, bs]
  rw [ha1FanEq] at hA1E
  cases hpsv : env.dm.pMap.getOpt _ with
  | none => rw [hpsv] at hA1E; cases hA1E
  | some psv =>
    rw [hpsv] at hA1E
    cases hrf : resolveFaceList env (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1 with
    | none => rw [hrf] at hA1E; cases hA1E
    | some rf =>
      rcases rf with ⟨fIdxs, pIdxs, fTot⟩
      have hNp := applyFanCutPat_tag_ne_tPAD env.p.ooCutSep 0 fs bs pat
        (sooFanStd_tag_ne_tPAD s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g))
      obtain ⟨hSpEq, hKeyEq⟩ := resolveFaceList_noPad_key_eq hcache hinit hrf hNp
      have hAl := hAlignA1 j
      dsimp only [onlineAutomatonSchema] at hAl
      have hSzFan := sooFanStd_getElem s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)
      have hLenRes : (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1.length = (CD.coreFanFaces j).length := by
        have := congrArg List.length hAl
        rw [List.length_map] at this
        rw [ha1FanEq] at this; dsimp only at this
        rw [hSpEq, List.length_map] at this; exact this.symm
      have htB : t < (CD.coreFanBnds j).length := by
        have h1 : (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1.length = fs.size :=
          (applyFanCutPat_len env.p.ooCutSep 0 fs bs pat).1
        rw [hLenRes] at h1
        have h2 : fs.size = (CD.core_sig j).g := hSzFan.1
        omega
      have htRes : t < (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1.length := hLenRes.symm ▸ ht
      have hIdxEq : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) ((CD.coreFanFaces j)[t]'ht) =
          env.faceSlotOf ((applyFanCutPat env.p.ooCutSep 0 fs bs pat).1[t]'htRes) := by
        have := List.getElem_of_eq hAl (i := t) (by rw [List.length_map]; exact ht)
        rw [List.getElem_map] at this
        have hR : ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1 =
            (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1.map env.faceSlotOf := by
          dsimp only [onlineAutomatonSchema]; rw [ha1FanEq]; dsimp only; exact hSpEq
        have h2 := List.getElem_of_eq hR (i := t) (by rw [hR, List.length_map]; exact htRes)
        rw [List.getElem_map] at h2
        exact this.trans h2
      have hFkEq : env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
          ((CD.coreFanFaces j)[t]'ht)) default =
          (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1[t]'htRes := by
        rw [hIdxEq]; exact hKeyEq t htRes
      dsimp only; rw [hFkEq]
      have htG : t < s.g := by change t < (CD.core_sig j).g; omega
      have htgLt : t < fs.size := hSzFan.1.symm ▸ htG
      have htbLt : t < bs.size := hSzFan.2.1.symm ▸ htG
      let k : Fin (2 * CD.R) := ⟨2 * j.val, by omega⟩
      have hkt : t < (corridorFanBndsAt CD k).length := by
        simpa [corridorFanBndsAt, k, show (2 * j.val) % 2 = 0 by omega,
          show (2 * j.val) / 2 = j.val by omega] using htB
      have hkpos : (corridorFanBndsAt CD k)[t]'hkt = (CD.coreFanBnds j)[t]'htB := by
        simp [corridorFanBndsAt, k, show (2 * j.val) % 2 = 0 by omega,
          show (2 * j.val) / 2 = j.val by omega]
      have hVkU : witnessVkA0 D E CD (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[t]'hkt)).startIdx) =
          if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1) := by
        rw [witnessVkA0_bnd_at E CD k t hkt]; simp [fanBndVKeyA0, k, s, DPState.gbStd]
      have hVkV : witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate _ ((corridorFanBndsAt CD k)[t]'hkt))).startIdx) =
          if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t := by
        rw [witnessVkA0_bnd_next E CD ha0 k t hkt]
        have hjLt := j.isLt
        have hCorLen : (corridorFanBndsAt CD k).length = s.g := by
          have hEqC : corridorFanBndsAt CD k = CD.coreFanBnds j := by
            unfold corridorFanBndsAt
            dsimp only [k]
            rw [ite_eq_left (show (2 * j.val) % 2 = 0 by omega)]
            exact congrArg CD.coreFanBnds (Fin.ext (show (2 * j.val) / 2 = j.val by omega))
          rw [hEqC]; exact hBL
        by_cases hE : t + 1 = s.g
        · have hNot : ¬ (t + 1 < (corridorFanBndsAt CD k).length) := by omega
          rw [ite_eq_right hNot, ite_eq_left hE]
          have hRotK : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
              Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * CD.R)]
          unfold fanStartVKeyA0
          rw [ite_eq_right (show (finRotate (2 * CD.R) k).val % 2 ≠ 0 by rw [hRotK]; omega)]
          have hfin : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j :=
            Fin.ext (show (finRotate (2 * CD.R) k).val / 2 = j.val by rw [hRotK]; omega)
          rw [hfin]; rfl
        · have hLt : t + 1 < (corridorFanBndsAt CD k).length := by omega
          rw [ite_eq_left hLt, ite_eq_right hE]
          simp only [fanBndVKeyA0, k, s, show (2 * j.val) % 2 = 0 by omega,
            show (2 * j.val) / 2 = j.val by omega, ↓reduceIte, show t + 1 ≠ 0 by omega,
            Nat.add_sub_cancel]
      have hPosIter : (corridorFanBndsAt CD k)[t]'hkt = (finRotate _)^[t] (CD.coreStartPos j) := by
        rw [hkpos]; exact coreFanBnds_getElem CD j t htB
      have hEkU := ek_a0_spoke_core E CD hGeom.hR4 hGeom.hB0_ge3 ha0 j (hFanLt j) t (by omega)
      have hEkV := ek_a0_spoke_core E CD hGeom.hR4 hGeom.hB0_ge3 ha0 j (hFanLt j) (t + 1) (by omega)
      have hPosNext : finRotate _ ((corridorFanBndsAt CD k)[t]'hkt) = (finRotate _)^[t + 1] (CD.coreStartPos j) := by
        rw [hPosIter, Function.iterate_succ_apply']
      have hCoreNe : CD.core j ∉ BoundarySites D :=
        Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (cd_core_mem_shell CD j)
      have hPatEq := cutPat_specs_getD E (CD.coreFanBnds j) pL pR
        (fun i _ => by
          have h0 : (Finset.univ.filter fun b : Fin (materializeK4SliceCert env pi1 entries).B0 =>
              isLeafBlock (E.blocks b) = true).card = 0 := CD.leaf_blocks_count.trans ha0
          cases hb : isLeafBlock (E.blocks i) with
          | false => rfl
          | true =>
            have hm : i ∈ Finset.univ.filter fun b => isLeafBlock (E.blocks b) = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
            rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty _ hm).elim)
        (by omega)
        (fun r hr => by rw [coreFanBnds_getElem CD j r hr, coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply])
        (by rw [coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply]; rfl)
        (by rw [coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply, hBL]
            change E.cutBit (CD.stepStartPos j) = _; rw [stepStartPos_eq_iterate, hBL])
        t htB
      have hSzF : 0 + t < fs.size := by rw [Nat.zero_add]; exact htgLt
      have hSzB : t < bs.size := htbLt
      have hFsAt : fs[0 + t]'hSzF =
          canonFKey tSOO
            ⟨s.svStd, some (mkOO (if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1))
              (if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t)), 1⟩
            ⟨if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1),
              some (if t + 1 = s.g then eR else soKeyStd tSO_in s.g
                (if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t)), -1⟩
            ⟨if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t,
              some (if t = 0 then eL else soKeyStd tSO_in s.g
                (if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1))), 1⟩ := by
        have h := (hSzFan.2.2 t htG htgLt htbLt).1
        have heqIdx : fs[0 + t]'hSzF = fs[t]'htgLt := by congr 1; exact Nat.zero_add t
        rw [heqIdx]; exact h
      have hBsAt : bs.getD t default =
          ⟨if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1),
           if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t,
           mkOO (if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1))
             (if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t), false, 0⟩ := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htbLt, Option.getD_some]
        exact (hSzFan.2.2 t htG htgLt htbLt).2
      have hPatDef : pat = cutPatFromKinds false 0 ck pL pR := by
        dsimp only [pat, cutPatFromKinds, s]
        rw [show (DPState.ofShellSig (CD.core_sig j)).isLp = false from hNLp]
        rfl
      have hRes := a0_fanFace_match CD hGeom.hB0_ge3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD))
        (antisymmEkOf_symm _ (rawEkA0_noOpp env CD hGeom.hR4 hGeom.hB0_ge3))
        (fun k' t' ht' => ek_a0_oo E CD hGeom.hR4 hGeom.hB0_ge3 k' t' ht')
        (fun k' t' ht' => by
          rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
          congr 1; by_cases hk0 : k'.val % 2 = 0
          · simp only [hk0, ↓reduceIte]
          · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
        k 0 t hkt ((CD.coreFanFaces j)[t]'ht) (CD.core j) s.svStd s (CD.gbPrev j) (CD.gbNext j)
        eL eR (soKeyStd tSO_in s.g) fs bs pat env.p.ooCutSep
        (by dsimp only [k]; rw [ite_eq_left (show (2 * j.val) % 2 = 0 by omega)])
        (by rw [hkpos]; exact hGeom.coreFanFaces_ordered j t htB ht)
        ⟨fun h => hCoreNe (h ▸ owner_mem_bnd E _), fun h => hCoreNe (h ▸ owner_mem_bnd E _)⟩
        (witnessVkA0_core E CD j)
        hSzF hSzB hFsAt hBsAt
        hVkU hVkV
        (by rw [hPosIter]
            have hKeyU : (if t = 0 then eL else soKeyStd tSO_in s.g
                (if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1))) =
                soKeyStd (if s.g = 0 then tSO_ss else if t = 0 then tSO_L else if t = s.g then tSO_R else tSO_in)
                  s.g (if t = 0 then oSharedStd (CD.gbPrev j) s.gbStd
                       else if t = s.g then oSharedStd s.gbStd (CD.gbNext j) else o3Std s.g (t - 1)) := by
              have hne0 : s.g ≠ 0 := by change (CD.core_sig j).g ≠ 0; omega
              have hneE : t ≠ s.g := by change t ≠ (CD.core_sig j).g; omega
              by_cases h0 : t = 0
              · subst h0; simp only [↓reduceIte, hne0, eL, DPState.gbStd, beq_false_of_ne hne0, Bool.false_eq_true]
              · simp only [h0, ↓reduceIte, hne0, hneE]
            rw [hKeyU]; exact hEkU)
        (by rw [hPosNext]
            have hKeyV : (if t + 1 = s.g then eR else soKeyStd tSO_in s.g
                (if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t)) =
                soKeyStd (if s.g = 0 then tSO_ss else if t + 1 = 0 then tSO_L else if t + 1 = s.g then tSO_R else tSO_in)
                  s.g (if t + 1 = 0 then oSharedStd (CD.gbPrev j) s.gbStd
                       else if t + 1 = s.g then oSharedStd s.gbStd (CD.gbNext j) else o3Std s.g (t + 1 - 1)) := by
              have hne0 : s.g ≠ 0 := by change (CD.core_sig j).g ≠ 0; omega
              by_cases hE : t + 1 = s.g
              · simp only [hE, ↓reduceIte, hne0, eR, DPState.gbStd, beq_false_of_ne hne0, Bool.false_eq_true]
              · simp only [hE, ↓reduceIte, hne0, Nat.succ_ne_zero, Nat.add_sub_cancel]
            rw [hKeyV]; exact hEkV)
        (by by_cases h0 : t = 0
            · rw [ite_eq_left h0]; dsimp only [eL]
              by_cases hg0 : (s.g == 0) = true
              · simp only [hg0, ↓reduceIte]; exact (by decide : tSO_ss ≠ tOO)
              · simp only [hg0, Bool.false_eq_true, ↓reduceIte]; exact (by decide : tSO_L ≠ tOO)
            · rw [ite_eq_right h0]; exact (by decide : tSO_in ≠ tOO))
        (by by_cases hE : t + 1 = s.g
            · rw [ite_eq_left hE]; dsimp only [eR]
              by_cases hg0 : (s.g == 0) = true
              · simp only [hg0, ↓reduceIte]; exact (by decide : tSO_ss ≠ tOO)
              · simp only [hg0, Bool.false_eq_true, ↓reduceIte]; exact (by decide : tSO_R ≠ tOO)
            · rw [ite_eq_right hE]; exact (by decide : tSO_in ≠ tOO))
        (by rw [hPatDef, hkpos]; exact hPatEq)
      dsimp only at hRes
      have hFkIdxEq : (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1[0 + t]'(by
          rw [(applyFanCutPat_len env.p.ooCutSep 0 fs bs pat).1]; exact hSzF) =
          (applyFanCutPat env.p.ooCutSep 0 fs bs pat).1[t]'htRes := by
        congr 1; exact Nat.zero_add t
      rw [hFkIdxEq] at hRes
      exact hRes

private theorem onlineDeepTauOf_getD_eq {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    env.tauAll.getD (P0.tauOf v) default = onlineDeepVKeyOf D env.p env.c.d v := by
  rw [hPTau v hv]
  unfold onlineDeepTauOf
  have hmem := hDeepTau v hv
  have hlt : env.tauAll.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v) < env.tauAll.size := by
    have h := List.idxOf_lt_length_of_mem hmem; simpa using h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    ← Array.getElem_toList hlt]
  exact List.getElem_idxOf hlt

private theorem streamAllOptSkip_some_of_mem {α β : Type} {items : List α}
    {f : α → Option (Option β)} {pred : β → Bool}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip items f pred = true) {x : α} (hx : x ∈ items) :
    ∃ y : Option β, f x = some y := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip at h
  have h1 := List.all_eq_true.mp h x hx
  cases hfx : f x with
  | none => rw [hfx] at h1; cases h1
  | some y => exact ⟨y, rfl⟩

theorem a0_dds_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignDds : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
      let stage : Nat :=
        if (CD.ddsChain j).length = 1 then 0
        else if r = 0 then 1
        else if r + 1 = (CD.ddsChain j).length then 3
        else 2
      let ta := P0.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))
      let tb := P0.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))
      schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) ((CD.ddsChain j)[r]'hr) =
        (onlineAutomatonSchema env entries).ddsSlot (CD.core_sig j) stage ta tb)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.ddsChain j)[r]'hr)) default
    let f := (CD.ddsChain j)[r]'hr
    let vk := witnessVkA0 D E CD
    let ek := antisymmEkOf (rawEkA0 env CD)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hpa0 : env.p.a = 0 := by rw [hwf.p_a_eq]; exact ha0
  have hxbEq := CD.core_xb_eq j
  have hxbPos : (CD.core_sig j).xb = 1 ∨ (CD.core_sig j).xb = 2 := by omega
  let s := DPState.ofShellSig (CD.core_sig j)
  let L := (CD.ddsChain j).length
  let dL := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
  let dR := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
  let stage : Nat := if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2
  let tgPair : Nat × Nat :=
    if stage = 0 then (tSD_L, tSD_R)
    else if stage = 1 then (tSD_L, tSD_M)
    else if stage = 2 then (tSD_M, tSD_M)
    else (tSD_M, tSD_R)
  have hSlotOpt : ∃ idx val,
      env.faceSlotOpt (mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2) = some (idx, val) := by
    have hSlUnf := hSlOk
    unfold checkK4OnlineSliceEnv at hSlUnf
    set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
    by_cases hcf : (!coreOk) = true
    · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
      rcases hxbPos with hxb1 | hxb2
      · have hL1 : L = 1 := by omega
        have hr0 : r = 0 := by omega
        have hdL : dL = CD.deepLeft j := by
          have hh := CD.ddsVerts_head j
          rw [List.head?_eq_getElem?] at hh
          rw [List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hh
          have h1 := Option.some.inj hh
          have hget : (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega) =
              (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j]; omega) := by
            congr 1
          exact hget.trans h1
        have hdR : dR = CD.deepRight j := by
          have hLenV := CD.ddsVerts_len j
          have hl := CD.ddsVerts_last j
          rw [List.getLast?_eq_getElem?] at hl
          rw [List.getElem?_eq_getElem (by omega)] at hl
          have h1 := Option.some.inj hl
          have hget : (CD.ddsVerts j)[r + 1]'(by omega) =
              (CD.ddsVerts j)[(CD.ddsVerts j).length - 1]'(by omega) := by
            congr 1; omega
          exact hget.trans h1
        have htgEq : tgPair = (tSD_L, tSD_R) := by simp [tgPair, stage, hL1]
        have hMem := (hDom.a2_xb1_in_items j hxb1).1
        obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hSlUnf.1.1.1.1.2 hMem
        have hBind {α β : Type} {x : Option α} {f : α → Option β} {y : β}
            (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
          cases x with
          | none => cases h
          | some a => exact ⟨a, rfl, h⟩
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1EdgeOf at hE
        obtain ⟨tiL, _, hE1⟩ := hBind hE
        obtain ⟨tiR, _, hE2⟩ := hBind hE1
        obtain ⟨q2b, _, hE3⟩ := hBind hE2
        obtain ⟨q3b, _, hE4⟩ := hBind hE3
        obtain ⟨p, hfs, _⟩ := hBind hE4
        exact ⟨p.1, p.2, by rw [htgEq, hdL, hdR]; exact hfs⟩
      · have hL2 : 2 ≤ L := by omega
        obtain ⟨hPsiMem, hVertBnd, _⟩ := hDom.a2_psi_in_items j hxb2
        have huLt := (hVertBnd dL (List.getElem_mem _)).1
        have hvLt := (hVertBnd dR (List.getElem_mem _)).1
        have huEq := (hVertBnd dL (List.getElem_mem _)).2
        have hvEq := (hVertBnd dR (List.getElem_mem _)).2
        have hPruneF : env.isD1Prune = false := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hPsiMem
          cases hp : env.isD1Prune with
          | false => rfl
          | true => simp [hp] at hPsiMem
        have hSigMem : s ∈ env.sigs.toList := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hPsiMem
          rw [hPruneF] at hPsiMem
          rw [ite_eq_right Bool.false_ne_true, List.mem_flatMap] at hPsiMem
          obtain ⟨s', hs', hmem'⟩ := hPsiMem
          by_cases hxb' : (s'.xb != 2) = true
          · rw [ite_eq_left hxb'] at hmem'; cases hmem'
          · rw [ite_eq_right hxb', List.mem_flatMap] at hmem'
            obtain ⟨gbN', _, hmem2⟩ := hmem'
            by_cases hskip' : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
            · rw [ite_eq_left hskip'] at hmem2; cases hmem2
            · rw [ite_eq_right hskip'] at hmem2
              simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem2
              obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := hmem2
              cases hEq; exact hs'
        obtain ⟨hopt, hEqOpt⟩ := streamAllOptSkip_some_of_mem hSlUnf.1.1.1.2 hPsiMem
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf at hEqOpt; dsimp only [bind, Option.bind] at hEqOpt
        cases hsk : env.getSkIdx _ with
        | none => rw [hsk] at hEqOpt; cases hEqOpt
        | some bi =>
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getSkIdx at hsk; dsimp only [bind, Option.bind] at hsk
          cases hsm : env.skMap.getOpt s.svStd with
          | none =>
            have haF : (env.c.a == 1) = false := by simp [ha0]
            rw [haF] at hsk; change env.skMap.getOpt s.svStd >>= _ = some bi at hsk
            rw [hsm] at hsk; cases hsk
          | some vBi =>
            have hbiWf := hwf.skMap_wf.getOpt_sound hsm
            obtain ⟨fe, me, le, hfe, hme, hle, _⟩ := hwf.psi_spec vBi.toNat hbiWf.2.1
            have hMemPsi : s ∈ (if env.isD1Prune then #[] else env.sigs.filter fun x => x.xb == 2).toList := by
              rw [hPruneF, ite_eq_right Bool.false_ne_true]
              rw [Array.mem_toList_iff, Array.mem_filter]
              exact ⟨Array.mem_toList_iff.mp hSigMem, by change ((CD.core_sig j).xb == 2) = true; rw [hxb2]; rfl⟩
            have hskEq : (if env.c.a == 1 then s.sv else s.svStd) = env.svKeys.getD vBi.toNat default := by
              simpa [ha0] using hbiWf.2.2.symm
            have hSzT : env.tauBnd.size = env.c.nT := (hwf.nT_eq_not_prune hPruneF).symm
            have huLtB : P0.tauOf dL < env.tauBnd.size := by omega
            have hvLtB : P0.tauOf dR < env.tauBnd.size := by omega
            have hTgCases : tgPair = (tSD_L, tSD_M) ∨ tgPair = (tSD_M, tSD_M) ∨ tgPair = (tSD_M, tSD_R) := by
              have hne1 : L ≠ 1 := by omega
              simp only [tgPair, stage, hne1, ↓reduceIte]
              by_cases hr0 : r = 0
              · left; simp [hr0]
              · by_cases hrE : r + 1 = L
                · right; right; simp [hr0, hrE]
                · right; left; simp [hr0, hrE]
            rcases hTgCases with ht1 | ht2 | ht3
            · rw [ht1, ← huEq, ← hvEq]
              obtain ⟨val, hv⟩ := buildPsiStageEdges_face_some' hfe hMemPsi hskEq huLtB hvLtB
              cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                  (env.tauBnd.getD (P0.tauOf dR) default) tSD_L tSD_M) with
              | none => rw [hfs] at hv; cases hv
              | some p => exact ⟨p.1, p.2, rfl⟩
            · rw [ht2, ← huEq, ← hvEq]
              obtain ⟨val, hv⟩ := buildPsiStageEdges_face_some' hme hMemPsi hskEq huLtB hvLtB
              cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                  (env.tauBnd.getD (P0.tauOf dR) default) tSD_M tSD_M) with
              | none => rw [hfs] at hv; cases hv
              | some p => exact ⟨p.1, p.2, rfl⟩
            · rw [ht3, ← huEq, ← hvEq]
              obtain ⟨val, hv⟩ := buildPsiStageEdges_face_some' hle hMemPsi hskEq huLtB hvLtB
              cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                  (env.tauBnd.getD (P0.tauOf dR) default) tSD_M tSD_R) with
              | none => rw [hfs] at hv; cases hv
              | some p => exact ⟨p.1, p.2, rfl⟩
  have hFkEq : env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.ddsChain j)[r]'hr)) default =
      mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2 := by
    rw [hAlignDds j r hr]
    dsimp only [onlineAutomatonSchema]
    have hSlotEq : (if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 0 then (tSD_L, tSD_R)
        else if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 1 then (tSD_L, tSD_M)
        else if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 2 then (tSD_M, tSD_M)
        else (tSD_M, tSD_R)) = tgPair := by
      dsimp only [tgPair, stage]
      by_cases h1 : L = 1 <;> by_cases h2 : r = 0 <;> by_cases h3 : r + 1 = L <;> simp [h1, h2, h3]
    rw [show (mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) _ _) =
        mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2 by
      rw [congrArg Prod.fst hSlotEq, congrArg Prod.snd hSlotEq]]
    exact faceKey_eq_of_faceSlotOpt hcache hinit hSlotOpt
  dsimp only; rw [hFkEq]
  have hDir := hGeom.ddsChain_dir j r hr
  have hMemVerts := directed_edge_verts_of_triple hDir
  have hNd := hGeom.ddsVerts_nodup j
  have hdLR : dL ≠ dR := fun h => by
    have := (List.Nodup.getElem_inj_iff hNd).mp h; omega
  have hSC1 : CD.core j ≠ dR := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (cd_core_mem_shell CD j)
      (h ▸ CD.ddsVerts_mem j dR (List.getElem_mem _))
  have hSC2 : CD.core j ≠ dL := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (cd_core_mem_shell CD j)
      (h ▸ CD.ddsVerts_mem j dL (List.getElem_mem _))
  have hEkSD_L := ek_a0_sd E CD hGeom.hR4 hGeom.hB0_ge3 hGeom.ddsVerts_nodup j r (by rw [CD.ddsVerts_len j]; omega)
  have hEkSD_R := ek_a0_sd E CD hGeom.hR4 hGeom.hB0_ge3 hGeom.ddsVerts_nodup j (r + 1) (by rw [CD.ddsVerts_len j]; omega)
  have hTgL : (if L = 0 then tSD_0 else if r = 0 then tSD_L else if r = L then tSD_R else tSD_M) = tgPair.1 := by
    have hLne0 : L ≠ 0 := by omega
    by_cases h1 : L = 1
    · have hr0 : r = 0 := by omega
      have hst : stage = 0 := by simp only [stage, h1, ↓reduceIte]
      have htp : tgPair = (tSD_L, tSD_R) := by simp only [tgPair, hst, ↓reduceIte]
      rw [htp, ite_eq_right hLne0, ite_eq_left hr0]
    · by_cases h2 : r = 0
      · have hst : stage = 1 := by simp only [stage, h1, h2, ↓reduceIte]
        have htp : tgPair = (tSD_L, tSD_M) := by simp only [tgPair, hst, ↓reduceIte, show ¬(1 = 0) by decide]
        rw [htp, ite_eq_right hLne0, ite_eq_left h2]
      · by_cases h3 : r + 1 = L
        · have hst : stage = 3 := by simp only [stage, h1, h2, h3, ↓reduceIte]
          have htp : tgPair = (tSD_M, tSD_R) := by
            simp only [tgPair, hst, ↓reduceIte, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide]
          rw [htp, ite_eq_right hLne0, ite_eq_right h2, ite_eq_right (by omega : ¬ r = L)]
        · have hst : stage = 2 := by simp only [stage, h1, h2, h3, ↓reduceIte]
          have htp : tgPair = (tSD_M, tSD_M) := by
            simp only [tgPair, hst, ↓reduceIte, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide]
          rw [htp, ite_eq_right hLne0, ite_eq_right h2, ite_eq_right (by omega : ¬ r = L)]
  have hTgR : (if L = 0 then tSD_0 else if r + 1 = 0 then tSD_L else if r + 1 = L then tSD_R else tSD_M) = tgPair.2 := by
    have hLne0 : L ≠ 0 := by omega
    by_cases h1 : L = 1
    · have hr0 : r = 0 := by omega
      have hst : stage = 0 := by simp only [stage, h1, ↓reduceIte]
      have htp : tgPair = (tSD_L, tSD_R) := by simp only [tgPair, hst, ↓reduceIte]
      rw [htp, ite_eq_right hLne0, ite_eq_right (by omega : ¬ r + 1 = 0), ite_eq_left (by omega : r + 1 = L)]
    · by_cases h2 : r = 0
      · by_cases h3 : r + 1 = L
        · omega
        · have hst : stage = 1 := by simp only [stage, h1, h2, ↓reduceIte]
          have htp : tgPair = (tSD_L, tSD_M) := by simp only [tgPair, hst, ↓reduceIte, show ¬(1 = 0) by decide]
          rw [htp, ite_eq_right hLne0, ite_eq_right (by omega : ¬ r + 1 = 0), ite_eq_right h3]
      · by_cases h3 : r + 1 = L
        · have hst : stage = 3 := by simp only [stage, h1, h2, h3, ↓reduceIte]
          have htp : tgPair = (tSD_M, tSD_R) := by
            simp only [tgPair, hst, ↓reduceIte, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide]
          rw [htp, ite_eq_right hLne0, ite_eq_right (by omega : ¬ r + 1 = 0), ite_eq_left h3]
        · have hst : stage = 2 := by simp only [stage, h1, h2, h3, ↓reduceIte]
          have htp : tgPair = (tSD_M, tSD_M) := by
            simp only [tgPair, hst, ↓reduceIte, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide]
          rw [htp, ite_eq_right hLne0, ite_eq_right (by omega : ¬ r + 1 = 0), ite_eq_right h3]
  have hEkLRev : antisymmEkOf (rawEkA0 env CD) (dL, CD.core j) =
      some (sdKeyStd tgPair.1 (onlineDeepVKeyOf D env.p env.c.d dL), -1) := by
    have hL := hEkSD_L; dsimp only at hL; rw [hTgL] at hL
    exact ek_rev_of_pos (rawEkA0_noOpp env CD hGeom.hR4 hGeom.hB0_ge3) hL
  have hEkDD := ek_a0_dd_none E CD (CD.ddsVerts_mem j dR (List.getElem_mem _))
    (CD.ddsVerts_mem j dL (List.getElem_mem _))
  have hTauL := onlineDeepTauOf_getD_eq P0 hDeepTau hPTau (CD.ddsVerts_mem j dL (List.getElem_mem _))
  have hTauR := onlineDeepTauOf_getD_eq P0 hDeepTau hPTau (CD.ddsVerts_mem j dR (List.getElem_mem _))
  have hVkL : witnessVkA0 D E CD dL = env.tauAll.getD (P0.tauOf dL) default := by
    rw [witnessVkA0_deep E CD (CD.ddsVerts_mem j dL (List.getElem_mem _)), ← hTauL]
  have hVkR : witnessVkA0 D E CD dR = env.tauAll.getD (P0.tauOf dR) default := by
    rw [witnessVkA0_deep E CD (CD.ddsVerts_mem j dR (List.getElem_mem _)), ← hTauR]
  unfold mkSDDFace; simp only [hpa0, beq_false_of_ne (by decide : 0 ≠ 1), Bool.false_eq_true, ↓reduceIte]
  exact face_keys_match_of_canonFKey (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD))
    ((CD.ddsChain j)[r]'hr) (CD.core j) dR dL hSC1 hdLR.symm hSC2
    hMemVerts.1 hMemVerts.2.1 hMemVerts.2.2 hDir tSDD
    ⟨s.svStd, none, 0⟩
    ⟨env.tauAll.getD (P0.tauOf dR) default, some (sdKeyStd tgPair.1 (env.tauAll.getD (P0.tauOf dL) default)), -1⟩
    ⟨env.tauAll.getD (P0.tauOf dL) default, some (sdKeyStd tgPair.2 (env.tauAll.getD (P0.tauOf dR) default)), 1⟩
    (witnessVkA0_core E CD j) hVkR hVkL
    (by simp [cornerEdgeMatches, hEkDD])
    (by change antisymmEkOf (rawEkA0 env CD) (dL, CD.core j) = some (sdKeyStd tgPair.1 _, -1)
        rw [hTauL]; exact hEkLRev)
    (by change antisymmEkOf (rawEkA0 env CD) (CD.core j, dR) = some (sdKeyStd tgPair.2 _, 1)
        rw [hTauR]; exact by dsimp only at hEkSD_R; rw [hTgR] at hEkSD_R; exact hEkSD_R)

/-! #### Section 3D (Part 2): Step Faces, `DDD` Faces, Boundary Arcs & `k4OnlineKeyLabeling_a0` -/

private theorem option_bind_some_inv {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem a0_dss_face_keys_match
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_ha0 : env.c.a = 0) (hpa0 : env.p.a = 0)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (ekSS : EKey)
    (hEkSS : antisymmEkOf (rawEkA0 env CD) (CD.core j, CD.core (finRotate CD.R j)) = some (ekSS, 1)) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let fk := mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS
    let f := CD.dssFace j
    let vk := witnessVkA0 D E CD
    let ek := antisymmEkOf (rawEkA0 env CD)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  intro s1 s2 fk f vk ek
  have hDir := hGeom.dssFace_dir j
  have hMem := directed_edge_verts_of_triple hDir
  have hcNe : CD.core j ≠ CD.core (finRotate CD.R j) := fun h =>
    finRotate_ne_self (by have := hGeom.hR4; omega) j ((shell_step_unique CD).1 h).symm
  have hdNe1 : CD.core (finRotate CD.R j) ≠ CD.deepRight j := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (cd_core_mem_shell CD _) (h ▸ CD.deepRight_mem j)
  have hdNe2 : CD.core j ≠ CD.deepRight j := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (cd_core_mem_shell CD j) (h ▸ CD.deepRight_mem j)
  have hTauR := onlineDeepTauOf_getD_eq P0 hDeepTau hPTau (CD.deepRight_mem j)
  have hVkD : vk (CD.deepRight j) = env.tauAll.getD (P0.tauOf (CD.deepRight j)) default := by
    dsimp only [vk]; rw [witnessVkA0_deep E CD (CD.deepRight_mem j), ← hTauR]
  have hLastIdx : ∀ (i : Fin CD.R),
      (CD.ddsVerts i)[(CD.ddsChain i).length]'(by rw [CD.ddsVerts_len i]; omega) = CD.deepRight i := by
    intro i
    have hl := CD.ddsVerts_last i
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len i]; omega)] at hl
    have h1 := Option.some.inj hl
    exact (show (CD.ddsVerts i)[(CD.ddsChain i).length]'(by rw [CD.ddsVerts_len i]; omega) =
        (CD.ddsVerts i)[(CD.ddsVerts i).length - 1]'(by rw [CD.ddsVerts_len i]; omega) by
      congr 1; rw [CD.ddsVerts_len i]; omega).trans h1
  have hHeadIdx : ∀ (i : Fin CD.R),
      (CD.ddsVerts i)[0]'(by rw [CD.ddsVerts_len i]; omega) = CD.deepLeft i := by
    intro i
    have hh := CD.ddsVerts_head i
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len i]; omega)] at hh
    exact Option.some.inj hh
  have hEk1 : ek (CD.core j, CD.deepRight j) =
      some (sdKeyStd (if s1.xb == 0 then tSD_0 else tSD_R) (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default), 1) := by
    have h := ek_a0_sd E CD hGeom.hR4 hGeom.hB0_ge3 hGeom.ddsVerts_nodup j (CD.ddsChain j).length
      (by rw [CD.ddsVerts_len j]; omega)
    dsimp only at h
    rw [hLastIdx j] at h
    have htg : (if (CD.ddsChain j).length = 0 then tSD_0
        else if (CD.ddsChain j).length = 0 then tSD_L
        else if (CD.ddsChain j).length = (CD.ddsChain j).length then tSD_R else tSD_M) =
        (if s1.xb == 0 then tSD_0 else tSD_R) := by
      have hxb : s1.xb = min (CD.ddsChain j).length 2 := CD.core_xb_eq j
      by_cases h0 : (CD.ddsChain j).length = 0
      · simp only [h0, hxb, ↓reduceIte, Nat.zero_min, BEq.rfl]
      · simp [h0, hxb]
    rw [htg, ← hTauR] at h; exact h
  have hEk2 : ek (CD.core (finRotate CD.R j), CD.deepRight j) =
      some (sdKeyStd (if s2.xb == 0 then tSD_0 else tSD_L) (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default), 1) := by
    have h := ek_a0_sd E CD hGeom.hR4 hGeom.hB0_ge3 hGeom.ddsVerts_nodup (finRotate CD.R j) 0
      (by rw [CD.ddsVerts_len]; omega)
    dsimp only at h
    rw [hHeadIdx, ← CD.deep_chained j] at h
    have htg : (if (CD.ddsChain (finRotate CD.R j)).length = 0 then tSD_0
        else if 0 = 0 then tSD_L
        else if 0 = (CD.ddsChain (finRotate CD.R j)).length then tSD_R else tSD_M) =
        (if s2.xb == 0 then tSD_0 else tSD_L) := by
      have hxb : s2.xb = min (CD.ddsChain (finRotate CD.R j)).length 2 := CD.core_xb_eq _
      by_cases h0 : (CD.ddsChain (finRotate CD.R j)).length = 0
      · simp only [h0, hxb, ↓reduceIte, Nat.zero_min, BEq.rfl]
      · simp [hxb]
    rw [htg, ← hTauR] at h; exact h
  have hEk1Rev := ek_rev_of_pos (rawEkA0_noOpp env CD hGeom.hR4 hGeom.hB0_ge3) hEk1
  have hVk1 : vk (CD.core j) = s1.svStd := by
    dsimp only [vk]; rw [witnessVkA0_core E CD j]
  have hVk2 : vk (CD.core (finRotate CD.R j)) = s2.svStd := by
    dsimp only [vk]; rw [witnessVkA0_core E CD (finRotate CD.R j)]
  dsimp only [fk]; unfold mkDSSFace
  simp only [hpa0, beq_false_of_ne (by decide : 0 ≠ 1), Bool.false_eq_true, ↓reduceIte]
  exact face_keys_match_of_canonFKey vk ek f (CD.core j) (CD.core (finRotate CD.R j)) (CD.deepRight j)
    hcNe hdNe1 hdNe2 hMem.1 hMem.2.1 hMem.2.2 hDir tDSS
    ⟨s1.svStd, some (sdKeyStd (if s2.xb == 0 then tSD_0 else tSD_L) (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default)), 1⟩
    ⟨s2.svStd, some (sdKeyStd (if s1.xb == 0 then tSD_0 else tSD_R) (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default)), -1⟩
    ⟨env.tauAll.getD (P0.tauOf (CD.deepRight j)) default, some ekSS, 1⟩
    hVk1 hVk2 hVkD hEk2 hEk1Rev hEkSS

private theorem a0_sso_face_keys_match
    {D : RadialStrictVoronoiCover 30 radius}
    {vk : Fin D.m → VKey} {ek : Fin D.m × Fin D.m → Option (EKey × Int)}
    (hEkSym : ∀ e : Fin D.m × Fin D.m, ek e.swap = (ek e).map fun p => (p.1, -p.2))
    (f : D.Face) (a b o : Fin D.m)
    (hab : a ≠ b) (hbo : b ≠ o) (hao : a ≠ o)
    (hDir : directedEdges (positiveTriangle f) = {(b, a), (a, o), (o, b)})
    (svA svB ov : VKey) (ekAB ekAO ekBO : EKey)
    (hVkA : vk a = svA) (hVkB : vk b = svB) (hVkO : vk o = ov)
    (hEkAB : ek (a, b) = some (ekAB, 1))
    (hEkAO : ek (a, o) = some (ekAO, 1))
    (hEkBO : ek (b, o) = some (ekBO, 1)) :
    let fk := canonFKey tSSO ⟨svA, some ekBO, -1⟩ ⟨ov, some ekAB, -1⟩ ⟨svB, some ekAO, 1⟩
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hDir' : directedEdges (positiveTriangle f) = {(a, o), (o, b), (b, a)} := by
    rw [hDir]; ext e; simp [or_comm, or_left_comm]
  have hMem := directed_edge_verts_of_triple hDir'
  have hRev1 : ek (o, b) = some (ekBO, -1) := by
    have h := hEkSym (b, o); change ek (o, b) = _ at h; rw [h, hEkBO]; rfl
  have hRev2 : ek (b, a) = some (ekAB, -1) := by
    have h := hEkSym (a, b); change ek (b, a) = _ at h; rw [h, hEkAB]; rfl
  exact face_keys_match_of_canonFKey vk ek f a o b hao hbo.symm hab
    hMem.1 hMem.2.1 hMem.2.2 hDir' tSSO
    ⟨svA, some ekBO, -1⟩ ⟨ov, some ekAB, -1⟩ ⟨svB, some ekAO, 1⟩
    hVkA hVkO hVkB hRev1 hRev2 hEkAO

private theorem a0_sss_face_keys_match
    {D : RadialStrictVoronoiCover 30 radius}
    {vk : Fin D.m → VKey} {ek : Fin D.m × Fin D.m → Option (EKey × Int)}
    (hEkSym : ∀ e : Fin D.m × Fin D.m, ek e.swap = (ek e).map fun p => (p.1, -p.2))
    (f : D.Face) (a b c : Fin D.m)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hDir : directedEdges (positiveTriangle f) = {(b, a), (a, c), (c, b)})
    (svA svB svC : VKey) (ekAB ekAC ekCB : EKey)
    (hVkA : vk a = svA) (hVkB : vk b = svB) (hVkC : vk c = svC)
    (hEkAB : ek (a, b) = some (ekAB, 1))
    (hEkAC : ek (a, c) = some (ekAC, 1))
    (hEkCB : ek (c, b) = some (ekCB, 1)) :
    let fk := canonFKey tSSS ⟨svA, some ekCB, 1⟩ ⟨svB, some ekAC, 1⟩ ⟨svC, some ekAB, -1⟩
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hDir' : directedEdges (positiveTriangle f) = {(a, c), (c, b), (b, a)} := by
    rw [hDir]; ext e; simp [or_comm, or_left_comm]
  have hMem := directed_edge_verts_of_triple hDir'
  have hRev : ek (b, a) = some (ekAB, -1) := by
    have h := hEkSym (a, b); change ek (b, a) = _ at h; rw [h, hEkAB]; rfl
  have hnBC : (b, c) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir']; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hnCA : (c, a) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir']; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hnAB : (a, b) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir']; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  exact DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.face_keys_match_of_canonFKey_any
    vk ek f a b c hab hbc hac hMem.1 hMem.2.2 hMem.2.1 (Or.inr hDir') tSSS
    ⟨svA, some ekCB, 1⟩ ⟨svB, some ekAC, 1⟩ ⟨svC, some ekAB, -1⟩
    hVkA hVkB hVkC
    (by simp [hnBC, cornerEdgeMatches, hEkCB])
    (by simp [hnCA, cornerEdgeMatches, hEkAC])
    (by simp [hnAB, cornerEdgeMatches, hRev])

private theorem ear1_fsBase_tag_ne_tPAD (p : AutoParams) (s1 s2 : DPState) (gT : Nat) :
    ∀ fk ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape p s1 s2 gT).fsBase.toList, fk.tag ≠ tPAD := by
  intro fk hfk
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape at hfk
  simp only [Array.toList_append, List.mem_append] at hfk
  rcases hfk with h3 | hFan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl <;> exact canonFKey_tag_ne_tPAD (by decide) _ _ _
  · exact sooFanStd_tag_ne_tPAD _ _ _ _ _ _ _ fk hFan

private theorem sooFanStd_fs_size (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) :
    (sooFanStd sv sig gbP gbN ekL ekR inFn).1.size = sig.g :=
  (sooFanStd_getElem sv sig gbP gbN ekL ekR inFn).1

private theorem ear2_fsBase_tag_ne_tPAD_len (p : AutoParams) (s1 s2 : DPState)
    (orient : K4Ear2Orient) (gT gM : Nat) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape p s1 s2 (orientTag orient) gT gM).fsBase.size = 5 + (gT + gM) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
  cases orient
  · simp only [orientTag, beq_self_eq_true, ↓reduceIte, Array.size_append]
    change 5 + _ + _ = 5 + (gT + gM)
    rw [sooFanStd_fs_size, sooFanStd_fs_size]; dsimp only; omega
  · have hne : (t2R == t2L) = false := by decide
    simp only [orientTag, hne, Bool.false_eq_true, ↓reduceIte, Array.size_append]
    change 5 + _ + _ = 5 + (gT + gM)
    rw [sooFanStd_fs_size, sooFanStd_fs_size]; dsimp only; omega

theorem a0_cutPat_noLeaf {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0) :
    ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0, isLeafBlock (E.blocks i) = false := by
  intro i
  have h0 : (Finset.univ.filter fun b : Fin (materializeK4SliceCert env pi1 entries).B0 =>
      isLeafBlock (E.blocks b) = true).card = 0 := CD.leaf_blocks_count.trans ha0
  cases hb : isLeafBlock (E.blocks i) with
  | false => rfl
  | true =>
    have hm : i ∈ Finset.univ.filter fun b => isLeafBlock (E.blocks b) = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty _ hm).elim

private theorem ear2SpokeEk_M_zero (e2es gT gM k : Nat) (oV : VKey) :
    ear2SpokeEk e2es gT gM k true gM 0 oV =
      if e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag k) (.vtx oV) := by
  unfold ear2SpokeEk; by_cases hgm : gM = 0 <;> simp [hgm]

private theorem ear2SpokeEk_M_end (e2es gT gM k : Nat) (oV : VKey) :
    ear2SpokeEk e2es gT gM k true gM gM oV =
      if e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag k) (.vtx oV) := by
  unfold ear2SpokeEk; by_cases hgm : gM = 0 <;> simp [hgm]

private theorem ear2SpokeEk_T_zero (e2es gT gM k : Nat) (oV : VKey) :
    ear2SpokeEk e2es gT gM k false gT 0 oV =
      if e2es == 0 then soKeyStd tSO_L gT oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag k) (.vtx oV) := by
  unfold ear2SpokeEk; simp

private theorem ear2SpokeEk_T_end (e2es gT gM k : Nat) (hgT : gT ≠ 0) (oV : VKey) :
    ear2SpokeEk e2es gT gM k false gT gT oV =
      if e2es == 0 then soKeyStd tSO_R gT oV
      else if e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx oV)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag k) (.vtx oV) := by
  unfold ear2SpokeEk; simp [hgT]

private theorem append3_getElem {α : Type} (a b c : α) (xs : Array α) (t : Nat) (ht : t < xs.size) :
    (#[a, b, c] ++ xs)[3 + t]'(by rw [Array.size_append]; simp; omega) = xs[t]'ht := by
  rw [Array.getElem_append_right (by simp)]; simp

private theorem append3_getElem_0 {α : Type} (a b c : α) (xs : Array α) :
    (#[a, b, c] ++ xs)[0]'(by rw [Array.size_append]; simp) = a := by
  rw [Array.getElem_append_left (by simp)]; rfl

private theorem append3_getElem_1 {α : Type} (a b c : α) (xs : Array α) :
    (#[a, b, c] ++ xs)[1]'(by rw [Array.size_append]; simp; omega) = b := by
  rw [Array.getElem_append_left (by simp)]; rfl

private theorem append3_getElem_2 {α : Type} (a b c : α) (xs : Array α) :
    (#[a, b, c] ++ xs)[2]'(by rw [Array.size_append]; simp; omega) = c := by
  rw [Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_0 {α : Type} (a b c d e : α) (xs ys : Array α) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[0]'(by rw [Array.size_append, Array.size_append]; simp) = a := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp), Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_1 {α : Type} (a b c d e : α) (xs ys : Array α) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[1]'(by rw [Array.size_append, Array.size_append]; simp; omega) = b := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp; omega), Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_2 {α : Type} (a b c d e : α) (xs ys : Array α) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[2]'(by rw [Array.size_append, Array.size_append]; simp; omega) = c := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp; omega), Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_3 {α : Type} (a b c d e : α) (xs ys : Array α) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[3]'(by rw [Array.size_append, Array.size_append]; simp; omega) = d := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp; omega), Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_4 {α : Type} (a b c d e : α) (xs ys : Array α) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[4]'(by rw [Array.size_append, Array.size_append]; simp; omega) = e := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp; omega), Array.getElem_append_left (by simp)]; rfl

private theorem append5_getElem_add {α : Type} (a b c d e : α) (xs ys : Array α) (t : Nat) (ht : t < xs.size) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[5 + t]'(by rw [Array.size_append, Array.size_append]; simp; omega) = xs[t]'ht := by
  rw [Array.getElem_append_left (by rw [Array.size_append]; simp; omega), Array.getElem_append_right (by simp)]
  simp

private theorem append5_getElem_add2 {α : Type} (a b c d e : α) (xs ys : Array α) (u : Nat) (hu : u < ys.size) :
    ((#[a, b, c, d, e] ++ xs) ++ ys)[5 + xs.size + u]'(by rw [Array.size_append, Array.size_append]; simp; exact hu) = ys[u]'hu := by
  rw [Array.getElem_append_right (by rw [Array.size_append]; simp)]
  congr 1; rw [Array.size_append]; simp

private theorem getD_eq_getElem_of_size {α : Type} [Inhabited α] (a : Array α) (t n : Nat)
    (hs : a.size = n) (ht : t < n) :
    a.getD t default = a[t]'(hs.symm ▸ ht) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hs.symm ▸ ht), Option.getD_some]

private theorem bspec_apply_eq (bs : Array BBase) (pat : CutPat) (cutSep t : Nat)
    {ck : Nat} {ci cj : Int} (h : pat.specs.getD t (0, 0, 0) = (ck, ci, cj)) :
    (let (ck', ci', cj') := pat.specs.getD t (0, 0, 0)
     let oldB := bs.getD t default
     (⟨{ oldB with ek := newOOEk oldB.ek ck' cutSep ci' cj' }, ck', ci', cj'⟩ : BSpec)) =
    ⟨{ bs.getD t default with ek := newOOEk (bs.getD t default).ek ck cutSep ci cj }, ck, ci, cj⟩ := by
  have h1 : (let (ck', ci', cj') := pat.specs.getD t (0, 0, 0)
      let oldB := bs.getD t default
      (⟨{ oldB with ek := newOOEk oldB.ek ck' cutSep ci' cj' }, ck', ci', cj'⟩ : BSpec)) =
      (let p := pat.specs.getD t (0, 0, 0)
       ⟨{ bs.getD t default with ek := newOOEk (bs.getD t default).ek p.1 cutSep p.2.1 p.2.2 }, p.1, p.2.1, p.2.2⟩) := rfl
  rw [h1, h]

private theorem sooFanStd_sizes (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) :
    (sooFanStd sv sig gbP gbN ekL ekR inFn).1.size = sig.g ∧
    (sooFanStd sv sig gbP gbN ekL ekR inFn).2.size = sig.g := by
  have h := sooFanStd_getElem sv sig gbP gbN ekL ekR inFn
  exact ⟨h.1, h.2.1⟩

private theorem sooFanStd_get_at (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) (t : Nat) (ht : t < sig.g) :
    let oa := if t = 0 then oSharedStd gbP (min sig.g 2) else o3Std sig.g (t - 1)
    let ob := if t + 1 = sig.g then oSharedStd (min sig.g 2) gbN else o3Std sig.g t
    let eka := if t = 0 then ekL else inFn oa
    let ekb := if t + 1 = sig.g then ekR else inFn ob
    (sooFanStd sv sig gbP gbN ekL ekR inFn).1[t]'(by rw [(sooFanStd_sizes sv sig gbP gbN ekL ekR inFn).1]; exact ht) =
      canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
    (sooFanStd sv sig gbP gbN ekL ekR inFn).2[t]'(by rw [(sooFanStd_sizes sv sig gbP gbN ekL ekR inFn).2]; exact ht) =
      ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  have h := sooFanStd_getElem sv sig gbP gbN ekL ekR inFn
  exact h.2.2 t ht (by rw [h.1]; exact ht) (by rw [h.2.1]; exact ht)

private theorem cutPat_extract_getD (pat : CutPat) (off2 u : Nat) :
    (⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract off2 pat.specs.size⟩ : CutPat).specs.getD u (0, 0, 0) =
      pat.specs.getD (off2 + u) (0, 0, 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hs : off2 + u < pat.specs.size
  · rw [Array.getElem?_eq_getElem (by rw [Array.size_extract]; omega),
      Array.getElem?_eq_getElem hs, Option.getD_some, Option.getD_some,
      Array.getElem_extract]
  · rw [Array.getElem?_eq_none (by rw [Array.size_extract]; omega),
      Array.getElem?_eq_none (by omega)]

private theorem boolRec_getD_eq {α : Type} (a : Array α) (i : Nat) (d : α) (b : Bool)
    (r : b.Reflects (i < a.size)) :
    Bool.rec (motive := fun x => x.Reflects (i < a.size) → α)
      (fun _ => d) (fun h => a.getInternal i h) b r = a.getD i d := by
  cases b
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt r), Option.getD_none]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem r, Option.getD_some]; rfl

private theorem applyFanCutPat_extract_getElem (cutSep off off2 u : Nat)
    (fs : Array FKey) (bs : Array BBase) (pat : CutPat)
    (hu : off2 + u < bs.size) (hfs : off + (off2 + u) < fs.size) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep off fs bs pat).1[off + (off2 + u)]'(by
      rw [(applyFanCutPat_len cutSep off fs bs pat).1]; exact hfs) =
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep (off + off2) fs (bs.extract off2 bs.size)
      ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract off2 pat.specs.size⟩).1[(off + off2) + u]'(by
      rw [(applyFanCutPat_len cutSep (off + off2) fs (bs.extract off2 bs.size)
        ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract off2 pat.specs.size⟩).1]; omega) := by
  have h1 := ((applyFanCutPat_getElem cutSep off fs bs pat).2 (off2 + u) hu).2 hfs
  have h2 := ((applyFanCutPat_getElem cutSep (off + off2) fs (bs.extract off2 bs.size)
    ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract off2 pat.specs.size⟩).2 u
    (by rw [Array.size_extract]; omega)).2 (by omega)
  rw [h1, h2]
  have hbEq : (bs.extract off2 bs.size).getD u default = bs.getD (off2 + u) default := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.size_extract]; omega),
      Array.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some,
      Array.getElem_extract]
  have hOffEq : off + (off2 + u) = (off + off2) + u := by omega
  have hSp : (pat.specs.extract off2 pat.specs.size).getD u (0, 0, 0) = pat.specs.getD (off2 + u) (0, 0, 0) :=
    cutPat_extract_getD pat off2 u
  simp only [hbEq, hOffEq, boolRec_getD_eq]
  rw [hSp]

private theorem buildEar2Shape_L_T_get (p : AutoParams) (s1 s2 : DPState) (gT gM t : Nat) (ht : t < gT) :
    let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape p s1 s2 t2L gT gM
    let o1 := oSharedStd s1.gbStd (min gT 2)
    let o2 := oSharedStd (min gT 2) (min gM 2)
    let eTL := if p.e2es == 0 then soKeyStd tSO_L gT o1
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o1)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2L) (.vtx o1)
    let eTR := if p.e2es == 0 then soKeyStd tSO_R gT o2
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o2)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2L) (.vtx o2)
    let inT := fun ol => if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
    let oa := if t = 0 then o1 else o3Std gT (t - 1)
    let ob := if t + 1 = gT then o2 else o3Std gT t
    let eka := if t = 0 then eTL else inT oa
    let ekb := if t + 1 = gT then eTR else inT ob
    ∀ (hf : 5 + t < sh.fsBase.size),
      sh.fsBase[5 + t]'hf =
        canonFKey tSOO ⟨sh.svT, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
      sh.bsBase.getD t default = ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  intro sh o1 o2 eTL eTR inT oa ob eka ekb hf
  let svT := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : DPState).svStd
  let svM := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : DPState).svStd
  let o3 := oSharedStd (min gM 2) s2.gbStd
  let eML := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o2
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o2)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2L) (.vtx o2)
  let eMR := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o3
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o3)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2L) (.vtx o3)
  let inM := fun ol => if p.e2es == 0 then soKeyStd tSO_in gM ol
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
  let pT := sooFanStd svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2) eTL eTR inT
  let pM := sooFanStd svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd eML eMR inM
  have hTSz := sooFanStd_sizes svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2) eTL eTR inT
  have hMSz := (sooFanStd_sizes svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd eML eMR inM).2
  have hPair := sooFanStd_get_at svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2) eTL eTR inT t ht
  have hShSv : sh.svT = svT := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  have hShFs : ∃ a b c d e, sh.fsBase = (#[a, b, c, d, e] ++ pT.1) ++ pM.1 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl⟩
  have hShBs : sh.bsBase = pT.2 ++ pM.2 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  obtain ⟨a, b, c, d, e, hFs⟩ := hShFs
  constructor
  · rw [hShSv]
    have h1 := append5_getElem_add a b c d e pT.1 pM.1 t (by rw [hTSz.1]; exact ht)
    exact (by simp only [hFs] : sh.fsBase[5 + t]'hf = _).trans (h1.trans hPair.1)
  · rw [hShBs]
    refine (getD_eq_getElem_of_size _ t (gT + gM)
      (by rw [Array.size_append, hTSz.2, hMSz]) (by omega)).trans ?_
    rw [Array.getElem_append_left (by rw [hTSz.2]; exact ht)]
    exact hPair.2

private theorem buildEar2Shape_L_M_get (p : AutoParams) (s1 s2 : DPState) (gT gM u : Nat) (hu : u < gM) :
    let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape p s1 s2 t2L gT gM
    let o2 := oSharedStd (min gT 2) (min gM 2)
    let o3 := oSharedStd (min gM 2) s2.gbStd
    let eML := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o2
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o2)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2L) (.vtx o2)
    let eMR := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o3
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o3)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2L) (.vtx o3)
    let inM := fun ol => if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
    let oa := if u = 0 then o2 else o3Std gM (u - 1)
    let ob := if u + 1 = gM then o3 else o3Std gM u
    let eka := if u = 0 then eML else inM oa
    let ekb := if u + 1 = gM then eMR else inM ob
    ∀ (hf : (5 + gT) + u < sh.fsBase.size),
      sh.fsBase[(5 + gT) + u]'hf =
        canonFKey tSOO ⟨sh.svM, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
      (sh.bsBase.extract gT sh.bsBase.size).getD u default = ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  intro sh o2 o3 eML eMR inM oa ob eka ekb hf
  let svT := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : DPState).svStd
  let svM := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : DPState).svStd
  let o1 := oSharedStd s1.gbStd (min gT 2)
  let eTL := if p.e2es == 0 then soKeyStd tSO_L gT o1
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o1)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2L) (.vtx o1)
  let eTR := if p.e2es == 0 then soKeyStd tSO_R gT o2
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o2)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2L) (.vtx o2)
  let inT := fun ol => if p.e2es == 0 then soKeyStd tSO_in gT ol
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
  let pT := sooFanStd svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2) eTL eTR inT
  let pM := sooFanStd svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd eML eMR inM
  have hMSz := sooFanStd_sizes svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd eML eMR inM
  have hTSz := sooFanStd_sizes svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2) eTL eTR inT
  have hPair := sooFanStd_get_at svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd eML eMR inM u hu
  have hShSv : sh.svM = svM := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  have hShFs : ∃ a b c d e, sh.fsBase = (#[a, b, c, d, e] ++ pT.1) ++ pM.1 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl⟩
  have hShBs : sh.bsBase = pT.2 ++ pM.2 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  obtain ⟨a, b, c, d, e, hFs⟩ := hShFs
  constructor
  · rw [hShSv]
    have h1 := append5_getElem_add2 a b c d e pT.1 pM.1 u (by rw [hMSz.1]; exact hu)
    refine Eq.trans ?_ hPair.1
    refine Eq.trans ?_ h1
    simp only [hFs]; congr 1; rw [hTSz.1]
  · rw [hShBs]
    have hT2 : pT.2.size = gT := hTSz.2
    have hM2 : pM.2.size = gM := hMSz.2
    refine (getD_eq_getElem_of_size ((pT.2 ++ pM.2).extract gT (pT.2 ++ pM.2).size) u gM
      (by simp only [Array.size_extract, Array.size_append, hT2, hM2]; omega) hu).trans ?_
    rw [Array.getElem_extract, Array.getElem_append_right (by simp only [hT2]; omega)]
    exact Eq.trans (by congr 1; rw [hT2]; omega) hPair.2

private theorem buildEar2Shape_R_M_get (p : AutoParams) (s1 s2 : DPState) (gT gM t : Nat) (ht : t < gM) :
    let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape p s1 s2 t2R gT gM
    let o1 := oSharedStd s1.gbStd (min gM 2)
    let o2 := oSharedStd (min gM 2) (min gT 2)
    let eML := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o1
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o1)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2R) (.vtx o1)
    let eMR := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o2
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o2)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2R) (.vtx o2)
    let inM := fun ol => if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
    let oa := if t = 0 then o1 else o3Std gM (t - 1)
    let ob := if t + 1 = gM then o2 else o3Std gM t
    let eka := if t = 0 then eML else inM oa
    let ekb := if t + 1 = gM then eMR else inM ob
    ∀ (hf : 5 + t < sh.fsBase.size),
      sh.fsBase[5 + t]'hf =
        canonFKey tSOO ⟨sh.svM, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
      sh.bsBase.getD t default = ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  intro sh o1 o2 eML eMR inM oa ob eka ekb hf
  let svT := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : DPState).svStd
  let svM := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : DPState).svStd
  let o3 := oSharedStd (min gT 2) s2.gbStd
  let eTL := if p.e2es == 0 then soKeyStd tSO_L gT o2
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o2)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2R) (.vtx o2)
  let eTR := if p.e2es == 0 then soKeyStd tSO_R gT o3
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o3)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2R) (.vtx o3)
  let inT := fun ol => if p.e2es == 0 then soKeyStd tSO_in gT ol
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
  let pM := sooFanStd svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2) eML eMR inM
  let pT := sooFanStd svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd eTL eTR inT
  have hMSz := sooFanStd_sizes svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2) eML eMR inM
  have hTSz := (sooFanStd_sizes svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd eTL eTR inT).2
  have hPair := sooFanStd_get_at svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2) eML eMR inM t ht
  have hShSv : sh.svM = svM := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  have hShFs : ∃ a b c d e, sh.fsBase = (#[a, b, c, d, e] ++ pM.1) ++ pT.1 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl⟩
  have hShBs : sh.bsBase = pM.2 ++ pT.2 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  obtain ⟨a, b, c, d, e, hFs⟩ := hShFs
  constructor
  · rw [hShSv]
    have h1 := append5_getElem_add a b c d e pM.1 pT.1 t (by rw [hMSz.1]; exact ht)
    exact (by simp only [hFs] : sh.fsBase[5 + t]'hf = _).trans (h1.trans hPair.1)
  · rw [hShBs]
    refine (getD_eq_getElem_of_size _ t (gM + gT)
      (by rw [Array.size_append, hMSz.2, hTSz]) (by omega)).trans ?_
    rw [Array.getElem_append_left (by rw [hMSz.2]; exact ht)]
    exact hPair.2

private theorem buildEar2Shape_R_T_get (p : AutoParams) (s1 s2 : DPState) (gT gM u : Nat) (hu : u < gT) :
    let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape p s1 s2 t2R gT gM
    let o2 := oSharedStd (min gM 2) (min gT 2)
    let o3 := oSharedStd (min gT 2) s2.gbStd
    let eTL := if p.e2es == 0 then soKeyStd tSO_L gT o2
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o2)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2R) (.vtx o2)
    let eTR := if p.e2es == 0 then soKeyStd tSO_R gT o3
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o3)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2R) (.vtx o3)
    let inT := fun ol => if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
    let oa := if u = 0 then o2 else o3Std gT (u - 1)
    let ob := if u + 1 = gT then o3 else o3Std gT u
    let eka := if u = 0 then eTL else inT oa
    let ekb := if u + 1 = gT then eTR else inT ob
    ∀ (hf : (5 + gM) + u < sh.fsBase.size),
      sh.fsBase[(5 + gM) + u]'hf =
        canonFKey tSOO ⟨sh.svT, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩ ∧
      (sh.bsBase.extract gM sh.bsBase.size).getD u default = ⟨oa, ob, mkOO oa ob, false, 0⟩ := by
  intro sh o2 o3 eTL eTR inT oa ob eka ekb hf
  let svT := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : DPState).svStd
  let svM := if p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : DPState).svStd
  let o1 := oSharedStd s1.gbStd (min gM 2)
  let eML := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o1
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o1)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2R) (.vtx o1)
  let eMR := if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o2
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o2)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2R) (.vtx o2)
  let inM := fun ol => if p.e2es == 0 then soKeyStd tSO_in gM ol
    else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
  let pM := sooFanStd svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2) eML eMR inM
  let pT := sooFanStd svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd eTL eTR inT
  have hTSz := sooFanStd_sizes svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd eTL eTR inT
  have hMSz := sooFanStd_sizes svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2) eML eMR inM
  have hPair := sooFanStd_get_at svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd eTL eTR inT u hu
  have hShSv : sh.svT = svT := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  have hShFs : ∃ a b c d e, sh.fsBase = (#[a, b, c, d, e] ++ pM.1) ++ pT.1 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl⟩
  have hShBs : sh.bsBase = pM.2 ++ pT.2 := by
    dsimp only [sh, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
    simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  obtain ⟨a, b, c, d, e, hFs⟩ := hShFs
  constructor
  · rw [hShSv]
    have h1 := append5_getElem_add2 a b c d e pM.1 pT.1 u (by rw [hTSz.1]; exact hu)
    refine Eq.trans ?_ hPair.1
    refine Eq.trans ?_ h1
    simp only [hFs]; congr 1; rw [hMSz.1]
  · rw [hShBs]
    have hM2 : pM.2.size = gM := hMSz.2
    have hT2 : pT.2.size = gT := hTSz.2
    refine (getD_eq_getElem_of_size ((pM.2 ++ pT.2).extract gM (pM.2 ++ pT.2).size) u gT
      (by simp only [Array.size_extract, Array.size_append, hM2, hT2]; omega) hu).trans ?_
    rw [Array.getElem_extract, Array.getElem_append_right (by simp only [hM2]; omega)]
    exact Eq.trans (by congr 1; rw [hM2]; omega) hPair.2

set_option maxHeartbeats 800000 in
theorem a0_step_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignStep : ∀ j : Fin CD.R,
      let s1 := CD.core_sig j
      let s2 := CD.core_sig (finRotate CD.R j)
      let tau := P0.tauOf (CD.deepRight j)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      match CD.step j with
      | .directSSO fSso =>
          let (fDss, fSsoS) := (onlineAutomatonSchema env entries).a3Slots s1 s2 tau
          schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) (CD.dssFace j) = fDss ∧
          schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) fSso = fSsoS
      | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB _ =>
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map
            (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries))) =
            ((onlineAutomatonSchema env entries).a3EarSlots s1 s2 tau tipSig ck pL pR).1
      | .doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map
            (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries))) =
            ((onlineAutomatonSchema env entries).a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1)
    (hFanLt : ∀ j : Fin CD.R,
      (CD.core_sig j).g < (materializeK4SliceCert env pi1 entries).B0 ∧
      (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0)
    (hTipXb0 : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.xb = 0
      | _ => True)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (f : D.Face) (hf : f ∈ CD.dssFace j :: (CD.step j).nonDssFaces) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    let vk := witnessVkA0 D E CD
    let ek := antisymmEkOf (rawEkA0 env CD)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have ha1F : (env.c.a == 1) = false := by rw [ha0]; decide
  have hpa0 : env.p.a = 0 := by rw [hwf.p_a_eq]; exact ha0
  have hNoLf := a0_cutPat_noLeaf E CD ha0
  have hSym := antisymmEkOf_symm _ (rawEkA0_noOpp env CD hGeom.hR4 hGeom.hB0_ge3)
  have hR4 := hGeom.hR4
  have hB0_3 := hGeom.hB0_ge3
  have hcNe : CD.core j ≠ CD.core (finRotate CD.R j) := fun h =>
    finRotate_ne_self (by omega) j ((shell_step_unique CD).1 h).symm
  have hC1S := cd_core_mem_shell CD j
  have hC2S := cd_core_mem_shell CD (finRotate CD.R j)
  have hC1NB : CD.core j ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hC1S
  have hC2NB : CD.core (finRotate CD.R j) ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hC2S
  have hVk1 : witnessVkA0 D E CD (CD.core j) = (DPState.ofShellSig (CD.core_sig j)).svStd := by
    rw [witnessVkA0_core E CD j]
  have hVk2 : witnessVkA0 D E CD (CD.core (finRotate CD.R j)) =
      (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).svStd := by
    rw [witnessVkA0_core E CD (finRotate CD.R j)]
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcf : (!coreOk) = true
  · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
  simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
  have hA3Ok := hSlUnf.1.1.2
  have hEarOk := hSlUnf.1.2
  have hEar2Ok := hSlUnf.2
  have hStepG := hGeom.step_geom j
  have hAl := hAlignStep j
  have hA3In := hDom.a3_in_items j
  let kOdd : Fin (2 * CD.R) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hkOddMod : kOdd.val % 2 ≠ 0 := by dsimp only [kOdd]; omega
  have hkOddDiv : (⟨kOdd.val / 2, by have := j.isLt; omega⟩ : Fin CD.R) = j :=
    Fin.ext (show (2 * j.val + 1) / 2 = j.val by omega)
  have hRotOdd : (finRotate (2 * CD.R) kOdd).val = 2 * (finRotate CD.R j).val := by
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have hj := j.isLt
    by_cases hLast : j.val + 1 = CD.R
    · rw [show 2 * j.val + 1 + 1 = 2 * CD.R by omega, Nat.mod_self,
        show j.val + 1 = CD.R from hLast, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 + 1 < 2 * CD.R),
        Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
  have hStartOdd : fanStartVKeyA0 CD kOdd =
      oSharedStd (DPState.ofShellSig (CD.core_sig j)).gbStd (CD.gbNext j) := by
    unfold fanStartVKeyA0; rw [ite_eq_right hkOddMod, hkOddDiv]
  have hStartNext : fanStartVKeyA0 CD (finRotate (2 * CD.R) kOdd) =
      oSharedStd (CD.gbPrev (finRotate CD.R j))
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbStd := by
    unfold fanStartVKeyA0
    rw [ite_eq_left (show (finRotate (2 * CD.R) kOdd).val % 2 = 0 by rw [hRotOdd]; omega)]
    have hfin : (⟨(finRotate (2 * CD.R) kOdd).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j :=
      Fin.ext (show (finRotate (2 * CD.R) kOdd).val / 2 = (finRotate CD.R j).val by rw [hRotOdd]; omega)
    rw [hfin]
  have hVkStepStart : witnessVkA0 D E CD (D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx) =
      oSharedStd (DPState.ofShellSig (CD.core_sig j)).gbStd (CD.gbNext j) := by
    by_cases hEmp : corridorFanBndsAt CD kOdd = []
    · have hPos : CD.stepStartPos j =
          (if kOdd.val % 2 = 0 then CD.coreStartPos ⟨kOdd.val / 2, by omega⟩
           else CD.stepStartPos ⟨kOdd.val / 2, by omega⟩) := by
        rw [ite_eq_right hkOddMod, hkOddDiv]
      rw [hPos]; exact (witnessVkA0_start_pos E CD ha0 kOdd).trans hStartOdd
    · have h0lt : 0 < (corridorFanBndsAt CD kOdd).length := List.length_pos_of_ne_nil hEmp
      have hEqL : corridorFanBndsAt CD kOdd = (CD.step j).fanBnds := by
        unfold corridorFanBndsAt; rw [ite_eq_right hkOddMod, hkOddDiv]
      have hPos : (corridorFanBndsAt CD kOdd)[0]'h0lt = CD.stepStartPos j := by
        have h := stepFanBnds_getElem CD j 0 (by rw [← hEqL]; exact h0lt)
        rw [Function.iterate_zero_apply] at h; simpa only [hEqL] using h
      rw [← hPos, witnessVkA0_bnd_at E CD kOdd 0 h0lt]
      unfold fanBndVKeyA0; rw [ite_eq_right hkOddMod, hkOddDiv]
      cases hst' : CD.step j with
      | directSSO _ =>
        have : corridorFanBndsAt CD kOdd = [] := by rw [hEqL, hst']; rfl
        exact (hEmp this).elim
      | singlePocket _ tipSig _ _ _ _ _ _ =>
        have hgn : CD.gbNext j = (DPState.ofShellSig tipSig).gbStd := by
          unfold K4CorridorDecomp.gbNext; rw [hst']; dsimp only [K4CorridorStep.gbFromPrev, K4ShellSig.gbL]
          change (if (env.c.a == 1) = true then _ else _) = _
          rw [ha0]; simp [DPState.gbStd, DPState.ofShellSig]
        rw [hgn]; simp
      | doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
        cases orient
        · have hgn : CD.gbNext j = min gT 2 := by
            unfold K4CorridorDecomp.gbNext; rw [hst']; rfl
          rw [hgn]; simp
        · have hgn : CD.gbNext j = min gM 2 := by
            unfold K4CorridorDecomp.gbNext; rw [hst']; rfl
          rw [hgn]; simp
  have hVkCoreStartNext : witnessVkA0 D E CD
      (D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx) =
      oSharedStd (CD.gbPrev (finRotate CD.R j))
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbStd := by
    let kN := finRotate (2 * CD.R) kOdd
    have hkNMod : kN.val % 2 = 0 := by dsimp only [kN]; rw [hRotOdd]; omega
    have hkNDiv : (⟨kN.val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j :=
      Fin.ext (show kN.val / 2 = (finRotate CD.R j).val by dsimp only [kN]; rw [hRotOdd]; omega)
    by_cases hEmp : corridorFanBndsAt CD kN = []
    · have hPos : CD.coreStartPos (finRotate CD.R j) =
          (if kN.val % 2 = 0 then CD.coreStartPos ⟨kN.val / 2, by omega⟩
           else CD.stepStartPos ⟨kN.val / 2, by omega⟩) := by
        rw [ite_eq_left hkNMod, hkNDiv]
      rw [hPos]; exact (witnessVkA0_start_pos E CD ha0 kN).trans hStartNext
    · have h0lt : 0 < (corridorFanBndsAt CD kN).length := List.length_pos_of_ne_nil hEmp
      have hEqL : corridorFanBndsAt CD kN = CD.coreFanBnds (finRotate CD.R j) := by
        unfold corridorFanBndsAt; rw [ite_eq_left hkNMod, hkNDiv]
      have hPos : (corridorFanBndsAt CD kN)[0]'h0lt = CD.coreStartPos (finRotate CD.R j) := by
        have h := coreFanBnds_getElem CD (finRotate CD.R j) 0 (by rw [← hEqL]; exact h0lt)
        rw [Function.iterate_zero_apply] at h; simpa only [hEqL] using h
      rw [← hPos, witnessVkA0_bnd_at E CD kN 0 h0lt]
      unfold fanBndVKeyA0; rw [ite_eq_left hkNMod, hkNDiv, ite_eq_left rfl]
  have hStepLenEq : (CD.step j).fanBnds.length = (corridorFanBndsAt CD kOdd).length := by
    unfold corridorFanBndsAt; rw [ite_eq_right hkOddMod, hkOddDiv]
  have hOddGet : ∀ (t : Nat) (ht : t < (corridorFanBndsAt CD kOdd).length),
      (corridorFanBndsAt CD kOdd)[t]'ht =
        (CD.step j).fanBnds[t]'(hStepLenEq.symm ▸ ht) := by
    intro t ht
    have hEq : corridorFanBndsAt CD kOdd = (CD.step j).fanBnds := by
      unfold corridorFanBndsAt; rw [ite_eq_right hkOddMod, hkOddDiv]
    simp only [hEq]
  have hEkCoreEnd := ek_a0_spoke_core E CD hR4 hB0_3 ha0 j (hFanLt j).1
    (CD.core_sig j).g (Nat.le_refl _)
  have hEkNextStart := ek_a0_spoke_core E CD hR4 hB0_3 ha0 (finRotate CD.R j) (hFanLt _).1
    0 (Nat.zero_le _)
  have hStepPosEq : (finRotate _)^[(CD.core_sig j).g] (CD.coreStartPos j) = CD.stepStartPos j := by
    rw [stepStartPos_eq_iterate, CD.coreFanBnds_len j]
    simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, CD.core_lp_guard ha0 j]
  have hEk1R : antisymmEkOf (rawEkA0 env CD)
      (CD.core j, D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx) =
      some (soKeyStd (if (DPState.ofShellSig (CD.core_sig j)).g == 0 then tSO_ss else tSO_R)
        (DPState.ofShellSig (CD.core_sig j)).g
        (oSharedStd (DPState.ofShellSig (CD.core_sig j)).gbStd (CD.gbNext j)), 1) := by
    dsimp only at hEkCoreEnd
    rw [hStepPosEq] at hEkCoreEnd
    by_cases hg0 : (DPState.ofShellSig (CD.core_sig j)).g = 0
    · have hg0' : (CD.core_sig j).g = 0 := hg0
      simp only [hg0', ↓reduceIte, beq_self_eq_true, DPState.ofShellSig, DPState.gbStd,
        Nat.zero_min, oSharedStd, Bool.or_true, Bool.true_or] at hEkCoreEnd ⊢
      exact hEkCoreEnd
    · have hg0' : (CD.core_sig j).g ≠ 0 := hg0
      simp only [hg0', ↓reduceIte, beq_eq_false_iff_ne.mpr hg0', DPState.ofShellSig] at hEkCoreEnd ⊢
      exact hEkCoreEnd
  have hEk2LOf : ∀ (pEnd : Fin (materializeK4SliceCert env pi1 entries).B0),
      pEnd = CD.coreStartPos (finRotate CD.R j) →
      antisymmEkOf (rawEkA0 env CD)
        (CD.core (finRotate CD.R j), D.boundary.owner (E.blocks pEnd).startIdx) =
      some (soKeyStd (if (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).g == 0 then tSO_ss else tSO_L)
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).g
        (oSharedStd (CD.gbPrev (finRotate CD.R j))
          (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbStd), 1) := by
    intro pEnd hpEnd; subst hpEnd
    dsimp only at hEkNextStart
    rw [Function.iterate_zero_apply] at hEkNextStart
    by_cases hg0 : (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).g = 0
    · simp only [hg0, ↓reduceIte, beq_self_eq_true] at hEkNextStart ⊢; exact hEkNextStart
    · simp only [hg0, ↓reduceIte, beq_eq_false_iff_ne.mpr hg0] at hEkNextStart ⊢; exact hEkNextStart
  have hStepEndIter : (finRotate _)^[(CD.step j).fanBnds.length] (CD.stepStartPos j) =
      CD.coreStartPos (finRotate CD.R j) := step_end_eq_next_core CD j
  cases hst : CD.step j with
  | directSSO fSso =>
    have hGbN : CD.gbNext j = (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbStd := by
      unfold K4CorridorDecomp.gbNext; rw [hst]; dsimp only [K4CorridorStep.gbFromPrev, K4ShellSig.gbL]
      change (if (env.c.a == 1) = true then _ else _) = _; rw [ha0]; simp [DPState.gbStd, DPState.ofShellSig]
    have hGbP : CD.gbPrev (finRotate CD.R j) = (DPState.ofShellSig (CD.core_sig j)).gbStd := by
      unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]
      dsimp only [K4CorridorStep.gbToNext, K4ShellSig.gbR]
      change (if (env.c.a == 1) = true then _ else _) = _; rw [ha0]; simp [DPState.gbStd, DPState.ofShellSig]
    rw [hst] at hStepG hAl hA3In hf
    simp only [K4CorridorStep.nonDssFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hA3Ok hA3In.1
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf at hE
    simp only [ha1F, Bool.false_eq_true, ↓reduceIte] at hE
    obtain ⟨⟨fDss, hvDss⟩, hfsD, hE1⟩ := option_bind_some_inv hE
    obtain ⟨⟨fSsoS, hvSso⟩, hfsS, _⟩ := option_bind_some_inv hE1
    have hEkSS := ek_a0_ss E CD hR4 hB0_3 j hC1S hC2S (by simp [isForwardSSEdge, hst])
    unfold stepSSEkA0 at hEkSS; rw [hst] at hEkSS; simp only [true_and, ↓reduceIte] at hEkSS
    rcases hf with rfl | rfl
    · rw [hAl.1]; dsimp only [onlineAutomatonSchema]; simp only [ha1F, Bool.false_eq_true, ↓reduceIte]
      rw [faceKey_eq_of_faceSlotOpt hcache hinit ⟨fDss, hvDss, hfsD⟩]
      exact a0_dss_face_keys_match E P0 CD ha0 hpa0 hGeom hDeepTau hPTau j _ hEkSS
    · rw [hAl.2]; dsimp only [onlineAutomatonSchema]; simp only [ha1F, Bool.false_eq_true, ↓reduceIte]
      rw [faceKey_eq_of_faceSlotOpt hcache hinit ⟨fSsoS, hvSso, hfsS⟩]
      unfold mkSSOFace; simp only [hpa0, beq_false_of_ne (by decide : 0 ≠ 1), Bool.false_eq_true, ↓reduceIte]
      have hBnd := owner_mem_bnd E (CD.stepStartPos j)
      have hStepEqNext : CD.stepStartPos j = CD.coreStartPos (finRotate CD.R j) := by
        have := step_end_eq_next_core CD j; rw [hst] at this; exact this
      rw [hGbN] at hVkStepStart hEk1R
      have hEk2L' := hEk2LOf _ hStepEqNext; rw [hGbP] at hEk2L'
      exact a0_sso_face_keys_match hSym f (CD.core j) (CD.core (finRotate CD.R j))
        (D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx)
        hcNe (fun h => hC2NB (h ▸ hBnd)) (fun h => hC1NB (h ▸ hBnd))
        hStepG _ _ _ _ _ _ hVk1 hVk2 hVkStepStart hEkSS hEk1R hEk2L'
  | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
    have hGbN : CD.gbNext j = min tipSig.g 2 := by
      unfold K4CorridorDecomp.gbNext; rw [hst]; dsimp only [K4CorridorStep.gbFromPrev, K4ShellSig.gbL]
      change (if (env.c.a == 1) = true then _ else _) = _; rw [ha0]; simp
    have hGbP : CD.gbPrev (finRotate CD.R j) = min tipSig.g 2 := by
      unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]
      dsimp only [K4CorridorStep.gbToNext, K4ShellSig.gbR]
      change (if (env.c.a == 1) = true then _ else _) = _; rw [ha0]; simp
    rw [hst] at hStepG hAl hA3In hf
    have hEarStream : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarItems env)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
      rw [hA3In.1] at hEarOk; exact hEarOk
    obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hEarStream hA3In.2
    set s1 := DPState.ofShellSig (CD.core_sig j)
    set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    set tipD := DPState.ofShellSig tipSig
    set sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape env.p s1 s2 tipD.g
    set ck := fanB.map fun i => blockCutKind (E.blocks i)
    set pL := cutPairAt E (CD.stepStartPos j)
    set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    set pat := cutPatFromKinds tipD.isLp tipD.gL ck pL pR
    set fDss := mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) sh.ekSS
    have hShapeEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tipD =
        (sh.svT, sh.ekSS, sh.fsBase, sh.bsBase,
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size env.c.e1 env.c.e2 0, tipD.g, 0, sh.gbT, sh.gbT) := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; rw [ite_eq_right (by simp [ha1F])]
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hE; dsimp only at hE
    rw [hShapeEq, ite_eq_right (by simp [ha1F])] at hE
    obtain ⟨_, _, hE1⟩ := option_bind_some_inv hE
    obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_some_inv hE1
    have hNpTail : ∀ x ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1,
        x.tag ≠ tPAD :=
      applyFanCutPat_tag_ne_tPAD env.p.ooCutSep 3 sh.fsBase sh.bsBase pat
        (ear1_fsBase_tag_ne_tPAD env.p s1 s2 tipD.g)
    have hNpAll : ∀ x ∈ fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1,
        x.tag ≠ tPAD := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · dsimp only [fDss]; unfold mkDSSFace
        simp only [hpa0, beq_false_of_ne (by decide : 0 ≠ 1), Bool.false_eq_true, ↓reduceIte]
        exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      · exact hNpTail x hxt
    obtain ⟨hSpEq, hKeyEq⟩ := resolveFaceList_noPad_key_eq hcache hinit hrf hNpAll
    have hSchEq : ((onlineAutomatonSchema env entries).a3EarSlots (CD.core_sig j)
        (CD.core_sig (finRotate CD.R j)) (P0.tauOf (CD.deepRight j)) tipSig ck pL pR).1 =
        (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1).map env.faceSlotOf := by
      dsimp only [onlineAutomatonSchema]; rw [hShapeEq, ite_eq_right (by simp [ha1F])]; exact hSpEq
    dsimp only at hAl; rw [hSchEq] at hAl
    have hTipNLp : tipSig.isLp = false := by
      have hSL := CD.step_len_ok j; rw [hst] at hSL; exact hSL.2.2 ha0
    have hBL : fanB.length = tipSig.g := by
      have hSL := CD.step_len_ok j; rw [hst] at hSL
      rw [hSL.1]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hTipNLp]
    have hTipS : tip ∈ ShellSites D := cd_step_shell_mem CD j (by simp [hst, K4CorridorStep.shellSites])
    have hTipNB : tip ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hTipS
    have hTipC1 : CD.core j ≠ tip := fun h =>
      (shell_step_unique CD).2.2.1 j j (by rw [h]; simp [hst, K4CorridorStep.shellSites])
    have hTipC2 : CD.core (finRotate CD.R j) ≠ tip := fun h =>
      (shell_step_unique CD).2.2.1 _ j (by rw [h]; simp [hst, K4CorridorStep.shellSites])
    have hTipXb : tipSig.xb = 0 := by have := hTipXb0 j; rw [hst] at this; exact this
    have hVkT : witnessVkA0 D E CD tip = sh.svT := by
      rw [witnessVkA0_step_single E CD j hst]
      dsimp only [sh, tipD, DPState.ofShellSig, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape]
      simp [DPState.svStd, hTipXb]
    have hEkSS : antisymmEkOf (rawEkA0 env CD) (CD.core j, CD.core (finRotate CD.R j)) = some (sh.ekSS, 1) := by
      have h := ek_a0_ss E CD hR4 hB0_3 j hC1S hC2S (by simp [isForwardSSEdge, hst])
      unfold stepSSEkA0 at h; rw [hst] at h; simp only [true_and, ↓reduceIte] at h
      dsimp only [sh, s1, s2, tipD, DPState.ofShellSig, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape]
      simp only [Nat.cast_min, Nat.cast_one] at h ⊢
      exact h
    have hEkL : antisymmEkOf (rawEkA0 env CD) (CD.core j, tip) =
        some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_L (.int tipD.g) (.int (min s1.xb 1))
          else ssKeyStd s1 ⟨false, 0, tipD.g, 0, 0⟩, 1) := by
      have h := ek_a0_ss E CD hR4 hB0_3 j hC1S hTipS (by simp [isForwardSSEdge, hst])
      unfold stepSSEkA0 at h; rw [hst] at h
      simp only [hTipC2.symm, and_false, ↓reduceIte, true_and] at h
      dsimp only [s1, tipD, DPState.ofShellSig]
      simp only [Nat.cast_min, Nat.cast_one] at h ⊢
      exact h
    have hEkR : antisymmEkOf (rawEkA0 env CD) (tip, CD.core (finRotate CD.R j)) =
        some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_R (.int tipD.g) (.int (min s2.xb 1))
          else ssKeyStd ⟨false, 0, tipD.g, 0, 0⟩ s2, 1) := by
      have h := ek_a0_ss E CD hR4 hB0_3 j hTipS hC2S (by simp [isForwardSSEdge, hst])
      unfold stepSSEkA0 at h; rw [hst] at h
      simp only [hTipC1.symm, false_and, ↓reduceIte, true_and] at h
      dsimp only [s2, tipD, DPState.ofShellSig]
      simp only [Nat.cast_min, Nat.cast_one] at h ⊢
      exact h
    have hFanSz := sooFanStd_getElem sh.svT ⟨false, 0, tipD.g, 0, 0⟩ s1.gbStd s2.gbStd
      (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
        else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2)))
      (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR) (.int tipD.g)
          (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
        else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd))
      (fun ol => if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_IN (.int tipD.g) (.vtx ol)
        else soKeyStd tSO_in tipD.g ol)
    have hFsSize : sh.fsBase.size = 3 + tipD.g := by
      dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
      rw [Array.size_append]; change 3 + _ = 3 + tipD.g
      exact congrArg (3 + ·) hFanSz.1
    have hBsSize : sh.bsBase.size = tipD.g := by
      dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape; exact hFanSz.2.1
    have hTailLen : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1.length = 3 + tipD.g := by
      rw [(applyFanCutPat_len env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1, hFsSize]
    have hFanFLen : fanF.length = tipD.g := by
      have := congrArg List.length hAl; simp only [List.length_map, List.length_cons, hTailLen] at this; omega
    have hKeyIdx : ∀ (idx : Nat) (h1 : idx < (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).length)
        (h2 : idx < (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1).length),
        env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
          ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF)[idx]'h1)) default =
        (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1)[idx]'h2 := by
      intro idx h1 h2
      have hEq1 := List.getElem_of_eq hAl (i := idx) (by rw [List.length_map]; exact h1)
      rw [List.getElem_map, List.getElem_map] at hEq1
      rw [hEq1]; exact hKeyEq idx h2
    have hG3 : ∀ (t : Nat) (ht : t < 3),
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1[t]'(by omega) =
          sh.fsBase[t]'(by omega) := fun t ht =>
      (applyFanCutPat_getElem env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1 t ht (by omega)
    have hBLtB0 : tipSig.g < (materializeK4SliceCert env pi1 entries).B0 := by
      have := (hFanLt j).2; rw [hst] at this; dsimp only [K4CorridorStep.fanBnds] at this; omega
    have hStepIter : ∀ r (hr : r < fanB.length), fanB[r]'hr = (finRotate _)^[r] (CD.stepStartPos j) := by
      intro r hr; have h := stepFanBnds_getElem CD j r (by rw [hst]; exact hr)
      simp only [hst] at h; exact h
    have hEndPos : (finRotate _)^[tipSig.g] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
      have h := hStepEndIter; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h; rw [hBL] at h; exact h
    have hEkTL : antisymmEkOf (rawEkA0 env CD) (tip, D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx) =
        some (ear1SpokeEk env.p.ees tipD.g 0 (oSharedStd s1.gbStd (min tipD.g 2)), 1) := by
      have h := ek_a0_spoke_single E CD hR4 hB0_3 j hst hBLtB0 0 (Nat.zero_le _)
      dsimp only at h; rw [Function.iterate_zero_apply] at h; exact h
    have hEkTR : antisymmEkOf (rawEkA0 env CD)
        (tip, D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx) =
        some (ear1SpokeEk env.p.ees tipD.g tipD.g (oSharedStd (min tipD.g 2) s2.gbStd), 1) := by
      have h := ek_a0_spoke_single E CD hR4 hB0_3 j hst hBLtB0 tipSig.g (Nat.le_refl _)
      dsimp only at h; rw [hEndPos] at h
      by_cases hg0 : tipSig.g = 0
      · dsimp only [tipD, DPState.ofShellSig]
        simp only [hg0, ↓reduceIte, Nat.zero_min, oSharedStd_zero_right, oSharedStd_zero_left] at h ⊢
        exact h
      · dsimp only [tipD, DPState.ofShellSig]
        simp only [hg0, ↓reduceIte] at h ⊢
        exact h
    rw [hGbN] at hVkStepStart hEk1R
    rw [hGbP] at hVkCoreStartNext
    have hEk2L' := hEk2LOf _ rfl; rw [hGbP] at hEk2L'
    simp only [K4CorridorStep.nonDssFaces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | rfl | hfFan
    · dsimp only
      have h0 := hKeyIdx 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at h0
      rw [h0]; exact a0_dss_face_keys_match E P0 CD ha0 hpa0 hGeom hDeepTau hPTau j _ hEkSS
    · dsimp only
      have h1 := hKeyIdx 1 (by simp) (by simp [hTailLen])
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      rw [h1, hG3 0 (by omega)]
      have h0Eq : sh.fsBase[0]'(by rw [hFsSize]; omega) =
          canonFKey tSSS ⟨s1.svStd, some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_R (.int tipD.g) (.int (min s2.xb 1))
              else ssKeyStd ⟨false, 0, tipD.g, 0, 0⟩ s2), 1⟩
            ⟨sh.svT, some sh.ekSS, -1⟩
            ⟨s2.svStd, some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_L (.int tipD.g) (.int (min s1.xb 1))
              else ssKeyStd s1 ⟨false, 0, tipD.g, 0, 0⟩), 1⟩ := by
        dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
        exact append3_getElem_0 _ _ _ _
      rw [h0Eq]
      obtain ⟨_, _, hV0c2, hV0c0, _, _, _, _⟩ :=
        directed_edge_owners D.normalizedCover f (a := CD.core (finRotate CD.R j)) (b := CD.core j)
          (by rw [hStepG.1]; simp)
      obtain ⟨_, _, hV1t, _, _, _, _, _⟩ :=
        directed_edge_owners D.normalizedCover f (a := tip) (b := CD.core (finRotate CD.R j))
          (by rw [hStepG.1]; simp)
      have hm12 : (tip, CD.core (finRotate CD.R j)) ∈ directedEdges (positiveTriangle f) := by rw [hStepG.1]; simp
      have hm01 : (CD.core j, tip) ∈ directedEdges (positiveTriangle f) := by rw [hStepG.1]; simp
      have hm20 : (CD.core (finRotate CD.R j), CD.core j) ∈ directedEdges (positiveTriangle f) := by rw [hStepG.1]; simp
      exact DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.face_keys_match_of_canonFKey_any (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD))
        f (CD.core j) tip (CD.core (finRotate CD.R j))
        hTipC1 hTipC2.symm hcNe hV0c0 hV1t hV0c2
        (Or.inl (by
          rw [hStepG.1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (h | h | h) <;> simp [h]))
        tSSS _ _ _ hVk1 hVkT hVk2
        (by simp only [hm12, ↓reduceIte, DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches,
              show ((1 : Int) == 0) = false by decide, Bool.false_eq_true]; exact hEkR)
        (by simp only [hm20, ↓reduceIte, DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches,
              show ((-1 : Int) == 0) = false by decide, Bool.false_eq_true]
            have hsw := hSym (CD.core j, CD.core (finRotate CD.R j))
            change antisymmEkOf (rawEkA0 env CD) (CD.core (finRotate CD.R j), CD.core j) = _ at hsw
            rw [hEkSS] at hsw; exact hsw)
        (by simp only [hm01, ↓reduceIte, DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches,
              show ((1 : Int) == 0) = false by decide, Bool.false_eq_true]; exact hEkL)
    · have h2 := hKeyIdx 2 (by simp) (by simp [hTailLen]; omega)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
      rw [h2, hG3 1 (by omega)]
      have hBnd := owner_mem_bnd E (CD.stepStartPos j)
      have hEkTL' : antisymmEkOf (rawEkA0 env CD)
          (tip, D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx) =
          some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
            else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2)), 1) := by
        rw [show ear1SpokeEk env.p.ees tipD.g 0 (oSharedStd s1.gbStd (min tipD.g 2)) =
            (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
              else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2))) by
          unfold ear1SpokeEk; by_cases h1 : env.p.ees = 1 <;> by_cases hg0 : tipD.g = 0 <;> simp [h1, hg0]] at hEkTL
        exact hEkTL
      have h1Eq : sh.fsBase[1]'(by rw [hFsSize]; omega) =
          canonFKey tSSO
            ⟨s1.svStd, some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
              else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2))), -1⟩
            ⟨oSharedStd s1.gbStd (min tipD.g 2), some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_L (.int tipD.g) (.int (min s1.xb 1))
              else ssKeyStd s1 ⟨false, 0, tipD.g, 0, 0⟩), -1⟩
            ⟨sh.svT, some (soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g (oSharedStd s1.gbStd (min tipD.g 2))), 1⟩ := by
        dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
        exact append3_getElem_1 _ _ _ _
      rw [h1Eq]
      exact a0_sso_face_keys_match hSym f (CD.core j) tip
        (D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx)
        hTipC1 (fun h => hTipNB (h ▸ hBnd)) (fun h => hC1NB (h ▸ hBnd))
        hStepG.2.1 _ _ _ _ _ _ hVk1 hVkT hVkStepStart hEkL hEk1R hEkTL'
    · have h3 := hKeyIdx 3 (by simp) (by simp [hTailLen])
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
      rw [h3, hG3 2 (by omega)]
      have hBnd := owner_mem_bnd E (CD.coreStartPos (finRotate CD.R j))
      have hEkTR' : antisymmEkOf (rawEkA0 env CD)
          (tip, D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx) =
          some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR)
              (.int tipD.g) (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
            else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd), 1) := by
        rw [show ear1SpokeEk env.p.ees tipD.g tipD.g (oSharedStd (min tipD.g 2) s2.gbStd) =
            (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR)
                (.int tipD.g) (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
              else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd)) by
          unfold ear1SpokeEk; by_cases h1 : env.p.ees = 1 <;> by_cases hg0 : tipD.g = 0 <;> simp [h1, hg0]] at hEkTR
        exact hEkTR
      have h2Eq : sh.fsBase[2]'(by rw [hFsSize]; omega) =
          canonFKey tSSO
            ⟨sh.svT, some (soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g (oSharedStd (min tipD.g 2) s2.gbStd)), -1⟩
            ⟨oSharedStd (min tipD.g 2) s2.gbStd, some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSS_EAR_R (.int tipD.g) (.int (min s2.xb 1))
              else ssKeyStd ⟨false, 0, tipD.g, 0, 0⟩ s2), -1⟩
            ⟨s2.svStd, some (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR)
                (.int tipD.g) (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
              else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd)), 1⟩ := by
        dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
        exact append3_getElem_2 _ _ _ _
      rw [h2Eq]
      exact a0_sso_face_keys_match hSym f tip (CD.core (finRotate CD.R j))
        (D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx)
        hTipC2.symm (fun h => hC2NB (h ▸ hBnd)) (fun h => hTipNB (h ▸ hBnd))
        hStepG.2.2.1 _ _ _ _ _ _ hVkT hVk2 hVkCoreStartNext hEkR hEkTR' hEk2L'
    · obtain ⟨t, htF, rfl⟩ := List.mem_iff_getElem.mp hfFan
      have htB : t < fanB.length := by dsimp only [tipD, DPState.ofShellSig] at hFanFLen; omega
      have htG : t < tipD.g := by omega
      have hkt : t < (corridorFanBndsAt CD kOdd).length := by rw [← hStepLenEq, hst]; exact htB
      have hkpos : (corridorFanBndsAt CD kOdd)[t]'hkt = fanB[t]'htB := by
        have h := hOddGet t hkt; simp only [hst, K4CorridorStep.fanBnds] at h; exact h
      have htk := hKeyIdx (4 + t) (by simp; omega) (by simp [hTailLen]; omega)
      have hEqF : (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF)[4 + t]'(by simp; omega) = fanF[t]'htF := by
        simp [Nat.add_comm]
      have hEqR : (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1)[4 + t]'(by simp [hTailLen]; omega) =
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1[3 + t]'(by rw [hTailLen]; omega) := by
        have h := List.getElem_cons_succ fDss (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).1
          (i := 3 + t) (h := by simp [hTailLen]; omega)
        simpa only [show (3 + t) + 1 = 4 + t by omega] using h
      rw [hEqF, hEqR] at htk
      rw [htk]
      have hPosIter : (corridorFanBndsAt CD kOdd)[t]'hkt = (finRotate _)^[t] (CD.stepStartPos j) := by
        rw [hkpos]; exact hStepIter t htB
      have hPosNext : finRotate _ ((corridorFanBndsAt CD kOdd)[t]'hkt) =
          (finRotate _)^[t + 1] (CD.stepStartPos j) := by rw [hPosIter, Function.iterate_succ_apply']
      set eL := if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
        else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2))
      set eR := if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR)
          (.int tipD.g) (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
        else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd)
      set inFn := fun ol => if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_IN (.int tipD.g) (.vtx ol)
        else soKeyStd tSO_in tipD.g ol
      have hPatDef : pat = cutPatFromKinds false 0 ck pL pR := by
        dsimp only [pat, cutPatFromKinds]; rw [show tipD.isLp = false from hTipNLp]; rfl
      have hPatEq := cutPat_specs_getD E fanB pL pR (fun i _ => hNoLf i) (by omega)
        (fun r hr => by rw [hStepIter r hr, hStepIter 0 (by omega), Function.iterate_zero_apply])
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply]; rfl)
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply, hBL]; exact congrArg E.cutBit hEndPos.symm)
        t htB
      exact a0_fanFace_match CD hB0_3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD)) hSym
        (fun k' t' ht' => ek_a0_oo E CD hR4 hB0_3 k' t' ht')
        (fun k' t' ht' => by
          rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
          congr 1; by_cases hk0 : k'.val % 2 = 0
          · simp only [hk0, ↓reduceIte]
          · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
        kOdd 3 t hkt (fanF[t]'htF) tip sh.svT ⟨false, 0, tipD.g, 0, 0⟩ s1.gbStd s2.gbStd
        eL eR inFn sh.fsBase sh.bsBase pat env.p.ooCutSep
        (by rw [ite_eq_right hkOddMod, hkOddDiv, hst])
        (by rw [hkpos]; exact hStepG.2.2.2 t htB htF)
        ⟨fun h => hTipNB (h ▸ owner_mem_bnd E _), fun h => hTipNB (h ▸ owner_mem_bnd E _)⟩
        hVkT
        (by rw [hFsSize]; omega) (by rw [hBsSize]; exact htG)
        (by dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
            exact (append3_getElem _ _ _ _ t (hFanSz.1.symm ▸ htG)).trans
              (hFanSz.2.2 t htG (hFanSz.1.symm ▸ htG) (hFanSz.2.1.symm ▸ htG)).1)
        (by dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape
            exact (getD_eq_getElem_of_size _ t tipD.g hFanSz.2.1 htG).trans
              (hFanSz.2.2 t htG (hFanSz.1.symm ▸ htG) (hFanSz.2.1.symm ▸ htG)).2)
        (by rw [witnessVkA0_bnd_at E CD kOdd t hkt]
            simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, DPState.gbStd, s1, tipD])
        (by rw [witnessVkA0_bnd_next E CD ha0 kOdd t hkt]
            have hCorLen : (corridorFanBndsAt CD kOdd).length = tipD.g := by rw [← hStepLenEq, hst]; exact hBL
            by_cases hE : t + 1 = tipD.g
            · rw [ite_eq_right (by omega), ite_eq_left hE, hStartNext, hGbP]; rfl
            · rw [ite_eq_left (by omega), ite_eq_right hE]
              simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, tipD])
        (by rw [hPosIter]
            have h := ek_a0_spoke_single E CD hR4 hB0_3 j hst hBLtB0 t (by omega)
            dsimp only at h; rw [h]; congr 2; unfold ear1SpokeEk
            have hgPos : tipD.g ≠ 0 := by omega
            by_cases h0 : t = 0
            · subst h0; dsimp only [eL, s1, tipD, DPState.ofShellSig] at hgPos ⊢
              by_cases h1 : env.p.ees = 1 <;> simp [h1, hgPos]
            · dsimp only [inFn, tipD, DPState.ofShellSig] at hgPos ⊢
              by_cases h1 : env.p.ees = 1 <;> simp [h1, h0, show t ≠ tipSig.g by omega, hgPos])
        (by rw [hPosNext]
            have h := ek_a0_spoke_single E CD hR4 hB0_3 j hst hBLtB0 (t + 1) (by omega)
            dsimp only at h; rw [h]; congr 2; unfold ear1SpokeEk
            have hgPos : tipD.g ≠ 0 := by omega
            by_cases hE : t + 1 = tipD.g
            · dsimp only [eR, s2, tipD, DPState.ofShellSig] at hgPos hE ⊢
              by_cases h1 : env.p.ees = 1 <;> simp [h1, hE, hgPos]
            · dsimp only [inFn, tipD, DPState.ofShellSig] at hgPos hE ⊢
              by_cases h1 : env.p.ees = 1 <;> simp [h1, hE, hgPos])
        (by by_cases h0 : t = 0
            · rw [ite_eq_left h0]; have := ear1SpokeEk_tag_ne_tOO env.p.ees tipD.g 0 (oSharedStd s1.gbStd (min tipD.g 2))
              unfold ear1SpokeEk at this; dsimp only [eL]
              by_cases h1 : env.p.ees = 1 <;> simp [h1] at this ⊢ <;> exact this
            · rw [ite_eq_right h0]; dsimp only [inFn]
              by_cases h1 : env.p.ees = 1
              · simp only [h1, beq_self_eq_true, ↓reduceIte, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2]; decide
              · simp only [h1, beq_iff_eq, ↓reduceIte, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2]; decide)
        (by by_cases hE : t + 1 = tipD.g
            · rw [ite_eq_left hE]; have := ear1SpokeEk_tag_ne_tOO env.p.ees tipD.g tipD.g (oSharedStd (min tipD.g 2) s2.gbStd)
              unfold ear1SpokeEk at this; dsimp only [eR]
              by_cases h1 : env.p.ees = 1 <;> by_cases hg0 : tipD.g = 0 <;> simp [h1, hg0] at this ⊢ <;> exact this
            · rw [ite_eq_right hE]; dsimp only [inFn]
              by_cases h1 : env.p.ees = 1
              · simp only [h1, beq_self_eq_true, ↓reduceIte, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2]; decide
              · simp only [h1, beq_iff_eq, ↓reduceIte, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2]; decide)
        (by rw [hPatDef, hkpos]; exact hPatEq)
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    rw [hst] at hStepG hAl hA3In hf
    set s1 := DPState.ofShellSig (CD.core_sig j)
    set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    set sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
    set ck := fanB.map fun i => blockCutKind (E.blocks i)
    set pL := cutPairAt E (CD.stepStartPos j)
    set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    set pat := cutPatFromKinds false 0 ck pL pR
    set fDss := mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) sh.ekRoot
    set cutSep := if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
    have hFsSize : sh.fsBase.size = 5 + (gT + gM) := ear2_fsBase_tag_ne_tPAD_len env.p s1 s2 orient gT gM
    have hBsSize : sh.bsBase.size = gT + gM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size env.p s1 s2 (orientTag orient) gT gM
    have hTailLen : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1.length = 5 + (gT + gM) := by
      rw [(applyFanCutPat_len cutSep 5 sh.fsBase sh.bsBase pat).1, hFsSize]
    have hKeyAll : (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).length =
        (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1).length ∧
        ∀ (idx : Nat) (h1 : idx < (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).length)
          (h2 : idx < (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1).length),
          env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
            ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF)[idx]'h1)) default =
          (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1)[idx]'h2 := by
      have hMaxC2 : env.c.maxC2 = true := hA3In.1
      by_cases hFac : (env.p.factoredC6 == 1) = true
      · have hbuild : buildFc6Entries env = some entries := by
          have : (env.c.maxC2 && env.p.factoredC6 == 1) = true := by simp [hMaxC2, hFac]
          rw [ite_eq_left this] at hentSpec; exact hentSpec
        have hCut0 : cutSep = 0 := by simp [cutSep, hFac]
        dsimp only at hA3In; rw [ite_eq_left hFac] at hA3In
        obtain ⟨eIdx, heIdx, hMemFac, hS1, hS2, hOr, hGT, hGM, _, _, _⟩ := hA3In.2
        have hFacStream : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacItems env entries)
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf env entries) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
          rw [hMaxC2] at hEar2Ok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFac, hbuild] at hEar2Ok
          exact hEar2Ok
        obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hFacStream hMemFac
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf at hE; dsimp only at hE
        rw [List.getElem?_eq_getElem heIdx] at hE
        obtain ⟨ent, hEntEq, hE1⟩ := option_bind_some_inv hE
        simp only [Option.some.injEq] at hEntEq; rw [← hEntEq] at hE1
        obtain ⟨⟨fDssIdx, fDssV⟩, hfsD, _⟩ := option_bind_some_inv hE1
        have hEntSh : (entries[eIdx]'heIdx).sh = sh := by
          have h := (buildFc6Entries_mem_spec hbuild (List.getElem_mem heIdx)).2.1
          rw [hS1, hS2, hOr, hGT, hGM] at h; exact h
        obtain ⟨fIdxs, fTot, hrfBase⟩ := buildFc6Entries_fBase_resolve hbuild (List.getElem_mem heIdx)
        rw [hEntSh] at hrfBase
        obtain ⟨hSpBase, hKeyBase⟩ := resolveFaceList_noPad_key_eq hcache hinit hrfBase
          (ear2_fsBase_tag_ne_tPAD env.p s1 s2 orient gT gM)
        have hApp0 : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1 = sh.fsBase.toList := by
          apply List.ext_getElem
          · rw [hTailLen, Array.length_toList, hFsSize]
          · intro idx h1 h2
            by_cases h5 : idx < 5
            · have hG := (applyFanCutPat_getElem cutSep 5 sh.fsBase sh.bsBase pat).1 idx h5 (by omega)
              exact hG.trans (Array.getElem_toList (by omega)).symm
            · have ht : idx - 5 < sh.bsBase.size := by omega
              have hG := ((applyFanCutPat_getElem cutSep 5 sh.fsBase sh.bsBase pat).2 (idx - 5) ht).2 (by omega)
              have hidxEq : 5 + (idx - 5) = idx := by omega
              have hG' : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[idx]'h1 =
                  if cutSep == 0 then sh.fsBase[idx]'(by omega)
                  else renameOOInSOO (sh.fsBase[idx]'(by omega)) (sh.bsBase.getD (idx - 5) default).ek
                    (newOOEk (sh.bsBase.getD (idx - 5) default).ek
                      (pat.specs.getD (idx - 5) (0, 0, 0)).1 cutSep
                      (pat.specs.getD (idx - 5) (0, 0, 0)).2.1
                      (pat.specs.getD (idx - 5) (0, 0, 0)).2.2) := by
                have h2eq : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[5 + (idx - 5)]'(by omega) =
                    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[idx]'h1 := by congr 1
                rw [← h2eq, hG, hCut0]
                have hfb : sh.fsBase[5 + (idx - 5)]'(by omega) = sh.fsBase[idx]'(by omega) := by
                  congr 1
                simp only [BEq.rfl, ↓reduceIte, hfb]
              rw [hG', hCut0]; simp only [BEq.rfl, ↓reduceIte]
              exact (Array.getElem_toList (by omega)).symm
        have hSchEq : ((onlineAutomatonSchema env entries).a3Ear2Slots (CD.core_sig j)
            (CD.core_sig (finRotate CD.R j)) (P0.tauOf (CD.deepRight j)) orient gT gM ck pL pR).1 =
            (fDss :: sh.fsBase.toList).map env.faceSlotOf := by
          dsimp only [onlineAutomatonSchema]; rw [ite_eq_left hFac]
        dsimp only at hAl; rw [hSchEq] at hAl
        have hLenEq : (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).length =
            (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1).length := by
          have := congrArg List.length hAl; simp only [List.length_map] at this
          rw [hApp0]; exact this
        refine ⟨hLenEq, fun idx h1 h2 => ?_⟩
        have hEq1 := List.getElem_of_eq hAl (i := idx) (by rw [List.length_map]; exact h1)
        rw [List.getElem_map, List.getElem_map] at hEq1
        have hRhsEq : (fDss :: sh.fsBase.toList)[idx]'(by rw [← hApp0]; exact h2) =
            (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1)[idx]'h2 := by
          simp only [hApp0]
        rw [hEq1, ← hRhsEq]
        cases idx with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          exact faceKey_eq_of_faceSlotOpt hcache hinit ⟨fDssIdx, fDssV, by
            rw [hS1, hS2, hEntSh] at hfsD; exact hfsD⟩
        | succ k =>
          dsimp only [List.getElem_cons_succ]
          exact hKeyBase k (by
            have hkL : k < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1.length := by
              simp only [List.length_cons] at h2; omega
            rw [hApp0] at hkL
            simpa only [Array.length_toList] using hkL)
      · have hCutEq : cutSep = env.p.ooCutSep := by simp [cutSep, hFac]
        dsimp only at hA3In; rw [ite_eq_right hFac] at hA3In
        have hUnfacStream : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacItems env)
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
          rw [hMaxC2] at hEar2Ok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFac] at hEar2Ok
          exact hEar2Ok
        obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hUnfacStream hA3In.2
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf at hE
        obtain ⟨_, _, hE1⟩ := option_bind_some_inv hE
        obtain ⟨_, _, hE2⟩ := option_bind_some_inv hE1
        obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_some_inv hE2
        have hNpAll : ∀ x ∈ fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1,
            x.tag ≠ tPAD := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · dsimp only [fDss]; unfold mkDSSFace
            simp only [hpa0, beq_false_of_ne (by decide : 0 ≠ 1), Bool.false_eq_true, ↓reduceIte]
            exact canonFKey_tag_ne_tPAD (by decide) _ _ _
          · rw [hCutEq] at hxt
            exact applyFanCutPat_tag_ne_tPAD env.p.ooCutSep 5 sh.fsBase sh.bsBase pat
              (ear2_fsBase_tag_ne_tPAD env.p s1 s2 orient gT gM) x hxt
        have hNpAll' : ∀ x ∈ fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1,
            x.tag ≠ tPAD := by simpa only [hCutEq] using hNpAll
        obtain ⟨hSpEq, hKeyEq⟩ := resolveFaceList_noPad_key_eq hcache hinit hrf hNpAll'
        have hSchEq : ((onlineAutomatonSchema env entries).a3Ear2Slots (CD.core_sig j)
            (CD.core_sig (finRotate CD.R j)) (P0.tauOf (CD.deepRight j)) orient gT gM ck pL pR).1 =
            (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1).map env.faceSlotOf := by
          dsimp only [onlineAutomatonSchema]; rw [ite_eq_right hFac, ← hCutEq]
        dsimp only at hAl; rw [hSchEq] at hAl
        have hLenEq : (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).length =
            (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1).length := by
          have := congrArg List.length hAl; simp only [List.length_map] at this; exact this
        refine ⟨hLenEq, fun idx h1 h2 => ?_⟩
        have hEq1 := List.getElem_of_eq hAl (i := idx) (by rw [List.length_map]; exact h1)
        rw [List.getElem_map, List.getElem_map] at hEq1
        rw [hEq1]
        have hAppEq : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1 =
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1 := by rw [hCutEq]
        have h2' : idx < (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1).length := by
          rw [hAppEq]; exact h2
        have hKE := hKeyEq idx h2'
        have hEl : (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1)[idx]'h2' =
            (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1)[idx]'h2 := by
          have : (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1) =
              (fDss :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1) := congrArg (fDss :: ·) hAppEq
          simp only [this]
        dsimp only [fDss] at hKE ⊢
        change env.faceKeys.getD (env.faceSlotOf ((fDss :: _)[idx]'h2')) default = (fDss :: _)[idx]'h2' at hKE
        rw [hEl] at hKE; exact hKE
    have hFanFLen : fanF.length = gT + gM := by
      have := hKeyAll.1; simp only [List.length_cons, hTailLen] at this; omega
    have hBL : fanB.length = gT + gM := by
      have hSL := CD.step_len_ok j; rw [hst] at hSL; exact hSL
    have hBLtB0 : gT + gM < (materializeK4SliceCert env pi1 entries).B0 := by
      have := (hFanLt j).2; rw [hst] at this; dsimp only [K4CorridorStep.fanBnds] at this; omega
    have hStepIter : ∀ r (hr : r < fanB.length), fanB[r]'hr = (finRotate _)^[r] (CD.stepStartPos j) := by
      intro r hr; have h := stepFanBnds_getElem CD j r (by rw [hst]; exact hr)
      simp only [hst] at h; exact h
    have hEndPos : (finRotate _)^[gT + gM] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
      have h := hStepEndIter; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h; rw [hBL] at h; exact h
    have hG5 : ∀ (t : Nat) (ht : t < 5),
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[t]'(by omega) =
          sh.fsBase[t]'(by omega) := fun t ht =>
      (applyFanCutPat_getElem cutSep 5 sh.fsBase sh.bsBase pat).1 t ht (by omega)
    have hTS : sT ∈ ShellSites D := cd_step_shell_mem CD j (by cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hMS : sM ∈ ShellSites D := cd_step_shell_mem CD j (by cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hTNB : sT ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hTS
    have hMNB : sM ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hMS
    have hTC1 : CD.core j ≠ sT := fun h =>
      (shell_step_unique CD).2.2.1 j j (by rw [h]; cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hMC1 : CD.core j ≠ sM := fun h =>
      (shell_step_unique CD).2.2.1 j j (by rw [h]; cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hTC2 : CD.core (finRotate CD.R j) ≠ sT := fun h =>
      (shell_step_unique CD).2.2.1 _ j (by rw [h]; cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hMC2 : CD.core (finRotate CD.R j) ≠ sM := fun h =>
      (shell_step_unique CD).2.2.1 _ j (by rw [h]; cases orient <;> simp [hst, K4CorridorStep.shellSites])
    have hTM : sT ≠ sM := by
      have hnd := (shell_step_unique CD).2.2.2 j
      rw [hst] at hnd; cases orient <;> simp [K4CorridorStep.shellSites] at hnd
      · exact hnd
      · exact hnd
    have hVkT : witnessVkA0 D E CD sT = sh.svT := by
      rw [(witnessVkA0_step_double E CD j hst).1]; cases orient <;> rfl
    have hVkM : witnessVkA0 D E CD sM = sh.svM := by
      rw [(witnessVkA0_step_double E CD j hst).2]; cases orient <;> rfl
    have hEkRoot : antisymmEkOf (rawEkA0 env CD) (CD.core j, CD.core (finRotate CD.R j)) = some (sh.ekRoot, 1) := by
      have h := ek_a0_ss E CD hR4 hB0_3 j hC1S hC2S (by cases orient <;> simp [isForwardSSEdge, hst])
      unfold stepSSEkA0 at h; rw [hst] at h
      cases orient <;> simp only [true_and, ↓reduceIte] at h ⊢ <;> exact h
    have hPatEq := cutPat_specs_getD E fanB pL pR (fun i _ => hNoLf i) (by omega)
      (fun r hr => by rw [hStepIter r hr, hStepIter 0 (by omega), Function.iterate_zero_apply])
      (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply]; rfl)
      (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply, hBL]; exact congrArg E.cutBit hEndPos.symm)
    have hFanBndEq' : ∀ (k' : Fin (2 * CD.R)) (t' : Nat) (ht' : t' < (corridorFanBndsAt CD k').length),
        fanBndEKeyA0 env CD k' t' =
          newOOEk (mkOO (witnessVkA0 D E CD (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k')[t']'ht')).startIdx))
            (witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate _ ((corridorFanBndsAt CD k')[t']'ht'))).startIdx)))
            (blockCutKind (E.blocks ((corridorFanBndsAt CD k')[t']'ht'))).toNat
            (if k'.val % 2 = 0 then env.p.ooCutSep else
              match CD.step ⟨k'.val / 2, by omega⟩ with
              | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
              | _ => env.p.ooCutSep)
            ((if E.cutBit ((corridorFanBndsAt CD k')[t']'ht') then 1 else 0) -
              (if E.cutBit ((finRotate _).symm ((corridorFanBndsAt CD k')[t']'ht')) then 1 else 0))
            ((if E.cutBit ((corridorFanBndsAt CD k')[t']'ht') then 1 else 0) -
              (if E.cutBit (finRotate _ ((corridorFanBndsAt CD k')[t']'ht')) then 1 else 0)) := fun k' t' ht' => by
      rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
      congr 1; by_cases hk0 : k'.val % 2 = 0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl
    have hCutOdd : cutSep = (if kOdd.val % 2 = 0 then env.p.ooCutSep else
        match CD.step ⟨kOdd.val / 2, by omega⟩ with
        | .doublePocket .. => if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
        | _ => env.p.ooCutSep) := by
      rw [ite_eq_right hkOddMod, hkOddDiv, hst]
    simp only [K4CorridorStep.nonDssFaces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | hfFan
    · dsimp only
      have h0 := hKeyAll.2 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at h0
      rw [h0]
      exact a0_dss_face_keys_match E P0 CD ha0 hpa0 hGeom hDeepTau hPTau j _ hEkRoot
    · -- `f1`
      dsimp only
      have h1 := hKeyAll.2 1 (by simp) (by simp [hTailLen])
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      rw [h1, hG5 0 (by omega)]
      cases orient
      · have hGbN : CD.gbNext j = min gT 2 := by unfold K4CorridorDecomp.gbNext; rw [hst]; rfl
        have hEkMid := ek_a0_ss E CD hR4 hB0_3 j hC1S hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkMid; rw [hst] at hEkMid
        simp only [hMC2.symm, and_false, ↓reduceIte, true_and] at hEkMid
        have hEkM2 := ek_a0_ss E CD hR4 hB0_3 j hMS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkM2; rw [hst] at hEkM2
        simp only [hMC1.symm, hTM.symm, false_and, ↓reduceIte, true_and] at hEkM2
        have hF1Eq : sh.fsBase[0]'(by rw [hFsSize]; omega) =
            canonFKey tSSS
              ⟨s1.svStd, some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gM, 0, 0⟩ s2
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int (min s2.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag t2L) (.int (min s2.xb 1))), 1⟩
              ⟨s2.svStd, some (if env.p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag t2L)
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_MID
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag t2L)), 1⟩
              ⟨sh.svM, some sh.ekRoot, -1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, beq_self_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_0 _ _ _ _ _ _ _
        rw [hF1Eq]
        dsimp only [s1, s2, DPState.ofShellSig] at hEkM2 hEkMid hEkRoot ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEkM2 hEkMid hEkRoot ⊢
        exact a0_sss_face_keys_match hSym f (CD.core j) (CD.core (finRotate CD.R j)) sM
          hcNe hMC2 hMC1 hStepG.1 _ _ _ _ _ _ hVk1 hVk2 hVkM hEkRoot hEkMid hEkM2
      · have hEk1M := ek_a0_ss E CD hR4 hB0_3 j hC1S hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEk1M; rw [hst] at hEk1M
        simp only [hMC2.symm, and_false, ↓reduceIte, true_and] at hEk1M
        have hEkMid := ek_a0_ss E CD hR4 hB0_3 j hMS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkMid; rw [hst] at hEkMid
        simp only [hMC1.symm, hTM.symm, hTC2, false_and, ↓reduceIte, true_and, orientTag] at hEkMid
        have hF1Eq : sh.fsBase[0]'(by rw [hFsSize]; omega) =
            canonFKey tSSS
              ⟨s1.svStd, some (if env.p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag t2R)
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_MID
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag t2R)), 1⟩
              ⟨s2.svStd, some (if env.p.e2es == 0 then ssKeyStd s1 ⟨false, 0, gM, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int (min s1.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag t2R) (.int (min s1.xb 1))), 1⟩
              ⟨sh.svM, some sh.ekRoot, -1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_0 _ _ _ _ _ _ _
        rw [hF1Eq]
        dsimp only [s1, s2, DPState.ofShellSig] at hEk1M hEkMid hEkRoot ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEk1M hEkMid hEkRoot ⊢
        exact a0_sss_face_keys_match hSym f (CD.core j) (CD.core (finRotate CD.R j)) sM
          hcNe hMC2 hMC1 hStepG.1 _ _ _ _ _ _ hVk1 hVk2 hVkM hEkRoot hEk1M hEkMid
    · -- `f2`
      have h2 := hKeyAll.2 2 (by simp) (by simp [hTailLen]; omega)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
      rw [h2, hG5 1 (by omega)]
      cases orient
      · have hEkMid := ek_a0_ss E CD hR4 hB0_3 j hC1S hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkMid; rw [hst] at hEkMid
        simp only [hMC2.symm, and_false, ↓reduceIte, true_and] at hEkMid
        have hEk1T := ek_a0_ss E CD hR4 hB0_3 j hC1S hTS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEk1T; rw [hst] at hEk1T
        simp only [hTC2.symm, hTM, and_false, ↓reduceIte, true_and] at hEk1T
        have hEkTM := ek_a0_ss E CD hR4 hB0_3 j hTS hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkTM; rw [hst] at hEkTM
        simp only [hTC1.symm, false_and, ↓reduceIte, true_and] at hEkTM
        have hF2Eq : sh.fsBase[1]'(by rw [hFsSize]; omega) =
            canonFKey tSSS
              ⟨s1.svStd, some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag t2L)), 1⟩
              ⟨sh.svM, some (if env.p.e2es == 0 then ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int (min s1.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag t2L) (.int (min s1.xb 1))), 1⟩
              ⟨sh.svT, some (if env.p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag t2L)
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_MID
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag t2L)), -1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, beq_self_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_1 _ _ _ _ _ _ _
        rw [hF2Eq]
        dsimp only [s1, DPState.ofShellSig] at hEkMid hEk1T hEkTM ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEkMid hEk1T hEkTM ⊢
        exact a0_sss_face_keys_match hSym f (CD.core j) sM sT
          hMC1 hTM.symm hTC1 hStepG.2.1 _ _ _ _ _ _ hVk1 hVkM hVkT hEkMid hEk1T hEkTM
      · have hEkM2 := ek_a0_ss E CD hR4 hB0_3 j hMS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkM2; rw [hst] at hEkM2
        simp only [hMC1.symm, hTM.symm, hTC2, false_and, ↓reduceIte, true_and, orientTag] at hEkM2
        have hEkMT := ek_a0_ss E CD hR4 hB0_3 j hMS hTS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkMT; rw [hst] at hEkMT
        simp only [hMC1.symm, hTC2.symm, false_and, and_false, ↓reduceIte, true_and] at hEkMT
        have hEkT2 := ek_a0_ss E CD hR4 hB0_3 j hTS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkT2; rw [hst] at hEkT2
        simp only [hTC1.symm, hTM, false_and, ↓reduceIte, true_and] at hEkT2
        have hF2Eq : sh.fsBase[1]'(by rw [hFsSize]; omega) =
            canonFKey tSSS
              ⟨sh.svM, some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int (min s2.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag t2R) (.int (min s2.xb 1))), 1⟩
              ⟨s2.svStd, some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag t2R)), 1⟩
              ⟨sh.svT, some (if env.p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag t2R)
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_MID
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag t2R)), -1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_1 _ _ _ _ _ _ _
        rw [hF2Eq]
        dsimp only [s2, DPState.ofShellSig] at hEkM2 hEkMT hEkT2 ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEkM2 hEkMT hEkT2 ⊢
        exact a0_sss_face_keys_match hSym f sM (CD.core (finRotate CD.R j)) sT
          hMC2.symm hTC2 hTM.symm hStepG.2.1 _ _ _ _ _ _ hVkM hVk2 hVkT hEkM2 hEkMT hEkT2
    · -- `s1f`
      have h3 := hKeyAll.2 3 (by simp) (by simp [hTailLen]; omega)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
      rw [h3, hG5 2 (by omega)]
      have hBnd := owner_mem_bnd E (CD.stepStartPos j)
      cases orient
      · have hGbN : CD.gbNext j = min gT 2 := by unfold K4CorridorDecomp.gbNext; rw [hst]; rfl
        rw [hGbN] at hVkStepStart hEk1R
        have hEk1T := ek_a0_ss E CD hR4 hB0_3 j hC1S hTS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEk1T; rw [hst] at hEk1T
        simp only [hTC2.symm, hTM, and_false, ↓reduceIte, true_and] at hEk1T
        have hEkTL := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 0 (Nat.zero_le _)
        dsimp only at hEkTL; rw [Function.iterate_zero_apply, ear2SpokeEk_T_zero] at hEkTL
        have hS1Eq : sh.fsBase[2]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨s1.svStd, some (if env.p.e2es == 0 then soKeyStd tSO_L gT (oSharedStd s1.gbStd (min gT 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx (oSharedStd s1.gbStd (min gT 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2L) (.vtx (oSharedStd s1.gbStd (min gT 2)))), -1⟩
              ⟨oSharedStd s1.gbStd (min gT 2), some (if env.p.e2es == 0 then ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int (min s1.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag t2L) (.int (min s1.xb 1))), -1⟩
              ⟨sh.svT, some (soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g (oSharedStd s1.gbStd (min gT 2))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, beq_self_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_2 _ _ _ _ _ _ _
        rw [hS1Eq]
        dsimp only [s1, DPState.ofShellSig] at hEk1T hEk1R hEkTL hVkStepStart ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEk1T hEk1R hEkTL ⊢
        exact a0_sso_face_keys_match hSym f (CD.core j) sT
          (D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx)
          hTC1 (fun h => hTNB (h ▸ hBnd)) (fun h => hC1NB (h ▸ hBnd))
          hStepG.2.2.1 _ _ _ _ _ _ hVk1 hVkT hVkStepStart hEk1T hEk1R hEkTL
      · have hGbN : CD.gbNext j = min gM 2 := by unfold K4CorridorDecomp.gbNext; rw [hst]; rfl
        rw [hGbN] at hVkStepStart hEk1R
        have hEk1M := ek_a0_ss E CD hR4 hB0_3 j hC1S hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEk1M; rw [hst] at hEk1M
        simp only [hMC2.symm, and_false, ↓reduceIte, true_and] at hEk1M
        have hEkML := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 0 (Nat.zero_le _)
        dsimp only at hEkML; rw [Function.iterate_zero_apply, ear2SpokeEk_M_zero] at hEkML
        have hS1Eq : sh.fsBase[2]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨s1.svStd, some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM (oSharedStd s1.gbStd (min gM 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx (oSharedStd s1.gbStd (min gM 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2R) (.vtx (oSharedStd s1.gbStd (min gM 2)))), -1⟩
              ⟨oSharedStd s1.gbStd (min gM 2), some (if env.p.e2es == 0 then ssKeyStd s1 ⟨false, 0, gM, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int (min s1.xb 1))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag t2R) (.int (min s1.xb 1))), -1⟩
              ⟨sh.svM, some (soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g (oSharedStd s1.gbStd (min gM 2))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_2 _ _ _ _ _ _ _
        rw [hS1Eq]
        dsimp only [s1, DPState.ofShellSig] at hEk1M hEk1R hEkML hVkStepStart ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEk1M hEk1R hEkML ⊢
        exact a0_sso_face_keys_match hSym f (CD.core j) sM
          (D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx)
          hMC1 (fun h => hMNB (h ▸ hBnd)) (fun h => hC1NB (h ▸ hBnd))
          hStepG.2.2.1 _ _ _ _ _ _ hVk1 hVkM hVkStepStart hEk1M hEk1R hEkML
    · -- `s2f`
      have h4 := hKeyAll.2 4 (by simp) (by simp [hTailLen]; omega)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h4
      rw [h4, hG5 3 (by omega)]
      cases orient
      · have hBnd := owner_mem_bnd E ((finRotate _)^[gT] (CD.stepStartPos j))
        have hEkTM := ek_a0_ss E CD hR4 hB0_3 j hTS hMS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkTM; rw [hst] at hEkTM
        simp only [hTC1.symm, false_and, ↓reduceIte, true_and] at hEkTM
        have hEkTR := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 gT (Nat.le_refl _)
        dsimp only at hEkTR; rw [Nat.zero_add, ear2SpokeEk_T_end _ _ _ _ (by omega)] at hEkTR
        simp only [show gT ≠ 0 by omega, ↓reduceIte] at hEkTR
        have hEkML := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 0 (Nat.zero_le _)
        dsimp only at hEkML; rw [show gT + 0 = gT by omega, ear2SpokeEk_M_zero] at hEkML
        have hVkM0 : witnessVkA0 D E CD
            (D.boundary.owner (E.blocks ((finRotate _)^[gT] (CD.stepStartPos j))).startIdx) =
            oSharedStd (min gT 2) (min gM 2) := by
          by_cases hgm : gM = 0
          · have hEnd : (finRotate _)^[gT] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
              simpa [hgm] using hEndPos
            have hGbP : CD.gbPrev (finRotate CD.R j) = 0 := by
              unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]
              simp [K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.gb2, hgm]
            rw [hEnd, hVkCoreStartNext, hGbP]; simp [oSharedStd, hgm]
          · have hkt : gT < (corridorFanBndsAt CD kOdd).length := by
              rw [← hStepLenEq, hst]; dsimp only [K4CorridorStep.fanBnds]; rw [hBL]; omega
            have hpos : (corridorFanBndsAt CD kOdd)[gT]'hkt = (finRotate _)^[gT] (CD.stepStartPos j) := by
              rw [hOddGet gT hkt]; simp only [hst, K4CorridorStep.fanBnds]; exact hStepIter gT (by rw [hBL]; omega)
            rw [← hpos, witnessVkA0_bnd_at E CD kOdd gT hkt]
            simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, show gT ≠ 0 by omega]
        have hS2Eq : sh.fsBase[3]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨sh.svT, some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM (oSharedStd (min gT 2) (min gM 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx (oSharedStd (min gT 2) (min gM 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2L) (.vtx (oSharedStd (min gT 2) (min gM 2)))), -1⟩
              ⟨oSharedStd (min gT 2) (min gM 2), some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag t2L)), -1⟩
              ⟨sh.svM, some (if env.p.e2es == 0 then soKeyStd tSO_R gT (oSharedStd (min gT 2) (min gM 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx (oSharedStd (min gT 2) (min gM 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2L) (.vtx (oSharedStd (min gT 2) (min gM 2)))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, beq_self_eq_true, ↓reduceIte]
          exact append5_getElem_3 _ _ _ _ _ _ _
        rw [hS2Eq]
        exact a0_sso_face_keys_match hSym f sT sM
          (D.boundary.owner (E.blocks ((finRotate _)^[gT] (CD.stepStartPos j))).startIdx)
          hTM (fun h => hMNB (h ▸ hBnd)) (fun h => hTNB (h ▸ hBnd))
          hStepG.2.2.2.1 _ _ _ _ _ _ hVkT hVkM hVkM0 hEkTM hEkTR hEkML
      · have hBnd := owner_mem_bnd E ((finRotate _)^[gM] (CD.stepStartPos j))
        have hEkMT := ek_a0_ss E CD hR4 hB0_3 j hMS hTS (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkMT; rw [hst] at hEkMT
        simp only [hMC1.symm, hTC2.symm, false_and, and_false, ↓reduceIte, true_and] at hEkMT
        have hEkMR := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 gM (Nat.le_refl _)
        dsimp only at hEkMR; rw [ear2SpokeEk_M_end] at hEkMR
        have hEkMR' : antisymmEkOf (rawEkA0 env CD)
            (sM, D.boundary.owner (E.blocks ((finRotate _)^[gM] (CD.stepStartPos j))).startIdx) =
            some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM (oSharedStd (min gM 2) (min gT 2))
              else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx (oSharedStd (min gM 2) (min gT 2)))
              else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2R) (.vtx (oSharedStd (min gM 2) (min gT 2))), 1) := by
          rw [Nat.zero_add] at hEkMR
          by_cases hgm : gM = 0
          · subst hgm; simp only [beq_self_eq_true, ↓reduceIte, orientTag,
              show min (0 : Nat) 2 = 0 by decide, oSharedStd_zero_left, oSharedStd_zero_right] at hEkMR ⊢
            exact hEkMR
          · simp only [hgm, ↓reduceIte, orientTag] at hEkMR ⊢; exact hEkMR
        have hEkTL := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 0 (Nat.zero_le _)
        dsimp only at hEkTL; rw [show gM + 0 = gM by omega, ear2SpokeEk_T_zero] at hEkTL
        have hVkM0 : witnessVkA0 D E CD
            (D.boundary.owner (E.blocks ((finRotate _)^[gM] (CD.stepStartPos j))).startIdx) =
            oSharedStd (min gM 2) (min gT 2) := by
          have hkt : gM < (corridorFanBndsAt CD kOdd).length := by
            rw [← hStepLenEq, hst]; dsimp only [K4CorridorStep.fanBnds]; rw [hBL]; have := hgT; omega
          have hpos : (corridorFanBndsAt CD kOdd)[gM]'hkt = (finRotate _)^[gM] (CD.stepStartPos j) := by
            rw [hOddGet gM hkt]; simp only [hst, K4CorridorStep.fanBnds]; exact hStepIter gM (by rw [hBL]; have := hgT; omega)
          rw [← hpos, witnessVkA0_bnd_at E CD kOdd gM hkt]
          by_cases hgm : gM = 0 <;> simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hgm, oSharedStd_zero_left, oSharedStd_zero_right]
        have hS2Eq : sh.fsBase[3]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨sh.svM, some (if env.p.e2es == 0 then soKeyStd tSO_L gT (oSharedStd (min gM 2) (min gT 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx (oSharedStd (min gM 2) (min gT 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2R) (.vtx (oSharedStd (min gM 2) (min gT 2)))), -1⟩
              ⟨oSharedStd (min gM 2) (min gT 2), some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 tSS_EAR2_TM
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag t2R)), -1⟩
              ⟨sh.svT, some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM (oSharedStd (min gM 2) (min gT 2))
                else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx (oSharedStd (min gM 2) (min gT 2)))
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2R) (.vtx (oSharedStd (min gM 2) (min gT 2)))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact append5_getElem_3 _ _ _ _ _ _ _
        rw [hS2Eq]
        exact a0_sso_face_keys_match hSym f sM sT
          (D.boundary.owner (E.blocks ((finRotate _)^[gM] (CD.stepStartPos j))).startIdx)
          hTM.symm (fun h => hTNB (h ▸ hBnd)) (fun h => hMNB (h ▸ hBnd))
          hStepG.2.2.2.1 _ _ _ _ _ _ hVkM hVkT hVkM0 hEkMT hEkMR' hEkTL
    · -- `s3f`
      have h5 := hKeyAll.2 5 (by simp) (by simp [hTailLen])
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h5
      rw [h5, hG5 4 (by omega)]
      have hBnd := owner_mem_bnd E (CD.coreStartPos (finRotate CD.R j))
      cases orient
      · have hGbP : CD.gbPrev (finRotate CD.R j) = min gM 2 := by
          unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]
          simp [K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.gb2]
        rw [hGbP] at hVkCoreStartNext
        have hEk2L' := hEk2LOf _ rfl; rw [hGbP] at hEk2L'
        have hEkM2 := ek_a0_ss E CD hR4 hB0_3 j hMS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkM2; rw [hst] at hEkM2
        simp only [hMC1.symm, hTM.symm, false_and, ↓reduceIte, true_and] at hEkM2
        have hEkMR := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 gM (Nat.le_refl _)
        dsimp only at hEkMR; rw [hEndPos, ear2SpokeEk_M_end] at hEkMR
        have hEkMR' : antisymmEkOf (rawEkA0 env CD)
            (sM, D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx) =
            some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM (oSharedStd (min gM 2) s2.gbStd)
              else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx (oSharedStd (min gM 2) s2.gbStd))
              else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2L) (.vtx (oSharedStd (min gM 2) s2.gbStd)), 1) := by
          by_cases hgm : gM = 0
          · subst hgm; simp only [beq_self_eq_true, ↓reduceIte, orientTag,
              show min (0 : Nat) 2 = 0 by decide, oSharedStd_zero_left, oSharedStd_zero_right] at hEkMR ⊢
            exact hEkMR
          · simp only [hgm, ↓reduceIte, orientTag] at hEkMR ⊢; exact hEkMR
        have hS3Eq : sh.fsBase[4]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨sh.svM, some (soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g (oSharedStd (min gM 2) s2.gbStd)), -1⟩
              ⟨oSharedStd (min gM 2) s2.gbStd,
                some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gM, 0, 0⟩ s2
                      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_MW (.int (min s2.xb 1))
                      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag t2L) (.int (min s2.xb 1))), -1⟩
              ⟨s2.svStd,
                some (if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM (oSharedStd (min gM 2) s2.gbStd)
                      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx (oSharedStd (min gM 2) s2.gbStd))
                      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2L) (.vtx (oSharedStd (min gM 2) s2.gbStd))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, beq_self_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_4 _ _ _ _ _ _ _
        rw [hS3Eq]
        dsimp only [s2, DPState.ofShellSig] at hEkM2 hEkMR' hEk2L' hVkCoreStartNext ⊢
        simp only [orientTag, Nat.cast_min, Nat.cast_one] at hEkM2 hEkMR' hEk2L' ⊢
        exact a0_sso_face_keys_match hSym f sM (CD.core (finRotate CD.R j))
          (D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx)
          hMC2.symm (fun h => hC2NB (h ▸ hBnd)) (fun h => hMNB (h ▸ hBnd))
          hStepG.2.2.2.2.1 _ _ _ _ _ _ hVkM hVk2 hVkCoreStartNext hEkM2 hEkMR' hEk2L'
      · have hGbP : CD.gbPrev (finRotate CD.R j) = min gT 2 := by
          unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]; rfl
        rw [hGbP] at hVkCoreStartNext
        have hEk2L' := hEk2LOf _ rfl; rw [hGbP] at hEk2L'
        have hEkT2 := ek_a0_ss E CD hR4 hB0_3 j hTS hC2S (by simp [isForwardSSEdge, hst])
        unfold stepSSEkA0 at hEkT2; rw [hst] at hEkT2
        simp only [hTC1.symm, hTM, false_and, ↓reduceIte, true_and] at hEkT2
        have hEkTR := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 gT (Nat.le_refl _)
        dsimp only at hEkTR; rw [Nat.add_comm gM gT, hEndPos, ear2SpokeEk_T_end _ _ _ _ (by omega)] at hEkTR
        simp only [show gT ≠ 0 by omega, ↓reduceIte] at hEkTR
        have hS3Eq : sh.fsBase[4]'(by rw [hFsSize]; omega) =
            canonFKey tSSO
              ⟨sh.svT, some (soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g (oSharedStd (min gT 2) s2.gbStd)), -1⟩
              ⟨oSharedStd (min gT 2) s2.gbStd,
                some (if env.p.e2es == 0 then ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2
                      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSS_EAR2_TW (.int (min s2.xb 1))
                      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag t2R) (.int (min s2.xb 1))), -1⟩
              ⟨s2.svStd,
                some (if env.p.e2es == 0 then soKeyStd tSO_R gT (oSharedStd (min gT 2) s2.gbStd)
                      else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx (oSharedStd (min gT 2) s2.gbStd))
                      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2R) (.vtx (oSharedStd (min gT 2) s2.gbStd))), 1⟩ := by
          dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape
          simp only [orientTag, show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.cast_min, Nat.cast_one]
          exact append5_getElem_4 _ _ _ _ _ _ _
        rw [hS3Eq]
        dsimp only [s2, DPState.ofShellSig] at hEkT2 hEkTR hEk2L' hVkCoreStartNext ⊢
        simp only [Nat.cast_min, Nat.cast_one] at hEkT2 hEkTR hEk2L' ⊢
        exact a0_sso_face_keys_match hSym f sT (CD.core (finRotate CD.R j))
          (D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx)
          hTC2.symm (fun h => hC2NB (h ▸ hBnd)) (fun h => hTNB (h ▸ hBnd))
          hStepG.2.2.2.2.1 _ _ _ _ _ _ hVkT hVk2 hVkCoreStartNext hEkT2 hEkTR hEk2L'
    · -- `fanF[t]` (both `.left2L` and `.right2R`, both sub-fans!)
      obtain ⟨t, htF, rfl⟩ := List.mem_iff_getElem.mp hfFan
      have htB : t < fanB.length := by omega
      have hkt : t < (corridorFanBndsAt CD kOdd).length := by rw [← hStepLenEq, hst]; exact htB
      have hkpos : (corridorFanBndsAt CD kOdd)[t]'hkt = fanB[t]'htB := by
        have h := hOddGet t hkt; simp only [hst, K4CorridorStep.fanBnds] at h; exact h
      have htk := hKeyAll.2 (6 + t) (by simp; omega) (by simp [hTailLen]; omega)
      have hEqF : (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF)[6 + t]'(by simp; omega) = fanF[t]'htF := by
        simp [Nat.add_comm]
      rw [hEqF] at htk
      rw [htk]
      have hPosIter : (corridorFanBndsAt CD kOdd)[t]'hkt = (finRotate _)^[t] (CD.stepStartPos j) := by
        rw [hkpos]; exact hStepIter t htB
      have hPosNext : finRotate _ ((corridorFanBndsAt CD kOdd)[t]'hkt) =
          (finRotate _)^[t + 1] (CD.stepStartPos j) := by rw [hPosIter, Function.iterate_succ_apply']
      have hPatT := hPatEq t htB
      have hCorLen : (corridorFanBndsAt CD kOdd).length = gT + gM := by rw [← hStepLenEq, hst]; exact hBL
      -- Dispatch on `orient` and sub-fan index (`t < g1` vs `g1 ≤ t`)
      cases orient
      · have hFanDir := hStepG.2.2.2.2.2 t htB htF
        by_cases hsub : t < gT
        · set o1 := oSharedStd s1.gbStd (min gT 2)
          set o2 := oSharedStd (min gT 2) (min gM 2)
          set eTL := if env.p.e2es == 0 then soKeyStd tSO_L gT o1
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o1)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2L) (.vtx o1)
          set eTR := if env.p.e2es == 0 then soKeyStd tSO_R gT o2
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o2)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2L) (.vtx o2)
          set inT := fun ol => if env.p.e2es == 0 then soKeyStd tSO_in gT ol
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
          have hLT := buildEar2Shape_L_T_get env.p s1 s2 gT gM t hsub (by dsimp only [sh, orientTag] at hFsSize; rw [hFsSize]; omega)
          dsimp only
          have hCons1 : ∀ (x : FKey) (xs : List FKey) (hx : 5 + t < xs.length),
              (x :: xs)[6 + t]'(by simp; omega) = xs[5 + t]'hx := fun x xs hx => by
            have h : (x :: xs)[6 + t]'(by simp; omega) = (x :: xs)[(5 + t) + 1]'(by simp; omega) := by
              congr 1; omega
            exact h.trans rfl
          rw [hCons1 fDss _ (by omega)]
          exact a0_fanFace_match CD hB0_3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD)) hSym
            (fun k' t' ht' => ek_a0_oo E CD hR4 hB0_3 k' t' ht')
            (fun k' t' ht' => by
              rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
              congr 1; by_cases hk0 : k'.val % 2 = 0
              · simp only [hk0, ↓reduceIte]
              · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
            kOdd 5 t hkt (fanF[t]'htF) sT sh.svT ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2)
            eTL eTR inT sh.fsBase sh.bsBase pat cutSep (by rw [ite_eq_right hkOddMod, hkOddDiv, hst])
            (by rw [hkpos]; simp only [hsub, ↓reduceIte] at hFanDir; exact hFanDir)
            ⟨fun h => hTNB (h ▸ owner_mem_bnd E _), fun h => hTNB (h ▸ owner_mem_bnd E _)⟩
            hVkT (by rw [hFsSize]; omega) (by rw [hBsSize]; omega)
            hLT.1 hLT.2
            (by rw [witnessVkA0_bnd_at E CD kOdd t hkt]; simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hsub, s1])
            (by rw [witnessVkA0_bnd_next E CD ha0 kOdd t hkt]
                by_cases hE : t + 1 = gT
                · by_cases hgm : gM = 0
                  · rw [ite_eq_right (by omega), ite_eq_left hE, hStartNext]
                    have hGbP : CD.gbPrev (finRotate CD.R j) = 0 := by
                      unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]
                      simp [K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.gb2, hgm]
                    rw [hGbP]; simp [oSharedStd, hgm]
                  · rw [ite_eq_left (by omega), ite_eq_left hE]
                    simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hE, show gT ≠ 0 by omega]
                · rw [ite_eq_left (by omega), ite_eq_right hE]
                  simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, show t + 1 < gT by omega])
            (by rw [hPosIter]; have h := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 t (by omega)
                dsimp only at h; rw [Nat.zero_add] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases h0 : t = 0
                · subst h0
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, eTL, o1, s1]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, eTL, o1, orientTag, s1]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, h0, inT, show t ≠ gT by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, h0, inT, show t ≠ gT by omega, orientTag])
            (by rw [hPosNext]; have h := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 (t + 1) (by omega)
                dsimp only at h; rw [Nat.zero_add] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases hE : t + 1 = gT
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, eTR, o2, show gT ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, eTR, o2, orientTag, show gT ≠ 0 by omega]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, inT]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, inT, orientTag])
            (by by_cases h0 : t = 0
                · rw [ite_eq_left h0]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2L false gT 0 o1
                  unfold ear2SpokeEk at this; simpa [eTL] using this
                · rw [ite_eq_right h0]; dsimp only [inT]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_TIN, tOO])
            (by by_cases hE : t + 1 = gT
                · rw [ite_eq_left hE]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2L false gT gT o2
                  unfold ear2SpokeEk at this; simpa [eTR, show gT ≠ 0 by omega] using this
                · rw [ite_eq_right hE]; dsimp only [inT]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_TIN, tOO])
            (by rw [hkpos]; exact hPatT)
        · set u := t - gT
          have hu : u < gM := by omega
          set o2 := oSharedStd (min gT 2) (min gM 2)
          set o3 := oSharedStd (min gM 2) s2.gbStd
          set eML := if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o2
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o2)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2L) (.vtx o2)
          set eMR := if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o3
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o3)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2L) (.vtx o3)
          set inM := fun ol => if env.p.e2es == 0 then soKeyStd tSO_in gM ol
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2L) (.vtx ol)
          have hLM := buildEar2Shape_L_M_get env.p s1 s2 gT gM u hu (by dsimp only [sh, orientTag] at hFsSize; rw [hFsSize]; omega)
          have hPatU : (⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gT pat.specs.size⟩ : CutPat).specs.getD u (0, 0, 0) =
              pat.specs.getD t (0, 0, 0) := by
            rw [cutPat_extract_getD, show gT + u = t by omega]
          have hRes := a0_fanFace_match_off CD hB0_3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD)) hSym
            (fun k' t' ht' => ek_a0_oo E CD hR4 hB0_3 k' t' ht')
            (fun k' t' ht' => by
              rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
              congr 1; by_cases hk0 : k'.val % 2 = 0
              · simp only [hk0, ↓reduceIte]
              · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
            kOdd gT (5 + gT) u (by omega) (fanF[t]'htF) sM sh.svM ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd
            eML eMR inM sh.fsBase (sh.bsBase.extract gT sh.bsBase.size)
            ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gT pat.specs.size⟩ cutSep (by rw [ite_eq_right hkOddMod, hkOddDiv, hst])
            (by have hposEq : (corridorFanBndsAt CD kOdd)[gT + u]'(by omega) = fanB[t]'htB := by
                  rw [← hkpos]; congr 1; omega
                rw [hposEq]; simp only [hsub, ↓reduceIte] at hFanDir; exact hFanDir)
            ⟨fun h => hMNB (h ▸ owner_mem_bnd E _), fun h => hMNB (h ▸ owner_mem_bnd E _)⟩
            hVkM (by rw [hFsSize]; omega) (by rw [Array.size_extract, hBsSize]; omega)
            hLM.1 hLM.2
            (by have hIdx : gT + u = t := by omega
                simp only [hIdx]; rw [witnessVkA0_bnd_at E CD kOdd t hkt]
                by_cases hu0 : u = 0
                · simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hu0, show gT ≠ 0 by omega, show t = gT by omega]
                · simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hu0, show t ≠ 0 by omega, show ¬ t < gT by omega, show t ≠ gT by omega, show t - gT = u by omega])
            (by have hIdx : gT + u = t := by omega
                simp only [hIdx]; rw [witnessVkA0_bnd_next E CD ha0 kOdd t hkt]
                by_cases hE : u + 1 = gM
                · rw [ite_eq_right (by omega), ite_eq_left hE, hStartNext]
                  have hGbP : CD.gbPrev (finRotate CD.R j) = min gM 2 := by
                    unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]; rfl
                  rw [hGbP]
                · rw [ite_eq_left (by omega), ite_eq_right hE]
                  simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, show ¬ t + 1 < gT by omega,
                    show t + 1 ≠ gT by omega, show t + 1 - gT = u + 1 by omega])
            (by have hIdx : gT + u = t := by omega
                simp only [hIdx]; rw [hPosIter]; have h := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 u (by omega)
                dsimp only at h; rw [show gT + u = t by omega] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases h0 : u = 0
                · by_cases e0 : env.p.e2es = 0
                  · simp [h0, e0, eML, o2, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [h0, e0, e1, eML, o2, show gM ≠ 0 by omega, orientTag]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, h0, inM, show u ≠ gM by omega, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, h0, inM, show u ≠ gM by omega, show gM ≠ 0 by omega, orientTag])
            (by have hIdx : gT + u = t := by omega
                simp only [hIdx]; rw [hPosNext]; have h := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 (u + 1) (by omega)
                dsimp only at h; rw [show gT + (u + 1) = t + 1 by omega] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases hE : u + 1 = gM
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, eMR, o3, show gM ≠ 0 by omega, s2]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, eMR, o3, show gM ≠ 0 by omega, orientTag, s2]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, inM, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, inM, show gM ≠ 0 by omega, orientTag])
            (by by_cases h0 : u = 0
                · rw [ite_eq_left h0]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2L true gM 0 o2
                  unfold ear2SpokeEk at this; simpa [eML, show gM ≠ 0 by omega] using this
                · rw [ite_eq_right h0]; dsimp only [inM]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_MIN, tOO])
            (by by_cases hE : u + 1 = gM
                · rw [ite_eq_left hE]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2L true gM gM o3
                  unfold ear2SpokeEk at this; simpa [eMR, show gM ≠ 0 by omega] using this
                · rw [ite_eq_right hE]; dsimp only [inM]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_MIN, tOO])
            (by have hIdx : gT + u = t := by omega
                simp only [hIdx, hPatU, hkpos]; exact hPatT)
          have hShift : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[5 + t]'(by omega) =
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep (5 + gT) sh.fsBase (sh.bsBase.extract gT sh.bsBase.size)
                ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gT pat.specs.size⟩).1[(5 + gT) + u]'(by
                rw [(applyFanCutPat_len cutSep (5 + gT) _ _ _).1, hFsSize]; omega) := by
            have h := applyFanCutPat_extract_getElem cutSep 5 gT u sh.fsBase sh.bsBase pat
              (by rw [hBsSize]; omega) (by rw [hFsSize]; omega)
            have htEq : gT + u = t := by omega
            simpa only [htEq] using h
          dsimp only
          have hCons : ∀ (x : FKey) (xs : List FKey) (hx : 5 + t < xs.length),
              (x :: xs)[6 + t]'(by simp; omega) = xs[5 + t]'hx := fun x xs hx => by
            have h : (x :: xs)[6 + t]'(by simp; omega) = (x :: xs)[(5 + t) + 1]'(by simp; omega) := by
              congr 1; omega
            exact h.trans rfl
          rw [hCons fDss _ (by omega), hShift]
          exact hRes
      · have hFanDir := hStepG.2.2.2.2.2 t htB htF
        by_cases hsub : t < gM
        · set o1 := oSharedStd s1.gbStd (min gM 2)
          set o2 := oSharedStd (min gM 2) (min gT 2)
          set eML := if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o1
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o1)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag t2R) (.vtx o1)
          set eMR := if env.p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o2
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o2)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag t2R) (.vtx o2)
          set inM := fun ol => if env.p.e2es == 0 then soKeyStd tSO_in gM ol
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_MIN (.vtx ol)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
          have hRM := buildEar2Shape_R_M_get env.p s1 s2 gT gM t hsub (by dsimp only [sh, orientTag] at hFsSize; rw [hFsSize]; omega)
          dsimp only
          have hCons3 : ∀ (x : FKey) (xs : List FKey) (hx : 5 + t < xs.length),
              (x :: xs)[6 + t]'(by simp; omega) = xs[5 + t]'hx := fun x xs hx => by
            have h : (x :: xs)[6 + t]'(by simp; omega) = (x :: xs)[(5 + t) + 1]'(by simp; omega) := by
              congr 1; omega
            exact h.trans rfl
          rw [hCons3 fDss _ (by omega)]
          exact a0_fanFace_match CD hB0_3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD)) hSym
            (fun k' t' ht' => ek_a0_oo E CD hR4 hB0_3 k' t' ht')
            (fun k' t' ht' => by
              rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
              congr 1; by_cases hk0 : k'.val % 2 = 0
              · simp only [hk0, ↓reduceIte]
              · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
            kOdd 5 t hkt (fanF[t]'htF) sM sh.svM ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2)
            eML eMR inM sh.fsBase sh.bsBase pat cutSep (by rw [ite_eq_right hkOddMod, hkOddDiv, hst])
            (by rw [hkpos]; simp only [hsub, ↓reduceIte] at hFanDir; exact hFanDir)
            ⟨fun h => hMNB (h ▸ owner_mem_bnd E _), fun h => hMNB (h ▸ owner_mem_bnd E _)⟩
            hVkM (by rw [hFsSize]; omega) (by rw [hBsSize]; omega)
            hRM.1 hRM.2
            (by rw [witnessVkA0_bnd_at E CD kOdd t hkt]; simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hsub, s1])
            (by rw [witnessVkA0_bnd_next E CD ha0 kOdd t hkt]
                by_cases hE : t + 1 = gM
                · rw [ite_eq_left (by omega), ite_eq_left hE]
                  simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hE, show gM ≠ 0 by omega]
                · rw [ite_eq_left (by omega), ite_eq_right hE]
                  simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, show t + 1 < gM by omega])
            (by rw [hPosIter]; have h := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 t (by omega)
                dsimp only at h; rw [Nat.zero_add] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases h0 : t = 0
                · subst h0
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, eML, o1, show gM ≠ 0 by omega, s1]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, eML, o1, show gM ≠ 0 by omega, orientTag, s1]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, h0, inM, show t ≠ gM by omega, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, h0, inM, show t ≠ gM by omega, show gM ≠ 0 by omega, orientTag])
            (by rw [hPosNext]; have h := ek_a0_spoke_double_M E CD hR4 hB0_3 j hst hBLtB0 (t + 1) (by omega)
                dsimp only at h; rw [Nat.zero_add] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases hE : t + 1 = gM
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, eMR, o2, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, eMR, o2, show gM ≠ 0 by omega, orientTag]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, inM, show gM ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, inM, show gM ≠ 0 by omega, orientTag])
            (by by_cases h0 : t = 0
                · rw [ite_eq_left h0]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2R true gM 0 o1
                  unfold ear2SpokeEk at this; simpa [eML, show gM ≠ 0 by omega] using this
                · rw [ite_eq_right h0]; dsimp only [inM]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_MIN, tOO])
            (by by_cases hE : t + 1 = gM
                · rw [ite_eq_left hE]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2R true gM gM o2
                  unfold ear2SpokeEk at this; simpa [eMR, show gM ≠ 0 by omega] using this
                · rw [ite_eq_right hE]; dsimp only [inM]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_MIN, tOO])
            (by rw [hkpos]; exact hPatT)
        · set u := t - gM
          have hu : u < gT := by omega
          set o2 := oSharedStd (min gM 2) (min gT 2)
          set o3 := oSharedStd (min gT 2) s2.gbStd
          set eTL := if env.p.e2es == 0 then soKeyStd tSO_L gT o2
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TL (.vtx o2)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag t2R) (.vtx o2)
          set eTR := if env.p.e2es == 0 then soKeyStd tSO_R gT o3
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TR (.vtx o3)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag t2R) (.vtx o3)
          set inT := fun ol => if env.p.e2es == 0 then soKeyStd tSO_in gT ol
            else if env.p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tSO_EAR2_TIN (.vtx ol)
            else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag t2R) (.vtx ol)
          have hRT := buildEar2Shape_R_T_get env.p s1 s2 gT gM u hu (by dsimp only [sh, orientTag] at hFsSize; rw [hFsSize]; omega)
          have hPatU : (⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gM pat.specs.size⟩ : CutPat).specs.getD u (0, 0, 0) =
              pat.specs.getD t (0, 0, 0) := by
            rw [cutPat_extract_getD, show gM + u = t by omega]
          have hRes := a0_fanFace_match_off CD hB0_3 (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD)) hSym
            (fun k' t' ht' => ek_a0_oo E CD hR4 hB0_3 k' t' ht')
            (fun k' t' ht' => by
              rw [fanBndEKeyA0_eq_newOOEk E CD ha0 k' t' ht']
              congr 1; by_cases hk0 : k'.val % 2 = 0
              · simp only [hk0, ↓reduceIte]
              · simp only [hk0, ↓reduceIte]; cases CD.step ⟨k'.val / 2, by omega⟩ <;> rfl)
            kOdd gM (5 + gM) u (by omega) (fanF[t]'htF) sT sh.svT ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd
            eTL eTR inT sh.fsBase (sh.bsBase.extract gM sh.bsBase.size)
            ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gM pat.specs.size⟩ cutSep (by rw [ite_eq_right hkOddMod, hkOddDiv, hst])
            (by have hposEq : (corridorFanBndsAt CD kOdd)[gM + u]'(by omega) = fanB[t]'htB := by
                  rw [← hkpos]; congr 1; omega
                rw [hposEq]; simp only [hsub, ↓reduceIte] at hFanDir; exact hFanDir)
            ⟨fun h => hTNB (h ▸ owner_mem_bnd E _), fun h => hTNB (h ▸ owner_mem_bnd E _)⟩
            hVkT (by rw [hFsSize]; omega) (by rw [Array.size_extract, hBsSize]; omega)
            hRT.1 hRT.2
            (by have hIdx : gM + u = t := by omega
                simp only [hIdx]; rw [witnessVkA0_bnd_at E CD kOdd t hkt]
                by_cases hu0 : u = 0
                · simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hu0, show t = gM by omega]
                  by_cases hgm : gM = 0 <;> simp [hgm, oSharedStd_zero_left, oSharedStd_zero_right]
                · simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, hu0, show t ≠ 0 by omega, show ¬ t < gM by omega, show t ≠ gM by omega, show t - gM = u by omega])
            (by have hIdx : gM + u = t := by omega
                simp only [hIdx]; rw [witnessVkA0_bnd_next E CD ha0 kOdd t hkt]
                by_cases hE : u + 1 = gT
                · rw [ite_eq_right (by omega), ite_eq_left hE, hStartNext]
                  have hGbP : CD.gbPrev (finRotate CD.R j) = min gT 2 := by
                    unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]; rfl
                  rw [hGbP]
                · rw [ite_eq_left (by omega), ite_eq_right hE]
                  simp [fanBndVKeyA0, hkOddMod, hkOddDiv, hst, show ¬ t + 1 < gM by omega,
                    show t + 1 ≠ gM by omega, show t + 1 - gM = u + 1 by omega])
            (by have hIdx : gM + u = t := by omega
                simp only [hIdx]; rw [hPosIter]; have h := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 u (by omega)
                dsimp only at h; rw [show gM + u = t by omega] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases h0 : u = 0
                · by_cases e0 : env.p.e2es = 0
                  · simp [h0, e0, eTL, o2]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [h0, e0, e1, eTL, o2, orientTag]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, h0, inT, show u ≠ gT by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, h0, inT, show u ≠ gT by omega, orientTag])
            (by have hIdx : gM + u = t := by omega
                simp only [hIdx]; rw [hPosNext]; have h := ek_a0_spoke_double_T E CD hR4 hB0_3 j hst hBLtB0 (u + 1) (by omega)
                dsimp only at h; rw [show gM + (u + 1) = t + 1 by omega] at h; rw [h]; congr 2; unfold ear2SpokeEk
                by_cases hE : u + 1 = gT
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, eTR, o3, s2, show gT ≠ 0 by omega]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, eTR, o3, orientTag, s2, show gT ≠ 0 by omega]
                · by_cases e0 : env.p.e2es = 0
                  · simp [e0, hE, inT]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, hE, inT, orientTag])
            (by by_cases h0 : u = 0
                · rw [ite_eq_left h0]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2R false gT 0 o2
                  unfold ear2SpokeEk at this; simpa [eTL] using this
                · rw [ite_eq_right h0]; dsimp only [inT]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_TIN, tOO])
            (by by_cases hE : u + 1 = gT
                · rw [ite_eq_left hE]; have := ear2SpokeEk_tag_ne_tOO env.p.e2es gT gM t2R false gT gT o3
                  unfold ear2SpokeEk at this; simpa [eTR, show gT ≠ 0 by omega] using this
                · rw [ite_eq_right hE]; dsimp only [inT]
                  by_cases e0 : env.p.e2es = 0
                  · simp [e0, soKeyStd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2, tSO_in, tOO]
                  · by_cases e1 : env.p.e2es = 1 <;> simp [e0, e1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4, tSO_EAR2_TIN, tOO])
            (by have hIdx : gM + u = t := by omega
                simp only [hIdx, hPatU, hkpos]; exact hPatT)
          have hShift : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).1[5 + t]'(by omega) =
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat cutSep (5 + gM) sh.fsBase (sh.bsBase.extract gM sh.bsBase.size)
                ⟨pat.pL, pat.pR, pat.nc1, pat.nc2, pat.specs.extract gM pat.specs.size⟩).1[(5 + gM) + u]'(by
                rw [(applyFanCutPat_len cutSep (5 + gM) _ _ _).1, hFsSize]; omega) := by
            have h := applyFanCutPat_extract_getElem cutSep 5 gM u sh.fsBase sh.bsBase pat
              (by rw [hBsSize]; omega) (by rw [hFsSize]; omega)
            have htEq : gM + u = t := by omega
            simpa only [htEq] using h
          dsimp only
          have hCons : ∀ (x : FKey) (xs : List FKey) (hx : 5 + t < xs.length),
              (x :: xs)[6 + t]'(by simp; omega) = xs[5 + t]'hx := fun x xs hx => by
            have h : (x :: xs)[6 + t]'(by simp; omega) = (x :: xs)[(5 + t) + 1]'(by simp; omega) := by
              congr 1; omega
            exact h.trans rfl
          rw [hCons fDss _ (by omega), hShift]
          exact hRes

private theorem directedEdges_of_val_eq_triple {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) {v0 v1 v2 : Fin D.m} (hfv : f.val = {v0, v1, v2}) :
    directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)} ∨
    directedEdges (positiveTriangle f) = {(v0, v2), (v2, v1), (v1, v0)} := by
  set T := positiveTriangle f
  have hV := positiveTriangle_valid D.normalizedCover f
  have hTv : ({T.a, T.b, T.c} : Finset (Fin D.m)) = {v0, v1, v2} :=
    (positiveTriangle_vertices f).trans hfv
  have hMa : T.a ∈ ({v0, v1, v2} : Finset _) := hTv ▸ Finset.mem_insert_self _ _
  have hMb : T.b ∈ ({v0, v1, v2} : Finset _) := hTv ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMc : T.c ∈ ({v0, v1, v2} : Finset _) :=
    hTv ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hMa hMb hMc
  have hab := hV.1.1; have hbc := hV.2.1.1; have hca := hV.2.2.1
  have hrot (x y z : Fin D.m) :
      ({(x, y), (y, z), (z, x)} : Finset (Fin D.m × Fin D.m)) = {(y, z), (z, x), (x, y)} := by
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  change ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset (Fin D.m × Fin D.m)) = _ ∨
         ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset (Fin D.m × Fin D.m)) = _
  have h1 : (T.a, T.b, T.c) = (v0, v1, v2) ∨ (T.a, T.b, T.c) = (v1, v2, v0) ∨ (T.a, T.b, T.c) = (v2, v0, v1) ∨
      (T.a, T.b, T.c) = (v0, v2, v1) ∨ (T.a, T.b, T.c) = (v2, v1, v0) ∨ (T.a, T.b, T.c) = (v1, v0, v2) := by
    rcases hMa with ha | ha | ha <;> rcases hMb with hb | hb | hb <;> rcases hMc with hc | hc | hc
    all_goals simp only [Prod.mk.injEq, ha, hb, hc, true_or, or_true]
    all_goals first
      | exact (hab (ha.trans hb.symm)).elim
      | exact (hbc (hb.trans hc.symm)).elim
      | exact (hca (hc.trans ha.symm)).elim
  rcases h1 with h | h | h | h | h | h
  all_goals simp only [Prod.mk.injEq] at h; rcases h with ⟨ha, hb, hc⟩; rw [ha, hb, hc]
  · left; rfl
  · left; exact (hrot v0 v1 v2).symm
  · left; exact hrot v2 v0 v1
  · right; rfl
  · right; exact (hrot v0 v2 v1).symm
  · right; exact hrot v1 v0 v2

theorem a0_ddd_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : env.c.a = 0)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : P0.tauOf = onlineDeepTauOf D env)
    (hIcDddOpt : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))
    {f : D.Face} (hf : f ∈ dddFaces D) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    let vk := witnessVkA0 D E CD
    let ek := antisymmEkOf (rawEkA0 env CD)
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hSlotOpt : ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := by
    by_cases hIc : env.c.useIc = true
    · exact hIcDddOpt hIc f hf
    · have hIcF : env.c.useIc = false := Bool.eq_false_iff.mpr hIc
      exact dddFace_slotOpt_of_condB hcache hinit hSlOk D hMatch hDeepTau hIcF hf
  let POn := onlineTauPriceData D (pi1 := pi1) (entries := entries) (initSliceEnv_wf hcache hinit).1 hDeepTau
  set hTri := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple POn hf
  set v0 := hTri.choose
  set v1 := hTri.choose_spec.choose
  set v2 := hTri.choose_spec.choose_spec.choose
  obtain ⟨h01, h12, h20, hD0, hD1, hD2, hfv, hle01, hle12⟩ := hTri.choose_spec.choose_spec.choose_spec
  change v0 ≠ v1 at h01; change v1 ≠ v2 at h12; change v2 ≠ v0 at h20
  change v0 ∈ DeepSites D at hD0; change v1 ∈ DeepSites D at hD1; change v2 ∈ DeepSites D at hD2
  change onlineDeepTauOf D env v0 ≤ onlineDeepTauOf D env v1 at hle01
  change onlineDeepTauOf D env v1 ≤ onlineDeepTauOf D env v2 at hle12
  have hKeyEq : onlineDddFKeyOf D env f = mkDDDFace env.c.a
      (env.tauAll.getD (onlineDeepTauOf D env v0) default)
      (env.tauAll.getD (onlineDeepTauOf D env v1) default)
      (env.tauAll.getD (onlineDeepTauOf D env v2) default) :=
    onlineDddFKeyOf_eq_sorted hfv hle01 hle12
  have hIdxEq : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f =
      env.faceSlotOf (onlineDddFKeyOf D env f) := by
    rw [schemaFaceIdxOf_ddd_eq_onlineDddSlotOf CD P0 hPTau hf]
    rfl
  dsimp only; rw [hIdxEq, faceKey_eq_of_faceSlotOpt hcache hinit hSlotOpt, hKeyEq]
  have hm0 : v0 ∈ f.val := by rw [hfv]; exact Finset.mem_insert_self _ _
  have hm1 : v1 ∈ f.val := by rw [hfv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm2 : v2 ∈ f.val := by
    rw [hfv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hDir := directedEdges_of_val_eq_triple f hfv
  unfold mkDDDFace; rw [ite_eq_right (by simp [ha0])]
  have hTauEq (v : Fin D.m) (hv : v ∈ DeepSites D) :
      env.tauAll.getD (onlineDeepTauOf D env v) default = onlineDeepVKeyOf D env.p env.c.d v := by
    have h := onlineDeepTauOf_getD_eq P0 hDeepTau (fun w _ => congrFun hPTau w) hv
    rwa [congrFun hPTau v] at h
  rw [hTauEq v0 hD0, hTauEq v1 hD1, hTauEq v2 hD2]
  exact DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.face_keys_match_of_canonFKey_any
    (witnessVkA0 D E CD) (antisymmEkOf (rawEkA0 env CD))
    f v0 v1 v2 h01 h12 h20.symm hm0 hm1 hm2 hDir tDDD
    ⟨onlineDeepVKeyOf D env.p env.c.d v0, none, 0⟩
    ⟨onlineDeepVKeyOf D env.p env.c.d v1, none, 0⟩
    ⟨onlineDeepVKeyOf D env.p env.c.d v2, none, 0⟩
    (witnessVkA0_deep E CD hD0) (witnessVkA0_deep E CD hD1) (witnessVkA0_deep E CD hD2)
    (by dsimp only [cornerEdgeMatches]; split_ifs <;> exact Or.inl (ek_a0_dd_none E CD (by assumption) (by assumption)))
    (by dsimp only [cornerEdgeMatches]; split_ifs <;> exact Or.inl (ek_a0_dd_none E CD (by assumption) (by assumption)))
    (by dsimp only [cornerEdgeMatches]; split_ifs <;> exact Or.inl (ek_a0_dd_none E CD (by assumption) (by assumption)))

theorem a0_bnd_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : env.c.a = 0)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlign :
      (∀ j : Fin CD.R,
        let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
        let pL := cutPairAt E (CD.coreStartPos j)
        let pR := cutPairAt E (CD.stepStartPos j)
        (CD.coreFanBnds j).map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries)) =
          ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.1) ∧
      (∀ j : Fin CD.R,
        let s1 := CD.core_sig j; let s2 := CD.core_sig (finRotate CD.R j)
        let tau := P0.tauOf (CD.deepRight j)
        let pL := cutPairAt E (CD.stepStartPos j)
        let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        match CD.step j with
        | .directSSO _ => True
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            fanB.map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries)) =
              ((onlineAutomatonSchema env entries).a3EarSlots s1 s2 tau tipSig
                (fanB.map fun i => blockCutKind (E.blocks i)) pL pR).2.1
        | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
            fanB.map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries)) =
              ((onlineAutomatonSchema env entries).a3Ear2Slots s1 s2 tau orient gT gM
                (fanB.map fun i => blockCutKind (E.blocks i)) pL pR).2))
    (i : Fin (materializeK4SliceCert env pi1 entries).B0) :
    let bsp := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    let u := D.boundary.owner (E.blocks i).startIdx
    let v := D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)
    witnessVkA0 D E CD u = bsp.bs.ou ∧
    witnessVkA0 D E CD v = bsp.bs.ov ∧
    antisymmEkOf (rawEkA0 env CD) (u, v) = some (bsp.bs.ek, 1) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have ha1F : (env.c.a == 1) = false := by rw [ha0]; decide
  have hNoLf := a0_cutPat_noLeaf E CD ha0
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcf : (!coreOk) = true
  · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
  simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
  obtain ⟨⟨k, t⟩, ⟨ht, hiEq⟩, _⟩ := exists_unique_fan_of_pos CD i
  have hStepV : ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx =
      (E.blocks (finRotate _ i)).startIdx := E.chained i
  have hEkOO := ek_a0_oo E CD hGeom.hR4 hGeom.hB0_ge3 k t ht
  have hFanEq := fanBndEKeyA0_eq_newOOEk E CD ha0 k t ht
  have hGoalOf : ∀ (bsp : BSpec)
      (hBspEq : env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default = bsp)
      (hBspDef : bsp = ⟨⟨witnessVkA0 D E CD (D.boundary.owner (E.blocks i).startIdx),
          witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate _ i)).startIdx),
          fanBndEKeyA0 env CD k t, false, 0⟩,
        (blockCutKind (E.blocks i)).toNat,
        (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
        (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)⟩),
      let bsp0 := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
      witnessVkA0 D E CD (D.boundary.owner (E.blocks i).startIdx) = bsp0.bs.ou ∧
      witnessVkA0 D E CD (D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)) = bsp0.bs.ov ∧
      antisymmEkOf (rawEkA0 env CD) (D.boundary.owner (E.blocks i).startIdx,
        D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)) = some (bsp0.bs.ek, 1) := by
    intro bsp hBspEq hBspDef
    have hEqAll : env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default =
        ⟨⟨witnessVkA0 D E CD (D.boundary.owner (E.blocks i).startIdx),
          witnessVkA0 D E CD (D.boundary.owner (E.blocks (finRotate _ i)).startIdx),
          fanBndEKeyA0 env CD k t, false, 0⟩,
        (blockCutKind (E.blocks i)).toNat,
        (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
        (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)⟩ := hBspEq.trans hBspDef
    dsimp only; rw [hStepV, hEqAll]
    refine ⟨rfl, rfl, ?_⟩
    simpa only [hiEq] using hEkOO
  let j : Fin CD.R := ⟨k.val / 2, by have := k.isLt; omega⟩
  have hCoreLen (j' : Fin CD.R) : (CD.coreFanBnds j').length = (CD.core_sig j').g := by
    rw [CD.coreFanBnds_len j']; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, CD.core_lp_guard ha0 j']
  by_cases hEv : k.val % 2 = 0
  · have hEqC : corridorFanBndsAt CD k = CD.coreFanBnds j := by
      unfold corridorFanBndsAt; rw [ite_eq_left hEv]
    have htC : t < (CD.coreFanBnds j).length := hEqC ▸ ht
    have hiC : (CD.coreFanBnds j)[t]'htC = i := by
      rw [← hiEq]; simp only [hEqC]
    set s := DPState.ofShellSig (CD.core_sig j)
    set ck := (CD.coreFanBnds j).map fun b => blockCutKind (E.blocks b)
    set pL := cutPairAt E (CD.coreStartPos j)
    set pR := cutPairAt E (CD.stepStartPos j)
    set pat := cutPatFromKinds s.isLp s.gL ck pL pR
    set eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd (CD.gbPrev j) s.gbStd)
    set eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd (CD.gbNext j))
    set fs := (sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)).1
    set bs := (sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)).2
    have hCL : (CD.coreFanBnds j).length = s.g := hCoreLen j
    have htG : t < s.g := hCL ▸ htC
    have hSz := sooFanStd_getElem s.svStd s (CD.gbPrev j) (CD.gbNext j) eL eR (soKeyStd tSO_in s.g)
    have hBsSz : bs.size = s.g := hSz.2.1
    have hFsSz : fs.size = s.g := hSz.1
    obtain ⟨ew, hE⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hE; dsimp only at hE
    have ha1F' : a1FanOf env s (CD.gbPrev j) (CD.gbNext j) =
        (fs, bs, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bs.size env.c.e1 env.c.e2 0, s.g, 0) := by
      unfold a1FanOf; simp [ha1F, s, eL, eR, fs, bs]
    rw [ha1F'] at hE
    obtain ⟨_, _, hE1⟩ := option_bind_some_inv hE
    obtain ⟨_, _, hE2⟩ := option_bind_some_inv hE1
    obtain ⟨⟨bIdxs, bTot⟩, hrb, _⟩ := option_bind_some_inv hE2
    have hKeyB := resolveBndList_key_eq hcache hinit hrb t
      (by rw [(applyFanCutPat_len env.p.ooCutSep 0 fs bs pat).2, hBsSz]; exact htG)
    have hAl := hAlign.1 j
    dsimp only [onlineAutomatonSchema] at hAl; rw [ha1F'] at hAl
    have hIdxEq := List.getElem_of_eq hAl (i := t) (by rw [List.length_map]; exact htC)
    rw [List.getElem_map, List.getElem_map, hiC] at hIdxEq
    have hBspG := ((applyFanCutPat_getElem env.p.ooCutSep 0 fs bs pat).2 t (by rw [hBsSz]; exact htG)).1
    have hPatDef : pat = cutPatFromKinds false 0 ck pL pR := by
      dsimp only [pat, cutPatFromKinds, s, DPState.ofShellSig]; rw [CD.core_lp_guard ha0 j]; rfl
    have hPatEq := cutPat_specs_getD E (CD.coreFanBnds j) pL pR (fun b _ => hNoLf b) (by omega)
      (fun r hr => by rw [coreFanBnds_getElem CD j r hr, coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply])
      (by rw [coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply]; rfl)
      (by rw [coreFanBnds_getElem CD j 0 (by omega), Function.iterate_zero_apply, hCoreLen j]
          change E.cutBit (CD.stepStartPos j) = _; rw [stepStartPos_eq_iterate, hCoreLen j])
      t htC
    have hBsT := (hSz.2.2 t htG (hSz.1.symm ▸ htG) (hSz.2.1.symm ▸ htG)).2
    dsimp only
    apply hGoalOf ((applyFanCutPat env.p.ooCutSep 0 fs bs pat).2[t]'(by
      rw [(applyFanCutPat_len env.p.ooCutSep 0 fs bs pat).2, hBsSz]; exact htG))
      (by dsimp only [onlineAutomatonSchema]; rw [hIdxEq]; exact hKeyB)
    have hPatEq' : pat.specs.getD t (0, 0, 0) =
        ((blockCutKind (E.blocks i)).toNat,
          (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
          (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)) := by
      rw [hPatDef, ← hiC]; exact hPatEq
    rw [hBspG]
    refine (bspec_apply_eq bs pat env.p.ooCutSep t hPatEq').trans ?_
    have hGB := (getD_eq_getElem_of_size bs t s.g hBsSz htG).trans hBsT
    rw [hGB, hFanEq]
    have hOU : fanBndVKeyA0 CD k t =
        (if t = 0 then oSharedStd (CD.gbPrev j) (min s.g 2) else o3Std s.g (t - 1)) := by
      simp [fanBndVKeyA0, hEv, j, s, DPState.gbStd]
    have hOV : (if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
        else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)) =
        (if t + 1 = s.g then oSharedStd (min s.g 2) (CD.gbNext j) else o3Std s.g t) := by
      have hjLt := j.isLt
      have hCorLen : (corridorFanBndsAt CD k).length = s.g := by rw [hEqC, hCoreLen j]; rfl
      by_cases hE : t + 1 = s.g
      · rw [ite_eq_right (by omega), ite_eq_left hE]
        have hkVal : k.val = 2 * j.val := by dsimp only [j]; omega
        have hRotK : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            hkVal, Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * CD.R)]
        unfold fanStartVKeyA0
        rw [ite_eq_right (by rw [hRotK]; omega)]
        have hfin : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j :=
          Fin.ext (show (finRotate (2 * CD.R) k).val / 2 = j.val by rw [hRotK]; omega)
        rw [hfin]; rfl
      · rw [ite_eq_left (by omega), ite_eq_right hE]
        simp [fanBndVKeyA0, hEv, j, s]
    rw [← hiEq, witnessVkA0_bnd_at E CD k t ht, witnessVkA0_bnd_next E CD ha0 k t ht, hOU, hOV]
    simp only [hEv, ↓reduceIte]
  · have hEqS : corridorFanBndsAt CD k = (CD.step j).fanBnds := by
      unfold corridorFanBndsAt; rw [ite_eq_right hEv]
    have htS : t < (CD.step j).fanBnds.length := hEqS ▸ ht
    have hiS : (CD.step j).fanBnds[t]'htS = i := by rw [← hiEq]; simp only [hEqS]
    have hA3In := hDom.a3_in_items j
    have hAlS := hAlign.2 j
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at htS; cases htS
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      simp only [hst, K4CorridorStep.fanBnds] at htS hiS
      rw [hst] at hA3In hAlS
      have hEarStream : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarItems env)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
        rw [hA3In.1] at hSlUnf; exact hSlUnf.1.2
      obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hEarStream hA3In.2
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set tipD := DPState.ofShellSig tipSig
      set sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape env.p s1 s2 tipD.g
      set ck := fanB.map fun b => blockCutKind (E.blocks b)
      set pL := cutPairAt E (CD.stepStartPos j)
      set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      set pat := cutPatFromKinds tipD.isLp tipD.gL ck pL pR
      have hShapeEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tipD =
          (sh.svT, sh.ekSS, sh.fsBase, sh.bsBase,
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size env.c.e1 env.c.e2 0, tipD.g, 0, sh.gbT, sh.gbT) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; rw [ite_eq_right (by simp [ha1F])]
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hE; dsimp only at hE
      rw [hShapeEq, ite_eq_right (by simp [ha1F])] at hE
      obtain ⟨_, _, hE1⟩ := option_bind_some_inv hE
      obtain ⟨_, _, hE2⟩ := option_bind_some_inv hE1
      obtain ⟨⟨bIdxs, bTot⟩, hrb, _⟩ := option_bind_some_inv hE2
      have hTipNLp : tipSig.isLp = false := by
        have hSL := CD.step_len_ok j; rw [hst] at hSL; exact hSL.2.2 ha0
      have hBL : fanB.length = tipD.g := by
        have hSL := CD.step_len_ok j; rw [hst] at hSL
        rw [hSL.1]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hTipNLp, tipD, DPState.ofShellSig]
      have htG : t < tipD.g := hBL ▸ htS
      have hFanSz := sooFanStd_getElem sh.svT ⟨false, 0, tipD.g, 0, 0⟩ s1.gbStd s2.gbStd
        (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_TL (.int tipD.g) (.vtx (oSharedStd s1.gbStd (min tipD.g 2)))
          else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_L) tipD.g (oSharedStd s1.gbStd (min tipD.g 2)))
        (if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if tipD.g == 0 then tSO_EAR_TL else tSO_EAR_TR) (.int tipD.g)
            (.vtx (oSharedStd (min tipD.g 2) s2.gbStd))
          else soKeyStd (if tipD.g == 0 then tSO_ss else tSO_R) tipD.g (oSharedStd (min tipD.g 2) s2.gbStd))
        (fun ol => if env.p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 tSO_EAR_IN (.int tipD.g) (.vtx ol)
          else soKeyStd tSO_in tipD.g ol)
      have hBsSize : sh.bsBase.size = tipD.g := by
        dsimp only [sh]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape; exact hFanSz.2.1
      have hKeyB := resolveBndList_key_eq hcache hinit hrb t
        (by rw [(applyFanCutPat_len env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2, hBsSize]; exact htG)
      dsimp only [onlineAutomatonSchema] at hAlS; rw [hShapeEq, ite_eq_right (by simp [ha1F])] at hAlS
      have hIdxEq := List.getElem_of_eq hAlS (i := t) (by rw [List.length_map]; exact htS)
      rw [List.getElem_map, List.getElem_map, hiS] at hIdxEq
      have hBspG := ((applyFanCutPat_getElem env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2 t (by rw [hBsSize]; exact htG)).1
      have hStepIter : ∀ r (hr : r < fanB.length), fanB[r]'hr = (finRotate _)^[r] (CD.stepStartPos j) := by
        intro r hr; have h := stepFanBnds_getElem CD j r (by rw [hst]; exact hr)
        simp only [hst] at h; exact h
      have hEndPos : (finRotate _)^[tipD.g] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
        have h := step_end_eq_next_core CD j; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h; rw [hBL] at h; exact h
      have hPatDef : pat = cutPatFromKinds false 0 ck pL pR := by
        dsimp only [pat, cutPatFromKinds]; rw [show tipD.isLp = false from hTipNLp]; rfl
      have hPatEq := cutPat_specs_getD E fanB pL pR (fun b _ => hNoLf b) (by omega)
        (fun r hr => by rw [hStepIter r hr, hStepIter 0 (by omega), Function.iterate_zero_apply])
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply]; rfl)
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply, hBL]; exact congrArg E.cutBit hEndPos.symm)
        t htS
      have hBsT := (hFanSz.2.2 t htG (hFanSz.1.symm ▸ htG) (hFanSz.2.1.symm ▸ htG)).2
      apply hGoalOf ((applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2[t]'(by
        rw [(applyFanCutPat_len env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2, hBsSize]; exact htG))
        (by dsimp only at hKeyB
            have hIdxEq' : schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i =
                env.bndSlotOf ((applyFanCutPat env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2[t]'(by
                  rw [(applyFanCutPat_len env.p.ooCutSep 3 sh.fsBase sh.bsBase pat).2, hBsSize]; exact htG)) := by
              simpa only [onlineAutomatonSchema, pat, ck, tipD, hTipNLp,
                show (env.c.a == 1) = false by rw [ha0]; decide, Bool.false_eq_true, ↓reduceIte] using hIdxEq
            rw [hIdxEq']; exact hKeyB)
      have hPatEq' : pat.specs.getD t (0, 0, 0) =
          ((blockCutKind (E.blocks i)).toNat,
            (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
            (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)) := by
        rw [hPatDef, ← hiS]; exact hPatEq
      rw [hBspG]
      refine (bspec_apply_eq sh.bsBase pat env.p.ooCutSep t hPatEq').trans ?_
      have hgetBs : sh.bsBase.getD t default = _ :=
        (getD_eq_getElem_of_size sh.bsBase t tipD.g hBsSize htG).trans hBsT
      rw [hgetBs, hFanEq]
      have hOU : fanBndVKeyA0 CD k t = (if t = 0 then oSharedStd s1.gbStd (min tipD.g 2) else o3Std tipD.g (t - 1)) := by
        simp [fanBndVKeyA0, hEv, j, hst, s1, tipD, DPState.gbStd]
      have hOV : (if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
          else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)) =
          (if t + 1 = tipD.g then oSharedStd (min tipD.g 2) s2.gbStd else o3Std tipD.g t) := by
        have hCorLen : (corridorFanBndsAt CD k).length = tipD.g := by rw [hEqS, hst]; exact hBL
        by_cases hE : t + 1 = tipD.g
        · rw [ite_eq_right (by omega), ite_eq_left hE]
          have hkv : k.val = 2 * j.val + 1 := by dsimp only [j]; omega
          have hRotK : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
            rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
            have hj := j.isLt
            by_cases hLast : j.val + 1 = CD.R
            · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hLast, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
                Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
          unfold fanStartVKeyA0
          rw [ite_eq_left (by rw [hRotK]; omega)]
          have hfin : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j :=
            Fin.ext (show (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val by rw [hRotK]; omega)
          rw [hfin]; unfold K4CorridorDecomp.gbPrev
          rw [(finRotate CD.R).symm_apply_apply, hst]
          simp [K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, tipD, s2,
            show (materializeK4SliceCert env pi1 entries).a = 0 from ha0]
          rfl
        · rw [ite_eq_left (by omega), ite_eq_right hE]
          simp [fanBndVKeyA0, hEv, j, hst, tipD]
      rw [← hiEq, witnessVkA0_bnd_at E CD k t ht, witnessVkA0_bnd_next E CD ha0 k t ht, hOU, hOV]
      have hst' : CD.step ⟨k.val / 2, by omega⟩ = _ := hst
      simp only [hEv, ↓reduceIte, hst']
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      simp only [hst, K4CorridorStep.fanBnds] at htS hiS
      rw [hst] at hA3In hAlS
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
      set ck := fanB.map fun b => blockCutKind (E.blocks b)
      set pL := cutPairAt E (CD.stepStartPos j)
      set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      set pat := cutPatFromKinds false 0 ck pL pR
      set cutSep := if env.p.factoredC6 == 1 then 0 else env.p.ooCutSep
      have hBL : fanB.length = gT + gM := by have h := CD.step_len_ok j; rw [hst] at h; exact h
      have hBsSize : sh.bsBase.size = gT + gM :=
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size env.p s1 s2 (orientTag orient) gT gM
      have hStepIter : ∀ r (hr : r < fanB.length), fanB[r]'hr = (finRotate _)^[r] (CD.stepStartPos j) := by
        intro r hr; have h := stepFanBnds_getElem CD j r (by rw [hst]; exact hr)
        simp only [hst] at h; exact h
      have hEndPos : (finRotate _)^[gT + gM] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
        have h := step_end_eq_next_core CD j; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h; rw [hBL] at h; exact h
      have hPatEq := cutPat_specs_getD E fanB pL pR (fun b _ => hNoLf b) (by omega)
        (fun r hr => by rw [hStepIter r hr, hStepIter 0 (by omega), Function.iterate_zero_apply])
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply]; rfl)
        (by rw [hStepIter 0 (by omega), Function.iterate_zero_apply, hBL]; exact congrArg E.cutBit hEndPos.symm)
        t htS
      have hBspG := ((applyFanCutPat_getElem cutSep 5 sh.fsBase sh.bsBase pat).2 t (by rw [hBsSize]; exact hBL ▸ htS)).1
      have hKeyB : env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default =
          ((applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).2[t]'(by
            rw [(applyFanCutPat_len cutSep 5 sh.fsBase sh.bsBase pat).2, hBsSize]; exact hBL ▸ htS)) := by
        have hMaxC2 : env.c.maxC2 = true := hA3In.1
        by_cases hFac : (env.p.factoredC6 == 1) = true
        · have hbuild : buildFc6Entries env = some entries := by
            have : (env.c.maxC2 && env.p.factoredC6 == 1) = true := by simp [hMaxC2, hFac]
            rw [ite_eq_left this] at hentSpec; exact hentSpec
          dsimp only at hA3In; rw [ite_eq_left hFac] at hA3In
          obtain ⟨eIdx, heIdx, _, hS1, hS2, hOr, hGT, hGM, _, _, hpLcb, hpRcb, _, _, hSingle, hWgt⟩ := hA3In.2
          have hEntSh : (entries[eIdx]'heIdx).sh = sh := by
            have h := (buildFc6Entries_mem_spec hbuild (List.getElem_mem heIdx)).2.1
            rw [hS1, hS2, hOr, hGT, hGM] at h; exact h
          have hPosT := hWgt t (hBL ▸ htS)
          have hkdLt : (blockCutKind (E.blocks i)).toNat < 3 := by cases blockCutKind (E.blocks i) <;> decide
          have hbpEq : (if t == 0 then (if pL.1 then 1 else 0)
              else if (fanB.map fun b => decide (blockCutKind (E.blocks b) ≠ .ord)).getD (t - 1) false then 1 else 0) =
              if E.cutBit ((finRotate _).symm i) then 1 else 0 := by
            by_cases ht0 : t = 0
            · subst ht0; have : i = CD.stepStartPos j := by rw [← hiS, hStepIter 0 (by omega), Function.iterate_zero_apply]
              simp only [beq_self_eq_true, ↓reduceIte, this]; rfl
            · simp only [beq_eq_false_iff_ne.mpr ht0, Bool.false_eq_true, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
              have hprev : fanB[t - 1]'(by omega) = (finRotate _).symm i := by
                have ht' : t = (t - 1) + 1 := by omega
                rw [← hiS, hStepIter (t - 1) (by omega), hStepIter t htS]
                conv_rhs => rw [ht']
                rw [Function.iterate_succ_apply', (finRotate _).symm_apply_apply]
              rw [hprev]; have hlf := hNoLf ((finRotate _).symm i)
              unfold K4ExcisedComplex.cutBit; unfold isLeafBlock at hlf
              cases hb : E.blocks ((finRotate _).symm i) <;>
                simp [K4ExcisionBlock.isCut, blockCutKind]
              all_goals (rw [hb] at hlf; cases hlf)
          have hbnEq : (if t + 1 < gT + gM then
              if (fanB.map fun b => decide (blockCutKind (E.blocks b) ≠ .ord)).getD (t + 1) false then 1 else 0
              else if pR.2 then 1 else 0) = if E.cutBit (finRotate _ i) then 1 else 0 := by
            by_cases htl : t + 1 < gT + gM
            · simp only [htl, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
              have hnext : fanB[t + 1]'(by omega) = finRotate _ i := by
                rw [← hiS, hStepIter (t + 1) (by omega), hStepIter t htS, Function.iterate_succ_apply']
              rw [hnext]; have hlf := hNoLf (finRotate _ i)
              unfold K4ExcisedComplex.cutBit; unfold isLeafBlock at hlf
              cases hb : E.blocks (finRotate _ i) <;>
                simp [K4ExcisionBlock.isCut, blockCutKind]
              all_goals (rw [hb] at hlf; cases hlf)
            · simp only [htl, ↓reduceIte]
              have hnext : finRotate _ i = CD.coreStartPos (finRotate CD.R j) := by
                rw [← hiS, hStepIter t htS, ← Function.iterate_succ_apply' (finRotate _), show t.succ = gT + gM by omega, hEndPos]
              rw [hnext]; rfl
          have hciDef : (if 0 < (blockCutKind (E.blocks i)).toNat then (1 : Int) else 0) -
              (if E.cutBit ((finRotate _).symm i) then 1 else 0) =
              (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0) := by
            congr 1; have hlf := hNoLf i
            unfold K4ExcisedComplex.cutBit
            cases hb : E.blocks i <;> simp [hb, K4ExcisionBlock.isCut, isLeafBlock, blockCutKind, K4CutKind.toNat] at hlf ⊢
          have hcjDef : (if 0 < (blockCutKind (E.blocks i)).toNat then (1 : Int) else 0) -
              (if E.cutBit (finRotate _ i) then 1 else 0) =
              (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0) := by
            congr 1; have hlf := hNoLf i
            unfold K4ExcisedComplex.cutBit
            cases hb : E.blocks i <;> simp [hb, K4ExcisionBlock.isCut, isLeafBlock, blockCutKind, K4CutKind.toNat] at hlf ⊢
          have hWgtGt : env.c.halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW (entries[eIdx]'heIdx).edgeW t
              (blockCutKind (E.blocks i)).toNat
              (if E.cutBit ((finRotate _).symm i) then 1 else 0)
              (if E.cutBit (finRotate _ i) then 1 else 0) (env.c.halfNeg * 2) := by
            have hckT : (ck.getD t .ord).toNat = (blockCutKind (E.blocks i)).toNat := by
              dsimp only [ck]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [htS]), Option.getD_some]
              simp only [List.getElem_map, hiS]
            have hH := hPosT
            rw [hckT, hbpEq, hbnEq] at hH
            have hHn : ((materializeK4SliceCert env pi1 entries).fc6Certs.getD eIdx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
              dsimp only [materializeK4SliceCert, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv]
              have hCond : (env.c.maxC2 && env.p.factoredC6 == 1) = true := by simp [hMaxC2, hFac]
              simp only [hCond, ↓reduceIte, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeFc6Certs]
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [heIdx]), Option.getD_some]
              simp only [List.getElem_toArray, List.getElem_map]
              rfl
            rw [hHn] at hH; exact hH
          have hSlotOpt := buildFc6Entries_entry_bndSlotOpt hwf hbuild (List.getElem_mem heIdx)
            (by rw [hEntSh, hBsSize]; exact hBL ▸ htS) hkdLt
            (by split_ifs <;> omega) (by split_ifs <;> omega) hWgtGt
          rw [hEntSh] at hSlotOpt
          have hCastP : ((if E.cutBit ((finRotate _).symm i) = true then (1 : Nat) else 0) : Int) =
              if E.cutBit ((finRotate _).symm i) = true then 1 else 0 := by split_ifs <;> rfl
          have hCastN : ((if E.cutBit (finRotate _ i) = true then (1 : Nat) else 0) : Int) =
              if E.cutBit (finRotate _ i) = true then 1 else 0 := by split_ifs <;> rfl
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hciDef, hcjDef] at hSlotOpt
          dsimp only [onlineAutomatonSchema] at hAlS ⊢; rw [ite_eq_left hFac] at hAlS
          have hIdxEq := List.getElem_of_eq hAlS (i := t) (by rw [List.length_map]; exact htS)
          rw [List.getElem_map, List.getElem_map, hiS] at hIdxEq
          have hCut0' : cutSep = 0 := by simp [cutSep, hFac]
          rw [hIdxEq]
          have hBndEq := bndKey_eq_of_bndSlotOpt hcache hinit (by
            simpa only [show (if (0 : Nat) == 0 then _ else _) = _ from rfl] using hSlotOpt)
          have hRHS : (applyFanCutPat 0 5 sh.fsBase sh.bsBase pat).2[t]'(by
                rw [(applyFanCutPat_len 0 5 sh.fsBase sh.bsBase pat).2, hBsSize]; exact hBL ▸ htS) =
              ⟨sh.bsBase.getD t default, (blockCutKind (E.blocks i)).toNat,
                (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
                (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)⟩ := by
            have h := ((applyFanCutPat_getElem 0 5 sh.fsBase sh.bsBase pat).2 t (by rw [hBsSize]; exact hBL ▸ htS)).1
            have hPatEqI : pat.specs.getD t (0, 0, 0) =
                ((blockCutKind (E.blocks i)).toNat,
                  (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
                  (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)) := by
              rw [← hiS]; exact hPatEq
            rw [h]; exact (bspec_apply_eq sh.bsBase pat 0 t hPatEqI).trans rfl
          rw [hCut0', hRHS]; exact hBndEq
        · dsimp only at hA3In; rw [ite_eq_right hFac] at hA3In
          have hUnfacStream : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacItems env)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
            rw [hMaxC2] at hSlUnf; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFac] at hSlUnf
            exact hSlUnf.2
          obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hUnfacStream hA3In.2
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf at hE
          obtain ⟨_, _, hE1⟩ := option_bind_some_inv hE
          obtain ⟨_, _, hE2⟩ := option_bind_some_inv hE1
          obtain ⟨⟨fIdxs, pIdxs, fTot⟩, _, hE3⟩ := option_bind_some_inv hE2
          dsimp only at hE3
          by_cases hpi : (!pIdxs.isEmpty) = true
          · rw [ite_eq_left hpi] at hE3; cases hE3
          · rw [ite_eq_right hpi] at hE3
            obtain ⟨⟨bIdxs, bTot⟩, hrb, _⟩ := option_bind_some_inv hE3
            have htPat : t < (applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).2.length := by
              rw [(applyFanCutPat_len env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).2, hBsSize]; exact hBL ▸ htS
            have hKeyB' := resolveBndList_key_eq hcache hinit hrb t htPat
            dsimp only [onlineAutomatonSchema] at hAlS ⊢; rw [ite_eq_right hFac] at hAlS
            have hIdxEq := List.getElem_of_eq hAlS (i := t) (by rw [List.length_map]; exact htS)
            rw [List.getElem_map, List.getElem_map, hiS] at hIdxEq
            have hCutF : cutSep = env.p.ooCutSep := by simp [cutSep, hFac]
            rw [hIdxEq, hCutF]
            exact hKeyB'
      change witnessVkA0 D E CD (D.boundary.owner (E.blocks i).startIdx) = _ ∧ _ ∧ _
      apply hGoalOf ((applyFanCutPat cutSep 5 sh.fsBase sh.bsBase pat).2[t]'(by
        rw [(applyFanCutPat_len cutSep 5 sh.fsBase sh.bsBase pat).2, hBsSize]; exact hBL ▸ htS)) hKeyB
      have hPatEq' : pat.specs.getD t (0, 0, 0) =
          ((blockCutKind (E.blocks i)).toNat,
            (if E.cutBit i then 1 else 0) - (if E.cutBit ((finRotate _).symm i) then 1 else 0),
            (if E.cutBit i then 1 else 0) - (if E.cutBit (finRotate _ i) then 1 else 0)) := by
        rw [← hiS]; exact hPatEq
      rw [hBspG]
      refine (bspec_apply_eq sh.bsBase pat cutSep t hPatEq').trans ?_
      have hBsAt : sh.bsBase.getD t default =
          ⟨fanBndVKeyA0 CD k t,
           if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
           else fanStartVKeyA0 CD (finRotate (2 * CD.R) k),
           mkOO (fanBndVKeyA0 CD k t)
             (if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA0 CD k (t + 1)
              else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)), false, 0⟩ := by
        have hCorLen : (corridorFanBndsAt CD k).length = gT + gM := by rw [hEqS, hst]; exact hBL
        have hkVal : k.val = 2 * j.val + 1 := by dsimp only [j]; omega
        have hRotK : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          have hj := j.isLt
          by_cases hLast : j.val + 1 = CD.R
          · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hLast, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
              Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
        have hStartN : fanStartVKeyA0 CD (finRotate (2 * CD.R) k) =
            oSharedStd (CD.gbPrev (finRotate CD.R j)) s2.gbStd := by
          unfold fanStartVKeyA0; rw [ite_eq_left (by rw [hRotK]; omega)]
          have hfin : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j :=
            Fin.ext (show (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val by rw [hRotK]; omega)
          rw [hfin]
        simp only [hCorLen]
        cases orient
        · have hGbP : CD.gbPrev (finRotate CD.R j) = min gM 2 := by
            unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]; rfl
          have hFsSize : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p s1 s2 t2L gT gM).fsBase.size = 5 + (gT + gM) := by
            dsimp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [Array.size_append, Array.size_append, (sooFanStd_sizes ..).1, (sooFanStd_sizes ..).1]; simp; omega
          by_cases hsub : t < gT
          · have hLT := (buildEar2Shape_L_T_get env.p s1 s2 gT gM t hsub (by rw [hFsSize]; omega)).2
            dsimp only [sh, orientTag]; rw [hLT]; simp only [fanBndVKeyA0, hEv, j, hst, hsub, ↓reduceIte, s1]
            by_cases hE : t + 1 = gT
            · by_cases hgm : gM = 0
              · simp only [hE, hgm, ↓reduceIte, show ¬ (gT < gT + 0) by omega, hStartN, hGbP,
                  Nat.zero_min, oSharedStd_zero_left, oSharedStd_zero_right]
              · simp only [hE, ↓reduceIte, show gT < gT + gM by omega, show ¬ (gT < gT) by omega,
                  show gT ≠ 0 by omega]
            · simp only [hE, ↓reduceIte, show t + 1 < gT + gM by omega, show t + 1 < gT by omega,
                Nat.succ_ne_zero t, Nat.add_sub_cancel]
          · have hu : t - gT < gM := by omega
            have hLM := (buildEar2Shape_L_M_get env.p s1 s2 gT gM (t - gT) hu (by rw [hFsSize]; omega)).2
            have hExtEq : (sh.bsBase.extract gT sh.bsBase.size).getD (t - gT) default = sh.bsBase.getD t default := by
              rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (by simp only [Array.size_extract, hBsSize]; omega),
                Array.getElem?_eq_getElem (by rw [hBsSize]; exact hBL ▸ htS),
                Option.getD_some, Option.getD_some, Array.getElem_extract]; congr 1; omega
            rw [← hExtEq]; dsimp only [sh, orientTag]; rw [hLM]; simp only [fanBndVKeyA0, hEv, j, hst, hsub, ↓reduceIte]
            have hU : (if t - gT = 0 then oSharedStd (min gT 2) (min gM 2) else o3Std gM (t - gT - 1)) =
                (if t = 0 then oSharedStd s1.gbStd (min gT 2)
                 else if t = gT then oSharedStd (min gT 2) (min gM 2)
                 else o3Std gM (t - gT - 1)) := by
              by_cases hu0 : t - gT = 0
              · simp only [show t = gT by omega, Nat.sub_self, show gT ≠ 0 by omega, ↓reduceIte]
              · simp only [hu0, ↓reduceIte, show t ≠ 0 by omega, show t ≠ gT by omega]
            have hV : (if t - gT + 1 = gM then oSharedStd (min gM 2) s2.gbStd else o3Std gM (t - gT)) =
                (if t + 1 < gT + gM then
                   if t + 1 < gT then o3Std gT t
                   else if t + 1 = gT then oSharedStd (min gT 2) (min gM 2)
                   else o3Std gM (t + 1 - gT - 1)
                 else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)) := by
              by_cases hE : t - gT + 1 = gM
              · simp only [hE, ↓reduceIte, show ¬ (t + 1 < gT + gM) by omega, hStartN, hGbP]
              · simp only [hE, ↓reduceIte, show t + 1 < gT + gM by omega,
                  show ¬ (t + 1 < gT) by omega, show t + 1 ≠ gT by omega,
                  show t + 1 - gT - 1 = t - gT by omega]
            dsimp only [s1, j] at hU hV ⊢
            simp only [Nat.succ_ne_zero t, Nat.add_sub_cancel, ↓reduceIte, hU, hV]
        · have hGbP : CD.gbPrev (finRotate CD.R j) = min gT 2 := by
            unfold K4CorridorDecomp.gbPrev; rw [(finRotate CD.R).symm_apply_apply, hst]; rfl
          have hFsSize : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p s1 s2 t2R gT gM).fsBase.size = 5 + (gM + gT) := by
            dsimp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape]
            simp only [show (t2R == t2L) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [Array.size_append, Array.size_append, (sooFanStd_sizes ..).1, (sooFanStd_sizes ..).1]; simp; omega
          by_cases hsub : t < gM
          · have hRM := (buildEar2Shape_R_M_get env.p s1 s2 gT gM t hsub (by rw [hFsSize]; omega)).2
            dsimp only [sh, orientTag]; rw [hRM]; simp only [fanBndVKeyA0, hEv, j, hst, hsub, ↓reduceIte, s1]
            by_cases hE : t + 1 = gM
            · simp only [hE, ↓reduceIte, show gM < gT + gM by omega, show ¬ (gM < gM) by omega,
                show gM ≠ 0 by omega]
            · simp only [hE, ↓reduceIte, show t + 1 < gT + gM by omega, show t + 1 < gM by omega,
                Nat.succ_ne_zero t, Nat.add_sub_cancel]
          · have hu : t - gM < gT := by omega
            have hRT := (buildEar2Shape_R_T_get env.p s1 s2 gT gM (t - gM) hu (by rw [hFsSize]; omega)).2
            have hExtEq : (sh.bsBase.extract gM sh.bsBase.size).getD (t - gM) default = sh.bsBase.getD t default := by
              rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (by simp only [Array.size_extract, hBsSize]; omega),
                Array.getElem?_eq_getElem (by rw [hBsSize]; exact hBL ▸ htS),
                Option.getD_some, Option.getD_some, Array.getElem_extract]; congr 1; omega
            rw [← hExtEq]; dsimp only [sh, orientTag]; rw [hRT]; simp only [fanBndVKeyA0, hEv, j, hst, hsub, ↓reduceIte]
            have hU : (if t - gM = 0 then oSharedStd (min gM 2) (min gT 2) else o3Std gT (t - gM - 1)) =
                (if t = 0 then oSharedStd s1.gbStd (min gM 2)
                 else if t = gM then oSharedStd (min gM 2) (min gT 2)
                 else o3Std gT (t - gM - 1)) := by
              by_cases hu0 : t - gM = 0
              · by_cases hgm : gM = 0
                · simp only [hgm, show t = 0 by omega, Nat.sub_zero, ↓reduceIte, Nat.zero_min,
                    oSharedStd_zero_left, oSharedStd_zero_right]
                · simp only [show t = gM by omega, Nat.sub_self, hgm, ↓reduceIte]
              · simp only [hu0, ↓reduceIte, show t ≠ 0 by omega, show t ≠ gM by omega]
            have hV : (if t - gM + 1 = gT then oSharedStd (min gT 2) s2.gbStd else o3Std gT (t - gM)) =
                (if t + 1 < gT + gM then
                   if t + 1 < gM then o3Std gM t
                   else if t + 1 = gM then oSharedStd (min gM 2) (min gT 2)
                   else o3Std gT (t + 1 - gM - 1)
                 else fanStartVKeyA0 CD (finRotate (2 * CD.R) k)) := by
              by_cases hE : t - gM + 1 = gT
              · simp only [hE, ↓reduceIte, show ¬ (t + 1 < gT + gM) by omega, hStartN, hGbP]
              · simp only [hE, ↓reduceIte, show t + 1 < gT + gM by omega,
                  show ¬ (t + 1 < gM) by omega, show t + 1 ≠ gM by omega,
                  show t + 1 - gM - 1 = t - gM by omega]
            dsimp only [s1, j] at hU hV ⊢
            simp only [Nat.succ_ne_zero t, Nat.add_sub_cancel, ↓reduceIte, hU, hV]
      rw [hBsAt, hFanEq, ← hiEq]
      simp only [witnessVkA0_bnd_at E CD k t ht, witnessVkA0_bnd_next E CD ha0 k t ht]
      rw [ite_eq_right hEv, hst]

/-- **Complete `K4OnlineKeyLabeling` Constructor for ALL `a = 0` Slices**:
builds `vkOf:= witnessVkA0`, `ekOf:= antisymmEkOf rawEkA0`, and discharges
EVERY single field of `FlowDuality.WitnessConstruction.K4OnlineKeyLabeling` unconditionally. -/
noncomputable def k4OnlineKeyLabeling_a0
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E CD)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (hGeom : K4CorridorGeomData D (materializeK4SliceCert env pi1 entries) E CD)
    (ha0 : env.c.a = 0)
    (hFanLt : ∀ j : Fin CD.R,
      (CD.core_sig j).g < (materializeK4SliceCert env pi1 entries).B0 ∧
      (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0)
    (hIcDddOpt : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) :
    K4OnlineKeyLabeling D (initSliceEnv_wf hcache hinit).1 E CD hAutoDom.deep_tau_mem := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hAutoDom.deep_tau_mem
  have hNoLf := a0_cutPat_noLeaf E CD ha0
  have hNoLeafInNonLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True) :=
    ⟨fun _ _ i _ => hNoLf i, fun j => by cases CD.step j <;> simp [hNoLf]⟩
  have hDom := k4OnlineCorridorDomain_of_autoParams hcache hinit hNd D E P0 rfl CD hMatch
    hGuards hFaceLens ⟨fun _ _ i _ => hNoLf i, fun j => by cases CD.step j <;> simp [hNoLf]⟩ hAutoDom
  have hSchLen := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.k4SchemaSlotLengths_of_excised_online hwf D E P0 CD hFaceLens
  obtain ⟨hAlDds, hAlA1, hAlStep⟩ :=
    DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.k4SlotAlignments_of_slotLengths D E P0 (onlineAutomatonSchema env entries) CD hSchLen
  refine {
    vkOf := witnessVkA0 D E CD
    ekOf := antisymmEkOf (rawEkA0 env CD)
    ekOf_antisymm := antisymmEkOf_symm _ (rawEkA0_noOpp env CD hGeom.hR4 hGeom.hB0_ge3)
    vkOf_deep := fun v hv => witnessVkA0_deep E CD hv
    vkOf_core := fun j => by
      rw [witnessVkA0_core E CD j]; simp [ha0]
    vkOf_step := fun j => by
      cases hst : CD.step j with
      | directSSO _ => trivial
      | singlePocket tip tipSig _ _ _ _ _ _ =>
        dsimp only; rw [witnessVkA0_step_single E CD j hst]
        have hF : (env.c.a == 1) = false := by rw [ha0]; decide
        change _ = (if (env.c.a == 1) = true then _ else _)
        rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte, DPState.ofShellSig]
      | doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        exact witnessVkA0_step_double E CD j hst
    face_keys_match := fun f hf => by
      by_cases hDdd : f ∈ dddFaces D
      · exact a0_ddd_face_keys_match hcache hinit hSlOk D E P0 CD hMatch ha0
          hAutoDom.deep_tau_mem rfl hIcDddOpt hDdd
      · have hMemAll : f ∈ ((List.finRange CD.R).flatMap fun j =>
            CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces)) :=
          CD.faces_perm.symm.mem_iff.mp (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hf, hDdd⟩))
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hMemAll
        rcases List.mem_append.mp hj with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp h1
            exact a0_coreFan_face_keys_match hcache hinit hpi1 D E P0 CD ha0 hDom hGeom
              (fun j' => (hAlA1 j').1) (fun j' => (hFanLt j').1) j t ht
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp h2
            exact a0_dds_face_keys_match hcache hinit hSlOk hpi1 D E P0 CD ha0 hDom hGeom
              hAlDds hAutoDom.deep_tau_mem (fun _ _ => rfl) j r hr
        · exact a0_step_face_keys_match hcache hinit hSlOk hpi1 hentSpec D E P0 CD ha0 hDom hGeom
            (fun j' => by
              have h := hAlStep j'
              cases hst : CD.step j' with
              | directSSO _ => rw [hst] at h; exact h
              | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.1
              | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.1)
            hFanLt (fun j' => by
              have h := hAutoDom.step_bounds j'
              cases hst : CD.step j' with
              | directSSO _ => trivial
              | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.2.1
              | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
            hAutoDom.deep_tau_mem (fun _ _ => rfl) j f h3
    bnd_keys_match := fun i =>
      a0_bnd_keys_match hcache hinit hSlOk hpi1 hentSpec D E P0 CD ha0 hDom hGeom
        ⟨fun j => (hAlA1 j).2.1, fun j => by
          have h := hAlStep j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.2.1
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.2⟩ i
    pad_keys_match := fun i hi => by
      have hLf := (Finset.mem_filter.mp hi).2
      have hF := hNoLf i
      unfold DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad at hLf
      cases hb : E.blocks i <;> simp [hb, isLeafBlock] at hLf hF
  }

/-! ## Section 6: Clean `a = 0` Payload-Exclusion Packaging Wrappers

NOTE: `FlowDuality.WitnessConstruction.K4SliceOnlineFrontend` (and `.of_a0`) hardcodes
`CD0:= k4CorridorDecomp_of_excised ...`, whose cyclic fan-face ordering is erased by
`Classical.choose`. `k4OnlineKeyLabeling_a0` instead operates on
`CD:= (canonicalizeCorridorDecomp ...).val` with `canonicalizeCorridorDecomp_geomData`.
Therefore the wrappers below invoke `k4Witness_balance_and_compat_of_keyLabeling` and
`k4Online_slice_excluded_of_excised` directly on `CD` (do NOT route through
`K4SliceOnlineFrontend.of_a0`). No `a = 1` proofs live in this module. -/

/-- Public mirror of `FlowDuality.FrontendWiring.fanSpan_of_initSliceEnv`. -/
theorem fanSpan_of_initSliceEnv_a0 {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSpan : checkRawSliceFanSpanGuard bun sl = true)
    (pi1 : Array Int) (entries : List Fc6PortEntry) :
    let cert := materializeK4SliceCert env pi1 entries
    env.p.gMax + 2 ≤ cert.B0 ∧
    (cert.maxC2 = true → (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax) + 2 ≤ cert.B0) := by
  obtain ⟨_, _, _, _, hpEq, _, hB, _, _, he1, ha, he2, _, _, _, _, _, hMaxEq, _, _⟩ :=
    initSliceEnv_wf hcache hinit
  have hB0Eq : (materializeK4SliceCert env pi1 entries).B0 = sl.B - sl.e1 - 2 * sl.e2 - sl.a := by
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
    change env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2 = _
    rw [hB, he1, he2, ha]; omega
  unfold checkRawSliceFanSpanGuard at hSpan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hSpan
  refine ⟨by rw [hpEq, hB0Eq]; exact hSpan.1, fun hmc => ?_⟩
  have hmc' : (sl.maxC2 == 1) = true := hMaxEq.symm.trans hmc
  rcases hSpan.2 with hF | hLe
  · rw [hmc'] at hF; cases hF
  · rw [hpEq, hB0Eq]; exact hLe

/-- Derive strict fan-length bounds `hFanLt` (`< B0`) from `fanSpan_of_initSliceEnv_a0`,
`K4SliceParamBoundsA0`, and `MatchesK4Family` (`a = 0`). -/
theorem hFanLt_of_paramBoundsA0
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSpan : checkRawSliceFanSpanGuard bun sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hC2Zero : (materializeK4SliceCert env pi1 entries).maxC2 = false → CD.c2Count = 0)
    (hPB : K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) E env entries CD) :
    ∀ j : Fin CD.R,
      (CD.core_sig j).g < (materializeK4SliceCert env pi1 entries).B0 ∧
      (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0 := by
  obtain ⟨hG, hMp⟩ := fanSpan_of_initSliceEnv_a0 hcache hinit hSpan pi1 entries
  intro j
  refine ⟨by have := hPB.core_g_le j; omega, ?_⟩
  have hSL := CD.step_len_ok j
  have hS1 := hPB.singlePocket_g_le j
  have hS2 := hPB.doublePocket_g_le j
  cases hst : CD.step j with
  | directSSO _ => dsimp only [K4CorridorStep.fanBnds, List.length_nil]; omega
  | singlePocket _ tipSig _ _ _ _ fanB _ =>
    rw [hst] at hSL hS1
    dsimp only [K4CorridorStep.fanBnds]
    rw [hSL.1]
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hSL.2.2 ha0, Bool.false_eq_true, ↓reduceIte]
    omega
  | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ fanB =>
    rw [hst] at hSL hS2
    have hmc : (materializeK4SliceCert env pi1 entries).maxC2 = true := by
      cases h : (materializeK4SliceCert env pi1 entries).maxC2 with
      | true => rfl
      | false =>
        have h0 := hC2Zero h
        rw [← CD.doublePocket_count_eq] at h0
        have hmem : j ∈ (List.finRange CD.R).filter fun k => (CD.step k).isDoublePocket :=
          List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩
        have hpos : 0 < ((List.finRange CD.R).filter fun k => (CD.step k).isDoublePocket).length :=
          List.length_pos_of_mem hmem
        omega
    have hMp' := hMp hmc
    dsimp only [K4CorridorStep.fanBnds]
    rw [hSL]; omega

/-- Derive `hIcDddOpt` from `checkK4OnlineSliceEnv` and exact equality
`r.dddFs.toList = (dddFaces D).toList.map (onlineDddFKeyOf D env)` for some `r ∈ intCoreItems env`. -/
theorem hIcDddOpt_of_dddFs_eq
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hEx : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env,
        r.dddFs.toList = (dddFaces D).toList.map (onlineDddFKeyOf D env)) :
    (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := by
  intro hIc f hf
  have hIcOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env = true := by
    unfold checkK4OnlineSliceEnv at hSlOk
    have hIcEnv : env.c.useIc = true := hIc
    simp only [hIcEnv, ↓reduceIte] at hSlOk
    by_cases hcf : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env) = true
    · rw [ite_eq_left hcf] at hSlOk; cases hSlOk
    · simpa using hcf
  obtain ⟨r, hr, hEq⟩ := hEx hIc
  obtain ⟨row, hrow, _⟩ := streamAllOpt_some_of_mem hIcOk hr
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreRowOf at hrow
  let g : FKey → Option Nat := fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx
  obtain ⟨dddIdxs, hM, _⟩ := option_bind_some_inv hrow
  rw [Array.mapM_eq_mapM_toList] at hM
  cases hl : r.dddFs.toList.mapM g with
  | none =>
    have hnone : r.dddFs.toList.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) = none := hl
    rw [hnone] at hM; cases hM
  | some ys =>
    have hMem : ∀ (l : List FKey) (zs : List Nat),
        l.mapM g = some zs →
        ∀ fk ∈ l, ∃ idx val, env.faceSlotOpt fk = some (idx, val) := by
      intro l; induction l with
      | nil => intro _ _ _ hfk; cases hfk
      | cons x rest ih =>
        intro zs hzs fk hfk
        rw [List.mapM_cons] at hzs
        cases hfx : env.faceSlotOpt x with
        | none => simp [g, hfx] at hzs
        | some p =>
          rcases List.mem_cons.mp hfk with rfl | hrest
          · exact ⟨p.1, p.2, hfx⟩
          · have hgx : g x = some p.1 := by simp [g, hfx]
            simp only [hgx] at hzs
            cases hmr : rest.mapM g with
            | none => simp [hmr] at hzs
            | some zs' => exact ih zs' hmr fk hrest
    exact hMem r.dddFs.toList ys hl (onlineDddFKeyOf D env f)
      (by rw [hEq]; exact List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩)

/-- **Closed Single-Slice `CompactStream.Payload` Exclusion Theorem (`a = 0`)**:
wires `checkK4OnlineBundlePayload`, `checkK4BundlePayloadAllGuards`,
`hNo00Case_of_initSliceEnv`, `canonicalizeCorridorDecomp` (with
`canonicalizeCorridorDecomp_geomData`), `k4AutoParamsDomain_of_paramBoundsA0`,
`hFanLt_of_paramBoundsA0`, `k4OnlineKeyLabeling_a0`,
`k4Witness_balance_and_compat_of_keyLabeling`, and `k4Online_slice_excluded_of_excised`
directly — discharging `hdPos`, `hM29Empty`, `hLayout`, `hCapDecomp`, `noP3` (`m = 30`),
`nonAdjD2` (`m = 30`), `no00`, `leafKind`, `leafStable`, `noLeafInNonLp`, `hFanLt`,
`hGeom`, `keyLabeling`, `ZeroFootprintBalance`, `K4PShellAligned`, `K4SchemaOracleCompat`,
and `K4OnlineCorridorDomain`.

Remaining explicit hypotheses: `ha0`, `hMultiDeep`, `hNonAdjD2M29`, and per-slice
`hParamsA0` (`hNoP3M29`, `K4SliceParamBoundsA0`, `hIcDddOpt`). -/
theorem k4_slice_payload_final_closed_a0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundlePayload cache bunPayload potPayload = true)
    (hGuard : checkK4BundlePayloadAllGuards bunPayload = true)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : bunPayload.decode = some rawBun)
    (hDecP : potPayload.decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (si : Nat) (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0Sl : (bun.slices.getD si default).a = 0)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hNonAdjD2M29 : D.m = 29 → NonAdjacentTwoDeep D → False)
    (hParamsA0 :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hSlOk : checkK4OnlineSliceEnv env = true)
        (_hcache : K2CacheVerified eval cache)
        (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D)
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
        (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
          D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
        (hNoP3M29 : D.m = 29 →
          let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
            (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
          ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1),
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
          (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
        let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
          (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
          (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
        let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
          hT.2.2.1.elim hNoP3M29 (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
        let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
        K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
        ((materializeK4SliceCert env pi1 entries).useIntCore = true →
          ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)))
    (hNoP3M29 :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0),
        D.m = 29 →
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        ∀ v ∈ survivingPureShell D ec.E,
          (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1) :
    False := by
  have hdPos := hdPos_of_cover D hT
  have hNonAdjD2 : NonAdjacentTwoDeep D → False := fun hNA =>
    hT.2.2.1.elim (fun hm29 => hNonAdjD2M29 hm29 hNA) (fun hm30 => nonAdjD2_excluded_of_m30 D hT hm30 hNA)
  rcases deepGraphConnected_or_nonAdjD2_of_cover D hdPos hMultiDeep with hConn | hNonAdj
  · unfold checkK4BundlePayloadAllGuards at hGuard
    simp only [Bool.and_eq_true] at hGuard
    obtain ⟨hDenF, hCm4, hNd⟩ :=
      checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hDecB hBun hsi
    have hSpan := checkRawSliceFanSpanGuard_of_bundlePayload hGuard.1.2 hDecB hBun hsi
    have hNo00Sl := checkRawSliceNo00Guard_of_bundlePayload hGuard.2 hDecB hBun hsi
    unfold checkK4OnlineBundlePayload at hok
    rw [hDecB, hDecP] at hok; dsimp only at hok
    rw [hBun, hPots] at hok; dsimp only at hok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool cache bun
        (bun.slices.getD si default) (pots.getD si default) = true :=
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok.2 si hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwfPair := initSliceEnv_wf hcache hinit
      have hwf := hwfPair.1
      have ha0Env : env.c.a = 0 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _⟩ := hwfPair
        rw [ha]; exact ha0Sl
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      have hOnline := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      have hBoxCert : checkK4SliceMatchesBox (materializeK4SliceCert env pi1 entries) box = true := by
        rw [checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit box]; exact hBox
      have hMatch := (matchesK4Family_of_domainBox D hT hchk hBoxCert hMem).1
      have hC2Price : (materializeK4SliceCert env pi1 entries).maxC2 = true →
          doublePocketCount D = 0 → 0 ≤ (materializeK4SliceCert env pi1 entries).M2 :=
        c2Price_nonneg_of_initSliceEnv D box hMem hcache hinit hDenF hC2Box pi1 entries
      have hGuards := k4PocketAndFanGuards_of_domainBox D hT hchk hBoxCert hMem hC2Price
      have ha0C : (materializeK4SliceCert env pi1 entries).a = 0 := ha0Env
      have hNo00Case := hNo00Case_of_initSliceEnv (pi1 := pi1) (entries := entries)
        hcache hinit hNo00Sl D hchk hMatch
      let hM29Empty := hM29Empty_of_cover D hT
      let hLayout := hLayout_of_cover D hT
      let hCapDecomp := hCapDecomp_of_cover D hT
      let lk := K4LeafKindMatchesCert.of_a0 (cert := materializeK4SliceCert env pi1 entries)
        D (hMatch.a_eq.trans ha0C)
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp (K4LeafExcisionStable.of_a0 D ec.E ha0C)).2
      let hNoP3M29' := hNoP3M29 env pi1 entries hwf hchk hMatch ha0C
      let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
          (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
        hT.2.2.1.elim hNoP3M29' (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
      let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      have hFaceLens := CDsub.property.1
      have hNoLeafInNonLp := CDsub.property.2.2.1
      have hSigInv := CDsub.property.2.2.2
      have hGeom := canonicalizeCorridorDecomp_geomData D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0C
      obtain ⟨hPB, hIcDddOpt⟩ := hParamsA0 env pi1 entries hwf hinit hSlOk hcache
        (fun hmc hfac => by
          have hb : (env.c.maxC2 && env.p.factoredC6 == 1) = true := by simp [hmc, hfac]
          simpa only [hb, ↓reduceIte] using hentSpec)
        hchk hMatch hGuards hConn ha0C
        hNo00Case hNoP3M29'
      have hNoLeaf : ec.E.excisedLeafSites = ∅ :=
        Finset.card_eq_zero.mp (by rw [excisedComplex_leaves_card_eq_leafBlocks ec.E, ec.leafCount, ha0C])
      have hSubCounts := canonicalizeCorridorDecomp_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      have hGuardsAt := (k4ExcisedPocketGuards_of_noLeaf hMatch hGuards hNoLeaf ha0C).castCounts hSubCounts.1 hSubCounts.2
      have hAutoDom := k4AutoParamsDomain_of_paramBoundsA0 hcache hinit hSpan D ec.E CDsub.val hMatch ha0C hGuardsAt.c2_zero
        ⟨hSigInv.1, fun j => by have h := hSigInv.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩ hPB
      have hFanLt := hFanLt_of_paramBoundsA0 hcache hinit hSpan D ec.E CDsub.val hMatch ha0C hGuardsAt.c2_zero hPB
      let L := k4OnlineKeyLabeling_a0 hcache hinit hSlOk hNd hpi1 hentSpec D ec.E CDsub.val hMatch
        hGuardsAt hFaceLens hAutoDom hGeom ha0C hFanLt hIcDddOpt
      have hClosed := k4Witness_balance_and_compat_of_keyLabeling hcache hinit hSlOk hCm4
        hpi1 hentSpec D ec.E CDsub.val hMatch ec.cm4Kind
        ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
        hAutoDom hNd hGuardsAt hFaceLens L
        (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)
      obtain ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩ := hClosed
      exact k4Online_slice_excluded_of_excised D hT hchk hMatch
        (excisedComplexWithPad ec.E (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        (onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm)
        hBal (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
        hOnline (corridorDecompWithPad CDsub.val (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        hGuardsAt hPShell hCompat hDom
  · exact hNonAdj.elim hNonAdjD2

/-- **Closed Box-Union `CompactStream.Payload` Exclusion Theorem (`a = 0`)**:
mirrors `FlowDuality.WitnessConstruction.k4_box_union_payload_closed` using `checkK4ShardPayloadsAllGuards`
and `k4_slice_payload_final_closed_a0`. -/
theorem k4_box_union_payload_final_closed_a0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (hGuard : checkK4ShardPayloadsAllGuards bunPayloads = true)
    (targetBox : DomainBox) (boxes : List DomainBox)
    (hCover : checkBoxUnionCovers targetBox boxes = true)
    (hMem : extractDomainPoint D ∈ targetBox)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hNonAdjD2M29 : D.m = 29 → NonAdjacentTwoDeep D → False)
    (hAssign : ∀ box ∈ boxes, ∀ (cache : K2VerifiedCache), K2CacheVerified eval cache →
      ∃ (bi si : Nat) (hbi : bi < bunPayloads.size) (_hpi : bi < potPayloads.size)
        (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
        bunPayloads[bi].decode = some rawBun ∧
        potPayloads[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧
        decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        (bun.slices.getD si default).a = 0 ∧
        (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
          (hwf : SliceEnvWF eval env)
          (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
          (_hSlOk : checkK4OnlineSliceEnv env = true)
          (_hcache : K2CacheVerified eval cache)
          (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
          (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
          (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
          (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
          (hConn : DeepGraphConnected D)
          (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
          (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
            D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
          (hNoP3M29 : D.m = 29 →
            let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
              (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
            ∀ v ∈ survivingPureShell D ec.E,
              (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1),
          let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
            (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
          let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
            (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
          let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
            (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
            (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
          let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
              (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
            hT.2.2.1.elim hNoP3M29 (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
          let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
          K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
          ((materializeK4SliceCert env pi1 entries).useIntCore = true →
            ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))) ∧
        (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
          (hwf : SliceEnvWF eval env)
          (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
          (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
          (ha0 : (materializeK4SliceCert env pi1 entries).a = 0),
          D.m = 29 →
          let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
            (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
          ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1)) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  obtain ⟨box, hboxMem, hMemBox⟩ :=
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.checkBoxUnionCovers_sound hCover (extractDomainPoint D) hMem
  obtain ⟨bi, si, hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, hsi, hBox, hC2Box, ha0Sl,
    hParamsA0, hNoP3M29⟩ := hAssign box hboxMem cache hcache
  exact k4_slice_payload_final_closed_a0 D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) (checkK4BundlePayloadAllGuards_of_shard hGuard hbi)
    hdB hdP hB hP si hsi box hBox hC2Box hMemBox ha0Sl hMultiDeep hNonAdjD2M29 hParamsA0 hNoP3M29

/-- **Closed Core-Peel `CompactStream.Payload` Exclusion Theorem (`a = 0`)**:
mirrors `FlowDuality.WitnessConstruction.k4_core_peel_payload_closed` using `checkK4ShardPayloadsAllGuards`
and `k4_slice_payload_final_closed_a0`. -/
theorem k4_core_peel_payload_final_closed_a0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (hGuard : checkK4ShardPayloadsAllGuards bunPayloads = true)
    (rec : CorePeelRecord)
    (hDisj : checkExactDisjointPeel rec.parentTuples rec.peeledTuples rec.exclTuples = true)
    (bi si : Nat) (hbi : bi < bunPayloads.size) (hpi : bi < potPayloads.size)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : bunPayloads[bi].decode = some rawBun)
    (hDecP : potPayloads[bi].decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0Sl : (bun.slices.getD si default).a = 0)
    (coreTupleOf : SliceEnv → Array Int → List Fc6PortEntry → List Nat)
    (hInParent : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.parentTuples)
    (hPeelRefuted : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.peeledTuples → False)
    (hExclEq : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      coreTupleOf env pi1 entries ∈ rec.exclTuples →
      ∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
        ct.degs.toList ≠ coreTupleOf env pi1 entries)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hNonAdjD2M29 : D.m = 29 → NonAdjacentTwoDeep D → False)
    (hParamsA0 :
      ∀ (cache : K2VerifiedCache) (_hcache : K2CacheVerified eval cache)
        (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hSlOk : checkK4OnlineSliceEnv env = true)
        (_hcache : K2CacheVerified eval cache)
        (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D)
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
        (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
          D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
        (hNoP3M29 : D.m = 29 →
          let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
            (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
          ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1),
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
          (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
        let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
          (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
          (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
        let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
          hT.2.2.1.elim hNoP3M29 (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
        let CDsub := canonicalizeCorridorDecomp D hT hchk hMatch ec.E hGuards hConn hCoreE hWF hNoP3 hNo00Case
        coreTupleOf env pi1 entries ∈ rec.exclTuples →
        (∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
          ct.degs.toList ≠ coreTupleOf env pi1 entries) →
        K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
        ((materializeK4SliceCert env pi1 entries).useIntCore = true →
          ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)))
    (hNoP3M29 :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0),
        D.m = 29 →
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        ∀ v ∈ survivingPureShell D ec.E,
          (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  exact k4_slice_payload_final_closed_a0 D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) (checkK4BundlePayloadAllGuards_of_shard hGuard hbi)
    hDecB hDecP hBun hPots si hsi box hBox hC2Box hMem ha0Sl hMultiDeep hNonAdjD2M29
    (fun env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0 hNo00Case hNoP3M29' => by
      have hSplit := (checkExactDisjointPeel_sound hDisj).1 (coreTupleOf env pi1 entries) |>.mp
        (hInParent env pi1 entries)
      rcases hSplit with hPeel | hExcl
      · exact (hPeelRefuted env pi1 entries hPeel).elim
      · exact hParamsA0 cache hcache' env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0
          hNo00Case hNoP3M29' hExcl (hExclEq env pi1 entries hExcl))
    hNoP3M29

/-- **Effective-Fan Variant of `k4_slice_payload_final_closed_a0`** (for `a = 0, no00 = false`
slices such as `fd[174] = w4_b18_d2_e1_c21_gthr3` where raw `fanDegree D s = 2` while
`(neighbors D.center s ∩ D.interiorSites).card + 1 + gThrPrice ≤ siteDegree D s` holds via
an excised `.singleEar` backing face). Accepts explicit `MatchesK4Family` and
`K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D)` directly instead of
requiring `checkRawSliceMatchesBox` to pass `gThrPrice ≤ box.gCore.lo`. -/
theorem k4_slice_payload_final_closed_a0_effFan
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundlePayload cache bunPayload potPayload = true)
    (hGuard : checkK4BundlePayloadAllGuards bunPayload = true)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDecB : bunPayload.decode = some rawBun)
    (hDecP : potPayload.decode = some rawPot)
    (hBun : decodeK4RawBundle rawBun = some bun)
    (hPots : decodeK4Pot rawPot = some pots)
    (si : Nat) (hsi : si < bun.slices.size)
    (ha0Sl : (bun.slices.getD si default).a = 0)
    (hNo00F : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env →
      (materializeK4SliceCert env pi1 entries).no00 = false)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hNonAdjD2M29 : D.m = 29 → NonAdjacentTwoDeep D → False)
    (hMatchGuards :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (_hwf : SliceEnvWF eval env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true),
        MatchesK4Family D (materializeK4SliceCert env pi1 entries) ∧
        K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
          (singlePocketCount D) (doublePocketCount D))
    (hParamsA0 :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (_hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none = some env)
        (_hSlOk : checkK4OnlineSliceEnv env = true)
        (_hcache : K2CacheVerified eval cache)
        (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → buildFc6Entries env = some entries)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
          (singlePocketCount D) (doublePocketCount D))
        (hConn : DeepGraphConnected D)
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
        (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false)
        (hNoP3M29 : D.m = 29 →
          let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
            (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
          ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1),
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
          (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
        let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
          (hM29Empty_of_cover D hT) (hLayout_of_cover D hT) (hCapDecomp_of_cover D hT)
          (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
        let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
            (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
          hT.2.2.1.elim hNoP3M29 (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
        let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
          hGuards.gThr_witness hConn hCoreE hWF hNoP3
          (K4No00Guard.of_false hNo00)
        K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
        ((materializeK4SliceCert env pi1 entries).useIntCore = true →
          ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)))
    (hNoP3M29 :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (ha0 : (materializeK4SliceCert env pi1 entries).a = 0),
        D.m = 29 →
        let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
          (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
        ∀ v ∈ survivingPureShell D ec.E,
          (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1) :
    False := by
  have hdPos := hdPos_of_cover D hT
  have hNonAdjD2 : NonAdjacentTwoDeep D → False := fun hNA =>
    hT.2.2.1.elim (fun hm29 => hNonAdjD2M29 hm29 hNA) (fun hm30 => nonAdjD2_excluded_of_m30 D hT hm30 hNA)
  rcases deepGraphConnected_or_nonAdjD2_of_cover D hdPos hMultiDeep with hConn | hNonAdj
  · unfold checkK4BundlePayloadAllGuards at hGuard
    simp only [Bool.and_eq_true] at hGuard
    obtain ⟨_, hCm4, hNd⟩ :=
      checkRawSliceWitnessGuards_of_bundlePayload hGuard.1.1 hDecB hBun hsi
    have hSpan := checkRawSliceFanSpanGuard_of_bundlePayload hGuard.1.2 hDecB hBun hsi
    unfold checkK4OnlineBundlePayload at hok
    rw [hDecB, hDecP] at hok; dsimp only at hok
    rw [hBun, hPots] at hok; dsimp only at hok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool cache bun
        (bun.slices.getD si default) (pots.getD si default) = true :=
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok.2 si hsi
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwfPair := initSliceEnv_wf hcache hinit
      have hwf := hwfPair.1
      have ha0Env : env.c.a = 0 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _⟩ := hwfPair
        rw [ha]; exact ha0Sl
      obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
      have hOnline := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
      obtain ⟨hMatch, hGuards0⟩ := hMatchGuards env pi1 entries hwf hinit hchk
      have ha0C : (materializeK4SliceCert env pi1 entries).a = 0 := ha0Env
      have hNo00 := hNo00F env pi1 entries hinit
      let hM29Empty := hM29Empty_of_cover D hT
      let hLayout := hLayout_of_cover D hT
      let hCapDecomp := hCapDecomp_of_cover D hT
      let lk := K4LeafKindMatchesCert.of_a0 (cert := materializeK4SliceCert env pi1 entries)
        D (hMatch.a_eq.trans ha0C)
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp (K4LeafExcisionStable.of_a0 D ec.E ha0C)).2
      let hNoP3M29' := hNoP3M29 env pi1 entries hwf hchk hMatch ha0C
      let hNoP3 : ∀ v ∈ survivingPureShell D ec.E,
          (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1 :=
        hT.2.2.1.elim hNoP3M29' (fun hm30 => noP3_survivingPureShell_of_m30 D hT hm30 ec.E)
      let CDsub := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch ec.E
        hGuards0.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
      have hFaceLens := CDsub.property.1
      have hNoLeafInNonLp := CDsub.property.2.2.1
      have hSigInv := CDsub.property.2.2.2
      have hGeom := canonicalizeCorridorDecomp_sameCert_geomData_gThr D hT hchk hMatch ec.E
        hGuards0.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00) ha0C
      obtain ⟨hPB, hIcDddOpt⟩ := hParamsA0 env pi1 entries hwf hinit hSlOk hcache
        (fun hmc hfac => by
          have hb : (env.c.maxC2 && env.p.factoredC6 == 1) = true := by simp [hmc, hfac]
          simpa only [hb, ↓reduceIte] using hentSpec)
        hchk hMatch hGuards0 hConn ha0C
        hNo00 hNoP3M29'
      have hNoLeaf : ec.E.excisedLeafSites = ∅ :=
        Finset.card_eq_zero.mp (by rw [excisedComplex_leaves_card_eq_leafBlocks ec.E, ec.leafCount, ha0C])
      have hRed := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPocketCounts_eq_of_noLeaf ec.E hNoLeaf
      have hSubCounts := canonicalizeCorridorDecomp_sameCert_counts_gThr D hT hchk hMatch ec.E
        hGuards0.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
      have hGuardsAt := hGuards0.castCounts (hSubCounts.1.trans hRed.2.2.1) (hSubCounts.2.trans hRed.2.2.2)
      have hAutoDom := k4AutoParamsDomain_of_paramBoundsA0 hcache hinit hSpan D ec.E CDsub.val hMatch ha0C hGuardsAt.c2_zero
        ⟨hSigInv.1, fun j => by have h := hSigInv.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩ hPB
      have hFanLt := hFanLt_of_paramBoundsA0 hcache hinit hSpan D ec.E CDsub.val hMatch ha0C hGuardsAt.c2_zero hPB
      let L := k4OnlineKeyLabeling_a0 hcache hinit hSlOk hNd hpi1 hentSpec D ec.E CDsub.val hMatch
        hGuardsAt hFaceLens hAutoDom hGeom ha0C hFanLt hIcDddOpt
      have hClosed := k4Witness_balance_and_compat_of_keyLabeling hcache hinit hSlOk hCm4
        hpi1 hentSpec D ec.E CDsub.val hMatch ec.cm4Kind
        ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CDsub.val.step j <;> rw [hst] at h <;> exact h⟩
        hAutoDom hNd hGuardsAt hFaceLens L
        (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)
      obtain ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩ := hClosed
      exact k4Online_slice_excluded_of_excised D hT hchk hMatch
        (excisedComplexWithPad ec.E (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        (onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm)
        hBal (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
        hOnline (corridorDecompWithPad CDsub.val (witnessPadParamsOf D hwf ec.E CDsub.val hAutoDom.deep_tau_mem))
        hGuardsAt hPShell hCompat hDom
  · exact hNonAdj.elim hNonAdjD2

end DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
