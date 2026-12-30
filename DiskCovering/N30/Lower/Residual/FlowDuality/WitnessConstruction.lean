module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
import Mathlib.Tactic

@[expose] public section

/-!
Caller-side witness closure for the `K4` end-to-end online flow-duality bridge
(`FlowDuality.ExclusionBridge`):

1. **Decidable Slice/Bundle/Payload Witness Guards & `initSliceEnv` Deep Recovery**:
   - Explicitly isolates the slice+box `maxC2 → (1 ≤ box.c2.lo ∨ 0 ≤ sl.M2)` check
     (`checkRawSliceC2PriceBoxGuard`) for `hC2Price` (covering both `M2 ≥ 0` slices
     and exact-`c2 = 1` slices with `M2 < 0` where `doublePocketCount D = 0` is
     excluded by `box.c2.lo ≥ 1`), together with bundle/shard guards
     `checkRawSliceCm4PtMode` (`kind = 103 → ptMode = 4`), `0 < bun.denF`,
     and `tauAll` injectivity (`checkArrNodup`).
   - Recovers all `initSlicePrep`/`initSliceTables` field identities (`M2`, `den`,
     `L`, `isD1Prune`, `tauBnd`, `tauInt`, `activeTaus`, `tauAll`, `gbs`, `ptMode`)
     and certified `sliceCertifiedK2Oracle` slot lookup specifications.

2. **Unconditional Excised Complex, Well-Formedness, `K4No00Guard` & `ZeroFootprintBalance`**:
   - Builds `E: K4ExcisedComplex D cert.B0` directly from `D`, `hT`, `hMatch`
     (unconditionally for `a = 0`, and under `K4LeafKindMatchesCert` for `a = 1`),
     proving `E.excisedLeafSites = attachedLeafSites D`, `ExcisedCoreBlockCover D E`,
     `hEarCov`, `hCm4`, `hE1`, `hE2`, `hA`, `K4ExcisedWellFormed D cert E`,
     `K4No00Guard D cert`, and `ZeroFootprintBalance` (including `PadMatchesWeights`
     when `a = 1`, preserved under `excisedComplexWithPad`).

3. **`K4SchemaSlotLengths` & `K4OnlineCorridorDomain` Closure**:
   - Unconditionally discharges `K4SchemaSlotLengths` and slot-alignment
     (`dds_slots_aligned`, `a1_slots_aligned`, `step_slots_aligned`, `padBlocks_perm`,
     `a3_ear2_fac_zero_pads`, `a3_ear2_g_pos`, `tauAll_eq_imp_eq`, `isD1Prune_false`,
     `a3Ear2_fac_faceSlots_empty`).
   - Discharges all `K4OnlineCorridorDomain` item-membership clauses (`a1`, `a2`, `a3`,
     `a3_ear`, unfactored/factored `a3_ear2`, `condC`, `intCore`) from clean
     finite-domain `AutoParams` bounds (`K4AutoParamsDomain`).

4. **Online Dual Price Witness `P`, `K4PShellAligned` & `K4SchemaOracleCompat`**:
   - Constructs `P: K4DualPriceData D cert` directly from `(env, CD, E)` with
     separate `sT`/`sM` shell prices on double pockets, proving `K4PShellAligned`
     unconditionally and discharging `K4SchemaOracleCompat` (`faceIdx_lt`, `bndIdx_lt`,
     `padIdx_lt`, `padMatch`, `bndCompat`, `bndAlign`, `faceAlign`) and `PadMatchesWeights`.

5. **`CompactStream.Payload`-Parameterized Dispatch-Ready Closures**:
   - `k4_slice_payload_closed`,
   - `k4_box_union_payload_closed`,
   - `k4_core_peel_payload_closed`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction

open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S fdivPos)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeFace_unique
   rawOOOEars_face_val oooBoundaryEdges fanDegree zeroFanCount maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount
   pureShellSites deepShellSites singlePocketCount doublePocketCount
   earOwnedEdges earOwnedEdges_card earOwnedEdges_pairwiseDisjoint
   earOwnedEdges_subset_ooo)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep ownerPrev ownerPrev_ownerNext GlobalDualWeights dualFaceWeight)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (ownerStep_eq_boundaryShift)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (directed_edge_owners)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (IntCoreTuple K4Kind K4TransEdge K4SliceCert checkK4Slice checkK4Slice_header_invariants evalN23Term)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces PadParams activeBoundaryCount MatchesK4Family)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint checkNo00Immune zeroFanCount_le_one_of_budget
   checkBoxUnionCovers checkBoxUnionCovers_sound
   checkExactDisjointPeel checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (checkK4Slice_full_guards
   checkK4SliceMatchesBox matchesK4Family_of_domainBox
   eq17LeftWeight eq17RightWeight K4ExcisionBlock K4ExcisedComplex
   deepDssCount deepDdsCount deepDddCount deepBranchCount deepVoronoiEdges
   deep_incident_face_partition
   K4DualPriceData buildK4GlobalDualWeights buildK4GlobalDualWeights_L
   buildK4GlobalDualWeights_p_deep buildK4GlobalDualWeights_p_shell
   buildK4GlobalDualWeights_p_bnd buildK4GlobalDualWeights_wL buildK4GlobalDualWeights_wR)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert K2PadCert CertifiedK2Oracle
   FaceVertexAlignment BoundaryWeightAlignment BlockBoundarySpecCompat
   blockIsLeafPad blockPadParamsOpt excisedLeafPadBlocks)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CutKind K4CutPair K4ShellSig K4Ear2Orient K4AutomatonSchema
   OPCoreGraph opCoreCatalog canonAutVec K4OuterplanarCoreMatch
   classify_outerplanar_deep_core coreTupleOfMatch coreTupleOfEuler
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind
   K4PocketAndFanGuards k4PocketAndFanGuards_of_domainBox K4PocketGuardsAt
   K4CorridorStep K4CorridorDecomp cutPairAt
   corridorPbIn corridorPbOut corridorBndsPerm)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf earQuadBlockOf earQuadBlockOf_bndEdges earQuadBlockOf_faces_owned_edges
   earQuadBlockOf_zeroFootprintBalance
   excisedComplex_of_block_partition castExcisedComplex castExcisedComplex_blocks
   block_excisedBndEdges_card
   PadMatchesWeights PhysicalLeaf3Step AttachedLeafKind attachedLeaf_classify
   attachedLeafActiveB0)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout OOOCapDecomposition)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected blockLeafParent survivingPureShell
   survivingDoublePocketSites survivingSinglePocketCount survivingDoublePocketCount
   Leaf4Cm4WellFormed K4ExcisedWellFormed ExcisedCoreBlockCover K4No00Guard
   K4CorridorFaceLengths k4CorridorDecomp_of_excised_withLengths
   k4CorridorDecomp_of_excised k4CorridorDecomp_of_excised_faceLengths
   k4CorridorDecomp_of_excised_counts
   K4ExcisedPocketGuards k4ExcisedPocketGuards_of_noLeaf
   excisedComplex_leaves_card_eq_leafBlocks
   K4SchemaSlotLengths K4PShellAligned
   schemaCoreFaceVals schemaDdsFaceVals schemaStepFaceVals
   schemaAllNonDddFaceKeys schemaAllNonDddFaceVals schemaFaceIdxOf
   schemaCoreBndVals schemaStepBndVals schemaAllBndKeys schemaAllBndVals schemaBndIdxOf
   schemaCorePadVals schemaStepPadVals schemaAllPadKeys schemaAllPadVals schemaPadIdxOf)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (FastMap FastMapWF K2EvaluatorSpec K2VerifiedCache K2CacheVerified
   VKey EKey FKey BBase BSpec DPState CutPat AutoParams DonorMaps
   K4RawBundle K4RawSlice K4PotSlice SlicePrep SliceTables SliceEnv SliceEnvWF
   Fc6PortEntry initSlicePrep initSliceTables initSliceEnv initSliceEnv_wf
   buildDonorMaps buildSliceCtx sliceAutoParams scaleFla
   buildTauBnd buildTauInt activeTausOf isActiveTau tauAllOf buildSigmas buildGbs
   decodeK4RawBundle decodeK4Pot decodeExclCoreTuples
   checkRawSliceMatchesBox checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox
   pairToCutPair cutPairToPair cutPatFromKinds pairIdxOf getPairs
   a1FanOf a1Items a2Xb0Items a2Xb1Items a2PsiItems a3Items a3EarShapeOf a3EarTipsOf
   a3EarItems a3Ear2UnfacItems a3Ear2FacItems ear2DomainItems
   condBItems condCItems intCoreItems ICRow mAlphaIndex mAlphaAdmissible
   mkDDDFace mkSDDFace mkDSSFace mkSSOFace sooFanStd sooFanLp
   buildEar1StdShape buildEar2Shape applyFanCutPat splitFaceSlots
   resolveFaceList resolveBndList
   toUnshiftedFaceSpec toUnshiftedBoundarySpec toUnshiftedPadParams
   fc6GetW buildFc6Entries sliceCertifiedK2Oracle
   materializeK4SliceCert onlineAutomatonSchema K4OnlineTransitionComplete
   checkK4OnlineSliceEnv checkK4OnlineSliceBool checkK4OnlineBundleBool
   checkK4OnlineBundlePayload checkK4OnlineShardBool checkK4OnlineShardPayloads
   checkK4OnlineSliceEnv_checkK4Slice checkK4OnlineSliceEnv_complete
   tD tDi tS tS_LP tS_EAR tS_EAR2_T tS_EAR2_M tPAD)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisionBlockWithPad excisionBlockWithPad_startIdx excisionBlockWithPad_stepLen
   excisionBlockWithPad_excisedBndEdges excisionBlockWithPad_excisedFaces
   excisionBlockWithPad_excisedLeaves
   excisionBlockWithPad_isSingleEarBlock excisionBlockWithPad_isQuadBlock
   excisionBlockWithPad_isLeafBlock excisionBlockWithPad_blockCutKind
   excisionBlockWithPad_blockLeafParent excisionBlockWithPad_blockPadParamsOpt
   excisedComplexWithPad excisedComplexWithPad_survivingFaces
   excisedComplexWithPad_excisedLeafSites excisedComplexWithPad_survivingShell
   excisedCoreBlockCover_of_excised k4ExcisedWellFormed_of_excised
   k4No00Guard_of_cover K4SchemaOracleCompat K4OnlineCorridorDomain
   k4Online_slice_excluded_of_excised
   initSliceEnv_indexMaps_wf splitFaceSlots_len applyFanCutPat_len
   stepIsSingleAt stepIsDoubleAt k4SchemaSlotLengths_of_online
   blockBoundarySpecCompat_of_toUnshiftedBoundarySpec
   boundaryWeight_L_wL_wR_of_toUnshiftedBoundarySpec
   deepGraphConnected_or_nonAdjD2_of_cover
   checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (NonAdjacentTwoDeep)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (CorePeelRecord)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open scoped BigOperators Classical

/-! ## Section 1: Decidable Slice/Payload Guards & `initSliceEnv` Deep Recovery -/

/-- Decidable pairwise-distinctness check on a finite `Array α`. -/
def checkArrNodup {α : Type} [BEq α] [Inhabited α] (arr : Array α) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx arr.size fun i =>
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx arr.size fun j =>
      !(i != j && arr.getD i default == arr.getD j default)

theorem checkArrNodup_sound {α : Type} [BEq α] [LawfulBEq α] [Inhabited α]
    {arr : Array α} (h : checkArrNodup arr = true) :
    ∀ (i j : Nat), i < arr.size → j < arr.size →
      arr.getD i default = arr.getD j default → i = j := by
  intro i j hi hj heq
  by_contra hne
  have hi' := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp h i hi
  have hj' := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hi' j hj
  simp [hne, heq] at hj'

/-- Decidable slice+box guard for `hC2Price` (`cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2`):
accepts every slice with `maxC2 = 0`, every exact-`c2 = 1` slice-box pair (`1 ≤ box.c2.lo`,
where `doublePocketCount D = 0` is impossible for `extractDomainPoint D ∈ box`), and every
`maxC2 = 1` slice with `0 ≤ sl.M2`.
(`FlowDuality.checkK4Slice` and `Bridges.FlowDualityOnline.checkHeaderGuards` check
`!maxC2 → M2 == 0` but do NOT enforce `0 ≤ M2` when `maxC2 = true`.) -/
@[inline] def checkRawSliceC2PriceBoxGuard (sl : K4RawSlice) (box : DomainBox) : Bool :=
  !(sl.maxC2 == 1) || decide (1 ≤ box.c2.lo) || decide (0 ≤ sl.M2)

/-- Decidable `kind = 103 → ptMode = 4` check on one raw slice's donor table. -/
@[inline] def checkRawSliceCm4PtMode (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if bun.kind == 103 then (bun.donors.getD sl.pid default).ptMode == 4 else true

/-- Combined decidable bundle-level witness-closure guard for one raw slice `(bun, sl)`:
1. `bun.kind = 103 → donor.ptMode = 4` (`leaf4Cm4` `BlockBoundarySpecCompat`),
2. pairwise distinctness of `tauAllOf (sliceAutoParams bun sl)` (`tauAll_eq_imp_eq`). -/
@[inline] def checkRawSliceWitnessGuards (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  checkRawSliceCm4PtMode bun sl &&
  checkArrNodup (tauAllOf (sliceAutoParams bun sl))

/-- Bundle-level decidable witness-closure guard (`0 < bun.denF` plus every slice). -/
def checkRawBundleWitnessGuards (bun : K4RawBundle) : Bool :=
  decide (0 < bun.denF) &&
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bun.slices.size fun i =>
    checkRawSliceWitnessGuards bun (bun.slices.getD i default)

/-- `CompactStream.Payload`-level witness-closure guard for one bundle payload. -/
def checkK4BundlePayloadWitnessGuards (bunPayload : Payload) : Bool :=
  match bunPayload.decode with
  | some rawBun =>
    match decodeK4RawBundle rawBun with
    | some bun => checkRawBundleWitnessGuards bun
    | none => false
  | none => false

/-- `CompactStream.Payload`-level witness-closure guard for a shard of bundle payloads. -/
def checkK4ShardPayloadsWitnessGuards (bunPayloads : Array Payload) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p => checkK4BundlePayloadWitnessGuards p
    | none => false

/-- Extract `SlicePrep` and `SliceTables` field identities directly from
`Bridges.FlowDualityOnline.initSliceEnv = some env`. -/
theorem initSliceEnv_extra_fields {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.M2 = scaleFla sl.M2 bun.denF ∧
    env.c.den = bun.den ∧
    env.c.L = env.dm.L ∧
    env.isD1Prune = (sl.d == 1 && env.p.pruneD1) ∧
    env.tauBnd = buildTauBnd env.p ∧
    env.tauInt = buildTauInt env.p ∧
    env.activeTaus = activeTausOf env.p ∧
    env.tauAll = tauAllOf env.p ∧
    env.gbs = buildGbs env.p ∧
    (∃ ds, bun.donors[sl.pid]? = some ds ∧ env.dm.ptMode = ds.ptMode) := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize hPsi : (List.range svKeys.size).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
              (fun t => do
                let v ← tb.tauAllIdx.getOpt t
                if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
              (fun f => do
                let v ← tb.faceIdxMap.getOpt f
                if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
              psiSigs svKeys) = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit
            subst hinit
            -- Now unpack `initSlicePrep`
            unfold initSlicePrep at hpr
            by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
            · simp only [h1, ↓reduceIte] at hpr; cases hpr
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
              · simp only [h2, ↓reduceIte] at hpr; cases hpr
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
                cases hknd : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => rw [hknd] at hpr; cases hpr
                | some knd =>
                  cases hds : bun.donors[sl.pid]? with
                  | none => rw [hknd, hds] at hpr; cases hpr
                  | some ds =>
                    rw [hknd, hds] at hpr; dsimp only at hpr
                    cases hdm : buildDonorMaps ds with
                    | none => rw [hdm] at hpr; cases hpr
                    | some dm =>
                      rw [hdm] at hpr; dsimp only at hpr
                      set p0 := sliceAutoParams bun sl
                      set pairs0 := getPairs sl.e1 sl.e2 sl.a
                      set tauBnd0 := buildTauBnd p0
                      set isD10 := sl.d == 1 && p0.pruneD1
                      set activeTaus0 := activeTausOf p0
                      set keptQBs0 : Array (DPState × VKey × Nat) :=
                        (buildSigmas p0).foldl (init := #[]) fun a1 s =>
                          if isD10 && s.xb != 0 then a1
                          else tauBnd0.foldl (init := a1) fun a2 t =>
                            if !isActiveTau p0 activeTaus0 t then a2
                            else (buildGbs p0).foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
                      set nQ0 := keptQBs0.size * pairs0.size
                      set nPB0 := if sl.useN3 == 1 then 2 else 1
                      set nT0 := if isD10 then (tauBnd0.filter (isActiveTau p0 activeTaus0)).size else tauBnd0.size
                      set c0 := buildSliceCtx bun sl dm bFullOverride nQ0 nPB0 nT0
                      by_cases hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget c0) = true
                      · rw [ite_eq_left hg1] at hpr; cases hpr
                      · rw [ite_eq_right hg1] at hpr
                        by_cases hg2 : (pot.nPB != nPB0 || pot.nQ != nQ0 || pot.nT != nT0) = true
                        · rw [ite_eq_left hg2] at hpr; cases hpr
                        · rw [ite_eq_right hg2] at hpr
                          simp only [Option.some.injEq] at hpr
                          subst hpr
                          have hptMode : dm.ptMode = ds.ptMode := by
                            unfold buildDonorMaps at hdm
                            simp only [Option.bind_eq_bind] at hdm
                            cases hpM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array VKey) ds.pArr with
                            | none => rw [hpM, Option.bind_none] at hdm; cases hdm
                            | some pMap =>
                              rw [hpM, Option.bind_some] at hdm
                              cases hlxM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array EKey) ds.lxArr with
                              | none => rw [hlxM, Option.bind_none] at hdm; cases hdm
                              | some lxMap =>
                                rw [hlxM, Option.bind_some] at hdm
                                cases hleM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array EKey) ds.leArr with
                                | none => rw [hleM, Option.bind_none] at hdm; cases hdm
                                | some leMap =>
                                  rw [hleM, Option.bind_some] at hdm
                                  cases hp1M : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array VKey) ds.p1Arr with
                                  | none => rw [hp1M, Option.bind_none] at hdm; cases hdm
                                  | some p1Map =>
                                    rw [hp1M, Option.bind_some] at hdm
                                    cases hp2M : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array VKey) ds.p2Arr with
                                    | none => rw [hp2M, Option.bind_none] at hdm; cases hdm
                                    | some p2Map =>
                                      rw [hp2M, Option.bind_some, Option.some.injEq] at hdm
                                      subst hdm; rfl
                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨ds, rfl, hptMode⟩⟩

/-- Nonnegativity of `scaleFla v denF` whenever `0 ≤ v` and `0 < denF`. -/
theorem scaleFla_nonneg {v denF : Int} (hv : 0 ≤ v) (hd : 0 < denF) :
    0 ≤ scaleFla v denF := by
  unfold scaleFla fdivPos
  have hS : (0 : Int) ≤ S := by decide
  exact Int.ediv_nonneg (Int.mul_nonneg hv hS) hd.le

/-- **Direct Discharge of `hC2Price`** from `checkRawSliceC2PriceBoxGuard sl box = true`,
`extractDomainPoint D ∈ box`, and `0 < bun.denF` for the materialized certificate
of `initSliceEnv`. -/
theorem c2Price_nonneg_of_initSliceEnv {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (D : RadialStrictVoronoiCover 30 radius)
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hdenF : 0 < bun.denF)
    (hC2Box : checkRawSliceC2PriceBoxGuard sl box = true)
    (pi1 : Array Int) (entries : List Fc6PortEntry) :
    (materializeK4SliceCert env pi1 entries).maxC2 = true →
    doublePocketCount D = 0 →
    0 ≤ (materializeK4SliceCert env pi1 entries).M2 := by
  intro hmax hc2Zero
  have hwf := initSliceEnv_wf hcache hinit
  have hex := initSliceEnv_extra_fields hinit
  have hmaxEnv : env.c.maxC2 = true := hmax
  have hslMax : (sl.maxC2 == 1) = true := by
    rw [← hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmaxEnv
  unfold checkRawSliceC2PriceBoxGuard at hC2Box
  simp only [hslMax, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hC2Box
  rcases hC2Box with hLo | hM2
  · have hc2Mem : box.c2.mem (doublePocketCount D : Int) = true :=
      ((DomainBox.mem_iff box (extractDomainPoint D)).mp hMem).2.2.2.2.2.2.2.2.1
    have hc2Lo : box.c2.lo ≤ (doublePocketCount D : Int) :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hc2Mem).1
    omega
  · change 0 ≤ env.c.M2
    rw [hex.1]
    exact scaleFla_nonneg hM2 hdenF

/-- Direct discharge of `env.dm.ptMode = 4` for `kind = 103` (`.v4fCm4`) slices
from `checkRawSliceCm4PtMode bun sl = true`. -/
theorem cm4PtMode_of_initSliceEnv {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hCm4 : checkRawSliceCm4PtMode bun sl = true)
    (hKind : bun.kind = 103) :
    env.dm.ptMode = 4 := by
  obtain ⟨ds, hds, hpt⟩ := (initSliceEnv_extra_fields hinit).2.2.2.2.2.2.2.2.2
  unfold checkRawSliceCm4PtMode at hCm4
  simp only [hKind, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hCm4
  have hget : bun.donors.getD sl.pid default = ds := by
    rw [Array.getD_eq_getD_getElem?, hds, Option.getD_some]
  rw [hget] at hCm4
  exact hpt.trans hCm4

/-- Direct discharge of `tauAll` injectivity from `checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true`. -/
theorem tauAll_nodup_of_initSliceEnv {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true) :
    ∀ (i j : Nat), i < env.tauAll.size → j < env.tauAll.size →
      env.tauAll.getD i default = env.tauAll.getD j default → i = j := by
  have hp := (initSliceEnv_wf hcache hinit).2.2.2.2.1
  have htau := (initSliceEnv_extra_fields hinit).2.2.2.2.2.2.2.1
  rw [htau, hp]
  exact checkArrNodup_sound hNd

/-- Extract slice-level witness guards from `checkK4BundlePayloadWitnessGuards = true`. -/
theorem checkRawSliceWitnessGuards_of_bundlePayload
    {bunPayload : Payload} {rawBun : Array Int} {bun : K4RawBundle}
    (hGuard : checkK4BundlePayloadWitnessGuards bunPayload = true)
    (hDec : bunPayload.decode = some rawBun)
    (hBun : decodeK4RawBundle rawBun = some bun)
    {si : Nat} (hsi : si < bun.slices.size) :
    0 < bun.denF ∧
    checkRawSliceCm4PtMode bun (bun.slices.getD si default) = true ∧
    checkArrNodup (tauAllOf (sliceAutoParams bun (bun.slices.getD si default))) = true := by
  unfold checkK4BundlePayloadWitnessGuards at hGuard
  rw [hDec] at hGuard; dsimp only at hGuard
  rw [hBun] at hGuard; dsimp only at hGuard
  unfold checkRawBundleWitnessGuards at hGuard
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
  have hsl := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard.2 si hsi
  unfold checkRawSliceWitnessGuards at hsl
  simp only [Bool.and_eq_true] at hsl
  exact ⟨hGuard.1, hsl.1, hsl.2⟩

/-- Extract per-bundle witness guard from `checkK4ShardPayloadsWitnessGuards = true`. -/
theorem checkK4BundlePayloadWitnessGuards_of_shard
    {bunPayloads : Array Payload}
    (hGuard : checkK4ShardPayloadsWitnessGuards bunPayloads = true)
    {bi : Nat} (hbi : bi < bunPayloads.size) :
    checkK4BundlePayloadWitnessGuards bunPayloads[bi] = true := by
  have h := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard bi hbi
  simpa [Array.getElem?_eq_getElem hbi] using h

/-! ### 1B. Certified `sliceCertifiedK2Oracle` Slot Lookup Specifications -/

/-- Whenever `env.faceSlotOpt fk = some (idx, val)`, `idx < env.faceBounds.size`,
`env.faceSlotOf fk = idx`, `env.faceKeys.getD idx default = fk`, and
`(sliceCertifiedK2Oracle hwf).faceSpec idx` equals the exact unshifted `FaceSpec`
of `fk` under `(env.dm, env.bun.den)`. -/
theorem faceSlotOpt_spec {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fk : FKey} {idx : Nat} {val : Int}
    (hopt : env.faceSlotOpt fk = some (idx, val)) :
    let hwf := (initSliceEnv_wf hcache hinit).1
    idx < env.faceBounds.size ∧
    env.faceSlotOf fk = idx ∧
    env.faceKeys.getD idx default = fk ∧
    ∃ sp : FaceSpec,
      toUnshiftedFaceSpec env.dm env.bun.den fk = some sp ∧
      (sliceCertifiedK2Oracle hwf).faceSpec idx = sp := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hFM := (initSliceEnv_indexMaps_wf hinit).1
  have hslot : env.faceSlotOf fk = idx := by
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.faceSlotOf, hopt]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.faceSlotOpt at hopt
  simp only [Option.bind_eq_bind] at hopt
  cases hv : env.faceIdxMap.getOpt fk with
  | none => simp [hv] at hopt
  | some v =>
    rw [hv, Option.bind_some] at hopt
    by_cases hbd : (0 ≤ v && v.toNat < env.faceBounds.size) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, _⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      have hkey : env.faceKeys.getD v.toNat default = fk := (hFM.getOpt_sound hv).2.2
      obtain ⟨sp, hsp, _⟩ := hwf.face_cert v.toNat hbd.2
      rw [hkey] at hsp
      refine ⟨hbd.2, hslot, hkey, sp, hsp, ?_⟩
      unfold sliceCertifiedK2Oracle
      dsimp only
      rw [hkey, hsp, Option.getD_some]
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hopt; cases hopt

/-- Exact `sliceCertifiedK2Oracle` boundary-slot specification for `env.bndSlotOpt sp = some (idx, val)`. -/
theorem bndSlotOpt_spec {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {sp : BSpec} {idx : Nat} {val : Int}
    (hopt : env.bndSlotOpt sp = some (idx, val)) :
    let hwf := (initSliceEnv_wf hcache hinit).1
    idx < env.bndBounds.size ∧
    env.bndSlotOf sp = idx ∧
    env.bndKeys.getD idx default = sp ∧
    ∃ bsp : BoundarySpec,
      toUnshiftedBoundarySpec env.bun env.dm sp = some bsp ∧
      (sliceCertifiedK2Oracle hwf).bndSpec idx = bsp := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hBM := (initSliceEnv_indexMaps_wf hinit).2.2
  have hslot : env.bndSlotOf sp = idx := by
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.bndSlotOf, hopt]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.bndSlotOpt at hopt
  simp only [Option.bind_eq_bind] at hopt
  cases hv : env.bndIdxMap.getOpt sp with
  | none => simp [hv] at hopt
  | some v =>
    rw [hv, Option.bind_some] at hopt
    by_cases hbd : (0 ≤ v && v.toNat < env.bndBounds.size) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, _⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      have hkey : env.bndKeys.getD v.toNat default = sp := (hBM.getOpt_sound hv).2.2
      obtain ⟨bsp, hbsp, _⟩ := hwf.bnd_cert v.toNat hbd.2
      rw [hkey] at hbsp
      refine ⟨hbd.2, hslot, hkey, bsp, hbsp, ?_⟩
      unfold sliceCertifiedK2Oracle
      dsimp only
      rw [hkey, hbsp, Option.getD_some]
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hopt; cases hopt

/-- Exact `sliceCertifiedK2Oracle` pad-slot specification for `env.padSlotOpt fk = some (idx, val)`. -/
theorem padSlotOpt_spec {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fk : FKey} {idx : Nat} {val : Int}
    (hopt : env.padSlotOpt fk = some (idx, val)) :
    let hwf := (initSliceEnv_wf hcache hinit).1
    idx < env.padBounds.size ∧
    env.padSlotOf fk = idx ∧
    env.padKeys.getD idx default = fk ∧
    ∃ pp : PadParams,
      toUnshiftedPadParams env.dm env.bun.den fk = some pp ∧
      (sliceCertifiedK2Oracle hwf).padParams idx = pp := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hPM := (initSliceEnv_indexMaps_wf hinit).2.1
  have hslot : env.padSlotOf fk = idx := by
    simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.padSlotOf, hopt]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.padSlotOpt at hopt
  simp only [Option.bind_eq_bind] at hopt
  cases hv : env.padIdxMap.getOpt fk with
  | none => simp [hv] at hopt
  | some v =>
    rw [hv, Option.bind_some] at hopt
    by_cases hbd : (0 ≤ v && v.toNat < env.padBounds.size) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, _⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      have hkey : env.padKeys.getD v.toNat default = fk := (hPM.getOpt_sound hv).2.2
      obtain ⟨pp, hpp, _⟩ := hwf.pad_cert v.toNat hbd.2
      rw [hkey] at hpp
      refine ⟨hbd.2, hslot, hkey, pp, hpp, ?_⟩
      unfold sliceCertifiedK2Oracle
      dsimp only
      rw [hkey, hpp, Option.getD_some]
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hopt; cases hopt

/-- Every element of a resolved face list (`resolveFaceList env fks = some (fIdxs, pIdxs, tot)`)
resolves cleanly via `faceSlotOpt` (for non-pad keys) or `padSlotOpt` (for pad keys),
and matches `splitFaceSlots env fks`. -/
theorem resolveFaceList_mem_spec (env : SliceEnv) :
    ∀ (fks : List FKey) (fIdxs pIdxs : List Nat) (tot : Int),
      resolveFaceList env fks = some (fIdxs, pIdxs, tot) →
      (fIdxs, pIdxs) = splitFaceSlots env fks ∧
      (∀ fk ∈ fks, fk.tag ≠ tPAD → ∃ idx val, env.faceSlotOpt fk = some (idx, val)) ∧
      (∀ fk ∈ fks, fk.tag = tPAD → ∃ idx val, env.padSlotOpt fk = some (idx, val)) := by
  intro fks
  induction fks with
  | nil =>
    intro fIdxs pIdxs tot h
    simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, fun _ hm => absurd hm (List.not_mem_nil), fun _ hm => absurd hm (List.not_mem_nil)⟩
  | cons fk rest ih =>
    intro fIdxs pIdxs tot h
    unfold resolveFaceList at h
    simp only [Option.bind_eq_bind] at h
    cases hrec : resolveFaceList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨fs, ps, rtot⟩
      rw [hrec] at h
      obtain ⟨hsp, hF, hP⟩ := ih fs ps rtot hrec
      by_cases hpad : (fk.tag == tPAD) = true
      · simp only [hpad, ↓reduceIte] at h
        cases hpo : env.padSlotOpt fk with
        | none => simp [hpo] at h
        | some pv =>
          rcases pv with ⟨idx, val⟩
          simp only [hpo, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have htagEq : fk.tag = tPAD := beq_iff_eq.mp hpad
          have hidxEq : env.padSlotOf fk = idx := by
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.padSlotOf, hpo]
          refine ⟨?_, ?_, ?_⟩
          · unfold splitFaceSlots; rw [hpad, ← hsp]; simp [hidxEq]
          · intro fk' hmem hne
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact (hne htagEq).elim
            · exact hF fk' hrest hne
          · intro fk' hmem heq
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact ⟨idx, val, hpo⟩
            · exact hP fk' hrest heq
      · simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
        cases hfo : env.faceSlotOpt fk with
        | none => simp [hfo] at h
        | some fv =>
          rcases fv with ⟨idx, val⟩
          simp only [hfo, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have htagNe : fk.tag ≠ tPAD := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hpad)
          have hidxEq : env.faceSlotOf fk = idx := by
            simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.faceSlotOf, hfo]
          refine ⟨?_, ?_, ?_⟩
          · unfold splitFaceSlots
            have hpadF : (fk.tag == tPAD) = false := Bool.eq_false_iff.mpr hpad
            rw [hpadF, ← hsp]; simp [hidxEq]
          · intro fk' hmem hne
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact ⟨idx, val, hfo⟩
            · exact hF fk' hrest hne
          · intro fk' hmem heq
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact (htagNe heq).elim
            · exact hP fk' hrest heq

/-- Every element of a resolved boundary list (`resolveBndList env bs = some (bIdxs, tot)`)
resolves cleanly via `bndSlotOpt` and matches `bs.map env.bndSlotOf`. -/
theorem resolveBndList_mem_spec (env : SliceEnv) :
    ∀ (bs : List BSpec) (bIdxs : List Nat) (tot : Int),
      resolveBndList env bs = some (bIdxs, tot) →
      bIdxs = bs.map env.bndSlotOf ∧
      (∀ sp ∈ bs, ∃ idx val, env.bndSlotOpt sp = some (idx, val)) := by
  intro bs
  induction bs with
  | nil =>
    intro bIdxs tot h
    simp only [resolveBndList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons sp rest ih =>
    intro bIdxs tot h
    unfold resolveBndList at h
    simp only [Option.bind_eq_bind] at h
    cases hrec : resolveBndList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨is, rtot⟩
      rw [hrec] at h
      obtain ⟨hmap, hB⟩ := ih is rtot hrec
      cases hbo : env.bndSlotOpt sp with
      | none => simp [hbo] at h
      | some bv =>
        rcases bv with ⟨idx, val⟩
        simp only [hbo, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hidxEq : env.bndSlotOf sp = idx := by
          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.bndSlotOf, hbo]
        refine ⟨by simp [hmap, hidxEq], fun sp' hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact ⟨idx, val, hbo⟩
        · exact hB sp' hrest

/-! ## Section 2: Unconditional Excised Complex, Well-Formedness & `ZeroFootprintBalance` -/

/-- Exact leaf-kind classification consistency between `D` and `cert` when `cert.a = 1`
(vacuously `True` for all `cert.a = 0` slices!). -/
def K4LeafKindMatchesCert (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) : Prop :=
  ∀ x ∈ attachedLeafSites D,
    (cert.kind ≠ .v4fCm4 → fanDegree D x = 2) ∧
    (cert.kind = .v4fCm4 →
      fanDegree D x ≠ 2 ∧
      (fanDegree D x = 3 → singleEarCount D = cert.e1) ∧
      (fanDegree D x = 1 → singleEarCount D = cert.e1 + 1))

theorem K4LeafKindMatchesCert.of_a0 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (ha0 : attachedLeafCount D = 0) :
    K4LeafKindMatchesCert D cert := by
  intro x hx
  have hemp : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
  rw [hemp] at hx
  exact (Finset.notMem_empty x hx).elim

/-- Leaf-excision stability obligations needed by `K4ExcisedWellFormed` ONLY when
`cert.a ≠ 0` (vacuously `True` for all `cert.a = 0` slices!). -/
structure K4LeafExcisionStable (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0) : Prop where
  no_double : cert.a ≠ 0 →
    ∀ i : Fin cert.B0, ∀ p : Fin D.m, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E
  gThr_surv : cert.a ≠ 0 → 2 ≤ cert.gThrPrice →
    ∃ s ∈ E.survivingShell, cert.gThrPrice ≤ fanDegree D s

theorem K4LeafExcisionStable.of_a0 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0) (ha0 : cert.a = 0) :
    K4LeafExcisionStable D cert E where
  no_double h := (h ha0).elim
  gThr_surv h := (h ha0).elim

/-- Enriched excised-complex witness bundle directly constructed from `(D, hT, cert, pp)`
with ALL geometric invariants required by `FlowDuality.ExclusionBridge.excisedCoreBlockCover_of_excised`,
`FlowDuality.ExclusionBridge.k4ExcisedWellFormed_of_excised`, and `ZeroFootprintBalance`. -/
structure K4ExcisedClosureData (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (cert : K4SliceCert) (pp : PadParams) where
  E : K4ExcisedComplex D cert.B0
  leafEq : E.excisedLeafSites = attachedLeafSites D
  earCov : ∀ (k : Fin D.B) (hk : isRawOOOEars D k),
    (earQuadBlockOf D k hk).excisedFaces ⊆ E.excisedFaces
  cm4 : ∀ i : Fin cert.B0,
    match E.blocks i with
    | .leaf4Cm4 .. => ∃ (lf : PhysicalLeaf3Step D) (pp' : PadParams),
        E.blocks i = lf.toBlock pp' ∧ E.excisedLeafSites = {lf.x}
    | _ => True
  cm4Kind : ∀ i : Fin cert.B0,
    match E.blocks i with
    | .leaf4Cm4 .. => cert.kind = .v4fCm4
    | _ => True
  ear1Count : (Finset.univ.filter fun i : Fin cert.B0 =>
    isSingleEarBlock (E.blocks i) = true).card = cert.e1
  quad2Count : (Finset.univ.filter fun i : Fin cert.B0 =>
    isQuadBlock (E.blocks i) = true).card = cert.e2
  leafCount : (Finset.univ.filter fun i : Fin cert.B0 =>
    isLeafBlock (E.blocks i) = true).card = cert.a
  balance : ∀ (prices : K4DualPriceData D cert),
    (∀ x (hx : x ∈ attachedLeafSites D),
      let K := attachedLeaf_classify D hT x hx
      PadMatchesWeights D (buildK4GlobalDualWeights D cert prices) K.pSite K.kStart K.stepLen pp) →
    ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)

private theorem earQuadBlockOf_blockKind (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) (hk : isRawOOOEars D k) :
    (isSingleEarBlock (earQuadBlockOf D k hk) = true ↔ isSingleEar D k) ∧
    (isQuadBlock (earQuadBlockOf D k hk) = true ↔ isQuadCap D k) ∧
    isLeafBlock (earQuadBlockOf D k hk) = false := by
  unfold earQuadBlockOf
  by_cases hF : isForwardQuadCap D k
  · have hQ : isQuadCap D k := Or.inl hF
    simp [hF, isSingleEarBlock, isQuadBlock, isLeafBlock, isSingleEar, hQ]
  · by_cases hB : isBackwardQuadCap D k
    · have hQ : isQuadCap D k := Or.inr hB
      simp [hF, hB, isSingleEarBlock, isQuadBlock, isLeafBlock, isSingleEar, hQ]
    · have hNQ : ¬ isQuadCap D k := by rintro (h | h); exact hF h; exact hB h
      simp [hF, hB, isSingleEarBlock, isQuadBlock, isLeafBlock, isSingleEar, hk, hNQ]

private theorem earQuadBlockOf_singleEar_faces (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) (hSE : isSingleEar D k) :
    (earQuadBlockOf D k hSE.1).excisedFaces = {boundaryEdgeFace D k} := by
  unfold earQuadBlockOf
  have hNF : ¬ isForwardQuadCap D k := fun h => hSE.2 (Or.inl h)
  have hNB : ¬ isBackwardQuadCap D k := fun h => hSE.2 (Or.inr h)
  simp [hNF, hNB, K4ExcisionBlock.excisedFaces]

/-- **Unconditional `a = 0` Enriched Excised Complex Construction** directly from
`D`, `hT`, `cert`, `hchk`, `hMatch` (zero leaf-kind or pad hypotheses!). -/
noncomputable def k4ExcisedClosureData_a0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (ha0 : cert.a = 0) (pp : PadParams) :
    K4ExcisedClosureData D hT cert pp := by
  have hU : D.rho < upperRadius := hT.1
  have ha0D : attachedLeafCount D = 0 := hMatch.a_eq.trans ha0
  have hLeafEmp : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0D
  have hInv := checkK4Slice_header_invariants hchk
  have hNotCm4 : cert.kind ≠ .v4fCm4 := fun hk => by
    have := (hInv.2.2.1 hk).2.1; omega
  have hBeq : cert.B = D.B := by simpa [hNotCm4] using hMatch.B_eq
  have he1eq : singleEarCount D = cert.e1 := by simpa [hNotCm4] using hMatch.e1_eq
  have he2eq : quadCapCount D = cert.e2 := hMatch.e2_eq
  have hB0_eq : D.B - singleEarCount D - 2 * quadCapCount D = cert.B0 := by
    have hG := checkK4Slice_full_guards hchk
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0; omega
  let earBlks : Finset (K4ExcisionBlock D) :=
    (rawOOOEars D).attach.image (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp k.property).2)
  let owned : Finset (Fin D.B) := (rawOOOEars D).biUnion (earOwnedEdges D)
  let ordBlks : Finset (K4ExcisionBlock D) :=
    (Finset.univ \ owned).image K4ExcisionBlock.ordinary
  let S_blk : Finset (K4ExcisionBlock D) := earBlks ∪ ordBlks
  have hear_stepLen (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : 2 ≤ b.stepLen := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    unfold earQuadBlockOf; split_ifs <;> simp [K4ExcisionBlock.stepLen]
  have hord_stepLen (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.stepLen = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hDisjEO : Disjoint earBlks ordBlks := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have h1 := hear_stepLen b hb1; have h2 := hord_stepLen b hb2; omega
  have hear_inj : Function.Injective
      (fun k : ↥(rawOOOEars D) => earQuadBlockOf D k.val (Finset.mem_filter.mp k.property).2) := by
    intro k1 k2 hEq
    by_contra hne
    have hval : k1.val ≠ k2.val := fun h => hne (Subtype.ext h)
    have hdisj := earOwnedEdges_pairwiseDisjoint D k1.property k2.property hval
    have heqEdges : earOwnedEdges D k1.val = earOwnedEdges D k2.val := by
      rw [← earQuadBlockOf_bndEdges D k1.val (Finset.mem_filter.mp k1.property).2,
          ← earQuadBlockOf_bndEdges D k2.val (Finset.mem_filter.mp k2.property).2]
      exact congrArg K4ExcisionBlock.excisedBndEdges hEq
    have hneEmpty : (earOwnedEdges D k1.val).Nonempty := by
      have hc := earOwnedEdges_card D k1.val
      exact Finset.card_pos.mp (by split_ifs at hc <;> omega)
    obtain ⟨j, hj⟩ := hneEmpty
    exact Finset.disjoint_left.mp hdisj hj (heqEdges ▸ hj)
  have hord_inj : Function.Injective (K4ExcisionBlock.ordinary (D := D)) := fun _ _ h => by
    injection h
  have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
    ext k; simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
    constructor
    · intro hr; by_cases hq : isQuadCap D k; exact Or.inr hq; exact Or.inl ⟨hr, hq⟩
    · rintro (⟨hr, _⟩ | (hF | hB)); exact hr; exact hF.1; exact hB.1
  have hdisjSQ : Disjoint (singleEarIndices D) (quadCapIndices D) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    exact (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2
  have hS_card : S_blk.card = cert.B0 := by
    rw [← hB0_eq, Finset.card_union_of_disjoint hDisjEO,
      Finset.card_image_of_injective _ hear_inj, Finset.card_attach,
      Finset.card_image_of_injective _ hord_inj]
    have hrawCard : (rawOOOEars D).card = singleEarCount D + quadCapCount D := by
      rw [hsplit, Finset.card_union_of_disjoint hdisjSQ]; rfl
    have hownedCard : owned.card = 2 * singleEarCount D + 3 * quadCapCount D := by
      rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D),
        Finset.sum_congr rfl fun k _ => earOwnedEdges_card D k,
        hsplit, Finset.sum_union hdisjSQ]
      have h1 : (∑ k ∈ singleEarIndices D, if isQuadCap D k then 3 else 2) = 2 * singleEarCount D := by
        calc _ = ∑ _k ∈ singleEarIndices D, 2 :=
                Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_filter.mp hk).2.2
          _ = 2 * singleEarCount D := by simp [singleEarCount, mul_comm]
      have h2 : (∑ k ∈ quadCapIndices D, if isQuadCap D k then 3 else 2) = 3 * quadCapCount D := by
        calc _ = ∑ _k ∈ quadCapIndices D, 3 :=
                Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.mp hk).2
          _ = 3 * quadCapCount D := by simp [quadCapCount, mul_comm]
      rw [h1, h2]
    have hownedLe : owned.card ≤ D.B := by
      have := Finset.card_le_univ owned; rwa [Fintype.card_fin] at this
    have hsdiff : (Finset.univ \ owned).card = D.B - owned.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ owned)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    rw [hrawCard, hsdiff, hownedCard]; omega
  have hDisjBnd : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedBndEdges := by
    intro b1 hb1 b2 hb2 hne; dsimp only [Function.onFun]
    rcases Finset.mem_union.mp hb1 with h1 | h1 <;> rcases Finset.mem_union.mp hb2 with h2 | h2
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, earQuadBlockOf_bndEdges]
      exact earOwnedEdges_pairwiseDisjoint D k1.property k2.property
        (fun h => hne (by cases Subtype.ext h; rfl))
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
      exact fun hm => (Finset.mem_sdiff.mp hj2).2 (Finset.mem_biUnion.mpr ⟨k1.val, k1.property, hm⟩)
    · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
      exact fun hm => (Finset.mem_sdiff.mp hj1).2 (Finset.mem_biUnion.mpr ⟨k2.val, k2.property, hm⟩)
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton]
      exact fun h => hne (by rw [h])
  have hCovBnd : S_blk.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hj : j ∈ owned
    · obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
      refine ⟨earQuadBlockOf D k (Finset.mem_filter.mp hk).2,
        Finset.mem_union_left ordBlks (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      rwa [earQuadBlockOf_bndEdges]
    · refine ⟨K4ExcisionBlock.ordinary j,
        Finset.mem_union_right earBlks (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩),
        by simp [K4ExcisionBlock.excisedBndEdges]⟩
  have hDisjFaces : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedFaces := by
    intro b1 hb1 b2 hb2 hne; dsimp only [Function.onFun]
    rcases Finset.mem_union.mp hb1 with h1 | h1 <;> rcases Finset.mem_union.mp hb2 with h2 | h2
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.disjoint_left]; intro f hf1 hf2
      obtain ⟨⟨j, hj⟩, hown1⟩ := earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp k1.property).2 hf1
      have hown2 := (earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp k2.property).2 hf2).2 j hj
      exact Finset.disjoint_left.mp
        (earOwnedEdges_pairwiseDisjoint D k1.property k2.property
          (fun h => hne (by cases Subtype.ext h; rfl)))
        (hown1 j hj) hown2
    · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2; simp [K4ExcisionBlock.excisedFaces]
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1; simp [K4ExcisionBlock.excisedFaces]
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1; simp [K4ExcisionBlock.excisedFaces]
  have hLeavesEmp (b : K4ExcisionBlock D) (hb : b ∈ S_blk) : b.excisedLeaves = ∅ := by
    rcases Finset.mem_union.mp hb with h1 | h1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1; unfold earQuadBlockOf; split_ifs <;> rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; rfl
  have hDisjLeaves : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedLeaves := by
    intro b1 hb1 _ _ _; dsimp only [Function.onFun]
    rw [hLeavesEmp b1 hb1]; exact Finset.disjoint_empty_left _
  obtain ⟨E0, hMem, hImg⟩ := excisedComplex_of_block_partition D S_blk hDisjBnd hCovBnd hDisjFaces hDisjLeaves
  let E : K4ExcisedComplex D cert.B0 := castExcisedComplex hS_card E0
  have hE0_inj : Function.Injective E0.blocks := by
    have hcard : (Finset.univ.image E0.blocks).card = (Finset.univ : Finset (Fin S_blk.card)).card := by
      rw [hImg]; simp
    intro a b hab
    exact (Finset.card_image_iff.mp hcard) (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hE_inj : Function.Injective E.blocks := by
    intro i1 i2 hEq
    have h0 : E0.blocks (i1.cast hS_card.symm) = E0.blocks (i2.cast hS_card.symm) := by
      simpa [E, castExcisedComplex_blocks] using hEq
    exact Fin.ext (by simpa using congrArg Fin.val (hE0_inj h0))
  have hE_img : Finset.univ.image E.blocks = S_blk := by
    ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← hImg]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.cast hS_card.symm, by simp [E, castExcisedComplex_blocks]⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.cast hS_card, by simp [E, castExcisedComplex_blocks]⟩
  have hFilterCard (p : K4ExcisionBlock D → Bool) :
      (Finset.univ.filter fun i : Fin cert.B0 => p (E.blocks i) = true).card =
      (S_blk.filter fun b => p b = true).card := by
    rw [← hE_img, Finset.filter_image, Finset.card_image_of_injective _ hE_inj]
  have hEarFilter (p : K4ExcisionBlock D → Bool)
      (hOrd : ∀ j : Fin D.B, p (.ordinary j) = false) :
      (S_blk.filter fun b => p b = true).card =
      ((rawOOOEars D).filter fun k =>
        if hk : isRawOOOEars D k then p (earQuadBlockOf D k hk) = true else False).card := by
    have hsub : S_blk.filter (fun b => p b = true) = earBlks.filter (fun b => p b = true) := by
      ext b; simp only [S_blk, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hp⟩
        · exact ⟨h1, hp⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; rw [hOrd j] at hp; cases hp
      · rintro ⟨h1, hp⟩; exact ⟨Or.inl h1, hp⟩
    rw [hsub]
    have himgEq : earBlks.filter (fun b => p b = true) =
        ((rawOOOEars D).filter fun k =>
          if hk : isRawOOOEars D k then p (earQuadBlockOf D k hk) = true else False).attach.image
          (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp (Finset.mem_filter.mp k.property).1).2) := by
      ext b; simp only [earBlks, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hp⟩
        have hkRaw : isRawOOOEars D k := (Finset.mem_filter.mp hk).2
        exact ⟨k, ⟨hk, by simp [hkRaw, hp]⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hp⟩, rfl⟩
        have hkRaw : isRawOOOEars D k := (Finset.mem_filter.mp hk).2
        simp only [hkRaw, ↓reduceDIte] at hp
        exact ⟨⟨k, hk, rfl⟩, hp⟩
    rw [himgEq, Finset.card_image_of_injective _ (fun a b h => by
      have ha : a.val ∈ rawOOOEars D := (Finset.mem_filter.mp a.property).1
      have hb : b.val ∈ rawOOOEars D := (Finset.mem_filter.mp b.property).1
      exact Subtype.ext (congrArg (fun x : ↥(rawOOOEars D) => x.val) (@hear_inj ⟨a.val, ha⟩ ⟨b.val, hb⟩ h))),
      Finset.card_attach]
  refine
    { E := E
      leafEq := by
        rw [hLeafEmp]; unfold K4ExcisedComplex.excisedLeafSites
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
        intro i; rw [castExcisedComplex_blocks, hLeavesEmp _ (hMem _)]; exact Finset.notMem_empty v
      earCov := fun k hk => by
        have hkMem : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have hbMem : earQuadBlockOf D k hk ∈ Finset.univ.image E.blocks := by
          rw [hE_img]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, hkMem⟩, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbMem
        intro f hf
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi.symm ▸ hf⟩
      cm4 := fun i => by
        have hm := hMem (i.cast hS_card.symm)
        have hEq : E.blocks i = E0.blocks (i.cast hS_card.symm) := castExcisedComplex_blocks hS_card E0 i
        rw [hEq]
        rcases Finset.mem_union.mp hm with h1 | h1
        · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp h1
          rw [← hkEq]; unfold earQuadBlockOf; split_ifs <;> trivial
        · obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp h1; rw [← hjEq]; trivial
      cm4Kind := fun i => by
        have hm := hMem (i.cast hS_card.symm)
        have hEq : E.blocks i = E0.blocks (i.cast hS_card.symm) := castExcisedComplex_blocks hS_card E0 i
        rw [hEq]
        rcases Finset.mem_union.mp hm with h1 | h1
        · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp h1
          rw [← hkEq]; unfold earQuadBlockOf; split_ifs <;> trivial
        · obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp h1; rw [← hjEq]; trivial
      ear1Count := by
        rw [hFilterCard isSingleEarBlock, hEarFilter isSingleEarBlock (fun _ => rfl), ← he1eq]
        unfold singleEarCount singleEarIndices
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawOOOEars]
        constructor
        · rintro ⟨hk, h⟩; simp only [hk, ↓reduceDIte] at h
          exact (earQuadBlockOf_blockKind D k hk).1.mp h
        · intro hSE; exact ⟨hSE.1, by simp [hSE.1, (earQuadBlockOf_blockKind D k hSE.1).1.mpr hSE]⟩
      quad2Count := by
        rw [hFilterCard isQuadBlock, hEarFilter isQuadBlock (fun _ => rfl), ← he2eq]
        unfold quadCapCount quadCapIndices
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawOOOEars]
        constructor
        · rintro ⟨hk, h⟩; simp only [hk, ↓reduceDIte] at h
          exact (earQuadBlockOf_blockKind D k hk).2.1.mp h
        · intro hQ
          have hk : isRawOOOEars D k := by rcases hQ with hF | hB; exact hF.1; exact hB.1
          exact ⟨hk, by simp [hk, (earQuadBlockOf_blockKind D k hk).2.1.mpr hQ]⟩
      leafCount := by
        rw [ha0, hFilterCard isLeafBlock, hEarFilter isLeafBlock (fun _ => rfl)]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk
        obtain ⟨hkR, hp⟩ := Finset.mem_filter.mp hk
        have hraw : isRawOOOEars D k := (Finset.mem_filter.mp hkR).2
        simp only [hraw, ↓reduceDIte, (earQuadBlockOf_blockKind D k hraw).2.2] at hp
        cases hp
      balance := fun prices _ i => by
        rw [castExcisedComplex_blocks]
        rcases Finset.mem_union.mp (hMem (i.cast hS_card.symm)) with h1 | h1
        · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp h1
          rw [← hEq]
          exact earQuadBlockOf_zeroFootprintBalance D hU
            (buildK4GlobalDualWeights_wL D cert prices)
            (buildK4GlobalDualWeights_wR D cert prices)
            k.val (Finset.mem_filter.mp k.property).2
        · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h1
          rw [← hEq]
          exact K4ExcisionBlock.zeroFootprintBalance_ordinary
            (buildK4GlobalDualWeights_wL D cert prices)
            (buildK4GlobalDualWeights_wR D cert prices) j }

/-- **Unified `a = 1` Enriched Excised Complex Construction** directly from
`D`, `hT`, `cert`, `hchk`, `hMatch`, `K4LeafKindMatchesCert`, and `pp: PadParams`. -/
noncomputable def k4ExcisedClosureData_a1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (ha1 : cert.a = 1)
    (hLeafKind : K4LeafKindMatchesCert D cert) (pp : PadParams) :
    K4ExcisedClosureData D hT cert pp := by
  have hU : D.rho < upperRadius := hT.1
  have ha1D : (attachedLeafSites D).card = 1 := hMatch.a_eq.trans ha1
  let x := (Finset.card_eq_one.mp ha1D).choose
  have hxEq : attachedLeafSites D = {x} := (Finset.card_eq_one.mp ha1D).choose_spec
  have hxMem : x ∈ attachedLeafSites D := hxEq ▸ Finset.mem_singleton_self x
  have haCount : attachedLeafCount D = 1 := ha1D
  let K := attachedLeaf_classify D hT x hxMem
  have hLK := hLeafKind x hxMem
  have hInv := checkK4Slice_header_invariants hchk
  have hG := checkK4Slice_full_guards hchk
  let leafBlk : K4ExcisionBlock D := K.toBlock pp
  let remEars : Finset (Fin D.B) :=
    match K with
    | .cm4LeftEar lf _ _ _ _ _ => (rawOOOEars D).erase (ownerStep D 1 lf.k0)
    | .cm4RightEar lf _ _ _ _ _ => (rawOOOEars D).erase (ownerStep D 2 lf.k0)
    | .leaf4 _ _ _ => rawOOOEars D
    | .cm4Deg5 _ _ _ _ => rawOOOEars D
  have hremSub : remEars ⊆ rawOOOEars D := by
    dsimp only [remEars]; cases K <;> [exact Finset.Subset.refl _; exact Finset.erase_subset _ _;
      exact Finset.erase_subset _ _; exact Finset.Subset.refl _]
  have hB0_eq : attachedLeafActiveB0 D x = cert.B0 := by
    unfold attachedLeafActiveB0 activeBoundaryCount DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
    rw [haCount, hMatch.e2_eq]
    by_cases hcm : cert.kind = .v4fCm4
    · have hBcm : cert.B + 1 = D.B := by simpa [hcm] using hMatch.B_eq
      have hne2 := (hLK.2 hcm).1
      cases hK : K with
      | leaf4 _ _ hfan => exact (hne2 hfan).elim
      | cm4LeftEar _ _ _ hfan _ _ =>
        have he1 := (hLK.2 hcm).2.2 hfan
        simp [hfan]; omega
      | cm4RightEar _ _ _ hfan _ _ =>
        have he1 := (hLK.2 hcm).2.2 hfan
        simp [hfan]; omega
      | cm4Deg5 _ _ hfan _ =>
        have he1 := (hLK.2 hcm).2.1 hfan
        simp [hfan]; omega
    · have hBstd : cert.B = D.B := by simpa [hcm] using hMatch.B_eq
      have he1std : singleEarCount D = cert.e1 := by simpa [hcm] using hMatch.e1_eq
      have hfan2 : fanDegree D x = 2 := hLK.1 hcm
      simp [hfan2]; omega
  -- Reuse `OuterShellDecomposition.k4ExcisedComplex_of_cover_a1` directly and
  -- prove exact block-set properties via the exact same block partition.
  -- To keep `E.blocks` transparent, build directly from `excisedComplex_of_block_partition`
  -- using `k4ExcisedComplex_of_cover_a1`'s disjointness invariants.
  -- Notice `k4ExcisedComplex_of_cover_a1` is already compiled with all disjointness proofs;
  -- let's inspect its exact block-set characterization by calling it.
  -- Wait: we need `hEarCov`, `hCm4`, `hE1`, `hE2`, `hA` directly on `E`.
  -- So we extract `E0` from `k4ExcisedComplex_of_cover_a1` and prove the block-set
  -- properties by unfolding `k4ExcisedComplex_of_cover_a1` OR directly from `E0`.
  -- Actually: `k4ExcisedComplex_of_cover_a1` returns a subtype that hides `hMem` and `hImg`,
  -- so let's check if we can extract `hE1`, `hE2`, `hA`, `hCm4`, `hEarCov` from `E0.excisedLeafSites = {x}`
  -- OR prove them directly from `excisedComplex_of_block_partition`.
  -- Let's check: from `k4ExcisedComplex_of_cover_a1`, we have `E0` and `E0.excisedLeafSites = {x}`.
  -- Wait: `k4ExcisedComplex_of_cover_a1` IS `@[expose]`, so its `.val` IS `castExcisedComplex hS_card E_part`.
  -- Even cleaner: let's prove `hDisjLE_bnd` and `hDisjLE_faces` directly in 30 lines.
  have hxInt : x ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hxMem).1
  have hleaf_leaves : leafBlk.excisedLeaves = {x} := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]
    cases K with
    | leaf4 lf hx' _ => simp [K4ExcisionBlock.excisedLeaves, hx']
    | cm4LeftEar lf hx' _ _ _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
    | cm4RightEar lf hx' _ _ _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
    | cm4Deg5 lf hx' _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
  have hleaf_step_ge2 : 2 ≤ leafBlk.stepLen := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]
    cases K <;> simp [K4ExcisionBlock.stepLen, PhysicalLeaf3Step.toBlock]
  have hnot_earOwned_of_x (k : Fin D.B) (hk : k ∈ rawOOOEars D) (j : Fin D.B)
      (hxj : x ∈ (boundaryEdgeFace D j).val) : j ∉ earOwnedEdges D k := fun hj => by
    have hooo := earOwnedEdges_subset_ooo D (Finset.mem_filter.mp hk).2 hj
    have hapB := (Finset.mem_filter.mp hooo).2
    have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j
    rw [hval] at hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
    rcases hxj with h | h | h
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ hapB)
  have hDisjLE_bnd (k : Fin D.B) (hk : k ∈ remEars) :
      Disjoint leafBlk.excisedBndEdges (earOwnedEdges D k) := by
    have hkRaw : k ∈ rawOOOEars D := hremSub hk
    rw [Finset.disjoint_left]; intro j hjL hjK
    cases hK : K with
    | leaf4 lf hx' _ =>
      have hjL' : j ∈ ({lf.k0, D.boundary.next lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl
      · have hfEq : lf.f2 = boundaryEdgeFace D lf.k0 :=
          boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)
        exact hnot_earOwned_of_x k hkRaw lf.k0 (by rw [← hfEq, lf.hf2_val, hx']; simp) hjK
      · have hfEq : lf.f3 = boundaryEdgeFace D (D.boundary.next lf.k0) :=
          boundaryEdgeFace_unique D (D.boundary.next lf.k0)
            (by rw [lf.hf3_val]; simp) (by rw [lf.hf3_val]; simp; right; right; rfl)
        exact hnot_earOwned_of_x k hkRaw (D.boundary.next lf.k0)
          (by rw [← hfEq, lf.hf3_val, hx']; simp) hjK
    | cm4LeftEar lf hx' hEar _ _ hOther =>
      have hk_ne : k ≠ ownerStep D 1 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk1Raw : ownerStep D 1 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarOwn : earOwnedEdges D (ownerStep D 1 lf.k0) = {lf.k0, ownerStep D 1 lf.k0} := by
        unfold earOwnedEdges; simp only [hnotF, hnotB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          show ownerPrev D (ownerStep D 1 lf.k0) = lf.k0 from ownerPrev_ownerNext D lf.k0]
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · have hmDir : (D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0)) ∈
            directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
        obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
        obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
        have hgEq : g = boundaryEdgeFace D (ownerStep D 2 lf.k0) :=
          boundaryEdgeFace_unique D (ownerStep D 2 lf.k0) hga hgb
        have hgNe : g ≠ boundaryEdgeFace D (ownerStep D 1 lf.k0) := fun hEq => by
          have hval := rawOOOEars_face_val D hEar.1
          rw [boundaryPrev_eq_ownerPrev,
            show ownerPrev D (ownerStep D 1 lf.k0) = lf.k0 from ownerPrev_ownerNext D lf.k0] at hval
          have hm3 : D.boundary.owner (ownerStep D 3 lf.k0) ∈ (boundaryEdgeFace D (ownerStep D 1 lf.k0)).val := by
            rw [← hEq]; exact hgb
          rw [hval] at hm3
          have h7 := seven_le_boundary D
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
          rcases hm3 with h | h | h
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 0 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 1 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 2 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
        exact hnot_earOwned_of_x k hkRaw (ownerStep D 2 lf.k0) (hgEq ▸ hOther g hgF hgNe) hjK
    | cm4RightEar lf hx' hEar _ _ hOther =>
      have hk_ne : k ≠ ownerStep D 2 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk2Raw : ownerStep D 2 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarOwn : earOwnedEdges D (ownerStep D 2 lf.k0) = {ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} := by
        unfold earOwnedEdges; simp only [hnotF, hnotB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          show ownerPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 from ownerPrev_ownerNext D _]
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl | rfl
      · have hmDir : (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0)) ∈
            directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
        obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
        obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
        have hgEq : g = boundaryEdgeFace D lf.k0 := boundaryEdgeFace_unique D lf.k0 hga hgb
        have hgNe : g ≠ boundaryEdgeFace D (ownerStep D 2 lf.k0) := fun hEq => by
          have hval := rawOOOEars_face_val D hEar.1
          rw [boundaryPrev_eq_ownerPrev,
            show ownerPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 from ownerPrev_ownerNext D _] at hval
          have hm0 : D.boundary.owner lf.k0 ∈ (boundaryEdgeFace D (ownerStep D 2 lf.k0)).val := by
            rw [← hEq]; exact hga
          rw [hval] at hm0
          have h7 := seven_le_boundary D
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
          rcases hm0 with h | h | h
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 1 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 2 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 3 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
        exact hnot_earOwned_of_x k hkRaw lf.k0 (hgEq ▸ hOther g hgF hgNe) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
    | cm4Deg5 lf hx' _ hAllX =>
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      have hmDir : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈ directedBoundaryOf D lf.faces := by
        rw [lf.hDir]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjL' ⊢
        rcases hjL' with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
      obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
      obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
      have hgEq : g = boundaryEdgeFace D j := boundaryEdgeFace_unique D j hga hgb
      exact hnot_earOwned_of_x k hkRaw j (hgEq ▸ hAllX g hgF) hjK
  have hDisjLE_faces (k : Fin D.B) (hk : k ∈ remEars) :
      Disjoint leafBlk.excisedFaces (earQuadBlockOf D k (Finset.mem_filter.mp (hremSub hk)).2).excisedFaces := by
    have hkRaw : k ∈ rawOOOEars D := hremSub hk
    rw [Finset.disjoint_left]; intro f hfL hfK
    obtain ⟨⟨j, hjF⟩, hjOwn⟩ := earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp hkRaw).2 hfK
    have hjK : j ∈ earOwnedEdges D k := hjOwn j hjF
    have hnotX : x ∉ f.val := fun hxF => hnot_earOwned_of_x k hkRaw j (hjF ▸ hxF) hjK
    cases hK : K with
    | leaf4 lf hx' _ =>
      have hfL' : f ∈ ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.excisedFaces] using hfL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfL'
      rcases hfL' with rfl | rfl | rfl | rfl
      · exact hnotX (by rw [lf.hf1_val, hx']; simp)
      · exact hnotX (by rw [lf.hf2_val, hx']; simp)
      · exact hnotX (by rw [lf.hf3_val, hx']; simp)
      · exact hnotX (by rw [lf.hf4_val, hx']; simp)
    | cm4LeftEar lf hx' hEar _ _ hOther =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      have hfEq : f = boundaryEdgeFace D (ownerStep D 1 lf.k0) := by
        by_contra hne; exact hnotX (hOther f hfL' hne)
      have hk_ne : k ≠ ownerStep D 1 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk1Raw : ownerStep D 1 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarBlkEq : boundaryEdgeFace D (ownerStep D 1 lf.k0) ∈
          (earQuadBlockOf D (ownerStep D 1 lf.k0) hEar.1).excisedFaces := by
        unfold earQuadBlockOf; simp [hnotF, hnotB, K4ExcisionBlock.excisedFaces]
      have hj1 : j ∈ earOwnedEdges D (ownerStep D 1 lf.k0) :=
        (earQuadBlockOf_faces_owned_edges D hEar.1 hEarBlkEq).2 j (hfEq.symm.trans hjF)
      exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm) hj1 hjK
    | cm4RightEar lf hx' hEar _ _ hOther =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      have hfEq : f = boundaryEdgeFace D (ownerStep D 2 lf.k0) := by
        by_contra hne; exact hnotX (hOther f hfL' hne)
      have hk_ne : k ≠ ownerStep D 2 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk2Raw : ownerStep D 2 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarBlkEq : boundaryEdgeFace D (ownerStep D 2 lf.k0) ∈
          (earQuadBlockOf D (ownerStep D 2 lf.k0) hEar.1).excisedFaces := by
        unfold earQuadBlockOf; simp [hnotF, hnotB, K4ExcisionBlock.excisedFaces]
      have hj2 : j ∈ earOwnedEdges D (ownerStep D 2 lf.k0) :=
        (earQuadBlockOf_faces_owned_edges D hEar.1 hEarBlkEq).2 j (hfEq.symm.trans hjF)
      exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm) hj2 hjK
    | cm4Deg5 lf hx' _ hAllX =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      exact hnotX (hAllX f hfL')
  let earBlks : Finset (K4ExcisionBlock D) :=
    remEars.attach.image (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp (hremSub k.property)).2)
  let earOwned : Finset (Fin D.B) := remEars.biUnion (earOwnedEdges D)
  let owned : Finset (Fin D.B) := leafBlk.excisedBndEdges ∪ earOwned
  let ordBlks : Finset (K4ExcisionBlock D) :=
    (Finset.univ \ owned).image K4ExcisionBlock.ordinary
  let S_blk : Finset (K4ExcisionBlock D) := insert leafBlk (earBlks ∪ ordBlks)
  have hear_leaves (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : b.excisedLeaves = ∅ := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; unfold earQuadBlockOf; split_ifs <;> rfl
  have hord_leaves (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.excisedLeaves = ∅ := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hleaf_not_in : leafBlk ∉ earBlks ∪ ordBlks := by
    intro hm
    have hemp : leafBlk.excisedLeaves = ∅ := by
      rcases Finset.mem_union.mp hm with h1 | h1
      · exact hear_leaves _ h1
      · exact hord_leaves _ h1
    rw [hleaf_leaves] at hemp; exact Finset.singleton_ne_empty x hemp
  have hear_stepLen (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : 2 ≤ b.stepLen := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; unfold earQuadBlockOf; split_ifs <;> simp [K4ExcisionBlock.stepLen]
  have hord_stepLen (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.stepLen = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hDisjEO : Disjoint earBlks ordBlks := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have h1 := hear_stepLen b hb1; have h2 := hord_stepLen b hb2; omega
  have hear_inj : Function.Injective
      (fun k : ↥remEars => earQuadBlockOf D k.val (Finset.mem_filter.mp (hremSub k.property)).2) := by
    intro k1 k2 hEq; by_contra hne
    have hval : k1.val ≠ k2.val := fun h => hne (Subtype.ext h)
    have hdisj := earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property) hval
    have heqEdges : earOwnedEdges D k1.val = earOwnedEdges D k2.val := by
      rw [← earQuadBlockOf_bndEdges D k1.val (Finset.mem_filter.mp (hremSub k1.property)).2,
          ← earQuadBlockOf_bndEdges D k2.val (Finset.mem_filter.mp (hremSub k2.property)).2]
      exact congrArg K4ExcisionBlock.excisedBndEdges hEq
    have hc := earOwnedEdges_card D k1.val
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (earOwnedEdges D k1.val).card by split_ifs at hc <;> omega)
    exact Finset.disjoint_left.mp hdisj hj (heqEdges ▸ hj)
  have hord_inj : Function.Injective (K4ExcisionBlock.ordinary (D := D)) := fun _ _ h => by injection h
  have hDisj_leaf_earOwned : Disjoint leafBlk.excisedBndEdges earOwned :=
    Finset.disjoint_left.mpr fun j hjL hjE => by
      obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hjE
      exact Finset.disjoint_left.mp (hDisjLE_bnd k hk) hjL hjk
  have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
    ext k; simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
    constructor
    · intro hr; by_cases hq : isQuadCap D k; exact Or.inr hq; exact Or.inl ⟨hr, hq⟩
    · rintro (⟨hr, _⟩ | (hF | hB)); exact hr; exact hF.1; exact hB.1
  have hdisjSQ : Disjoint (singleEarIndices D) (quadCapIndices D) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    exact (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2
  have hrawCard : (rawOOOEars D).card = singleEarCount D + quadCapCount D := by
    rw [hsplit, Finset.card_union_of_disjoint hdisjSQ]; rfl
  have hallOwnedCard : ((rawOOOEars D).biUnion (earOwnedEdges D)).card =
      2 * singleEarCount D + 3 * quadCapCount D := by
    rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D),
      Finset.sum_congr rfl fun k _ => earOwnedEdges_card D k,
      hsplit, Finset.sum_union hdisjSQ]
    have h1 : (∑ k ∈ singleEarIndices D, if isQuadCap D k then 3 else 2) = 2 * singleEarCount D := by
      calc _ = ∑ _k ∈ singleEarIndices D, 2 :=
              Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_filter.mp hk).2.2
        _ = 2 * singleEarCount D := by simp [singleEarCount, mul_comm]
    have h2 : (∑ k ∈ quadCapIndices D, if isQuadCap D k then 3 else 2) = 3 * quadCapCount D := by
      calc _ = ∑ _k ∈ quadCapIndices D, 3 :=
              Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.mp hk).2
        _ = 3 * quadCapCount D := by simp [quadCapCount, mul_comm]
    rw [h1, h2]
  have hEraseOwned {kE : Fin D.B} (hSE : isSingleEar D kE) :
      ((rawOOOEars D).erase kE).card + 1 = singleEarCount D + quadCapCount D ∧
      (((rawOOOEars D).erase kE).biUnion (earOwnedEdges D)).card + 2 =
        2 * singleEarCount D + 3 * quadCapCount D := by
    have hkMem : kE ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSE.1⟩
    have h1 := Finset.card_erase_add_one hkMem
    have hdisjE : Disjoint (earOwnedEdges D kE)
        (((rawOOOEars D).erase kE).biUnion (earOwnedEdges D)) :=
      Finset.disjoint_left.mpr fun j hjE hjU => by
        obtain ⟨k', hk', hjk'⟩ := Finset.mem_biUnion.mp hjU
        exact Finset.disjoint_left.mp
          (earOwnedEdges_pairwiseDisjoint D hkMem (Finset.mem_of_mem_erase hk')
            (Finset.ne_of_mem_erase hk').symm) hjE hjk'
    have hunionE : (rawOOOEars D).biUnion (earOwnedEdges D) =
        earOwnedEdges D kE ∪ ((rawOOOEars D).erase kE).biUnion (earOwnedEdges D) := by
      conv_lhs => rw [← Finset.insert_erase hkMem, Finset.biUnion_insert]
    have hcE : (earOwnedEdges D kE).card = 2 := by
      rw [earOwnedEdges_card D kE, ite_eq_right hSE.2]
    have h2 := congrArg Finset.card hunionE
    rw [Finset.card_union_of_disjoint hdisjE, hcE, hallOwnedCard] at h2
    exact ⟨by omega, by omega⟩
  have hS_card : S_blk.card = cert.B0 := by
    rw [← hB0_eq, Finset.card_insert_of_notMem hleaf_not_in,
      Finset.card_union_of_disjoint hDisjEO,
      Finset.card_image_of_injective _ hear_inj, Finset.card_attach,
      Finset.card_image_of_injective _ hord_inj]
    have hownedCard : owned.card = leafBlk.stepLen + earOwned.card := by
      rw [Finset.card_union_of_disjoint hDisj_leaf_earOwned, block_excisedBndEdges_card leafBlk]
    have hownedLe : owned.card ≤ D.B := by
      have := Finset.card_le_univ owned; rwa [Fintype.card_fin] at this
    have hsdiff : (Finset.univ \ owned).card = D.B - owned.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ owned)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    rw [hsdiff, hownedCard]; unfold attachedLeafActiveB0 activeBoundaryCount; rw [haCount]
    cases hK : K with
    | leaf4 lf _ hfan =>
      have hstep : leafBlk.stepLen = 2 := by simp [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
      have hEO : earOwned.card = 2 * singleEarCount D + 3 * quadCapCount D := by dsimp [earOwned]; rw [hrem, hallOwnedCard]
      rw [hstep, hrem, hrawCard, hEO, hfan]; simp; omega
    | cm4LeftEar lf _ hSE hfan _ _ =>
      have hstep : leafBlk.stepLen = 3 := by simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simp [remEars, hK]
      obtain ⟨hrc, hEO⟩ := hEraseOwned hSE
      have hEO' : earOwned.card + 2 = 2 * singleEarCount D + 3 * quadCapCount D := by dsimp [earOwned]; rwa [hrem]
      rw [hstep, hrem, hfan]; simp; omega
    | cm4RightEar lf _ hSE hfan _ _ =>
      have hstep : leafBlk.stepLen = 3 := by simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simp [remEars, hK]
      obtain ⟨hrc, hEO⟩ := hEraseOwned hSE
      have hEO' : earOwned.card + 2 = 2 * singleEarCount D + 3 * quadCapCount D := by dsimp [earOwned]; rwa [hrem]
      rw [hstep, hrem, hfan]; simp; omega
    | cm4Deg5 lf _ hfan _ =>
      have hstep : leafBlk.stepLen = 3 := by simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
      have hEO : earOwned.card = 2 * singleEarCount D + 3 * quadCapCount D := by dsimp [earOwned]; rw [hrem, hallOwnedCard]
      rw [hstep, hrem, hrawCard, hEO, hfan]; simp; omega
  have hDisjBnd : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedBndEdges := by
    intro b1 hb1 b2 hb2 hne; dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1 <;> rcases Finset.mem_insert.mp hb2 with rfl | h2
    · exact (hne rfl).elim
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'; rw [earQuadBlockOf_bndEdges]; exact hDisjLE_bnd k2.val k2.property
      · obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2'
        rw [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_sdiff.mp hj2).2 (Finset.mem_union_left _ hm)
    · rcases Finset.mem_union.mp h1 with h1' | h1'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; rw [earQuadBlockOf_bndEdges]; exact (hDisjLE_bnd k1.val k1.property).symm
      · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1'
        rw [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
        exact fun hm => (Finset.mem_sdiff.mp hj1).2 (Finset.mem_union_left _ hm)
    · rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, earQuadBlockOf_bndEdges]
        exact earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property)
          (fun h => hne (by cases Subtype.ext h; rfl))
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_sdiff.mp hj2).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k1.val, k1.property, hm⟩))
      · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
        exact fun hm => (Finset.mem_sdiff.mp hj1).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k2.val, k2.property, hm⟩))
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'
        simp only [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton]; exact fun h => hne (by rw [h])
  have hCovBnd : S_blk.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hjL : j ∈ leafBlk.excisedBndEdges
    · exact ⟨leafBlk, Finset.mem_insert_self _ _, hjL⟩
    · by_cases hjE : j ∈ earOwned
      · obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hjE
        refine ⟨earQuadBlockOf D k (Finset.mem_filter.mp (hremSub hk)).2,
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)), ?_⟩
        rwa [earQuadBlockOf_bndEdges]
      · refine ⟨K4ExcisionBlock.ordinary j,
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by
              simp [owned, hjL, hjE]⟩, rfl⟩)), by simp [K4ExcisionBlock.excisedBndEdges]⟩
  have hDisjFaces : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedFaces := by
    intro b1 hb1 b2 hb2 hne; dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1 <;> rcases Finset.mem_insert.mp hb2 with rfl | h2
    · exact (hne rfl).elim
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'; exact hDisjLE_faces k2.val k2.property
      · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'; simp [K4ExcisionBlock.excisedFaces]
    · rcases Finset.mem_union.mp h1 with h1' | h1'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; exact (hDisjLE_faces k1.val k1.property).symm
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
    · rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [Finset.disjoint_left]; intro f hf1 hf2
        obtain ⟨⟨j, hj⟩, hown1⟩ := earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp (hremSub k1.property)).2 hf1
        have hown2 := (earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp (hremSub k2.property)).2 hf2).2 j hj
        exact Finset.disjoint_left.mp
          (earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property)
            (fun h => hne (by cases Subtype.ext h; rfl)))
          (hown1 j hj) hown2
      · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'; simp [K4ExcisionBlock.excisedFaces]
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
  have hDisjLeaves : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedLeaves := by
    intro b1 hb1 b2 hb2 hne; dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1
    · have hemp : b2.excisedLeaves = ∅ := by
        rcases Finset.mem_insert.mp hb2 with rfl | h2
        · exact (hne rfl).elim
        · rcases Finset.mem_union.mp h2 with h2' | h2'; exact hear_leaves _ h2'; exact hord_leaves _ h2'
      rw [hemp]; exact Finset.disjoint_empty_right _
    · have hemp : b1.excisedLeaves = ∅ := by
        rcases Finset.mem_union.mp h1 with h1' | h1'; exact hear_leaves _ h1'; exact hord_leaves _ h1'
      rw [hemp]; exact Finset.disjoint_empty_left _
  obtain ⟨E0, hMem, hImg⟩ := excisedComplex_of_block_partition D S_blk hDisjBnd hCovBnd hDisjFaces hDisjLeaves
  let E : K4ExcisedComplex D cert.B0 := castExcisedComplex hS_card E0
  have hE0_inj : Function.Injective E0.blocks := by
    have hcard : (Finset.univ.image E0.blocks).card = (Finset.univ : Finset (Fin S_blk.card)).card := by
      rw [hImg]; simp
    intro a b hab
    exact (Finset.card_image_iff.mp hcard) (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hE_inj : Function.Injective E.blocks := by
    intro i1 i2 hEq
    have h0 : E0.blocks (i1.cast hS_card.symm) = E0.blocks (i2.cast hS_card.symm) := by
      simpa [E, castExcisedComplex_blocks] using hEq
    exact Fin.ext (by simpa using congrArg Fin.val (hE0_inj h0))
  have hE_img : Finset.univ.image E.blocks = S_blk := by
    ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← hImg]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.cast hS_card.symm, by simp [E, castExcisedComplex_blocks]⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.cast hS_card, by simp [E, castExcisedComplex_blocks]⟩
  have hLeafEqE : E.excisedLeafSites = {x} := by
    ext v; simp only [K4ExcisedComplex.excisedLeafSites, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      rw [castExcisedComplex_blocks] at hi
      rcases Finset.mem_insert.mp (hMem (i.cast hS_card.symm)) with hEq | hRest
      · rw [hEq, hleaf_leaves] at hi; exact Finset.mem_singleton.mp hi
      · have hemp : (E0.blocks (i.cast hS_card.symm)).excisedLeaves = ∅ := by
          rcases Finset.mem_union.mp hRest with h1 | h1; exact hear_leaves _ h1; exact hord_leaves _ h1
        rw [hemp] at hi; exact (Finset.notMem_empty v hi).elim
    · rintro rfl
      have hleafImg : leafBlk ∈ Finset.univ.image E.blocks := by
        rw [hE_img]; exact Finset.mem_insert_self _ _
      obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hleafImg
      exact ⟨i0, by rw [hi0, hleaf_leaves]; exact Finset.mem_singleton_self x⟩
  have hFilterCard (p : K4ExcisionBlock D → Bool) :
      (Finset.univ.filter fun i : Fin cert.B0 => p (E.blocks i) = true).card =
      (S_blk.filter fun b => p b = true).card := by
    rw [← hE_img, Finset.filter_image, Finset.card_image_of_injective _ hE_inj]
  have hLeafIsLeaf : isLeafBlock leafBlk = true := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]; cases K <;> rfl
  have hLeafNotEar : isSingleEarBlock leafBlk = false := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]; cases K <;> rfl
  have hLeafNotQuad : isQuadBlock leafBlk = false := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]; cases K <;> rfl
  have hRemFilter (p : K4ExcisionBlock D → Bool) (hL : p leafBlk = false)
      (hOrd : ∀ j : Fin D.B, p (.ordinary j) = false) :
      (S_blk.filter fun b => p b = true).card =
      (remEars.filter fun k =>
        if hk : isRawOOOEars D k then p (earQuadBlockOf D k hk) = true else False).card := by
    have hsub : S_blk.filter (fun b => p b = true) = earBlks.filter (fun b => p b = true) := by
      ext b; simp only [S_blk, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | h1 | h2, hp⟩
        · rw [hL] at hp; cases hp
        · exact ⟨h1, hp⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; rw [hOrd j] at hp; cases hp
      · rintro ⟨h1, hp⟩; exact ⟨Or.inr (Or.inl h1), hp⟩
    rw [hsub]
    have himgEq : earBlks.filter (fun b => p b = true) =
        (remEars.filter fun k =>
          if hk : isRawOOOEars D k then p (earQuadBlockOf D k hk) = true else False).attach.image
          (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp (hremSub (Finset.mem_filter.mp k.property).1)).2) := by
      ext b; simp only [earBlks, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hp⟩
        have hkRaw : isRawOOOEars D k := (Finset.mem_filter.mp (hremSub hk)).2
        exact ⟨k, ⟨hk, by simp [hkRaw, hp]⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hp⟩, rfl⟩
        have hkRaw : isRawOOOEars D k := (Finset.mem_filter.mp (hremSub hk)).2
        simp only [hkRaw, ↓reduceDIte] at hp
        exact ⟨⟨k, hk, rfl⟩, hp⟩
    rw [himgEq, Finset.card_image_of_injective _ (fun a b h => by
      have ha : a.val ∈ remEars := (Finset.mem_filter.mp a.property).1
      have hb : b.val ∈ remEars := (Finset.mem_filter.mp b.property).1
      exact Subtype.ext (congrArg (fun x : ↥remEars => x.val) (@hear_inj ⟨a.val, ha⟩ ⟨b.val, hb⟩ h))),
      Finset.card_attach]
  refine
    { E := E
      leafEq := hLeafEqE.trans hxEq.symm
      earCov := fun k hk => by
        have hkMem : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        by_cases hkRem : k ∈ remEars
        · have hbMem : earQuadBlockOf D k hk ∈ Finset.univ.image E.blocks := by
            rw [hE_img]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨k, hkRem⟩, Finset.mem_attach _ _, rfl⟩))
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbMem
          intro f hf; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi.symm ▸ hf⟩
        · have hleafImg : leafBlk ∈ Finset.univ.image E.blocks := by
            rw [hE_img]; exact Finset.mem_insert_self _ _
          obtain ⟨iL, _, hiL⟩ := Finset.mem_image.mp hleafImg
          cases hK : K with
          | leaf4 _ _ _ => simp [remEars, hK, hkMem] at hkRem
          | cm4Deg5 _ _ _ _ => simp [remEars, hK, hkMem] at hkRem
          | cm4LeftEar lf _ hSE _ hfEar _ =>
            have hkEq : k = ownerStep D 1 lf.k0 := by
              dsimp only [remEars] at hkRem; rw [hK] at hkRem
              by_contra hne; exact hkRem (Finset.mem_erase.mpr ⟨hne, hkMem⟩)
            subst hkEq
            rw [earQuadBlockOf_singleEar_faces D _ hSE]
            intro f hf; rw [Finset.mem_singleton.mp hf]
            refine Finset.mem_biUnion.mpr ⟨iL, Finset.mem_univ iL, ?_⟩
            rw [hiL]; simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedFaces] using hfEar
          | cm4RightEar lf _ hSE _ hfEar _ =>
            have hkEq : k = ownerStep D 2 lf.k0 := by
              dsimp only [remEars] at hkRem; rw [hK] at hkRem
              by_contra hne; exact hkRem (Finset.mem_erase.mpr ⟨hne, hkMem⟩)
            subst hkEq
            rw [earQuadBlockOf_singleEar_faces D _ hSE]
            intro f hf; rw [Finset.mem_singleton.mp hf]
            refine Finset.mem_biUnion.mpr ⟨iL, Finset.mem_univ iL, ?_⟩
            rw [hiL]; simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedFaces] using hfEar
      cm4 := fun i => by
        have hm := hMem (i.cast hS_card.symm)
        have hEq : E.blocks i = E0.blocks (i.cast hS_card.symm) := castExcisedComplex_blocks hS_card E0 i
        rcases Finset.mem_insert.mp hm with hL | hRest
        · have hbi : E.blocks i = leafBlk := hEq.trans hL
          cases hK : K with
          | leaf4 lf _ _ =>
            have hbi' : E.blocks i = K4ExcisionBlock.leaf4 lf pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; trivial
          | cm4LeftEar lf hx' _ _ _ _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; exact ⟨lf, pp, rfl, by rw [hLeafEqE, hx']⟩
          | cm4RightEar lf hx' _ _ _ _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; exact ⟨lf, pp, rfl, by rw [hLeafEqE, hx']⟩
          | cm4Deg5 lf hx' _ _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; exact ⟨lf, pp, rfl, by rw [hLeafEqE, hx']⟩
        · rw [hEq]
          rcases Finset.mem_union.mp hRest with h1 | h1
          · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp h1; rw [← hkEq]; unfold earQuadBlockOf; split_ifs <;> trivial
          · obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp h1; rw [← hjEq]; trivial
      cm4Kind := fun i => by
        have hm := hMem (i.cast hS_card.symm)
        have hEq : E.blocks i = E0.blocks (i.cast hS_card.symm) := castExcisedComplex_blocks hS_card E0 i
        rcases Finset.mem_insert.mp hm with hL | hRest
        · have hbi : E.blocks i = leafBlk := hEq.trans hL
          cases hK : K with
          | leaf4 lf _ _ =>
            have hbi' : E.blocks i = K4ExcisionBlock.leaf4 lf pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; trivial
          | cm4LeftEar lf _ _ hfan _ _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; by_contra h; exact absurd (hLK.1 h) (by omega)
          | cm4RightEar lf _ _ hfan _ _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; by_contra h; exact absurd (hLK.1 h) (by omega)
          | cm4Deg5 lf _ hfan _ =>
            have hbi' : E.blocks i = lf.toBlock pp := by simpa [leafBlk, hK, AttachedLeafKind.toBlock] using hbi
            rw [hbi']; by_contra h; exact absurd (hLK.1 h) (by omega)
        · rw [hEq]
          rcases Finset.mem_union.mp hRest with h1 | h1
          · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp h1; rw [← hkEq]; unfold earQuadBlockOf; split_ifs <;> trivial
          · obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp h1; rw [← hjEq]; trivial
      ear1Count := by
        rw [hFilterCard isSingleEarBlock, hRemFilter isSingleEarBlock hLeafNotEar (fun _ => rfl)]
        have hSetEq : (remEars.filter fun k =>
            if hk : isRawOOOEars D k then isSingleEarBlock (earQuadBlockOf D k hk) = true else False) =
            remEars ∩ singleEarIndices D := by
          ext k; simp only [Finset.mem_filter, Finset.mem_inter, singleEarIndices, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk, hp⟩
            have hraw : isRawOOOEars D k := (Finset.mem_filter.mp (hremSub hk)).2
            simp only [hraw, ↓reduceDIte] at hp
            exact ⟨hk, (earQuadBlockOf_blockKind D k hraw).1.mp hp⟩
          · rintro ⟨hk, hSE⟩
            exact ⟨hk, by simp [hSE.1, (earQuadBlockOf_blockKind D k hSE.1).1.mpr hSE]⟩
        rw [hSetEq]
        cases hK : K with
        | leaf4 _ _ hfan =>
          have hNotCm4 : cert.kind ≠ .v4fCm4 := fun h => (hLK.2 h).1 hfan
          have he1 : singleEarCount D = cert.e1 := by simpa [hNotCm4] using hMatch.e1_eq
          have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
          have hsubSE : singleEarIndices D ⊆ rawOOOEars D := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
          rw [hrem, Finset.inter_eq_right.mpr hsubSE]
          exact he1
        | cm4Deg5 _ _ hfan _ =>
          have hcm : cert.kind = .v4fCm4 := by by_contra h; exact absurd (hLK.1 h) (by omega)
          have he1 : singleEarCount D = cert.e1 := (hLK.2 hcm).2.1 hfan
          have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
          have hsubSE : singleEarIndices D ⊆ rawOOOEars D := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
          rw [hrem, Finset.inter_eq_right.mpr hsubSE]
          exact he1
        | cm4LeftEar lf _ hSE hfan _ _ =>
          have hcm : cert.kind = .v4fCm4 := by by_contra h; exact absurd (hLK.1 h) (by omega)
          have he1 : singleEarCount D = cert.e1 + 1 := (hLK.2 hcm).2.2 hfan
          have hrem : remEars = (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simp [remEars, hK]
          have hinter : (rawOOOEars D).erase (ownerStep D 1 lf.k0) ∩ singleEarIndices D =
              (singleEarIndices D).erase (ownerStep D 1 lf.k0) := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase, rawOOOEars, singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hne, _⟩, hS⟩; exact ⟨hne, hS⟩
            · rintro ⟨hne, hS⟩; exact ⟨⟨hne, hS.1⟩, hS⟩
          rw [hrem, hinter]
          have hmemSE : ownerStep D 1 lf.k0 ∈ singleEarIndices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSE⟩
          have hc := Finset.card_erase_add_one hmemSE
          change ((singleEarIndices D).erase (ownerStep D 1 lf.k0)).card + 1 = singleEarCount D at hc
          omega
        | cm4RightEar lf _ hSE hfan _ _ =>
          have hcm : cert.kind = .v4fCm4 := by by_contra h; exact absurd (hLK.1 h) (by omega)
          have he1 : singleEarCount D = cert.e1 + 1 := (hLK.2 hcm).2.2 hfan
          have hrem : remEars = (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simp [remEars, hK]
          have hinter : (rawOOOEars D).erase (ownerStep D 2 lf.k0) ∩ singleEarIndices D =
              (singleEarIndices D).erase (ownerStep D 2 lf.k0) := by
            ext k; simp only [Finset.mem_inter, Finset.mem_erase, rawOOOEars, singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hne, _⟩, hS⟩; exact ⟨hne, hS⟩
            · rintro ⟨hne, hS⟩; exact ⟨⟨hne, hS.1⟩, hS⟩
          rw [hrem, hinter]
          have hmemSE : ownerStep D 2 lf.k0 ∈ singleEarIndices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSE⟩
          have hc := Finset.card_erase_add_one hmemSE
          change ((singleEarIndices D).erase (ownerStep D 2 lf.k0)).card + 1 = singleEarCount D at hc
          omega
      quad2Count := by
        rw [hFilterCard isQuadBlock, hRemFilter isQuadBlock hLeafNotQuad (fun _ => rfl), ← hMatch.e2_eq]
        unfold quadCapCount
        congr 1; ext k; simp only [Finset.mem_filter, quadCapIndices, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hk, hp⟩
          have hraw : isRawOOOEars D k := (Finset.mem_filter.mp (hremSub hk)).2
          simp only [hraw, ↓reduceDIte] at hp
          exact (earQuadBlockOf_blockKind D k hraw).2.1.mp hp
        · intro hQ
          have hraw : isRawOOOEars D k := by rcases hQ with hF | hB; exact hF.1; exact hB.1
          have hkRaw : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw⟩
          have hkRem : k ∈ remEars := by
            dsimp only [remEars]
            cases hK : K with
            | leaf4 _ _ _ => exact hkRaw
            | cm4Deg5 _ _ _ _ => exact hkRaw
            | cm4LeftEar lf _ hSE _ _ _ =>
              exact Finset.mem_erase.mpr ⟨fun h => hSE.2 (h ▸ hQ), hkRaw⟩
            | cm4RightEar lf _ hSE _ _ _ =>
              exact Finset.mem_erase.mpr ⟨fun h => hSE.2 (h ▸ hQ), hkRaw⟩
          exact ⟨hkRem, by simp [hraw, (earQuadBlockOf_blockKind D k hraw).2.1.mpr hQ]⟩
      leafCount := by
        rw [ha1, hFilterCard isLeafBlock]
        have hsub : S_blk.filter (fun b => isLeafBlock b = true) = {leafBlk} := by
          ext b; simp only [S_blk, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | h1 | h2, hp⟩
            · rfl
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
              rw [(earQuadBlockOf_blockKind D k.val (Finset.mem_filter.mp (hremSub k.property)).2).2.2] at hp; cases hp
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; cases hp
          · rintro rfl; exact ⟨Or.inl rfl, hLeafIsLeaf⟩
        rw [hsub, Finset.card_singleton]
      balance := fun prices hPad i => by
        rw [castExcisedComplex_blocks]
        rcases Finset.mem_insert.mp (hMem (i.cast hS_card.symm)) with hEq | hRest
        · rw [hEq]
          exact K.toBlock_zeroFootprintBalance hU (buildK4GlobalDualWeights D cert prices) pp
            (buildK4GlobalDualWeights_wL D cert prices)
            (buildK4GlobalDualWeights_wR D cert prices)
            (hPad x hxMem)
        · rcases Finset.mem_union.mp hRest with h1 | h1
          · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp h1; rw [← hEq]
            exact earQuadBlockOf_zeroFootprintBalance D hU
              (buildK4GlobalDualWeights_wL D cert prices)
              (buildK4GlobalDualWeights_wR D cert prices)
              k.val (Finset.mem_filter.mp (hremSub k.property)).2
          · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h1; rw [← hEq]
            exact K4ExcisionBlock.zeroFootprintBalance_ordinary
              (buildK4GlobalDualWeights_wL D cert prices)
              (buildK4GlobalDualWeights_wR D cert prices) j }

theorem sliceEnv_a_le_one {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) : env.c.a ≤ 1 := by
  have h := hwf.hdr_ok
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.2.2.1

/-- Unified `a ∈ {0, 1}` enriched excised complex witness constructor. -/
noncomputable def k4ExcisedClosureData_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (haLe : cert.a ≤ 1) (hMatch : MatchesK4Family D cert)
    (hLeafKind : K4LeafKindMatchesCert D cert) (pp : PadParams) :
    K4ExcisedClosureData D hT cert pp :=
  if ha0 : cert.a = 0 then
    k4ExcisedClosureData_a0 D hT hchk hMatch ha0 pp
  else
    k4ExcisedClosureData_a1 D hT hchk hMatch (by omega) hLeafKind pp

/-- Build `ExcisedCoreBlockCover` and `K4ExcisedWellFormed` directly from
`K4ExcisedClosureData` and ONLY the genuine frontend facts (`hM29Empty`, `hLayout`,
`hCapDecomp`, and `K4LeafExcisionStable` when `a = 1`). -/
theorem k4ExcisedClosureData_core_and_wf
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {cert : K4SliceCert} (haLe : cert.a ≤ 1)
    (hMatch : MatchesK4Family D cert) {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hStable : K4LeafExcisionStable D cert ec.E) :
    Nonempty (ExcisedCoreBlockCover D ec.E) ∧ K4ExcisedWellFormed D cert ec.E := by
  have haLeD : attachedLeafCount D ≤ 1 := hMatch.a_eq.symm ▸ haLe
  exact ⟨⟨excisedCoreBlockCover_of_excised D hT ec.E haLeD ec.leafEq⟩,
    k4ExcisedWellFormed_of_excised D hT ec.E haLe hM29Empty hLayout hCapDecomp
      ec.earCov ec.cm4 ec.ear1Count ec.quad2Count ec.leafCount
      hStable.no_double hStable.gThr_surv⟩

/-- Direct `K4No00Guard` discharge from `cert.no00 = false`, `zeroFanCount D ≤ 1`,
or `checkNo00Immune` at ANY uniform shell fan bound `gMax`. -/
theorem k4No00Guard_of_cover_or_budget (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert)
    (h : cert.no00 = false ∨ zeroFanCount D ≤ 1 ∨
      checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card) (maxFanDegree D) = true ∨
      (∃ gMax : Nat, (∀ s ∈ ShellSites D, fanDegree D s ≤ gMax) ∧
        checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card) gMax = true)) :
    K4No00Guard D cert := by
  rcases h with hf | hz | himm | ⟨gMax, hg, himm⟩
  · exact k4No00Guard_of_cover D cert (Or.inl hf)
  · exact k4No00Guard_of_cover D cert (Or.inr (Or.inl hz))
  · exact k4No00Guard_of_cover D cert (Or.inr (Or.inr himm))
  · exact k4No00Guard_of_cover D cert (Or.inr (Or.inl (zeroFanCount_le_one_of_budget D hg himm)))

/-! ## Section 3: `K4SchemaSlotLengths`, Slot Alignment & `K4OnlineCorridorDomain` Closure -/

/-! ### 3A. Unconditional `K4SchemaSlotLengths` & Corridor Slot Alignments -/

private theorem array_filter_tag_count_ofFn {n : Nat} (f : Fin n → FKey)
    (htag : ∀ i : Fin n, (f i).tag ≠ tPAD) :
    ((Array.ofFn f).toList.filter fun fk => fk.tag != tPAD).length = n ∧
    ((Array.ofFn f).toList.filter fun fk => fk.tag == tPAD).length = 0 := by
  have hallNe : ∀ fk ∈ (Array.ofFn f).toList, (fk.tag != tPAD) = true := by
    intro fk hfk
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hfk
    obtain ⟨i, hi, rfl⟩ := hfk
    have hi' : i < n := by simpa using hi
    simp [Array.getElem_ofFn, bne_iff_ne, htag ⟨i, hi'⟩]
  have hallF : ∀ fk ∈ (Array.ofFn f).toList, (fk.tag == tPAD) = false := by
    intro fk hfk
    have h := bne_iff_ne.mp (hallNe fk hfk)
    exact beq_false_of_ne h
  refine ⟨?_, ?_⟩
  · rw [List.filter_eq_self.mpr hallNe]; simp
  · rw [List.filter_eq_nil_iff.mpr (fun fk hfk => by simp [hallF fk hfk])]; rfl

private theorem canonFKey_tag (tag : Nat) (a b c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c).tag = tag := rfl

private theorem sooFanStd_lengths (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) :
    let (fs, bs) := sooFanStd sv sig gbP gbN ekL ekR inFn
    fs.size = sig.g ∧ bs.size = sig.g ∧
    (∀ i < fs.size, (fs.getD i default).tag ≠ tPAD) := by
  unfold sooFanStd
  by_cases hg : sig.g = 0
  · simp [hg]
  · simp only [hg, beq_iff_eq, ↓reduceIte, Array.size_ofFn, true_and]
    intro i hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
      Option.getD_some, Array.getElem_ofFn, canonFKey_tag]
    decide

private theorem sooFanLp_lengths (sig : DPState) (gbP gbN : Nat) :
    let (fs, bsL, padOpt, bsR) := sooFanLp sig gbP gbN
    if sig.isLp then
      (∃ bPad, padOpt = some bPad ∧ bPad.ek.tag ≠ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO ∧ bPad.isLeaf = 1) ∧
      bsL.size = sig.gL ∧ bsR.size = sig.gR ∧
      fs.size = sig.gL + 1 + sig.gR ∧
      (∀ i < fs.size, (fs.getD i default).tag = tPAD ↔ i = sig.gL) ∧
      (∀ i < bsL.size, (bsL.getD i default).isLeaf = 0) ∧
      (∀ i < bsR.size, (bsR.getD i default).isLeaf = 0)
    else
      padOpt = none ∧ bsL.size = sig.g ∧ bsR.size = 0 ∧ fs.size = sig.g ∧
      (∀ i < fs.size, (fs.getD i default).tag ≠ tPAD) ∧
      (∀ i < bsL.size, (bsL.getD i default).isLeaf = 0) := by
  unfold sooFanLp
  cases hlp : sig.isLp
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    by_cases hg : sig.g = 0
    · simp [hg]
    · simp only [hg, beq_iff_eq, ↓reduceIte, Array.size_ofFn, Array.size_empty, true_and]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
          Option.getD_some, Array.getElem_ofFn, canonFKey_tag]; decide
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
          Option.getD_some, Array.getElem_ofFn]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let oA := if sig.gL == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp gbP 3 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA
    let oD := if sig.gR == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp 3 gbN else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD
    let ekPA := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_A (.vtx oA)
    let ekPD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_D (.vtx oD)
    let ekAD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOOLad oA oD
    let fPad : FKey := ⟨tPAD, ⟨sig.sv, some ekAD, 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    let fsL : Array FKey :=
      if sig.gL == 0 then #[]
      else
        let oSeqL := (#[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push oA
        Array.ofFn fun i : Fin sig.gL =>
          let oa := oSeqL.getD i.val default
          let ob := oSeqL.getD (i.val + 1) default
          let eka := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx oa)
          let ekb := if i.val + 1 == sig.gL then ekPA else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx ob)
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
    let fsR : Array FKey :=
      if sig.gR == 0 then #[]
      else
        let oSeqR := (#[oD] ++ Array.replicate (sig.gR - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp 1 gbN)
        Array.ofFn fun i : Fin sig.gR =>
          let oa := oSeqR.getD i.val default
          let ob := oSeqR.getD (i.val + 1) default
          let eka := if i.val == 0 then ekPD else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx oa)
          let ekb := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val + 1 == sig.gR then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx ob)
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
    have hLsz : fsL.size = sig.gL := by dsimp only [fsL]; by_cases h0 : sig.gL = 0 <;> simp [h0]
    have hRsz : fsR.size = sig.gR := by dsimp only [fsR]; by_cases h0 : sig.gR = 0 <;> simp [h0]
    have hfsL_ne (i : Nat) (hi : i < sig.gL) : (fsL.getD i default).tag ≠ tPAD := by
      dsimp only [fsL]
      have hne0 : (sig.gL == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
        Option.getD_some, Array.getElem_ofFn, canonFKey_tag]
      decide
    have hfsR_ne (i : Nat) (hi : i < sig.gR) : (fsR.getD i default).tag ≠ tPAD := by
      dsimp only [fsR]
      have hne0 : (sig.gR == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
        Option.getD_some, Array.getElem_ofFn, canonFKey_tag]
      decide
    have hfstL : (if sig.gL == 0 then (#[], #[]) else
        let oSeqL := (#[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push oA
        let f := Array.ofFn fun i : Fin sig.gL =>
          let oa := oSeqL.getD i.val default
          let ob := oSeqL.getD (i.val + 1) default
          let eka := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx oa)
          let ekb := if i.val + 1 == sig.gL then ekPA else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx ob)
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin sig.gL =>
          let oa := oSeqL.getD i.val default
          let ob := oSeqL.getD (i.val + 1) default
          (⟨oa, ob, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob, true, 0⟩ : BBase)
        (f, b)).1 = fsL := by
      by_cases h0 : sig.gL = 0 <;> simp [h0, fsL]
    have hfstR : (if sig.gR == 0 then (#[], #[]) else
        let oSeqR := (#[oD] ++ Array.replicate (sig.gR - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp 1 gbN)
        let f := Array.ofFn fun i : Fin sig.gR =>
          let oa := oSeqR.getD i.val default
          let ob := oSeqR.getD (i.val + 1) default
          let eka := if i.val == 0 then ekPD else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx oa)
          let ekb := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val + 1 == sig.gR then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx ob)
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin sig.gR =>
          let oa := oSeqR.getD i.val default
          let ob := oSeqR.getD (i.val + 1) default
          (⟨oa, ob, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob, true, 0⟩ : BBase)
        (f, b)).1 = fsR := by
      by_cases h0 : sig.gR = 0 <;> simp [h0, fsR]
    refine ⟨⟨_, rfl, by simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOOLad, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2]; decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases h0 : sig.gL = 0 <;> simp [h0]
    · by_cases h0 : sig.gR = 0 <;> simp [h0]
    · rw [hfstL, hfstR, Array.size_append, Array.size_push, hLsz, hRsz]
    · intro i hi
      rw [hfstL, hfstR] at hi ⊢
      have hi' : i < ((fsL.push fPad) ++ fsR).size := hi
      rw [Array.size_append, Array.size_push, hLsz, hRsz] at hi'
      by_cases hlt : i < sig.gL
      · have h1 : i < (fsL.push fPad).size := by rw [Array.size_push, hLsz]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
          Option.getD_some, Array.getElem_append_left h1, Array.getElem_push_lt (by rw [hLsz]; exact hlt)]
        have hne := hfsL_ne i hlt
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hLsz]; exact hlt),
          Option.getD_some] at hne
        exact ⟨fun ht => (hne ht).elim, fun he => by omega⟩
      · by_cases heq : i = sig.gL
        · subst heq
          have h1 : sig.gL < (fsL.push fPad).size := by rw [Array.size_push, hLsz]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
            Option.getD_some, Array.getElem_append_left h1]
          have heq' : (fsL.push fPad)[sig.gL]'h1 = (fsL.push fPad)[fsL.size]'(by rw [Array.size_push]; omega) := by
            congr 1; exact hLsz.symm
          rw [heq', Array.getElem_push_eq]; simp [fPad]
        · have hge : (fsL.push fPad).size ≤ i := by rw [Array.size_push, hLsz]; omega
          have hri : i - (sig.gL + 1) < sig.gR := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
            Option.getD_some, Array.getElem_append_right hge]
          have hidxEq : i - (fsL.push fPad).size = i - (sig.gL + 1) := by rw [Array.size_push, hLsz]
          have hne := hfsR_ne (i - (sig.gL + 1)) hri
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hRsz]; exact hri),
            Option.getD_some] at hne
          have hne' : (fsR[i - (fsL.push fPad).size]'(by rw [hRsz, hidxEq]; exact hri)).tag ≠ tPAD := by
            simpa only [hidxEq] using hne
          exact ⟨fun ht => (hne' ht).elim, fun he => (heq he).elim⟩
    · intro i hi
      have hne0 : (sig.gL == 0) = false := beq_false_of_ne (by by_cases h0 : sig.gL = 0 <;> simp [h0] at hi; omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_ofFn]
    · intro i hi
      have hne0 : (sig.gR == 0) = false := beq_false_of_ne (by by_cases h0 : sig.gR = 0 <;> simp [h0] at hi; omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_ofFn]

private theorem applyFanCutPat_pad_tag_iff (ooCutSep off : Nat) (fs : Array FKey)
    (bs : Array BBase) (pat : CutPat)
    (hSafe : ∀ idx < bs.size, (bs.getD idx default).ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO →
      (fs.getD (off + idx) default).tag ≠ tPAD) :
    let fks := (applyFanCutPat ooCutSep off fs bs pat).1
    fks.length = fs.size ∧
    ∀ i < fs.size, (fks.getD i default).tag = tPAD ↔ (fs.getD i default).tag = tPAD := by
  have hlen := (applyFanCutPat_len ooCutSep off fs bs pat).1
  refine ⟨hlen, ?_⟩
  unfold applyFanCutPat
  by_cases h0 : ooCutSep == 0
  · simp only [h0, ↓reduceIte]
    intro i hi
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (idxs : List Nat) (arr : Array FKey),
        (∀ idx ∈ idxs, idx < bs.size) →
        (∀ idx < bs.size, (bs.getD idx default).ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO →
          (arr.getD (off + idx) default).tag ≠ tPAD) →
        let res := idxs.foldl (init := arr) fun a idx =>
          let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
          let oldB := bs.getD idx default
          let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then
            a.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)
          else a
        res.size = arr.size ∧
        ∀ i < arr.size, (res.getD i default).tag = tPAD ↔ (arr.getD i default).tag = tPAD := by
      intro idxs
      induction idxs with
      | nil => intro arr _ _; exact ⟨rfl, fun _ _ => Iff.rfl⟩
      | cons j rest ih =>
        intro arr hmem hS
        simp only [List.foldl_cons]
        have hjLt : j < bs.size := hmem j List.mem_cons_self
        let spec := pat.specs.getD j (0, 0, 0)
        let oldB := bs.getD j default
        let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek spec.1 ooCutSep spec.2.1 spec.2.2
        let arr' := if nek != oldB.ek then
          arr.set! (off + j) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (off + j) default) oldB.ek nek)
          else arr
        have harr'_sz : arr'.size = arr.size := by dsimp only [arr']; split_ifs <;> simp
        have harr'_iff : ∀ i < arr.size, (arr'.getD i default).tag = tPAD ↔ (arr.getD i default).tag = tPAD := by
          intro i hi
          dsimp only [arr']
          by_cases hne : (nek != oldB.ek) = true
          · simp only [hne, ↓reduceIte]
            have hOO : oldB.ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO := by
              by_contra hnotOO
              have heq : nek = oldB.ek := by
                dsimp only [nek]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk
                simp [bne_iff_ne, hnotOO]
              simp [heq] at hne
            by_cases hiEq : i = off + j
            · subst hiEq
              simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
                Array.getElem?_eq_getElem (show off + j < (arr.setIfInBounds (off + j) _).size by simp [hi]),
                Option.getD_some, Array.getElem_setIfInBounds_self,
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO, canonFKey_tag]
              have hnotP := hS j hjLt hOO
              refine ⟨fun ht => absurd ht (by decide), fun ht => ?_⟩
              exact (hnotP (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using ht)).elim
            · simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
                Array.getElem?_eq_getElem (show i < (arr.setIfInBounds (off + j) _).size by simp [hi]),
                Array.getElem?_eq_getElem hi, Option.getD_some]
              rw [Array.getElem_setIfInBounds_ne (h := Ne.symm hiEq)]
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hS' : ∀ idx < bs.size, (bs.getD idx default).ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO →
            (arr'.getD (off + idx) default).tag ≠ tPAD := by
          intro idx hidx hOO
          by_cases hlt : off + idx < arr.size
          · intro hP; exact hS idx hidx hOO ((harr'_iff (off + idx) hlt).mp hP)
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
            simp [default]; decide
        obtain ⟨hsz, hiff⟩ := ih arr' (fun idx hidx => hmem idx (List.mem_cons_of_mem j hidx)) hS'
        exact ⟨hsz.trans harr'_sz, fun i hi => (hiff i (harr'_sz ▸ hi)).trans (harr'_iff i hi)⟩
    obtain ⟨hsz, hiff⟩ := hfold (List.range bs.size) fs (fun _ h => List.mem_range.mp h) hSafe
    intro i hi
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    exact hiff i hi

private theorem list_filter_count_of_pad_iff {l : List FKey} {n : Nat}
    (hlen : l.length = n)
    (hNone : ∀ i < n, (l.getD i default).tag ≠ tPAD) :
    (l.filter fun fk => fk.tag != tPAD).length = n ∧
    (l.filter fun fk => fk.tag == tPAD).length = 0 := by
  have hallNe : ∀ fk ∈ l, (fk.tag != tPAD) = true := by
    intro fk hfk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfk
    have h := hNone i (hlen ▸ hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    exact bne_iff_ne.mpr h
  refine ⟨by rw [List.filter_eq_self.mpr hallNe, hlen], ?_⟩
  rw [List.filter_eq_nil_iff.mpr (fun fk hfk => by
    simp [beq_false_of_ne (bne_iff_ne.mp (hallNe fk hfk))])]
  rfl

private theorem list_filter_count_of_unique_pad {l : List FKey} {n pIdx : Nat}
    (hlen : l.length = n) (hp : pIdx < n)
    (hUniq : ∀ i < n, (l.getD i default).tag = tPAD ↔ i = pIdx) :
    (l.filter fun fk => fk.tag != tPAD).length = n - 1 ∧
    (l.filter fun fk => fk.tag == tPAD).length = 1 := by
  have hpart : (l.filter fun fk => fk.tag != tPAD).length +
      (l.filter fun fk => fk.tag == tPAD).length = l.length := by
    clear hlen hp hUniq
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases h : (a.tag == tPAD)
      · have hne : (a.tag != tPAD) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h)
        simp only [hne, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      · have heq : (a.tag != tPAD) = false := bne_eq_false_iff_eq.mpr (beq_iff_eq.mp h)
        simp only [heq, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
  have hpad1 : (l.filter fun fk => fk.tag == tPAD).length = 1 := by
    have hmap : l = (List.finRange l.length).map fun i => l[i.val] := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    have hfilt : (l.filter fun fk => fk.tag == tPAD).length =
        ((List.finRange l.length).filter fun i => l[i.val].tag == tPAD).length := by
      conv_lhs => rw [hmap]
      rw [List.filter_map, List.length_map]; rfl
    rw [hfilt]
    have hEq : (List.finRange l.length).filter (fun i => l[i.val].tag == tPAD) =
        [⟨pIdx, hlen.symm ▸ hp⟩] := by
      have hnd : ((List.finRange l.length).filter fun i => l[i.val].tag == tPAD).Nodup :=
        (List.nodup_finRange l.length).filter _
      have hmem (i : Fin l.length) :
          i ∈ (List.finRange l.length).filter (fun j => l[j.val].tag == tPAD) ↔
          i = ⟨pIdx, hlen.symm ▸ hp⟩ := by
        simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        have h := hUniq i.val (hlen ▸ i.isLt)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] at h
        exact h.trans ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
      cases hL : (List.finRange l.length).filter (fun i => l[i.val].tag == tPAD) with
      | nil =>
        have hm := (hmem ⟨pIdx, hlen.symm ▸ hp⟩).mpr rfl
        rw [hL] at hm; cases hm
      | cons a rest =>
        have ha : a = ⟨pIdx, hlen.symm ▸ hp⟩ := (hmem a).mp (by rw [hL]; exact List.mem_cons_self)
        subst ha
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = ⟨pIdx, hlen.symm ▸ hp⟩ :=
            (hmem b).mp (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          subst hb
          rw [hL, List.nodup_cons] at hnd
          exact (hnd.1 List.mem_cons_self).elim
    rw [hEq]; rfl
  exact ⟨by omega, hpad1⟩

private theorem buildEar1StdShape_lengths (p : AutoParams) (s1 s2 : DPState) (g : Nat) :
    (buildEar1StdShape p s1 s2 g).fsBase.size = 3 + g ∧
    (buildEar1StdShape p s1 s2 g).bsBase.size = g ∧
    ∀ i < 3 + g, ((buildEar1StdShape p s1 s2 g).fsBase.getD i default).tag ≠ tPAD := by
  unfold buildEar1StdShape
  dsimp only
  have hStd := sooFanStd_lengths
    (if p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR g else (⟨false, 0, g, 0, 0⟩ : DPState).svStd)
    ⟨false, 0, g, 0, 0⟩ s1.gbStd s2.gbStd
    (if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL (.int g) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min g 2)))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min g 2)))
    (if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TR) (.int g) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min g 2) s2.gbStd))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min g 2) s2.gbStd))
    (fun ol => if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_IN (.int g) (.vtx ol) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in g ol)
  cases hsp : sooFanStd
      (if p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR g else (⟨false, 0, g, 0, 0⟩ : DPState).svStd)
      ⟨false, 0, g, 0, 0⟩ s1.gbStd s2.gbStd
      (if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL (.int g) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min g 2)))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min g 2)))
      (if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TR) (.int g) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min g 2) s2.gbStd))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min g 2) s2.gbStd))
      (fun ol => if p.ees == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_IN (.int g) (.vtx ol) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in g ol) with
  | mk fFan bFan =>
    rw [hsp] at hStd; dsimp only at hStd ⊢
    obtain ⟨hfSz, hbSz, hfNe⟩ := hStd
    refine ⟨by simp [hfSz], hbSz, fun i hi => ?_⟩
    by_cases h3 : i < 3
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hfSz]; exact hi),
        Option.getD_some, Array.getElem_append_left (by simpa using h3)]
      interval_cases i <;> (simp [canonFKey_tag]; decide)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hfSz]; exact hi),
        Option.getD_some, Array.getElem_append_right (by simp; omega)]
      have hi3 : i - 3 < fFan.size := by rw [hfSz]; omega
      have hf := hfNe (i - 3) hi3
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi3, Option.getD_some] at hf
      exact hf

private theorem sooFanStd_fst_size (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (mkIn : VKey → EKey) :
    (sooFanStd sv sig gbP gbN ekL ekR mkIn).1.size = sig.g :=
  (sooFanStd_lengths sv sig gbP gbN ekL ekR mkIn).1

private theorem buildEar2Shape_fsBase_size (p : AutoParams) (s1 s2 : DPState)
    (orient : K4Ear2Orient) (gT gM : Nat) :
    (buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).fsBase.size = 5 + gT + gM := by
  unfold buildEar2Shape
  by_cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L
  · simp only [hk, beq_self_eq_true, ↓reduceIte, Array.size_append, sooFanStd_fst_size]
    simp
  · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, Array.size_append, sooFanStd_fst_size]
    simp; omega

/-- **Unconditional `K4SchemaSlotLengths` for `onlineAutomatonSchema`**:
discharges `K4SchemaSlotLengths D cert E P (onlineAutomatonSchema env entries) CD`
directly from `k4CorridorDecomp_of_excised_faceLengths` with no extra hypotheses. -/
theorem k4SchemaSlotLengths_of_excised_online
    {eval : K2EvaluatorSpec} {env : SliceEnv} (hwf : SliceEnvWF eval env)
    (D : RadialStrictVoronoiCover 30 radius)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E CD) :
    K4SchemaSlotLengths D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) CD := by
  let cert := materializeK4SliceCert env pi1 entries
  have ha_eq : cert.a = env.c.a := rfl
  refine k4SchemaSlotLengths_of_online D cert E P env entries CD (fun j => ?_) (fun j => ?_)
  · dsimp only
    set s := DPState.ofShellSig (CD.core_sig j)
    have hBL := CD.coreFanBnds_len j
    have hPL := CD.coreFanPads_len j
    have hFL := hFaceLens.core_faces_len j
    have hsFan : (CD.core_sig j).fanBlocks = if s.isLp then 1 + s.gL + s.gR else s.g := rfl
    have hsLeaf : (CD.core_sig j).leafCount = if s.isLp then 1 else 0 := rfl
    unfold a1FanOf
    by_cases ha1 : (env.c.a == 1) = true
    · simp only [ha1, ↓reduceIte]
      have hLp := sooFanLp_lengths s (CD.gbPrev j) (CD.gbNext j)
      cases hsp : sooFanLp s (CD.gbPrev j) (CD.gbNext j) with
      | mk fs rest =>
        rcases rest with ⟨bsL, padOpt, bsR⟩
        rw [hsp] at hLp; dsimp only at hLp
        cases hIsLp : s.isLp
        · simp only [hIsLp, Bool.false_eq_true, ↓reduceIte] at hLp hsFan hsLeaf
          obtain ⟨rfl, hbsL, hbsR, hfs, hfsNe, _⟩ := hLp
          dsimp only
          have hap := applyFanCutPat_pad_tag_iff env.p.ooCutSep 0 fs bsL
            (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
              (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))
            (fun idx hidx _ => by rw [Nat.zero_add]; exact hfsNe idx (by omega))
          obtain ⟨hF, hP⟩ := list_filter_count_of_pad_iff hap.1
            (fun i hi hPad => hfsNe i hi ((hap.2 i hi).mp hPad))
          rw [hIsLp] at hF hP
          rw [hF, hP]
          exact ⟨by omega, by omega, by omega⟩
        · simp only [hIsLp, ↓reduceIte] at hLp hsFan hsLeaf
          obtain ⟨⟨bPad, rfl, hbPadOO, _⟩, hbsL, hbsR, hfs, hfsPad, _, _⟩ := hLp
          dsimp only
          have hap := applyFanCutPat_pad_tag_iff env.p.ooCutSep 0 fs ((bsL.push bPad) ++ bsR)
            (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
              (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j))) (by
            intro idx hidx hOO
            rw [Array.size_append, Array.size_push, hbsL, hbsR] at hidx
            rw [Nat.zero_add]
            intro hPad
            have hEq := (hfsPad idx (by omega)).mp hPad
            subst hEq
            have h1 : s.gL < (bsL.push bPad).size := by rw [Array.size_push, hbsL]; omega
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_append, Array.size_push, hbsL, hbsR]; omega),
              Option.getD_some, Array.getElem_append_left h1] at hOO
            have hOO' : (bsL.push bPad)[bsL.size].ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO := by
              simpa [hbsL] using hOO
            rw [Array.getElem_push_eq] at hOO'
            exact hbPadOO hOO')
          obtain ⟨hF, hP⟩ := list_filter_count_of_unique_pad hap.1 (pIdx := s.gL) (by omega)
            (fun i hi => (hap.2 i hi).trans (hfsPad i hi))
          rw [hIsLp] at hF hP
          rw [hF, hP]
          exact ⟨by omega, by rw [Array.size_append, Array.size_push]; omega, by omega⟩
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
      have ha0 : cert.a = 0 := by
        have hle := sliceEnv_a_le_one hwf
        have hne : env.c.a ≠ 1 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1)
        omega
      have hNotLp : s.isLp = false := CD.core_lp_guard ha0 j
      simp only [hNotLp, Bool.false_eq_true, ↓reduceIte] at hsFan hsLeaf
      have hStd := sooFanStd_lengths s.svStd s (CD.gbPrev j) (CD.gbNext j)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (CD.gbPrev j) s.gbStd))
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd (CD.gbNext j)))
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g)
      cases hsp : sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (CD.gbPrev j) s.gbStd))
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd (CD.gbNext j)))
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g) with
      | mk fs bs =>
        rw [hsp] at hStd; dsimp only at hStd ⊢
        obtain ⟨hfs, hbs, hfsNe⟩ := hStd
        have hap := applyFanCutPat_pad_tag_iff env.p.ooCutSep 0 fs bs
          (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i))
            (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))
          (fun idx hidx _ => by rw [Nat.zero_add]; exact hfsNe idx (by omega))
        obtain ⟨hF, hP⟩ := list_filter_count_of_pad_iff hap.1
          (fun i hi hPad => hfsNe i hi ((hap.2 i hi).mp hPad))
        rw [hF, hP]
        exact ⟨by omega, by omega, by omega⟩
  · have hSL := CD.step_len_ok j
    have hFL := hFaceLens.step_faces_len j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket _ tipSig _ _ _ fanF fanB fanP =>
      rw [hst] at hSL hFL; dsimp only at hSL hFL ⊢
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set tip := DPState.ofShellSig tipSig
      have htipFan : tipSig.fanBlocks = if tip.isLp then 1 + tip.gL + tip.gR else tip.g := rfl
      have htipLeaf : tipSig.leafCount = if tip.isLp then 1 else 0 := rfl
      have hdssNe : ∀ ekSS, (mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) ekSS).tag ≠ tPAD := by
        intro ekSS; unfold mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)
      unfold a3EarShapeOf
      by_cases ha1 : (env.c.a == 1) = true
      · simp only [ha1, ↓reduceIte]
        have hLp := sooFanLp_lengths tip s1.gbR s2.gbL
        cases hsp : sooFanLp tip s1.gbR s2.gbL with
        | mk fFan rest =>
          rcases rest with ⟨bsL, padOpt, bsR⟩
          rw [hsp] at hLp; dsimp only at hLp
          set f0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS
            ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp tip s2), 1⟩
            ⟨tip.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2), -1⟩
            ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 tip), 1⟩
          set f1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO
            ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp tip false (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR tip.gbL)), -1⟩
            ⟨DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR tip.gbL, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 tip), -1⟩
            ⟨tip.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s1 true (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR tip.gbL)), 1⟩
          set f2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO
            ⟨tip.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s2 false (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp tip.gbR s2.gbL)), -1⟩
            ⟨DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp tip.gbR s2.gbL, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp tip s2), -1⟩
            ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp tip true (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp tip.gbR s2.gbL)), 1⟩
          have h0 : f0.tag ≠ tPAD := by simp only [f0, canonFKey_tag]; decide
          have h1 : f1.tag ≠ tPAD := by simp only [f1, canonFKey_tag]; decide
          have h2 : f2.tag ≠ tPAD := by simp only [f2, canonFKey_tag]; decide
          have hpre_ne : ∀ i (hi : i < (#[f0, f1, f2] : Array FKey).size),
              (#[f0, f1, f2] : Array FKey)[i].tag ≠ tPAD := by
            intro i hi; have hi3 : i < 3 := by simpa using hi
            interval_cases i <;> simpa using ‹_›
          have hdssB : ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2)).tag != tPAD) = true :=
            bne_iff_ne.mpr (hdssNe _)
          have hdssBF : ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2)).tag == tPAD) = false :=
            beq_false_of_ne (hdssNe _)
          cases hIsLp : tip.isLp
          · simp only [hIsLp, Bool.false_eq_true, ↓reduceIte] at hLp htipFan htipLeaf
            obtain ⟨rfl, hbsL, hbsR, hfs, hfsNe, _⟩ := hLp
            dsimp only
            have htotSz : (#[f0, f1, f2] ++ fFan).size = 3 + tip.g := by simp [hfs]
            have htotNe : ∀ i < 3 + tip.g,
                ((#[f0, f1, f2] ++ fFan).getD i default).tag ≠ tPAD := by
              intro i hi
              by_cases h3 : i < 3
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [htotSz]; exact hi),
                  Option.getD_some, Array.getElem_append_left (by simpa using h3)]
                exact hpre_ne i (by simpa using h3)
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [htotSz]; exact hi),
                  Option.getD_some, Array.getElem_append_right (by simp; omega)]
                have hri : i - 3 < fFan.size := by rw [hfs]; omega
                have hf := hfsNe (i - 3) hri
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hri, Option.getD_some] at hf
                exact hf
            have hap := applyFanCutPat_pad_tag_iff 0 3 (#[f0, f1, f2] ++ fFan) bsL
              (cutPatFromKinds false tip.gL (fanB.map fun i => blockCutKind (E.blocks i))
                (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
              (fun idx hidx _ => htotNe (3 + idx) (by omega))
            obtain ⟨hF, hP⟩ := list_filter_count_of_pad_iff (hap.1.trans htotSz)
              (fun i hi hPad => htotNe i hi ((hap.2 i (htotSz.symm ▸ hi)).mp hPad))
            change
              (List.filter (fun fk => fk.tag != tPAD)
                (mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
                  (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2) ::
                  (applyFanCutPat 0 3 (#[f0, f1, f2] ++ fFan) bsL
                    (cutPatFromKinds false tip.gL (fanB.map fun i => blockCutKind (E.blocks i))
                      (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1)).length = _ ∧ _
            simp only [List.filter_cons, hdssB, hdssBF, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            rw [hF, hP]
            exact ⟨by omega, by omega, by omega⟩
          · simp only [hIsLp, ↓reduceIte] at hLp htipFan htipLeaf
            obtain ⟨⟨bPad, rfl, hbPadOO, _⟩, hbsL, hbsR, hfs, hfsPad, _, _⟩ := hLp
            dsimp only
            have htotSz : (#[f0, f1, f2] ++ fFan).size = 3 + (tip.gL + 1 + tip.gR) := by simp [hfs]
            have htotPad : ∀ i < 3 + (tip.gL + 1 + tip.gR),
                ((#[f0, f1, f2] ++ fFan).getD i default).tag = tPAD ↔
                i = 3 + tip.gL := by
              intro i hi
              by_cases h3 : i < 3
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [htotSz]; exact hi),
                  Option.getD_some, Array.getElem_append_left (by simpa using h3)]
                exact ⟨fun ht => (hpre_ne i (by simpa using h3) ht).elim, fun he => by omega⟩
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [htotSz]; exact hi),
                  Option.getD_some, Array.getElem_append_right (by simp; omega)]
                have hri : i - 3 < fFan.size := by rw [hfs]; omega
                have hf := hfsPad (i - 3) hri
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hri, Option.getD_some] at hf
                exact hf.trans ⟨fun h => by omega, fun h => by omega⟩
            have hap := applyFanCutPat_pad_tag_iff 0 3 (#[f0, f1, f2] ++ fFan) ((bsL.push bPad) ++ bsR)
              (cutPatFromKinds true tip.gL (fanB.map fun i => blockCutKind (E.blocks i))
                (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j)))) (by
              intro idx hidx hOO
              rw [Array.size_append, Array.size_push, hbsL, hbsR] at hidx
              intro hPad
              have hEq : 3 + idx = 3 + tip.gL := (htotPad (3 + idx) (by omega)).mp hPad
              have hidxEq : idx = tip.gL := by omega
              subst hidxEq
              have h1' : tip.gL < (bsL.push bPad).size := by rw [Array.size_push, hbsL]; omega
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_append, Array.size_push, hbsL, hbsR]; omega),
                Option.getD_some, Array.getElem_append_left h1'] at hOO
              have hOO' : (bsL.push bPad)[bsL.size].ek.tag = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO := by
                simpa [hbsL] using hOO
              rw [Array.getElem_push_eq] at hOO'
              exact hbPadOO hOO')
            obtain ⟨hF, hP⟩ := list_filter_count_of_unique_pad (hap.1.trans htotSz) (pIdx := 3 + tip.gL) (by omega)
              (fun i hi => (hap.2 i (htotSz.symm ▸ hi)).trans (htotPad i hi))
            change
              (List.filter (fun fk => fk.tag != tPAD)
                (mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
                  (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2) ::
                  (applyFanCutPat 0 3 (#[f0, f1, f2] ++ fFan) ((bsL.push bPad) ++ bsR)
                    (cutPatFromKinds true tip.gL (fanB.map fun i => blockCutKind (E.blocks i))
                      (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1)).length = _ ∧ _
            simp only [List.filter_cons, hdssB, hdssBF, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            rw [hF, hP, Array.size_append, Array.size_push, hbsL, hbsR]
            exact ⟨by omega, by omega, by omega⟩
      · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
        have ha0 : cert.a = 0 := by
          have hle := sliceEnv_a_le_one hwf
          have hne : env.c.a ≠ 1 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1)
          omega
        have hNotLp : tip.isLp = false := hSL.2.2 ha0
        simp only [hNotLp, Bool.false_eq_true, ↓reduceIte] at htipFan htipLeaf
        obtain ⟨hfs, hbs, hfsNe⟩ := buildEar1StdShape_lengths env.p s1 s2 tip.g
        have hap := applyFanCutPat_pad_tag_iff env.p.ooCutSep 3
          (buildEar1StdShape env.p s1 s2 tip.g).fsBase (buildEar1StdShape env.p s1 s2 tip.g).bsBase
          (cutPatFromKinds tip.isLp tip.gL (fanB.map fun i => blockCutKind (E.blocks i))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
          (fun idx hidx _ => hfsNe (3 + idx) (by omega))
        obtain ⟨hF, hP⟩ := list_filter_count_of_pad_iff (hap.1.trans hfs)
          (fun i hi hPad => hfsNe i hi ((hap.2 i (hfs.symm ▸ hi)).mp hPad))
        have hdssB : ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
            (buildEar1StdShape env.p s1 s2 tip.g).ekSS).tag != tPAD) = true :=
          bne_iff_ne.mpr (hdssNe _)
        have hdssBF : ((mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
            (buildEar1StdShape env.p s1 s2 tip.g).ekSS).tag == tPAD) = false :=
          beq_false_of_ne (hdssNe _)
        simp only [List.filter_cons, hdssB, hdssBF, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        rw [hF, hP]
        exact ⟨by omega, by omega, by omega⟩
    | doublePocket orient _ _ gT gM _ _ _ _ _ _ fanF fanB =>
      rw [hst] at hSL hFL; dsimp only at hSL hFL ⊢
      have hbSz := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size env.p
        (DPState.ofShellSig (CD.core_sig j))
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
      have hfSz := buildEar2Shape_fsBase_size env.p
        (DPState.ofShellSig (CD.core_sig j))
        (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
        orient gT gM
      exact ⟨by omega, by omega⟩

/-- **Unconditional Corridor Slot Alignment** (`dds_slots_aligned`,
`a1_slots_aligned`, `step_slots_aligned`) directly from `K4SchemaSlotLengths`
for ANY schema `S` (no `CertifiedK2BoxOracle` needed!). -/
theorem k4SlotAlignments_of_slotLengths
    (D : RadialStrictVoronoiCover 30 radius) {cert : K4SliceCert}
    (E : K4ExcisedComplex D cert.B0) (P : K4DualPriceData D cert)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S CD) :
    (∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
      let stage : Nat :=
        if (CD.ddsChain j).length = 1 then 0
        else if r = 0 then 1
        else if r + 1 = (CD.ddsChain j).length then 3
        else 2
      let ta := P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))
      let tb := P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))
      schemaFaceIdxOf CD P S ((CD.ddsChain j)[r]'hr) = S.ddsSlot (CD.core_sig j) stage ta tb) ∧
    (∀ j : Fin CD.R,
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      let (fIdxs, bIdxs, pIdxs) := S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR
      (CD.coreFanFaces j).map (schemaFaceIdxOf CD P S) = fIdxs ∧
      (CD.coreFanBnds j).map (schemaBndIdxOf CD P S) = bIdxs ∧
      (CD.coreFanPads j).map (schemaPadIdxOf CD P S) = pIdxs) ∧
    (∀ j : Fin CD.R,
      let s1 := CD.core_sig j
      let s2 := CD.core_sig (finRotate CD.R j)
      let tau := P.tauOf (CD.deepRight j)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      match CD.step j with
      | .directSSO fSso =>
          let (fDss, fSsoS) := S.a3Slots s1 s2 tau
          schemaFaceIdxOf CD P S (CD.dssFace j) = fDss ∧
          schemaFaceIdxOf CD P S fSso = fSsoS
      | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB fanP =>
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let (fIdxs, bIdxs, pIdxs) := S.a3EarSlots s1 s2 tau tipSig ck pL pR
          ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map (schemaFaceIdxOf CD P S)) = fIdxs ∧
          fanB.map (schemaBndIdxOf CD P S) = bIdxs ∧
          fanP.map (schemaPadIdxOf CD P S) = pIdxs
      | .doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let (fIdxs, bIdxs) := S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR
          ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map (schemaFaceIdxOf CD P S)) = fIdxs ∧
          fanB.map (schemaBndIdxOf CD P S) = bIdxs) := by
  have hFaceKeysNd : (schemaAllNonDddFaceKeys CD).Nodup :=
    CD.faces_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hCoreFaceLen (j : Fin CD.R) :
      (CD.coreFanFaces j).length = (schemaCoreFaceVals CD S j).length :=
    (hSchemaLen.a1_len j).1.symm
  have hDdsFaceLen (j : Fin CD.R) :
      (CD.ddsChain j).length = (schemaDdsFaceVals CD P S j).length := by
    simp [schemaDdsFaceVals]
  have hStepFaceLen (j : Fin CD.R) :
      (CD.dssFace j :: (CD.step j).nonDssFaces).length = (schemaStepFaceVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO _ => simp [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst]
    | singlePocket _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; simpa [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst] using hs.1.symm
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; simpa [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst] using hs.1.symm
  have hPerStepFaceLen (j : Fin CD.R) :
      (CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces)).length =
      (schemaCoreFaceVals CD S j ++ schemaDdsFaceVals CD P S j ++ schemaStepFaceVals CD P S j).length := by
    simp only [List.length_append, hCoreFaceLen j, hDdsFaceLen j, hStepFaceLen j]
  have hAllFaceLen :
      (schemaAllNonDddFaceKeys CD).length = (schemaAllNonDddFaceVals CD P S).length := by
    simp only [schemaAllNonDddFaceKeys, schemaAllNonDddFaceVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepFaceLen j)
  have hFaceZipEq :
      (schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanFaces j).zip (schemaCoreFaceVals CD S j) ++
        (CD.ddsChain j).zip (schemaDdsFaceVals CD P S j) ++
        (CD.dssFace j :: (CD.step j).nonDssFaces).zip (schemaStepFaceVals CD P S j) := by
    rw [schemaAllNonDddFaceKeys, schemaAllNonDddFaceVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepFaceLen j)]
    refine List.flatMap_congr fun j _ => ?_
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_append_of_len_eq (by simp only [List.length_append, hCoreFaceLen j, hDdsFaceLen j]),
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_append_of_len_eq (hCoreFaceLen j)]
  have hNotDdd_of_mem_all {f : D.Face} (hf : f ∈ schemaAllNonDddFaceKeys CD) :
      f ∉ dddFaces D :=
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (CD.faces_perm.mem_iff.mp hf))).2
  have hBndKeysNd : (schemaAllBndKeys CD).Nodup := by
    change ((List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds).Nodup
    rw [CD.bnds_cyclic]
    refine (List.nodup_finRange cert.B0).map fun t1 t2 hEq => ?_
    have hv := congrArg Fin.val hEq
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
    have h1 := t1.isLt; have h2 := t2.isLt; have hs := CD.bnds_start.isLt
    have hmod (x : Nat) (hx : x < cert.B0) :
        (CD.bnds_start.val + x) % cert.B0 =
          if CD.bnds_start.val + x < cert.B0 then CD.bnds_start.val + x
          else CD.bnds_start.val + x - cert.B0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show CD.bnds_start.val + x - cert.B0 < cert.B0 by omega),
          ← Nat.add_mod_right (CD.bnds_start.val + x - cert.B0) cert.B0,
          show CD.bnds_start.val + x - cert.B0 + cert.B0 = CD.bnds_start.val + x by omega]
    rw [hmod t1.val h1, hmod t2.val h2] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hCoreBndLen (j : Fin CD.R) :
      (CD.coreFanBnds j).length = (schemaCoreBndVals CD S j).length :=
    (hSchemaLen.a1_len j).2.1.symm
  have hStepBndLen (j : Fin CD.R) :
      ((CD.step j).fanBnds).length = (schemaStepBndVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO _ => simp [schemaStepBndVals, K4CorridorStep.fanBnds, hst]
    | singlePocket _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; simpa [schemaStepBndVals, K4CorridorStep.fanBnds, hst] using hs.2.1.symm
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; simpa [schemaStepBndVals, K4CorridorStep.fanBnds, hst] using hs.2.symm
  have hPerStepBndLen (j : Fin CD.R) :
      (CD.coreFanBnds j ++ (CD.step j).fanBnds).length =
      (schemaCoreBndVals CD S j ++ schemaStepBndVals CD P S j).length := by
    simp only [List.length_append, hCoreBndLen j, hStepBndLen j]
  have hAllBndLen :
      (schemaAllBndKeys CD).length = (schemaAllBndVals CD P S).length := by
    simp only [schemaAllBndKeys, schemaAllBndVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepBndLen j)
  have hBndZipEq :
      (schemaAllBndKeys CD).zip (schemaAllBndVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanBnds j).zip (schemaCoreBndVals CD S j) ++
        ((CD.step j).fanBnds).zip (schemaStepBndVals CD P S j) := by
    rw [schemaAllBndKeys, schemaAllBndVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepBndLen j)]
    exact List.flatMap_congr fun j _ => DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_append_of_len_eq (hCoreBndLen j)
  have hPadKeysNd : (schemaAllPadKeys CD).Nodup :=
    CD.pads_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hCorePadLen (j : Fin CD.R) :
      (CD.coreFanPads j).length = (schemaCorePadVals CD S j).length :=
    (hSchemaLen.a1_len j).2.2.symm
  have hStepPadLen (j : Fin CD.R) :
      ((CD.step j).fanPads).length = (schemaStepPadVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO _ => simp [schemaStepPadVals, K4CorridorStep.fanPads, hst]
    | singlePocket _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; simpa [schemaStepPadVals, K4CorridorStep.fanPads, hst] using hs.2.2.symm
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [schemaStepPadVals, K4CorridorStep.fanPads, hst]
  have hPerStepPadLen (j : Fin CD.R) :
      (CD.coreFanPads j ++ (CD.step j).fanPads).length =
      (schemaCorePadVals CD S j ++ schemaStepPadVals CD P S j).length := by
    simp only [List.length_append, hCorePadLen j, hStepPadLen j]
  have hAllPadLen :
      (schemaAllPadKeys CD).length = (schemaAllPadVals CD P S).length := by
    simp only [schemaAllPadKeys, schemaAllPadVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepPadLen j)
  have hPadZipEq :
      (schemaAllPadKeys CD).zip (schemaAllPadVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanPads j).zip (schemaCorePadVals CD S j) ++
        ((CD.step j).fanPads).zip (schemaStepPadVals CD P S j) := by
    rw [schemaAllPadKeys, schemaAllPadVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepPadLen j)]
    exact List.flatMap_congr fun j _ => DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.zip_append_of_len_eq (hCorePadLen j)
  refine ⟨?_, ?_, ?_⟩
  · intro j r hr
    dsimp only
    have hmemDds : (CD.ddsChain j)[r]'hr ∈ CD.ddsChain j := List.getElem_mem hr
    have hnd : (CD.ddsChain j)[r]'hr ∉ dddFaces D := hNotDdd_of_mem_all <|
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_append_left _ (List.mem_append_right _ hmemDds)⟩
    simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
    have hpairMem :
        ((CD.ddsChain j)[r]'hr, (schemaDdsFaceVals CD P S j)[r]'((hDdsFaceLen j) ▸ hr)) ∈
        (schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S) := by
      rw [hFaceZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_append_left _ (List.mem_append_right _
          (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.mem_zip_getElem (CD.ddsChain j) (schemaDdsFaceVals CD P S j) (hDdsFaceLen j) r hr))⟩
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_mem_of_nodup hFaceKeysNd hAllFaceLen hpairMem, Option.getD_some]
    simp [schemaDdsFaceVals]
  · intro j
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · change (CD.coreFanFaces j).map (schemaFaceIdxOf CD P S) = schemaCoreFaceVals CD S j
      have hMapEq :
          (CD.coreFanFaces j).map (schemaFaceIdxOf CD P S) =
          (CD.coreFanFaces j).map
            (fun k => (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip k ((schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S))).getD 0) := by
        refine List.map_congr_left fun f hf => ?_
        have hnd : f ∉ dddFaces D := hNotDdd_of_mem_all <|
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_append_left _ (List.mem_append_left _ hf)⟩
        simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
      rw [hMapEq]
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hFaceKeysNd hAllFaceLen (hCoreFaceLen j) fun p hp => ?_
      rw [hFaceZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_left _ (List.mem_append_left _ hp)⟩
    · change (CD.coreFanBnds j).map (schemaBndIdxOf CD P S) = schemaCoreBndVals CD S j
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hBndKeysNd hAllBndLen (hCoreBndLen j) fun p hp => ?_
      rw [hBndZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_left _ hp⟩
    · change (CD.coreFanPads j).map (schemaPadIdxOf CD P S) = schemaCorePadVals CD S j
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hPadKeysNd hAllPadLen (hCorePadLen j) fun p hp => ?_
      rw [hPadZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_left _ hp⟩
  · intro j
    dsimp only
    have hStepFacesEq :
        (CD.dssFace j :: (CD.step j).nonDssFaces).map (schemaFaceIdxOf CD P S) =
          schemaStepFaceVals CD P S j := by
      have hMapEq :
          (CD.dssFace j :: (CD.step j).nonDssFaces).map (schemaFaceIdxOf CD P S) =
          (CD.dssFace j :: (CD.step j).nonDssFaces).map
            (fun k => (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip k ((schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S))).getD 0) := by
        refine List.map_congr_left fun f hf => ?_
        have hnd : f ∉ dddFaces D := hNotDdd_of_mem_all <|
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hf⟩
        simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
      rw [hMapEq]
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hFaceKeysNd hAllFaceLen (hStepFaceLen j) fun p hp => ?_
      rw [hFaceZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
    have hStepBndsEq :
        ((CD.step j).fanBnds).map (schemaBndIdxOf CD P S) = schemaStepBndVals CD P S j := by
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hBndKeysNd hAllBndLen (hStepBndLen j) fun p hp => ?_
      rw [hBndZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
    have hStepPadsEq :
        ((CD.step j).fanPads).map (schemaPadIdxOf CD P S) = schemaStepPadVals CD P S j := by
      refine DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.lookupZip_sublist_map_eq hPadKeysNd hAllPadLen (hStepPadLen j) fun p hp => ?_
      rw [hPadZipEq]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
    cases hst : CD.step j with
    | directSSO fSso =>
      rw [hst] at hStepFacesEq
      simp only [K4CorridorStep.nonDssFaces, schemaStepFaceVals, hst,
        List.map_cons, List.map_nil, List.cons.injEq, and_true] at hStepFacesEq
      exact hStepFacesEq
    | singlePocket _ _ _ _ _ _ _ _ =>
      rw [hst] at hStepFacesEq hStepBndsEq hStepPadsEq
      simp only [K4CorridorStep.nonDssFaces, K4CorridorStep.fanBnds, K4CorridorStep.fanPads,
        schemaStepFaceVals, schemaStepBndVals, schemaStepPadVals, hst] at hStepFacesEq hStepBndsEq hStepPadsEq
      exact ⟨hStepFacesEq, hStepBndsEq, hStepPadsEq⟩
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hst] at hStepFacesEq hStepBndsEq
      simp only [K4CorridorStep.nonDssFaces, K4CorridorStep.fanBnds,
        schemaStepFaceVals, schemaStepBndVals, hst] at hStepFacesEq hStepBndsEq
      exact ⟨hStepFacesEq, hStepBndsEq⟩

/-! ### 3B. Unconditional Cut-Pair & Cut-Pattern Membership -/

private theorem excised_B0_ge_three {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : 3 ≤ B0 := by
  have h7 := seven_le_boundary D
  have hcov := congrArg Finset.card E.bnd_cover
  have hle1 : (Finset.univ.biUnion fun i : Fin B0 => (E.blocks i).excisedBndEdges).card ≤
      ∑ i : Fin B0, ((E.blocks i).excisedBndEdges).card := Finset.card_biUnion_le
  have hle2 : (∑ i : Fin B0, ((E.blocks i).excisedBndEdges).card) ≤ ∑ _i : Fin B0, 3 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [block_excisedBndEdges_card]
    exact (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.block_stepLen_bounds (E.blocks i)).2
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hcov hle2
  omega

private theorem cutBit_eq_true_iff {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (i : Fin B0) :
    E.cutBit i = true ↔
      isSingleEarBlock (E.blocks i) = true ∨ isQuadBlock (E.blocks i) = true ∨
      isLeafBlock (E.blocks i) = true := by
  unfold K4ExcisedComplex.cutBit K4ExcisionBlock.isCut
  cases E.blocks i <;> simp [isSingleEarBlock, isQuadBlock, isLeafBlock]

private theorem cutBit_count_eq {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) :
    (Finset.univ.filter fun i : Fin cert.B0 => E.cutBit i = true).card =
      cert.e1 + cert.e2 + cert.a := by
  let S1 := Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true
  let S2 := Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true
  let SL := Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true
  have hun : (Finset.univ.filter fun i : Fin cert.B0 => E.cutBit i = true) = (S1 ∪ S2) ∪ SL := by
    ext i; simp only [S1, S2, SL, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      cutBit_eq_true_iff]
    tauto
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    cases h : E.blocks i <;> simp [isSingleEarBlock, isQuadBlock, h] at a1 a2
  have hd12L : Disjoint (S1 ∪ S2) SL := by
    rw [Finset.disjoint_left]; intro i h12 hL
    have aL := (Finset.mem_filter.mp hL).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have a1 := (Finset.mem_filter.mp h1).2
      cases h : E.blocks i <;> simp [isSingleEarBlock, isLeafBlock, h] at a1 aL
    · have a2 := (Finset.mem_filter.mp h2).2
      cases h : E.blocks i <;> simp [isQuadBlock, isLeafBlock, h] at a2 aL
  rw [hun, Finset.card_union_of_disjoint hd12L, Finset.card_union_of_disjoint hd12,
    CD.ear1_blocks_count, CD.quad2_blocks_count, CD.leaf_blocks_count]

/-- **Unconditional Cut-Pair Round-Trip** for `env.c.pairs`:
for every `pos: Fin cert.B0`, `cutPairToPair (cutPairAt E pos)` is present in
`env.c.pairs`, so `pairToCutPair (env.c.pairs.getD (pairIdxOf ...) (0, 0)) = cutPairAt E pos`. -/
theorem pairToCutPair_getD_pairIdxOf_of_excised
    {eval : K2EvaluatorSpec} {env : SliceEnv} (hwf : SliceEnvWF eval env)
    {D : RadialStrictVoronoiCover 30 radius} {pi1 : Array Int} {entries : List Fc6PortEntry}
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (pos : Fin (materializeK4SliceCert env pi1 entries).B0) :
    pairToCutPair (env.c.pairs.getD
      (pairIdxOf env.c.pairs (cutPairToPair (cutPairAt E pos))) (0, 0)) = cutPairAt E pos := by
  have haux : ∀ (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat),
      (∃ j, i ≤ j ∧ j < pairs.size ∧ pairs[j]? = some p) →
      pairs.getD (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOfAux pairs p i) (0, 0) = p := by
    intro pairs p i
    refine Nat.strongRecOn (motive := fun k => ∀ i', pairs.size - i' = k →
      (∃ j, i' ≤ j ∧ j < pairs.size ∧ pairs[j]? = some p) →
      pairs.getD (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOfAux pairs p i') (0, 0) = p) (pairs.size - i) ?_ i rfl
    intro k ih i' hk ⟨j, hij, hj, hjp⟩
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOfAux
    have hiLt : i' < pairs.size := by omega
    simp only [hiLt, ↓reduceDIte]
    by_cases heq : (pairs[i'] == p) = true
    · rw [ite_eq_left heq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiLt,
        Option.getD_some]
      exact beq_iff_eq.mp heq
    · rw [ite_eq_right heq]
      have hne : i' ≠ j := fun h => by
        subst h; rw [Array.getElem?_eq_getElem hiLt, Option.some.injEq] at hjp
        simp [hjp] at heq
      exact ih (pairs.size - (i' + 1)) (by omega) (i' + 1) rfl ⟨j, by omega, hj, hjp⟩
  have hmem : cutPairToPair (cutPairAt E pos) ∈ env.c.pairs.toList := by
    rw [hwf.pairs_eq]
    have hcnt := cutBit_count_eq CD
    have hB0_3 := excised_B0_ge_three E
    have hprev_ne : (finRotate (materializeK4SliceCert env pi1 entries).B0).symm pos ≠ pos := by
      intro h
      have h1 : pos = finRotate _ pos := by
        have h2 := congrArg (finRotate _) h
        rwa [Equiv.apply_symm_apply] at h2
      have hv := congrArg Fin.val h1
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      by_cases hlt : pos.val + 1 < (materializeK4SliceCert env pi1 entries).B0
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : pos.val + 1 = (materializeK4SliceCert env pi1 entries).B0 := by omega
        rw [heq, Nat.mod_self] at hv; omega
    unfold getPairs cutPairAt cutPairToPair
    by_cases hz : (env.c.e1 == 0 && env.c.e2 == 0) = true
    · simp only [hz, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      by_cases ha1 : (env.c.a == 1) = true
      · simp only [ha1, ↓reduceIte]
        have ha1' : env.c.a = 1 := beq_iff_eq.mp ha1
        have h1 : (Finset.univ.filter fun i : Fin (materializeK4SliceCert env pi1 entries).B0 =>
            E.cutBit i = true).card = 1 := by
          change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt; omega
        cases hL : E.cutBit ((finRotate _).symm pos) <;> cases hR : E.cutBit pos
        · simp
        · simp
        · simp
        · exfalso
          have hsub : ({(finRotate _).symm pos, pos} : Finset _) ⊆
              Finset.univ.filter (fun i => E.cutBit i = true) := by
            intro z hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hz' with rfl | rfl; exact hL; exact hR
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hprev_ne, h1] at hc; omega
      · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
        have ha0 : env.c.a = 0 := by
          have hle := sliceEnv_a_le_one hwf
          have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); omega
        have h0 : (Finset.univ.filter fun i : Fin (materializeK4SliceCert env pi1 entries).B0 =>
            E.cutBit i = true).card = 0 := by
          change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt; omega
        have hF (i : Fin (materializeK4SliceCert env pi1 entries).B0) : E.cutBit i = false := by
          cases hb : E.cutBit i with
          | false => rfl
          | true =>
            have hm : i ∈ Finset.univ.filter (fun x => E.cutBit x = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
            rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty i hm).elim
        simp [hF]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (env.c.e1 + env.c.e2 == 1) = true
      · simp only [h1, ↓reduceIte]
        by_cases ha1 : (env.c.a == 1) = true
        · simp only [ha1, ↓reduceIte]
          cases E.cutBit ((finRotate _).symm pos) <;> cases E.cutBit pos <;> simp
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
          have ha0 : env.c.a = 0 := by
            have hle := sliceEnv_a_le_one hwf
            have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); omega
          have he12 : env.c.e1 + env.c.e2 = 1 := beq_iff_eq.mp h1
          have hcnt1 : (Finset.univ.filter fun i : Fin (materializeK4SliceCert env pi1 entries).B0 =>
              E.cutBit i = true).card = 1 := by
            change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt; omega
          cases hL : E.cutBit ((finRotate _).symm pos) <;> cases hR : E.cutBit pos
          · simp
          · simp
          · simp
          · exfalso
            have hsub : ({(finRotate _).symm pos, pos} : Finset _) ⊆
                Finset.univ.filter (fun i => E.cutBit i = true) := by
              intro z hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hz' with rfl | rfl; exact hL; exact hR
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hprev_ne, hcnt1] at hc; omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases E.cutBit ((finRotate _).symm pos) <;> cases E.cutBit pos <;> simp
  obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hmem
  have hj' : j < env.c.pairs.size := by simpa using hj
  have hget : env.c.pairs.getD (pairIdxOf env.c.pairs (cutPairToPair (cutPairAt E pos))) (0, 0) =
      cutPairToPair (cutPairAt E pos) :=
    haux env.c.pairs (cutPairToPair (cutPairAt E pos)) 0
      ⟨j, Nat.zero_le j, hj', by rw [Array.getElem?_eq_getElem hj']; exact congrArg some hjp⟩
  rw [hget]
  unfold pairToCutPair cutPairToPair
  rcases cutPairAt E pos with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-! ### 3C. Finite-Domain `AutoParams` Membership & Full `K4OnlineCorridorDomain` -/

/-- Canonical online `VKey` assigned to a deep site `v` (`tD` for `d = 1` or
boundary deep sites `0 < deepBranchCount D v`; capped `tDi` for interior deep sites). -/
noncomputable def onlineDeepVKeyOf (D : RadialStrictVoronoiCover 30 radius) (p : AutoParams) (d : Nat)
    (v : Fin D.m) : VKey :=
  let t := deepDssCount D v
  let b := deepBranchCount D v
  let r := deepDddCount D v
  if d = 1 ∨ 0 < b then
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (t + 2 * b + r) p.degCap)
  else
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau p.degCap (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi r)

/-- Canonical `tauOf` index lookup into `env.tauAll` for deep sites. -/
noncomputable def onlineDeepTauOf (D : RadialStrictVoronoiCover 30 radius) (env : SliceEnv)
    (v : Fin D.m) : Nat :=
  env.tauAll.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v)

theorem onlineDeepTauOf_spec {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) (D : RadialStrictVoronoiCover 30 radius)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (v : Fin D.m) (hMem : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) :
    let cert := materializeK4SliceCert env pi1 entries
    onlineDeepTauOf D env v < cert.pTau.size ∧
    onlineDeepTauOf D env v < cert.X.size ∧
    onlineDeepTauOf D env v < cert.Y.size ∧
    onlineDeepTauOf D env v < cert.Z.size ∧
    env.tauAll.getD (onlineDeepTauOf D env v) default = onlineDeepVKeyOf D env.p env.c.d v := by
  have hlt : onlineDeepTauOf D env v < env.tauAll.toList.length :=
    List.idxOf_lt_length_iff.mpr hMem
  have hltSz : onlineDeepTauOf D env v < env.tauAll.size := by simpa using hlt
  have hget : env.tauAll.getD (onlineDeepTauOf D env v) default =
      onlineDeepVKeyOf D env.p env.c.d v := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltSz, Option.getD_some,
      ← Array.getElem_toList]
    exact List.getElem_idxOf hlt
  refine ⟨by change onlineDeepTauOf D env v < env.certPTau.size; rw [hwf.pTau_sz]; exact hltSz,
    by change onlineDeepTauOf D env v < env.certX.size; rw [hwf.x_sz]; exact hltSz,
    by change onlineDeepTauOf D env v < env.certY.size; rw [hwf.y_sz]; exact hltSz,
    by change onlineDeepTauOf D env v < env.certZ.size; rw [hwf.z_sz]; exact hltSz,
    hget⟩

private theorem initSliceEnv_d_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.p.d = sl.d ∧ env.c.d = sl.d := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have hprD : pr.p.d = sl.d ∧ pr.c.d = sl.d := by
        unfold initSlicePrep at hpr
        by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
        · simp only [h1, ↓reduceIte] at hpr; cases hpr
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
          by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
          · simp only [h2, ↓reduceIte] at hpr; cases hpr
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
            cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
            | none => simp [hk] at hpr
            | some knd =>
              cases hd : bun.donors[sl.pid]? with
              | none => simp [hk, hd] at hpr
              | some ds =>
                simp only [hk, hd] at hpr
                cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                | none => simp [hdm] at hpr
                | some dm =>
                  simp only [hdm] at hpr
                  split_ifs at hpr <;> cases hpr <;> exact ⟨rfl, rfl⟩
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize hPsi : (List.range svKeys.size).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
              (fun t => do
                let v ← tb.tauAllIdx.getOpt t
                if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
              (fun f => do
                let v ← tb.faceIdxMap.getOpt f
                if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
              psiSigs svKeys) = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit; subst hinit; exact hprD

theorem onlineDeepTauOf_in_tauBnd {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hwf : SliceEnvWF eval env)
    (D : RadialStrictVoronoiCover 30 radius)
    (hdGt : 1 < env.c.d) (v : Fin D.m)
    (hBnd : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauBnd.toList) :
    onlineDeepTauOf D env v < env.c.nT ∧
    env.tauBnd.getD (onlineDeepTauOf D env v) default =
      env.tauAll.getD (onlineDeepTauOf D env v) default := by
  have hEx := initSliceEnv_extra_fields hinit
  obtain ⟨hpd, hcd⟩ := initSliceEnv_d_eq hinit
  have hNotPrune : env.isD1Prune = false := by
    rw [hEx.2.2.2.1]; simp [beq_false_of_ne (show sl.d ≠ 1 by omega)]
  have hTauAllEq : env.tauAll.toList = env.tauBnd.toList ++ env.tauInt.toList := by
    have hEq := hEx.2.2.2.2.2.2.2.1
    have hnd1 : (env.p.d == 1 && env.p.pruneD1) = false := by
      simp [beq_false_of_ne (show env.p.d ≠ 1 by omega)]
    rw [hEq, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf, ite_eq_right (by simp [hnd1]),
      ← hEx.2.2.2.2.1, ← hEx.2.2.2.2.2.1, Array.toList_append]
  have hIdxEq : (env.tauBnd.toList ++ env.tauInt.toList).idxOf (onlineDeepVKeyOf D env.p env.c.d v) =
      env.tauBnd.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v) :=
    List.idxOf_append_of_mem hBnd
  have hltB : env.tauBnd.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v) < env.tauBnd.size := by
    simpa using List.idxOf_lt_length_iff.mpr hBnd
  have hTauEq : onlineDeepTauOf D env v =
      env.tauBnd.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v) := by
    unfold onlineDeepTauOf; rw [hTauAllEq, hIdxEq]
  have hnTEq : env.c.nT = env.tauBnd.size := hwf.nT_eq_not_prune hNotPrune
  refine ⟨by omega, ?_⟩
  have hltA : onlineDeepTauOf D env v < env.tauAll.size := by
    have hSz : env.tauAll.size = env.tauBnd.size + env.tauInt.size := by
      have := congrArg List.length hTauAllEq; simpa using this
    omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltA, Option.getD_some]
  have h1 : env.tauBnd[onlineDeepTauOf D env v]'(by omega) =
      onlineDeepVKeyOf D env.p env.c.d v := by
    rw [← Array.getElem_toList]
    have hlt' : env.tauBnd.toList.idxOf (onlineDeepVKeyOf D env.p env.c.d v) < env.tauBnd.toList.length :=
      List.idxOf_lt_length_iff.mpr hBnd
    simpa only [hTauEq] using List.getElem_idxOf hlt'
  have h2 : env.tauAll[onlineDeepTauOf D env v]'hltA =
      onlineDeepVKeyOf D env.p env.c.d v := by
    rw [← Array.getElem_toList]
    have hm : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
      rw [hTauAllEq]; exact List.mem_append_left _ hBnd
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)
  rw [h1, h2]

theorem isActiveTau_of_mem_tauAll {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {t : VKey} (hMem : t ∈ env.tauAll.toList) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau env.p env.activeTaus t = true := by
  have hEx := initSliceEnv_extra_fields hinit
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau
  by_cases h1 : (env.p.d == 1 && env.p.pruneD1) = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hEq : env.tauAll = env.activeTaus := by
      rw [hEx.2.2.2.2.2.2.2.1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf, ite_eq_left h1, ← hEx.2.2.2.2.2.2.1]
    rw [hEq] at hMem
    rw [Array.any_eq_true]
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
    exact ⟨i, hi, by simp⟩
  · simp only [Bool.eq_false_iff.mpr h1, Bool.not_false, ↓reduceIte]

private theorem mem_array_foldl_push_monotone {α β : Type} (l : List α)
    (f : Array β → α → Array β) (acc : Array β) (x : β)
    (hMono : ∀ (a : Array β) (y : α), x ∈ a.toList → x ∈ (f a y).toList)
    (hx : x ∈ acc.toList) :
    x ∈ (l.foldl f acc).toList := by
  induction l generalizing acc with
  | nil => exact hx
  | cons a rest ih => exact ih (f acc a) (hMono acc a hx)

private theorem mem_array_foldl_push_of_step {α β : Type} (l : List α)
    (f : Array β → α → Array β) (acc : Array β) (x : β) (a0 : α)
    (ha0 : a0 ∈ l)
    (hMono : ∀ (a : Array β) (y : α), x ∈ a.toList → x ∈ (f a y).toList)
    (hStep : ∀ (a : Array β), x ∈ (f a a0).toList) :
    x ∈ (l.foldl f acc).toList := by
  induction l generalizing acc with
  | nil => cases ha0
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha0 with rfl | hrest
    · exact mem_array_foldl_push_monotone rest f (f acc a0) x hMono (hStep acc)
    · exact ih (f acc a) hrest

theorem mem_buildSigmas (p : AutoParams) (s : DPState)
    (hxb : s.xb ≤ 2)
    (hxbA1 : p.a = 1 → p.d = 2 → s.xb ≤ 1)
    (hNorm : s.isLp = false → s.g ≤ p.gMax ∧ s.gL = 0 ∧ s.gR = 0)
    (hLp : s.isLp = true → p.a ≠ 0 ∧ s.g = 0 ∧ s.gL + s.gR ≤ p.gLpMax) :
    s ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas p).toList := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas
  set xbs : Array Nat := if p.a == 1 && p.d == 2 then #[0, 1] else #[0, 1, 2]
  have hxbMem : s.xb ∈ xbs.toList := by
    dsimp only [xbs]
    by_cases h12 : (p.a == 1 && p.d == 2) = true
    · simp only [h12, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h12
      have := hxbA1 h12.1 h12.2
      interval_cases s.xb <;> simp
    · simp only [h12, Bool.false_eq_true, ↓reduceIte]
      interval_cases s.xb <;> simp
  have hPushMono : ∀ (x : DPState) (arr : Array DPState) (y : DPState),
      x ∈ arr.toList → x ∈ (arr.push y).toList := by
    intro x arr y hx; rw [Array.toList_push]; exact List.mem_append_left _ hx
  have hInnerNormMono : ∀ (x : DPState) (xb : Nat) (arr : Array DPState),
      x ∈ arr.toList →
      x ∈ ((List.range (p.gMax + 1)).foldl (init := arr) fun a g => a.push ⟨false, xb, g, 0, 0⟩).toList := by
    intro x xb arr hx
    exact mem_array_foldl_push_monotone _ _ arr x (fun a g h => hPushMono x a _ h) hx
  have hInnerLpRMono : ∀ (x : DPState) (xb gL : Nat) (arr : Array DPState),
      x ∈ arr.toList →
      x ∈ ((List.range (p.gLpMax + 1 - gL)).foldl (init := arr) fun a gR => a.push ⟨true, xb, 0, gL, gR⟩).toList := by
    intro x xb gL arr hx
    exact mem_array_foldl_push_monotone _ _ arr x (fun a gR h => hPushMono x a _ h) hx
  have hInnerLpLMono : ∀ (x : DPState) (xb : Nat) (arr : Array DPState),
      x ∈ arr.toList →
      x ∈ ((List.range (p.gLpMax + 1)).foldl (init := arr) fun acc2 gL =>
        (List.range (p.gLpMax + 1 - gL)).foldl (init := acc2) fun acc3 gR =>
          acc3.push ⟨true, xb, 0, gL, gR⟩).toList := by
    intro x xb arr hx
    exact mem_array_foldl_push_monotone _ _ arr x (fun a gL h => hInnerLpRMono x xb gL a h) hx
  cases hisLp : s.isLp
  · obtain ⟨hg, hgL, hgR⟩ := hNorm hisLp
    have hsEq : s = ⟨false, s.xb, s.g, 0, 0⟩ := by
      cases s; dsimp only at hisLp hgL hgR; subst hisLp; subst hgL; subst hgR; rfl
    have hn0 : s ∈ (xbs.foldl (init := #[]) fun acc1 xb =>
        (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
          acc2.push ⟨false, xb, g, 0, 0⟩).toList := by
      rw [← Array.foldl_toList]
      refine mem_array_foldl_push_of_step xbs.toList _ #[] s s.xb hxbMem
        (fun a xb h => hInnerNormMono s xb a h) (fun a => ?_)
      refine mem_array_foldl_push_of_step (List.range (p.gMax + 1)) _ a s s.g
        (List.mem_range.mpr (by omega)) (fun a' _ h => hPushMono s a' _ h) (fun a' => ?_)
      rw [Array.toList_push, ← hsEq]; simp
    by_cases ha0 : (p.a == 0) = true
    · simp only [ha0, ↓reduceIte]; exact hn0
    · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      exact mem_array_foldl_push_monotone xbs.toList _ _ s
        (fun a xb h => hInnerLpLMono s xb a h) hn0
  · obtain ⟨haNe, hg0, hgLR⟩ := hLp hisLp
    have ha0 : (p.a == 0) = false := beq_false_of_ne haNe
    simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    have hsEq : s = ⟨true, s.xb, 0, s.gL, s.gR⟩ := by
      cases s; dsimp only at hisLp hg0; subst hisLp; subst hg0; rfl
    rw [← Array.foldl_toList]
    refine mem_array_foldl_push_of_step xbs.toList _ _ s s.xb hxbMem
      (fun a xb h => hInnerLpLMono s xb a h) (fun a => ?_)
    refine mem_array_foldl_push_of_step (List.range (p.gLpMax + 1)) _ a s s.gL
      (List.mem_range.mpr (by omega)) (fun a' gL h => hInnerLpRMono s s.xb gL a' h) (fun a' => ?_)
    refine mem_array_foldl_push_of_step (List.range (p.gLpMax + 1 - s.gL)) _ a' s s.gR
      (List.mem_range.mpr (by omega)) (fun a'' _ h => hPushMono s a'' _ h) (fun a'' => ?_)
    rw [Array.toList_push, ← hsEq]; simp

theorem corridorPb_mem_pbList (env : SliceEnv) (pb : Bool)
    (hpb : env.c.useN3 = false → pb = false) :
    pb ∈ env.pbList := by
  unfold SliceEnv.pbList
  by_cases h : env.c.useN3 = true
  · simp only [h, ↓reduceIte]; cases pb <;> simp
  · have hf : env.c.useN3 = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
    exact hpb hf

private theorem expandNormPatsAux_mono (g e1 e2 : Nat) (singleMode pureLeaf : Bool) :
    ∀ (rem idx c1 c2 : Nat), rem = g - idx →
    ∀ (chosen : Array Nat) (acc : Array CutPat) (pat : CutPat),
      pat ∈ acc.toList →
      pat ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf idx c1 c2 chosen acc).toList := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro idx c1 c2 hrem chosen acc pat hpat
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux
    by_cases hlt : idx < g
    · simp only [hlt, ↓reduceIte]
      set acc0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) c1 c2 (chosen.push 0) acc
      have h0 : pat ∈ acc0.toList :=
        ih (g - (idx + 1)) (by omega) (idx + 1) c1 c2 rfl (chosen.push 0) acc pat hpat
      set acc1 := if (!pureLeaf && decide (c1 < e1)) = true then
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
          else acc0
      have h1 : pat ∈ acc1.toList := by
        dsimp only [acc1]; split_ifs
        · exact ih (g - (idx + 1)) (by omega) (idx + 1) (c1 + 1) c2 rfl (chosen.push 1) acc0 pat h0
        · exact h0
      split_ifs
      · exact ih (g - (idx + 1)) (by omega) (idx + 1) c1 (c2 + 1) rfl (chosen.push 2) acc1 pat h1
      · exact h1
    · simp only [hlt, ↓reduceIte]
      rw [← Array.foldl_toList]
      refine mem_array_foldl_push_monotone _ _ acc pat (fun a bp ha => ?_) hpat
      split_ifs
      · exact ha
      · rw [← Array.foldl_toList]
        refine mem_array_foldl_push_monotone _ _ a pat (fun a2 bn ha2 => ?_) ha
        split_ifs
        · exact ha2
        · exact ha2
        · rw [Array.toList_push]; exact List.mem_append_left _ ha2

private theorem expandNormPatsAux_mem (g e1 e2 : Nat) (singleMode pureLeaf : Bool)
    (target : Array Nat) (hLen : target.size = g)
    (hRange : ∀ i < g, target.getD i 0 ≤ 2)
    (hPure : pureLeaf = true → ∀ i < g, target.getD i 0 = 0)
    (hC1 : (target.toList.filter (· == 1)).length ≤ e1)
    (hC2 : (target.toList.filter (· == 2)).length ≤ e2)
    (bp bn : Nat) (hbp : bp ≤ 1) (hbn : bn ≤ 1)
    (hSingle : singleMode = true →
      let cTot := (target.toList.filter (· == 1)).length + (target.toList.filter (· == 2)).length
      let bits := target.map fun k => if k > 0 then 1 else 0
      ¬(bp = 1 ∧ 1 ≤ cTot) ∧
      ¬(bn = 1 ∧ (bp = 1 ∨ 1 ≤ cTot)) ∧
      ¬((bp = 1 ∧ bits.getD 0 0 = 1) ∨ (bits.getD (g - 1) 0 = 1 ∧ bn = 1))) :
    let bits := target.map fun k => if k > 0 then 1 else 0
    let c1 := (target.toList.filter (· == 1)).length
    let c2 := (target.toList.filter (· == 2)).length
    (⟨(bp, bits.getD 0 0), (bits.getD (g - 1) 0, bn), c1, c2,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs bits target bp bn⟩ : CutPat) ∈
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf 0 0 0 #[] #[]).toList := by
  let bits := target.map fun k => if k > 0 then 1 else 0
  let c1T := (target.toList.filter (· == 1)).length
  let c2T := (target.toList.filter (· == 2)).length
  let pat : CutPat := ⟨(bp, bits.getD 0 0), (bits.getD (g - 1) 0, bn), c1T, c2T,
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs bits target bp bn⟩
  have hgo : ∀ (rem idx : Nat), rem = g - idx → idx ≤ g →
      ∀ (chosen : Array Nat) (acc : Array CutPat),
        chosen.size = idx →
        (∀ i < idx, chosen.getD i 0 = target.getD i 0) →
        pat ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf idx
          (chosen.toList.filter (· == 1)).length
          (chosen.toList.filter (· == 2)).length chosen acc).toList := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro idx hrem hle chosen acc hsz hpref
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux
      by_cases hlt : idx < g
      · simp only [hlt, ↓reduceIte]
        have hcount_le : ∀ v : Nat,
            ((chosen.push (target.getD idx 0)).toList.filter (· == v)).length ≤
            (target.toList.filter (· == v)).length := by
          intro v
          have hsub : (chosen.push (target.getD idx 0)).toList = target.toList.take (idx + 1) := by
            apply List.ext_getElem
            · simp [hsz, hLen]; omega
            · intro i hi1 hi2
              rw [Array.getElem_toList, List.getElem_take]
              have hi_le : i < idx + 1 := by simp [hsz] at hi1; omega
              by_cases hi_lt : i < idx
              · rw [Array.getElem_push_lt (by omega)]
                have hp := hpref i hi_lt
                simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < chosen.size),
                  Array.getElem?_eq_getElem (by omega : i < target.size), Option.getD_some] at hp
                exact hp
              · have hiEq : i = idx := by omega
                have h1 : (chosen.push (target.getD idx 0))[i]'(by simp [hsz]; omega) =
                    (chosen.push (target.getD idx 0))[chosen.size]'(by simp) := by congr 1; omega
                rw [h1, Array.getElem_push_eq, Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_getElem (by omega : idx < target.size), Option.getD_some,
                  ← Array.getElem_toList]
                congr 1; exact hiEq.symm
          rw [hsub]
          have hApp : target.toList = target.toList.take (idx + 1) ++ target.toList.drop (idx + 1) :=
            (List.take_append_drop (idx + 1) target.toList).symm
          conv_rhs => rw [hApp, List.filter_append, List.length_append]
          omega
        have hprefNext : ∀ i < idx + 1, (chosen.push (target.getD idx 0)).getD i 0 = target.getD i 0 := by
          intro i hi
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hsz]; omega), Option.getD_some]
          by_cases hi_lt : i < idx
          · rw [Array.getElem_push_lt (by omega)]
            have hp := hpref i hi_lt
            simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < chosen.size)] using hp
          · have hiEq : i = idx := by omega
            have : (chosen.push (target.getD idx 0))[i]'(by simp [hsz]; omega) =
                (chosen.push (target.getD idx 0))[chosen.size]'(by simp) := by congr 1; omega
            rw [this, Array.getElem_push_eq, hiEq]
        have hPushCnt : ∀ x v : Nat,
            ((chosen.push x).toList.filter (· == v)).length =
            (chosen.toList.filter (· == v)).length + (if x == v then 1 else 0) := by
          intro x v; rw [Array.toList_push, List.filter_append, List.length_append,
            List.filter_cons, List.filter_nil]
          split_ifs <;> simp
        have hti := hRange idx hlt
        set acc0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1)
          (chosen.toList.filter (· == 1)).length (chosen.toList.filter (· == 2)).length
          (chosen.push 0) acc
        set acc1 := if (!pureLeaf && decide ((chosen.toList.filter (· == 1)).length < e1)) = true then
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1)
            ((chosen.toList.filter (· == 1)).length + 1) (chosen.toList.filter (· == 2)).length
            (chosen.push 1) acc0 else acc0
        have hInAcc1_to_fin : pat ∈ acc1.toList →
            pat ∈ (if (!pureLeaf && decide ((chosen.toList.filter (· == 2)).length < e2)) = true then
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1)
                (chosen.toList.filter (· == 1)).length ((chosen.toList.filter (· == 2)).length + 1)
                (chosen.push 2) acc1 else acc1).toList := by
          intro h; split_ifs
          · exact expandNormPatsAux_mono g e1 e2 singleMode pureLeaf (g - (idx + 1)) (idx + 1) _ _ rfl _ acc1 pat h
          · exact h
        have hInAcc0_to_acc1 : pat ∈ acc0.toList → pat ∈ acc1.toList := by
          intro h; dsimp only [acc1]; split_ifs
          · exact expandNormPatsAux_mono g e1 e2 singleMode pureLeaf (g - (idx + 1)) (idx + 1) _ _ rfl _ acc0 pat h
          · exact h
        interval_cases htv : target.getD idx 0
        · apply hInAcc1_to_fin; apply hInAcc0_to_acc1
          have hRec := ih (g - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 0) acc
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt, acc0] using hRec
        · have hNotPure : pureLeaf = false := by
            cases hp : pureLeaf with
            | false => rfl
            | true => have := hPure hp idx hlt; omega
          have hc1Lt : (chosen.toList.filter (· == 1)).length < e1 := by
            have := hcount_le 1; rw [hPushCnt] at this; simp at this; omega
          apply hInAcc1_to_fin
          dsimp only [acc1]
          rw [ite_eq_left (by simp [hNotPure, hc1Lt])]
          have hRec := ih (g - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 1) acc0
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt] using hRec
        · have hNotPure : pureLeaf = false := by
            cases hp : pureLeaf with
            | false => rfl
            | true => have := hPure hp idx hlt; omega
          have hc2Lt : (chosen.toList.filter (· == 2)).length < e2 := by
            have := hcount_le 2; rw [hPushCnt] at this; simp at this; omega
          rw [ite_eq_left (by simp [hNotPure, hc2Lt])]
          have hRec := ih (g - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 2) acc1
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt] using hRec
      · simp only [hlt, ↓reduceIte]
        have hEqIdx : idx = g := by omega
        subst idx
        have hChEq : chosen = target := by
          apply Array.ext (by omega)
          intro i hi1 hi2
          have hp := hpref i (by omega)
          simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
            Array.getElem?_eq_getElem hi2] using hp
        subst chosen
        rw [← Array.foldl_toList]
        refine mem_array_foldl_push_of_step [0, 1] _ acc pat bp
          (by interval_cases bp <;> simp)
          (fun a b1 ha => by
            split_ifs
            · exact ha
            · rw [← Array.foldl_toList]
              refine mem_array_foldl_push_monotone [0, 1] _ a pat (fun a2 b2 ha2 => ?_) ha
              split_ifs <;> try exact ha2
              rw [Array.toList_push]; exact List.mem_append_left _ ha2)
          (fun a => by
            have hg1 : (singleMode && (bp == 1) && decide (1 ≤ c1T + c2T)) = false := by
              cases hs : singleMode with
              | false => simp
              | true =>
                have hS := (hSingle hs).1
                by_cases h1 : bp = 1
                · by_cases h2 : 1 ≤ c1T + c2T
                  · exact (hS ⟨h1, h2⟩).elim
                  · simp [h1, h2]
                · simp [beq_false_of_ne h1]
            rw [ite_eq_right (by simpa [c1T, c2T] using hg1)]
            rw [← Array.foldl_toList]
            refine mem_array_foldl_push_of_step [0, 1] _ a pat bn
              (by interval_cases bn <;> simp)
              (fun a2 b2 ha2 => by
                split_ifs <;> try exact ha2
                rw [Array.toList_push]; exact List.mem_append_left _ ha2)
              (fun a2 => by
                have hg2 : (singleMode && (bn == 1) && ((bp == 1) || decide (1 ≤ c1T + c2T))) = false := by
                  cases hs : singleMode with
                  | false => simp
                  | true =>
                    have hS := (hSingle hs).2.1
                    by_cases h1 : bn = 1
                    · by_cases h2 : bp = 1
                      · exact (hS ⟨h1, Or.inl h2⟩).elim
                      · by_cases h3 : 1 ≤ c1T + c2T
                        · exact (hS ⟨h1, Or.inr h3⟩).elim
                        · simp [h1, beq_false_of_ne h2, h3]
                    · simp [beq_false_of_ne h1]
                have hg3 : (singleMode && (((bp == 1) && (bits.getD 0 0 == 1)) ||
                    ((bits.getD (g - 1) 0 == 1) && (bn == 1)))) = false := by
                  cases hs : singleMode with
                  | false => simp
                  | true =>
                    have hS := (hSingle hs).2.2
                    by_cases h1 : (bp == 1) = true <;> by_cases h2 : (bits.getD 0 0 == 1) = true
                    · exact (hS (Or.inl ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)).elim
                    · by_cases h3 : (bits.getD (g - 1) 0 == 1) = true <;> by_cases h4 : (bn == 1) = true
                      · exact (hS (Or.inr ⟨beq_iff_eq.mp h3, beq_iff_eq.mp h4⟩)).elim
                      · simp only [h1, Bool.eq_false_iff.mpr h2, h3, Bool.eq_false_iff.mpr h4, Bool.and_false, Bool.or_self]
                      · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3, h4, Bool.and_false, Bool.false_and, Bool.or_self]
                      · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3, Bool.eq_false_iff.mpr h4, Bool.and_false, Bool.or_self]
                    · by_cases h3 : (bits.getD (g - 1) 0 == 1) = true <;> by_cases h4 : (bn == 1) = true
                      · exact (hS (Or.inr ⟨beq_iff_eq.mp h3, beq_iff_eq.mp h4⟩)).elim
                      · simp only [Bool.eq_false_iff.mpr h1, h2, h3, Bool.eq_false_iff.mpr h4, Bool.false_and, Bool.and_false, Bool.or_self]
                      · simp only [Bool.eq_false_iff.mpr h1, h2, Bool.eq_false_iff.mpr h3, h4, Bool.false_and, Bool.or_self, Bool.and_false]
                      · simp only [Bool.eq_false_iff.mpr h1, h2, Bool.eq_false_iff.mpr h3, Bool.eq_false_iff.mpr h4, Bool.false_and, Bool.and_false, Bool.or_self]
                    · by_cases h3 : (bits.getD (g - 1) 0 == 1) = true <;> by_cases h4 : (bn == 1) = true
                      · exact (hS (Or.inr ⟨beq_iff_eq.mp h3, beq_iff_eq.mp h4⟩)).elim
                      · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3, Bool.eq_false_iff.mpr h4, Bool.and_false, Bool.or_self]
                      · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3, h4, Bool.false_and, Bool.and_false, Bool.or_self]
                      · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3, Bool.eq_false_iff.mpr h4, Bool.and_false, Bool.or_self]
                rw [ite_eq_right (by simpa [c1T, c2T] using hg2),
                  ite_eq_right (by simpa [bits] using hg3)]
                rw [Array.toList_push]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  exact hgo g 0 rfl (Nat.zero_le g) #[] #[] rfl (fun _ h => by cases h)

private theorem expandLpPatsAux_mono (gL gR e1 e2 : Nat) :
    ∀ (rem idx c1 c2 : Nat), rem = gL + gR - idx →
    ∀ (chosen : Array Nat) (acc : Array CutPat) (pat : CutPat),
      pat ∈ acc.toList →
      pat ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 idx c1 c2 chosen acc).toList := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro idx c1 c2 hrem chosen acc pat hpat
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux
    by_cases hlt : idx < gL + gR
    · simp only [hlt, ↓reduceIte]
      set acc0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 (idx + 1) c1 c2 (chosen.push 0) acc
      have h0 : pat ∈ acc0.toList :=
        ih (gL + gR - (idx + 1)) (by omega) (idx + 1) c1 c2 rfl (chosen.push 0) acc pat hpat
      set acc1 := if c1 < e1 then
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
          else acc0
      have h1 : pat ∈ acc1.toList := by
        dsimp only [acc1]; split_ifs
        · exact ih (gL + gR - (idx + 1)) (by omega) (idx + 1) (c1 + 1) c2 rfl (chosen.push 1) acc0 pat h0
        · exact h0
      split_ifs
      · exact ih (gL + gR - (idx + 1)) (by omega) (idx + 1) c1 (c2 + 1) rfl (chosen.push 2) acc1 pat h1
      · exact h1
    · simp only [hlt, ↓reduceIte]
      rw [← Array.foldl_toList]
      refine mem_array_foldl_push_monotone _ _ acc pat (fun a bp ha => ?_) hpat
      rw [← Array.foldl_toList]
      refine mem_array_foldl_push_monotone _ _ a pat (fun a2 bn ha2 => ?_) ha
      rw [Array.toList_push]; exact List.mem_append_left _ ha2

private theorem expandLpPatsAux_mem (gL gR e1 e2 : Nat)
    (target : Array Nat) (hLen : target.size = gL + gR)
    (hRange : ∀ i < gL + gR, target.getD i 0 ≤ 2)
    (hC1 : (target.toList.filter (· == 1)).length ≤ e1)
    (hC2 : (target.toList.filter (· == 2)).length ≤ e2)
    (bp bn : Nat) (hbp : bp ≤ 1) (hbn : bn ≤ 1)
    (hZero : e1 + e2 = 0 → bp = 0 ∧ bn = 0) :
    let lCh := target.extract 0 gL
    let rCh := target.extract gL (gL + gR)
    let allK := (lCh.push 1) ++ rCh
    let allBitsMid := allK.map fun k => if k > 0 then 1 else 0
    let c1 := (target.toList.filter (· == 1)).length
    let c2 := (target.toList.filter (· == 2)).length
    (⟨(bp, allBitsMid.getD 0 1), (allBitsMid.getD (allBitsMid.size - 1) 1, bn), c1, c2,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs allBitsMid allK bp bn⟩ : CutPat) ∈
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 0 0 0 #[] #[]).toList := by
  let lCh := target.extract 0 gL
  let rCh := target.extract gL (gL + gR)
  let allK := (lCh.push 1) ++ rCh
  let allBitsMid := allK.map fun k => if k > 0 then 1 else 0
  let c1T := (target.toList.filter (· == 1)).length
  let c2T := (target.toList.filter (· == 2)).length
  let pat : CutPat := ⟨(bp, allBitsMid.getD 0 1), (allBitsMid.getD (allBitsMid.size - 1) 1, bn), c1T, c2T,
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs allBitsMid allK bp bn⟩
  have hgo : ∀ (rem idx : Nat), rem = gL + gR - idx → idx ≤ gL + gR →
      ∀ (chosen : Array Nat) (acc : Array CutPat),
        chosen.size = idx →
        (∀ i < idx, chosen.getD i 0 = target.getD i 0) →
        pat ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 idx
          (chosen.toList.filter (· == 1)).length
          (chosen.toList.filter (· == 2)).length chosen acc).toList := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro idx hrem hle chosen acc hsz hpref
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux
      by_cases hlt : idx < gL + gR
      · simp only [hlt, ↓reduceIte]
        have hcount_le : ∀ v : Nat,
            ((chosen.push (target.getD idx 0)).toList.filter (· == v)).length ≤
            (target.toList.filter (· == v)).length := by
          intro v
          have hsub : (chosen.push (target.getD idx 0)).toList = target.toList.take (idx + 1) := by
            apply List.ext_getElem
            · simp [hsz, hLen]; omega
            · intro i hi1 hi2
              rw [Array.getElem_toList, List.getElem_take]
              have hi_le : i < idx + 1 := by simp [hsz] at hi1; omega
              by_cases hi_lt : i < idx
              · rw [Array.getElem_push_lt (by omega)]
                have hp := hpref i hi_lt
                simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < chosen.size),
                  Array.getElem?_eq_getElem (by omega : i < target.size), Option.getD_some] at hp
                exact hp
              · have hiEq : i = idx := by omega
                have h1 : (chosen.push (target.getD idx 0))[i]'(by simp [hsz]; omega) =
                    (chosen.push (target.getD idx 0))[chosen.size]'(by simp) := by congr 1; omega
                rw [h1, Array.getElem_push_eq, Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_getElem (by omega : idx < target.size), Option.getD_some,
                  ← Array.getElem_toList]
                congr 1; exact hiEq.symm
          rw [hsub]
          have hApp : target.toList = target.toList.take (idx + 1) ++ target.toList.drop (idx + 1) :=
            (List.take_append_drop (idx + 1) target.toList).symm
          conv_rhs => rw [hApp, List.filter_append, List.length_append]
          omega
        have hprefNext : ∀ i < idx + 1, (chosen.push (target.getD idx 0)).getD i 0 = target.getD i 0 := by
          intro i hi
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hsz]; omega), Option.getD_some]
          by_cases hi_lt : i < idx
          · rw [Array.getElem_push_lt (by omega)]
            have hp := hpref i hi_lt
            simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < chosen.size)] using hp
          · have hiEq : i = idx := by omega
            have : (chosen.push (target.getD idx 0))[i]'(by simp [hsz]; omega) =
                (chosen.push (target.getD idx 0))[chosen.size]'(by simp) := by congr 1; omega
            rw [this, Array.getElem_push_eq, hiEq]
        have hPushCnt : ∀ x v : Nat,
            ((chosen.push x).toList.filter (· == v)).length =
            (chosen.toList.filter (· == v)).length + (if x == v then 1 else 0) := by
          intro x v; rw [Array.toList_push, List.filter_append, List.length_append,
            List.filter_cons, List.filter_nil]
          split_ifs <;> simp
        have hti := hRange idx hlt
        set acc0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 (idx + 1)
          (chosen.toList.filter (· == 1)).length (chosen.toList.filter (· == 2)).length
          (chosen.push 0) acc
        set acc1 := if (chosen.toList.filter (· == 1)).length < e1 then
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 (idx + 1)
            ((chosen.toList.filter (· == 1)).length + 1) (chosen.toList.filter (· == 2)).length
            (chosen.push 1) acc0 else acc0
        have hInAcc1_to_fin : pat ∈ acc1.toList →
            pat ∈ (if (chosen.toList.filter (· == 2)).length < e2 then
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 (idx + 1)
                (chosen.toList.filter (· == 1)).length ((chosen.toList.filter (· == 2)).length + 1)
                (chosen.push 2) acc1 else acc1).toList := by
          intro h; split_ifs
          · exact expandLpPatsAux_mono gL gR e1 e2 (gL + gR - (idx + 1)) (idx + 1) _ _ rfl _ acc1 pat h
          · exact h
        have hInAcc0_to_acc1 : pat ∈ acc0.toList → pat ∈ acc1.toList := by
          intro h; dsimp only [acc1]; split_ifs
          · exact expandLpPatsAux_mono gL gR e1 e2 (gL + gR - (idx + 1)) (idx + 1) _ _ rfl _ acc0 pat h
          · exact h
        interval_cases htv : target.getD idx 0
        · apply hInAcc1_to_fin; apply hInAcc0_to_acc1
          have hRec := ih (gL + gR - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 0) acc
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt, acc0] using hRec
        · have hc1Lt : (chosen.toList.filter (· == 1)).length < e1 := by
            have := hcount_le 1; rw [hPushCnt] at this; simp at this; omega
          apply hInAcc1_to_fin
          dsimp only [acc1]
          rw [ite_eq_left hc1Lt]
          have hRec := ih (gL + gR - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 1) acc0
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt] using hRec
        · have hc2Lt : (chosen.toList.filter (· == 2)).length < e2 := by
            have := hcount_le 2; rw [hPushCnt] at this; simp at this; omega
          rw [ite_eq_left hc2Lt]
          have hRec := ih (gL + gR - (idx + 1)) (by omega) (idx + 1) rfl (by omega) (chosen.push 2) acc1
            (by simp [hsz]) (by simpa [htv] using hprefNext)
          simpa [hPushCnt] using hRec
      · simp only [hlt, ↓reduceIte]
        have hEqIdx : idx = gL + gR := by omega
        subst idx
        have hChEq : chosen = target := by
          apply Array.ext (by omega)
          intro i hi1 hi2
          have hp := hpref i (by omega)
          simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
            Array.getElem?_eq_getElem hi2] using hp
        subst chosen
        set validB : Array Nat := if e1 + e2 ≥ 1 then #[0, 1] else #[0]
        have hbpM : bp ∈ validB.toList := by
          dsimp only [validB]; split_ifs with hge
          · interval_cases bp <;> simp
          · have := (hZero (by omega)).1; subst this; simp
        have hbnM : bn ∈ validB.toList := by
          dsimp only [validB]; split_ifs with hge
          · interval_cases bn <;> simp
          · have := (hZero (by omega)).2; subst this; simp
        rw [← Array.foldl_toList]
        refine mem_array_foldl_push_of_step validB.toList _ acc pat bp hbpM
          (fun a b1 ha => by
            rw [← Array.foldl_toList]
            refine mem_array_foldl_push_monotone validB.toList _ a pat (fun a2 b2 ha2 => ?_) ha
            rw [Array.toList_push]; exact List.mem_append_left _ ha2)
          (fun a => by
            rw [← Array.foldl_toList]
            refine mem_array_foldl_push_of_step validB.toList _ a pat bn hbnM
              (fun a2 b2 ha2 => by rw [Array.toList_push]; exact List.mem_append_left _ ha2)
              (fun a2 => by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  exact hgo (gL + gR) 0 rfl (Nat.zero_le _) #[] #[] rfl (fun _ h => by cases h)

/-- Membership of `cutPatFromKinds false 0` in `expandNormPats` for any non-leaf
boundary-block fan satisfying the `e1`/`e2`/`singleMode` guards. -/
theorem cutPatFromKinds_mem_expandNormPats
    (g e1 e2 a : Nat) (ck : List K4CutKind) (pL pR : K4CutPair)
    (hlen : ck.length = g)
    (hc1 : (ck.filter (· == .ear1)).length ≤ e1)
    (hc2 : (ck.filter (· == .quad2)).length ≤ e2)
    (hZero : g = 0 → pL = pR ∧
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL ∈
        (if e1 + e2 == 1 && a == 0 then #[(0, 0), (0, 1), (1, 0)] else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs e1 e2 a).toList)
    (hPos : 0 < g →
      pL.2 = decide (ck.getD 0 .ord ≠ .ord) ∧
      pR.1 = decide (ck.getD (g - 1) .ord ≠ .ord) ∧
      (e1 = 0 ∧ e2 = 0 ∧ a = 0 → pL = (false, false) ∧ pR = (false, false)) ∧
      (e1 + e2 = 1 → a = 0 →
        let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
        ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
        ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
        ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))) :
    cutPatFromKinds false 0 ck pL pR ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats g e1 e2 a).toList := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats
  by_cases hg0 : g = 0
  · subst hg0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnil : ck = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    obtain ⟨hpEq, hmemP⟩ := hZero rfl
    subst hpEq
    rw [Array.toList_map, List.mem_map]
    refine ⟨DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL, hmemP, ?_⟩
    simp [cutPatFromKinds, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs]
  · have hgPos : 0 < g := Nat.pos_of_ne_zero hg0
    obtain ⟨hpL2, hpR1, hAll0, hSing⟩ := hPos hgPos
    have hgB : (g == 0) = false := beq_false_of_ne hg0
    simp only [hgB, Bool.false_eq_true, ↓reduceIte]
    by_cases h000 : (e1 == 0 && e2 == 0 && a == 0) = true
    · simp only [h000, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h000
      obtain ⟨⟨he1, he2⟩, ha0⟩ := h000
      obtain ⟨rfl, rfl⟩ := hAll0 ⟨he1, he2, ha0⟩
      have hAllOrd : ∀ k ∈ ck, k = .ord := by
        intro k hk
        cases k with
        | ord => rfl
        | ear1 =>
          have hpos : 0 < (ck.filter (· == .ear1)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hk, rfl⟩)
          omega
        | quad2 =>
          have hpos : 0 < (ck.filter (· == .quad2)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hk, rfl⟩)
          omega
      have hc10 : (ck.filter (· == .ear1)).length = 0 := by omega
      have hc20 : (ck.filter (· == .quad2)).length = 0 := by omega
      have hPatEq : cutPatFromKinds false 0 ck (false, false) (false, false) =
          ⟨(0, 0), (0, 0), 0, 0, Array.replicate g (0, 0, 0)⟩ := by
        unfold cutPatFromKinds
        simp only [Bool.false_and, hc10, hc20, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair]
        congr 1
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs
        apply Array.ext
        · simp [hlen]
        · intro i hi1 hi2
          have hiCk : i < ck.length := by simpa [hlen] using hi2
          have hik : ck[i]'hiCk = .ord := hAllOrd _ (List.getElem_mem hiCk)
          simp only [Array.getElem_ofFn, Array.getElem_replicate]
          have hzero : ∀ j (hj : j < ck.length),
              ((ck.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD j 0 = 0 := by
            intro j hj
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
              Array.getElem_map, Array.getElem_map, List.getElem_toArray, hAllOrd _ (List.getElem_mem hj)]
            rfl
          have hk0 : (ck.toArray.map K4CutKind.toNat).getD i 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hiCk]), Option.getD_some,
              Array.getElem_map, List.getElem_toArray, hik]; rfl
          have hb0 : ((ck.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD i 0 = 0 :=
            hzero i hiCk
          have hbp0 : (if i == 0 then 0 else ((ck.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD (i - 1) 0) = 0 := by
            split_ifs with h0
            · rfl
            · have hiPos : 0 < i := Nat.pos_of_ne_zero (by intro h; simp [h] at h0)
              exact hzero (i - 1) (by omega)
          have hbn0 : (if i + 1 == (ck.toArray.map K4CutKind.toNat).size then 0 else ((ck.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD (i + 1) 0) = 0 := by
            split_ifs with h1
            · rfl
            · have hne : i + 1 ≠ ck.length := by simpa using h1
              exact hzero (i + 1) (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hk0, hb0, hbp0, hbn0]; rfl
      rw [hPatEq]; simp
    · simp only [h000, Bool.false_eq_true, ↓reduceIte]
      set target := ck.toArray.map K4CutKind.toNat
      have hTsz : target.size = g := by simp [target, hlen]
      have hTRng : ∀ i < g, target.getD i 0 ≤ 2 := by
        intro i hi
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hTsz]; exact hi), Option.getD_some]
        simp only [target, Array.getElem_map, List.getElem_toArray]
        cases ck[i]'(by omega) <;> decide
      have hC1Eq : (target.toList.filter (· == 1)).length = (ck.filter (· == .ear1)).length := by
        simp only [target, Array.toList_map, List.filter_map, List.length_map]
        congr 1; apply List.filter_congr; intro x _; cases x <;> rfl
      have hC2Eq : (target.toList.filter (· == 2)).length = (ck.filter (· == .quad2)).length := by
        simp only [target, Array.toList_map, List.filter_map, List.length_map]
        congr 1; apply List.filter_congr; intro x _; cases x <;> rfl
      have hPure : (e1 == 0 && e2 == 0) = true → ∀ i < g, target.getD i 0 = 0 := by
        intro h00 i hi
        simp only [Bool.and_eq_true, beq_iff_eq] at h00
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hTsz]; exact hi), Option.getD_some]
        simp only [target, Array.getElem_map, List.getElem_toArray]
        cases hk : ck[i]'(by omega) with
        | ord => rfl
        | ear1 =>
          have hpos : 0 < (ck.filter (· == .ear1)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hk ▸ List.getElem_mem _, rfl⟩)
          omega
        | quad2 =>
          have hpos : 0 < (ck.filter (· == .quad2)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hk ▸ List.getElem_mem _, rfl⟩)
          omega
      have hBitsGet (idx : Nat) (hidx : idx < g) :
          (target.map fun k => if k > 0 then 1 else 0).getD idx 0 =
          if decide (ck.getD idx .ord ≠ .ord) then 1 else 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hTsz, hidx]), Option.getD_some,
          Array.getElem_map]
        simp only [target, Array.getElem_map, List.getElem_toArray]
        have hgd : ck.getD idx .ord = ck[idx]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : idx < ck.length)]
        rw [hgd]; cases ck[idx]'(by omega) <;> rfl
      have hb0Eq : (target.map fun k => if k > 0 then 1 else 0).getD 0 0 = if pL.2 then 1 else 0 := by
        rw [hBitsGet 0 hgPos, ← hpL2]
      have hblEq : (target.map fun k => if k > 0 then 1 else 0).getD (g - 1) 0 = if pR.1 then 1 else 0 := by
        rw [hBitsGet (g - 1) (by omega), ← hpR1]
      have hMem := expandNormPatsAux_mem g e1 e2 (e1 + e2 == 1 && a == 0) (e1 == 0 && e2 == 0)
        target hTsz hTRng hPure (hC1Eq ▸ hc1) (hC2Eq ▸ hc2)
        (if pL.1 then 1 else 0) (if pR.2 then 1 else 0)
        (by cases pL.1 <;> decide) (by cases pR.2 <;> decide) (by
          intro hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨hS1, hS2, hS3⟩ := hSing hs.1 hs.2
          rw [hC1Eq, hC2Eq]
          refine ⟨?_, ?_, ?_⟩
          · intro ⟨h1, h2⟩; exact hS1 ⟨by cases hp : pL.1 <;> simp_all, h2⟩
          · intro ⟨h1, h2⟩
            exact hS2 ⟨by cases hp : pR.2 <;> simp_all,
              h2.imp (fun h => by cases hp : pL.1 <;> simp_all) id⟩
          · rw [hb0Eq, hblEq]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hS3 (Or.inl ⟨by cases hp : pL.1 <;> simp_all, by cases hp : pL.2 <;> simp_all⟩)
            · exact hS3 (Or.inr ⟨by cases hp : pR.1 <;> simp_all, by cases hp : pR.2 <;> simp_all⟩))
      have hPatEq :
          (⟨(if pL.1 then 1 else 0, (target.map fun k => if k > 0 then 1 else 0).getD 0 0),
            ((target.map fun k => if k > 0 then 1 else 0).getD (g - 1) 0, if pR.2 then 1 else 0),
            (target.toList.filter (· == 1)).length, (target.toList.filter (· == 2)).length,
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs (target.map fun k => if k > 0 then 1 else 0) target
              (if pL.1 then 1 else 0) (if pR.2 then 1 else 0)⟩ : CutPat) =
          cutPatFromKinds false 0 ck pL pR := by
        rw [hb0Eq, hblEq, hC1Eq, hC2Eq]
        rfl
      rwa [← hPatEq]

/-- Membership of `cutPatFromKinds true gL` in `expandLpPats` for any leaf-parent
boundary-block fan (`1 + gL + gR` blocks with leaf at index `gL`). -/
theorem cutPatFromKinds_mem_expandLpPats
    (gL gR e1 e2 : Nat) (ck : List K4CutKind) (pL pR : K4CutPair)
    (hlen : ck.length = gL + 1 + gR)
    (hLeafOrd : ck.getD gL .ord = .ord)
    (hc1 : (ck.filter (· == .ear1)).length ≤ e1)
    (hc2 : (ck.filter (· == .quad2)).length ≤ e2)
    (hpL2 : pL.2 = if gL = 0 then true else decide (ck.getD 0 .ord ≠ .ord))
    (hpR1 : pR.1 = if gR = 0 then true else decide (ck.getD (gL + gR) .ord ≠ .ord))
    (hZero : e1 + e2 = 0 → pL.1 = false ∧ pR.2 = false) :
    cutPatFromKinds true gL ck pL pR ∈ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats gL gR e1 e2).toList := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats
  by_cases h0 : (e1 == 0 && e2 == 0 && gL == 0 && gR == 0) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨⟨he1, he2⟩, rfl⟩, rfl⟩ := h0
    obtain ⟨hp1, hp2⟩ := hZero (by omega)
    have hlen1 : ck.length = 1 := hlen
    cases ck with
    | nil => cases hlen1
    | cons k rest =>
      cases rest with
      | cons _ _ => simp at hlen1
      | nil =>
        have hkOrd : k = .ord := by simpa [List.getD] using hLeafOrd
        subst hkOrd
        simp only [↓reduceIte] at hpL2 hpR1
        have hpLEq : pL = (false, true) := Prod.ext hp1 hpL2
        have hpREq : pR = (true, false) := Prod.ext hpR1 hp2
        subst hpLEq; subst hpREq
        change cutPatFromKinds true 0 [K4CutKind.ord] (false, true) (true, false) ∈
          [({ pL := (0, 1), pR := (1, 0), nc1 := 0, nc2 := 0, specs := #[(1, 1, 1)] } : CutPat)]
        rw [List.mem_singleton]
        unfold cutPatFromKinds DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs
        dsimp only
        congr 1
        apply Array.ext
        · simp
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          simp [K4CutKind.toNat]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    let rawK := ck.toArray.map K4CutKind.toNat
    let target := rawK.extract 0 gL ++ rawK.extract (gL + 1) (gL + 1 + gR)
    have hRawSz : rawK.size = gL + 1 + gR := by simp [rawK, hlen]
    have hTsz : target.size = gL + gR := by
      simp [target, hRawSz]; omega
    have hAllKEq : ((target.extract 0 gL).push 1) ++ target.extract gL (gL + gR) =
        rawK.set! gL 1 := by
      rw [Array.set!_eq_setIfInBounds]
      apply Array.ext
      · simp [target, hRawSz]; omega
      · intro i hi1 hi2
        have hiBound : i < gL + 1 + gR := by simpa [hRawSz] using hi2
        have hExL : (target.extract 0 gL).size = gL := by simp [target, hRawSz]; omega
        by_cases hlt : i < gL
        · rw [Array.getElem_append_left (by simp [hExL]; omega),
            Array.getElem_push_lt (by omega),
            Array.getElem_setIfInBounds_ne (by rw [hRawSz]; omega) (by omega)]
          simp only [target, Array.getElem_extract, Nat.zero_add]
          rw [Array.getElem_append_left (by simp [hRawSz]; omega)]
          simp only [Array.getElem_extract, Nat.zero_add]
        · by_cases heq : i = gL
          · rw [Array.getElem_append_left (by simp [hExL]; omega)]
            have h1 : ((target.extract 0 gL).push 1)[i]'(by simp [hExL]; omega) =
                ((target.extract 0 gL).push 1)[(target.extract 0 gL).size]'(by simp) := by
              congr 1; omega
            rw [h1, Array.getElem_push_eq]
            have h2 : (rawK.setIfInBounds gL 1)[i]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) =
                (rawK.setIfInBounds gL 1)[gL]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) := by
              congr 1
            rw [h2, Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds, hRawSz]; omega)]
          · rw [Array.getElem_append_right (by simp [hExL]; omega),
              Array.getElem_setIfInBounds_ne (by rw [hRawSz]; omega) (by omega)]
            simp only [Array.size_push, hExL, Array.getElem_extract]
            have hTget : target[gL + (i - (gL + 1))]'(by rw [hTsz]; omega) = rawK[i]'(by rw [hRawSz]; exact hiBound) := by
              dsimp only [target]
              rw [Array.getElem_append_right (by simp [hRawSz])]
              simp only [Array.size_extract, hRawSz, Nat.sub_zero, Array.getElem_extract]
              congr 1; omega
            exact hTget
    have hTargetElems : target.toList = (ck.take gL ++ ck.drop (gL + 1)).map K4CutKind.toNat := by
      apply List.ext_getElem
      · simp [hTsz, hlen]; omega
      · intro i hi1 hi2
        have hiT : i < gL + gR := by simpa [hTsz] using hi1
        simp only [List.getElem_map]
        by_cases hlt : i < gL
        · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
          dsimp only [target]
          rw [Array.getElem_toList, Array.getElem_append_left (by simp [hRawSz]; omega)]
          simp [rawK]
        · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_drop]
          dsimp only [target]
          rw [Array.getElem_toList, Array.getElem_append_right (by simp [hRawSz]; omega)]
          simp only [Array.size_extract, hRawSz, Nat.sub_zero, Array.getElem_extract,
            rawK, Array.getElem_map, List.getElem_toArray]
          have hMin1 : min gL (gL + 1 + gR) = gL := Nat.min_eq_left (by omega)
          have hMin2 : (ck.take gL).length = gL := by rw [List.length_take]; omega
          congr 2; rw [hMin1, hMin2]
    have hCkSplit : ck = ck.take gL ++ [ck[gL]'(by omega)] ++ ck.drop (gL + 1) := by
      have h1 := (List.take_append_drop gL ck).symm
      have h2 : ck.drop gL = ck[gL]'(by omega) :: ck.drop (gL + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [h2] at h1
      rw [List.append_assoc]; exact h1
    have hkAtGL : ck[gL]'(by omega) = .ord := by
      have : ck.getD gL .ord = ck[gL]'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (by omega : gL < ck.length)]
      rw [← this]; exact hLeafOrd
    have hC1Eq : (target.toList.filter (· == 1)).length = (ck.filter (· == .ear1)).length := by
      rw [hTargetElems, List.filter_map, List.length_map]
      conv_rhs => rw [hCkSplit, hkAtGL, List.filter_append, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.filter_append, List.length_append]
      have h0o : (K4CutKind.ord == K4CutKind.ear1) = false := rfl
      simp only [h0o, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      congr 1
      · congr 1; apply List.filter_congr; intro x _; simp only [Function.comp_apply]; cases x <;> rfl
      · congr 1; apply List.filter_congr; intro x _; simp only [Function.comp_apply]; cases x <;> rfl
    have hC2Eq : (target.toList.filter (· == 2)).length = (ck.filter (· == .quad2)).length := by
      rw [hTargetElems, List.filter_map, List.length_map]
      conv_rhs => rw [hCkSplit, hkAtGL, List.filter_append, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.filter_append, List.length_append]
      have h0o : (K4CutKind.ord == K4CutKind.quad2) = false := rfl
      simp only [h0o, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      congr 1
      · congr 1; apply List.filter_congr; intro x _; simp only [Function.comp_apply]; cases x <;> rfl
      · congr 1; apply List.filter_congr; intro x _; simp only [Function.comp_apply]; cases x <;> rfl
    have hTRng : ∀ i < gL + gR, target.getD i 0 ≤ 2 := by
      intro i hi
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hTsz]; exact hi), Option.getD_some]
      have hmem : target[i]'(by rw [hTsz]; exact hi) ∈ target.toList := Array.getElem_mem_toList _
      rw [hTargetElems, List.mem_map] at hmem
      obtain ⟨k, _, hkEq⟩ := hmem
      rw [← hkEq]; cases k <;> decide
    have hMem := expandLpPatsAux_mem gL gR e1 e2 target hTsz hTRng (hC1Eq ▸ hc1) (hC2Eq ▸ hc2)
      (if pL.1 then 1 else 0) (if pR.2 then 1 else 0)
      (by cases pL.1 <;> decide) (by cases pR.2 <;> decide)
      (fun hz => by obtain ⟨h1, h2⟩ := hZero hz; simp [h1, h2])
    have hb0Eq : ((rawK.set! gL 1).map fun k => if k > 0 then 1 else 0).getD 0 1 = if pL.2 then 1 else 0 := by
      rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simp [hRawSz]), Option.getD_some, Array.getElem_map]
      by_cases hgL0 : gL = 0
      · rw [hpL2, ite_eq_left hgL0]
        have h1 : (rawK.setIfInBounds gL 1)[0]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) =
            (rawK.setIfInBounds gL 1)[gL]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) := by congr 1; exact hgL0.symm
        rw [h1, Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds, hRawSz]; omega)]; rfl
      · rw [Array.getElem_setIfInBounds_ne (by rw [hRawSz]; omega) (by omega), hpL2, ite_eq_right hgL0]
        have hgd : ck.getD 0 .ord = ck[0]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < ck.length)]
        have hRaw0 : rawK[0]'(by rw [hRawSz]; omega) = (ck[0]'(by omega)).toNat := by
          simp [rawK]
        rw [hgd, hRaw0]
        cases ck[0]'(by omega) <;> rfl
    have hblEq : ((rawK.set! gL 1).map fun k => if k > 0 then 1 else 0).getD
        (((rawK.set! gL 1).map fun k => if k > 0 then 1 else 0).size - 1) 1 = if pR.1 then 1 else 0 := by
      have hSzM : ((rawK.set! gL 1).map fun k => if k > 0 then 1 else 0).size = gL + 1 + gR := by
        rw [Array.set!_eq_setIfInBounds]; simp [hRawSz]
      rw [hSzM, show gL + 1 + gR - 1 = gL + gR by omega, Array.set!_eq_setIfInBounds,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hRawSz]),
        Option.getD_some, Array.getElem_map]
      by_cases hgR0 : gR = 0
      · rw [hpR1, ite_eq_left hgR0]
        have h1 : (rawK.setIfInBounds gL 1)[gL + gR]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) =
            (rawK.setIfInBounds gL 1)[gL]'(by rw [Array.size_setIfInBounds, hRawSz]; omega) := by congr 1; omega
        rw [h1, Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds, hRawSz]; omega)]; rfl
      · rw [Array.getElem_setIfInBounds_ne (by rw [hRawSz]; omega) (by omega), hpR1, ite_eq_right hgR0]
        have hgd : ck.getD (gL + gR) .ord = ck[gL + gR]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : gL + gR < ck.length)]
        have hRawL : rawK[gL + gR]'(by rw [hRawSz]; omega) = (ck[gL + gR]'(by omega)).toNat := by
          simp [rawK]
        rw [hgd, hRawL]
        cases ck[gL + gR]'(by omega) <;> rfl
    have hPatEq :
        (⟨(if pL.1 then 1 else 0, (((target.extract 0 gL).push 1 ++ target.extract gL (gL + gR)).map fun k => if k > 0 then 1 else 0).getD 0 1),
          ((((target.extract 0 gL).push 1 ++ target.extract gL (gL + gR)).map fun k => if k > 0 then 1 else 0).getD
            ((((target.extract 0 gL).push 1 ++ target.extract gL (gL + gR)).map fun k => if k > 0 then 1 else 0).size - 1) 1,
            if pR.2 then 1 else 0),
          (target.toList.filter (· == 1)).length, (target.toList.filter (· == 2)).length,
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs
            (((target.extract 0 gL).push 1 ++ target.extract gL (gL + gR)).map fun k => if k > 0 then 1 else 0)
            ((target.extract 0 gL).push 1 ++ target.extract gL (gL + gR))
            (if pL.1 then 1 else 0) (if pR.2 then 1 else 0)⟩ : CutPat) =
        cutPatFromKinds true gL ck pL pR := by
      rw [hAllKEq, hb0Eq, hblEq, hC1Eq, hC2Eq]
      unfold cutPatFromKinds
      have hLt : gL < (Array.map K4CutKind.toNat ck.toArray).size := by simpa [rawK] using (show gL < rawK.size by omega)
      simp only [Bool.true_and, hLt, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair]
      rfl
    rwa [← hPatEq]

/-- Canonical online `tDDD` slot index of a face `f: D.Face` under `onlineDeepTauOf`. -/
noncomputable def onlineDddSlotOf (D : RadialStrictVoronoiCover 30 radius) (env : SliceEnv)
    (f : D.Face) : Nat :=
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
  env.faceSlotOf (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace env.c.a
    (env.tauAll.getD s0 default) (env.tauAll.getD s1 default) (env.tauAll.getD s2 default))

theorem schemaFaceIdxOf_ddd_eq_onlineDddSlotOf
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (hTau : P.tauOf = onlineDeepTauOf D env)
    {f : D.Face} (hf : f ∈ dddFaces D) :
    schemaFaceIdxOf CD P (onlineAutomatonSchema env entries) f = onlineDddSlotOf D env f := by
  have hTri : ∀ {a b c x y z : Nat},
      a ≤ b → b ≤ c →
      ({a, b, c} : Multiset Nat) = {x, y, z} →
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
    have hsort : ∀ u v w : Nat, u ≤ v → v ≤ w →
        ({u, v, w} : Multiset Nat) = {a, b, c} → (a, b, c) = (u, v, w) := by
      intro u v w huv hvw hEq
      have h1 : [a, b, c].Perm [u, v, w] := Multiset.coe_eq_coe.mp hEq.symm
      have hS1 : List.Pairwise (· ≤ ·) [a, b, c] := by simp [hab, hbc, le_trans hab hbc]
      have hS2 : List.Pairwise (· ≤ ·) [u, v, w] := by simp [huv, hvw, le_trans huv hvw]
      have hEqL : [a, b, c] = [u, v, w] := List.Perm.eq_of_pairwise' hS1 hS2 h1
      cases hEqL; rfl
    split_ifs <;> apply hsort <;>
      first
      | omega
      | exact hms.symm
      | (rw [hms]; ext m; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega)
  unfold schemaFaceIdxOf onlineDddSlotOf
  simp only [hf, ↓reduceDIte, onlineAutomatonSchema]
  set h := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P hf
  set v0 := h.choose
  set v1 := h.choose_spec.choose
  set v2 := h.choose_spec.choose_spec.choose
  obtain ⟨h01, h12, h20, _, _, _, hEqSet, hle01, hle12⟩ := h.choose_spec.choose_spec.choose_spec
  change v0 ≠ v1 at h01; change v1 ≠ v2 at h12; change v2 ≠ v0 at h20
  change f.val = {v0, v1, v2} at hEqSet
  change P.tauOf v0 ≤ P.tauOf v1 at hle01; change P.tauOf v1 ≤ P.tauOf v2 at hle12
  have h02 : v0 ≠ v2 := h20.symm
  have hTriVal := positiveTriangle_valid D.normalizedCover f
  have hPosSet : f.val = {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hFsetEq : ({v0, v1, v2} : Finset (Fin D.m)) =
      {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} :=
    hEqSet.symm.trans hPosSet
  have hMsEq : ({P.tauOf v0, P.tauOf v1, P.tauOf v2} : Multiset Nat) =
      {P.tauOf (positiveTriangle f).a, P.tauOf (positiveTriangle f).b, P.tauOf (positiveTriangle f).c} := by
    have hV : ({v0, v1, v2} : Finset (Fin D.m)).val =
        ({(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} : Finset (Fin D.m)).val :=
      congrArg Finset.val hFsetEq
    have h1 : ({v0, v1, v2} : Finset (Fin D.m)).val = {v0, v1, v2} := by
      simp only [Finset.insert_val, Finset.singleton_val,
        Multiset.ndinsert_of_notMem (by simp [h12] : v1 ∉ ({v2} : Multiset _)),
        Multiset.ndinsert_of_notMem (by simp [h01, h02] : v0 ∉ (v1 ::ₘ {v2} : Multiset _)),
        Multiset.insert_eq_cons]
    have h2 : ({(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} : Finset (Fin D.m)).val =
        {(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} := by
      simp only [Finset.insert_val, Finset.singleton_val,
        Multiset.ndinsert_of_notMem (by simp [hTriVal.2.1.1] : (positiveTriangle f).b ∉ ({(positiveTriangle f).c} : Multiset _)),
        Multiset.ndinsert_of_notMem (by simp [hTriVal.1.1, hTriVal.2.2.1.symm] :
          (positiveTriangle f).a ∉ ((positiveTriangle f).b ::ₘ {(positiveTriangle f).c} : Multiset _)),
        Multiset.insert_eq_cons]
    rw [h1, h2] at hV
    simpa [Multiset.map_cons, Multiset.map_singleton] using congrArg (Multiset.map P.tauOf) hV
  have hTriple := hTri hle01 hle12 hMsEq
  have hT0 : P.tauOf (positiveTriangle f).a = onlineDeepTauOf D env (positiveTriangle f).a := congrFun hTau _
  have hT1 : P.tauOf (positiveTriangle f).b = onlineDeepTauOf D env (positiveTriangle f).b := congrFun hTau _
  have hT2 : P.tauOf (positiveTriangle f).c = onlineDeepTauOf D env (positiveTriangle f).c := congrFun hTau _
  rw [hT0, hT1, hT2] at hTriple
  have hs0 := congrArg Prod.fst hTriple
  have hs1 := congrArg (fun x => x.2.1) hTriple
  have hs2 := congrArg (fun x => x.2.2) hTriple
  dsimp only at hs0 hs1 hs2
  change env.faceSlotOf (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace env.c.a
    (env.tauAll.getD (P.tauOf v0) default)
    (env.tauAll.getD (P.tauOf v1) default)
    (env.tauAll.getD (P.tauOf v2) default)) = _
  rw [hs0, hs1, hs2]

/-- Explicit, minimal finite-domain `AutoParams` bounds needed to place every
corridor step and deep-core row of `(D, E, CD)` inside the finite item lists of
`env: SliceEnv` (`K4OnlineCorridorDomain`). Every bound corresponds directly to
a finite cutoff parameter in `env.p: AutoParams` (`gMax`, `gLpMax`, `s1gMax`,
`maxMp`, `reg`, `degDMin`/`degDMax`/`degCap`, `exclCore`, `factoredC6`). -/
structure K4AutoParamsDomain
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  core_sig_bounds : ∀ j : Fin CD.R,
    let s := CD.core_sig j
    (env.p.a = 1 → env.p.d = 2 → s.xb ≤ 1) ∧
    (s.isLp = false → s.g ≤ env.p.gMax ∧ s.gL = 0 ∧ s.gR = 0) ∧
    (s.isLp = true → s.g = 0 ∧ s.gL + s.gR ≤ env.p.gLpMax ∧ s.gL + 1 + s.gR < cert.B0 ∧
      (CD.coreFanBnds j).getD s.gL (CD.coreStartPos j) ∈
        Finset.univ.filter (fun i => isLeafBlock (E.blocks i) = true) ∧
      CD.gbPrev j ≠ 3 ∧ CD.gbNext j ≠ 3) ∧
    (env.p.reg = 0 → if env.p.a = 1 then 1 ≤ s.xb else 1 ≤ s.g)
  gb_in_gbs : ∀ j : Fin CD.R,
    CD.gbPrev j ∈ env.gbs.toList ∧ CD.gbNext j ∈ env.gbs.toList
  a1_singleMode_ok : env.c.e1 + env.c.e2 = 1 → env.c.a = 0 → ∀ j : Fin CD.R,
    let s := CD.core_sig j
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    s.isLp = false →
    (s.g = 0 → pL ≠ (true, true)) ∧
    (0 < s.g →
      let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
      ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
      ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
      ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))
  step_bounds : ∀ j : Fin CD.R,
    match CD.step j with
    | .directSSO _ =>
        env.c.a = 1 → ¬((CD.core_sig j).isLp = true ∧ (CD.core_sig (finRotate CD.R j)).isLp = true)
    | .singlePocket _ tipSig _ _ _ _ fanB _ =>
        (env.c.a = 1 → ¬((CD.core_sig j).isLp = true ∧ (CD.core_sig (finRotate CD.R j)).isLp = true)) ∧
        tipSig.xb = 0 ∧
        (tipSig.isLp = false →
          tipSig.g ≤ min env.p.gMax env.p.s1gMax ∧ tipSig.gL = 0 ∧ tipSig.gR = 0 ∧
          (env.c.a = 0 → env.p.reg = 0 → 1 ≤ tipSig.g) ∧
          (env.c.e1 + env.c.e2 = 1 → env.c.a = 0 →
            let ck := fanB.map fun i => blockCutKind (E.blocks i)
            let pL := cutPairAt E (CD.stepStartPos j)
            let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
            (tipSig.g = 0 → pL ≠ (true, true)) ∧
            (0 < tipSig.g →
              let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
              ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
              ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
              ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true))))) ∧
        (tipSig.isLp = true →
          env.c.a = 1 ∧ tipSig.g = 0 ∧ tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
          tipSig.gL + 1 + tipSig.gR < cert.B0 ∧
          ¬(CD.core_sig j).isLp ∧ ¬(CD.core_sig (finRotate CD.R j)).isLp ∧
          (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1) ∧
          fanB.getD tipSig.gL (CD.stepStartPos j) ∈
            Finset.univ.filter (fun i => isLeafBlock (E.blocks i) = true))
    | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
        let effMp := if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax
        env.c.a = 0 ∧ gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ gT + gM ≤ effMp ∧
        (∀ i ∈ fanB, isLeafBlock (E.blocks i) = false) ∧
        (env.c.e1 + env.c.e2 = 1 →
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
          ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
          ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
          ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)) ∧
          (∀ t < gT + gM - 1, ¬(cb.getD t false = true ∧ cb.getD (t + 1) false = true))) ∧
        (env.p.factoredC6 = 1 →
          let s1 := DPState.ofShellSig (CD.core_sig j)
          let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
            ent.pRi = pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2)))
  deep_tau_mem : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList
  corridor_tau_bnd : ∀ j : Fin CD.R, ∀ v ∈ CD.ddsVerts j,
    onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauBnd.toList
  condC_domain : cert.useIntCore = false → ∀ v ∈ DeepSites D,
    (onlineDeepVKeyOf D env.p env.c.d v,
      deepDssCount D v, deepBranchCount D v, deepDddCount D v) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems env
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
        ((dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
      (cert.mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
        (if isXb0 then 2 else 1) ≤ deepDssCount D v →
        (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
          cert.mAlphaList.size ∧
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
          ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)

private theorem flatMap_finRange_slice {α : Type} {n : Nat}
    (f : Fin n → List α) (j : Fin n) :
    ((List.finRange n).flatMap f) =
      (((List.finRange n).take j.val).flatMap f) ++
      f j ++
      (((List.finRange n).drop (j.val + 1)).flatMap f) := by
  have hsp : List.finRange n =
      (List.finRange n).take j.val ++ [j] ++ (List.finRange n).drop (j.val + 1) := by
    have h1 := (List.take_append_drop j.val (List.finRange n)).symm
    have h2 : (List.finRange n).drop j.val =
        (List.finRange n)[j.val]'(by simp) :: (List.finRange n).drop (j.val + 1) :=
      List.drop_eq_getElem_cons (by simp)
    rw [h2, List.getElem_finRange] at h1
    simpa [List.append_assoc] using h1
  conv_lhs => rw [hsp]
  simp [List.flatMap_append, List.append_assoc]

theorem coreFanBnds_getElem {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (t : Nat)
    (ht : t < (CD.coreFanBnds j).length) :
    (CD.coreFanBnds j)[t]'ht = (finRotate cert.B0)^[t] (CD.coreStartPos j) := by
  have hcyc := CD.bnds_cyclic
  rw [flatMap_finRange_slice _ j] at hcyc
  set pre := ((List.finRange CD.R).take j.val).flatMap fun j' =>
    CD.coreFanBnds j' ++ (CD.step j').fanBnds
  have hpreLen : pre.length = CD.coreBndOffset j := by
    dsimp only [pre, K4CorridorDecomp.coreBndOffset]
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map]
    simp [List.length_append]
  have hTotLen : (pre ++ (CD.coreFanBnds j ++ (CD.step j).fanBnds) ++
      ((List.finRange CD.R).drop (j.val + 1)).flatMap fun j' =>
        CD.coreFanBnds j' ++ (CD.step j').fanBnds).length = cert.B0 := by
    have := congrArg List.length hcyc; simpa using this
  have hidxLt : CD.coreBndOffset j + t < cert.B0 := by
    simp only [List.length_append] at hTotLen; omega
  have hEqElem := List.getElem_of_eq hcyc (i := CD.coreBndOffset j + t) (by rw [hTotLen]; exact hidxLt)
  rw [List.getElem_append_left (by simp [hpreLen]; omega),
    List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)] at hEqElem
  have hL : (CD.coreFanBnds j)[CD.coreBndOffset j + t - pre.length]'(by omega) = (CD.coreFanBnds j)[t]'ht := by
    congr 1; omega
  calc (CD.coreFanBnds j)[t]'ht
      = (CD.coreFanBnds j)[CD.coreBndOffset j + t - pre.length]'(by omega) := hL.symm
    _ = ((List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] CD.bnds_start)[CD.coreBndOffset j + t]'(by simp [hidxLt]) := hEqElem
    _ = (finRotate cert.B0)^[t] (CD.coreStartPos j) := by
      rw [List.getElem_map, List.getElem_finRange]
      simp only [Fin.val_cast, K4CorridorDecomp.coreStartPos]
      rw [← Function.iterate_add_apply, Nat.add_comm]

theorem stepStartPos_eq_iterate {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    CD.stepStartPos j = (finRotate cert.B0)^[(CD.coreFanBnds j).length] (CD.coreStartPos j) := by
  dsimp only [K4CorridorDecomp.stepStartPos, K4CorridorDecomp.coreStartPos]
  rw [← Function.iterate_add_apply, Nat.add_comm]

theorem stepFanBnds_getElem {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (t : Nat)
    (ht : t < (CD.step j).fanBnds.length) :
    ((CD.step j).fanBnds)[t]'ht = (finRotate cert.B0)^[t] (CD.stepStartPos j) := by
  have hcyc := CD.bnds_cyclic
  rw [flatMap_finRange_slice _ j] at hcyc
  set pre := ((List.finRange CD.R).take j.val).flatMap fun j' =>
    CD.coreFanBnds j' ++ (CD.step j').fanBnds
  have hpreLen : pre.length = CD.coreBndOffset j := by
    dsimp only [pre, K4CorridorDecomp.coreBndOffset]
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map]
    simp [List.length_append]
  have hTotLen : (pre ++ (CD.coreFanBnds j ++ (CD.step j).fanBnds) ++
      ((List.finRange CD.R).drop (j.val + 1)).flatMap fun j' =>
        CD.coreFanBnds j' ++ (CD.step j').fanBnds).length = cert.B0 := by
    have := congrArg List.length hcyc; simpa using this
  have hidxLt : CD.coreBndOffset j + (CD.coreFanBnds j).length + t < cert.B0 := by
    simp only [List.length_append] at hTotLen; omega
  have hEqElem := List.getElem_of_eq hcyc
    (i := CD.coreBndOffset j + (CD.coreFanBnds j).length + t) (by rw [hTotLen]; exact hidxLt)
  rw [List.getElem_append_left (by simp [hpreLen]; omega),
    List.getElem_append_right (by omega),
    List.getElem_append_right (by omega)] at hEqElem
  have hL : ((CD.step j).fanBnds)[CD.coreBndOffset j + (CD.coreFanBnds j).length + t - pre.length - (CD.coreFanBnds j).length]'(by omega) =
      ((CD.step j).fanBnds)[t]'ht := by
    congr 1; omega
  calc ((CD.step j).fanBnds)[t]'ht
      = ((CD.step j).fanBnds)[CD.coreBndOffset j + (CD.coreFanBnds j).length + t - pre.length - (CD.coreFanBnds j).length]'(by omega) := hL.symm
    _ = ((List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] CD.bnds_start)[CD.coreBndOffset j + (CD.coreFanBnds j).length + t]'(by simp [hidxLt]) := hEqElem
    _ = (finRotate cert.B0)^[t] (CD.stepStartPos j) := by
      rw [List.getElem_map, List.getElem_finRange]
      simp only [Fin.val_cast, K4CorridorDecomp.stepStartPos]
      rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem cutBit_eq_blockCutKind_or_leaf {D : RadialStrictVoronoiCover 30 radius}
    {B0 : Nat} (E : K4ExcisedComplex D B0) (i : Fin B0) :
    E.cutBit i = (decide (blockCutKind (E.blocks i) ≠ .ord) || isLeafBlock (E.blocks i)) := by
  unfold K4ExcisedComplex.cutBit K4ExcisionBlock.isCut blockCutKind isLeafBlock
  cases E.blocks i <;> rfl

private theorem fanB_nodup_and_cutCounts {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (l : List (Fin cert.B0)) (hlNd : l.Nodup) :
    ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length ≤ cert.e1 ∧
    ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length ≤ cert.e2 := by
  have hsub (p : Fin cert.B0 → Bool) : (l.filter p).length ≤ (Finset.univ.filter fun i => p i = true).card := by
    have hnd : (l.filter p).Nodup := hlNd.filter p
    have hcard : (l.filter p).toFinset.card = (l.filter p).length := List.toFinset_card_of_nodup hnd
    rw [← hcard]
    refine Finset.card_le_card fun i hi => ?_
    rw [List.mem_toFinset, List.mem_filter] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
  have he1Eq : ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length =
      (l.filter fun i => isSingleEarBlock (E.blocks i)).length := by
    rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _
    simp only [Function.comp_apply]; unfold blockCutKind isSingleEarBlock; cases E.blocks i <;> rfl
  have he2Eq : ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length =
      (l.filter fun i => isQuadBlock (E.blocks i)).length := by
    rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _
    simp only [Function.comp_apply]; unfold blockCutKind isQuadBlock; cases E.blocks i <;> rfl
  rw [he1Eq, he2Eq, ← CD.ear1_blocks_count, ← CD.quad2_blocks_count]
  exact ⟨hsub _, hsub _⟩

private theorem bnds_cyclic_nodup {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) :
    ∀ j : Fin CD.R, (CD.coreFanBnds j).Nodup ∧ ((CD.step j).fanBnds).Nodup := by
  have hB0Pos : 0 < cert.B0 := by have := excised_B0_ge_three E; omega
  have hAllNd : ((List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds).Nodup := by
    rw [CD.bnds_cyclic]
    refine (List.nodup_finRange cert.B0).map fun a b hab => ?_
    have hEq := congrArg Fin.val hab
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hEq
    have hma := Nat.mod_eq_of_lt a.isLt
    have hmb := Nat.mod_eq_of_lt b.isLt
    apply Fin.ext
    have h1 : (CD.bnds_start.val + a.val) % cert.B0 = (CD.bnds_start.val + b.val) % cert.B0 := hEq
    have h2 : a.val % cert.B0 = b.val % cert.B0 := by
      have haLt := a.isLt; have hbLt := b.isLt; have hsLt := CD.bnds_start.isLt
      by_cases hca : CD.bnds_start.val + a.val < cert.B0 <;>
        by_cases hcb : CD.bnds_start.val + b.val < cert.B0
      · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at h1; omega
      · rw [Nat.mod_eq_of_lt hca, show (CD.bnds_start.val + b.val) % cert.B0 =
          CD.bnds_start.val + b.val - cert.B0 by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [Nat.mod_eq_of_lt hcb, show (CD.bnds_start.val + a.val) % cert.B0 =
          CD.bnds_start.val + a.val - cert.B0 by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at h1; omega
      · rw [show (CD.bnds_start.val + a.val) % cert.B0 = CD.bnds_start.val + a.val - cert.B0 by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (CD.bnds_start.val + b.val) % cert.B0 = CD.bnds_start.val + b.val - cert.B0 by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at h1; omega
    omega
  intro j
  have hPair := (List.nodup_flatMap.mp hAllNd).1 j (List.mem_finRange j)
  exact ⟨(List.nodup_append.mp hPair).1, (List.nodup_append.mp hPair).2.1⟩

private theorem no_leaf_in_nonLp_fan {D : RadialStrictVoronoiCover 30 radius}
    {B0 : Nat} {E : K4ExcisedComplex D B0} {l : List (Fin B0)}
    (hlSub : ∀ i ∈ l, isLeafBlock (E.blocks i) = false) :
    ∀ i ∈ l, E.cutBit i = decide (blockCutKind (E.blocks i) ≠ .ord) := by
  intro i hi; rw [cutBit_eq_blockCutKind_or_leaf, hlSub i hi]; simp

private theorem nonLp_core_no_leaf {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (hNotLp : (CD.core_sig j).isLp = false)
    (hSub : ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = true → i ∈ CD.coreFanPads j) :
    ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false := by
  intro i hi
  cases hlf : isLeafBlock (E.blocks i) with
  | false => rfl
  | true =>
    have hmem := hSub i hi hlf
    have hlen : (CD.coreFanPads j).length = 0 := by
      rw [CD.coreFanPads_len j]; simp [K4ShellSig.leafCount, hNotLp]
    rw [List.eq_nil_of_length_eq_zero hlen] at hmem; cases hmem

private theorem leaf_at_unique_of_a_le_one {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (ha : cert.a ≤ 1)
    {i0 : Fin cert.B0} (hi0 : isLeafBlock (E.blocks i0) = true) :
    ∀ i : Fin cert.B0, isLeafBlock (E.blocks i) = true → i = i0 := by
  intro i hi
  by_contra hne
  have hsub : ({i, i0} : Finset (Fin cert.B0)) ⊆
      Finset.univ.filter (fun x => isLeafBlock (E.blocks x) = true) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl; exact hi; exact hi0
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, CD.leaf_blocks_count] at hc; omega

private theorem ddsFaces_card_eq_zero_of_d1 (D : RadialStrictVoronoiCover 30 radius)
    (hd1 : deepCount D = 1) : (ddsFaces D).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hcard2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hf).2
  have hle : (f.val ∩ DeepSites D).card ≤ (DeepSites D).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [DeepSites_card] at hle; omega

private theorem pairIdxOf_lt_nP {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) (p : Nat × Nat) :
    pairIdxOf env.c.pairs p < env.c.nP := by
  rw [hwf.nP_eq, hwf.pairs_eq]
  exact DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf_lt env.c.e1 env.c.e2 env.c.a p

private theorem blockCutKind_eq_ord_of_isLeaf {D : RadialStrictVoronoiCover 30 radius}
    {blk : K4ExcisionBlock D} (h : isLeafBlock blk = true) :
    blockCutKind blk = .ord := by
  cases blk <;> first | rfl | cases h

private theorem list_map_getD {α β : Type} (f : α → β) (l : List α)
    (i : Nat) (d : β) (hi : i < l.length) :
    (l.map f).getD i d = f (l[i]'hi) := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem array_nodup_of_injective_getD {α : Type} [Inhabited α] {arr : Array α}
    (hinj : ∀ i j : Nat, i < arr.size → j < arr.size → arr.getD i default = arr.getD j default → i = j) :
    arr.toList.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hEq
  have hi : i.val < arr.size := i.isLt
  have hj : j.val < arr.size := j.isLt
  have hget : arr.getD i.val default = arr.getD j.val default := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some,
      ← Array.getElem_toList, ← Array.getElem_toList]
    exact hEq
  exact Fin.ext (hinj i.val j.val hi hj hget)

private theorem k4OnlineCorridorDomain_a1
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (D : RadialStrictVoronoiCover 30 radius)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (hTau : P.tauOf = onlineDeepTauOf D env)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hNoLeafCore : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (j : Fin CD.R) :
    let s := DPState.ofShellSig (CD.core_sig j)
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let pat := cutPatFromKinds s.isLp s.gL ck pL pR
    (corridorPbIn CD j, s, CD.gbPrev j, CD.gbNext j, pat,
      env.tauAll.getD (P.tauOf (CD.deepLeft j)) default) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hEx := initSliceEnv_extra_fields hinit
  have haLe1 := sliceEnv_a_le_one hwf
  have hpaEq : env.p.a = env.c.a := hwf.p_a_eq
  obtain ⟨hpdSl, hcdSl⟩ := initSliceEnv_d_eq hinit
  have hTauGet : ∀ v ∈ DeepSites D,
      env.tauAll.getD (P.tauOf v) default = onlineDeepVKeyOf D env.p env.c.d v := by
    intro v hv; rw [hTau]
    exact (onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hAutoDom.deep_tau_mem v hv)).2.2.2.2
  have hDeepLeftBnd : onlineDeepVKeyOf D env.p env.c.d (CD.deepLeft j) ∈ env.tauBnd.toList :=
    hAutoDom.corridor_tau_bnd j (CD.deepLeft j) (List.mem_of_head? (CD.ddsVerts_head j))
  have hCoreInSigs : DPState.ofShellSig (CD.core_sig j) ∈ env.sigs.toList := by
    rw [hwf.sigs_eq]
    have hxb : (CD.core_sig j).xb ≤ 2 := by rw [CD.core_xb_eq j]; exact Nat.min_le_right _ _
    obtain ⟨h12, hN, hL, _⟩ := hAutoDom.core_sig_bounds j
    exact mem_buildSigmas env.p (DPState.ofShellSig (CD.core_sig j)) hxb h12 hN (fun his => by
      obtain ⟨hg0, hgLR, _, _, _, _⟩ := hL his
      have haNe : env.p.a ≠ 0 := by
        intro ha0
        have ha0c : (materializeK4SliceCert env pi1 entries).a = 0 := by change env.c.a = 0; omega
        have hfls : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0c j
        change (CD.core_sig j).isLp = true at his
        exact absurd his (by simp [hfls])
      exact ⟨haNe, hg0, hgLR⟩)
  have hD1Prune_xb0 : env.isD1Prune = true → (CD.core_sig j).xb = 0 := by
    intro hpr
    have hd1 : env.c.d = 1 := by
      rw [hEx.2.2.2.1] at hpr; simp only [Bool.and_eq_true, beq_iff_eq] at hpr; omega
    have hdd0 : (ddsFaces D).card = 0 :=
      ddsFaces_card_eq_zero_of_d1 D (by have := hMatch.d_eq; change deepCount D = env.c.d at this; omega)
    have hlen0 : (CD.ddsChain j).length = 0 := by
      have hperm := CD.dds_perm.length_eq
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map, Finset.length_toList, hdd0] at hperm
      have hle : (CD.ddsChain j).length ≤ ((List.finRange CD.R).map fun j' => (CD.ddsChain j').length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      omega
    rw [CD.core_xb_eq j, hlen0]; rfl
  have hCutPairZeroAll0 : ∀ (pos : Fin (materializeK4SliceCert env pi1 entries).B0),
      env.c.e1 = 0 ∧ env.c.e2 = 0 ∧ env.c.a = 0 → cutPairAt E pos = (false, false) := by
    intro pos ⟨he1, he2, ha0⟩
    have hcnt := cutBit_count_eq CD
    change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt
    have h0 : ∀ i, E.cutBit i = false := fun i => by
      cases hb : E.cutBit i with
      | false => rfl
      | true =>
        have hm : i ∈ Finset.univ.filter (fun x => E.cutBit x = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
        have hc0 : (Finset.univ.filter (fun x => E.cutBit x = true)).card = 0 := by omega
        rw [Finset.card_eq_zero.mp hc0] at hm; exact (Finset.notMem_empty i hm).elim
    simp [cutPairAt, h0]
  have hPairInValid : ∀ (pos : Fin (materializeK4SliceCert env pi1 entries).B0),
      (env.c.e1 + env.c.e2 = 1 → env.c.a = 0 → cutPairAt E pos ≠ (true, true)) →
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos) ∈
        (if env.c.e1 + env.c.e2 == 1 && env.c.a == 0 then #[(0, 0), (0, 1), (1, 0)]
         else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs env.c.e1 env.c.e2 env.c.a).toList := by
    intro pos hne11
    by_cases h1 : (env.c.e1 + env.c.e2 == 1 && env.c.a == 0) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hne := hne11 h1.1 h1.2
      rcases hp : cutPairAt E pos with ⟨a, b⟩
      cases a <;> cases b <;> first | exact (hne hp).elim | simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hrt := pairToCutPair_getD_pairIdxOf_of_excised hwf CD pos
      have hlt := pairIdxOf_lt_nP hwf (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))
      rw [← hwf.pairs_eq]
      have hltSz : pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos)) < env.c.pairs.size := by
        rw [← hwf.nP_eq]; exact hlt
      have hPair01 : ∀ p : Nat × Nat, p ∈ env.c.pairs.toList →
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairToCutPair p) = p := by
        intro p hp; rw [hwf.pairs_eq] at hp
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs at hp
        split_ifs at hp <;> (simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
      have hMemG : env.c.pairs.getD (pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))) (0, 0) ∈
          env.c.pairs.toList := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltSz, Option.getD_some]
        exact Array.getElem_mem_toList hltSz
      have hEq : env.c.pairs.getD (pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))) (0, 0) =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos) := by
        rw [← hPair01 _ hMemG]; exact congrArg DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair hrt
      rwa [← hEq]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items
  rw [List.mem_flatMap]
  refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs, ?_⟩
  have hNoSkip : ((env.isD1Prune && ((DPState.ofShellSig (CD.core_sig j)).xb != 0)) ||
      ((env.p.reg == 0) && (if env.p.a == 1 then decide ((DPState.ofShellSig (CD.core_sig j)).xb < 1)
        else decide ((DPState.ofShellSig (CD.core_sig j)).g < 1)))) = false := by
    rw [Bool.or_eq_false_iff]; constructor
    · cases hpr : env.isD1Prune with
      | false => rfl
      | true => simp [hD1Prune_xb0 hpr, DPState.ofShellSig]
    · by_cases hreg : env.p.reg = 0
      · have hR := (hAutoDom.core_sig_bounds j).2.2.2 hreg
        by_cases ha1 : env.p.a = 1
        · simp only [ha1, ↓reduceIte] at hR; simp [hreg, ha1, DPState.ofShellSig]; omega
        · simp only [ha1, ↓reduceIte] at hR; simp [hreg, beq_false_of_ne ha1, DPState.ofShellSig]; omega
      · simp [beq_false_of_ne hreg]
  simp only [hNoSkip, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨CD.gbPrev j, (hAutoDom.gb_in_gbs j).1, ?_⟩
  have hgbP : ((env.c.a == 1) && (DPState.ofShellSig (CD.core_sig j)).isLp && (CD.gbPrev j == 3)) = false := by
    cases his : (CD.core_sig j).isLp with
    | false => simp [DPState.ofShellSig, his]
    | true => simp [beq_false_of_ne ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.2.1]
  simp only [hgbP, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨CD.gbNext j, (hAutoDom.gb_in_gbs j).2, ?_⟩
  have hgbN : ((env.c.a == 1) && (DPState.ofShellSig (CD.core_sig j)).isLp && (CD.gbNext j == 3)) = false := by
    cases his : (CD.core_sig j).isLp with
    | false => simp [DPState.ofShellSig, his]
    | true => simp [beq_false_of_ne ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.2.2]
  simp only [hgbN, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  set s := DPState.ofShellSig (CD.core_sig j)
  set ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  set pL := cutPairAt E (CD.coreStartPos j)
  set pR := cutPairAt E (CD.stepStartPos j)
  have hNdFan := (bnds_cyclic_nodup CD j).1
  obtain ⟨hc1, hc2⟩ := fanB_nodup_and_cutCounts CD (CD.coreFanBnds j) hNdFan
  have hPatMem : cutPatFromKinds s.isLp s.gL ck pL pR ∈
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.2.1.toList := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf
    by_cases ha1 : (env.c.a == 1) = true
    · simp only [ha1, ↓reduceIte]
      have hLp := sooFanLp_lengths s (CD.gbPrev j) (CD.gbNext j)
      cases hsp : sooFanLp s (CD.gbPrev j) (CD.gbNext j) with
      | mk fs rest =>
        rcases rest with ⟨bsL, padOpt, bsR⟩
        rw [hsp] at hLp; dsimp only at hLp ⊢
        cases his : s.isLp
        · simp only [his, Bool.false_eq_true, ↓reduceIte] at hLp
          obtain ⟨rfl, hbsL, _, _, _, _⟩ := hLp
          dsimp only; rw [hbsL]
          have hlen : ck.length = s.g := by
            simp only [ck, List.length_map, CD.coreFanBnds_len j, K4ShellSig.fanBlocks]
            have his' : (CD.core_sig j).isLp = false := his
            simp [his', s, DPState.ofShellSig]
          have hgL0 : s.gL = 0 := ((hAutoDom.core_sig_bounds j).2.1 his).2.1
          rw [hgL0]
          refine cutPatFromKinds_mem_expandNormPats s.g env.c.e1 env.c.e2 1 ck pL pR hlen hc1 hc2 ?_ ?_
          · intro hg0
            have hStepEq : CD.stepStartPos j = CD.coreStartPos j := by
              rw [stepStartPos_eq_iterate]
              have hlen0 : (CD.coreFanBnds j).length = 0 := by simp [ck] at hlen; omega
              rw [hlen0]; rfl
            have ha1' : env.c.a = 1 := beq_iff_eq.mp ha1
            exact ⟨by simp [pL, pR, hStepEq],
              ha1' ▸ hPairInValid (CD.coreStartPos j) (fun _ ha0 => by omega)⟩
          · intro hgPos
            have hNoLf := hNoLeafCore j his
            have h0lt : 0 < (CD.coreFanBnds j).length := by simp [ck] at hlen; omega
            have hg1lt : s.g - 1 < (CD.coreFanBnds j).length := by simp [ck] at hlen; omega
            have hpL2 : pL.2 = decide (ck.getD 0 .ord ≠ .ord) := by
              have hget0 := coreFanBnds_getElem CD j 0 h0lt
              simp only [Function.iterate_zero_apply] at hget0
              have hgd : ck.getD 0 .ord = blockCutKind (E.blocks (CD.coreStartPos j)) := by
                simp [ck, List.getD, List.getElem?_eq_getElem h0lt, hget0]
              rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hget0 ▸ List.getElem_mem h0lt)
            have hpR1 : pR.1 = decide (ck.getD (s.g - 1) .ord ≠ .ord) := by
              have hgetL := coreFanBnds_getElem CD j (s.g - 1) hg1lt
              have hPrev : (finRotate _).symm (CD.stepStartPos j) = (CD.coreFanBnds j)[s.g - 1]'hg1lt := by
                rw [hgetL, stepStartPos_eq_iterate]
                have hlenE : (CD.coreFanBnds j).length = (s.g - 1) + 1 := by simp [ck] at hlen; omega
                rw [hlenE, Function.iterate_succ_apply', Equiv.symm_apply_apply]
              have hgd : ck.getD (s.g - 1) .ord = blockCutKind (E.blocks ((finRotate _).symm (CD.stepStartPos j))) := by
                rw [list_map_getD _ _ _ _ hg1lt, ← hPrev]
              rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hPrev ▸ List.getElem_mem hg1lt)
            exact ⟨hpL2, hpR1, fun h000 => (Nat.one_ne_zero h000.2.2).elim,
              fun _ ha0 => by have := beq_iff_eq.mp ha1; omega⟩
        · simp only [his, ↓reduceIte] at hLp
          obtain ⟨⟨bPad, rfl, _, _⟩, hbsL, hbsR, _, _, _, _⟩ := hLp
          dsimp only; rw [hbsL, hbsR]
          have hlen : ck.length = s.gL + 1 + s.gR := by
            simp only [ck, List.length_map, CD.coreFanBnds_len j, K4ShellSig.fanBlocks]
            have his' : (CD.core_sig j).isLp = true := his
            simp only [his', ↓reduceIte, s, DPState.ofShellSig]; omega
          have hLfAt := ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.1
          have hLenLtB0 : s.gL + 1 + s.gR < (materializeK4SliceCert env pi1 entries).B0 :=
            ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.1
          have hLfBool : isLeafBlock (E.blocks ((CD.coreFanBnds j).getD s.gL (CD.coreStartPos j))) = true :=
            (Finset.mem_filter.mp hLfAt).2
          have hlenFan : (CD.coreFanBnds j).length = s.gL + 1 + s.gR := by simp [ck] at hlen; exact hlen
          have hglLt : s.gL < (CD.coreFanBnds j).length := by omega
          have hLfPos : (CD.coreFanBnds j).getD s.gL (CD.coreStartPos j) = (CD.coreFanBnds j)[s.gL]'hglLt := by
            simp [List.getD, List.getElem?_eq_getElem hglLt]
          have hLfBool' : isLeafBlock (E.blocks ((CD.coreFanBnds j)[s.gL]'hglLt)) = true := by
            rwa [← hLfPos]
          have hLfOrd : ck.getD s.gL .ord = .ord := by
            rw [list_map_getD _ _ _ _ hglLt]
            exact blockCutKind_eq_ord_of_isLeaf hLfBool'
          have hLfUniq := leaf_at_unique_of_a_le_one CD haLe1 hLfBool'
          have hpL2 : pL.2 = if s.gL = 0 then true else decide (ck.getD 0 .ord ≠ .ord) := by
            have h0lt : 0 < (CD.coreFanBnds j).length := by omega
            have hget0 := coreFanBnds_getElem CD j 0 h0lt
            simp only [Function.iterate_zero_apply] at hget0
            by_cases hgL0 : s.gL = 0
            · simp only [hgL0, ↓reduceIte]
              change E.cutBit (CD.coreStartPos j) = true
              rw [cutBit_eq_blockCutKind_or_leaf]
              have h0eq : (CD.coreFanBnds j)[s.gL]'hglLt = CD.coreStartPos j := by
                rw [← hget0]; congr 1
              rw [h0eq] at hLfBool'
              simp [hLfBool']
            · simp only [hgL0, ↓reduceIte]
              have hne0 : (CD.coreFanBnds j)[0]'h0lt ≠ (CD.coreFanBnds j)[s.gL]'hglLt := fun hEq =>
                hgL0 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan) (a₁ := ⟨0, h0lt⟩) (a₂ := ⟨s.gL, hglLt⟩) hEq)
                  |> Eq.symm)
              have hNotLf0 : isLeafBlock (E.blocks (CD.coreStartPos j)) = false := by
                cases hb : isLeafBlock (E.blocks (CD.coreStartPos j)) with
                | false => rfl
                | true => exact (hne0 (by rw [hget0]; exact hLfUniq _ hb)).elim
              have hgd0 : ck.getD 0 .ord = blockCutKind (E.blocks (CD.coreStartPos j)) := by
                rw [list_map_getD _ _ _ _ h0lt, hget0]
              change E.cutBit (CD.coreStartPos j) = _
              rw [cutBit_eq_blockCutKind_or_leaf, hNotLf0, hgd0]; simp
          have hpR1 : pR.1 = if s.gR = 0 then true else decide (ck.getD (s.gL + s.gR) .ord ≠ .ord) := by
            have hlastLt : s.gL + s.gR < (CD.coreFanBnds j).length := by omega
            have hgetL := coreFanBnds_getElem CD j (s.gL + s.gR) hlastLt
            have hPrev : (finRotate _).symm (CD.stepStartPos j) = (CD.coreFanBnds j)[s.gL + s.gR]'hlastLt := by
              rw [hgetL, stepStartPos_eq_iterate,
                show (CD.coreFanBnds j).length = (s.gL + s.gR) + 1 by omega,
                Function.iterate_succ_apply', Equiv.symm_apply_apply]
            by_cases hgR0 : s.gR = 0
            · simp only [hgR0, ↓reduceIte]
              change E.cutBit ((finRotate _).symm (CD.stepStartPos j)) = true
              rw [cutBit_eq_blockCutKind_or_leaf]
              have hLeq : (CD.coreFanBnds j)[s.gL]'hglLt = (finRotate _).symm (CD.stepStartPos j) := by
                rw [hPrev]; congr 1; omega
              rw [hLeq] at hLfBool'
              rw [hLfBool']; simp
            · simp only [hgR0, ↓reduceIte]
              have hneL : (CD.coreFanBnds j)[s.gL + s.gR]'hlastLt ≠ (CD.coreFanBnds j)[s.gL]'hglLt := fun hEq =>
                hgR0 (by
                  have hfi := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan)
                    (a₁ := ⟨s.gL + s.gR, hlastLt⟩) (a₂ := ⟨s.gL, hglLt⟩) hEq)
                  dsimp only at hfi; omega)
              have hNotLfL : isLeafBlock (E.blocks ((finRotate _).symm (CD.stepStartPos j))) = false := by
                cases hb : isLeafBlock (E.blocks ((finRotate _).symm (CD.stepStartPos j))) with
                | false => rfl
                | true => exact (hneL (by rw [← hPrev]; exact hLfUniq _ hb)).elim
              have hgdL : ck.getD (s.gL + s.gR) .ord =
                  blockCutKind (E.blocks ((finRotate _).symm (CD.stepStartPos j))) := by
                rw [list_map_getD _ _ _ _ hlastLt, ← hPrev]
              change E.cutBit ((finRotate _).symm (CD.stepStartPos j)) = _
              rw [cutBit_eq_blockCutKind_or_leaf, hNotLfL, hgdL]; simp
          have hZeroOut : env.c.e1 + env.c.e2 = 0 → pL.1 = false ∧ pR.2 = false := by
            intro hz
            have hcnt := cutBit_count_eq CD
            change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt
            have ha1' : env.c.a = 1 := beq_iff_eq.mp ha1
            have hcard1 : (Finset.univ.filter (fun x => E.cutBit x = true)).card = 1 := by omega
            have hLfCut : E.cutBit ((CD.coreFanBnds j)[s.gL]'hglLt) = true := by
              rw [cutBit_eq_blockCutKind_or_leaf, ← hLfPos, hLfBool]; simp
            have hUniqueCut : ∀ x, E.cutBit x = true → x = (CD.coreFanBnds j)[s.gL]'hglLt := by
              intro x hx
              by_contra hne
              have hsub : ({x, (CD.coreFanBnds j)[s.gL]'hglLt} : Finset _) ⊆
                  Finset.univ.filter (fun y => E.cutBit y = true) := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hy with rfl | rfl; exact hx; exact hLfCut
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hne, hcard1] at hc; omega
            have hLfEqRot := coreFanBnds_getElem CD j s.gL hglLt
            have hNotPrev : (finRotate _).symm (CD.coreStartPos j) ≠ (CD.coreFanBnds j)[s.gL]'hglLt := by
              intro hEq; rw [hLfEqRot] at hEq
              have h1 := congrArg (finRotate _) hEq
              rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' (finRotate _)] at h1
              have hv := congrArg Fin.val h1
              rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
              have hsLt := (CD.coreStartPos j).isLt
              by_cases hsum : (CD.coreStartPos j).val + (s.gL + 1) < (materializeK4SliceCert env pi1 entries).B0
              · rw [Nat.mod_eq_of_lt hsum] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hNotNext : CD.stepStartPos j ≠ (CD.coreFanBnds j)[s.gL]'hglLt := by
              intro hEq; rw [hLfEqRot, stepStartPos_eq_iterate, hlenFan] at hEq
              have hv := congrArg Fin.val hEq
              rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
              have hsLt := (CD.coreStartPos j).isLt
              by_cases h1 : (CD.coreStartPos j).val + (s.gL + 1 + s.gR) < (materializeK4SliceCert env pi1 entries).B0 <;>
                by_cases h2 : (CD.coreStartPos j).val + s.gL < (materializeK4SliceCert env pi1 entries).B0
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            refine ⟨?_, ?_⟩
            · change E.cutBit ((finRotate _).symm (CD.coreStartPos j)) = false
              cases hb : E.cutBit ((finRotate _).symm (CD.coreStartPos j)) with
              | false => rfl
              | true => exact (hNotPrev (hUniqueCut _ hb)).elim
            · change E.cutBit (CD.stepStartPos j) = false
              cases hb : E.cutBit (CD.stepStartPos j) with
              | false => rfl
              | true => exact (hNotNext (hUniqueCut _ hb)).elim
          exact cutPatFromKinds_mem_expandLpPats s.gL s.gR env.c.e1 env.c.e2 ck pL pR
            hlen hLfOrd hc1 hc2 hpL2 hpR1 hZeroOut
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
      have ha0 : (materializeK4SliceCert env pi1 entries).a = 0 := by
        have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1)
        change env.c.a = 0; omega
      have his : s.isLp = false := CD.core_lp_guard ha0 j
      have hStd := sooFanStd_lengths s.svStd s (CD.gbPrev j) (CD.gbNext j)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (CD.gbPrev j) s.gbStd))
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd (CD.gbNext j)))
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g)
      cases hsp : sooFanStd s.svStd s (CD.gbPrev j) (CD.gbNext j)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (CD.gbPrev j) s.gbStd))
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd (CD.gbNext j)))
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g) with
      | mk fs bs =>
        rw [hsp] at hStd; dsimp only at hStd ⊢
        rw [hStd.2.1]
        have hlen : ck.length = s.g := by
          simp only [ck, List.length_map, CD.coreFanBnds_len j, K4ShellSig.fanBlocks]
          have his' : (CD.core_sig j).isLp = false := his
          simp [his', s, DPState.ofShellSig]
        have hgL0 : s.gL = 0 := ((hAutoDom.core_sig_bounds j).2.1 his).2.1
        rw [his, hgL0]
        refine cutPatFromKinds_mem_expandNormPats s.g env.c.e1 env.c.e2 0 ck pL pR hlen hc1 hc2 ?_ ?_
        · intro hg0
          have hStepEq : CD.stepStartPos j = CD.coreStartPos j := by
            rw [stepStartPos_eq_iterate]
            have hlen0 : (CD.coreFanBnds j).length = 0 := by simp [ck] at hlen; omega
            rw [hlen0]; rfl
          have ha0' : env.c.a = 0 := ha0
          exact ⟨by simp [pL, pR, hStepEq],
            ha0' ▸ hPairInValid (CD.coreStartPos j) (fun h1 ha0'' => (hAutoDom.a1_singleMode_ok h1 ha0'' j his).1 hg0)⟩
        · intro hgPos
          have hNoLf := hNoLeafCore j his
          have h0lt : 0 < (CD.coreFanBnds j).length := by simp [ck] at hlen; omega
          have hg1lt : s.g - 1 < (CD.coreFanBnds j).length := by simp [ck] at hlen; omega
          have hpL2 : pL.2 = decide (ck.getD 0 .ord ≠ .ord) := by
            have hget0 := coreFanBnds_getElem CD j 0 h0lt
            simp only [Function.iterate_zero_apply] at hget0
            have hgd : ck.getD 0 .ord = blockCutKind (E.blocks (CD.coreStartPos j)) := by
              simp [ck, List.getD, List.getElem?_eq_getElem h0lt, hget0]
            rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hget0 ▸ List.getElem_mem h0lt)
          have hpR1 : pR.1 = decide (ck.getD (s.g - 1) .ord ≠ .ord) := by
            have hgetL := coreFanBnds_getElem CD j (s.g - 1) hg1lt
            have hPrev : (finRotate _).symm (CD.stepStartPos j) = (CD.coreFanBnds j)[s.g - 1]'hg1lt := by
              rw [hgetL, stepStartPos_eq_iterate]
              have hlenE : (CD.coreFanBnds j).length = (s.g - 1) + 1 := by simp [ck] at hlen; omega
              rw [hlenE, Function.iterate_succ_apply', Equiv.symm_apply_apply]
            have hgd : ck.getD (s.g - 1) .ord = blockCutKind (E.blocks ((finRotate _).symm (CD.stepStartPos j))) := by
              simp [ck, List.getD, List.getElem?_eq_getElem hg1lt, hPrev]
            rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hPrev ▸ List.getElem_mem hg1lt)
          exact ⟨hpL2, hpR1,
            fun h000 => ⟨hCutPairZeroAll0 (CD.coreStartPos j) ⟨h000.1, h000.2.1, ha0⟩,
              hCutPairZeroAll0 (CD.stepStartPos j) ⟨h000.1, h000.2.1, ha0⟩⟩,
            fun h1 _ => (hAutoDom.a1_singleMode_ok h1 ha0 j his).2 hgPos⟩
  refine ⟨cutPatFromKinds s.isLp s.gL ck pL pR, hPatMem, env.tauAll.getD (P.tauOf (CD.deepLeft j)) default, ?_, ?_⟩
  · rw [List.mem_filter, hTauGet _ (CD.deepLeft_mem j)]
    exact ⟨hDeepLeftBnd, isActiveTau_of_mem_tauAll hinit (hAutoDom.deep_tau_mem _ (CD.deepLeft_mem j))⟩
  · rw [List.mem_map]
    refine ⟨corridorPbIn CD j, corridorPb_mem_pbList env _ (fun h => by
      unfold corridorPbIn; simp [show (materializeK4SliceCert env pi1 entries).useN3 = false from h]), rfl⟩

/-- **Full 21-Field `K4OnlineCorridorDomain` Constructor**:
constructs the entire `K4OnlineCorridorDomain D cert E P (onlineAutomatonSchema env entries) env entries CD`
directly from `hinit`, `hNd`, `hMatch`, `hGuards`, `hFaceLens`, `hAutoDom`, and
`P.tauOf = onlineDeepTauOf D env`. -/
theorem k4OnlineCorridorDomain_of_autoParams
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (hTau : P.tauOf = onlineDeepTauOf D env)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E CD)
    (hNoLeafInNonLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True))
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD) :
    K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hEx := initSliceEnv_extra_fields hinit
  have hTauInj := tauAll_nodup_of_initSliceEnv hcache hinit hNd
  have hNdTau : env.tauAll.toList.Nodup := array_nodup_of_injective_getD hTauInj
  have haLe1 := sliceEnv_a_le_one hwf
  have hSchemaLen := k4SchemaSlotLengths_of_excised_online hwf D E P CD hFaceLens
  have hSlotAlign := k4SlotAlignments_of_slotLengths D E P (onlineAutomatonSchema env entries) CD hSchemaLen
  have hpaEq : env.p.a = env.c.a := hwf.p_a_eq
  obtain ⟨hpdSl, hcdSl⟩ := initSliceEnv_d_eq hinit
  have hTauGet : ∀ v ∈ DeepSites D,
      env.tauAll.getD (P.tauOf v) default = onlineDeepVKeyOf D env.p env.c.d v := by
    intro v hv; rw [hTau]
    exact (onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hAutoDom.deep_tau_mem v hv)).2.2.2.2
  have hDeepLeftBnd : ∀ j : Fin CD.R,
      onlineDeepVKeyOf D env.p env.c.d (CD.deepLeft j) ∈ env.tauBnd.toList := fun j =>
    hAutoDom.corridor_tau_bnd j (CD.deepLeft j) (List.mem_of_head? (CD.ddsVerts_head j))
  have hDeepRightBnd : ∀ j : Fin CD.R,
      onlineDeepVKeyOf D env.p env.c.d (CD.deepRight j) ∈ env.tauBnd.toList := fun j =>
    hAutoDom.corridor_tau_bnd j (CD.deepRight j) (List.mem_of_getLast? (CD.ddsVerts_last j))
  have hCoreInSigs : ∀ j : Fin CD.R, DPState.ofShellSig (CD.core_sig j) ∈ env.sigs.toList := by
    intro j
    rw [hwf.sigs_eq]
    have hxb : (CD.core_sig j).xb ≤ 2 := by rw [CD.core_xb_eq j]; exact Nat.min_le_right _ _
    obtain ⟨h12, hN, hL, _⟩ := hAutoDom.core_sig_bounds j
    exact mem_buildSigmas env.p (DPState.ofShellSig (CD.core_sig j)) hxb h12 hN (fun his => by
      obtain ⟨hg0, hgLR, _, _, _, _⟩ := hL his
      have haNe : env.p.a ≠ 0 := by
        intro ha0
        have ha0c : (materializeK4SliceCert env pi1 entries).a = 0 := by
          change env.c.a = 0; omega
        have hfls : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0c j
        change (CD.core_sig j).isLp = true at his
        exact absurd his (by simp [hfls])
      exact ⟨haNe, hg0, hgLR⟩)
  have hD1Prune_xb0 : ∀ j : Fin CD.R, env.isD1Prune = true → (CD.core_sig j).xb = 0 := by
    intro j hpr
    have hd1 : env.c.d = 1 := by
      rw [hEx.2.2.2.1] at hpr; simp only [Bool.and_eq_true, beq_iff_eq] at hpr; omega
    have hdd0 : (ddsFaces D).card = 0 :=
      ddsFaces_card_eq_zero_of_d1 D (by have := hMatch.d_eq; change deepCount D = env.c.d at this; omega)
    have hlen0 : (CD.ddsChain j).length = 0 := by
      have hperm := CD.dds_perm.length_eq
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map, Finset.length_toList, hdd0] at hperm
      have hle : (CD.ddsChain j).length ≤ ((List.finRange CD.R).map fun j' => (CD.ddsChain j').length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      omega
    rw [CD.core_xb_eq j, hlen0]; rfl
  have hCutPairZeroAll0 : ∀ (pos : Fin (materializeK4SliceCert env pi1 entries).B0),
      env.c.e1 = 0 ∧ env.c.e2 = 0 ∧ env.c.a = 0 → cutPairAt E pos = (false, false) := by
    intro pos ⟨he1, he2, ha0⟩
    have hcnt := cutBit_count_eq CD
    change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt
    have h0 : ∀ i, E.cutBit i = false := fun i => by
      cases hb : E.cutBit i with
      | false => rfl
      | true =>
        have hm : i ∈ Finset.univ.filter (fun x => E.cutBit x = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
        have hc0 : (Finset.univ.filter (fun x => E.cutBit x = true)).card = 0 := by omega
        rw [Finset.card_eq_zero.mp hc0] at hm; exact (Finset.notMem_empty i hm).elim
    simp [cutPairAt, h0]
  have hPairInValid : ∀ (pos : Fin (materializeK4SliceCert env pi1 entries).B0),
      (env.c.e1 + env.c.e2 = 1 → env.c.a = 0 → cutPairAt E pos ≠ (true, true)) →
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos) ∈
        (if env.c.e1 + env.c.e2 == 1 && env.c.a == 0 then #[(0, 0), (0, 1), (1, 0)]
         else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs env.c.e1 env.c.e2 env.c.a).toList := by
    intro pos hne11
    by_cases h1 : (env.c.e1 + env.c.e2 == 1 && env.c.a == 0) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hne := hne11 h1.1 h1.2
      rcases hp : cutPairAt E pos with ⟨a, b⟩
      cases a <;> cases b <;> first | exact (hne hp).elim | simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hrt := pairToCutPair_getD_pairIdxOf_of_excised hwf CD pos
      have hlt := pairIdxOf_lt_nP hwf (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))
      rw [← hwf.pairs_eq]
      have hltSz : pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos)) < env.c.pairs.size := by
        rw [← hwf.nP_eq]; exact hlt
      have hPair01 : ∀ p : Nat × Nat, p ∈ env.c.pairs.toList →
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairToCutPair p) = p := by
        intro p hp; rw [hwf.pairs_eq] at hp
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs at hp
        split_ifs at hp <;> (simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
      have hMemG : env.c.pairs.getD (pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))) (0, 0) ∈
          env.c.pairs.toList := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltSz, Option.getD_some]
        exact Array.getElem_mem_toList hltSz
      have hEq : env.c.pairs.getD (pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos))) (0, 0) =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E pos) := by
        rw [← hPair01 _ hMemG]; exact congrArg DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair hrt
      rwa [← hEq]
  refine {
    pTau_eq := rfl
    X_eq := rfl
    Y_eq := rfl
    Z_eq := rfl
    pTau_sz_eq_X := by change env.certPTau.size = env.certX.size; rw [hwf.pTau_sz, hwf.x_sz]
    pTau_sz_eq_Y := by change env.certPTau.size = env.certY.size; rw [hwf.pTau_sz, hwf.y_sz]
    psiBlocks_eq := rfl
    isD1Prune_false := fun hdGt => by
      rw [hEx.2.2.2.1]; simp [beq_false_of_ne (show sl.d ≠ 1 by change 1 < env.c.d at hdGt; omega)]
    a3Ear2_fac_faceSlots_empty := fun hFac s1 s2 tau orient gT gM ck pL pR => by
      dsimp only [onlineAutomatonSchema]; simp [hFac]
    tauAll_eq_imp_eq := fun i j hi hj hEq =>
      hTauInj i j (by change i < env.certPTau.size at hi; rwa [hwf.pTau_sz] at hi)
        (by change j < env.certPTau.size at hj; rwa [hwf.pTau_sz] at hj) hEq
    condC_mem := fun hNoIc v hv => by
      rw [hTauGet v hv]; exact hAutoDom.condC_domain hNoIc v hv
    intCore_mem := fun hIc => by
      obtain ⟨r, e, hrMem, hrFv, hNotExcl, hVerts, hDddEq, hmTau⟩ := hAutoDom.intCore_domain hIc
      refine ⟨r.toIntCoreTuple, r, hrFv, hrMem, rfl, hrFv, ?_, ?_, ?_, ?_, ?_, hNotExcl⟩
      · exact hDddEq.trans (List.Perm.of_eq (List.map_congr_left fun f hf =>
          (schemaFaceIdxOf_ddd_eq_onlineDddSlotOf CD P hTau (Finset.mem_toList.mp hf)).symm))
      · intro i hi
        refine ⟨(e ⟨i, hi⟩).val, (e ⟨i, hi⟩).property, ?_, (hVerts ⟨i, hi⟩).2.1, (hVerts ⟨i, hi⟩).2.2⟩
        rw [hTauGet _ (e ⟨i, hi⟩).property]; exact (hVerts ⟨i, hi⟩).1
      · have hIdxEq : ∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
            env.tauAll.toList.idxOf (r.taus.getD i.val default) = P.tauOf (e i).val := fun i => by
          rw [(hVerts i).1, hTau]; rfl
        have hSumL :
            (∑ i ∈ Finset.range (materializeK4SliceCert env pi1 entries).d,
              (((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD
                    (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ)) /
                  ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi +
                (r.tVec.getD i 0 : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).X.getD
                    (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
                2 * (r.bVec.getD i 0 : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).Y.getD
                    (env.tauAll.toList.idxOf (r.taus.getD i default)) 0 : ℝ) / (S : ℝ)) +
                ((evalN23Term (materializeK4SliceCert env pi1 entries).mu2Lo
                    (materializeK4SliceCert env pi1 entries).mu2Hi
                    (materializeK4SliceCert env pi1 entries).mu3Lo
                    (materializeK4SliceCert env pi1 entries).mu3Hi
                    (r.tVec.getD i 0) (r.bVec.getD i 0) : Int) : ℝ) / (S : ℝ))) =
            ∑ i : Fin (materializeK4SliceCert env pi1 entries).d,
              (((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD (P.tauOf (e i).val) 0 : ℝ)) /
                  ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi +
                (deepDssCount D (e i).val : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).X.getD (P.tauOf (e i).val) 0 : ℝ) / (S : ℝ)) +
                2 * (deepBranchCount D (e i).val : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).Y.getD (P.tauOf (e i).val) 0 : ℝ) / (S : ℝ)) +
                ((evalN23Term (materializeK4SliceCert env pi1 entries).mu2Lo
                    (materializeK4SliceCert env pi1 entries).mu2Hi
                    (materializeK4SliceCert env pi1 entries).mu3Lo
                    (materializeK4SliceCert env pi1 entries).mu3Hi
                    (deepDssCount D (e i).val) (deepBranchCount D (e i).val) : Int) : ℝ) / (S : ℝ)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hIdxEq i, (hVerts i).2.1, (hVerts i).2.2]
        rw [hSumL]
        have hBi : ∑ i : Fin (materializeK4SliceCert env pi1 entries).d,
            (((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD (P.tauOf (e i).val) 0 : ℝ)) /
                ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi +
              (deepDssCount D (e i).val : ℝ) *
                (((materializeK4SliceCert env pi1 entries).X.getD (P.tauOf (e i).val) 0 : ℝ) / (S : ℝ)) +
              2 * (deepBranchCount D (e i).val : ℝ) *
                (((materializeK4SliceCert env pi1 entries).Y.getD (P.tauOf (e i).val) 0 : ℝ) / (S : ℝ)) +
              ((evalN23Term (materializeK4SliceCert env pi1 entries).mu2Lo
                  (materializeK4SliceCert env pi1 entries).mu2Hi
                  (materializeK4SliceCert env pi1 entries).mu3Lo
                  (materializeK4SliceCert env pi1 entries).mu3Hi
                  (deepDssCount D (e i).val) (deepBranchCount D (e i).val) : Int) : ℝ) / (S : ℝ)) =
            ∑ v ∈ DeepSites D,
              (((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD (P.tauOf v) 0 : ℝ)) /
                  ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi +
                (deepDssCount D v : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
                2 * (deepBranchCount D v : ℝ) *
                  (((materializeK4SliceCert env pi1 entries).Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
                ((evalN23Term (materializeK4SliceCert env pi1 entries).mu2Lo
                    (materializeK4SliceCert env pi1 entries).mu2Hi
                    (materializeK4SliceCert env pi1 entries).mu3Lo
                    (materializeK4SliceCert env pi1 entries).mu3Hi
                    (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) := by
          rw [← Finset.sum_coe_sort (DeepSites D)]
          exact Equiv.sum_comp e (fun v : DeepSites D =>
            ((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD (P.tauOf v.val) 0 : ℝ)) /
                ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi +
              (deepDssCount D v.val : ℝ) *
                (((materializeK4SliceCert env pi1 entries).X.getD (P.tauOf v.val) 0 : ℝ) / (S : ℝ)) +
              2 * (deepBranchCount D v.val : ℝ) *
                (((materializeK4SliceCert env pi1 entries).Y.getD (P.tauOf v.val) 0 : ℝ) / (S : ℝ)) +
              ((evalN23Term (materializeK4SliceCert env pi1 entries).mu2Lo
                  (materializeK4SliceCert env pi1 entries).mu2Hi
                  (materializeK4SliceCert env pi1 entries).mu3Lo
                  (materializeK4SliceCert env pi1 entries).mu3Hi
                  (deepDssCount D v.val) (deepBranchCount D v.val) : Int) : ℝ) / (S : ℝ))
        rw [hBi, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hPsum : (∑ v ∈ DeepSites D,
            ((-2 * ((materializeK4SliceCert env pi1 entries).pTau.getD (P.tauOf v) 0 : ℝ)) /
              ((materializeK4SliceCert env pi1 entries).den : ℝ)) * Real.pi) =
            -2 * Real.pi * ∑ v ∈ DeepSites D, (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P).p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [buildK4GlobalDualWeights_p_deep D (materializeK4SliceCert env pi1 entries) P hv]
          ring
        rw [hPsum]; ring
      · intro i hi ti hti hEq
        have hti' : ti < env.tauAll.size := by change ti < env.certPTau.size at hti; rwa [hwf.pTau_sz] at hti
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hti', Option.getD_some] at hEq
        rw [← hEq]
        exact List.Nodup.idxOf_getElem hNdTau ti (by simpa using hti')
      · intro hm v hv isXb0 hle
        rw [hTau]
        exact hmTau hm v hv isXb0 hle
    a1_in_items := k4OnlineCorridorDomain_a1 hcache hinit D E P hTau CD hMatch hNoLeafInNonLp.1 hAutoDom
    a2_xb0_in_items := fun j hxb0 => by
      refine ⟨?_, pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.stepStartPos j)⟩
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb0Items
      rw [List.mem_flatMap]
      refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
      simp only [DPState.ofShellSig, hxb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨CD.gbNext j, (hAutoDom.gb_in_gbs j).2, ?_⟩
      have hgbN : ((env.c.a == 1) && (CD.core_sig j).isLp && (CD.gbNext j == 3)) = false := by
        cases his : (CD.core_sig j).isLp with
        | false => simp
        | true => simp [beq_false_of_ne ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.2.2]
      simp only [hgbN, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨env.tauAll.getD (P.tauOf (CD.deepLeft j)) default, ?_, ?_⟩
      · rw [List.mem_filter, hTauGet _ (CD.deepLeft_mem j)]
        exact ⟨hDeepLeftBnd j, isActiveTau_of_mem_tauAll hinit (hAutoDom.deep_tau_mem _ (CD.deepLeft_mem j))⟩
      · refine ⟨pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E (CD.stepStartPos j))),
          List.mem_range.mpr (pairIdxOf_lt_nP hwf _), List.mem_map.mpr ?_⟩
        exact ⟨corridorPbIn CD j, corridorPb_mem_pbList env _ (fun h => by
          unfold corridorPbIn; simp [show (materializeK4SliceCert env pi1 entries).useN3 = false from h]), rfl⟩
    a2_xb1_in_items := fun j hxb1 => by
      refine ⟨?_, pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.stepStartPos j)⟩
      have hNotPrune : env.isD1Prune = false := by
        cases hpr : env.isD1Prune with
        | false => rfl
        | true => have := hD1Prune_xb0 j hpr; omega
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1Items
      simp only [hNotPrune, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
      simp only [DPState.ofShellSig, hxb1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨CD.gbNext j, (hAutoDom.gb_in_gbs j).2, ?_⟩
      have hgbN : ((env.c.a == 1) && (CD.core_sig j).isLp && (CD.gbNext j == 3)) = false := by
        cases his : (CD.core_sig j).isLp with
        | false => simp
        | true => simp [beq_false_of_ne ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.2.2]
      simp only [hgbN, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨env.tauAll.getD (P.tauOf (CD.deepLeft j)) default,
        by rw [hTauGet _ (CD.deepLeft_mem j)]; exact hDeepLeftBnd j, ?_⟩
      refine ⟨env.tauAll.getD (P.tauOf (CD.deepRight j)) default,
        by rw [hTauGet _ (CD.deepRight_mem j)]; exact hDeepRightBnd j, ?_⟩
      refine ⟨pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E (CD.stepStartPos j))),
        List.mem_range.mpr (pairIdxOf_lt_nP hwf _), List.mem_map.mpr ?_⟩
      exact ⟨corridorPbIn CD j, corridorPb_mem_pbList env _ (fun h => by
        unfold corridorPbIn; simp [show (materializeK4SliceCert env pi1 entries).useN3 = false from h]), rfl⟩
    a2_psi_in_items := fun j hxb2 => by
      have hdGe1 : 1 ≤ env.c.d := by
        have hhd := hwf.hdr_ok
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hhd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhd
        omega
      have hdGt : 1 < env.c.d := by
        by_contra hle
        have hd1 : env.c.d = 1 := by omega
        have hdd0 : (ddsFaces D).card = 0 :=
          ddsFaces_card_eq_zero_of_d1 D (by
            have := hMatch.d_eq; change deepCount D = env.c.d at this; omega)
        have hlen0 : (CD.ddsChain j).length = 0 := by
          have hperm := CD.dds_perm.length_eq
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map, Finset.length_toList, hdd0] at hperm
          have hle' : (CD.ddsChain j).length ≤ ((List.finRange CD.R).map fun j' => (CD.ddsChain j').length).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          omega
        have := CD.core_xb_eq j; rw [hlen0] at this; omega
      have hNotPrune : env.isD1Prune = false := by
        rw [hEx.2.2.2.1]; simp [beq_false_of_ne (show sl.d ≠ 1 by omega)]
      have hVertBnd : ∀ v ∈ CD.ddsVerts j,
          P.tauOf v < env.c.nT ∧
          env.tauBnd.getD (P.tauOf v) default = env.tauAll.getD (P.tauOf v) default := fun v hv => by
        rw [hTau]
        exact onlineDeepTauOf_in_tauBnd hinit hwf D hdGt v (hAutoDom.corridor_tau_bnd j v hv)
      refine ⟨?_, hVertBnd, pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.stepStartPos j)⟩
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems
      simp only [hNotPrune, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
      simp only [DPState.ofShellSig, hxb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨CD.gbNext j, (hAutoDom.gb_in_gbs j).2, ?_⟩
      have hgbN : ((env.c.a == 1) && (CD.core_sig j).isLp && (CD.gbNext j == 3)) = false := by
        cases his : (CD.core_sig j).isLp with
        | false => simp
        | true => simp [beq_false_of_ne ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.2.2]
      simp only [hgbN, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨P.tauOf (CD.deepLeft j),
        List.mem_range.mpr (hVertBnd _ (List.mem_of_head? (CD.ddsVerts_head j))).1, ?_⟩
      refine ⟨P.tauOf (CD.deepRight j),
        List.mem_range.mpr (hVertBnd _ (List.mem_of_getLast? (CD.ddsVerts_last j))).1, ?_⟩
      refine ⟨pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E (CD.stepStartPos j))),
        List.mem_range.mpr (pairIdxOf_lt_nP hwf _), List.mem_map.mpr ?_⟩
      exact ⟨corridorPbIn CD j, corridorPb_mem_pbList env _ (fun h => by
        unfold corridorPbIn; simp [show (materializeK4SliceCert env pi1 entries).useN3 = false from h]), rfl⟩
    a3_in_items := fun j => by
      have hSb := hAutoDom.step_bounds j
      have hPbOut : corridorPbOut CD j ∈ env.pbList :=
        corridorPb_mem_pbList env _ (fun h => by
          unfold corridorPbOut; simp [show (materializeK4SliceCert env pi1 entries).useN3 = false from h])
      have hTauR_act : env.tauAll.getD (P.tauOf (CD.deepRight j)) default ∈
          env.tauBnd.toList.filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau env.p env.activeTaus) := by
        rw [List.mem_filter, hTauGet _ (CD.deepRight_mem j)]
        exact ⟨hDeepRightBnd j, isActiveTau_of_mem_tauAll hinit (hAutoDom.deep_tau_mem _ (CD.deepRight_mem j))⟩
      have hPrune1 : (env.isD1Prune && ((DPState.ofShellSig (CD.core_sig j)).xb != 0)) = false := by
        cases hpr : env.isD1Prune with
        | false => rfl
        | true => simp [hD1Prune_xb0 j hpr, DPState.ofShellSig]
      have hPrune2 : (env.isD1Prune && ((DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).xb != 0)) = false := by
        cases hpr : env.isD1Prune with
        | false => rfl
        | true =>
          have h0 := hD1Prune_xb0 (finRotate CD.R j) hpr
          simp only [DPState.ofShellSig, h0]; rfl
      cases hst : CD.step j with
      | directSSO fSso =>
        rw [hst] at hSb; dsimp only at hSb ⊢
        refine ⟨?_, pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.stepStartPos j)⟩
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Items
        rw [List.mem_flatMap]
        refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
        simp only [hPrune1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨DPState.ofShellSig (CD.core_sig (finRotate CD.R j)), hCoreInSigs (finRotate CD.R j), ?_⟩
        have hNotBothLp : ((env.c.a == 1) && (CD.core_sig j).isLp && (CD.core_sig (finRotate CD.R j)).isLp) = false := by
          by_cases ha1 : env.c.a = 1
          · cases h1 : (CD.core_sig j).isLp <;> cases h2 : (CD.core_sig (finRotate CD.R j)).isLp
            · simp
            · simp
            · simp
            · exact (hSb ha1 ⟨h1, h2⟩).elim
          · simp [beq_false_of_ne ha1]
        have hNot00 : (env.c.no00 && !(CD.core_sig j).isLp && !(CD.core_sig (finRotate CD.R j)).isLp &&
            ((CD.core_sig j).xb == 0) && ((CD.core_sig (finRotate CD.R j)).xb == 0) &&
            ((CD.core_sig j).g == 0) && ((CD.core_sig (finRotate CD.R j)).g == 0)) = false := by
          by_cases hn0 : env.c.no00 = true
          · have hG := CD.no00_guard hn0 j (by simp [hst, K4CorridorStep.isDirectSSO])
            by_contra hT
            have hT' : (env.c.no00 && !(CD.core_sig j).isLp && !(CD.core_sig (finRotate CD.R j)).isLp &&
                ((CD.core_sig j).xb == 0) && ((CD.core_sig (finRotate CD.R j)).xb == 0) &&
                ((CD.core_sig j).g == 0) && ((CD.core_sig (finRotate CD.R j)).g == 0)) = true :=
              Bool.eq_true_of_not_eq_false hT
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hT'
            exact hG ⟨hT'.1.1.1.1.1.2, hT'.1.1.1.1.2, hT'.1.1.1.2, hT'.1.1.2, hT'.1.2, hT'.2⟩
          · simp [Bool.eq_false_iff.mpr hn0]
        have hSkip : ((env.isD1Prune && ((DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).xb != 0)) ||
            ((env.c.a == 1) && (DPState.ofShellSig (CD.core_sig j)).isLp &&
              (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).isLp) ||
            (env.c.no00 && !(DPState.ofShellSig (CD.core_sig j)).isLp &&
              !(DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).isLp &&
              ((DPState.ofShellSig (CD.core_sig j)).xb == 0) &&
              ((DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).xb == 0) &&
              ((DPState.ofShellSig (CD.core_sig j)).g == 0) &&
              ((DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).g == 0))) = false := by
          simp only [Bool.or_eq_false_iff, hPrune2]; exact ⟨⟨trivial, hNotBothLp⟩, hNot00⟩
        simp only [hSkip, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨env.tauAll.getD (P.tauOf (CD.deepRight j)) default, hTauR_act, ?_⟩
        refine ⟨pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E (CD.stepStartPos j))),
          List.mem_range.mpr (pairIdxOf_lt_nP hwf _), List.mem_map.mpr ⟨corridorPbOut CD j, hPbOut, rfl⟩⟩
      | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        rw [hst] at hSb; dsimp only at hSb ⊢
        have hS1Pos : 0 < CD.sCount := by
          rw [← CD.singlePocket_count_eq]
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isSinglePocket]⟩)
        have hAllowS1 : env.c.allowS1 = true := by
          cases ha : env.c.allowS1 with
          | true => rfl
          | false => have := hGuards.allowS1_false ha; omega
        refine ⟨hAllowS1, ?_⟩
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarItems
        simp only [hAllowS1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
        simp only [hPrune1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨DPState.ofShellSig (CD.core_sig (finRotate CD.R j)), hCoreInSigs (finRotate CD.R j), ?_⟩
        have hNotBothLp : ((env.c.a == 1) && (CD.core_sig j).isLp && (CD.core_sig (finRotate CD.R j)).isLp) = false := by
          by_cases ha1 : env.c.a = 1
          · cases h1 : (CD.core_sig j).isLp <;> cases h2 : (CD.core_sig (finRotate CD.R j)).isLp
            · simp
            · simp
            · simp
            · exact (hSb.1 ha1 ⟨h1, h2⟩).elim
          · simp [beq_false_of_ne ha1]
        have hSkip : ((env.isD1Prune && ((DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).xb != 0)) ||
            ((env.c.a == 1) && (DPState.ofShellSig (CD.core_sig j)).isLp &&
              (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).isLp)) = false := by
          simp only [Bool.or_eq_false_iff, hPrune2]; exact ⟨trivial, hNotBothLp⟩
        simp only [hSkip, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        set s1 := DPState.ofShellSig (CD.core_sig j)
        set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
        set tipS := DPState.ofShellSig tipSig
        have hTipMem : tipS ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarTipsOf env s1 s2 := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarTipsOf
          by_cases ha1 : (env.c.a == 1) = true
          · simp only [ha1, ↓reduceIte, List.mem_append]
            cases his : tipSig.isLp
            · left
              obtain ⟨hgLe, hgL0, hgR0, _, _⟩ := hSb.2.2.1 his
              rw [List.mem_map]
              refine ⟨tipSig.g, List.mem_range.mpr (by omega), ?_⟩
              simp [tipS, DPState.ofShellSig, his, hSb.2.1, hgL0, hgR0]
            · right
              obtain ⟨_, hg0, hgLR, _, hn1, hn2, hS1b, _⟩ := hSb.2.2.2 his
              have hN12 : (s1.isLp || s2.isLp) = false := by
                simp only [s1, s2, DPState.ofShellSig, Bool.eq_false_iff.mpr hn1, Bool.eq_false_iff.mpr hn2]; rfl
              simp only [hN12, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
              refine ⟨tipSig.gL, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
              refine ⟨tipSig.gR, List.mem_range.mpr (by omega), ?_⟩
              have hGuardF : (decide (1 + tipSig.gL + tipSig.gR > env.p.s1gMax + 1) &&
                  (env.c.e1 == 0) && (env.c.e2 == 0)) = false := by
                by_cases he1 : env.c.e1 = 0 <;> by_cases he2 : env.c.e2 = 0
                · have := hS1b he1 he2; simp [he1, he2]; omega
                · simp [beq_false_of_ne he2]
                · simp [beq_false_of_ne he1]
                · simp [beq_false_of_ne he1]
              simp only [hGuardF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
              simp [tipS, DPState.ofShellSig, his, hSb.2.1, hg0]
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
            have ha0 : env.c.a = 0 := by
              have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); omega
            have hSL := CD.step_len_ok j; rw [hst] at hSL
            have his : tipSig.isLp = false := hSL.2.2 ha0
            obtain ⟨hgLe, hgL0, hgR0, hReg, _⟩ := hSb.2.2.1 his
            refine ⟨tipSig.g, List.mem_range.mpr (by omega), ?_⟩
            have hRegF : ((env.p.reg == 0) && decide (tipSig.g < 1)) = false := by
              by_cases hr : env.p.reg = 0
              · have := hReg ha0 hr; simp [hr]; omega
              · simp [beq_false_of_ne hr]
            simp only [hRegF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
            simp [tipS, DPState.ofShellSig, his, hSb.2.1, hgL0, hgR0]
        refine ⟨tipS, hTipMem, ?_⟩
        set ck := fanB.map fun i => blockCutKind (E.blocks i)
        set pL := cutPairAt E (CD.stepStartPos j)
        set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        have hNdFan : fanB.Nodup := by
          have := (bnds_cyclic_nodup CD j).2; rwa [hst] at this
        obtain ⟨hc1, hc2⟩ := fanB_nodup_and_cutCounts CD fanB hNdFan
        have hSL := CD.step_len_ok j; rw [hst] at hSL
        have hEndRot : (finRotate _)^[fanB.length] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
          have := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.coreStartPos_next CD j; simpa [hst, K4CorridorStep.fanBnds] using this
        have hGetFan : ∀ t (ht : t < fanB.length), fanB[t]'ht = (finRotate _)^[t] (CD.stepStartPos j) := fun t ht => by
          have := stepFanBnds_getElem CD j t (by simpa [hst, K4CorridorStep.fanBnds] using ht)
          simpa [hst, K4CorridorStep.fanBnds] using this
        have hPatMem : cutPatFromKinds tipS.isLp tipS.gL ck pL pR ∈
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tipS).2.2.2.2.1.toList := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf
          by_cases ha1 : (env.c.a == 1) = true
          · simp only [ha1, ↓reduceIte]
            have hLp := sooFanLp_lengths tipS s1.gbR s2.gbL
            cases hsp : sooFanLp tipS s1.gbR s2.gbL with
            | mk fFan rest =>
              rcases rest with ⟨bsL, padOpt, bsR⟩
              rw [hsp] at hLp; dsimp only at hLp ⊢
              cases his : tipS.isLp
              · simp only [his, Bool.false_eq_true, ↓reduceIte] at hLp
                obtain ⟨rfl, hbsL, _, _, _, _⟩ := hLp
                dsimp only; rw [hbsL]
                have his' : tipSig.isLp = false := his
                have hlen : ck.length = tipS.g := by
                  simp only [ck, List.length_map, hSL.1, K4ShellSig.fanBlocks, his', Bool.false_eq_true, ↓reduceIte]
                  rfl
                have hgL0 : tipS.gL = 0 := (hSb.2.2.1 his').2.1
                rw [hgL0]
                refine cutPatFromKinds_mem_expandNormPats tipS.g env.c.e1 env.c.e2 1 ck pL pR hlen hc1 hc2 ?_ ?_
                · intro hg0
                  have hlen0 : fanB.length = 0 := by simp [ck] at hlen; omega
                  have hEqPos : CD.coreStartPos (finRotate CD.R j) = CD.stepStartPos j := by
                    rw [← hEndRot, hlen0]; rfl
                  have ha1' : env.c.a = 1 := beq_iff_eq.mp ha1
                  exact ⟨by simp only [pL, pR, hEqPos],
                    ha1' ▸ hPairInValid (CD.stepStartPos j) (fun _ ha0 => by omega)⟩
                · intro hgPos
                  have hNoLf : ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false := by
                    have h := hNoLeafInNonLp.2 j; rw [hst] at h; exact h his'
                  have h0lt : 0 < fanB.length := by simp [ck] at hlen; omega
                  have hg1lt : tipS.g - 1 < fanB.length := by simp [ck] at hlen; omega
                  have hpL2 : pL.2 = decide (ck.getD 0 .ord ≠ .ord) := by
                    have hget0 := hGetFan 0 h0lt; simp only [Function.iterate_zero_apply] at hget0
                    have hgd : ck.getD 0 .ord = blockCutKind (E.blocks (CD.stepStartPos j)) := by
                      rw [list_map_getD _ _ _ _ h0lt, hget0]
                    rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hget0 ▸ List.getElem_mem h0lt)
                  have hpR1 : pR.1 = decide (ck.getD (tipS.g - 1) .ord ≠ .ord) := by
                    have hgetL := hGetFan (tipS.g - 1) hg1lt
                    have hPrev : (finRotate _).symm (CD.coreStartPos (finRotate CD.R j)) = fanB[tipS.g - 1]'hg1lt := by
                      rw [hgetL, ← hEndRot, show fanB.length = (tipS.g - 1) + 1 by simp [ck] at hlen; omega,
                        Function.iterate_succ_apply', Equiv.symm_apply_apply]
                    have hgd : ck.getD (tipS.g - 1) .ord =
                        blockCutKind (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) := by
                      rw [list_map_getD _ _ _ _ hg1lt, ← hPrev]
                    rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hPrev ▸ List.getElem_mem hg1lt)
                  exact ⟨hpL2, hpR1, fun h000 => (Nat.one_ne_zero h000.2.2).elim,
                    fun _ ha0 => by have := beq_iff_eq.mp ha1; omega⟩
              · simp only [his, ↓reduceIte] at hLp
                obtain ⟨⟨bPad, rfl, _, _⟩, hbsL, hbsR, _, _, _, _⟩ := hLp
                dsimp only; rw [hbsL, hbsR]
                have his' : tipSig.isLp = true := his
                obtain ⟨_, _, _, hLenLtB0, _, _, _, hLfAt⟩ := hSb.2.2.2 his'
                have hLenLtB0' : tipS.gL + 1 + tipS.gR < (materializeK4SliceCert env pi1 entries).B0 := hLenLtB0
                have hlen : ck.length = tipS.gL + 1 + tipS.gR := by
                  simp only [ck, List.length_map, hSL.1, K4ShellSig.fanBlocks, his', ↓reduceIte,
                    tipS, DPState.ofShellSig]; omega
                have hlenFan : fanB.length = tipS.gL + 1 + tipS.gR := by simp [ck] at hlen; exact hlen
                have hglLt : tipS.gL < fanB.length := by omega
                have hLfBool : isLeafBlock (E.blocks (fanB.getD tipS.gL (CD.stepStartPos j))) = true :=
                  (Finset.mem_filter.mp hLfAt).2
                have hLfPos : fanB.getD tipS.gL (CD.stepStartPos j) = fanB[tipS.gL]'hglLt := by
                  simp [List.getD, List.getElem?_eq_getElem hglLt]
                have hLfBool' : isLeafBlock (E.blocks (fanB[tipS.gL]'hglLt)) = true := by
                  rwa [← hLfPos]
                have hLfOrd : ck.getD tipS.gL .ord = .ord := by
                  rw [list_map_getD _ _ _ _ hglLt]
                  exact blockCutKind_eq_ord_of_isLeaf hLfBool'
                have hLfUniq := leaf_at_unique_of_a_le_one CD haLe1 hLfBool'
                have hpL2 : pL.2 = if tipS.gL = 0 then true else decide (ck.getD 0 .ord ≠ .ord) := by
                  have h0lt : 0 < fanB.length := by omega
                  have hget0 := hGetFan 0 h0lt; simp only [Function.iterate_zero_apply] at hget0
                  by_cases hgL0 : tipS.gL = 0
                  · simp only [hgL0, ↓reduceIte]
                    change E.cutBit (CD.stepStartPos j) = true
                    rw [cutBit_eq_blockCutKind_or_leaf]
                    have h0eq : fanB[tipS.gL]'hglLt = CD.stepStartPos j := by
                      rw [← hget0]; congr 1
                    rw [h0eq] at hLfBool'
                    simp [hLfBool']
                  · simp only [hgL0, ↓reduceIte]
                    have hne0 : fanB[0]'h0lt ≠ fanB[tipS.gL]'hglLt := fun hEq =>
                      hgL0 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan) (a₁ := ⟨0, h0lt⟩) (a₂ := ⟨tipS.gL, hglLt⟩) hEq)
                        |> Eq.symm)
                    have hNotLf0 : isLeafBlock (E.blocks (CD.stepStartPos j)) = false := by
                      cases hb : isLeafBlock (E.blocks (CD.stepStartPos j)) with
                      | false => rfl
                      | true => exact (hne0 (by rw [hget0]; exact hLfUniq _ hb)).elim
                    have hgd0 : ck.getD 0 .ord = blockCutKind (E.blocks (CD.stepStartPos j)) := by
                      rw [list_map_getD _ _ _ _ h0lt, hget0]
                    change E.cutBit (CD.stepStartPos j) = _
                    rw [cutBit_eq_blockCutKind_or_leaf, hNotLf0, hgd0]; simp
                have hpR1 : pR.1 = if tipS.gR = 0 then true else decide (ck.getD (tipS.gL + tipS.gR) .ord ≠ .ord) := by
                  have hlastLt : tipS.gL + tipS.gR < fanB.length := by omega
                  have hgetL := hGetFan (tipS.gL + tipS.gR) hlastLt
                  have hPrev : (finRotate _).symm (CD.coreStartPos (finRotate CD.R j)) = fanB[tipS.gL + tipS.gR]'hlastLt := by
                    rw [hgetL, ← hEndRot, show fanB.length = (tipS.gL + tipS.gR) + 1 by omega,
                      Function.iterate_succ_apply', Equiv.symm_apply_apply]
                  by_cases hgR0 : tipS.gR = 0
                  · simp only [hgR0, ↓reduceIte]
                    change E.cutBit ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j))) = true
                    rw [cutBit_eq_blockCutKind_or_leaf]
                    have hLeq : fanB[tipS.gL]'hglLt = (finRotate _).symm (CD.coreStartPos (finRotate CD.R j)) := by
                      rw [hPrev]; congr 1; omega
                    rw [hLeq] at hLfBool'
                    rw [hLfBool']; simp
                  · simp only [hgR0, ↓reduceIte]
                    have hneL : fanB[tipS.gL + tipS.gR]'hlastLt ≠ fanB[tipS.gL]'hglLt := fun hEq =>
                      hgR0 (by
                        have hfi := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan)
                          (a₁ := ⟨tipS.gL + tipS.gR, hlastLt⟩) (a₂ := ⟨tipS.gL, hglLt⟩) hEq)
                        dsimp only at hfi; omega)
                    have hNotLfL : isLeafBlock (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) = false := by
                      cases hb : isLeafBlock (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) with
                      | false => rfl
                      | true => exact (hneL (by rw [← hPrev]; exact hLfUniq _ hb)).elim
                    have hgdL : ck.getD (tipS.gL + tipS.gR) .ord =
                        blockCutKind (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) := by
                      rw [list_map_getD _ _ _ _ hlastLt, ← hPrev]
                    change E.cutBit ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j))) = _
                    rw [cutBit_eq_blockCutKind_or_leaf, hNotLfL, hgdL]; simp
                have hZeroOut : env.c.e1 + env.c.e2 = 0 → pL.1 = false ∧ pR.2 = false := by
                  intro hz
                  have hcnt := cutBit_count_eq CD; change _ = env.c.e1 + env.c.e2 + env.c.a at hcnt
                  have ha1' : env.c.a = 1 := beq_iff_eq.mp ha1
                  have hcard1 : (Finset.univ.filter (fun x => E.cutBit x = true)).card = 1 := by omega
                  have hLfCut : E.cutBit (fanB[tipS.gL]'hglLt) = true := by
                    rw [cutBit_eq_blockCutKind_or_leaf, ← hLfPos, hLfBool]; simp
                  have hUniqueCut : ∀ x, E.cutBit x = true → x = fanB[tipS.gL]'hglLt := by
                    intro x hx; by_contra hne
                    have hsub : ({x, fanB[tipS.gL]'hglLt} : Finset _) ⊆
                        Finset.univ.filter (fun y => E.cutBit y = true) := by
                      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                      rcases hy with rfl | rfl; exact hx; exact hLfCut
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_pair hne, hcard1] at hc; omega
                  have hLfEqRot := hGetFan tipS.gL hglLt
                  have hNotPrev : (finRotate _).symm (CD.stepStartPos j) ≠ fanB[tipS.gL]'hglLt := by
                    intro hEq; rw [hLfEqRot] at hEq
                    have h1 := congrArg (finRotate _) hEq
                    rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' (finRotate _)] at h1
                    have hv := congrArg Fin.val h1; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
                    have hsLt := (CD.stepStartPos j).isLt
                    by_cases hsum : (CD.stepStartPos j).val + (tipS.gL + 1) < (materializeK4SliceCert env pi1 entries).B0
                    · rw [Nat.mod_eq_of_lt hsum] at hv; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
                  have hNotNext : CD.coreStartPos (finRotate CD.R j) ≠ fanB[tipS.gL]'hglLt := by
                    intro hEq; rw [hLfEqRot, ← hEndRot, hlenFan] at hEq
                    have hv := congrArg Fin.val hEq
                    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
                    have hsLt := (CD.stepStartPos j).isLt
                    by_cases h1 : (CD.stepStartPos j).val + (tipS.gL + 1 + tipS.gR) < (materializeK4SliceCert env pi1 entries).B0 <;>
                      by_cases h2 : (CD.stepStartPos j).val + tipS.gL < (materializeK4SliceCert env pi1 entries).B0
                    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
                    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
                  refine ⟨?_, ?_⟩
                  · change E.cutBit ((finRotate _).symm (CD.stepStartPos j)) = false
                    cases hb : E.cutBit ((finRotate _).symm (CD.stepStartPos j)) with
                    | false => rfl
                    | true => exact (hNotPrev (hUniqueCut _ hb)).elim
                  · change E.cutBit (CD.coreStartPos (finRotate CD.R j)) = false
                    cases hb : E.cutBit (CD.coreStartPos (finRotate CD.R j)) with
                    | false => rfl
                    | true => exact (hNotNext (hUniqueCut _ hb)).elim
                exact cutPatFromKinds_mem_expandLpPats tipS.gL tipS.gR env.c.e1 env.c.e2 ck pL pR
                  hlen hLfOrd hc1 hc2 hpL2 hpR1 hZeroOut
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
            have ha0 : (materializeK4SliceCert env pi1 entries).a = 0 := by
              have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); change env.c.a = 0; omega
            have his : tipS.isLp = false := hSL.2.2 ha0
            have his' : tipSig.isLp = false := his
            have hEar := buildEar1StdShape_lengths env.p s1 s2 tipS.g
            rw [hEar.2.1]
            have hlen : ck.length = tipS.g := by
              simp only [ck, List.length_map, hSL.1, K4ShellSig.fanBlocks, his', Bool.false_eq_true, ↓reduceIte]; rfl
            have hgL0 : tipS.gL = 0 := (hSb.2.2.1 his').2.1
            rw [his, hgL0]
            refine cutPatFromKinds_mem_expandNormPats tipS.g env.c.e1 env.c.e2 0 ck pL pR hlen hc1 hc2 ?_ ?_
            · intro hg0
              have hlen0 : fanB.length = 0 := by simp [ck] at hlen; omega
              have hEqPos : CD.coreStartPos (finRotate CD.R j) = CD.stepStartPos j := by
                rw [← hEndRot, hlen0]; rfl
              have ha0' : env.c.a = 0 := ha0
              exact ⟨by simp only [pL, pR, hEqPos],
                ha0' ▸ hPairInValid (CD.stepStartPos j) (fun h1 ha0'' => ((hSb.2.2.1 his').2.2.2.2 h1 ha0'').1 hg0)⟩
            · intro hgPos
              have hNoLf : ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false := by
                have h := hNoLeafInNonLp.2 j; rw [hst] at h; exact h his'
              have h0lt : 0 < fanB.length := by simp [ck] at hlen; omega
              have hg1lt : tipS.g - 1 < fanB.length := by simp [ck] at hlen; omega
              have hpL2 : pL.2 = decide (ck.getD 0 .ord ≠ .ord) := by
                have hget0 := hGetFan 0 h0lt; simp only [Function.iterate_zero_apply] at hget0
                have hgd : ck.getD 0 .ord = blockCutKind (E.blocks (CD.stepStartPos j)) := by
                  rw [list_map_getD _ _ _ _ h0lt, hget0]
                rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hget0 ▸ List.getElem_mem h0lt)
              have hpR1 : pR.1 = decide (ck.getD (tipS.g - 1) .ord ≠ .ord) := by
                have hgetL := hGetFan (tipS.g - 1) hg1lt
                have hPrev : (finRotate _).symm (CD.coreStartPos (finRotate CD.R j)) = fanB[tipS.g - 1]'hg1lt := by
                  rw [hgetL, ← hEndRot, show fanB.length = (tipS.g - 1) + 1 by simp [ck] at hlen; omega,
                    Function.iterate_succ_apply', Equiv.symm_apply_apply]
                have hgd : ck.getD (tipS.g - 1) .ord =
                    blockCutKind (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) := by
                  rw [list_map_getD _ _ _ _ hg1lt, ← hPrev]
                rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hPrev ▸ List.getElem_mem hg1lt)
              exact ⟨hpL2, hpR1,
                fun h000 => ⟨hCutPairZeroAll0 (CD.stepStartPos j) ⟨h000.1, h000.2.1, ha0⟩,
                  hCutPairZeroAll0 (CD.coreStartPos (finRotate CD.R j)) ⟨h000.1, h000.2.1, ha0⟩⟩,
                fun h1 _ => ((hSb.2.2.1 his').2.2.2.2 h1 ha0).2 hgPos⟩
        exact ⟨cutPatFromKinds tipS.isLp tipS.gL ck pL pR, hPatMem,
          env.tauAll.getD (P.tauOf (CD.deepRight j)) default, hTauR_act,
            List.mem_map.mpr ⟨corridorPbOut CD j, hPbOut, rfl⟩⟩
      | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
        rw [hst] at hSb; dsimp only at hSb ⊢
        have hC2Pos : 0 < CD.c2Count := by
          rw [← CD.doublePocket_count_eq]
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
        have hMaxC2 : env.c.maxC2 = true := by
          cases hm : env.c.maxC2 with
          | true => rfl
          | false => have := hGuards.c2_zero hm; omega
        refine ⟨hMaxC2, ?_⟩
        obtain ⟨ha0, hgTLe, hgMLe, hgSumLe, hNoLf, hSing2, hFacB⟩ := hSb
        have hSL := CD.step_len_ok j; rw [hst] at hSL
        have hNdFan : fanB.Nodup := by
          have := (bnds_cyclic_nodup CD j).2; rwa [hst] at this
        obtain ⟨hc1, hc2⟩ := fanB_nodup_and_cutCounts CD fanB hNdFan
        have hEndRot : (finRotate _)^[fanB.length] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
          have := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.coreStartPos_next CD j; simpa [hst, K4CorridorStep.fanBnds] using this
        have hGetFan : ∀ t (ht : t < fanB.length), fanB[t]'ht = (finRotate _)^[t] (CD.stepStartPos j) := fun t ht => by
          have := stepFanBnds_getElem CD j t (by simpa [hst, K4CorridorStep.fanBnds] using ht)
          simpa [hst, K4CorridorStep.fanBnds] using this
        have h0lt : 0 < fanB.length := by omega
        have hl1lt : gT + gM - 1 < fanB.length := by omega
        set ck := fanB.map fun i => blockCutKind (E.blocks i)
        set cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
        set pL := cutPairAt E (CD.stepStartPos j)
        set pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        have hpL2Cb : pL.2 = cb.getD 0 false := by
          have hget0 := hGetFan 0 h0lt; simp only [Function.iterate_zero_apply] at hget0
          have hgd : cb.getD 0 false = decide (blockCutKind (E.blocks (CD.stepStartPos j)) ≠ .ord) := by
            simp [cb, List.getD, List.getElem?_eq_getElem h0lt, hget0]
          rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hget0 ▸ List.getElem_mem h0lt)
        have hpR1Cb : pR.1 = cb.getD (gT + gM - 1) false := by
          have hgetL := hGetFan (gT + gM - 1) hl1lt
          have hPrev : (finRotate _).symm (CD.coreStartPos (finRotate CD.R j)) = fanB[gT + gM - 1]'hl1lt := by
            rw [hgetL, ← hEndRot, show fanB.length = (gT + gM - 1) + 1 by omega,
              Function.iterate_succ_apply', Equiv.symm_apply_apply]
          have hgd : cb.getD (gT + gM - 1) false =
              decide (blockCutKind (E.blocks ((finRotate _).symm (CD.coreStartPos (finRotate CD.R j)))) ≠ .ord) := by
            rw [list_map_getD _ _ _ _ hl1lt, ← hPrev]
          rw [hgd]; exact no_leaf_in_nonLp_fan hNoLf _ (hPrev ▸ List.getElem_mem hl1lt)
        by_cases hFac : (env.p.factoredC6 == 1) = true
        · simp only [hFac, ↓reduceIte]
          obtain ⟨idx, hidx, hs1, hs2, hor, hgT', hgM', hpLi, hpRi, hWgt⟩ := hFacB (beq_iff_eq.mp hFac)
          refine ⟨idx, hidx, ?_, hs1, hs2, hor, hgT', hgM', ?_, ?_, hpL2Cb, hpR1Cb, hc1, hc2, ?_, hWgt⟩
          · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacItems
            rw [List.mem_flatMap]
            exact ⟨idx, List.mem_range.mpr hidx, List.mem_flatMap.mpr
              ⟨env.tauAll.getD (P.tauOf (CD.deepRight j)) default, hTauR_act,
                List.mem_map.mpr ⟨corridorPbOut CD j, hPbOut, rfl⟩⟩⟩
          · rw [hpLi]; exact pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.stepStartPos j)
          · rw [hpRi]; exact pairToCutPair_getD_pairIdxOf_of_excised hwf CD (CD.coreStartPos (finRotate CD.R j))
          · intro h1
            obtain ⟨hS1, hS2, hS3, hAdj⟩ := hSing2 h1
            refine ⟨fun hp1 => ⟨?_, ?_⟩, fun hp2 => ⟨?_, ?_, ?_⟩, hAdj⟩
            · cases hp2' : pL.2 with
              | false => rfl
              | true => exact (hS3 (Or.inl ⟨hp1, hp2'⟩)).elim
            · by_contra hne; exact hS1 ⟨hp1, by omega⟩
            · cases hp1' : pR.1 with
              | false => rfl
              | true => exact (hS3 (Or.inr ⟨hp1', hp2⟩)).elim
            · cases hp1' : pL.1 with
              | false => rfl
              | true => exact (hS2 ⟨hp2, Or.inl hp1'⟩).elim
            · by_contra hne; exact hS2 ⟨hp2, Or.inr (by omega)⟩
        · simp only [hFac, Bool.false_eq_true, ↓reduceIte]
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacItems
          have hNotSkip : (!env.c.maxC2 || (env.p.factoredC6 == 1)) = false := by simp [hMaxC2, hFac]
          simp only [hNotSkip, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          refine ⟨(DPState.ofShellSig (CD.core_sig j), DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
            orient, gT, gM), ?_, ?_⟩
          · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems
            simp only [hMaxC2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
            refine ⟨DPState.ofShellSig (CD.core_sig j), hCoreInSigs j, ?_⟩
            simp only [hPrune1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
            refine ⟨DPState.ofShellSig (CD.core_sig (finRotate CD.R j)), hCoreInSigs (finRotate CD.R j), ?_⟩
            simp only [hPrune2, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
            refine ⟨orient, by cases orient <;> simp, ?_⟩
            refine ⟨gT - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
            refine ⟨gM, List.mem_range.mpr ?_, by simp; omega⟩
            have h1g : 1 + (gT - 1) = gT := by omega
            rw [h1g]; split_ifs at hgSumLe ⊢ <;> omega
          · refine ⟨cutPatFromKinds false 0 ck pL pR, ?_,
              env.tauAll.getD (P.tauOf (CD.deepRight j)) default, hTauR_act,
                List.mem_map.mpr ⟨corridorPbOut CD j, hPbOut, rfl⟩⟩
            rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size]
            have hlen : ck.length = gT + gM := by simp [ck, hSL]
            have hpL2 : pL.2 = decide (ck.getD 0 .ord ≠ .ord) := by
              rw [hpL2Cb]; simp [cb, ck, List.getD, List.getElem?_eq_getElem h0lt]
            have hpR1 : pR.1 = decide (ck.getD (gT + gM - 1) .ord ≠ .ord) := by
              rw [hpR1Cb]; simp [cb, ck, List.getD, List.getElem?_eq_getElem hl1lt]
            refine cutPatFromKinds_mem_expandNormPats (gT + gM) env.c.e1 env.c.e2 0 ck pL pR hlen hc1 hc2
              (fun h0 => by omega) (fun _ => ⟨hpL2, hpR1,
                fun h000 => ⟨hCutPairZeroAll0 (CD.stepStartPos j) ⟨h000.1, h000.2.1, ha0⟩,
                  hCutPairZeroAll0 (CD.coreStartPos (finRotate CD.R j)) ⟨h000.1, h000.2.1, ha0⟩⟩,
                fun h1 _ => let h := hSing2 h1; ⟨h.1, h.2.1, h.2.2.1⟩⟩)
    dds_slots_aligned := hSlotAlign.1
    a1_slots_aligned := hSlotAlign.2.1
    step_slots_aligned := hSlotAlign.2.2
    padBlocks_perm := by
      have hEq : excisedLeafPadBlocks E = Finset.univ.filter fun i => isLeafBlock (E.blocks i) = true := by
        ext i; simp only [excisedLeafPadBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad isLeafBlock; cases E.blocks i <;> rfl
      rw [hEq]; exact CD.pads_perm
    a3_ear2_fac_zero_pads := fun j => by
      cases CD.step j <;> simp [K4CorridorStep.fanPads]
    a3_ear2_g_pos := fun j => by
      cases hst : CD.step j with
      | doublePocket _ _ _ gT gM hgT _ _ _ _ _ _ _ => omega
      | _ => trivial
    cert_allowS1_eq := rfl
    cert_maxC2_eq := rfl
  }

/-! ## Section 4: Dual Price Data, Pad Retagging, Slot Keys & `K4SchemaOracleCompat` -/

/-! ### 4A. Virtual-Pad Retagging of `K4CorridorDecomp` & `onlineWitnessDualPriceData` -/

theorem excisionBlockWithPad_cutBit {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (pp : PadParams) (i : Fin B0) :
    (excisedComplexWithPad E pp).cutBit i = E.cutBit i := by
  unfold K4ExcisedComplex.cutBit K4ExcisionBlock.isCut excisedComplexWithPad
  dsimp only
  cases E.blocks i <;> rfl

theorem excisedComplexWithPad_excisedLeafPadBlocks {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (pp : PadParams) :
    excisedLeafPadBlocks (excisedComplexWithPad E pp) = excisedLeafPadBlocks E := by
  ext i
  simp only [excisedLeafPadBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [excisedComplexWithPad, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad]
  cases E.blocks i <;> rfl

/-- Lift `CD: K4CorridorDecomp D cert E` to `excisedComplexWithPad E pp` while
preserving every corridor index, slot index, and `cutPairAt` identically. -/
def corridorDecompWithPad {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (pp : PadParams) :
    K4CorridorDecomp D cert (excisedComplexWithPad E pp) where
  R := CD.R
  hR_pos := CD.hR_pos
  core := CD.core
  core_surv := fun j => by rw [excisedComplexWithPad_survivingShell]; exact CD.core_surv j
  core_sig := CD.core_sig
  deepLeft := CD.deepLeft
  deepRight := CD.deepRight
  deepLeft_mem := CD.deepLeft_mem
  deepRight_mem := CD.deepRight_mem
  deep_chained := CD.deep_chained
  ddsChain := CD.ddsChain
  ddsVerts := CD.ddsVerts
  ddsVerts_len := CD.ddsVerts_len
  ddsVerts_mem := CD.ddsVerts_mem
  ddsVerts_head := CD.ddsVerts_head
  ddsVerts_last := CD.ddsVerts_last
  ddsChain_face_verts := CD.ddsChain_face_verts
  core_xb_eq := CD.core_xb_eq
  dds_perm := CD.dds_perm
  dssFace := CD.dssFace
  dssFace_verts := CD.dssFace_verts
  dss_perm := CD.dss_perm
  coreFanFaces := CD.coreFanFaces
  coreFanBnds := CD.coreFanBnds
  coreFanPads := CD.coreFanPads
  coreFanBnds_len := CD.coreFanBnds_len
  coreFanPads_len := CD.coreFanPads_len
  step := CD.step
  step_len_ok := CD.step_len_ok
  core_lp_guard := CD.core_lp_guard
  ddd_surv := by rw [excisedComplexWithPad_survivingFaces]; exact CD.ddd_surv
  shell_perm := by rw [excisedComplexWithPad_survivingShell]; exact CD.shell_perm
  sCount := CD.sCount
  c2Count := CD.c2Count
  singlePocket_count_eq := CD.singlePocket_count_eq
  doublePocket_count_eq := CD.doublePocket_count_eq
  faces_perm := by rw [excisedComplexWithPad_survivingFaces]; exact CD.faces_perm
  bnds_start := CD.bnds_start
  bnds_cyclic := CD.bnds_cyclic
  pads_perm := by
    have hEq : (Finset.univ.filter fun i : Fin cert.B0 =>
        isLeafBlock ((excisedComplexWithPad E pp).blocks i) = true) =
        (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true) := by
      ext i; simp [excisedComplexWithPad, excisionBlockWithPad_isLeafBlock]
    rw [hEq]; exact CD.pads_perm
  ear1_blocks_count := by
    have hEq : (Finset.univ.filter fun i : Fin cert.B0 =>
        isSingleEarBlock ((excisedComplexWithPad E pp).blocks i) = true) =
        (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true) := by
      ext i; simp [excisedComplexWithPad, excisionBlockWithPad_isSingleEarBlock]
    rw [hEq]; exact CD.ear1_blocks_count
  quad2_blocks_count := by
    have hEq : (Finset.univ.filter fun i : Fin cert.B0 =>
        isQuadBlock ((excisedComplexWithPad E pp).blocks i) = true) =
        (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true) := by
      ext i; simp [excisedComplexWithPad, excisionBlockWithPad_isQuadBlock]
    rw [hEq]; exact CD.quad2_blocks_count
  leaf_blocks_count := by
    have hEq : (Finset.univ.filter fun i : Fin cert.B0 =>
        isLeafBlock ((excisedComplexWithPad E pp).blocks i) = true) =
        (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true) := by
      ext i; simp [excisedComplexWithPad, excisionBlockWithPad_isLeafBlock]
    rw [hEq]; exact CD.leaf_blocks_count
  deep_euler := CD.deep_euler
  no00_guard := CD.no00_guard
  gThr_surv := CD.gThr_surv

private theorem corridorDecompWithPad_gbPrev {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (pp : PadParams)
    (j : Fin (corridorDecompWithPad CD pp).R) :
    (corridorDecompWithPad CD pp).gbPrev j = CD.gbPrev j := rfl

private theorem corridorDecompWithPad_gbNext {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (pp : PadParams)
    (j : Fin (corridorDecompWithPad CD pp).R) :
    (corridorDecompWithPad CD pp).gbNext j = CD.gbNext j := rfl

private theorem corridorDecompWithPad_coreStartPos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (pp : PadParams)
    (j : Fin (corridorDecompWithPad CD pp).R) :
    (corridorDecompWithPad CD pp).coreStartPos j = CD.coreStartPos j := rfl

private theorem corridorDecompWithPad_stepStartPos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (pp : PadParams)
    (j : Fin (corridorDecompWithPad CD pp).R) :
    (corridorDecompWithPad CD pp).stepStartPos j = CD.stepStartPos j := rfl

theorem corridorDecompWithPad_schemaIdx_eq
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (pp : PadParams)
    (P : K4DualPriceData D cert) (sch : K4AutomatonSchema) :
    (∀ f : D.Face, schemaFaceIdxOf (corridorDecompWithPad CD pp) P sch f = schemaFaceIdxOf CD P sch f) ∧
    (∀ i : Fin cert.B0, schemaBndIdxOf (corridorDecompWithPad CD pp) P sch i = schemaBndIdxOf CD P sch i) ∧
    (∀ i : Fin cert.B0, schemaPadIdxOf (corridorDecompWithPad CD pp) P sch i = schemaPadIdxOf CD P sch i) := by
  have hCut : ∀ pos : Fin cert.B0, cutPairAt (excisedComplexWithPad E pp) pos = cutPairAt E pos := fun pos => by
    simp [cutPairAt, excisionBlockWithPad_cutBit]
  have hKind : ∀ i : Fin cert.B0, blockCutKind ((excisedComplexWithPad E pp).blocks i) = blockCutKind (E.blocks i) :=
    fun i => excisionBlockWithPad_blockCutKind pp (E.blocks i)
  have hFace : schemaAllNonDddFaceVals (corridorDecompWithPad CD pp) P sch =
      schemaAllNonDddFaceVals CD P sch := by
    unfold schemaAllNonDddFaceVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCoreFaceVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaDdsFaceVals, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepFaceVals,
      hCut, hKind]
    rfl
  have hBnd : schemaAllBndVals (corridorDecompWithPad CD pp) P sch = schemaAllBndVals CD P sch := by
    unfold schemaAllBndVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCoreBndVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepBndVals,
      hCut, hKind]
    rfl
  have hPad : schemaAllPadVals (corridorDecompWithPad CD pp) P sch = schemaAllPadVals CD P sch := by
    unfold schemaAllPadVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCorePadVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepPadVals,
      hCut, hKind]
    rfl
  refine ⟨fun f => ?_, fun i => ?_, fun i => ?_⟩
  · unfold schemaFaceIdxOf
    by_cases hf : f ∈ dddFaces D
    · simp [hf]
    · simp only [hf, ↓reduceDIte, hFace]; rfl
  · unfold schemaBndIdxOf; simp only [hBnd]; rfl
  · unfold schemaPadIdxOf; simp only [hPad]; rfl

/-- Minimal `K4DualPriceData` with `tauOf:= onlineDeepTauOf D env` (used to evaluate
schema slot indices, which depend on `P` ONLY through `P.tauOf`). -/
noncomputable def onlineTauPriceData {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) :
    K4DualPriceData D (materializeK4SliceCert env pi1 entries) where
  tauOf := onlineDeepTauOf D env
  tau_lt := fun v hv =>
    let hs := onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hDeepTau v hv)
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  pShell := fun _ => 0
  pBnd := fun _ => 0
  lx := fun _ => 0
  lx_antisymm := fun _ => by simp
  le := fun _ => 0
  le_antisymm := fun _ => by simp
  phi1 := fun _ => 0
  phi2 := fun _ => 0
  cp := 0

theorem schemaIdx_eq_of_tauOf_eq {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (sch : K4AutomatonSchema)
    (P1 P2 : K4DualPriceData D cert) (hTau : P1.tauOf = P2.tauOf) :
    (∀ f : D.Face, schemaFaceIdxOf CD P1 sch f = schemaFaceIdxOf CD P2 sch f) ∧
    (∀ i : Fin cert.B0, schemaBndIdxOf CD P1 sch i = schemaBndIdxOf CD P2 sch i) ∧
    (∀ i : Fin cert.B0, schemaPadIdxOf CD P1 sch i = schemaPadIdxOf CD P2 sch i) := by
  have hFace : schemaAllNonDddFaceVals CD P1 sch = schemaAllNonDddFaceVals CD P2 sch := by
    unfold schemaAllNonDddFaceVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCoreFaceVals, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaDdsFaceVals,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepFaceVals, hTau]
  have hBnd : schemaAllBndVals CD P1 sch = schemaAllBndVals CD P2 sch := by
    unfold schemaAllBndVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCoreBndVals, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepBndVals, hTau]
  have hPad : schemaAllPadVals CD P1 sch = schemaAllPadVals CD P2 sch := by
    unfold schemaAllPadVals
    congr 1; funext j
    simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaCorePadVals, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.schemaStepPadVals, hTau]
  refine ⟨fun f => ?_, fun i => ?_, fun i => ?_⟩
  · unfold schemaFaceIdxOf
    by_cases hf : f ∈ dddFaces D
    · simp only [hf, ↓reduceDIte]
      set h1 := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P1 hf
      set h2 := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P2 hf
      set u0 := h1.choose; set u1 := h1.choose_spec.choose; set u2 := h1.choose_spec.choose_spec.choose
      set v0 := h2.choose; set v1 := h2.choose_spec.choose; set v2 := h2.choose_spec.choose_spec.choose
      have hP1 := h1.choose_spec.choose_spec.choose_spec
      have hP2 := h2.choose_spec.choose_spec.choose_spec
      have hP2' : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v2 ≠ v0 ∧ v0 ∈ DeepSites D ∧ v1 ∈ DeepSites D ∧ v2 ∈ DeepSites D ∧
          f.val = {v0, v1, v2} ∧ P1.tauOf v0 ≤ P1.tauOf v1 ∧ P1.tauOf v1 ≤ P1.tauOf v2 := by
        refine ⟨hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2.1, hP2.2.2.2.2.1, hP2.2.2.2.2.2.1,
          hP2.2.2.2.2.2.2.1, ?_, ?_⟩
        · rw [hTau]; exact hP2.2.2.2.2.2.2.2.1
        · rw [hTau]; exact hP2.2.2.2.2.2.2.2.2
      have hEq := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.ddd_sorted_tau_unique P1.tauOf
        hP1.1 hP1.2.1 hP1.2.2.1 (hP1.2.2.2.2.2.2.1.symm.trans hP2'.2.2.2.2.2.2.1)
        ⟨hP1.2.2.2.2.2.2.2.1, hP1.2.2.2.2.2.2.2.2⟩ ⟨hP2'.2.2.2.2.2.2.2.1, hP2'.2.2.2.2.2.2.2.2⟩
      have h0 : P1.tauOf u0 = P2.tauOf v0 := hEq.1.trans (congrFun hTau v0)
      have h1' : P1.tauOf u1 = P2.tauOf v1 := hEq.2.1.trans (congrFun hTau v1)
      have h2' : P1.tauOf u2 = P2.tauOf v2 := hEq.2.2.trans (congrFun hTau v2)
      change sch.dddSlot (P1.tauOf u0) (P1.tauOf u1) (P1.tauOf u2) =
        sch.dddSlot (P2.tauOf v0) (P2.tauOf v1) (P2.tauOf v2)
      rw [h0, h1', h2']
    · simp only [hf, ↓reduceDIte, hFace]
  · unfold schemaBndIdxOf; simp only [hBnd]
  · unfold schemaPadIdxOf; simp only [hPad]

/-- Full witness `K4DualPriceData D (materializeK4SliceCert env pi1 entries)` built
directly from `env.dm` (`pMap`, `p1Map`, `p2Map`, `lxMap`, `leMap`, `cp`) and a
discrete `(vkOf, ekOf)` vertex/edge key assignment. Assigns separate `svT` and `svM`
prices on double-pocket vertices so BOTH `K4PShellAligned` AND `FaceVertexAlignment`
hold simultaneously. -/
noncomputable def onlineWitnessDualPriceData {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (vkOf : Fin D.m → VKey)
    (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (hekSym : ∀ e : Fin D.m × Fin D.m, ekOf e.swap = (ekOf e).map fun p => (p.1, -p.2)) :
    K4DualPriceData D (materializeK4SliceCert env pi1 entries) where
  tauOf := onlineDeepTauOf D env
  tau_lt := fun v hv =>
    let hs := onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hDeepTau v hv)
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  pShell := fun v => ((env.dm.pMap.getOpt (vkOf v)).getD 0 : ℝ) / ((materializeK4SliceCert env pi1 entries).den : ℝ)
  pBnd := fun k => ((env.dm.pMap.getOpt (vkOf (D.boundary.owner k))).getD 0 : ℝ) /
    ((materializeK4SliceCert env pi1 entries).den : ℝ)
  lx := fun e => match ekOf e with
    | none => 0
    | some (ek, sgn) => ((sgn * (env.dm.lxMap.getOpt ek).getD 0 : Int) : ℝ) /
        ((materializeK4SliceCert env pi1 entries).den : ℝ)
  lx_antisymm := fun e => by
    rw [hekSym e]
    cases ekOf e with
    | none => simp
    | some p => simp only [Option.map_some, neg_mul, Int.cast_neg, neg_div]
  le := fun e => match ekOf e with
    | none => 0
    | some (ek, sgn) => ((sgn * (env.dm.leMap.getOpt ek).getD 0 : Int) : ℝ) /
        ((materializeK4SliceCert env pi1 entries).den : ℝ)
  le_antisymm := fun e => by
    rw [hekSym e]
    cases ekOf e with
    | none => simp
    | some p => simp only [Option.map_some, neg_mul, Int.cast_neg, neg_div]
  phi1 := fun v => ((env.dm.p1Map.getOpt (vkOf v)).getD 0 : ℝ) /
    ((materializeK4SliceCert env pi1 entries).den : ℝ)
  phi2 := fun v => ((env.dm.p2Map.getOpt (vkOf v)).getD 0 : ℝ) /
    ((materializeK4SliceCert env pi1 entries).den : ℝ)
  cp := (env.dm.cp : ℝ) / ((materializeK4SliceCert env pi1 entries).den : ℝ)

theorem onlineWitnessDualPriceData_W_p_eq {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (vkOf : Fin D.m → VKey)
    (hDeepVk : ∀ v ∈ DeepSites D, vkOf v = onlineDeepVKeyOf D env.p env.c.d v)
    (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (hekSym : ∀ e : Fin D.m × Fin D.m, ekOf e.swap = (ekOf e).map fun p => (p.1, -p.2))
    (v : Fin D.m) :
    (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries)
      (onlineWitnessDualPriceData D hwf hDeepTau vkOf ekOf hekSym)).p v =
      ((env.dm.pMap.getOpt (vkOf v)).getD 0 : ℝ) /
        ((materializeK4SliceCert env pi1 entries).den : ℝ) := by
  by_cases hvD : v ∈ DeepSites D
  · rw [buildK4GlobalDualWeights_p_deep D _ _ hvD]
    have hsp := onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hDeepTau v hvD)
    have hlt : onlineDeepTauOf D env v < env.tauAll.size := by
      have h1 := hsp.1; change onlineDeepTauOf D env v < env.certPTau.size at h1; rwa [hwf.pTau_sz] at h1
    change (env.certPTau.getD (onlineDeepTauOf D env v) 0 : ℝ) / _ = _
    rw [hwf.pTau_getD _ hlt, hsp.2.2.2.2, hDeepVk v hvD]
  · by_cases hvS : v ∈ ShellSites D
    · rw [buildK4GlobalDualWeights_p_shell D _ _ hvS]; rfl
    · have hvB : v ∈ BoundarySites D := by
        by_contra hnb
        have hvInt : v ∈ D.interiorSites := (mem_interiorSites_iff D v).mpr hnb
        by_cases hAdj : ∃ b ∈ BoundarySites D, VoronoiAdjacent D.center v b
        · exact hvS ((mem_ShellSites_iff D v).mpr ⟨hvInt, hAdj⟩)
        · exact hvD ((mem_DeepSites_iff D v).mpr ⟨hvInt, by
            intro b hb hadj; exact hAdj ⟨b, hb, hadj⟩⟩)
      obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D v).mp hvB
      rw [buildK4GlobalDualWeights_p_bnd D _ _ k]; rfl

/-! ### 4B. Unconditional Slot-Bound & Exact Key Recovery from `checkK4OnlineSliceEnv` -/

private theorem initSliceEnv_bun_eq {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.bun = bun := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have hprBun : pr.bun = bun := by
        unfold initSlicePrep at hpr
        by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
        · simp only [h1, ↓reduceIte] at hpr; cases hpr
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
          by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
          · simp only [h2, ↓reduceIte] at hpr; cases hpr
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
            cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
            | none => simp [hk] at hpr
            | some knd =>
              cases hd : bun.donors[sl.pid]? with
              | none => simp [hk, hd] at hpr
              | some ds =>
                simp only [hk, hd] at hpr
                cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                | none => simp [hdm] at hpr
                | some dm =>
                  simp only [hdm] at hpr
                  split_ifs at hpr <;> cases hpr <;> rfl
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize hPsi : (List.range svKeys.size).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
              (fun t => do
                let v ← tb.tauAllIdx.getOpt t
                if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
              (fun f => do
                let v ← tb.faceIdxMap.getOpt f
                if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
              psiSigs svKeys) = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit; subst hinit; exact hprBun

private theorem streamAllOpt_some_of_mem {α β : Type} {items : List α}
    {f : α → Option β} {ok : β → Bool}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt items f ok = true) {x : α} (hx : x ∈ items) :
    ∃ b, f x = some b ∧ ok b = true := by
  have hxOk := (List.all_eq_true.mp h) x hx
  cases hfx : f x with
  | none => simp [hfx] at hxOk
  | some b => exact ⟨b, rfl, by simpa [hfx] using hxOk⟩

private theorem list_foldlM_option_step {α β : Type} {f : β → α → Option β}
    {l : List α} {init res : β} (h : l.foldlM f init = some res) {x : α} (hx : x ∈ l) :
    ∃ b b', f b x = some b' := by
  induction l generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hfa : f init a with
    | none => rw [hfa] at h; cases h
    | some b1 =>
      rw [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨init, b1, hfa⟩
      · exact ih h hrest

private theorem streamRelaxA1_some_of_mem {α : Type} {nL : Nat} {halfNeg : Int}
    {pi0 : Array Int} {items : List α} {f : α → Option (K4TransEdge × Int)}
    {acc pi1 : Array Int}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 nL halfNeg pi0 items f acc = some pi1)
    {x : α} (hx : x ∈ items) :
    ∃ ew, f x = some ew := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 at h
  obtain ⟨b, b', hb⟩ := list_foldlM_option_step h hx
  cases hfx : f x with
  | none => simp [hfx] at hb
  | some ew => exact ⟨ew, rfl⟩

private theorem buildPsiStageEdges_face_some {p : AutoParams} {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceCtx}
    {tauBnd : Array VKey} {getTauAllI : VKey → Option Nat} {getFaceVal : FKey → Option Int}
    {psiSigs : Array DPState} {sk : VKey} {tagL tagR : Nat}
    {res : Array (Nat × Nat × Int)}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tagL tagR = some res)
    {s : DPState} (hs : s ∈ psiSigs.toList)
    (hsk : (if c.a == 1 then s.sv else s.svStd) = sk)
    {u v : Nat} (hu : u < tauBnd.size) (hv : v < tauBnd.size) :
    ∃ hvVal, getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) = some hvVal := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges at h
  have hsFilt : s ∈ (psiSigs.filter fun s' => (if c.a == 1 then s'.sv else s'.svStd) == sk).toList := by
    rw [Array.toList_filter, List.mem_filter]; exact ⟨hs, beq_iff_eq.mpr hsk⟩
  rw [← Array.foldlM_toList] at h
  obtain ⟨b1, b1', hb1⟩ := list_foldlM_option_step h hsFilt
  obtain ⟨b2, b2', hb2⟩ := list_foldlM_option_step hb1 (List.mem_range.mpr hu)
  dsimp only [bind, Option.bind] at hb2
  cases htL : getTauAllI (tauBnd.getD u default) with
  | none => rw [htL] at hb2; cases hb2
  | some tiL =>
    rw [htL] at hb2
    obtain ⟨b3, b3', hb3⟩ := list_foldlM_option_step hb2 (List.mem_range.mpr hv)
    cases htR : getTauAllI (tauBnd.getD v default) with
    | none => rw [htR] at hb3; cases hb3
    | some tiR =>
      rw [htR] at hb3
      cases hfv : getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) with
      | none => rw [hfv] at hb3; cases hb3
      | some hvVal => exact ⟨hvVal, rfl⟩

private theorem buildFc6Entries_mem_spec {env : SliceEnv} {entries : List Fc6PortEntry}
    (h : buildFc6Entries env = some entries) {ent : Fc6PortEntry} (hent : ent ∈ entries) :
    ent.sh = buildEar2Shape env.p ent.s1 ent.s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag ent.orient) ent.gT ent.gM ∧
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env ent.sh.fsBase.toList = some (ent.fBaseIdxs, [], ent.fBaseSum) ∧
    ent.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env ent.sh.bsBase := by
  unfold buildFc6Entries at h
  by_cases h1 : (!(env.c.maxC2 && env.p.factoredC6 == 1)) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; cases hent
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : env.c.nP > (if (env.c.e1 + env.c.e2 == 1) = true then 3 else 4)
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      have hInv : ∀ (items : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
        (acc res : List Fc6PortEntry),
        (∀ e ∈ acc,
          e.sh = buildEar2Shape env.p e.s1 e.s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag e.orient) e.gT e.gM ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env e.sh.fsBase.toList = some (e.fBaseIdxs, [], e.fBaseSum) ∧
          e.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env e.sh.bsBase) →
        items.foldlM (init := acc) (fun acc it => do
          let (s1, s2, orient, gT, gM) := it
          let sh := buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
          let psvT ← env.dm.pMap.getOpt sh.svT
          let psvM ← env.dm.pMap.getOpt sh.svM
          let (fBaseIdxs, pBaseIdxs, fBaseSum) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env sh.fsBase.toList
          if !pBaseIdxs.isEmpty then none
          let gCnt := gT + gM
          if gCnt == 0 then none
          let edgeW := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env sh.bsBase
          if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
          let dpM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
          let added := (List.range env.c.nP).flatMap fun pLi =>
            (List.range env.c.nP).filterMap fun pRi =>
              let dvm := DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM pLi pRi env.c.negInf
              if env.c.halfNeg < dvm && !((env.c.e1 + env.c.e2 == 1) && pLi / 2 == 1 && pLi % 2 == 1) then
                some { s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM, fBaseIdxs, fBaseSum, edgeW, dvm }
              else none
          some (acc ++ added)) = some res →
        ∀ e ∈ res,
          e.sh = buildEar2Shape env.p e.s1 e.s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag e.orient) e.gT e.gM ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env e.sh.fsBase.toList = some (e.fBaseIdxs, [], e.fBaseSum) ∧
          e.edgeW = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env e.sh.bsBase := by
        intro items
        induction items with
        | nil => intro acc res hA hf; simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf; exact hA
        | cons it rest ih =>
          intro acc res hA hf
          rcases it with ⟨s1, s2, orient, gT, gM⟩
          simp only [List.foldlM_cons, bind, Option.bind] at hf
          cases hpT : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).svT with
          | none => rw [hpT] at hf; cases hf
          | some psvT =>
            rw [hpT] at hf
            cases hpM : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).svM with
            | none => rw [hpM] at hf; cases hf
            | some psvM =>
              rw [hpM] at hf
              cases hrf : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env
                  (buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).fsBase.toList with
              | none => rw [hrf] at hf; cases hf
              | some rft =>
                rcases rft with ⟨fBaseIdxs, pBaseIdxs, fBaseSum⟩
                rw [hrf] at hf; dsimp only at hf
                by_cases hpE : (!pBaseIdxs.isEmpty) = true
                · simp only [hpE, ↓reduceIte] at hf; cases hf
                · simp only [hpE, Bool.false_eq_true, ↓reduceIte] at hf
                  have hpNil : pBaseIdxs = [] := by
                    cases pBaseIdxs with
                    | nil => rfl
                    | cons _ _ => simp at hpE
                  subst hpNil
                  by_cases hg0 : (gT + gM == 0) = true
                  · simp only [hg0, ↓reduceIte] at hf; cases hf
                  · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hf
                    by_cases huf : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env
                          (buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).bsBase)) = true
                    · simp only [huf, ↓reduceIte] at hf; cases hf
                    · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hf
                      refine ih _ res (fun e he => ?_) hf
                      rcases List.mem_append.mp he with hOld | hNew
                      · exact hA e hOld
                      · rw [List.mem_flatMap] at hNew
                        obtain ⟨pLi, _, hNew2⟩ := hNew
                        rw [List.mem_filterMap] at hNew2
                        obtain ⟨pRi, _, hEq⟩ := hNew2
                        split_ifs at hEq
                        simp only [Option.some.injEq] at hEq; subst hEq
                        exact ⟨rfl, hrf, rfl⟩
      exact hInv (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env) [] entries (fun _ h => by cases h) h ent hent

private theorem fc6GetW_gt_halfNeg_bndSlotOpt {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {bsBase : Array BBase} {t kd bp bn : Nat}
    (ht : t < bsBase.size) (hkd : kd < 3) (hbp : bp < 2) (hbn : bn < 2)
    (hgt : env.c.halfNeg < fc6GetW (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env bsBase) t kd bp bn (env.c.halfNeg * 2)) :
    let be : Int := if 0 < kd then 1 else 0
    ∃ idx cv, env.bndSlotOpt ⟨bsBase.getD t default, kd, be - (bp : Int), be - (bn : Int)⟩ = some (idx, cv) := by
  have hNegLt : env.c.negInf < env.c.halfNeg := by
    rw [hwf.negInf_eq, hwf.halfNeg_eq]; decide
  have hElem : ∀ (f : BBase → Fin 3 → Fin 2 → Fin 2 → Int),
      fc6GetW (bsBase.map fun b => Array.ofFn fun kdF : Fin 3 =>
        Array.ofFn fun bpF : Fin 2 => Array.ofFn fun bnF : Fin 2 => f b kdF bpF bnF)
        t kd bp bn (env.c.halfNeg * 2) = f (bsBase[t]'ht) ⟨kd, hkd⟩ ⟨bp, hbp⟩ ⟨bn, hbn⟩ := fun f => by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW
    simp only [Array.getD_eq_getD_getElem?]
    have h1 : (bsBase.map fun b => Array.ofFn fun kdF : Fin 3 =>
        Array.ofFn fun bpF : Fin 2 => Array.ofFn fun bnF : Fin 2 => f b kdF bpF bnF)[t]?.getD #[] =
        Array.ofFn fun kdF : Fin 3 => Array.ofFn fun bpF : Fin 2 => Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) kdF bpF bnF := by
      rw [Array.getElem?_eq_getElem (by rw [Array.size_map]; exact ht), Option.getD_some, Array.getElem_map]
    have h2 : (Array.ofFn fun kdF : Fin 3 =>
        Array.ofFn fun bpF : Fin 2 => Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) kdF bpF bnF)[kd]?.getD #[] =
        Array.ofFn fun bpF : Fin 2 => Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) ⟨kd, hkd⟩ bpF bnF := by
      rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hkd), Option.getD_some, Array.getElem_ofFn]
    have h3 : (Array.ofFn fun bpF : Fin 2 =>
        Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) ⟨kd, hkd⟩ bpF bnF)[bp]?.getD #[] =
        Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) ⟨kd, hkd⟩ ⟨bp, hbp⟩ bnF := by
      rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hbp), Option.getD_some, Array.getElem_ofFn]
    have h4 : (Array.ofFn fun bnF : Fin 2 => f (bsBase[t]'ht) ⟨kd, hkd⟩ ⟨bp, hbp⟩ bnF)[bn]?.getD (env.c.halfNeg * 2) =
        f (bsBase[t]'ht) ⟨kd, hkd⟩ ⟨bp, hbp⟩ ⟨bn, hbn⟩ := by
      rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hbn), Option.getD_some, Array.getElem_ofFn]
    rw [h1, h2, h3, h4]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW at hgt
  rw [hElem] at hgt
  dsimp only at hgt
  have hGetD : bsBase.getD t default = bsBase[t]'ht := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  rw [hGetD]
  by_cases hskip : (kd == 1 && env.c.e1 == 0 || kd == 2 && env.c.e2 == 0 ||
      env.c.e1 + env.c.e2 == 1 && (if 0 < kd then (1 : Int) else 0) == 1 && bp == 1 ||
      env.c.e1 + env.c.e2 == 1 && ((if 0 < kd then (1 : Int) else 0) == 1 && bn == 1 || bp == 1 && bn == 1) ||
      env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true
  · simp only [hskip, ↓reduceIte] at hgt; omega
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hgt
    cases hopt : env.bndSlotOpt ⟨bsBase[t]'ht, kd, (if 0 < kd then 1 else 0) - (bp : Int),
        (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
    | none => rw [hopt] at hgt; dsimp only at hgt; omega
    | some p => exact ⟨p.1, p.2, hopt⟩

private theorem applyFanCutPat_bSpecs_getElem_oo0 (off : Nat) (fs : Array FKey)
    (bs : Array BBase) (pat : CutPat) (t : Nat) (ht : t < bs.size) :
    (applyFanCutPat 0 off fs bs pat).2[t]'(by rw [(applyFanCutPat_len 0 off fs bs pat).2]; exact ht) =
      { bs := bs.getD t default,
        ck := (pat.specs.getD t (0, 0, 0)).1,
        ci := (pat.specs.getD t (0, 0, 0)).2.1,
        cj := (pat.specs.getD t (0, 0, 0)).2.2 } := by
  have hL : (applyFanCutPat 0 off fs bs pat).2 = (List.range bs.size).map (fun idx =>
      let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
      let oldB := bs.getD idx default
      let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck 0 ci cj
      { bs := { oldB with ek := nek }, ck := ck, ci := ci, cj := cj }) := rfl
  have h1 := List.getElem_of_eq hL (i := t) (by rw [(applyFanCutPat_len 0 off fs bs pat).2]; exact ht)
  rw [h1, List.getElem_map, List.getElem_range]
  have hNek : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (bs.getD t default).ek
      (pat.specs.getD t (0, 0, 0)).1 0 (pat.specs.getD t (0, 0, 0)).2.1
      (pat.specs.getD t (0, 0, 0)).2.2 = (bs.getD t default).ek := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk; simp
  dsimp only
  cases hb : bs.getD t default with
  | mk ou ov ek hl il =>
    rw [hb] at hNek; dsimp only at hNek
    rw [hNek]

private theorem applyFanCutPat_bSpecs_getElem (ooCutSep off : Nat) (fs : Array FKey)
    (bs : Array BBase) (pat : CutPat) (t : Nat) (ht : t < bs.size) :
    let bsp := (applyFanCutPat ooCutSep off fs bs pat).2[t]'(by
      rw [(applyFanCutPat_len ooCutSep off fs bs pat).2]; exact ht)
    bsp.bs.isLeaf = (bs.getD t default).isLeaf ∧
    bsp.ck = (pat.specs.getD t (0, 0, 0)).1 ∧
    bsp.ci = (pat.specs.getD t (0, 0, 0)).2.1 ∧
    bsp.cj = (pat.specs.getD t (0, 0, 0)).2.2 := by
  by_cases h : t < pat.specs.size <;> simp [applyFanCutPat, Array.getD, h]

private theorem sooFanStd_bs_isLeaf (sv : VKey) (sig : DPState) (gbP gbN : Nat)
    (ekL ekR : EKey) (inFn : VKey → EKey) (t : Nat)
    (ht : t < (sooFanStd sv sig gbP gbN ekL ekR inFn).2.size) :
    ((sooFanStd sv sig gbP gbN ekL ekR inFn).2.getD t default).isLeaf = 0 := by
  unfold sooFanStd at ht ⊢
  by_cases hg : (sig.g == 0) = true
  · simp [hg] at ht
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    have hlt : t < sig.g := by simpa using ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
      Array.getElem_ofFn]

private theorem sooFanLp_bs_isLeaf (sig : DPState) (gbP gbN : Nat) :
    let (_, bsL, padOpt, bsR) := sooFanLp sig gbP gbN
    (∀ t < bsL.size, (bsL.getD t default).isLeaf = 0) ∧
    (∀ bp, padOpt = some bp → bp.isLeaf = 1) ∧
    (∀ t < bsR.size, (bsR.getD t default).isLeaf = 0) := by
  unfold sooFanLp
  cases his : sig.isLp
  · simp only [Bool.not_false, ↓reduceIte]
    by_cases hg : (sig.g == 0) = true
    · simp [hg]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun t ht => ?_, (fun _ h => by cases h), (fun _ h => by simp at h)⟩
      have hlt : t < sig.g := by simpa using ht
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        Array.getElem_ofFn]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun t ht => ?_, (fun bp h => by simp only [Option.some.injEq] at h; subst h; rfl), fun t ht => ?_⟩
    · by_cases hgL : (sig.gL == 0) = true
      · simp [hgL] at ht
      · simp only [hgL, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        have hlt : t < sig.gL := by simpa using ht
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
          Array.getElem_ofFn]
    · by_cases hgR : (sig.gR == 0) = true
      · simp [hgR] at ht
      · simp only [hgR, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        have hlt : t < sig.gR := by simpa using ht
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
          Array.getElem_ofFn]

private theorem array_append_isLeaf_zero {a b : Array BBase}
    (ha : ∀ t < a.size, (a.getD t default).isLeaf = 0)
    (hb : ∀ t < b.size, (b.getD t default).isLeaf = 0)
    (t : Nat) (ht : t < (a ++ b).size) :
    ((a ++ b).getD t default).isLeaf = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  by_cases hlt : t < a.size
  · rw [Array.getElem_append_left hlt]
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] using ha t hlt
  · rw [Array.getElem_append_right (Nat.not_lt.mp hlt)]
    have hlt2 : t - a.size < b.size := by simp only [Array.size_append] at ht; omega
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2] using hb (t - a.size) hlt2

private theorem buildEar2Shape_bsBase_isLeaf (p : AutoParams) (s1 s2 : DPState)
    (kindTag gT gM : Nat) (t : Nat)
    (ht : t < (buildEar2Shape p s1 s2 kindTag gT gM).bsBase.size) :
    ((buildEar2Shape p s1 s2 kindTag gT gM).bsBase.getD t default).isLeaf = 0 := by
  unfold buildEar2Shape at ht ⊢
  by_cases hk : (kindTag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L) = true
  · simp only [hk, ↓reduceIte] at ht ⊢
    exact array_append_isLeaf_zero
      (fun i hi => sooFanStd_bs_isLeaf _ _ _ _ _ _ _ i hi)
      (fun i hi => sooFanStd_bs_isLeaf _ _ _ _ _ _ _ i hi) t ht
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    exact array_append_isLeaf_zero
      (fun i hi => sooFanStd_bs_isLeaf _ _ _ _ _ _ _ i hi)
      (fun i hi => sooFanStd_bs_isLeaf _ _ _ _ _ _ _ i hi) t ht

private theorem buildEar1StdShape_bs_isLeaf (p : AutoParams) (s1 s2 : DPState) (gT t : Nat)
    (ht : t < gT) :
    ((buildEar1StdShape p s1 s2 gT).bsBase.getD t default).isLeaf = 0 := by
  unfold buildEar1StdShape
  exact sooFanStd_bs_isLeaf _ _ _ _ _ _ _ t (by rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd_bs_size]; exact ht)

private theorem cutPatFromKinds_specs_eq {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (fanB : List (Fin B0)) (startPos endPos : Fin B0)
    (hGet : ∀ t (ht : t < fanB.length), fanB[t]'ht = (finRotate B0)^[t] startPos)
    (hEnd : (finRotate B0)^[fanB.length] startPos = endPos)
    (isLp : Bool) (gL : Nat)
    (hLeafSpec : ∀ t (ht : t < fanB.length),
      isLeafBlock (E.blocks (fanB[t]'ht)) = (isLp && decide (t = gL)))
    (t : Nat) (ht : t < fanB.length) :
    let ck := fanB.map fun i => blockCutKind (E.blocks i)
    let pat := cutPatFromKinds isLp gL ck (cutPairAt E startPos) (cutPairAt E endPos)
    let i := fanB[t]'ht
    (isLeafBlock (E.blocks i) = false → (pat.specs.getD t (0, 0, 0)).1 = (blockCutKind (E.blocks i)).toNat) ∧
    (pat.specs.getD t (0, 0, 0)).2.1 =
      (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit ((finRotate B0).symm i) then 1 else 0) ∧
    (pat.specs.getD t (0, 0, 0)).2.2 =
      (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit (finRotate B0 i) then 1 else 0) := by
  intro ck pat i
  let rawK := ck.toArray.map K4CutKind.toNat
  let allK := if isLp && decide (gL < rawK.size) then rawK.set! gL 1 else rawK
  let bits := allK.map fun k => if 0 < k then 1 else 0
  have hRawSz : rawK.size = fanB.length := by simp [rawK, ck]
  have hAllSz : allK.size = fanB.length := by
    dsimp only [allK]; split_ifs
    · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hRawSz]
    · exact hRawSz
  have hBitsSz : bits.size = fanB.length := by simp [bits, hAllSz]
  have hBitAt : ∀ k (hk : k < fanB.length),
      bits.getD k 0 = if E.cutBit (fanB[k]'hk) then 1 else 0 := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hBitsSz]; exact hk), Option.getD_some]
    simp only [bits, Array.getElem_map]
    rw [cutBit_eq_blockCutKind_or_leaf, hLeafSpec k hk]
    dsimp only [allK]
    by_cases hLpG : (isLp && decide (gL < rawK.size)) = true
    · simp only [hLpG, ↓reduceIte, Array.set!_eq_setIfInBounds]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLpG
      by_cases hkeq : k = gL
      · subst hkeq
        rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hLpG.2)]
        simp [hLpG.1]
      · rw [Array.getElem_setIfInBounds_ne (by rw [hRawSz]; exact hk) (Ne.symm hkeq)]
        simp only [rawK, ck, Array.getElem_map, List.getElem_toArray, List.getElem_map,
          hkeq, decide_false, Bool.and_false, Bool.or_false]
        cases blockCutKind (E.blocks (fanB[k]'hk)) <;> rfl
    · simp only [hLpG, Bool.false_eq_true, ↓reduceIte]
      have hNotLeaf : (isLp && decide (k = gL)) = false := by
        cases h1 : isLp with
        | false => rfl
        | true =>
          have hge : ¬ gL < rawK.size := by intro hlt; exact hLpG (by simp [h1, hlt])
          have hne : k ≠ gL := by omega
          simp [hne]
      rw [hNotLeaf, Bool.or_false]
      simp only [rawK, ck, Array.getElem_map, List.getElem_toArray, List.getElem_map]
      cases blockCutKind (E.blocks (fanB[k]'hk)) <;> rfl
  have hSpec : pat.specs.getD t (0, 0, 0) =
      (allK.getD t 0,
       (bits.getD t 0 : Int) - ((if t == 0 then (if (cutPairAt E startPos).1 then 1 else 0) else bits.getD (t - 1) 0 : Nat) : Int),
       (bits.getD t 0 : Int) - ((if t + 1 == fanB.length then (if (cutPairAt E endPos).2 then 1 else 0) else bits.getD (t + 1) 0 : Nat) : Int)) := by
    change (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs bits allK
      (if (cutPairAt E startPos).1 then 1 else 0) (if (cutPairAt E endPos).2 then 1 else 0)).getD t (0, 0, 0) = _
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCutSpecs
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hAllSz, ht]), Option.getD_some,
      Array.getElem_ofFn]
    simp only [hAllSz]
  rw [hSpec]
  have hbe : (bits.getD t 0 : Int) = if E.cutBit i then 1 else 0 := by
    rw [hBitAt t ht]; cases E.cutBit i <;> rfl
  have hbp : ((if t == 0 then (if (cutPairAt E startPos).1 then 1 else 0) else bits.getD (t - 1) 0 : Nat) : Int) =
      if E.cutBit ((finRotate B0).symm i) then 1 else 0 := by
    by_cases ht0 : t = 0
    · have hi0 : i = startPos := by
        dsimp only [i]; rw [hGet t ht, ht0]; rfl
      rw [ht0, hi0]; simp only [beq_self_eq_true, ↓reduceIte, cutPairAt]
      simp
    · have hltP : t - 1 < fanB.length := by omega
      have hPrev : (finRotate B0).symm i = fanB[t - 1]'hltP := by
        dsimp only [i]; rw [hGet t ht, hGet (t - 1) hltP]
        have ht1 : (t - 1) + 1 = t := by omega
        conv_lhs => rw [← ht1, Function.iterate_succ_apply', Equiv.symm_apply_apply]
      rw [beq_false_of_ne ht0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hBitAt (t - 1) hltP, ← hPrev]
      simp
  have hbn : ((if t + 1 == fanB.length then (if (cutPairAt E endPos).2 then 1 else 0) else bits.getD (t + 1) 0 : Nat) : Int) =
      if E.cutBit (finRotate B0 i) then 1 else 0 := by
    by_cases htL : t + 1 = fanB.length
    · have hNext : finRotate B0 i = endPos := by
        dsimp only [i]; rw [hGet t ht, ← Function.iterate_succ_apply' (finRotate B0) t startPos,
          Nat.succ_eq_add_one, htL, hEnd]
      rw [htL, beq_self_eq_true]; simp only [↓reduceIte, cutPairAt, hNext]
      by_cases hc : E.cutBit endPos = true
      · simp only [hc, ↓reduceIte]; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hltN : t + 1 < fanB.length := by omega
      have hNext : finRotate B0 i = fanB[t + 1]'hltN := by
        dsimp only [i]; rw [hGet t ht, hGet (t + 1) hltN, Function.iterate_succ_apply']
      rw [beq_false_of_ne htL]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hBitAt (t + 1) hltN, ← hNext]
      simp
  refine ⟨fun hNotLf => ?_, by rw [hbe, hbp], by rw [hbe, hbn]⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hAllSz]; exact ht), Option.getD_some]
  dsimp only [allK]
  by_cases hLpG : (isLp && decide (gL < rawK.size)) = true
  · simp only [hLpG, ↓reduceIte, Array.set!_eq_setIfInBounds]
    have hne : t ≠ gL := by
      intro heq
      have h1 := hLeafSpec t ht
      simp only [Bool.and_eq_true] at hLpG
      rw [hLpG.1, decide_eq_true heq, Bool.and_true] at h1
      exact absurd (hNotLf.symm.trans h1) Bool.false_ne_true
    exact (Array.getElem_setIfInBounds_ne (by rw [hRawSz]; exact ht) (Ne.symm hne)).trans
      (by simp [rawK, ck, i])
  · simp only [hLpG, Bool.false_eq_true, ↓reduceIte]
    simp [rawK, ck, i]

private theorem k4Online_bnd_keys_core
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
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD)
    (hNoLeafCore : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (j : Fin CD.R) (t : Nat) (ht : t < (CD.coreFanBnds j).length) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let i := (CD.coreFanBnds j)[t]'ht
    let idx := schemaBndIdxOf CD P sch i
    let sp := env.bndKeys.getD idx default
    idx < cert.bndBounds.size ∧
    (sp.bs.isLeaf = 1 ↔ isLeafBlock (E.blocks i) = true) ∧
    (isLeafBlock (E.blocks i) = false → sp.ck = (blockCutKind (E.blocks i)).toNat) ∧
    (sp.ci : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit ((finRotate cert.B0).symm i) then 1 else 0) ∧
    (sp.cj : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit (finRotate cert.B0 i) then 1 else 0) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have haLe1 := sliceEnv_a_le_one hwf
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  have hIn1 := hDom.a1_in_items j
  obtain ⟨ew, hEdge⟩ := streamRelaxA1_some_of_mem hpi1 hIn1
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hEdge
  dsimp only [bind, Option.bind] at hEdge
  cases hpsv : env.dm.pMap.getOpt (if env.c.a == 1 then (DPState.ofShellSig (CD.core_sig j)).sv
      else (DPState.ofShellSig (CD.core_sig j)).svStd) with
  | none => rw [hpsv] at hEdge; cases hEdge
  | some psv =>
    rw [hpsv] at hEdge
    let s := DPState.ofShellSig (CD.core_sig j)
    let ck := (CD.coreFanBnds j).map fun k => blockCutKind (E.blocks k)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let pat := cutPatFromKinds s.isLp s.gL ck pL pR
    let fsBase := (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).1
    let bsAll := (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1
    let bSpecs := (applyFanCutPat env.p.ooCutSep 0 fsBase bsAll pat).2
    cases hrf : resolveFaceList env (applyFanCutPat env.p.ooCutSep 0 fsBase bsAll pat).1 with
    | none => rw [hrf] at hEdge; cases hEdge
    | some rft =>
      rw [hrf] at hEdge
      cases hrb : resolveBndList env bSpecs with
      | none => rw [hrb] at hEdge; cases hEdge
      | some rbt =>
        rcases rbt with ⟨bIdxs, bTot⟩
        have hAligned : (CD.coreFanBnds j).map (schemaBndIdxOf CD P sch) = bSpecs.map env.bndSlotOf :=
          (hDom.a1_slots_aligned j).2.1
        have hLenEq : bSpecs.length = (CD.coreFanBnds j).length := by
          have := congrArg List.length hAligned; simp at this; exact this.symm
        have htB : t < bSpecs.length := by omega
        have hSlotEq : schemaBndIdxOf CD P sch ((CD.coreFanBnds j)[t]'ht) =
            env.bndSlotOf (bSpecs[t]'htB) := by
          have h1 := List.getElem_of_eq hAligned (i := t) (by simp [ht])
          simpa [List.getElem_map] using h1
        obtain ⟨bIdx, bVal, hbOpt⟩ := (resolveBndList_mem_spec env bSpecs bIdxs bTot hrb).2 (bSpecs[t]'htB) (List.getElem_mem htB)
        have hSlotB := bndSlotOpt_spec hcache hinit hbOpt
        have hLt : env.bndSlotOf (bSpecs[t]'htB) < cert.bndBounds.size := by
          rw [hSlotB.2.1]; exact hSlotB.1
        have hKeyEq : env.bndKeys.getD (env.bndSlotOf (bSpecs[t]'htB)) default = bSpecs[t]'htB := by
          rw [hSlotB.2.1]; exact hSlotB.2.2.1
        dsimp only
        rw [hSlotEq]
        have htBs : t < bsAll.size := by
          rw [← (applyFanCutPat_len env.p.ooCutSep 0 fsBase bsAll pat).2]; exact htB
        have hBspAt := applyFanCutPat_bSpecs_getElem env.p.ooCutSep 0 fsBase bsAll pat t htBs
        have hNdFan := (bnds_cyclic_nodup CD j).1
        have hLeafSpec : ∀ k (hk : k < (CD.coreFanBnds j).length),
            isLeafBlock (E.blocks ((CD.coreFanBnds j)[k]'hk)) = (s.isLp && decide (k = s.gL)) := by
          intro k hk
          cases his : s.isLp with
          | false => simp [hNoLeafCore j his _ (List.getElem_mem hk)]
          | true =>
            simp only [Bool.true_and]
            have hLfAt := ((hAutoDom.core_sig_bounds j).2.2.1 his).2.2.2.1
            have hglLt : s.gL < (CD.coreFanBnds j).length := by
              rw [CD.coreFanBnds_len j, K4ShellSig.fanBlocks]
              have his' : (CD.core_sig j).isLp = true := his
              simp only [his', ↓reduceIte, s, DPState.ofShellSig]; omega
            have hLfBool : isLeafBlock (E.blocks ((CD.coreFanBnds j)[s.gL]'hglLt)) = true := by
              have hgd : (CD.coreFanBnds j).getD s.gL (CD.coreStartPos j) = (CD.coreFanBnds j)[s.gL]'hglLt := by
                simp [List.getD, List.getElem?_eq_getElem hglLt]
              rw [← hgd]; exact (Finset.mem_filter.mp hLfAt).2
            by_cases hkeq : k = s.gL
            · subst hkeq; simp [hLfBool]
            · simp only [hkeq, decide_false]
              have hUniq := leaf_at_unique_of_a_le_one CD haLe1 hLfBool
              cases hb : isLeafBlock (E.blocks ((CD.coreFanBnds j)[k]'hk)) with
              | false => rfl
              | true =>
                have hEq := hUniq _ hb
                exact (hkeq (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan)
                  (a₁ := ⟨k, hk⟩) (a₂ := ⟨s.gL, hglLt⟩) hEq))).elim
        have hCutSp := cutPatFromKinds_specs_eq E (CD.coreFanBnds j) (CD.coreStartPos j) (CD.stepStartPos j)
          (coreFanBnds_getElem CD j) (stepStartPos_eq_iterate CD j).symm s.isLp s.gL hLeafSpec t ht
        have hIsLeafIff : (bsAll.getD t default).isLeaf = 1 ↔
            isLeafBlock (E.blocks ((CD.coreFanBnds j)[t]'ht)) = true := by
          rw [hLeafSpec t ht]
          dsimp only [bsAll, a1FanOf]
          by_cases ha1 : (env.c.a == 1) = true
          · simp only [ha1, ↓reduceIte]
            have hLpLen := sooFanLp_lengths s (CD.gbPrev j) (CD.gbNext j)
            have hLpLeaf := sooFanLp_bs_isLeaf s (CD.gbPrev j) (CD.gbNext j)
            cases hsp : sooFanLp s (CD.gbPrev j) (CD.gbNext j) with
            | mk fL rest =>
              rcases rest with ⟨bsL, padOpt, bsR⟩
              rw [hsp] at hLpLen hLpLeaf; dsimp only at hLpLen hLpLeaf ⊢
              cases his : s.isLp with
              | false =>
                simp only [his, Bool.false_eq_true, ↓reduceIte] at hLpLen
                obtain ⟨rfl, hbsL, _, _, _, _⟩ := hLpLen
                have hltL : t < bsL.size := by
                  rw [hbsL]; rw [CD.coreFanBnds_len j] at ht
                  have his' : (CD.core_sig j).isLp = false := his
                  simpa [K4ShellSig.fanBlocks, his', s, DPState.ofShellSig] using ht
                have h0 := hLpLeaf.1 t hltL
                dsimp only; rw [h0]; simp
              | true =>
                simp only [his, ↓reduceIte] at hLpLen
                obtain ⟨⟨bp, rfl, _, _⟩, hbsL, hbsR, _, _, _, _⟩ := hLpLen
                dsimp only
                have hltApp : t < (bsL.push bp ++ bsR).size := by
                  simp only [Array.size_append, Array.size_push, hbsL, hbsR]
                  rw [CD.coreFanBnds_len j] at ht
                  have his' : (CD.core_sig j).isLp = true := his
                  simp only [K4ShellSig.fanBlocks, his', ↓reduceIte] at ht
                  change t < 1 + s.gL + s.gR at ht; omega
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltApp, Option.getD_some]
                by_cases htL : t < s.gL
                · rw [Array.getElem_append_left (by simp only [Array.size_push, hbsL]; omega),
                    Array.getElem_push_lt (by rw [hbsL]; exact htL)]
                  have h0 := hLpLeaf.1 t (by rw [hbsL]; exact htL)
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hbsL]; exact htL),
                    Option.getD_some] at h0
                  simp [h0, show t ≠ s.gL by omega]
                · by_cases htEq : t = s.gL
                  · rw [Array.getElem_append_left (by simp only [Array.size_push, hbsL]; omega)]
                    have h1 : (bsL.push bp)[t]'(by simp only [Array.size_push, hbsL]; omega) =
                        (bsL.push bp)[bsL.size]'(by simp) := by
                      congr 1; rw [htEq, hbsL]
                    rw [h1, Array.getElem_push_eq, hLpLeaf.2.1 bp rfl]; simp [htEq]
                  · rw [Array.getElem_append_right (by simp only [Array.size_push, hbsL]; omega)]
                    have hltR : t - (bsL.push bp).size < bsR.size := by
                      simp only [Array.size_push, hbsL, hbsR]
                      rw [CD.coreFanBnds_len j] at ht
                      have his' : (CD.core_sig j).isLp = true := his
                      simp only [K4ShellSig.fanBlocks, his', ↓reduceIte] at ht
                      change t < 1 + s.gL + s.gR at ht; omega
                    have h0 := hLpLeaf.2.2 _ hltR
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltR, Option.getD_some] at h0
                    simp only [Array.size_push] at h0
                    simp [h0, htEq]
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
            have ha0 : cert.a = 0 := by
              have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); change env.c.a = 0; omega
            have his : s.isLp = false := CD.core_lp_guard ha0 j
            have h0 := sooFanStd_bs_isLeaf s.svStd s (CD.gbPrev j) (CD.gbNext j)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (CD.gbPrev j) s.gbStd))
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd (CD.gbNext j)))
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g) t (by
                rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd_bs_size]
                rw [CD.coreFanBnds_len j] at ht
                have his' : (CD.core_sig j).isLp = false := his
                simpa [K4ShellSig.fanBlocks, his', s, DPState.ofShellSig] using ht)
            rw [h0]; simp [his]
        refine ⟨hLt, ?_, ?_, ?_, ?_⟩
        · rw [hKeyEq, hBspAt.1]; exact hIsLeafIff
        · intro hnl; rw [hKeyEq, hBspAt.2.1]; exact hCutSp.1 hnl
        · rw [hKeyEq, hBspAt.2.2.1]; exact hCutSp.2.1
        · rw [hKeyEq, hBspAt.2.2.2]; exact hCutSp.2.2

private theorem k4Online_bnd_keys_doublePocket
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (ha3Ear2Ok : (if !env.c.maxC2 then true else if env.p.factoredC6 == 1 then
      (match buildFc6Entries env with
      | none => false
      | some es => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2FacItems env es)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf env es) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2UnfacItems env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env)) = true)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (j : Fin CD.R) {orient : K4Ear2Orient} {sT sM : Fin D.m} {gT gM : Nat}
    {hgT : 1 ≤ gT} {f1 f2 s1f s2f s3f : D.Face} {fanF : List D.Face}
    {fanB : List (Fin (materializeK4SliceCert env pi1 entries).B0)}
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    {t : Nat} (ht : t < fanB.length) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let i := fanB[t]'ht
    let idx := schemaBndIdxOf CD P sch i
    let sp := env.bndKeys.getD idx default
    idx < cert.bndBounds.size ∧
    (sp.bs.isLeaf = 1 ↔ isLeafBlock (E.blocks i) = true) ∧
    (isLeafBlock (E.blocks i) = false → sp.ck = (blockCutKind (E.blocks i)).toNat) ∧
    (sp.ci : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit ((finRotate cert.B0).symm i) then 1 else 0) ∧
    (sp.cj : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit (finRotate cert.B0 i) then 1 else 0) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  have hIn3 := hDom.a3_in_items j; rw [hst] at hIn3
  have hAlign3 := hDom.step_slots_aligned j; rw [hst] at hAlign3
  have hEndRot : (finRotate cert.B0)^[fanB.length] (CD.stepStartPos j) =
      CD.coreStartPos (finRotate CD.R j) := by
    have h := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.coreStartPos_next CD j; rw [hst] at h; exact h
  obtain ⟨hMaxC2, hIn3R⟩ := hIn3
  have hSL := CD.step_len_ok j; rw [hst] at hSL
  have hSb := hAutoDom.step_bounds j; rw [hst] at hSb
  have hNoLf := hSb.2.2.2.2.1
  have hGetFan : ∀ k (hk : k < fanB.length), fanB[k]'hk = (finRotate cert.B0)^[k] (CD.stepStartPos j) := fun k hk => by
    have := stepFanBnds_getElem CD j k (by simpa [hst, K4CorridorStep.fanBnds] using hk)
    simpa [hst, K4CorridorStep.fanBnds] using this
  have hLeafSpec : ∀ k (hk : k < fanB.length),
      isLeafBlock (E.blocks (fanB[k]'hk)) = (false && decide (k = 0)) := fun k hk => by
    simp [hNoLf _ (List.getElem_mem hk)]
  let s1 := DPState.ofShellSig (CD.core_sig j)
  let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
  let ck := fanB.map fun k => blockCutKind (E.blocks k)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  let pat := cutPatFromKinds false 0 ck pL pR
  let sh := buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
  have hCutSp := cutPatFromKinds_specs_eq E fanB (CD.stepStartPos j) (CD.coreStartPos (finRotate CD.R j))
    hGetFan hEndRot false 0 hLeafSpec t ht
  have hShBsSz : sh.bsBase.size = fanB.length := by
    rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape_bsBase_size, hSL]
  by_cases hFac : (env.p.factoredC6 == 1) = true
  · simp only [hFac, ↓reduceIte] at hIn3R
    obtain ⟨idx, hidx, _, hs1, hs2, hor, hgT', hgM', hpL, hpR, hpL2, hpR1, _, _, _, hWgt⟩ := hIn3R
    have hBuild : buildFc6Entries env = some entries := by
      simpa [hMaxC2, hFac] using hentSpec
    have hEntSpec := buildFc6Entries_mem_spec hBuild (List.getElem_mem hidx)
    have hShEq : (entries[idx]'hidx).sh = sh := by
      rw [hEntSpec.1, hs1, hs2, hor, hgT', hgM']
    have htG : t < gT + gM := by omega
    have hW := hWgt t htG
    have hHalfEq : ((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx
        ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
      have hltF : idx < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeFc6Certs env entries).size := by
        simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeFc6Certs, hidx]
      dsimp only [materializeK4SliceCert]
      simp only [hMaxC2, hFac, Bool.and_self, ↓reduceIte, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltF, Option.getD_some]
      simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeFc6Certs, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeFc6Cert]
    rw [hHalfEq, hEntSpec.2.2, hShEq] at hW
    have hkdLt : (ck.getD t .ord).toNat < 3 := by cases ck.getD t .ord <;> decide
    let cb := fanB.map fun k => decide (blockCutKind (E.blocks k) ≠ .ord)
    let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cb.getD (t - 1) false then 1 else 0)
    let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
    have hbpLt : bp < 2 := by dsimp only [bp]; split_ifs <;> decide
    have hbnLt : bn < 2 := by dsimp only [bn]; split_ifs <;> decide
    obtain ⟨bIdx, cv, hbOpt⟩ := fc6GetW_gt_halfNeg_bndSlotOpt hwf (by omega : t < sh.bsBase.size)
      hkdLt hbpLt hbnLt hW
    have hSlotB := bndSlotOpt_spec hcache hinit hbOpt
    have hAligned : fanB.map (schemaBndIdxOf CD P sch) =
        (applyFanCutPat 0 5 sh.fsBase sh.bsBase pat).2.map env.bndSlotOf := by
      simpa [sch, onlineAutomatonSchema, hFac, sh, s1, s2, ck, pL, pR, pat] using hAlign3.2
    have htB : t < (applyFanCutPat 0 5 sh.fsBase sh.bsBase pat).2.length := by
      rw [(applyFanCutPat_len 0 5 sh.fsBase sh.bsBase pat).2]; omega
    have hSlotEq : schemaBndIdxOf CD P sch (fanB[t]'ht) =
        env.bndSlotOf ((applyFanCutPat 0 5 sh.fsBase sh.bsBase pat).2[t]'htB) := by
      have h1 := List.getElem_of_eq hAligned (i := t) (by simp [ht])
      simpa [List.getElem_map] using h1
    have hKdEq : (ck.getD t .ord).toNat = (blockCutKind (E.blocks (fanB[t]'ht))).toNat := by
      rw [list_map_getD _ _ _ _ ht]
    have hBeEq : (if 0 < (ck.getD t .ord).toNat then (1 : Int) else 0) =
        if E.cutBit (fanB[t]'ht) then 1 else 0 := by
      rw [hKdEq, cutBit_eq_blockCutKind_or_leaf, hNoLf _ (List.getElem_mem ht), Bool.or_false]
      cases blockCutKind (E.blocks (fanB[t]'ht)) <;> rfl
    have hBpEq : (bp : Int) = if E.cutBit ((finRotate cert.B0).symm (fanB[t]'ht)) then 1 else 0 := by
      dsimp only [bp]
      by_cases ht0 : t = 0
      · have h0 : fanB[t]'ht = CD.stepStartPos j := by rw [hGetFan t ht, ht0]; rfl
        rw [h0, ht0]; simp only [beq_self_eq_true, ↓reduceIte, pL, cutPairAt]; simp
      · have hltP : t - 1 < fanB.length := by omega
        have hPrev : (finRotate cert.B0).symm (fanB[t]'ht) = fanB[t - 1]'hltP := by
          rw [hGetFan t ht, hGetFan (t - 1) hltP]
          have ht1 : (t - 1) + 1 = t := by omega
          conv_lhs => rw [← ht1, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        rw [beq_false_of_ne ht0]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [list_map_getD _ _ _ _ hltP, ← hPrev, cutBit_eq_blockCutKind_or_leaf,
          hNoLf _ (hPrev ▸ List.getElem_mem hltP), Bool.or_false]
        simp
    have hBnEq : (bn : Int) = if E.cutBit (finRotate cert.B0 (fanB[t]'ht)) then 1 else 0 := by
      dsimp only [bn]
      by_cases htN : t + 1 < gT + gM
      · have hltN : t + 1 < fanB.length := by omega
        have hNext : finRotate cert.B0 (fanB[t]'ht) = fanB[t + 1]'hltN := by
          rw [hGetFan t ht, hGetFan (t + 1) hltN, Function.iterate_succ_apply']
        simp only [htN, ↓reduceIte]
        rw [list_map_getD _ _ _ _ hltN, ← hNext, cutBit_eq_blockCutKind_or_leaf,
          hNoLf _ (hNext ▸ List.getElem_mem hltN), Bool.or_false]
        simp
      · have htL : t + 1 = fanB.length := by omega
        have hNext : finRotate cert.B0 (fanB[t]'ht) = CD.coreStartPos (finRotate CD.R j) := by
          rw [hGetFan t ht, ← Function.iterate_succ_apply' (finRotate cert.B0) t (CD.stepStartPos j),
            Nat.succ_eq_add_one, htL, hEndRot]
        simp only [htN, ↓reduceIte, pR, cutPairAt, hNext]; simp
    have hBspEq : (applyFanCutPat 0 5 sh.fsBase sh.bsBase pat).2[t]'htB =
        ⟨sh.bsBase.getD t default, (ck.getD t .ord).toNat,
          (if 0 < (ck.getD t .ord).toNat then 1 else 0) - (bp : Int),
          (if 0 < (ck.getD t .ord).toNat then 1 else 0) - (bn : Int)⟩ := by
      have hNl := hNoLf _ (List.getElem_mem ht)
      have hCkE : (pat.specs.getD t (0, 0, 0)).1 = (ck.getD t .ord).toNat := by
        rw [hCutSp.1 hNl, hKdEq]
      have hCiE : (pat.specs.getD t (0, 0, 0)).2.1 =
          (if 0 < (ck.getD t .ord).toNat then 1 else 0) - (bp : Int) := by
        rw [hCutSp.2.1, hBeEq, hBpEq]
      have hCjE : (pat.specs.getD t (0, 0, 0)).2.2 =
          (if 0 < (ck.getD t .ord).toNat then 1 else 0) - (bn : Int) := by
        rw [hCutSp.2.2, hBeEq, hBnEq]
      have hRaw := applyFanCutPat_bSpecs_getElem_oo0 5 sh.fsBase sh.bsBase pat t (by rw [hShBsSz]; exact ht)
      rw [hRaw, hCkE, hCiE, hCjE]
    dsimp only
    rw [hSlotEq, hBspEq, hSlotB.2.1]
    refine ⟨hSlotB.1, ?_, ?_, ?_, ?_⟩
    · rw [hSlotB.2.2.1]
      have h0 : (sh.bsBase.getD t default).isLeaf = 0 :=
        buildEar2Shape_bsBase_isLeaf env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM t (by rw [hShBsSz]; exact ht)
      have hnl : isLeafBlock (E.blocks (fanB[t]'ht)) = false := hNoLf _ (List.getElem_mem ht)
      dsimp only; rw [h0, hnl]; decide
    · intro _; rw [hSlotB.2.2.1]; exact hKdEq
    · rw [hSlotB.2.2.1]; rw [hBeEq, hBpEq]
    · rw [hSlotB.2.2.1]; rw [hBeEq, hBnEq]
  · simp only [hFac, Bool.false_eq_true, ↓reduceIte] at hIn3R
    simp only [hMaxC2, Bool.not_true, Bool.false_eq_true, hFac, ↓reduceIte] at ha3Ear2Ok
    obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3Ear2Ok hIn3R
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf at hEdge
    dsimp only [bind, Option.bind] at hEdge
    cases hpT : env.dm.pMap.getOpt sh.svT with
    | none => rw [hpT] at hEdge; cases hEdge
    | some psvT =>
      rw [hpT] at hEdge
      cases hpM : env.dm.pMap.getOpt sh.svM with
      | none => rw [hpM] at hEdge; cases hEdge
      | some psvM =>
        rw [hpM] at hEdge
        cases hrf : resolveFaceList env
            (mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) sh.ekRoot ::
              (applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).1) with
        | none => rw [hrf] at hEdge; cases hEdge
        | some rft =>
          rcases rft with ⟨fIdxs, pIdxs, fTot⟩
          rw [hrf] at hEdge; dsimp only at hEdge
          by_cases hpE : (!pIdxs.isEmpty) = true
          · simp only [hpE, ↓reduceIte] at hEdge; cases hEdge
          · simp only [hpE, Bool.false_eq_true, ↓reduceIte] at hEdge
            let bSpecs := (applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat).2
            cases hrb : resolveBndList env bSpecs with
            | none => rw [hrb] at hEdge; cases hEdge
            | some rbt =>
              rcases rbt with ⟨bIdxs, bTot⟩
              have hAligned : fanB.map (schemaBndIdxOf CD P sch) = bSpecs.map env.bndSlotOf := by
                rw [hAlign3.2]
                dsimp only [sch, onlineAutomatonSchema]
                simp only [hFac, Bool.false_eq_true, ↓reduceIte]; rfl
              have htB : t < bSpecs.length := by
                have := congrArg List.length hAligned; simp at this; omega
              have hSlotEq : schemaBndIdxOf CD P sch (fanB[t]'ht) = env.bndSlotOf (bSpecs[t]'htB) := by
                have h1 := List.getElem_of_eq hAligned (i := t) (by simp [ht])
                simpa [List.getElem_map] using h1
              obtain ⟨bIdx, bVal, hbOpt⟩ := (resolveBndList_mem_spec env bSpecs bIdxs bTot hrb).2 (bSpecs[t]'htB) (List.getElem_mem htB)
              have hSlotB := bndSlotOpt_spec hcache hinit hbOpt
              have hLt : env.bndSlotOf (bSpecs[t]'htB) < cert.bndBounds.size := by rw [hSlotB.2.1]; exact hSlotB.1
              have hKeyEq : env.bndKeys.getD (env.bndSlotOf (bSpecs[t]'htB)) default = bSpecs[t]'htB := by
                rw [hSlotB.2.1]; exact hSlotB.2.2.1
              dsimp only; rw [hSlotEq]
              have htBs : t < sh.bsBase.size := by omega
              have hBspAt := applyFanCutPat_bSpecs_getElem env.p.ooCutSep 5 sh.fsBase sh.bsBase pat t htBs
              refine ⟨hLt, ?_, ?_, ?_, ?_⟩
              · rw [hKeyEq, hBspAt.1]
                have h0 : (sh.bsBase.getD t default).isLeaf = 0 :=
                  buildEar2Shape_bsBase_isLeaf env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM t htBs
                have hnl : isLeafBlock (E.blocks (fanB[t]'ht)) = false := hNoLf _ (List.getElem_mem ht)
                rw [h0, hnl]; decide
              · intro hnl; rw [hKeyEq, hBspAt.2.1]; exact hCutSp.1 hnl
              · rw [hKeyEq, hBspAt.2.2.1]; exact hCutSp.2.1
              · rw [hKeyEq, hBspAt.2.2.2]; exact hCutSp.2.2

private theorem k4Online_bnd_keys_step
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (ha3EarOk : (if env.c.allowS1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3EarItems env)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) else true) = true)
    (ha3Ear2Ok : (if !env.c.maxC2 then true else if env.p.factoredC6 == 1 then
      (match buildFc6Entries env with
      | none => false
      | some es => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2FacItems env es)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf env es) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2UnfacItems env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env)) = true)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD)
    (hNoLeafStep : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
      | _ => True)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (j : Fin CD.R) (i : Fin (materializeK4SliceCert env pi1 entries).B0)
    (hiStep : i ∈ (CD.step j).fanBnds) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let idx := schemaBndIdxOf CD P sch i
    let sp := env.bndKeys.getD idx default
    idx < cert.bndBounds.size ∧
    (sp.bs.isLeaf = 1 ↔ isLeafBlock (E.blocks i) = true) ∧
    (isLeafBlock (E.blocks i) = false → sp.ck = (blockCutKind (E.blocks i)).toNat) ∧
    (sp.ci : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit ((finRotate cert.B0).symm i) then 1 else 0) ∧
    (sp.cj : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit (finRotate cert.B0 i) then 1 else 0) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have haLe1 := sliceEnv_a_le_one hwf
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  have hIn3 := hDom.a3_in_items j
  have hAlign3 := hDom.step_slots_aligned j
  have hEndRot : (finRotate cert.B0)^[(CD.step j).fanBnds.length] (CD.stepStartPos j) =
      CD.coreStartPos (finRotate CD.R j) := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.coreStartPos_next CD j
  cases hst : CD.step j with
  | directSSO _ => rw [hst] at hiStep; simp [K4CorridorStep.fanBnds] at hiStep
  | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
    rw [hst] at hiStep hIn3 hAlign3 hEndRot
    dsimp only [K4CorridorStep.fanBnds] at hiStep hEndRot
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiStep
    obtain ⟨hAllow, hMem3⟩ := hIn3
    simp only [hAllow, ↓reduceIte] at ha3EarOk
    obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3EarOk hMem3
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hEdge
    dsimp only [bind, Option.bind] at hEdge
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let tipS := DPState.ofShellSig tipSig
    let ck := fanB.map fun k => blockCutKind (E.blocks k)
    let pL := cutPairAt E (CD.stepStartPos j)
    let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    let pat := cutPatFromKinds tipS.isLp tipS.gL ck pL pR
    let shp := a3EarShapeOf env s1 s2 tipS
    let bSpecs := (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 shp.2.2.1 shp.2.2.2.1 pat).2
    cases hpsv : env.dm.pMap.getOpt shp.1 with
    | none => rw [hpsv] at hEdge; cases hEdge
    | some psvT =>
      rw [hpsv] at hEdge
      cases hrf : resolveFaceList env
          (mkDSSFace env.p s1 s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default) shp.2.1 ::
           (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 shp.2.2.1 shp.2.2.2.1 pat).1) with
      | none => rw [hrf] at hEdge; cases hEdge
      | some rft =>
        rw [hrf] at hEdge
        cases hrb : resolveBndList env bSpecs with
        | none => rw [hrb] at hEdge; cases hEdge
        | some rbt =>
          rcases rbt with ⟨bIdxs, bTot⟩
          have hAligned : fanB.map (schemaBndIdxOf CD P sch) = bSpecs.map env.bndSlotOf := hAlign3.2.1
          have hLenEq : bSpecs.length = fanB.length := by
            have := congrArg List.length hAligned; simp at this; exact this.symm
          have htB : t < bSpecs.length := by omega
          have hSlotEq : schemaBndIdxOf CD P sch (fanB[t]'ht) = env.bndSlotOf (bSpecs[t]'htB) := by
            have h1 := List.getElem_of_eq hAligned (i := t) (by simp [ht])
            simpa [List.getElem_map] using h1
          obtain ⟨bIdx, bVal, hbOpt⟩ := (resolveBndList_mem_spec env bSpecs bIdxs bTot hrb).2 (bSpecs[t]'htB) (List.getElem_mem htB)
          have hSlotB := bndSlotOpt_spec hcache hinit hbOpt
          have hLt : env.bndSlotOf (bSpecs[t]'htB) < cert.bndBounds.size := by
            rw [hSlotB.2.1]; exact hSlotB.1
          have hKeyEq : env.bndKeys.getD (env.bndSlotOf (bSpecs[t]'htB)) default = bSpecs[t]'htB := by
            rw [hSlotB.2.1]; exact hSlotB.2.2.1
          dsimp only
          rw [hSlotEq]
          have htBs : t < shp.2.2.2.1.size := by
            rw [← (applyFanCutPat_len (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 shp.2.2.1 shp.2.2.2.1 pat).2]
            exact htB
          have hBspAt := applyFanCutPat_bSpecs_getElem
            (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 shp.2.2.1 shp.2.2.2.1 pat t htBs
          have hNdFan : fanB.Nodup := by
            have := (bnds_cyclic_nodup CD j).2; rwa [hst] at this
          have hSL := CD.step_len_ok j; rw [hst] at hSL
          have hSb := hAutoDom.step_bounds j; rw [hst] at hSb
          have hGetFan : ∀ k (hk : k < fanB.length), fanB[k]'hk = (finRotate cert.B0)^[k] (CD.stepStartPos j) := fun k hk => by
            have := stepFanBnds_getElem CD j k (by simpa [hst, K4CorridorStep.fanBnds] using hk)
            simpa [hst, K4CorridorStep.fanBnds] using this
          have hLeafSpec : ∀ k (hk : k < fanB.length),
              isLeafBlock (E.blocks (fanB[k]'hk)) = (tipS.isLp && decide (k = tipS.gL)) := by
            intro k hk
            cases his : tipS.isLp with
            | false =>
              have hnl := hNoLeafStep j; rw [hst] at hnl
              simp [hnl his _ (List.getElem_mem hk)]
            | true =>
              simp only [Bool.true_and]
              have his' : tipSig.isLp = true := his
              have hLfAt := (hSb.2.2.2 his').2.2.2.2.2.2.2
              have hglLt : tipS.gL < fanB.length := by
                rw [hSL.1, K4ShellSig.fanBlocks]; simp only [his', ↓reduceIte, tipS, DPState.ofShellSig]; omega
              have hLfBool : isLeafBlock (E.blocks (fanB[tipS.gL]'hglLt)) = true := by
                have hgd : fanB.getD tipS.gL (CD.stepStartPos j) = fanB[tipS.gL]'hglLt := by
                  simp [List.getD, List.getElem?_eq_getElem hglLt]
                rw [← hgd]; exact (Finset.mem_filter.mp hLfAt).2
              by_cases hkeq : k = tipS.gL
              · subst hkeq; simp [hLfBool]
              · simp only [hkeq, decide_false]
                have hUniq := leaf_at_unique_of_a_le_one CD haLe1 hLfBool
                cases hb : isLeafBlock (E.blocks (fanB[k]'hk)) with
                | false => rfl
                | true =>
                  have hEq := hUniq _ hb
                  exact (hkeq (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNdFan)
                    (a₁ := ⟨k, hk⟩) (a₂ := ⟨tipS.gL, hglLt⟩) hEq))).elim
          have hCutSp := cutPatFromKinds_specs_eq E fanB (CD.stepStartPos j) (CD.coreStartPos (finRotate CD.R j))
            hGetFan hEndRot tipS.isLp tipS.gL hLeafSpec t ht
          have hIsLeafIff : (shp.2.2.2.1.getD t default).isLeaf = 1 ↔
              isLeafBlock (E.blocks (fanB[t]'ht)) = true := by
            rw [hLeafSpec t ht]
            dsimp only [shp, a3EarShapeOf]
            by_cases ha1 : (env.c.a == 1) = true
            · simp only [ha1, ↓reduceIte]
              have hLpLen := sooFanLp_lengths tipS s1.gbR s2.gbL
              have hLpLeaf := sooFanLp_bs_isLeaf tipS s1.gbR s2.gbL
              cases hsp : sooFanLp tipS s1.gbR s2.gbL with
              | mk fL rest =>
                rcases rest with ⟨bsL, padOpt, bsR⟩
                rw [hsp] at hLpLen hLpLeaf; dsimp only at hLpLen hLpLeaf ⊢
                cases his : tipS.isLp with
                | false =>
                  simp only [his, Bool.false_eq_true, ↓reduceIte] at hLpLen
                  obtain ⟨rfl, hbsL, _, _, _, _⟩ := hLpLen
                  have hltL : t < bsL.size := by
                    rw [hbsL]; rw [hSL.1] at ht
                    have his' : tipSig.isLp = false := his
                    simpa [K4ShellSig.fanBlocks, his', tipS, DPState.ofShellSig] using ht
                  have h0 := hLpLeaf.1 t hltL
                  dsimp only; rw [h0]; simp
                | true =>
                  simp only [his, ↓reduceIte] at hLpLen
                  obtain ⟨⟨bp, rfl, _, _⟩, hbsL, hbsR, _, _, _, _⟩ := hLpLen
                  dsimp only
                  have hltApp : t < (bsL.push bp ++ bsR).size := by
                    simp only [Array.size_append, Array.size_push, hbsL, hbsR]
                    rw [hSL.1] at ht; have his' : tipSig.isLp = true := his
                    simp only [K4ShellSig.fanBlocks, his', ↓reduceIte] at ht
                    change t < 1 + tipS.gL + tipS.gR at ht; omega
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltApp, Option.getD_some]
                  by_cases htL : t < tipS.gL
                  · rw [Array.getElem_append_left (by simp only [Array.size_push, hbsL]; omega),
                      Array.getElem_push_lt (by rw [hbsL]; exact htL)]
                    have h0 := hLpLeaf.1 t (by rw [hbsL]; exact htL)
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hbsL]; exact htL),
                      Option.getD_some] at h0
                    simp [h0, show t ≠ tipS.gL by omega]
                  · by_cases htEq : t = tipS.gL
                    · rw [Array.getElem_append_left (by simp only [Array.size_push, hbsL]; omega)]
                      have h1 : (bsL.push bp)[t]'(by simp only [Array.size_push, hbsL]; omega) =
                          (bsL.push bp)[bsL.size]'(by simp) := by
                        congr 1; rw [htEq, hbsL]
                      rw [h1, Array.getElem_push_eq, hLpLeaf.2.1 bp rfl]; simp [htEq]
                    · rw [Array.getElem_append_right (by simp only [Array.size_push, hbsL]; omega)]
                      have hltR : t - (bsL.push bp).size < bsR.size := by
                        simp only [Array.size_push, hbsL, hbsR]
                        rw [hSL.1] at ht; have his' : tipSig.isLp = true := his
                        simp only [K4ShellSig.fanBlocks, his', ↓reduceIte] at ht
                        change t < 1 + tipS.gL + tipS.gR at ht; omega
                      have h0 := hLpLeaf.2.2 _ hltR
                      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltR, Option.getD_some] at h0
                      simp only [Array.size_push] at h0
                      simp [h0, htEq]
            · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
              have ha0 : cert.a = 0 := by
                have hne := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr ha1); change env.c.a = 0; omega
              have his : tipS.isLp = false := hSL.2.2 ha0
              have h0 := buildEar1StdShape_bs_isLeaf env.p s1 s2 tipS.g t (by
                rw [hSL.1] at ht; have his' : tipSig.isLp = false := his
                simpa [K4ShellSig.fanBlocks, his', tipS, DPState.ofShellSig] using ht)
              rw [h0]; simp [his]
          refine ⟨hLt, ?_, ?_, ?_, ?_⟩
          · rw [hKeyEq, hBspAt.1]; exact hIsLeafIff
          · intro hnl; rw [hKeyEq, hBspAt.2.1]; exact hCutSp.1 hnl
          · rw [hKeyEq, hBspAt.2.2.1]; exact hCutSp.2.1
          · rw [hKeyEq, hBspAt.2.2.2]; exact hCutSp.2.2
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    rw [hst] at hiStep; dsimp only [K4CorridorStep.fanBnds] at hiStep
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiStep
    exact k4Online_bnd_keys_doublePocket hcache hinit ha3Ear2Ok hentSpec D E P CD hDom hAutoDom j hst ht

/-- **Unconditional Boundary Slot-Bound & Exact Key Recovery (`bndIdx_lt`, `isLeaf`, `ck`, `ci`, `cj`)**:
directly from `checkK4OnlineSliceEnv env = true`, `hDom`, `hNoLeafInNonLp`, and `hAutoDom`,
recovers `schemaBndIdxOf CD P sch i < cert.bndBounds.size` AND exact `BSpec` metadata
(`isLeaf`, `ck`, `ci`, `cj`) for EVERY `i: Fin cert.B0` across `a1`, `singlePocket`,
and `doublePocket` (unfactored AND factored `C6`). -/
theorem k4Online_bnd_keys_of_sliceEnv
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
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD)
    (hNoLeafInNonLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True))
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (i : Fin (materializeK4SliceCert env pi1 entries).B0) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let idx := schemaBndIdxOf CD P sch i
    let sp := env.bndKeys.getD idx default
    idx < cert.bndBounds.size ∧
    (sp.bs.isLeaf = 1 ↔ isLeafBlock (E.blocks i) = true) ∧
    (isLeafBlock (E.blocks i) = false → sp.ck = (blockCutKind (E.blocks i)).toNat) ∧
    (sp.ci : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit ((finRotate cert.B0).symm i) then 1 else 0) ∧
    (sp.cj : Int) = (if E.cutBit i then (1 : Int) else 0) - (if E.cutBit (finRotate cert.B0 i) then 1 else 0) := by
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcoreF : (!coreOk) = true
  · simp only [hcoreF, ↓reduceIte] at hSlUnf; cases hSlUnf
  · simp only [hcoreF, Bool.false_eq_true, ↓reduceIte, hpi1] at hSlUnf
    simp only [Bool.and_eq_true] at hSlUnf
    rcases hSlUnf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ha3EarOk⟩, ha3Ear2Ok⟩
    have hMemAll : i ∈ (List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds :=
      (corridorBndsPerm CD).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
    rw [List.mem_flatMap] at hMemAll
    obtain ⟨j, _, hiJ⟩ := hMemAll
    rcases List.mem_append.mp hiJ with hiCore | hiStep
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiCore
      exact k4Online_bnd_keys_core hcache hinit hpi1 D E P CD hDom hNoLeafInNonLp.1 hAutoDom j t ht
    · exact k4Online_bnd_keys_step hcache hinit ha3EarOk ha3Ear2Ok hentSpec D E P CD hDom hNoLeafInNonLp.2 hAutoDom j i hiStep

private theorem splitFaceSlots_mem_bounds {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fks : List FKey} {fIdxs pIdxs : List Nat} {tot : Int}
    (hrf : resolveFaceList env fks = some (fIdxs, pIdxs, tot)) :
    (∀ idx ∈ (splitFaceSlots env fks).1, idx < env.faceBounds.size) ∧
    (∀ idx ∈ (splitFaceSlots env fks).2, idx < env.padBounds.size) ∧
    (pIdxs = [] → ∀ fk ∈ fks, env.faceSlotOf fk < env.faceBounds.size) := by
  obtain ⟨hSp, hF, hP⟩ := resolveFaceList_mem_spec env fks fIdxs pIdxs tot hrf
  have h1 : ∀ idx ∈ (splitFaceSlots env fks).1, idx < env.faceBounds.size := by
    intro idx hidx
    have hgo : ∀ l : List FKey,
        (∀ fk ∈ l, fk.tag ≠ tPAD → ∃ i v, env.faceSlotOpt fk = some (i, v)) →
        idx ∈ (splitFaceSlots env l).1 → idx < env.faceBounds.size := by
      intro l
      induction l with
      | nil => intro _ hm; simp [splitFaceSlots] at hm
      | cons fk rest ih =>
        intro hl hm
        unfold splitFaceSlots at hm
        by_cases htag : (fk.tag == tPAD) = true
        · simp only [htag, ↓reduceIte] at hm
          exact ih (fun x hx hne => hl x (List.mem_cons_of_mem _ hx) hne) hm
        · simp only [htag, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · obtain ⟨i, v, hopt⟩ := hl fk (List.mem_cons_self ..)
              (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr htag))
            have hs := faceSlotOpt_spec hcache hinit hopt
            rw [hs.2.1]; exact hs.1
          · exact ih (fun x hx hne => hl x (List.mem_cons_of_mem _ hx) hne) hrest
    exact hgo fks hF hidx
  have h2 : ∀ idx ∈ (splitFaceSlots env fks).2, idx < env.padBounds.size := by
    intro idx hidx
    have hgo : ∀ l : List FKey,
        (∀ fk ∈ l, fk.tag = tPAD → ∃ i v, env.padSlotOpt fk = some (i, v)) →
        idx ∈ (splitFaceSlots env l).2 → idx < env.padBounds.size := by
      intro l
      induction l with
      | nil => intro _ hm; simp [splitFaceSlots] at hm
      | cons fk rest ih =>
        intro hl hm
        unfold splitFaceSlots at hm
        by_cases htag : (fk.tag == tPAD) = true
        · simp only [htag, ↓reduceIte, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · obtain ⟨i, v, hopt⟩ := hl fk (List.mem_cons_self ..) (beq_iff_eq.mp htag)
            have hs := padSlotOpt_spec hcache hinit hopt
            rw [hs.2.1]; exact hs.1
          · exact ih (fun x hx heq => hl x (List.mem_cons_of_mem _ hx) heq) hrest
        · simp only [htag, Bool.false_eq_true, ↓reduceIte] at hm
          exact ih (fun x hx heq => hl x (List.mem_cons_of_mem _ hx) heq) hm
    exact hgo fks hP hidx
  have h3 : pIdxs = [] → ∀ fk ∈ fks, env.faceSlotOf fk < env.faceBounds.size := by
    intro hNil fk hfk
    have hne : fk.tag ≠ tPAD := by
      intro heq
      have hlen := (splitFaceSlots_len env fks).2
      have hpos : 0 < (fks.filter fun x => x.tag == tPAD).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hfk, beq_iff_eq.mpr heq⟩)
      have h0 : (splitFaceSlots env fks).2.length = 0 := by rw [← hSp, hNil]; rfl
      omega
    obtain ⟨i, v, hopt⟩ := hF fk hfk hne
    have hs := faceSlotOpt_spec hcache hinit hopt
    rw [hs.2.1]; exact hs.1
  exact ⟨h1, h2, h3⟩

private theorem k4Online_step_face_pad_bounds
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (ha3Ok : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true)
    (ha3EarOk : (if env.c.allowS1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3EarItems env)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) else true) = true)
    (ha3Ear2Ok : (if !env.c.maxC2 then true else if env.p.factoredC6 == 1 then
      (match buildFc6Entries env with
      | none => false
      | some es => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2FacItems env es)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf env es) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (a3Ear2UnfacItems env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env)) = true)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD)
    (j : Fin CD.R) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    (∀ idx ∈ (CD.dssFace j :: (CD.step j).nonDssFaces).map (schemaFaceIdxOf CD P sch),
      idx < cert.faceBounds.size) ∧
    (∀ idx ∈ (CD.step j).fanPads.map (schemaPadIdxOf CD P sch), idx < cert.padBounds.size) := by
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  have hIn3 := hDom.a3_in_items j
  have hAl3 := hDom.step_slots_aligned j
  cases hst : CD.step j with
  | directSSO fSso =>
    rw [hst] at hIn3 hAl3
    obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3Ok hIn3.1
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
    cases hf1 : env.faceSlotOpt (mkDSSFace _ _ _ _ _) with
    | none => rw [hf1] at hEdge; cases hEdge
    | some p1 =>
      rw [hf1] at hEdge
      cases hf2 : env.faceSlotOpt (mkSSOFace _ _ _ _ _) with
      | none => rw [hf2] at hEdge; cases hEdge
      | some p2 =>
        have hs1 := faceSlotOpt_spec hcache hinit hf1
        have hs2 := faceSlotOpt_spec hcache hinit hf2
        refine ⟨fun idx hidx => ?_, fun _ h => by simp [K4CorridorStep.fanPads] at h⟩
        simp only [K4CorridorStep.nonDssFaces, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl
        · rw [hAl3.1]; change env.faceSlotOf _ < _; rw [hs1.2.1]; exact hs1.1
        · rw [hAl3.2]; change env.faceSlotOf _ < _; rw [hs2.2.1]; exact hs2.1
  | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
    rw [hst] at hIn3 hAl3
    obtain ⟨hAllow, hMem3⟩ := hIn3
    simp only [hAllow, ↓reduceIte] at ha3EarOk
    obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3EarOk hMem3
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
    cases hpsv : env.dm.pMap.getOpt _ with
    | none => rw [hpsv] at hEdge; cases hEdge
    | some _ =>
      rw [hpsv] at hEdge
      cases hrf : resolveFaceList env _ with
      | none => rw [hrf] at hEdge; cases hEdge
      | some rft =>
        rcases rft with ⟨fIdxs, pIdxs, fTot⟩
        have hSp := splitFaceSlots_mem_bounds hcache hinit hrf
        refine ⟨fun idx hidx => ?_, fun idx hidx => ?_⟩
        · change idx ∈ (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map (schemaFaceIdxOf CD P sch) at hidx
          rw [hAl3.1] at hidx; exact hSp.1 idx hidx
        · dsimp only [K4CorridorStep.fanPads] at hidx
          rw [hAl3.2.2] at hidx; exact hSp.2.1 idx hidx
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    rw [hst] at hIn3 hAl3
    obtain ⟨hMaxC2, hIn3R⟩ := hIn3
    refine ⟨fun idx hidx => ?_, fun _ h => by simp [K4CorridorStep.fanPads] at h⟩
    change idx ∈ (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map (schemaFaceIdxOf CD P sch) at hidx
    rw [hAl3.1] at hidx
    by_cases hFac : (env.p.factoredC6 == 1) = true
    · simp only [hFac, ↓reduceIte] at hIn3R
      obtain ⟨entIdx, hentIdx, hMemF, hs1, hs2, hor, hgT', hgM', _⟩ := hIn3R
      have hBuild : buildFc6Entries env = some entries := by simpa [hMaxC2, hFac] using hentSpec
      simp only [hMaxC2, Bool.not_true, Bool.false_eq_true, hFac, ↓reduceIte, hBuild] at ha3Ear2Ok
      obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3Ear2Ok hMemF
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
      rw [List.getElem?_eq_getElem hentIdx] at hEdge; dsimp only at hEdge
      cases hfDss : env.faceSlotOpt (mkDSSFace env.p (entries[entIdx]'hentIdx).s1
          (entries[entIdx]'hentIdx).s2 (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
          (entries[entIdx]'hentIdx).sh.ekRoot) with
      | none => rw [hfDss] at hEdge; cases hEdge
      | some pDss =>
        have hEntSp := buildFc6Entries_mem_spec hBuild (List.getElem_mem hentIdx)
        have hShEq : (entries[entIdx]'hentIdx).sh =
            buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
              (DPState.ofShellSig (CD.core_sig (finRotate CD.R j)))
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM := by
          rw [hEntSp.1, hs1, hs2, hor, hgT', hgM']
        have hDssSp := faceSlotOpt_spec hcache hinit hfDss
        have hBaseB := (splitFaceSlots_mem_bounds hcache hinit hEntSp.2.1).2.2 rfl
        dsimp only [sch, onlineAutomatonSchema] at hidx
        simp only [hFac, ↓reduceIte, List.map_cons, List.mem_cons] at hidx
        rcases hidx with rfl | h2
        · rw [← hShEq, ← hs1, ← hs2, hDssSp.2.1]; exact hDssSp.1
        · obtain ⟨fk, hfk, rfl⟩ := List.mem_map.mp h2
          exact hBaseB fk (by rwa [hShEq])
    · simp only [hFac, Bool.false_eq_true, ↓reduceIte] at hIn3R
      simp only [hMaxC2, Bool.not_true, Bool.false_eq_true, hFac, ↓reduceIte] at ha3Ear2Ok
      obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha3Ear2Ok hIn3R
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
      cases hpT : env.dm.pMap.getOpt _ with
      | none => rw [hpT] at hEdge; cases hEdge
      | some _ =>
        rw [hpT] at hEdge
        cases hpM : env.dm.pMap.getOpt _ with
        | none => rw [hpM] at hEdge; cases hEdge
        | some _ =>
          rw [hpM] at hEdge
          cases hrf : resolveFaceList env _ with
          | none => rw [hrf] at hEdge; cases hEdge
          | some rft =>
            rcases rft with ⟨fIdxs, pIdxs, fTot⟩
            rw [hrf] at hEdge; dsimp only at hEdge
            by_cases hpE : (!pIdxs.isEmpty) = true
            · simp only [hpE, ↓reduceIte] at hEdge; cases hEdge
            · have hpNil : pIdxs = [] := by cases pIdxs <;> simp_all
              have hBaseB := (splitFaceSlots_mem_bounds hcache hinit hrf).2.2 hpNil
              dsimp only [sch, onlineAutomatonSchema] at hidx
              simp only [hFac, Bool.false_eq_true, ↓reduceIte] at hidx
              obtain ⟨fk, hfk, rfl⟩ := List.mem_map.mp hidx
              exact hBaseB fk hfk

/-- **Unconditional Face & Pad Slot-Bound Recovery (`faceIdx_lt`, `padIdx_lt`)**:
directly from `checkK4OnlineSliceEnv env = true`, `hMatch`, and `hDom`, proves
`schemaFaceIdxOf CD P sch f < cert.faceBounds.size` for EVERY `f ∈ E.survivingFaces`
and `schemaPadIdxOf CD P sch i < cert.padBounds.size` for EVERY
`i ∈ excisedLeafPadBlocks E`. -/
theorem k4Online_face_pad_bounds_of_sliceEnv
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
    (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hDom : K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P
      (onlineAutomatonSchema env entries) env entries CD) :
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    (∀ f ∈ E.survivingFaces, schemaFaceIdxOf CD P sch f < cert.faceBounds.size) ∧
    (∀ i ∈ excisedLeafPadBlocks E, schemaPadIdxOf CD P sch i < cert.padBounds.size) := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcoreF : (!coreOk) = true
  · simp only [hcoreF, ↓reduceIte] at hSlUnf; cases hSlUnf
  · simp only [hcoreF, Bool.false_eq_true, ↓reduceIte, hpi1] at hSlUnf
    have hCoreT : coreOk = true := by cases hc : coreOk <;> simp [hc] at hcoreF ⊢
    simp only [Bool.and_eq_true] at hSlUnf
    rcases hSlUnf with ⟨⟨⟨⟨⟨_, ha2_1Ok⟩, ha2_pOk⟩, ha3Ok⟩, ha3EarOk⟩, ha3Ear2Ok⟩
    have hA1FacePad (j : Fin CD.R) :
        (∀ idx ∈ (CD.coreFanFaces j).map (schemaFaceIdxOf CD P sch), idx < cert.faceBounds.size) ∧
        (∀ idx ∈ (CD.coreFanPads j).map (schemaPadIdxOf CD P sch), idx < cert.padBounds.size) := by
      obtain ⟨ew, hEdge⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
      cases hpsv : env.dm.pMap.getOpt _ with
      | none => rw [hpsv] at hEdge; cases hEdge
      | some _ =>
        rw [hpsv] at hEdge
        cases hrf : resolveFaceList env _ with
        | none => rw [hrf] at hEdge; cases hEdge
        | some rft =>
          rcases rft with ⟨fIdxs, pIdxs, fTot⟩
          have hSp := splitFaceSlots_mem_bounds hcache hinit hrf
          have hAl := hDom.a1_slots_aligned j
          exact ⟨fun idx hidx => by rw [hAl.1] at hidx; exact hSp.1 idx hidx,
                 fun idx hidx => by rw [hAl.2.2] at hidx; exact hSp.2.1 idx hidx⟩
    have hStepFacePad (j : Fin CD.R) :=
      k4Online_step_face_pad_bounds hcache hinit ha3Ok ha3EarOk ha3Ear2Ok hentSpec D E P CD hDom j
    refine ⟨fun f hf => ?_, fun i hi => ?_⟩
    · by_cases hfDdd : f ∈ dddFaces D
      · by_cases hIc : env.c.useIc = true
        · have hCoreIc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env = true := by
            simpa [coreOk, hIc] using hCoreT
          obtain ⟨ct, r, _, hrMem, _, _, hDddMap, _⟩ := hDom.intCore_mem hIc
          obtain ⟨row, hRow, _⟩ := streamAllOpt_some_of_mem hCoreIc hrMem
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreRowOf at hRow
          cases hM : r.dddFs.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) with
          | none => rw [hM] at hRow; cases hRow
          | some dddIdxs =>
            have hMemSlot : schemaFaceIdxOf CD P sch f ∈ r.dddFs.toList.map env.faceSlotOf :=
              hDddMap.mem_iff.mpr (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hfDdd, rfl⟩)
            rw [List.mem_map] at hMemSlot
            obtain ⟨fk, hfkMem, hfkEq⟩ := hMemSlot
            rw [← hfkEq]
            have hMList : ∃ xs : List Nat,
                r.dddFs.toList.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) = some xs := by
              rw [Array.mapM_eq_mapM_toList] at hM
              cases hl : r.dddFs.toList.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) with
              | none => rw [hl] at hM; cases hM
              | some xs => exact ⟨xs, rfl⟩
            obtain ⟨xs, hxs⟩ := hMList
            have hElemOpt : ∀ (l : List FKey) (ys : List Nat),
                l.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) = some ys →
                ∀ x ∈ l, ∃ idx val, env.faceSlotOpt x = some (idx, val) := by
              intro l
              induction l with
              | nil => intro _ _ _ hx; cases hx
              | cons a rest ih =>
                intro ys hys x hx
                rw [List.mapM_cons] at hys
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hys
                obtain ⟨ia, hfa, ys', hmr, _⟩ := hys
                rcases List.mem_cons.mp hx with rfl | hrest
                · obtain ⟨pa, hpa, _⟩ := hfa; exact ⟨pa.1, pa.2, hpa⟩
                · exact ih ys' hmr x hrest
            obtain ⟨idx, val, hfs⟩ := hElemOpt r.dddFs.toList xs hxs fk hfkMem
            have hsp := faceSlotOpt_spec hcache hinit hfs
            rw [hsp.2.1]; exact hsp.1
        · have hIcF : env.c.useIc = false := Bool.eq_false_iff.mpr hIc
          have hCondB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env = true := by
            have h1 : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env) = true := by
              simpa [coreOk, hIcF] using hCoreT
            exact (Bool.and_eq_true _ _).mp h1 |>.1
          set hTri := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P hfDdd
          set v0 := hTri.choose; set v1 := hTri.choose_spec.choose; set v2 := hTri.choose_spec.choose_spec.choose
          obtain ⟨h01, h12, h20, hv0, hv1, hv2, hfv, hle01, hle12⟩ := hTri.choose_spec.choose_spec.choose_spec
          change v0 ≠ v1 at h01; change v1 ≠ v2 at h12; change v2 ≠ v0 at h20
          change v0 ∈ DeepSites D at hv0; change v1 ∈ DeepSites D at hv1; change v2 ∈ DeepSites D at hv2
          change P.tauOf v0 ≤ P.tauOf v1 at hle01; change P.tauOf v1 ≤ P.tauOf v2 at hle12
          have hdGe3 : 3 ≤ env.c.d := by
            have hsub : ({v0, v1, v2} : Finset (Fin D.m)) ⊆ DeepSites D := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hc3 : ({v0, v1, v2} : Finset (Fin D.m)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm]), Finset.card_pair h12]
            have hle := Finset.card_le_card hsub
            rw [hc3, DeepSites_card, hMatch.d_eq] at hle; exact hle
          have hfHiGe1 : 1 ≤ env.c.fHi := by
            have h1 : 1 ≤ (dddFaces D).card := Finset.card_pos.mpr ⟨f, hfDdd⟩
            have h2 := hMatch.f_le; change (dddFaces D).card ≤ env.c.fHi at h2; omega
          have hNotPrune : env.isD1Prune = false := hDom.isD1Prune_false (by change 1 < env.c.d; omega)
          have ht0 : P.tauOf v0 < env.tauAll.size := by
            have h := (P.tau_lt v0 hv0).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
          have ht1 : P.tauOf v1 < env.tauAll.size := by
            have h := (P.tau_lt v1 hv1).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
          have ht2 : P.tauOf v2 < env.tauAll.size := by
            have h := (P.tau_lt v2 hv2).1; change _ < env.certPTau.size at h; rwa [hwf.pTau_sz] at h
          have hInB : (P.tauOf v0, P.tauOf v1, P.tauOf v2) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBItems env := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBItems
            have hCond : (!env.c.useIc && decide (1 < env.c.d) &&
                (env.c.a == 0 || decide (1 ≤ env.c.fHi)) && !env.isD1Prune) = true := by
              simp [hIcF, hNotPrune, show 1 < env.c.d by omega, hfHiGe1]
            simp only [hCond, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨P.tauOf v0, ht0, P.tauOf v1 - P.tauOf v0, by omega,
              P.tauOf v2 - P.tauOf v1, by omega, ?_⟩
            have h1 : P.tauOf v0 + (P.tauOf v1 - P.tauOf v0) = P.tauOf v1 := by omega
            have h2 : P.tauOf v1 + (P.tauOf v2 - P.tauOf v1) = P.tauOf v2 := by omega
            simp only [h1, h2]
          obtain ⟨row, hRow, _⟩ := streamAllOpt_some_of_mem hCondB hInB
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBRowOf at hRow; dsimp only [bind, Option.bind] at hRow
          cases hfs : env.faceSlotOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace env.c.a
              (env.tauAll.getD (P.tauOf v0) default)
              (env.tauAll.getD (P.tauOf v1) default)
              (env.tauAll.getD (P.tauOf v2) default)) with
          | none => rw [hfs] at hRow; cases hRow
          | some p =>
            have hsp := faceSlotOpt_spec hcache hinit hfs
            unfold schemaFaceIdxOf; simp only [hfDdd, ↓reduceDIte, onlineAutomatonSchema]
            change env.faceSlotOf (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace env.c.a
              (env.tauAll.getD (P.tauOf v0) default)
              (env.tauAll.getD (P.tauOf v1) default)
              (env.tauAll.getD (P.tauOf v2) default)) < _
            rw [hsp.2.1]; exact hsp.1
      · have hfMem : f ∈ (List.finRange CD.R).flatMap fun j =>
            CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces) :=
          CD.faces_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hf, hfDdd⟩))
        rw [List.mem_flatMap] at hfMem
        obtain ⟨j, _, hfJ⟩ := hfMem
        rcases List.mem_append.mp hfJ with hf12 | hf3
        · rcases List.mem_append.mp hf12 with hf1 | hf2
          · exact (hA1FacePad j).1 _ (List.mem_map.mpr ⟨f, hf1, rfl⟩)
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hf2
            have hAl := hDom.dds_slots_aligned j r hr
            have hLenPos : 1 ≤ (CD.ddsChain j).length := by omega
            by_cases hLen1 : (CD.ddsChain j).length = 1
            · have hr0 : r = 0 := by omega
              subst hr0
              have hxb1 : (CD.core_sig j).xb = 1 := by rw [CD.core_xb_eq j, hLen1]; rfl
              obtain ⟨hMem1, _⟩ := hDom.a2_xb1_in_items j hxb1
              obtain ⟨ew, hEdge, _⟩ := streamAllOpt_some_of_mem ha2_1Ok hMem1
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1EdgeOf at hEdge; dsimp only [bind, Option.bind] at hEdge
              cases htL : env.getTauAllI _ with
              | none => rw [htL] at hEdge; cases hEdge
              | some _ =>
                rw [htL] at hEdge
                cases htR : env.getTauAllI _ with
                | none => rw [htR] at hEdge; cases hEdge
                | some _ =>
                  rw [htR] at hEdge
                  cases hq1 : env.getQB _ _ _ with
                  | none => rw [hq1] at hEdge; cases hEdge
                  | some _ =>
                    rw [hq1] at hEdge
                    cases hq2 : env.getQB _ _ _ with
                    | none => rw [hq2] at hEdge; cases hEdge
                    | some _ =>
                      rw [hq2] at hEdge
                      cases hfs : env.faceSlotOpt _ with
                      | none => rw [hfs] at hEdge; cases hEdge
                      | some p =>
                        have hsp := faceSlotOpt_spec hcache hinit hfs
                        have hv0 : (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j]; omega) = CD.deepLeft j := by
                          have hh := CD.ddsVerts_head j
                          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hh
                          exact Option.some.inj hh
                        have hv1 : (CD.ddsVerts j)[1]'(by rw [CD.ddsVerts_len j]; omega) = CD.deepRight j := by
                          have hl := CD.ddsVerts_last j
                          rw [List.getLast?_eq_getElem?, show (CD.ddsVerts j).length - 1 = 1 by rw [CD.ddsVerts_len j]; omega,
                            List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hl
                          exact Option.some.inj hl
                        rw [hAl]
                        simp only [hLen1, ↓reduceIte, hv0, hv1, onlineAutomatonSchema]
                        change env.faceSlotOf (mkSDDFace env.p (DPState.ofShellSig (CD.core_sig j))
                          (env.tauAll.getD (P.tauOf (CD.deepLeft j)) default)
                          (env.tauAll.getD (P.tauOf (CD.deepRight j)) default)
                          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R) < _
                        rw [hsp.2.1]; exact hsp.1
            · have hLen2 : 2 ≤ (CD.ddsChain j).length := by omega
              have hxb2 : (CD.core_sig j).xb = 2 := by
                rw [CD.core_xb_eq j]; exact Nat.min_eq_right hLen2
              obtain ⟨hMemP, hVertBnd, _⟩ := hDom.a2_psi_in_items j hxb2
              have hNotPrune : env.isD1Prune = false := by
                unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hMemP
                cases hpr : env.isD1Prune with
                | false => rfl
                | true => simp [hpr] at hMemP
              have hInSigs : DPState.ofShellSig (CD.core_sig j) ∈ env.sigs.toList := by
                unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hMemP
                simp only [hNotPrune, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hMemP
                obtain ⟨s', hs', hrest⟩ := hMemP
                split_ifs at hrest
                · cases hrest
                · rw [List.mem_flatMap] at hrest; obtain ⟨_, _, h2⟩ := hrest
                  split_ifs at h2
                  · cases h2
                  · rw [List.mem_flatMap] at h2; obtain ⟨_, _, h3⟩ := h2
                    rw [List.mem_flatMap] at h3; obtain ⟨_, _, h4⟩ := h3
                    rw [List.mem_flatMap] at h4; obtain ⟨_, _, h5⟩ := h4
                    rw [List.mem_map] at h5; obtain ⟨_, _, hEq⟩ := h5
                    have hsEq : s' = DPState.ofShellSig (CD.core_sig j) := congrArg (fun x => x.2.1) hEq
                    rwa [← hsEq]
              have hMemPsi : DPState.ofShellSig (CD.core_sig j) ∈
                  (if env.isD1Prune then #[] else env.sigs.filter (fun s => s.xb == 2)).toList := by
                simp only [hNotPrune, Bool.false_eq_true, ↓reduceIte, Array.toList_filter, List.mem_filter]
                exact ⟨hInSigs, by simp [DPState.ofShellSig, hxb2]⟩
              have hEdgeOk := (List.all_eq_true.mp ha2_pOk) _ hMemP
              cases hEdgeP : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf env
                  (corridorPbIn CD j, DPState.ofShellSig (CD.core_sig j), CD.gbNext j,
                    P.tauOf (CD.deepLeft j), P.tauOf (CD.deepRight j),
                    pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair (cutPairAt E (CD.stepStartPos j)))) with
              | none => simp [hEdgeP] at hEdgeOk
              | some _ =>
                unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf at hEdgeP; dsimp only [bind, Option.bind] at hEdgeP
                cases hbi : env.getSkIdx (if env.c.a == 1 then (DPState.ofShellSig (CD.core_sig j)).sv
                    else (DPState.ofShellSig (CD.core_sig j)).svStd) with
                | none => rw [hbi] at hEdgeP; cases hEdgeP
                | some bi =>
                  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getSkIdx at hbi; dsimp only [bind, Option.bind] at hbi
                  cases hskOpt : env.skMap.getOpt _ with
                  | none => rw [hskOpt] at hbi; cases hbi
                  | some vBi =>
                    rw [hskOpt] at hbi
                    by_cases hCondBi : (0 ≤ vBi && vBi.toNat < env.psiBlks.size) = true
                    · simp only [hCondBi, ↓reduceIte, Option.some.injEq] at hbi; subst hbi
                      have hSkWf := hwf.skMap_wf.getOpt_sound hskOpt
                      have hbiLt : vBi.toNat < env.svKeys.size := hSkWf.2.1
                      have hskEq : env.svKeys.getD vBi.toNat default =
                          (if env.c.a == 1 then (DPState.ofShellSig (CD.core_sig j)).sv
                           else (DPState.ofShellSig (CD.core_sig j)).svStd) := hSkWf.2.2
                      obtain ⟨fe, me, le, hfe, hme, hle, _⟩ := hwf.psi_spec vBi.toNat hbiLt
                      have huB := hVertBnd _ (List.getElem_mem (show r < (CD.ddsVerts j).length by rw [CD.ddsVerts_len j]; omega))
                      have hvB := hVertBnd _ (List.getElem_mem (show r + 1 < (CD.ddsVerts j).length by rw [CD.ddsVerts_len j]; omega))
                      have huLt : P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)) < env.tauBnd.size := by
                        rw [← hwf.nT_eq_not_prune hNotPrune]; exact huB.1
                      have hvLt : P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)) < env.tauBnd.size := by
                        rw [← hwf.nT_eq_not_prune hNotPrune]; exact hvB.1
                      have hFaceOfMap : ∀ (fk : FKey) (hvVal : Int),
                          Option.map Prod.snd (env.faceSlotOpt fk) = some hvVal →
                          env.faceSlotOf fk < cert.faceBounds.size := by
                        intro fk hvVal hmv
                        cases hfs : env.faceSlotOpt fk with
                        | none => rw [hfs] at hmv; cases hmv
                        | some p =>
                          have hsp := faceSlotOpt_spec hcache hinit hfs
                          rw [hsp.2.1]; exact hsp.1
                      rw [hAl]
                      dsimp only [sch, onlineAutomatonSchema]
                      simp only [hLen1, ↓reduceIte]
                      by_cases hr0 : r = 0
                      · subst hr0
                        simp only [↓reduceIte]
                        obtain ⟨hvVal, hMap⟩ := buildPsiStageEdges_face_some hfe hMemPsi hskEq.symm huLt hvLt
                        rw [← huB.2, ← hvB.2]
                        exact hFaceOfMap _ hvVal hMap
                      · by_cases hrL : r + 1 = (CD.ddsChain j).length
                        · simp only [hr0, hrL, ↓reduceIte]
                          obtain ⟨hvVal, hMap⟩ := buildPsiStageEdges_face_some hle hMemPsi hskEq.symm huLt hvLt
                          have hEqR : (CD.ddsVerts j)[(CD.ddsChain j).length]'(by rw [CD.ddsVerts_len j]; omega) =
                              (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega) := by
                            congr 1; exact hrL.symm
                          rw [hEqR, ← huB.2, ← hvB.2]
                          exact hFaceOfMap _ hvVal hMap
                        · simp only [hr0, hrL, ↓reduceIte]
                          obtain ⟨hvVal, hMap⟩ := buildPsiStageEdges_face_some hme hMemPsi hskEq.symm huLt hvLt
                          rw [← huB.2, ← hvB.2]
                          exact hFaceOfMap _ hvVal hMap
                    · simp only [hCondBi, Bool.false_eq_true, ↓reduceIte] at hbi; cases hbi
        · exact (hStepFacePad j).1 _ (List.mem_map.mpr ⟨f, hf3, rfl⟩)
    · have hiMem : i ∈ (List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads :=
        hDom.padBlocks_perm.mem_iff.mpr (Finset.mem_toList.mpr hi)
      rw [List.mem_flatMap] at hiMem
      obtain ⟨j, _, hiJ⟩ := hiMem
      rcases List.mem_append.mp hiJ with hiC | hiS
      · exact (hA1FacePad j).2 _ (List.mem_map.mpr ⟨i, hiC, rfl⟩)
      · exact (hStepFacePad j).2 _ (List.mem_map.mpr ⟨i, hiS, rfl⟩)

/-! ### 4C. Purely Discrete `K4OnlineKeyLabeling` → `K4PShellAligned`, `ZeroFootprintBalance`, `K4SchemaOracleCompat` -/

/-- Purely discrete edge-key match between a directed Voronoi edge `e` under `ekOf`
and one corner `c: FCorner` of a certified `FKey`. -/
def cornerEdgeMatches {n : Nat} (ekOf : Fin n × Fin n → Option (EKey × Int))
    (e : Fin n × Fin n) (c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) : Prop :=
  match c.e with
  | none => ekOf e = none ∨ ∃ ek, ekOf e = some (ek, 0)
  | some ek =>
    if c.sgn == 0 then ekOf e = none ∨ ∃ ek', ekOf e = some (ek', 0)
    else ekOf e = some (ek, c.sgn)

/-- Zero-price-tolerant variant of `cornerEdgeMatches`: allows sign-flipped matches
when `dm.lxMap.getOpt ek = some 0 ∧ dm.leMap.getOpt ek = some 0` (preserving
`cornerLM_matches_lx_le` identically while closing `fHi > 0, a = 1` zero-DD slices). -/
def cornerEdgeMatchesDM {n : Nat} (dm : DonorMaps)
    (ekOf : Fin n × Fin n → Option (EKey × Int))
    (e : Fin n × Fin n) (c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) : Prop :=
  match c.e with
  | none => ekOf e = none ∨ ∃ ek, ekOf e = some (ek, 0)
  | some ek =>
    if c.sgn == 0 then ekOf e = none ∨ ∃ ek', ekOf e = some (ek', 0)
    else
      ekOf e = some (ek, c.sgn) ∨
      (ekOf e = some (ek, -c.sgn) ∧ dm.lxMap.getOpt ek = some 0 ∧ dm.leMap.getOpt ek = some 0)

theorem cornerEdgeMatches.toDM {n : Nat} (dm : DonorMaps)
    {ekOf : Fin n × Fin n → Option (EKey × Int)} {e : Fin n × Fin n}
    {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner} (h : cornerEdgeMatches ekOf e c) :
    cornerEdgeMatchesDM dm ekOf e c := by
  unfold cornerEdgeMatches at h
  unfold cornerEdgeMatchesDM
  cases hce : c.e with
  | none =>
    rw [hce] at h; exact h
  | some ek =>
    rw [hce] at h
    split_ifs at h ⊢
    · exact h
    · exact Or.inl h

/-- Minimal purely discrete `(VKey, EKey)` labeling of `(D, E, CD)` against `env`:
contains **ZERO** real numbers, **ZERO** `FaceSpec`/`BoundarySpec`/`PadParams`, and
**ZERO** `CertifiedK2Oracle`/`GlobalDualWeights` obligations — ONLY discrete key
incidence! Discharges `K4PShellAligned`, `ZeroFootprintBalance` (including
`PadMatchesWeights` when `a = 1`), and ALL 7 fields of `K4SchemaOracleCompat`. -/
structure K4OnlineKeyLabeling
    {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) where
  vkOf : Fin D.m → VKey
  ekOf : Fin D.m × Fin D.m → Option (EKey × Int)
  ekOf_antisymm : ∀ e : Fin D.m × Fin D.m, ekOf e.swap = (ekOf e).map fun p => (p.1, -p.2)
  vkOf_deep : ∀ v ∈ DeepSites D, vkOf v = onlineDeepVKeyOf D env.p env.c.d v
  vkOf_core : ∀ j : Fin CD.R,
    let s := DPState.ofShellSig (CD.core_sig j)
    vkOf (CD.core j) = (if env.c.a == 1 then s.sv else s.svStd)
  vkOf_step : ∀ j : Fin CD.R,
    match CD.step j with
    | .directSSO _ => True
    | .singlePocket tip tipSig _ _ _ _ _ _ =>
        let t := DPState.ofShellSig tipSig
        vkOf tip = (if env.c.a == 1 then t.sv
          else if env.p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR t.g else t.svStd)
    | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        vkOf sT = (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT
          else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gT) ∧
        vkOf sM = (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM
          else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gM)
  face_keys_match : ∀ f ∈ E.survivingFaces,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      cornerEdgeMatches ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2
  bnd_keys_match : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let bsp := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    let u := D.boundary.owner (E.blocks i).startIdx
    let v := D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)
    vkOf u = bsp.bs.ou ∧ vkOf v = bsp.bs.ov ∧ ekOf (u, v) = some (bsp.bs.ek, 1)
  pad_keys_match : ∀ i ∈ excisedLeafPadBlocks E,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let fk := env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    match E.blocks i with
    | .leaf4 lf _ =>
        let a := D.boundary.owner lf.k0
        let q := D.boundary.owner (ownerStep D 2 lf.k0)
        vkOf lf.p = fk.c0.v ∧ vkOf a = fk.c1.v ∧ vkOf q = fk.c2.v ∧
        cornerEdgeMatches ekOf (a, q) fk.c0 ∧
        cornerEdgeMatches ekOf (q, lf.p) fk.c1 ∧
        cornerEdgeMatches ekOf (lf.p, a) fk.c2
    | .leaf4Cm4 kStart _ _ _ padV _ _ _ _ _ _ =>
        let a := D.boundary.owner kStart
        let q := D.boundary.owner (ownerStep D 3 kStart)
        vkOf padV.1 = fk.c0.v ∧ vkOf a = fk.c1.v ∧ vkOf q = fk.c2.v ∧
        cornerEdgeMatches ekOf (a, q) fk.c0 ∧
        cornerEdgeMatches ekOf (q, padV.1) fk.c1 ∧
        cornerEdgeMatches ekOf (padV.1, a) fk.c2
    | _ => True

private theorem mkRat_cast_real_local (n : Int) {d : Int} (hd : 0 < d) :
    ((mkRat n d.toNat : ℚ) : ℝ) = (n : ℝ) / (d : ℝ) := by
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  congr 1; exact_mod_cast Int.toNat_of_nonneg hd.le

private theorem cornerLM_matches_lx_le {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (vkOf : Fin D.m → VKey) (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (hekSym : ∀ e : Fin D.m × Fin D.m, ekOf e.swap = (ekOf e).map fun p => (p.1, -p.2))
    {e : Fin D.m × Fin D.m} {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner} {lxVal leVal : Int}
    (hLM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm c = some (lxVal, leVal))
    (hMatch : cornerEdgeMatchesDM env.dm ekOf e c) :
    let P := onlineWitnessDualPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau vkOf ekOf hekSym
    let W := buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P
    (lxVal : ℝ) / ((materializeK4SliceCert env pi1 entries).den : ℝ) = W.lx e ∧
    (leVal : ℝ) / ((materializeK4SliceCert env pi1 entries).den : ℝ) = W.le e := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM at hLM
  unfold cornerEdgeMatchesDM at hMatch
  cases hce : c.e with
  | none =>
    rw [hce] at hLM hMatch
    simp only [Option.some.injEq, Prod.mk.injEq] at hLM
    rcases hLM with ⟨rfl, rfl⟩
    rcases hMatch with hNone | ⟨ek, hSome⟩
    · simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hNone]
    · simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hSome]
  | some ek =>
    rw [hce] at hLM hMatch
    by_cases hs0 : (c.sgn == 0) = true
    · simp only [hs0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLM hMatch
      rcases hLM with ⟨rfl, rfl⟩
      rcases hMatch with hNone | ⟨ek', hSome⟩
      · simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hNone]
      · simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hSome]
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hLM hMatch
      cases hlx : env.dm.lxMap.getOpt ek with
      | none => rw [hlx] at hLM; cases hLM
      | some lx0 =>
        rw [hlx] at hLM
        cases hle : env.dm.leMap.getOpt ek with
        | none => rw [hle] at hLM; cases hLM
        | some le0 =>
          rw [hle] at hLM; simp only [Option.some.injEq, Prod.mk.injEq] at hLM
          rcases hLM with ⟨rfl, rfl⟩
          rcases hMatch with hEq | ⟨hFlip, hlx0, hle0⟩
          · simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hEq, hlx, hle]
          · simp only [hlx0, Option.some.injEq] at hlx
            simp only [hle0, Option.some.injEq] at hle
            subst hlx; subst hle
            simp [buildK4GlobalDualWeights, onlineWitnessDualPriceData, hFlip, hlx0, hle0]

/-- Generalized `K4OnlineKeyLabeling` using `cornerEdgeMatchesDM env.dm` (zero-price
sign indifference for `DD` edges with `lx = 0 ∧ le = 0`). -/
structure K4OnlineKeyLabelingDM
    {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) where
  vkOf : Fin D.m → VKey
  ekOf : Fin D.m × Fin D.m → Option (EKey × Int)
  ekOf_antisymm : ∀ e : Fin D.m × Fin D.m, ekOf e.swap = (ekOf e).map fun p => (p.1, -p.2)
  vkOf_deep : ∀ v ∈ DeepSites D, vkOf v = onlineDeepVKeyOf D env.p env.c.d v
  vkOf_core : ∀ j : Fin CD.R,
    let s := DPState.ofShellSig (CD.core_sig j)
    vkOf (CD.core j) = (if env.c.a == 1 then s.sv else s.svStd)
  vkOf_step : ∀ j : Fin CD.R,
    match CD.step j with
    | .directSSO _ => True
    | .singlePocket tip tipSig _ _ _ _ _ _ =>
        let t := DPState.ofShellSig tipSig
        vkOf tip = (if env.c.a == 1 then t.sv
          else if env.p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR t.g else t.svStd)
    | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        vkOf sT = (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_T gT
          else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gT) ∧
        vkOf sM = (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tS_EAR2_M gM
          else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 tS 0 gM)
  face_keys_match : ∀ f ∈ E.survivingFaces,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      cornerEdgeMatchesDM env.dm ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatchesDM env.dm ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatchesDM env.dm ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2
  bnd_keys_match : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let bsp := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    let u := D.boundary.owner (E.blocks i).startIdx
    let v := D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)
    vkOf u = bsp.bs.ou ∧ vkOf v = bsp.bs.ov ∧ ekOf (u, v) = some (bsp.bs.ek, 1)
  pad_keys_match : ∀ i ∈ excisedLeafPadBlocks E,
    let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
    let fk := env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    match E.blocks i with
    | .leaf4 lf _ =>
        let a := D.boundary.owner lf.k0
        let q := D.boundary.owner (ownerStep D 2 lf.k0)
        vkOf lf.p = fk.c0.v ∧ vkOf a = fk.c1.v ∧ vkOf q = fk.c2.v ∧
        cornerEdgeMatchesDM env.dm ekOf (a, q) fk.c0 ∧
        cornerEdgeMatchesDM env.dm ekOf (q, lf.p) fk.c1 ∧
        cornerEdgeMatchesDM env.dm ekOf (lf.p, a) fk.c2
    | .leaf4Cm4 kStart _ _ _ padV _ _ _ _ _ _ =>
        let a := D.boundary.owner kStart
        let q := D.boundary.owner (ownerStep D 3 kStart)
        vkOf padV.1 = fk.c0.v ∧ vkOf a = fk.c1.v ∧ vkOf q = fk.c2.v ∧
        cornerEdgeMatchesDM env.dm ekOf (a, q) fk.c0 ∧
        cornerEdgeMatchesDM env.dm ekOf (q, padV.1) fk.c1 ∧
        cornerEdgeMatchesDM env.dm ekOf (padV.1, a) fk.c2
    | _ => True

def K4OnlineKeyLabeling.toDM {eval : K2EvaluatorSpec}
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    {hwf : SliceEnvWF eval env}
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    {CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E}
    {hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList}
    (L : K4OnlineKeyLabeling D hwf E CD hDeepTau) :
    K4OnlineKeyLabelingDM D hwf E CD hDeepTau where
  vkOf := L.vkOf
  ekOf := L.ekOf
  ekOf_antisymm := L.ekOf_antisymm
  vkOf_deep := L.vkOf_deep
  vkOf_core := L.vkOf_core
  vkOf_step := L.vkOf_step
  face_keys_match := fun f hf => by
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hvk0, hvk1, hvk2, he0, he1, he2⟩ :=
      L.face_keys_match f hf
    exact ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hvk0, hvk1, hvk2,
      he0.toDM env.dm, he1.toDM env.dm, he2.toDM env.dm⟩
  bnd_keys_match := L.bnd_keys_match
  pad_keys_match := fun i hi => by
    have h := L.pad_keys_match i hi
    dsimp only at h ⊢
    cases hb : E.blocks i with
    | leaf4 lf pp =>
      rw [hb] at h; dsimp only at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.toDM env.dm, h.2.2.2.2.1.toDM env.dm, h.2.2.2.2.2.toDM env.dm⟩
    | leaf4Cm4 kStart uMid leafSite leafShell padV pp h1 h2 h3 h4 fs =>
      rw [hb] at h; dsimp only at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.toDM env.dm, h.2.2.2.2.1.toDM env.dm, h.2.2.2.2.2.toDM env.dm⟩
    | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ => trivial

/-- **Unconditional `K4PShellAligned`** for `onlineWitnessDualPriceData` built from
any `L: K4OnlineKeyLabelingDM`. -/
theorem k4PShellAligned_of_keyLabelingDM {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (L : K4OnlineKeyLabelingDM D hwf E CD hDeepTau) :
    K4PShellAligned D (materializeK4SliceCert env pi1 entries) E
      (onlineWitnessDualPriceData D hwf hDeepTau L.vkOf L.ekOf L.ekOf_antisymm)
      (onlineAutomatonSchema env entries) CD := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · dsimp only [onlineWitnessDualPriceData, onlineAutomatonSchema]
    rw [L.vkOf_core j]
  · have hs := L.vkOf_step j
    cases hst : CD.step j with
    | directSSO _ => trivial
    | singlePocket tip tipSig _ _ _ _ _ _ =>
      rw [hst] at hs
      dsimp only [onlineWitnessDualPriceData, onlineAutomatonSchema]
      rw [hs]
    | doublePocket orient sT sM gT gM _ _ _ _ _ _ _ _ =>
      rw [hst] at hs
      dsimp only [onlineWitnessDualPriceData, onlineAutomatonSchema]
      rw [hs.1, hs.2]; push_cast; ring

/-- **Unconditional `K4PShellAligned`** for `onlineWitnessDualPriceData` built from
any `L: K4OnlineKeyLabeling`. -/
theorem k4PShellAligned_of_keyLabeling {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (L : K4OnlineKeyLabeling D hwf E CD hDeepTau) :
    K4PShellAligned D (materializeK4SliceCert env pi1 entries) E
      (onlineWitnessDualPriceData D hwf hDeepTau L.vkOf L.ekOf L.ekOf_antisymm)
      (onlineAutomatonSchema env entries) CD :=
  k4PShellAligned_of_keyLabelingDM D hwf E CD hDeepTau L.toDM

/-- **Canonical Retagged `PadParams`** chosen directly from `sliceCertifiedK2Oracle hwf`
at the unique excised leaf block (when `a = 1`, else `default`). -/
noncomputable def witnessPadParamsOf {eval : K2EvaluatorSpec}
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) :
    PadParams :=
  let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
  if h : (excisedLeafPadBlocks E).Nonempty then
    (sliceCertifiedK2Oracle hwf).padParams (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) h.choose)
  else
    { pP := 0, pA := 0, pD := 0, lxAD := 0, leAD := 0, lxD := 0, leD := 0, lxA := 0, leA := 0 }

private theorem corridorDecompWithPad_onlineDomain
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E0 : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {sch : K4AutomatonSchema} {env : SliceEnv} {entries : List Fc6PortEntry}
    (CD0 : K4CorridorDecomp D cert E0) (pp : PadParams)
    (hDom0 : K4OnlineCorridorDomain D cert E0 P sch env entries CD0) :
    K4OnlineCorridorDomain D cert (excisedComplexWithPad E0 pp) P sch env entries
      (corridorDecompWithPad CD0 pp) := by
  have hCut : ∀ pos, cutPairAt (excisedComplexWithPad E0 pp) pos = cutPairAt E0 pos := fun pos => by
    simp [cutPairAt, excisionBlockWithPad_cutBit]
  have hKind : ∀ i, blockCutKind ((excisedComplexWithPad E0 pp).blocks i) = blockCutKind (E0.blocks i) :=
    fun i => excisionBlockWithPad_blockCutKind pp (E0.blocks i)
  have hIdx := corridorDecompWithPad_schemaIdx_eq CD0 pp P sch
  have hPbIn : ∀ j : Fin (corridorDecompWithPad CD0 pp).R,
      corridorPbIn (corridorDecompWithPad CD0 pp) j = corridorPbIn CD0 j := fun _ => rfl
  have hPbOut : ∀ j : Fin (corridorDecompWithPad CD0 pp).R,
      corridorPbOut (corridorDecompWithPad CD0 pp) j = corridorPbOut CD0 j := fun _ => rfl
  exact {
    pTau_eq := hDom0.pTau_eq, X_eq := hDom0.X_eq, Y_eq := hDom0.Y_eq, Z_eq := hDom0.Z_eq
    pTau_sz_eq_X := hDom0.pTau_sz_eq_X, pTau_sz_eq_Y := hDom0.pTau_sz_eq_Y
    psiBlocks_eq := hDom0.psiBlocks_eq, isD1Prune_false := hDom0.isD1Prune_false
    a3Ear2_fac_faceSlots_empty := hDom0.a3Ear2_fac_faceSlots_empty
    tauAll_eq_imp_eq := hDom0.tauAll_eq_imp_eq, condC_mem := hDom0.condC_mem
    intCore_mem := fun hIc => by
      obtain ⟨ct, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hDom0.intCore_mem hIc
      exact ⟨ct, r, h1, h2, h3, h4, h5.trans (List.Perm.of_eq (List.map_congr_left fun f _ => (hIdx.1 f).symm)),
        h6, h7, h8, h9, h10⟩
    a1_in_items := fun j => by
      dsimp only
      rw [hPbIn, corridorDecompWithPad_gbPrev, corridorDecompWithPad_gbNext,
        corridorDecompWithPad_coreStartPos, corridorDecompWithPad_stepStartPos]
      dsimp only [corridorDecompWithPad]
      simpa only [hCut, hKind] using hDom0.a1_in_items j
    a2_xb0_in_items := fun j h => by
      dsimp only
      rw [hPbIn, corridorDecompWithPad_gbNext, corridorDecompWithPad_stepStartPos]
      dsimp only [corridorDecompWithPad]
      simpa only [hCut] using hDom0.a2_xb0_in_items j h
    a2_xb1_in_items := fun j h => by
      dsimp only
      rw [hPbIn, corridorDecompWithPad_gbNext, corridorDecompWithPad_stepStartPos]
      dsimp only [corridorDecompWithPad]
      simpa only [hCut] using hDom0.a2_xb1_in_items j h
    a2_psi_in_items := fun j h => by
      dsimp only
      rw [hPbIn, corridorDecompWithPad_gbNext, corridorDecompWithPad_stepStartPos]
      dsimp only [corridorDecompWithPad]
      simpa only [hCut] using hDom0.a2_psi_in_items j h
    a3_in_items := fun j => by
      have h := hDom0.a3_in_items j
      change match CD0.step j with
        | .directSSO _ => _
        | .singlePocket _ _ _ _ _ _ _ _ => _
        | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => _
      cases hst : CD0.step j <;> (
        rw [hst] at h
        dsimp only
        simp only [hPbOut, corridorDecompWithPad_coreStartPos, corridorDecompWithPad_stepStartPos, hCut, hKind]
        dsimp only [corridorDecompWithPad]
        exact h)
    dds_slots_aligned := fun j r hr => by
      rw [hIdx.1]; exact hDom0.dds_slots_aligned j r hr
    a1_slots_aligned := fun j => by
      have h := hDom0.a1_slots_aligned j
      dsimp only
      rw [corridorDecompWithPad_gbPrev, corridorDecompWithPad_gbNext,
        corridorDecompWithPad_coreStartPos, corridorDecompWithPad_stepStartPos,
        List.map_congr_left fun f _ => hIdx.1 f, List.map_congr_left fun i _ => hIdx.2.1 i,
        List.map_congr_left fun i _ => hIdx.2.2 i]
      dsimp only [corridorDecompWithPad]
      simpa only [hCut, hKind] using h
    step_slots_aligned := fun j => by
      have h := hDom0.step_slots_aligned j
      change match CD0.step j with
        | .directSSO _ => _
        | .singlePocket _ _ _ _ _ _ _ _ => _
        | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => _
      cases hst : CD0.step j <;> (
        rw [hst] at h
        dsimp only
        simp only [corridorDecompWithPad_coreStartPos, corridorDecompWithPad_stepStartPos,
          hIdx.1, hCut, hKind,
          List.map_congr_left (fun f _ => hIdx.1 f),
          List.map_congr_left (fun i _ => hIdx.2.1 i),
          List.map_congr_left (fun i _ => hIdx.2.2 i)]
        exact h)
    padBlocks_perm := by
      have h := hDom0.padBlocks_perm
      rw [excisedComplexWithPad_excisedLeafPadBlocks]; exact h
    a3_ear2_fac_zero_pads := hDom0.a3_ear2_fac_zero_pads
    a3_ear2_g_pos := hDom0.a3_ear2_g_pos
    cert_allowS1_eq := hDom0.cert_allowS1_eq, cert_maxC2_eq := hDom0.cert_maxC2_eq
  }

private theorem initSliceEnv_kind_v4fCm4 {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hCm4 : env.knd = K4Kind.v4fCm4) : bun.kind = 103 := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        generalize hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap svKeys = optSK at hinit
        generalize hPsi : (List.range svKeys.size).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
              (fun t => do
                let v ← tb.tauAllIdx.getOpt t
                if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
              (fun f => do
                let v ← tb.faceIdxMap.getOpt f
                if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
              psiSigs svKeys) = optPsi at hinit
        cases optSK with
        | none => cases hinit
        | some skMap =>
          cases optPsi with
          | none => cases hinit
          | some psiBlks =>
            simp only [Option.some.injEq] at hinit; subst hinit
            unfold initSlicePrep at hpr
            by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
            · simp only [h1, ↓reduceIte] at hpr; cases hpr
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
              by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
              · simp only [h2, ↓reduceIte] at hpr; cases hpr
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
                cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => rw [hk] at hpr; cases hpr
                | some knd =>
                  cases hds : bun.donors[sl.pid]? with
                  | none => rw [hk, hds] at hpr; cases hpr
                  | some ds =>
                    rw [hk, hds] at hpr; dsimp only at hpr
                    cases hdm : buildDonorMaps ds with
                    | none => rw [hdm] at hpr; cases hpr
                    | some dm =>
                      rw [hdm] at hpr; dsimp only at hpr
                      set p0 := sliceAutoParams bun sl
                      set pairs0 := getPairs sl.e1 sl.e2 sl.a
                      set tauBnd0 := buildTauBnd p0
                      set isD10 := sl.d == 1 && p0.pruneD1
                      set activeTaus0 := activeTausOf p0
                      set keptQBs0 : Array (DPState × VKey × Nat) :=
                        (buildSigmas p0).foldl (init := #[]) fun a1 s =>
                          if isD10 && s.xb != 0 then a1
                          else tauBnd0.foldl (init := a1) fun a2 t =>
                            if !isActiveTau p0 activeTaus0 t then a2
                            else (buildGbs p0).foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
                      set nQ0 := keptQBs0.size * pairs0.size
                      set nPB0 := if sl.useN3 == 1 then 2 else 1
                      set nT0 := if isD10 then (tauBnd0.filter (isActiveTau p0 activeTaus0)).size else tauBnd0.size
                      set c0 := buildSliceCtx bun sl dm bFullOverride nQ0 nPB0 nT0
                      by_cases hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards c0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget c0) = true
                      · rw [ite_eq_left hg1] at hpr; cases hpr
                      · rw [ite_eq_right hg1] at hpr
                        by_cases hg2 : (pot.nPB != nPB0 || pot.nQ != nQ0 || pot.nT != nT0) = true
                        · rw [ite_eq_left hg2] at hpr; cases hpr
                        · rw [ite_eq_right hg2] at hpr
                          simp only [Option.some.injEq] at hpr
                          subst hpr
                          dsimp only at hCm4; subst hCm4
                          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
                          split at hk <;> cases hk
                          assumption

/-- **Unconditional `ZeroFootprintBalance` for Pad-Retagged `K4ExcisedClosureData`**:
for ANY `ec: K4ExcisedClosureData`, `pp: PadParams`, and `P: K4DualPriceData`,
discharges `((excisedComplexWithPad ec.E pp).blocks i).ZeroFootprintBalance W`
for ALL `i: Fin cert.B0` (both `a = 0` and `a = 1`, including `.leaf4` and `.leaf4Cm4`)
purely from `PadMatchesWeights` on the excised leaf pad blocks. -/
theorem excisedComplexWithPad_zeroFootprintBalance_of_cm4
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {cert : K4SliceCert} {pp0 : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp0)
    (pp : PadParams) (P : K4DualPriceData D cert)
    (hPad : ∀ i ∈ excisedLeafPadBlocks (excisedComplexWithPad ec.E pp),
      match (excisedComplexWithPad ec.E pp).blocks i with
      | .leaf4 lf pp' =>
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D (buildK4GlobalDualWeights D cert P) lf.p lf.k0 2 pp'
      | .leaf4Cm4 kStart _ _ _ padV pp' _ _ _ _ _ =>
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D (buildK4GlobalDualWeights D cert P) padV.1 kStart 3 pp'
      | _ => True) :
    ∀ i : Fin cert.B0,
      ((excisedComplexWithPad ec.E pp).blocks i).ZeroFootprintBalance
        (buildK4GlobalDualWeights D cert P) := by
  intro i
  have hU : D.rho < upperRadius := hT.1
  have hwL : ∀ k, (buildK4GlobalDualWeights D cert P).wL k = 0 :=
    buildK4GlobalDualWeights_wL D cert P
  have hwR : ∀ k, (buildK4GlobalDualWeights D cert P).wR k = 0 :=
    buildK4GlobalDualWeights_wR D cert P
  dsimp only [excisedComplexWithPad]
  cases hb : ec.E.blocks i with
  | ordinary k =>
    exact K4ExcisionBlock.zeroFootprintBalance_ordinary hwL hwR k
  | singleEar k hEar =>
    exact K4ExcisionBlock.zeroFootprintBalance_singleEar hU hwL hwR k hEar
  | forwardQuad k hQ =>
    exact K4ExcisionBlock.zeroFootprintBalance_forwardQuad hU hwL hwR k hQ
  | backwardQuad k hQ =>
    exact K4ExcisionBlock.zeroFootprintBalance_backwardQuad hU hwL hwR k hQ
  | leaf4 lf _ =>
    have hi : i ∈ excisedLeafPadBlocks (excisedComplexWithPad ec.E pp) := by
      rw [excisedComplexWithPad_excisedLeafPadBlocks]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb]; rfl⟩
    have hpm := hPad i hi
    dsimp only [excisedComplexWithPad] at hpm; rw [hb] at hpm
    obtain ⟨hpP, hpA, hpD, hlxAD, hleAD, hlxD, hleD, hlxA, hleA⟩ := hpm
    exact K4ExcisionBlock.zeroFootprintBalance_leaf4 hU hwL hwR lf pp
      hpP hpA hpD hlxAD hleAD hlxD hleD hlxA hleA
  | leaf4Cm4 kStart uMid lSite lShell padV ppOld hPA hPD hAu hUb excF =>
    have hcm := ec.cm4 i; rw [hb] at hcm
    obtain ⟨lf, pp', hEq, _⟩ := hcm
    have hi : i ∈ excisedLeafPadBlocks (excisedComplexWithPad ec.E pp) := by
      rw [excisedComplexWithPad_excisedLeafPadBlocks]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb]; rfl⟩
    have hpm := hPad i hi
    dsimp only [excisedComplexWithPad] at hpm
    have hRetag : excisionBlockWithPad pp (ec.E.blocks i) = lf.toBlock pp := by
      rw [hb, hEq]; rfl
    rw [hRetag] at hpm
    have hGoalEq : excisionBlockWithPad pp (K4ExcisionBlock.leaf4Cm4 kStart uMid lSite lShell padV ppOld hPA hPD hAu hUb excF) =
        lf.toBlock pp := by rw [← hb, hRetag]
    rw [hGoalEq]
    exact DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.leaf3Step_zeroFootprintBalance D hU lf
      (buildK4GlobalDualWeights D cert P) pp hwL hwR hpm

/-- **Full `ZeroFootprintBalance` + `K4SchemaOracleCompat` Constructor (Items 1 & 2)**:
retags `E` and `CD` with `pp:= witnessPadParamsOf D hwf E CD hDeepTau` so that:
- `padMatch` holds **100% unconditionally**;
- `PadMatchesWeights` and `ZeroFootprintBalance` hold for ALL `i: Fin cert.B0`
  (both `a = 0` and `a = 1`, including `.leaf4` and `.leaf4Cm4`);
- ALL 7 fields of `K4SchemaOracleCompat D E' P (sliceCertifiedK2Oracle hwf) sch CD'`
  hold from `hSlOk`, `hCm4`, `hDom`, `hNoLeafInNonLp`, `hAutoDom`, and the purely
  discrete `L: K4OnlineKeyLabeling`. -/
theorem k4Witness_balance_and_compat_of_keyLabelingDM
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hCm4 : checkRawSliceCm4PtMode bun sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E0 : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD0 : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E0)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hCm4Kind : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
      match E0.blocks i with
      | .leaf4Cm4 .. => (materializeK4SliceCert env pi1 entries).kind = .v4fCm4
      | _ => True)
    (hNoLeafInNonLp :
      (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E0.blocks i) = false) ∧
      (∀ j : Fin CD0.R, match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E0.blocks i) = false
        | _ => True))
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E0 env entries CD0)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true)
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD0.sCount CD0.c2Count)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E0 CD0)
    (L : K4OnlineKeyLabelingDM D (initSliceEnv_wf hcache hinit).1 E0 CD0 hAutoDom.deep_tau_mem)
    (hBalFromPad : ∀ (pp : PadParams)
      (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries)),
      (∀ i ∈ excisedLeafPadBlocks (excisedComplexWithPad E0 pp),
        match (excisedComplexWithPad E0 pp).blocks i with
        | .leaf4 lf pp' =>
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D
              (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P) lf.p lf.k0 2 pp'
        | .leaf4Cm4 kStart _ _ _ padV pp' _ _ _ _ _ =>
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D
              (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P) padV.1 kStart 3 pp'
        | _ => True) →
      ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
        ((excisedComplexWithPad E0 pp).blocks i).ZeroFootprintBalance
          (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P)) :
    let hwf := (initSliceEnv_wf hcache hinit).1
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let pp := witnessPadParamsOf D hwf E0 CD0 hAutoDom.deep_tau_mem
    let E := excisedComplexWithPad E0 pp
    let CD := corridorDecompWithPad CD0 pp
    let P := onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm
    (∀ i : Fin cert.B0, (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P)) ∧
    K4PShellAligned D cert E P sch CD ∧
    Nonempty (K4SchemaOracleCompat D E P (sliceCertifiedK2Oracle hwf) sch CD) ∧
    K4OnlineCorridorDomain D cert E P sch env entries CD := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hEx := initSliceEnv_extra_fields hinit
  have hBunEq := initSliceEnv_bun_eq hinit
  have haLe1 := sliceEnv_a_le_one hwf
  have hDenPos : 0 < env.bun.den := by
    have hhd := hwf.hdr_ok
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards at hhd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhd
    have : 0 < env.c.den := by omega
    rw [hBunEq, ← hEx.2.1]; exact this
  have hDenEq : env.bun.den = (materializeK4SliceCert env pi1 entries).den := by
    rw [hBunEq]; exact hEx.2.1.symm
  let cert := materializeK4SliceCert env pi1 entries
  let sch := onlineAutomatonSchema env entries
  let pp := witnessPadParamsOf D hwf E0 CD0 hAutoDom.deep_tau_mem
  let E := excisedComplexWithPad E0 pp
  let CD := corridorDecompWithPad CD0 pp
  let P := onlineWitnessDualPriceData D (pi1 := pi1) (entries := entries)
    hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm
  let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hAutoDom.deep_tau_mem
  have hTauEq : P.tauOf = P0.tauOf := rfl
  have hIdxP0 := schemaIdx_eq_of_tauOf_eq CD0 (onlineAutomatonSchema env entries) P P0 hTauEq
  have hIdxPad := corridorDecompWithPad_schemaIdx_eq CD0 pp P (onlineAutomatonSchema env entries)
  have hDom0 : K4OnlineCorridorDomain D cert E0 P sch env entries CD0 :=
    k4OnlineCorridorDomain_of_autoParams hcache hinit hNd D E0 P rfl CD0 hMatch hGuards
      hFaceLens ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CD0.step j <;> rw [hst] at h <;> exact h⟩ hAutoDom
  have hDom : K4OnlineCorridorDomain D cert E P sch env entries CD :=
    corridorDecompWithPad_onlineDomain CD0 pp hDom0
  have hFP0 := k4Online_face_pad_bounds_of_sliceEnv hcache hinit hSlOk hpi1 hentSpec D E0 P CD0 hMatch hDom0
  have hBnd0 := k4Online_bnd_keys_of_sliceEnv hcache hinit hSlOk hpi1 hentSpec D E0 P CD0 hDom0
    ⟨hNoLeafInNonLp.1, fun j => by have h := hNoLeafInNonLp.2 j; cases hst : CD0.step j <;> rw [hst] at h <;> exact h⟩ hAutoDom
  have hPShell0 := k4PShellAligned_of_keyLabelingDM D hwf E0 CD0 hAutoDom.deep_tau_mem L
  have hPShell : K4PShellAligned D cert E P sch CD := ⟨hPShell0.1, hPShell0.2⟩
  -- Uniqueness of excised leaf block (since `cert.a ≤ 1`)
  have hPadUniq : ∀ i1 i2, i1 ∈ excisedLeafPadBlocks E0 → i2 ∈ excisedLeafPadBlocks E0 → i1 = i2 := by
    intro i1 i2 h1 h2
    have hl1 : isLeafBlock (E0.blocks i1) = true := by
      have h := (Finset.mem_filter.mp h1).2
      unfold DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad at h; unfold isLeafBlock
      cases hb : E0.blocks i1 <;> rw [hb] at h <;> exact h
    have hl2 : isLeafBlock (E0.blocks i2) = true := by
      have h := (Finset.mem_filter.mp h2).2
      unfold DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad at h; unfold isLeafBlock
      cases hb : E0.blocks i2 <;> rw [hb] at h <;> exact h
    exact leaf_at_unique_of_a_le_one CD0 haLe1 hl2 i1 hl1
  have hPadMatch : ∀ i ∈ excisedLeafPadBlocks E,
      blockPadParamsOpt (E.blocks i) = some ((sliceCertifiedK2Oracle hwf).padParams (schemaPadIdxOf CD P sch i)) := by
    intro i hi
    have hi0 : i ∈ excisedLeafPadBlocks E0 := by rwa [excisedComplexWithPad_excisedLeafPadBlocks] at hi
    have hNe : (excisedLeafPadBlocks E0).Nonempty := ⟨i, hi0⟩
    have hiEq : i = hNe.choose := hPadUniq i hNe.choose hi0 hNe.choose_spec
    have hIsL : DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad (E0.blocks i) = true := (Finset.mem_filter.mp hi0).2
    dsimp only [E, excisedComplexWithPad]
    rw [excisionBlockWithPad_blockPadParamsOpt pp (E0.blocks i) hIsL]
    congr 1
    have hppEq : pp = (sliceCertifiedK2Oracle hwf).padParams
        (schemaPadIdxOf CD0 P0 (onlineAutomatonSchema env entries) hNe.choose) := by
      dsimp only [pp, witnessPadParamsOf]; rw [dite_eq_left hNe]
    exact hppEq.trans (congrArg (sliceCertifiedK2Oracle hwf).padParams
      ((congrArg (schemaPadIdxOf CD0 P0 (onlineAutomatonSchema env entries)) hiEq.symm).trans
        ((hIdxP0.2.2 i).symm.trans (hIdxPad.2.2 i).symm)))
  -- Prove `PadMatchesWeights` for the retagged `pp` at every leaf block
  have hPadMatches : ∀ i ∈ excisedLeafPadBlocks E,
      match E.blocks i with
      | .leaf4 lf pp' =>
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D (buildK4GlobalDualWeights D cert P) lf.p lf.k0 2 pp'
      | .leaf4Cm4 kStart _ _ _ padV pp' _ _ _ _ _ =>
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D (buildK4GlobalDualWeights D cert P) padV.1 kStart 3 pp'
      | _ => True := by
    intro i hi
    have hi0 : i ∈ excisedLeafPadBlocks E0 := by rwa [excisedComplexWithPad_excisedLeafPadBlocks] at hi
    have hIdxLt : schemaPadIdxOf CD0 P sch i < env.padBounds.size := hFP0.2 i hi0
    obtain ⟨ppCert, hppSpec, _⟩ := hwf.pad_cert (schemaPadIdxOf CD0 P sch i) hIdxLt
    have hPm := hPadMatch i hi
    have hOpEq : (sliceCertifiedK2Oracle hwf).padParams (schemaPadIdxOf CD P sch i) = ppCert := by
      rw [hIdxPad.2.2]; dsimp only [sliceCertifiedK2Oracle]; rw [hppSpec]; rfl
    rw [hOpEq] at hPm
    have hPadKey := L.pad_keys_match i hi0
    dsimp only at hPadKey
    rw [← hIdxP0.2.2 i] at hPadKey
    -- Unpack `toUnshiftedPadParams = some ppCert`
    have hUnpack : ∀ (pV : Fin D.m) (kS : Fin D.B) (stepL : Nat),
        L.vkOf pV = (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c0.v →
        L.vkOf (D.boundary.owner kS) = (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c1.v →
        L.vkOf (D.boundary.owner (ownerStep D stepL kS)) = (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c2.v →
        cornerEdgeMatchesDM env.dm L.ekOf (D.boundary.owner kS, D.boundary.owner (ownerStep D stepL kS))
          (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c0 →
        cornerEdgeMatchesDM env.dm L.ekOf (D.boundary.owner (ownerStep D stepL kS), pV)
          (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c1 →
        cornerEdgeMatchesDM env.dm L.ekOf (pV, D.boundary.owner kS)
          (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c2 →
        DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D (buildK4GlobalDualWeights D cert P) pV kS stepL ppCert := by
      intro pV kS stepL hvp hva hvq he0 he1 he2
      unfold toUnshiftedPadParams DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey at hppSpec
      dsimp only [bind, Option.bind] at hppSpec
      cases hp0 : env.dm.pMap.getOpt (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c0.v with
      | none => rw [hp0] at hppSpec; cases hppSpec
      | some p0 =>
        rw [hp0] at hppSpec
        cases hp1 : env.dm.pMap.getOpt (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c1.v with
        | none => rw [hp1] at hppSpec; cases hppSpec
        | some p1 =>
          rw [hp1] at hppSpec
          cases hp2 : env.dm.pMap.getOpt (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c2.v with
          | none => rw [hp2] at hppSpec; cases hppSpec
          | some p2 =>
            rw [hp2] at hppSpec
            cases hlm0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c0 with
            | none => rw [hlm0] at hppSpec; cases hppSpec
            | some lm0 =>
              rw [hlm0] at hppSpec
              cases hlm1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c1 with
              | none => rw [hlm1] at hppSpec; cases hppSpec
              | some lm1 =>
                rw [hlm1] at hppSpec
                cases hlm2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.padKeys.getD (schemaPadIdxOf CD0 P sch i) default).c2 with
                | none => rw [hlm2] at hppSpec; cases hppSpec
                | some lm2 =>
                  rw [hlm2] at hppSpec; simp only [Option.some.injEq] at hppSpec
                  subst hppSpec
                  have hW := onlineWitnessDualPriceData_W_p_eq D (pi1 := pi1) (entries := entries)
                    hwf hAutoDom.deep_tau_mem L.vkOf L.vkOf_deep L.ekOf L.ekOf_antisymm
                  have hC0 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                    hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm0 he0
                  have hC1 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                    hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm1 he1
                  have hC2 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                    hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm2 he2
                  unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.toPadParams
                  dsimp only
                  rw [mkRat_cast_real_local _ hDenPos, mkRat_cast_real_local _ hDenPos,
                    mkRat_cast_real_local _ hDenPos, mkRat_cast_real_local _ hDenPos,
                    mkRat_cast_real_local _ hDenPos, mkRat_cast_real_local _ hDenPos,
                    mkRat_cast_real_local _ hDenPos, mkRat_cast_real_local _ hDenPos,
                    mkRat_cast_real_local _ hDenPos, hDenEq]
                  refine ⟨?_, ?_, ?_, hC0.1, hC0.2, hC1.1, hC1.2, hC2.1, hC2.2⟩
                  · rw [hW pV, hvp, hp0]; rfl
                  · rw [hW (D.boundary.owner kS), hva, hp1]; rfl
                  · rw [hW (D.boundary.owner (ownerStep D stepL kS)), hvq, hp2]; rfl
    dsimp only [E, excisedComplexWithPad] at hPm ⊢
    cases hb : E0.blocks i with
    | ordinary _ => simp [excisionBlockWithPad]
    | singleEar _ _ => simp [excisionBlockWithPad]
    | forwardQuad _ _ => simp [excisionBlockWithPad]
    | backwardQuad _ _ => simp [excisionBlockWithPad]
    | leaf4 lf _ =>
      rw [hb] at hPm hPadKey
      simp only [excisionBlockWithPad, blockPadParamsOpt, Option.some.injEq] at hPm
      subst hPm
      exact hUnpack lf.p lf.k0 2 hPadKey.1 hPadKey.2.1 hPadKey.2.2.1
        hPadKey.2.2.2.1 hPadKey.2.2.2.2.1 hPadKey.2.2.2.2.2
    | leaf4Cm4 kStart uMid lSite lShell padV _ hPA hPD hAu hUb excF =>
      rw [hb] at hPm hPadKey
      simp only [excisionBlockWithPad, blockPadParamsOpt, Option.some.injEq] at hPm
      subst hPm
      exact hUnpack padV.1 kStart 3 hPadKey.1 hPadKey.2.1 hPadKey.2.2.1
        hPadKey.2.2.2.1 hPadKey.2.2.2.2.1 hPadKey.2.2.2.2.2
  have hBal : ∀ i : Fin cert.B0, (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P) :=
    hBalFromPad pp P hPadMatches
  -- Assemble all 7 fields of `K4SchemaOracleCompat`
  have hCompat : K4SchemaOracleCompat D E P (sliceCertifiedK2Oracle hwf) sch CD := {
    faceIdx_lt := fun f hf => by
      rw [hIdxPad.1]; exact hFP0.1 f (by rwa [excisedComplexWithPad_survivingFaces] at hf)
    faceAlign := fun f hf => by
      have hf0 : f ∈ E0.survivingFaces := by rwa [excisedComplexWithPad_survivingFaces] at hf
      have hFk : ∃ (v0 v1 v2 : Fin D.m),
          v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
          L.vkOf v0 = (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c0.v ∧
          L.vkOf v1 = (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c1.v ∧
          L.vkOf v2 = (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c2.v ∧
          cornerEdgeMatchesDM env.dm L.ekOf
            (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1))
            (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c0 ∧
          cornerEdgeMatchesDM env.dm L.ekOf
            (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2))
            (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c1 ∧
          cornerEdgeMatchesDM env.dm L.ekOf
            (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0))
            (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c2 := by
        have h := L.face_keys_match f hf0
        dsimp only at h
        have hEqF : schemaFaceIdxOf CD0 P sch f =
            schemaFaceIdxOf CD0 (onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hAutoDom.deep_tau_mem)
              (onlineAutomatonSchema env entries) f := hIdxP0.1 f
        simpa only [hEqF] using h
      let v0 := hFk.choose
      let v1 := hFk.choose_spec.choose
      let v2 := hFk.choose_spec.choose_spec.choose
      have hVSp := hFk.choose_spec.choose_spec.choose_spec
      have hProps :
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).p0 : ℝ) = (buildK4GlobalDualWeights D cert P).p v0 ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).p1 : ℝ) = (buildK4GlobalDualWeights D cert P).p v1 ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).p2 : ℝ) = (buildK4GlobalDualWeights D cert P).p v2 ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).l0 : ℝ) =
            (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v1, v2)
             else (buildK4GlobalDualWeights D cert P).lx (v2, v1)) ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).l1 : ℝ) =
            (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v2, v0)
             else (buildK4GlobalDualWeights D cert P).lx (v0, v2)) ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).l2 : ℝ) =
            (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v0, v1)
             else (buildK4GlobalDualWeights D cert P).lx (v1, v0)) ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).m0 : ℝ) =
            (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v1, v2)
             else (buildK4GlobalDualWeights D cert P).le (v2, v1)) ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).m1 : ℝ) =
            (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v2, v0)
             else (buildK4GlobalDualWeights D cert P).le (v0, v2)) ∧
          (((sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f)).m2 : ℝ) =
            (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v0, v1)
             else (buildK4GlobalDualWeights D cert P).le (v1, v0)) := by
        have hIdxLt : schemaFaceIdxOf CD0 P sch f < env.faceBounds.size := hFP0.1 f hf0
        obtain ⟨sp, hsp, _⟩ := hwf.face_cert (schemaFaceIdxOf CD0 P sch f) hIdxLt
        have hSpecEq : (sliceCertifiedK2Oracle hwf).faceSpec (schemaFaceIdxOf CD P sch f) = sp := by
          rw [hIdxPad.1]; dsimp only [sliceCertifiedK2Oracle]; rw [hsp]; rfl
        rw [hSpecEq]
        obtain ⟨_, _, _, _, _, _, hvk0, hvk1, hvk2, he0, he1, he2⟩ := hVSp
        unfold toUnshiftedFaceSpec at hsp; dsimp only [bind, Option.bind] at hsp
        cases hp0 : env.dm.pMap.getOpt (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c0.v with
        | none => rw [hp0] at hsp; cases hsp
        | some p0 =>
          rw [hp0] at hsp
          cases hp1 : env.dm.pMap.getOpt (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c1.v with
          | none => rw [hp1] at hsp; cases hsp
          | some p1 =>
            rw [hp1] at hsp
            cases hp2 : env.dm.pMap.getOpt (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c2.v with
            | none => rw [hp2] at hsp; cases hsp
            | some p2 =>
              rw [hp2] at hsp
              cases hlm0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c0 with
              | none => rw [hlm0] at hsp; cases hsp
              | some lm0 =>
                rw [hlm0] at hsp
                cases hlm1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c1 with
                | none => rw [hlm1] at hsp; cases hsp
                | some lm1 =>
                  rw [hlm1] at hsp
                  cases hlm2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm (env.faceKeys.getD (schemaFaceIdxOf CD0 P sch f) default).c2 with
                  | none => rw [hlm2] at hsp; cases hsp
                  | some lm2 =>
                    rw [hlm2] at hsp; simp only [Option.some.injEq] at hsp
                    subst hsp
                    have hW := onlineWitnessDualPriceData_W_p_eq D (pi1 := pi1) (entries := entries)
                      hwf hAutoDom.deep_tau_mem L.vkOf L.vkOf_deep L.ekOf L.ekOf_antisymm
                    have hC0 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                      hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm0 he0
                    have hC1 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                      hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm1 he1
                    have hC2 := cornerLM_matches_lx_le D (pi1 := pi1) (entries := entries)
                      hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm hlm2 he2
                    have hE0 : (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v1, v2)
                        else (buildK4GlobalDualWeights D cert P).lx (v2, v1)) =
                        (buildK4GlobalDualWeights D cert P).lx
                          (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) := by split_ifs <;> rfl
                    have hE1 : (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v2, v0)
                        else (buildK4GlobalDualWeights D cert P).lx (v0, v2)) =
                        (buildK4GlobalDualWeights D cert P).lx
                          (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) := by split_ifs <;> rfl
                    have hE2 : (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).lx (v0, v1)
                        else (buildK4GlobalDualWeights D cert P).lx (v1, v0)) =
                        (buildK4GlobalDualWeights D cert P).lx
                          (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) := by split_ifs <;> rfl
                    have hM0 : (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v1, v2)
                        else (buildK4GlobalDualWeights D cert P).le (v2, v1)) =
                        (buildK4GlobalDualWeights D cert P).le
                          (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) := by split_ifs <;> rfl
                    have hM1 : (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v2, v0)
                        else (buildK4GlobalDualWeights D cert P).le (v0, v2)) =
                        (buildK4GlobalDualWeights D cert P).le
                          (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) := by split_ifs <;> rfl
                    have hM2 : (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (buildK4GlobalDualWeights D cert P).le (v0, v1)
                        else (buildK4GlobalDualWeights D cert P).le (v1, v0)) =
                        (buildK4GlobalDualWeights D cert P).le
                          (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) := by split_ifs <;> rfl
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hW v0, hvk0, hp0]; rfl
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hW v1, hvk1, hp1]; rfl
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hW v2, hvk2, hp2]; rfl
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hE0]; exact hC0.1
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hE1]; exact hC1.1
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hE2]; exact hC2.1
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hM0]; exact hC0.2
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hM1]; exact hC1.2
                    · dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedFaceSpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hM2]; exact hC2.2
      exact {
        v0 := v0, v1 := v1, v2 := v2
        h01 := hVSp.1, h12 := hVSp.2.1, h02 := hVSp.2.2.1
        hv0 := hVSp.2.2.2.1, hv1 := hVSp.2.2.2.2.1, hv2 := hVSp.2.2.2.2.2.1
        hp0 := hProps.1, hp1 := hProps.2.1, hp2 := hProps.2.2.1
        hl0 := hProps.2.2.2.1, hl1 := hProps.2.2.2.2.1, hl2 := hProps.2.2.2.2.2.1
        hm0 := hProps.2.2.2.2.2.2.1, hm1 := hProps.2.2.2.2.2.2.2.1, hm2 := hProps.2.2.2.2.2.2.2.2
      }
    bndIdx_lt := fun i => by rw [hIdxPad.2.1]; exact (hBnd0 i).1
    bndCompat := fun i => by
      obtain ⟨hLt, hLfIff, hCkEq, _, _⟩ := hBnd0 i
      obtain ⟨bsp, hbsp, _⟩ := hwf.bnd_cert (schemaBndIdxOf CD0 P sch i) hLt
      have hSpecEq : (sliceCertifiedK2Oracle hwf).bndSpec (schemaBndIdxOf CD P sch i) = bsp := by
        rw [hIdxPad.2.1]; dsimp only [sliceCertifiedK2Oracle]; rw [hbsp]; rfl
      rw [hSpecEq]
      refine DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.blockBoundarySpecCompat_of_toUnshiftedBoundarySpec (E.blocks i) hbsp ?_
      dsimp only [E, excisedComplexWithPad]
      cases hb : E0.blocks i with
      | ordinary _ => trivial
      | singleEar _ _ =>
        right
        have hnl : isLeafBlock (E0.blocks i) = false := by rw [hb]; rfl
        refine ⟨fun h1 => Bool.false_ne_true (hnl.symm.trans (hLfIff.mp h1)), ?_⟩
        rw [hCkEq hnl, hb]; rfl
      | forwardQuad _ _ =>
        right
        have hnl : isLeafBlock (E0.blocks i) = false := by rw [hb]; rfl
        refine ⟨fun h1 => Bool.false_ne_true (hnl.symm.trans (hLfIff.mp h1)), ?_⟩
        rw [hCkEq hnl, hb]; rfl
      | backwardQuad _ _ =>
        right
        have hnl : isLeafBlock (E0.blocks i) = false := by rw [hb]; rfl
        refine ⟨fun h1 => Bool.false_ne_true (hnl.symm.trans (hLfIff.mp h1)), ?_⟩
        rw [hCkEq hnl, hb]; rfl
      | leaf4 _ _ => exact hLfIff.mpr (by rw [hb]; rfl)
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
        refine ⟨hLfIff.mpr (by rw [hb]; rfl), cm4PtMode_of_initSliceEnv hinit hCm4 (initSliceEnv_kind_v4fCm4 hinit ?_)⟩
        have hck := hCm4Kind i; rw [hb] at hck; exact hck
    bndAlign := fun i => by
      obtain ⟨hLt, _, _, hCiEq, hCjEq⟩ := hBnd0 i
      obtain ⟨bsp, hbsp, _⟩ := hwf.bnd_cert (schemaBndIdxOf CD0 P sch i) hLt
      have hSpecEq : (sliceCertifiedK2Oracle hwf).bndSpec (schemaBndIdxOf CD P sch i) = bsp := by
        rw [hIdxPad.2.1]; dsimp only [sliceCertifiedK2Oracle]; rw [hbsp]; rfl
      rw [hSpecEq]
      have hBk := L.bnd_keys_match i
      dsimp only at hBk
      rw [← hIdxP0.2.1 i] at hBk
      have hStartEq : (E.blocks i).startIdx = (E0.blocks i).startIdx := excisionBlockWithPad_startIdx pp _
      have hStepEq : (E.blocks i).stepLen = (E0.blocks i).stepLen := excisionBlockWithPad_stepLen pp _
      rw [hStartEq, hStepEq]
      have hCutEq : E.cutBit = E0.cutBit := funext (excisionBlockWithPad_cutBit E0 pp)
      rw [hCutEq]
      unfold toUnshiftedBoundarySpec at hbsp; dsimp only [bind, Option.bind] at hbsp
      cases hpi : env.dm.pMap.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ou with
      | none => rw [hpi] at hbsp; cases hbsp
      | some piV =>
        rw [hpi] at hbsp
        cases hpj : env.dm.pMap.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ov with
        | none => rw [hpj] at hbsp; cases hbsp
        | some pjV =>
          rw [hpj] at hbsp
          cases hlx : env.dm.lxMap.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ek with
          | none => rw [hlx] at hbsp; cases hbsp
          | some lxV =>
            rw [hlx] at hbsp
            cases hle : env.dm.leMap.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ek with
            | none => rw [hle] at hbsp; cases hbsp
            | some leV =>
              rw [hle] at hbsp
              cases hp1i : env.dm.p1Map.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ou with
              | none => rw [hp1i] at hbsp; cases hbsp
              | some p1iV =>
                rw [hp1i] at hbsp
                cases hp1j : env.dm.p1Map.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ov with
                | none => rw [hp1j] at hbsp; cases hbsp
                | some p1jV =>
                  rw [hp1j] at hbsp
                  cases hp2i : env.dm.p2Map.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ou with
                  | none => rw [hp2i] at hbsp; cases hbsp
                  | some p2iV =>
                    rw [hp2i] at hbsp
                    cases hp2j : env.dm.p2Map.getOpt (env.bndKeys.getD (schemaBndIdxOf CD0 P sch i) default).bs.ov with
                    | none => rw [hp2j] at hbsp; cases hbsp
                    | some p2jV =>
                      rw [hp2j] at hbsp; simp only [Option.some.injEq] at hbsp
                      subst hbsp
                      have hW := onlineWitnessDualPriceData_W_p_eq D (pi1 := pi1) (entries := entries)
                        hwf hAutoDom.deep_tau_mem L.vkOf L.vkOf_deep L.ekOf L.ekOf_antisymm
                      exact {
                        hL := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq, buildK4GlobalDualWeights_L]
                          change (env.dm.L : ℝ) / _ = (env.c.L : ℝ) / _
                          rw [hEx.2.2.1]
                        hpi := by dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hW, hBk.1, hpi]; rfl
                        hpj := by dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]; rw [mkRat_cast_real_local _ hDenPos, hDenEq, hW, hBk.2.1, hpj]; rfl
                        hlx := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.2.2]; dsimp only; rw [hlx]; simp
                        hle := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.2.2]; dsimp only; rw [hle]; simp
                        hp1i := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.1, hp1i]; simp
                        hp1j := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.2.1, hp1j]; simp
                        hp2i := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.1, hp2i]; simp
                        hp2j := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq]
                          dsimp only [buildK4GlobalDualWeights, P, onlineWitnessDualPriceData]
                          rw [hBk.2.1, hp2j]; simp
                        hwi := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq, hCiEq]
                          unfold eq17LeftWeight
                          change ((_ * env.dm.cp : Int) : ℝ) / _ = _ * ((env.dm.cp : ℝ) / _)
                          cases E0.cutBit i <;> cases E0.cutBit ((finRotate cert.B0).symm i) <;> (push_cast; ring)
                        hwj := by
                          dsimp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkUnshiftedBoundarySpec]
                          rw [mkRat_cast_real_local _ hDenPos, hDenEq, hCjEq]
                          unfold eq17RightWeight
                          change ((_ * env.dm.cp : Int) : ℝ) / _ = _ * ((env.dm.cp : ℝ) / _)
                          cases E0.cutBit i <;> cases E0.cutBit (finRotate cert.B0 i) <;> (push_cast; ring)
                      }
    padIdx_lt := fun i hi => by
      rw [hIdxPad.2.2]; exact hFP0.2 i (by rwa [excisedComplexWithPad_excisedLeafPadBlocks] at hi)
    padMatch := hPadMatch
  }
  exact ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩

/-- Backward-compatible wrapper around `k4Witness_balance_and_compat_of_keyLabelingDM`
for callers holding strict `K4OnlineKeyLabeling`. -/
theorem k4Witness_balance_and_compat_of_keyLabeling
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hCm4 : checkRawSliceCm4PtMode bun sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (E0 : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD0 : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E0)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hCm4Kind : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
      match E0.blocks i with
      | .leaf4Cm4 .. => (materializeK4SliceCert env pi1 entries).kind = .v4fCm4
      | _ => True)
    (hNoLeafInNonLp :
      (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E0.blocks i) = false) ∧
      (∀ j : Fin CD0.R, match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E0.blocks i) = false
        | _ => True))
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E0 env entries CD0)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true)
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD0.sCount CD0.c2Count)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E0 CD0)
    (L : K4OnlineKeyLabeling D (initSliceEnv_wf hcache hinit).1 E0 CD0 hAutoDom.deep_tau_mem)
    (hBalFromPad : ∀ (pp : PadParams)
      (P : K4DualPriceData D (materializeK4SliceCert env pi1 entries)),
      (∀ i ∈ excisedLeafPadBlocks (excisedComplexWithPad E0 pp),
        match (excisedComplexWithPad E0 pp).blocks i with
        | .leaf4 lf pp' =>
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D
              (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P) lf.p lf.k0 2 pp'
        | .leaf4Cm4 kStart _ _ _ padV pp' _ _ _ _ _ =>
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.PadMatchesWeights D
              (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P) padV.1 kStart 3 pp'
        | _ => True) →
      ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
        ((excisedComplexWithPad E0 pp).blocks i).ZeroFootprintBalance
          (buildK4GlobalDualWeights D (materializeK4SliceCert env pi1 entries) P)) :
    let hwf := (initSliceEnv_wf hcache hinit).1
    let cert := materializeK4SliceCert env pi1 entries
    let sch := onlineAutomatonSchema env entries
    let pp := witnessPadParamsOf D hwf E0 CD0 hAutoDom.deep_tau_mem
    let E := excisedComplexWithPad E0 pp
    let CD := corridorDecompWithPad CD0 pp
    let P := onlineWitnessDualPriceData D hwf hAutoDom.deep_tau_mem L.vkOf L.ekOf L.ekOf_antisymm
    (∀ i : Fin cert.B0, (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P)) ∧
    K4PShellAligned D cert E P sch CD ∧
    Nonempty (K4SchemaOracleCompat D E P (sliceCertifiedK2Oracle hwf) sch CD) ∧
    K4OnlineCorridorDomain D cert E P sch env entries CD :=
  k4Witness_balance_and_compat_of_keyLabelingDM hcache hinit hSlOk hCm4 hpi1 hentSpec
    D E0 CD0 hMatch hCm4Kind hNoLeafInNonLp hAutoDom hNd hGuards hFaceLens L.toDM hBalFromPad

/-! ## Section 5: Dispatch-Ready `CompactStream.Payload` Closure Wrappers

Eliminates the ENTIRE `hGeom` existential record (`E`, `P`, `ZeroFootprintBalance`,
`ExcisedCoreBlockCover`, `K4ExcisedWellFormed`, `K4PShellAligned`,
`K4SchemaOracleCompat`, `K4OnlineCorridorDomain`) AND `hC2Price` in favor of:
- decidable witness-closure guards (`checkK4BundlePayloadWitnessGuards` /
  `checkK4ShardPayloadsWitnessGuards`),
- genuine cover-level frontend facts (`hM29Empty`, `hLayout`, `hCapDecomp`,
  `hNonAdjD2`, `hMultiDeep`), and
- `K4SliceOnlineFrontend` (canonical `ec`, `CD0`, `noP3`, `no00`, `autoDom`,
  `keyLabeling`, plus `leafKind`/`leafStable`/`noLeafInNonLp` which are vacuously
  discharged for all `a = 0` slices via `K4SliceOnlineFrontend.of_a0`). -/

/-- Zero placeholder `PadParams` used only to construct the initial excised complex
before `witnessPadParamsOf` retags every leaf pad block to the certified oracle params. -/
def zeroPadParams : PadParams := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Genuine per-slice frontend/domain/key-labeling obligations remaining once
`FlowDuality.WitnessConstruction` constructs `E`, `P`, `CD`, `ZeroFootprintBalance`,
`ExcisedCoreBlockCover`, `K4ExcisedWellFormed`, `K4PShellAligned`,
`K4SchemaOracleCompat`, `K4OnlineCorridorDomain`, and `hC2Price` automatically. -/
structure K4SliceOnlineFrontend
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)) : Type where
  leafKind : K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries)
  leafStable :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    K4LeafExcisionStable D (materializeK4SliceCert env pi1 entries) ec.E
  pocketGuards :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    K4ExcisedPocketGuards D ec.E (materializeK4SliceCert env pi1 entries)
  noP3 :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    ∀ v ∈ survivingPureShell D ec.E,
      (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1
  no00 : K4No00Guard D (materializeK4SliceCert env pi1 entries)
  noLeafInNonLp :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      hM29Empty hLayout hCapDecomp leafStable).2
    let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
    (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (ec.E.blocks i) = false) ∧
    (∀ j : Fin CD0.R, match CD0.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (ec.E.blocks i) = false
      | _ => True)
  autoDom :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      hM29Empty hLayout hCapDecomp leafStable).2
    let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
    K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) ec.E env entries CD0
  keyLabeling :
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch leafKind zeroPadParams
    let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
      (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
    let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
      hM29Empty hLayout hCapDecomp leafStable).2
    let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
    K4OnlineKeyLabeling D hwf ec.E CD0 autoDom.deep_tau_mem

/-- Convenience constructor for `a = 0` slices: automatically discharges `leafKind`,
`leafStable`, and `noLeafInNonLp`. -/
noncomputable def K4SliceOnlineFrontend.of_a0
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {eval : K2EvaluatorSpec} {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (noP3 :
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      ∀ v ∈ survivingPureShell D ec.E,
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1)
    (no00 : K4No00Guard D (materializeK4SliceCert env pi1 entries))
    (autoDom :
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
      K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) ec.E env entries CD0)
    (keyLabeling :
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
        (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
      K4OnlineKeyLabeling D hwf ec.E CD0 autoDom.deep_tau_mem) :
    K4SliceOnlineFrontend D hT hwf hchk hMatch hGuards hConn hM29Empty hLayout hCapDecomp := by
  let lk : K4LeafKindMatchesCert D (materializeK4SliceCert env pi1 entries) :=
    K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)
  let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch lk zeroPadParams
  have hNoLf : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0,
      isLeafBlock (ec.E.blocks i) = false := by
    intro i
    have h0 : (Finset.univ.filter fun b : Fin (materializeK4SliceCert env pi1 entries).B0 =>
        isLeafBlock (ec.E.blocks b) = true).card = 0 := ec.leafCount.trans ha0
    have hemp := Finset.card_eq_zero.mp h0
    cases hb : isLeafBlock (ec.E.blocks i) with
    | false => rfl
    | true =>
      have hm : i ∈ Finset.univ.filter fun b => isLeafBlock (ec.E.blocks b) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [hemp] at hm; exact (Finset.notMem_empty _ hm).elim
  refine {
    leafKind := lk
    leafStable := K4LeafExcisionStable.of_a0 D ec.E ha0
    pocketGuards := k4ExcisedPocketGuards_of_noLeaf hMatch hGuards
      (Finset.card_eq_zero.mp (by
        rw [excisedComplex_leaves_card_eq_leafBlocks ec.E, ec.leafCount, ha0])) ha0
    noP3 := noP3
    no00 := no00
    noLeafInNonLp := ⟨fun _ _ i _ => hNoLf i, fun j => by
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp (K4LeafExcisionStable.of_a0 D ec.E ha0)).2
      let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF noP3 no00
      cases CD0.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => exact fun _ i _ => hNoLf i
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    autoDom := autoDom
    keyLabeling := keyLabeling
  }

/-- **Closed Single-Slice `CompactStream.Payload` Exclusion Theorem (dispatch-ready)**:
eliminates `hC2Price` and the entire `hGeom` existential record (`E`, `P`,
`ZeroFootprintBalance`, `ExcisedCoreBlockCover`, `K4ExcisedWellFormed`,
`K4PShellAligned`, `K4SchemaOracleCompat`, `K4OnlineCorridorDomain`) from
`FlowDuality.ExclusionBridge.k4_slice_payload_excluded_of_cover`. -/
theorem k4_slice_payload_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundlePayload cache bunPayload potPayload = true)
    (hGuard : checkK4BundlePayloadWitnessGuards bunPayload = true)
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
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hFront :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D),
        Nonempty (K4SliceOnlineFrontend D hT hwf hchk hMatch hGuards hConn
          hM29Empty hLayout hCapDecomp)) :
    False := by
  rcases deepGraphConnected_or_nonAdjD2_of_cover D hdPos hMultiDeep with hConn | hNonAdj
  · obtain ⟨hDenF, hCm4, hNd⟩ :=
      checkRawSliceWitnessGuards_of_bundlePayload hGuard hDecB hBun hsi
    unfold checkK4OnlineBundlePayload at hok
    rw [hDecB, hDecP] at hok; dsimp only at hok
    rw [hBun, hPots] at hok; dsimp only at hok
    unfold checkK4OnlineBundleBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSlOk : checkK4OnlineSliceBool cache bun (bun.slices.getD si default) (pots.getD si default) = true :=
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok.2 si hsi
    unfold checkK4OnlineSliceBool at hSlOk
    cases hinit : initSliceEnv cache bun (bun.slices.getD si default) (pots.getD si default) none with
    | none => rw [hinit] at hSlOk; cases hSlOk
    | some env =>
      rw [hinit] at hSlOk
      have hwf := (initSliceEnv_wf hcache hinit).1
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
      obtain ⟨F⟩ := hFront env pi1 entries hwf hchk hMatch hGuards hConn
      let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch F.leafKind zeroPadParams
      let hCoreE := excisedCoreBlockCover_of_excised D hT ec.E
        (hMatch.a_eq.symm ▸ sliceEnv_a_le_one hwf) ec.leafEq
      let hWF := (k4ExcisedClosureData_core_and_wf (sliceEnv_a_le_one hwf) hMatch ec
        hM29Empty hLayout hCapDecomp F.leafStable).2
      let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch ec.E hGuards hConn hCoreE hWF F.noP3 F.no00
      have hCounts := k4CorridorDecomp_of_excised_counts D hT hchk hMatch ec.E hGuards hConn hCoreE hWF F.noP3 F.no00
      let hGuardsAt := F.pocketGuards.castCounts hCounts.1 hCounts.2
      have hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) ec.E CD0 :=
        k4CorridorDecomp_of_excised_faceLengths D hT hchk hMatch ec.E hGuards hConn hCoreE hWF F.noP3 F.no00
      have hClosed := k4Witness_balance_and_compat_of_keyLabeling hcache hinit hSlOk hCm4
        hpi1 hentSpec D ec.E CD0 hMatch ec.cm4Kind
        ⟨F.noLeafInNonLp.1, fun j => by
          have h := F.noLeafInNonLp.2 j; cases hst : CD0.step j <;> rw [hst] at h <;> exact h⟩
        F.autoDom hNd hGuardsAt hFaceLens F.keyLabeling
        (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)
      obtain ⟨hBal, hPShell, ⟨hCompat⟩, hDom⟩ := hClosed
      exact k4Online_slice_excluded_of_excised D hT hchk hMatch
        (excisedComplexWithPad ec.E (witnessPadParamsOf D hwf ec.E CD0 F.autoDom.deep_tau_mem))
        (onlineWitnessDualPriceData D hwf F.autoDom.deep_tau_mem
          F.keyLabeling.vkOf F.keyLabeling.ekOf F.keyLabeling.ekOf_antisymm)
        hBal (sliceCertifiedK2Oracle hwf) (onlineAutomatonSchema env entries) env entries
        hOnline (corridorDecompWithPad CD0 (witnessPadParamsOf D hwf ec.E CD0 F.autoDom.deep_tau_mem))
        hGuardsAt hPShell hCompat hDom
  · exact hNonAdj.elim hNonAdjD2

/-- **Closed Box-Union `CompactStream.Payload` Exclusion Theorem (dispatch-ready)**:
given shard `CompactStream.Payload` arrays passing `checkK4OnlineShardPayloads` AND
`checkK4ShardPayloadsWitnessGuards`, a `targetBox` covered by `boxes`, and a
per-box slice assignment providing `K4SliceOnlineFrontend`, concludes `False`
with NO `hGeom` existential record and NO `hC2Price`. -/
theorem k4_box_union_payload_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (hGuard : checkK4ShardPayloadsWitnessGuards bunPayloads = true)
    (targetBox : DomainBox) (boxes : List DomainBox)
    (hCover : checkBoxUnionCovers targetBox boxes = true)
    (hMem : extractDomainPoint D ∈ targetBox)
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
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
        (∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
          (hwf : SliceEnvWF eval env)
          (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
          (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
          (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
          (hConn : DeepGraphConnected D),
          Nonempty (K4SliceOnlineFrontend D hT hwf hchk hMatch hGuards hConn
            hM29Empty hLayout hCapDecomp))) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  obtain ⟨box, hboxMem, hMemBox⟩ := checkBoxUnionCovers_sound hCover (extractDomainPoint D) hMem
  obtain ⟨bi, si, hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, hsi, hBox, hC2Box, hFront⟩ :=
    hAssign box hboxMem cache hcache
  exact k4_slice_payload_closed D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) (checkK4BundlePayloadWitnessGuards_of_shard hGuard hbi)
    hdB hdP hB hP si hsi box hBox hC2Box hMemBox hdPos hNonAdjD2 hMultiDeep
    hM29Empty hLayout hCapDecomp hFront

/-- **Closed Core-Peel `CompactStream.Payload` Exclusion Theorem (dispatch-ready)**:
handles peeled complement-set cells (`CorePeelRecord`), splitting `rec.parentTuples`
into `rec.peeledTuples` (`hPeelRefuted`) and `rec.exclTuples` (verified by an accepted
`CompactStream.Payload` complement-set shard passing `checkK4ShardPayloadsWitnessGuards`),
with NO `hGeom` existential record and NO `hC2Price`. -/
theorem k4_core_peel_payload_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true)
    (hGuard : checkK4ShardPayloadsWitnessGuards bunPayloads = true)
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
    (coreTupleOf : SliceEnv → Array Int → List Fc6PortEntry → List Nat)
    (hInParent : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.parentTuples)
    (hPeelRefuted : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.peeledTuples → False)
    (hExclEq : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      coreTupleOf env pi1 entries ∈ rec.exclTuples →
      ∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
        ct.degs.toList ≠ coreTupleOf env pi1 entries)
    (hdPos : 1 ≤ deepCount D)
    (hNonAdjD2 : NonAdjacentTwoDeep D → False)
    (hMultiDeep : 3 ≤ deepCount D → DeepGraphConnected D)
    (hM29Empty : D.m = 29 → oooBoundaryEdges D = ∅)
    (hLayout : D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hCapDecomp : ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2))
    (hFront :
      ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
        (hwf : SliceEnvWF eval env)
        (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
        (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
        (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
        (hConn : DeepGraphConnected D),
        coreTupleOf env pi1 entries ∈ rec.exclTuples →
        (∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
          ct.degs.toList ≠ coreTupleOf env pi1 entries) →
        Nonempty (K4SliceOnlineFrontend D hT hwf hchk hMatch hGuards hConn
          hM29Empty hLayout hCapDecomp)) :
    False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok eval bunPayloads potPayloads hintPayload hok
  exact k4_slice_payload_closed D hT bunPayloads[bi] potPayloads[bi] hcache
    (hBunOk bi hbi hpi) (checkK4BundlePayloadWitnessGuards_of_shard hGuard hbi)
    hDecB hDecP hBun hPots si hsi box hBox hC2Box hMem hdPos hNonAdjD2 hMultiDeep
    hM29Empty hLayout hCapDecomp
    (fun env pi1 entries hwf hchk hMatch hGuards hConn => by
      have hSplit := (checkExactDisjointPeel_sound hDisj).1 (coreTupleOf env pi1 entries) |>.mp
        (hInParent env pi1 entries)
      rcases hSplit with hPeel | hExcl
      · exact (hPeelRefuted env pi1 entries hPeel).elim
      · exact hFront env pi1 entries hwf hchk hMatch hGuards hConn hExcl
          (hExclEq env pi1 entries hExcl))

end DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
