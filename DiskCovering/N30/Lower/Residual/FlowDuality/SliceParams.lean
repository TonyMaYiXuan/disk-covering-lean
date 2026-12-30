module

public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part00
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part01
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part19
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part00
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part01
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part19
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
meta import DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices

@[expose] public section

/-!
Concrete per-slice `K4` parameter, cutoff, and shard-soundness closure layer


1. **`hShardOnlineOk` bridge (`Section 1`)**:
   - Discharges `actualK4_20_shards_bundle_sound` and `actualK4_20_shards_sliceEnv_sound`
     unconditionally across all `20/20` `FlowDuality/Part00..19` shards via
     `Oracles.FastInstances.voronoiK2FastSound`, `actualK4FlowShardVerified`, and
     `FlowDuality.SliceHooks.flowShard_extract_{bundle_sound,sliceEnv}`.
   - Isolates `k4ShardOnlineOk_of_parity` (the boolean parity bridge between
     `Bridges.NativeFlowDuality` and `Bridges.FlowDualityOnline.checkK4OnlineShardPayloads`,
     discharged in `DiskCovering.N30.Lower.Residual.Complete`).

2. **`20/20` shard parameter & cutoff guards (`Section 2`)**:
   - `all_20_a0ParamGuards_ok`: `293/293` `a = 0` slices pass `checkA0ShardParamGuard`.
   - `all_20_tauIntCovers_ok`: all `360/360` slices pass `checkBuildTauIntCovers`
     (including all `37/37` `a = 0` and all `14/14` `a = 1` slices with `fHi ≥ 4, d ≥ 5, cap = true`).
   - `all_20_a1ParamGuards_ok`: `67/67` `a = 1` slices pass `checkA1ShardParamGuard`
     (`nTarget = 30`, `kind ∈ {101, 103}`, `e2 = 0`, `maxC2 = 0`, `allowS1 = 1`, `exactS = 0`,
     `useN3 = 0`, `no00 = 0`, `mTauMode = 0`, `ooCutSep = 0`, `factoredC6 = 0`, `reg ≠ 0`,
     `4 ≤ degCap`, `d ≥ 2 → degDMin ≤ degCap`, `d = 1 → useIc = 0`, `gLpMax + 2 ≤ B0`,
     `gThrPrice ∈ {0, 4}`, `etp = ees`, `exclCore.isEmpty`).
   - `all_20_a1DdZeroGuarded_ok` + `a1_ddEdgesZeroPrice_of_shard_guarded`:
     `38/38` `fHi > 0, d > 2, a = 1` slices satisfy `ddEdgesZeroPriceA1 env = true`
     (`0` slices have `fHi > 0, d ≤ 2`; `29/29` have `fHi = 0`, including the exact `7`
     untouched `d = 2, fHi = 0` failures `fd[24, 44, 74, 102, 214, 216, 220]`).

3. **`DomainBox` cutoff proofs across all `249` `.k4Slice` items / `311` boxes (`Section 3`)**:
   - Proves `fd[15]` (`Part07[2][0]`) is the UNIQUE `reg = 0` slice among all `360` slices
     and sits in `md[13]` with `regimeId = 0` (`RegimeSet.bhOnly`), yielding
     `reg_ok_of_bhOnly_box` (`∀ s ∈ ShellSites D, 1 ≤ fanDegree D s`).
   - Checks `checkAllMultiDeepK4SliceBoxCutoffs` across all `249/249` items / `311/311` boxes.
   - Proves general `core_g_le_of_box`, `singlePocket_g_le_of_box`, and
     `doublePocket_g_le_of_maxMp_zero` helpers, plus explicit `a0ParamGuard` + `tauIntCovers`
     verification for all `5` `D2PeelK4Hooks` slices `fd[149,150,181,201,174]` and all `4`
     `K3HigherDEar` slices `fd[129,133,161,132]`.

4. **General `factoredC6 = 1` cut-word checker for all `65/65` `a = 0` slices (`Section 4`)**:
   - Generalizes `TwoDeep.PeeledSlices.checkFc6AllSingleModeWords` (`e1 ≤ 1`, `42/65`) to
     `checkFc6AllEarCutWords` (arbitrary `e1: Nat`, `e2 = 0`, covering all `65/65` including
     the `23` `e1 = 2` slices!) with full kernel proof `fc6_weights_ok_of_checkFc6AllEarCutWords`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites fanDegree zeroFanCount zeroFanSites singlePocketSites)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox FanRegime RegimeSet MultiDeepCellSpec extractDomainPoint extractFanRegime
   maxCoreFanDegree maxTipFanDegree multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (K4SliceBoxSpec CellSubBoxSpec MultiDeepPartitionEntry actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4Ear2Orient K4CutPair K4CutKind K4CorridorDecomp cutPairAt blockCutKind
   isSingleEarBlock isQuadBlock isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (K4ExcisedComplex)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry AutoParams DonorMaps DPState VKey
   tDi tDD allIdx allIdx_iff initSliceEnv initSliceEnv_wf initSlicePrep decodeK4RawBundle decodeK4Pot
   decodeExclCoreTuples buildTauInt buildDonorMaps tauAllOf sliceAutoParams capTau
   cmpVKey mkV1 mkE2 checkRawSliceMatchesBox checkK4OnlineShardPayloads
   checkK4OnlineSliceEnv materializeK4SliceCert materializeFc6Cert materializeFc6Certs
   onlineAutomatonSchema ear2DomainItems fc6GetW cutPairToPair pairIdxOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (initSliceEnv_extra_fields)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
  (VoronoiK2FastSound nkK2Evaluator FlowShardVerified)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads k4PotPayloads k4HintPayload
   actualK4FlowShardVerified k4BundleLoc decodeFdBundlePair)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
  (flowShard_extract_bundle_sound flowShard_extract_sliceEnv
   checkA0SliceParamGuard checkA0BundleParamGuard checkA0ShardParamGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend (ddEdgesZeroPriceA1)

/-! ## Section 1: `hShardOnlineOk` Bridge & Direct `20/20` Shard Extraction -/

/-- Zero-premise `VoronoiK2FastSound` instance from `Oracles.FastInstances`. -/
theorem actualK4_hK2 : VoronoiK2FastSound :=
  DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2FastSound

/-- All `20/20` `FlowDuality/Part00..19` shards wired directly to bundle soundness
(`0` extra hypotheses, no redundant `checkK4OnlineShardPayloads`). -/
theorem actualK4_20_shards_bundle_sound (i : Fin 20)
    (bi : Nat) (hiB : bi < (k4BunPayloads i).size) (hiP : bi < (k4PotPayloads i).size) :
    ∃ rawBun rawPot bun pots,
      (k4BunPayloads i)[bi].decode = some rawBun ∧
      (k4PotPayloads i)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.slices.size = pots.size ∧
      ∀ si < bun.slices.size,
        let sl := bun.slices.getD si default
        ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
          (cert : K4SliceCert) (S : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4AutomatonSchema),
          SliceEnvWF (nkK2Evaluator actualK4_hK2) env ∧
          checkK4Slice cert = true ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4OnlineTransitionComplete cert S env entries ∧
          Nonempty (DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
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
  flowShard_extract_bundle_sound actualK4_hK2 (actualK4FlowShardVerified i) bi hiB hiP rfl rfl

/-- All `20/20` `FlowDuality/Part00..19` shards wired directly to `SliceEnvWF` +
`checkK4OnlineSliceEnv = true` + `checkK4Slice = true` + `K4OnlineTransitionComplete` +
`CertifiedK2Oracle` (`0` extra hypotheses). -/
theorem actualK4_20_shards_sliceEnv_sound (i : Fin 20) :
    (k4BunPayloads i).size = (k4PotPayloads i).size ∧
    ∃ rawBuns rawPots hintArr buns potArrs,
      (k4BunPayloads i).mapM Payload.decode = some rawBuns ∧
      (k4PotPayloads i).mapM Payload.decode = some rawPots ∧
      (k4HintPayload i).decode = some hintArr ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM decodeK4Pot = some potArrs ∧
      buns.size = (k4BunPayloads i).size ∧
      potArrs.size = (k4PotPayloads i).size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          let pot := pots.getD si default
          ∃ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
            SliceEnvWF (nkK2Evaluator actualK4_hK2) env ∧
            checkK4OnlineSliceEnv env = true ∧
            env.bun = bun ∧ env.sl = sl ∧ env.pot = pot ∧
            checkK4Slice (materializeK4SliceCert env pi1 entries) = true ∧
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4OnlineTransitionComplete (materializeK4SliceCert env pi1 entries)
              (onlineAutomatonSchema env entries) env entries ∧
            Nonempty (DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.CertifiedK2Oracle
              (materializeK4SliceCert env pi1 entries).faceBounds
              (materializeK4SliceCert env pi1 entries).bndBounds
              (materializeK4SliceCert env pi1 entries).padBounds) :=
  flowShard_extract_sliceEnv actualK4_hK2 (actualK4FlowShardVerified i)

/-- Exact 1-line bridge reducing `FlowDuality.DispatchTable.K4DispatchHooks.hShardOnlineOk`
to `verifyShardK2Hints`/`initSliceEnv` boolean parity from `Bridges.NativeFlowDuality`. -/
theorem k4ShardOnlineOk_of_parity
    (hParity : ∀ i : Fin 20,
      FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) →
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true) :
    ∀ i : Fin 20,
      checkK4OnlineShardPayloads (nkK2Evaluator actualK4_hK2)
        (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true :=
  fun i => hParity i (actualK4FlowShardVerified i)

/-! ## Section 2: `20/20` Parameter Guards, `checkBuildTauIntCovers`, & `ddEdgesZeroPriceA1` -/

/-! ### 2A. All `293/293` `a = 0` parameter guards -/

theorem p00_a0ParamGuard_ok : checkA0ShardParamGuard Part00.bundlePayloads = true := by native_decide
theorem p01_a0ParamGuard_ok : checkA0ShardParamGuard Part01.bundlePayloads = true := by native_decide
theorem p02_a0ParamGuard_ok : checkA0ShardParamGuard Part02.bundlePayloads = true := by native_decide
theorem p03_a0ParamGuard_ok : checkA0ShardParamGuard Part03.bundlePayloads = true := by native_decide
theorem p04_a0ParamGuard_ok : checkA0ShardParamGuard Part04.bundlePayloads = true := by native_decide
theorem p05_a0ParamGuard_ok : checkA0ShardParamGuard Part05.bundlePayloads = true := by native_decide
theorem p06_a0ParamGuard_ok : checkA0ShardParamGuard Part06.bundlePayloads = true := by native_decide
theorem p07_a0ParamGuard_ok : checkA0ShardParamGuard Part07.bundlePayloads = true := by native_decide
theorem p08_a0ParamGuard_ok : checkA0ShardParamGuard Part08.bundlePayloads = true := by native_decide
theorem p09_a0ParamGuard_ok : checkA0ShardParamGuard Part09.bundlePayloads = true := by native_decide
theorem p10_a0ParamGuard_ok : checkA0ShardParamGuard Part10.bundlePayloads = true := by native_decide
theorem p11_a0ParamGuard_ok : checkA0ShardParamGuard Part11.bundlePayloads = true := by native_decide
theorem p12_a0ParamGuard_ok : checkA0ShardParamGuard Part12.bundlePayloads = true := by native_decide
theorem p13_a0ParamGuard_ok : checkA0ShardParamGuard Part13.bundlePayloads = true := by native_decide
theorem p14_a0ParamGuard_ok : checkA0ShardParamGuard Part14.bundlePayloads = true := by native_decide
theorem p15_a0ParamGuard_ok : checkA0ShardParamGuard Part15.bundlePayloads = true := by native_decide
theorem p16_a0ParamGuard_ok : checkA0ShardParamGuard Part16.bundlePayloads = true := by native_decide
theorem p17_a0ParamGuard_ok : checkA0ShardParamGuard Part17.bundlePayloads = true := by native_decide
theorem p18_a0ParamGuard_ok : checkA0ShardParamGuard Part18.bundlePayloads = true := by native_decide
theorem p19_a0ParamGuard_ok : checkA0ShardParamGuard Part19.bundlePayloads = true := by native_decide

theorem all_20_a0ParamGuards_ok (i : Fin 20) :
    checkA0ShardParamGuard (k4BunPayloads i) = true :=
  match i with
  | ⟨0, _⟩ => p00_a0ParamGuard_ok | ⟨1, _⟩ => p01_a0ParamGuard_ok
  | ⟨2, _⟩ => p02_a0ParamGuard_ok | ⟨3, _⟩ => p03_a0ParamGuard_ok
  | ⟨4, _⟩ => p04_a0ParamGuard_ok | ⟨5, _⟩ => p05_a0ParamGuard_ok
  | ⟨6, _⟩ => p06_a0ParamGuard_ok | ⟨7, _⟩ => p07_a0ParamGuard_ok
  | ⟨8, _⟩ => p08_a0ParamGuard_ok | ⟨9, _⟩ => p09_a0ParamGuard_ok
  | ⟨10, _⟩ => p10_a0ParamGuard_ok | ⟨11, _⟩ => p11_a0ParamGuard_ok
  | ⟨12, _⟩ => p12_a0ParamGuard_ok | ⟨13, _⟩ => p13_a0ParamGuard_ok
  | ⟨14, _⟩ => p14_a0ParamGuard_ok | ⟨15, _⟩ => p15_a0ParamGuard_ok
  | ⟨16, _⟩ => p16_a0ParamGuard_ok | ⟨17, _⟩ => p17_a0ParamGuard_ok
  | ⟨18, _⟩ => p18_a0ParamGuard_ok | ⟨19, _⟩ => p19_a0ParamGuard_ok
  | ⟨n + 20, h⟩ => absurd h (by omega)

theorem a0SliceParamGuard_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkA0SliceParamGuard bun (bun.slices.getD si default) = true := by
  have hSh := all_20_a0ParamGuards_ok pi
  unfold checkA0ShardParamGuard at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  unfold checkA0BundleParamGuard at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-! ### 2B. All `360/360` `checkBuildTauIntCovers` (bypasses `Array.qsort` opacity) -/

/-- Local copy of `FlowDuality.OneCapGeometry.checkBuildTauIntCovers` (self-contained copy). -/
def checkBuildTauIntCovers (p : AutoParams) : Bool :=
  let ti := buildTauInt p
  if p.fHi < 4 || min p.d (p.fHi + 1) ≤ 4 then true
  else (List.range (min p.d (p.fHi + 1) - 4)).all fun dr =>
    ti.any (· == capTau p.degCap (mkV1 tDi (4 + dr)))

/-- Unconditional `buildTauInt` membership whenever `checkBuildTauIntCovers p = true`. -/
theorem buildTauInt_mem_of_check (p : AutoParams) {r : Nat}
    (hr4 : 4 ≤ r) (hrLt : r < min p.d (p.fHi + 1))
    (hChk : checkBuildTauIntCovers p = true) :
    capTau p.degCap (mkV1 tDi r) ∈ (buildTauInt p).toList := by
  unfold checkBuildTauIntCovers at hChk
  have hcond : (p.fHi < 4 || min p.d (p.fHi + 1) ≤ 4) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hChk
  have hAny := hChk (r - 4) (List.mem_range.mpr (by omega))
  obtain ⟨i, hi, heq⟩ := Array.any_eq_true.mp hAny
  have hEqV : (buildTauInt p)[i]'hi = capTau p.degCap (mkV1 tDi r) := by
    rw [show 4 + (r - 4) = r by omega] at heq
    exact beq_iff_eq.mp heq
  rw [← hEqV]; exact Array.getElem_mem_toList hi

def checkShardTauIntCovers (bunPayloads : Array Payload) : Bool :=
  allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun =>
          allIdx bun.slices.size fun si =>
            checkBuildTauIntCovers (sliceAutoParams bun (bun.slices.getD si default))
        | none => false
      | none => false
    | none => false

theorem p00_tauIntCovers_ok : checkShardTauIntCovers Part00.bundlePayloads = true := by native_decide
theorem p01_tauIntCovers_ok : checkShardTauIntCovers Part01.bundlePayloads = true := by native_decide
theorem p02_tauIntCovers_ok : checkShardTauIntCovers Part02.bundlePayloads = true := by native_decide
theorem p03_tauIntCovers_ok : checkShardTauIntCovers Part03.bundlePayloads = true := by native_decide
theorem p04_tauIntCovers_ok : checkShardTauIntCovers Part04.bundlePayloads = true := by native_decide
theorem p05_tauIntCovers_ok : checkShardTauIntCovers Part05.bundlePayloads = true := by native_decide
theorem p06_tauIntCovers_ok : checkShardTauIntCovers Part06.bundlePayloads = true := by native_decide
theorem p07_tauIntCovers_ok : checkShardTauIntCovers Part07.bundlePayloads = true := by native_decide
theorem p08_tauIntCovers_ok : checkShardTauIntCovers Part08.bundlePayloads = true := by native_decide
theorem p09_tauIntCovers_ok : checkShardTauIntCovers Part09.bundlePayloads = true := by native_decide
theorem p10_tauIntCovers_ok : checkShardTauIntCovers Part10.bundlePayloads = true := by native_decide
theorem p11_tauIntCovers_ok : checkShardTauIntCovers Part11.bundlePayloads = true := by native_decide
theorem p12_tauIntCovers_ok : checkShardTauIntCovers Part12.bundlePayloads = true := by native_decide
theorem p13_tauIntCovers_ok : checkShardTauIntCovers Part13.bundlePayloads = true := by native_decide
theorem p14_tauIntCovers_ok : checkShardTauIntCovers Part14.bundlePayloads = true := by native_decide
theorem p15_tauIntCovers_ok : checkShardTauIntCovers Part15.bundlePayloads = true := by native_decide
theorem p16_tauIntCovers_ok : checkShardTauIntCovers Part16.bundlePayloads = true := by native_decide
theorem p17_tauIntCovers_ok : checkShardTauIntCovers Part17.bundlePayloads = true := by native_decide
theorem p18_tauIntCovers_ok : checkShardTauIntCovers Part18.bundlePayloads = true := by native_decide
theorem p19_tauIntCovers_ok : checkShardTauIntCovers Part19.bundlePayloads = true := by native_decide

/-- Unified `20/20` `checkBuildTauIntCovers` across all `360/360` slices
(`37/37` `a = 0` and `14/14` `a = 1` with `fHi ≥ 4, d ≥ 5, cap = true`). -/
theorem all_20_tauIntCovers_ok (i : Fin 20) :
    checkShardTauIntCovers (k4BunPayloads i) = true :=
  match i with
  | ⟨0, _⟩ => p00_tauIntCovers_ok | ⟨1, _⟩ => p01_tauIntCovers_ok
  | ⟨2, _⟩ => p02_tauIntCovers_ok | ⟨3, _⟩ => p03_tauIntCovers_ok
  | ⟨4, _⟩ => p04_tauIntCovers_ok | ⟨5, _⟩ => p05_tauIntCovers_ok
  | ⟨6, _⟩ => p06_tauIntCovers_ok | ⟨7, _⟩ => p07_tauIntCovers_ok
  | ⟨8, _⟩ => p08_tauIntCovers_ok | ⟨9, _⟩ => p09_tauIntCovers_ok
  | ⟨10, _⟩ => p10_tauIntCovers_ok | ⟨11, _⟩ => p11_tauIntCovers_ok
  | ⟨12, _⟩ => p12_tauIntCovers_ok | ⟨13, _⟩ => p13_tauIntCovers_ok
  | ⟨14, _⟩ => p14_tauIntCovers_ok | ⟨15, _⟩ => p15_tauIntCovers_ok
  | ⟨16, _⟩ => p16_tauIntCovers_ok | ⟨17, _⟩ => p17_tauIntCovers_ok
  | ⟨18, _⟩ => p18_tauIntCovers_ok | ⟨19, _⟩ => p19_tauIntCovers_ok
  | ⟨n + 20, h⟩ => absurd h (by omega)

theorem tauIntCovers_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkBuildTauIntCovers (sliceAutoParams bun (bun.slices.getD si default)) = true := by
  have hSh := all_20_tauIntCovers_ok pi
  unfold checkShardTauIntCovers at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-! ### 2C. All `67/67` `a = 1` parameter guards & `ddEdgesZeroPriceA1` -/

/-- Exact static parameter guard across all `67/67` `a = 1` slices in `Part00..19`. -/
@[inline] def checkA1SliceParamGuard (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.a != 1 then true
  else
    let b0 := sl.B + (if bun.kind == 103 then 1 else 0)
    bun.nTarget == 30 &&
    (bun.kind == 101 || bun.kind == 103) &&
    sl.e2 == 0 &&
    sl.maxC2 == 0 &&
    sl.allowS1 == 1 &&
    sl.exactS == 0 &&
    sl.useN3 == 0 &&
    sl.no00 == 0 &&
    sl.mTauMode == 0 &&
    sl.ooCutSep == 0 &&
    sl.factoredC6 == 0 &&
    sl.reg != 0 &&
    decide (4 ≤ sl.degCap) &&
    (!(decide (2 ≤ sl.d)) || decide (sl.degDMin ≤ sl.degCap)) &&
    (!(sl.d == 1) || sl.useIc == 0) &&
    decide (sl.gLpMax + 2 ≤ b0) &&
    (sl.gThrPrice == 0 || sl.gThrPrice == 4) &&
    sl.etp == sl.ees &&
    sl.exclCore.isEmpty

def checkA1BundleParamGuard (bun : K4RawBundle) : Bool :=
  allIdx bun.slices.size fun i =>
    checkA1SliceParamGuard bun (bun.slices.getD i default)

def checkA1ShardParamGuard (bunPayloads : Array Payload) : Bool :=
  allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun => checkA1BundleParamGuard bun
        | none => false
      | none => false
    | none => false

theorem p00_a1ParamGuard_ok : checkA1ShardParamGuard Part00.bundlePayloads = true := by native_decide
theorem p01_a1ParamGuard_ok : checkA1ShardParamGuard Part01.bundlePayloads = true := by native_decide
theorem p02_a1ParamGuard_ok : checkA1ShardParamGuard Part02.bundlePayloads = true := by native_decide
theorem p03_a1ParamGuard_ok : checkA1ShardParamGuard Part03.bundlePayloads = true := by native_decide
theorem p04_a1ParamGuard_ok : checkA1ShardParamGuard Part04.bundlePayloads = true := by native_decide
theorem p05_a1ParamGuard_ok : checkA1ShardParamGuard Part05.bundlePayloads = true := by native_decide
theorem p06_a1ParamGuard_ok : checkA1ShardParamGuard Part06.bundlePayloads = true := by native_decide
theorem p07_a1ParamGuard_ok : checkA1ShardParamGuard Part07.bundlePayloads = true := by native_decide
theorem p08_a1ParamGuard_ok : checkA1ShardParamGuard Part08.bundlePayloads = true := by native_decide
theorem p09_a1ParamGuard_ok : checkA1ShardParamGuard Part09.bundlePayloads = true := by native_decide
theorem p10_a1ParamGuard_ok : checkA1ShardParamGuard Part10.bundlePayloads = true := by native_decide
theorem p11_a1ParamGuard_ok : checkA1ShardParamGuard Part11.bundlePayloads = true := by native_decide
theorem p12_a1ParamGuard_ok : checkA1ShardParamGuard Part12.bundlePayloads = true := by native_decide
theorem p13_a1ParamGuard_ok : checkA1ShardParamGuard Part13.bundlePayloads = true := by native_decide
theorem p14_a1ParamGuard_ok : checkA1ShardParamGuard Part14.bundlePayloads = true := by native_decide
theorem p15_a1ParamGuard_ok : checkA1ShardParamGuard Part15.bundlePayloads = true := by native_decide
theorem p16_a1ParamGuard_ok : checkA1ShardParamGuard Part16.bundlePayloads = true := by native_decide
theorem p17_a1ParamGuard_ok : checkA1ShardParamGuard Part17.bundlePayloads = true := by native_decide
theorem p18_a1ParamGuard_ok : checkA1ShardParamGuard Part18.bundlePayloads = true := by native_decide
theorem p19_a1ParamGuard_ok : checkA1ShardParamGuard Part19.bundlePayloads = true := by native_decide

theorem all_20_a1ParamGuards_ok (i : Fin 20) :
    checkA1ShardParamGuard (k4BunPayloads i) = true :=
  match i with
  | ⟨0, _⟩ => p00_a1ParamGuard_ok | ⟨1, _⟩ => p01_a1ParamGuard_ok
  | ⟨2, _⟩ => p02_a1ParamGuard_ok | ⟨3, _⟩ => p03_a1ParamGuard_ok
  | ⟨4, _⟩ => p04_a1ParamGuard_ok | ⟨5, _⟩ => p05_a1ParamGuard_ok
  | ⟨6, _⟩ => p06_a1ParamGuard_ok | ⟨7, _⟩ => p07_a1ParamGuard_ok
  | ⟨8, _⟩ => p08_a1ParamGuard_ok | ⟨9, _⟩ => p09_a1ParamGuard_ok
  | ⟨10, _⟩ => p10_a1ParamGuard_ok | ⟨11, _⟩ => p11_a1ParamGuard_ok
  | ⟨12, _⟩ => p12_a1ParamGuard_ok | ⟨13, _⟩ => p13_a1ParamGuard_ok
  | ⟨14, _⟩ => p14_a1ParamGuard_ok | ⟨15, _⟩ => p15_a1ParamGuard_ok
  | ⟨16, _⟩ => p16_a1ParamGuard_ok | ⟨17, _⟩ => p17_a1ParamGuard_ok
  | ⟨18, _⟩ => p18_a1ParamGuard_ok | ⟨19, _⟩ => p19_a1ParamGuard_ok
  | ⟨n + 20, h⟩ => absurd h (by omega)

theorem a1SliceParamGuard_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkA1SliceParamGuard bun (bun.slices.getD si default) = true := by
  have hSh := all_20_a1ParamGuards_ok pi
  unfold checkA1ShardParamGuard at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  unfold checkA1BundleParamGuard at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-- Exact `ddEdgesZeroPriceA1` kernel computed directly from `(tauAll, dm)`. -/
def ddZeroFromTables (tauAll : Array VKey) (dm : DonorMaps) : Bool :=
  let n := tauAll.size
  (List.range n).all fun i =>
    (List.range (n - i)).all fun dj =>
      let t1 := tauAll.getD i default
      let t2 := tauAll.getD (i + dj) default
      if t1 == t2 then true
      else
        let lo := if cmpVKey t1 t2 == .gt then t2 else t1
        let hi := if cmpVKey t1 t2 == .gt then t1 else t2
        let ek := mkE2 tDD (.vtx lo) (.vtx hi)
        ((dm.lxMap.getOpt ek).getD 0 == 0) &&
        ((dm.leMap.getOpt ek).getD 0 == 0)

theorem ddZeroFromTables_eq_ddEdgesZeroPriceA1 (env : SliceEnv) :
    ddZeroFromTables env.tauAll env.dm = ddEdgesZeroPriceA1 env := rfl

/-- Guarded `ddEdgesZeroPriceA1` check across a bundle shard:
for every `a = 1` slice with `0 < sl.fHi`, checks `2 < sl.d` AND `ddZeroFromTables = true`. -/
def checkA1SliceDdZeroGuarded (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.a != 1 || sl.fHi == 0 then true
  else
    decide (2 < sl.d) &&
    match bun.donors[sl.pid]? with
    | none => false
    | some ds =>
      match buildDonorMaps ds with
      | none => false
      | some dm => ddZeroFromTables (tauAllOf (sliceAutoParams bun sl)) dm

def checkA1ShardDdZeroGuarded (bunPayloads : Array Payload) : Bool :=
  allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun =>
          allIdx bun.slices.size fun si =>
            checkA1SliceDdZeroGuarded bun (bun.slices.getD si default)
        | none => false
      | none => false
    | none => false

theorem p00_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part00.bundlePayloads = true := by native_decide
theorem p01_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part01.bundlePayloads = true := by native_decide
theorem p02_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part02.bundlePayloads = true := by native_decide
theorem p03_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part03.bundlePayloads = true := by native_decide
theorem p04_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part04.bundlePayloads = true := by native_decide
theorem p05_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part05.bundlePayloads = true := by native_decide
theorem p06_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part06.bundlePayloads = true := by native_decide
theorem p07_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part07.bundlePayloads = true := by native_decide
theorem p08_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part08.bundlePayloads = true := by native_decide
theorem p09_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part09.bundlePayloads = true := by native_decide
theorem p10_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part10.bundlePayloads = true := by native_decide
theorem p11_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part11.bundlePayloads = true := by native_decide
theorem p12_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part12.bundlePayloads = true := by native_decide
theorem p13_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part13.bundlePayloads = true := by native_decide
theorem p14_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part14.bundlePayloads = true := by native_decide
theorem p15_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part15.bundlePayloads = true := by native_decide
theorem p16_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part16.bundlePayloads = true := by native_decide
theorem p17_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part17.bundlePayloads = true := by native_decide
theorem p18_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part18.bundlePayloads = true := by native_decide
theorem p19_a1DdZeroGuarded_ok : checkA1ShardDdZeroGuarded Part19.bundlePayloads = true := by native_decide

/-- Unified `20/20` guarded `ddEdgesZeroPriceA1` verification:
`38/38` `fHi > 0, d > 2, a = 1` pass, `0` have `fHi > 0, d ≤ 2`, `29/29` have `fHi = 0`. -/
theorem all_20_a1DdZeroGuarded_ok (i : Fin 20) :
    checkA1ShardDdZeroGuarded (k4BunPayloads i) = true :=
  match i with
  | ⟨0, _⟩ => p00_a1DdZeroGuarded_ok | ⟨1, _⟩ => p01_a1DdZeroGuarded_ok
  | ⟨2, _⟩ => p02_a1DdZeroGuarded_ok | ⟨3, _⟩ => p03_a1DdZeroGuarded_ok
  | ⟨4, _⟩ => p04_a1DdZeroGuarded_ok | ⟨5, _⟩ => p05_a1DdZeroGuarded_ok
  | ⟨6, _⟩ => p06_a1DdZeroGuarded_ok | ⟨7, _⟩ => p07_a1DdZeroGuarded_ok
  | ⟨8, _⟩ => p08_a1DdZeroGuarded_ok | ⟨9, _⟩ => p09_a1DdZeroGuarded_ok
  | ⟨10, _⟩ => p10_a1DdZeroGuarded_ok | ⟨11, _⟩ => p11_a1DdZeroGuarded_ok
  | ⟨12, _⟩ => p12_a1DdZeroGuarded_ok | ⟨13, _⟩ => p13_a1DdZeroGuarded_ok
  | ⟨14, _⟩ => p14_a1DdZeroGuarded_ok | ⟨15, _⟩ => p15_a1DdZeroGuarded_ok
  | ⟨16, _⟩ => p16_a1DdZeroGuarded_ok | ⟨17, _⟩ => p17_a1DdZeroGuarded_ok
  | ⟨18, _⟩ => p18_a1DdZeroGuarded_ok | ⟨19, _⟩ => p19_a1DdZeroGuarded_ok
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- Extract `env.dm` identity directly from `initSliceEnv = some env`. -/
private theorem initSliceEnv_dm_eq {cache : K2VerifiedCache} {bun : K4RawBundle}
    {sl : K4RawSlice} {pot : K4PotSlice} {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    ∃ ds, bun.donors[sl.pid]? = some ds ∧ buildDonorMaps ds = some env.dm := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    have hprDm : ∃ ds, bun.donors[sl.pid]? = some ds ∧ buildDonorMaps ds = some pr.dm := by
      unfold initSlicePrep at hpr
      by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
      · simp [h1] at hpr
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hpr
        by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
        · simp [h2] at hpr
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpr
          cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
          | none => simp [hk] at hpr
          | some knd =>
            cases hd : bun.donors[sl.pid]? with
            | none => simp [hk, hd] at hpr
            | some ds =>
              cases hm : buildDonorMaps ds with
              | none => simp [hk, hd, hm] at hpr
              | some dm =>
                simp only [hk, hd, hm, Option.ite_none_left_eq_some, Option.some.injEq] at hpr
                rw [← hpr.2.2]
                exact ⟨ds, rfl, hm⟩
    have hEnvDm : env.dm = pr.dm := by
      cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
      | none => rw [htb] at hinit; cases hinit
      | some tb =>
        rw [htb] at hinit; dsimp only at hinit
        by_cases hsv :
            (((Array.foldl (fun acc s => acc.add (if (pr.c.a == 1) = true then s.sv else s.svStd))
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16)
              (if pr.isD1Prune = true then #[] else Array.filter (fun s => s.xb == 2) pr.sigs)).toSorted
              cmpVKey).size != pr.pot.nBlk) = true
        · simp only [hsv, ↓reduceIte] at hinit; cases hinit
        · simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hinit
          split at hinit
          · simp only [Option.some.injEq] at hinit
            rw [← hinit]
          · cases hinit
    rw [hEnvDm]
    exact hprDm

/-- **Direct kernel bridge**: for EVERY `a = 1` slice in `FlowDuality/Part00..19`,
whenever `0 < env.c.fHi` (which automatically forces `2 < env.c.d`!),
`ddEdgesZeroPriceA1 env = true` holds unconditionally with zero hypotheses. -/
theorem a1_ddEdgesZeroPrice_of_shard_guarded
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (ha1 : env.c.a = 1) (hfPos : 0 < env.c.fHi) :
    2 < env.c.d ∧ ddEdgesZeroPriceA1 env = true := by
  have hwf := initSliceEnv_wf hcache hinit
  have hExtra := initSliceEnv_extra_fields hinit
  obtain ⟨ds, hds, hdm⟩ := initSliceEnv_dm_eq hinit
  have hpEq := hwf.2.2.2.2.1
  have hdEq : env.c.d = (bun.slices.getD si default).d := hwf.2.2.2.2.2.2.2.2.1
  have haEq : env.c.a = (bun.slices.getD si default).a := hwf.2.2.2.2.2.2.2.2.2.2.1
  have hfEq : env.c.fHi = (bun.slices.getD si default).fHi := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSh := all_20_a1DdZeroGuarded_ok pi
  unfold checkA1ShardDdZeroGuarded at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  unfold checkA1SliceDdZeroGuarded at hSl
  have haSl : (bun.slices.getD si default).a = 1 := haEq.symm.trans ha1
  have hfSl : (bun.slices.getD si default).fHi ≠ 0 := by omega
  have hha : ((bun.slices.getD si default).a != 1) = false := by
    rw [haSl]; rfl
  have hhf : ((bun.slices.getD si default).fHi == 0) = false := beq_false_of_ne hfSl
  have hcond : ((bun.slices.getD si default).a != 1 || (bun.slices.getD si default).fHi == 0) = false := by
    rw [hha, hhf]; rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hds, hdm, Bool.and_eq_true,
    decide_eq_true_eq] at hSl
  refine ⟨by omega, ?_⟩
  rw [← ddZeroFromTables_eq_ddEdgesZeroPriceA1, hExtra.2.2.2.2.2.2.2.1, hpEq]
  exact hSl.2

/-- Exact `7` untouched `d = 2, fHi = 0, a = 1` slices where `ddEdgesZeroPriceA1` is `false`. -/
def a1DdZeroFailFdIndices : List Nat := [24, 44, 74, 102, 214, 216, 220]

theorem a1_ddZero_exact_7_fails_ok :
    a1DdZeroFailFdIndices.all (fun fd =>
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, _) =>
        bun.slices.size == 1 &&
        let sl := bun.slices.getD 0 default
        sl.a == 1 && sl.d == 2 && sl.fLo == 0 && sl.fHi == 0 &&
        match bun.donors[sl.pid]? with
        | some ds =>
          match buildDonorMaps ds with
          | some dm => !ddZeroFromTables (tauAllOf (sliceAutoParams bun sl)) dm
          | none => false
        | none => false
      | none => false) = true := by
  native_decide

/-! ## Section 3: `DomainBox` Cutoffs Across All `249` `.k4Slice` Items / `311` Boxes & `fd[15]` -/

/-- Check that `fd[15]` (`Part07[2][0]`) is the UNIQUE `reg = 0` slice across all `360`
slices in `FlowDuality/Part00..19`, and sits in `md[13]` with `regimeId = 0` (`bhOnly`). -/
def checkFd15UniqueReg0AndBhOnly : Bool :=
  let reg0Count := (List.range 20).foldl (init := 0) fun acc pi =>
    if h : pi < 20 then
      let bPays := k4BunPayloads ⟨pi, h⟩
      (List.range bPays.size).foldl (init := acc) fun acc2 bi =>
        match bPays[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
        | none => acc2
        | some bun =>
          (List.range bun.slices.size).foldl (init := acc2) fun acc3 si =>
            if (bun.slices.getD si default).reg == 0 then acc3 + 1 else acc3
    else acc
  reg0Count == 1 &&
  (match decodeFdBundlePair 15 with
   | some (pi, bi, _, _, bun, _) =>
     pi.val == 7 && bi == 2 && bun.slices.size == 1 &&
     (bun.slices.getD 0 default).reg == 0 &&
     (bun.slices.getD 0 default).gMax == 3
   | none => false) &&
  (match actualMultiDeepPartitionSpecs[13]? with
   | some ent =>
     ent.items.any fun it =>
       match it with
       | .k4Slice s => s.bundleIdx == 15 && s.sliceIdx == 0 && s.regimeId == 0
       | .multi _ => false
   | none => false)

theorem fd15_unique_reg0_and_bhOnly_ok : checkFd15UniqueReg0AndBhOnly = true := by
  native_decide

/-- Unconditional `reg_ok` discharge for `fd[15]` (or any slice placed in a `bhOnly` box):
`extractDomainPoint D ∈ box` with `box.regime = RegimeSet.bhOnly` yields
`∀ s ∈ ShellSites D, 1 ≤ fanDegree D s`. -/
theorem one_le_fanDegree_of_bhOnly_box (D : RadialStrictVoronoiCover 30 radius)
    {box : DomainBox} (hMem : extractDomainPoint D ∈ box)
    (hBh : box.regime = RegimeSet.bhOnly) :
    ∀ s ∈ ShellSites D, 1 ≤ fanDegree D s := by
  have hm := (DomainBox.mem_iff box _).mp hMem
  have hReg := hm.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hBh] at hReg
  have hZero : zeroFanCount D = 0 := by
    unfold extractDomainPoint extractFanRegime at hReg
    cases hz : decide (zeroFanCount D = 0) with
    | true => exact of_decide_eq_true hz
    | false =>
      have hne : zeroFanCount D ≠ 0 := of_decide_eq_false hz
      simp [hne, RegimeSet.bhOnly, RegimeSet.mem] at hReg
  have hEmpty : zeroFanSites D = ∅ := Finset.card_eq_zero.mp hZero
  intro s hs
  by_contra hlt
  have h0 : fanDegree D s = 0 := by omega
  have hmemZ : s ∈ zeroFanSites D := Finset.mem_filter.mpr ⟨hs, h0⟩
  rw [hEmpty] at hmemZ
  exact Finset.notMem_empty s hmemZ

/-- Box-level cutoff checker across all `249` `.k4Slice` items / `311` expanded boxes:
checks `bx.gCore.hi ≤ sl.gMax`, `hasTip → bx.gTip.hi ≤ min sl.gMax sl.s1gMax`, and
`sl.reg == 0 → bx.regime == RegimeSet.bhOnly`. -/
def checkMultiDeepK4SliceBoxCutoffs (spec : MultiDeepCellSpec) (s : K4SliceBoxSpec) : Bool :=
  match decodeFdBundlePair s.bundleIdx with
  | none => false
  | some (_, _, _, _, bun, _) =>
    let sl := bun.slices.getD s.sliceIdx default
    let hasTip : Bool := spec.c1Bucket != .zero
    let boxes := ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst
    !boxes.isEmpty &&
    boxes.all fun bx =>
      decide (bx.gCore.hi ≤ (sl.gMax : Int)) &&
      (!hasTip || decide (bx.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int))) &&
      (!(sl.reg == 0) || decide (bx.regime = RegimeSet.bhOnly))

def checkAllMultiDeepK4SliceBoxCutoffs : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s => checkMultiDeepK4SliceBoxCutoffs spec s

theorem all_249_k4Slices_311_boxCutoffs_ok : checkAllMultiDeepK4SliceBoxCutoffs = true := by
  native_decide

/-- Unpack the exact `gCore`, `gTip`, and `reg = 0 → bhOnly` bounds for any `.k4Slice`
box in `actualMultiDeepPartitionSpecs` directly from `all_249_k4Slices_311_boxCutoffs_ok`. -/
theorem k4Slice_boxCutoffs_of_mem
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.WitnessKernel.k4Flow) ∈ (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    {pi : Fin 20} {bi : Nat} {rawBun rawPot : Array Int}
    {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hDec : decodeFdBundlePair s.bundleIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    let sl := bun.slices.getD s.sliceIdx default
    box.gCore.hi ≤ (sl.gMax : Int) ∧
    (spec.c1Bucket ≠ .zero → box.gTip.hi ≤ (min sl.gMax sl.s1gMax : Int)) ∧
    (sl.reg = 0 → box.regime = RegimeSet.bhOnly) := by
  have hAll := List.all_eq_true.mp all_249_k4Slices_311_boxCutoffs_ok (spec, ent) hPair
  have hIt := List.all_eq_true.mp hAll (.k4Slice s) hItem
  dsimp only at hIt
  unfold checkMultiDeepK4SliceBoxCutoffs at hIt
  rw [hDec] at hIt
  simp only [Bool.and_eq_true, List.all_eq_true] at hIt
  have hIn : box ∈ ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst :=
    List.mem_map.mpr ⟨(box, .k4Flow), hBoxMem, rfl⟩
  have hB := hIt.2 box hIn
  simp only [Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_eq_false_iff_eq] at hB
  refine ⟨hB.1.1, fun hne => ?_, fun hr0 => ?_⟩
  · rcases hB.1.2 with hz | hle
    · exact (hne hz).elim
    · exact hle
  · rcases hB.2 with hnz | hbh
    · exact absurd (by rw [hr0]; rfl : ((bun.slices.getD s.sliceIdx default).reg == 0) = true) (by rw [hnz]; decide)
    · exact hbh

/-- General `core_g_le` discharge from `extractDomainPoint D ∈ box` and `box.gCore.hi ≤ gMax`. -/
theorem core_g_le_of_box
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (CD : K4CorridorDecomp D cert E)
    {box : DomainBox} {gMax : Nat}
    (hMem : extractDomainPoint D ∈ box)
    (hHi : box.gCore.hi ≤ (gMax : Int))
    (hCoreNotTip : ∀ j : Fin CD.R, CD.core j ∈ ShellSites D \ singlePocketSites D)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g = fanDegree D (CD.core j)) :
    ∀ j : Fin CD.R, (CD.core_sig j).g ≤ gMax := by
  have hm := (DomainBox.mem_iff box _).mp hMem
  have hSup : (maxCoreFanDegree D : Int) ≤ box.gCore.hi := by
    have h := hm.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro j
  rw [hCoreG j]
  have hLe : fanDegree D (CD.core j) ≤ maxCoreFanDegree D :=
    Finset.le_sup (f := fanDegree D) (hCoreNotTip j)
  omega

/-- General `singlePocket_g_le` discharge from `extractDomainPoint D ∈ box` and
`box.gTip.hi ≤ min gMax s1gMax`. -/
theorem singlePocket_g_le_of_box
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (CD : K4CorridorDecomp D cert E)
    {box : DomainBox} {gMax s1gMax : Nat}
    (hMem : extractDomainPoint D ∈ box)
    (hHi : box.gTip.hi ≤ (min gMax s1gMax : Int))
    (hTipMem : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          tip ∈ singlePocketSites D ∧ tipSig.g = fanDegree D tip
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min gMax s1gMax
      | _ => True := by
  have hm := (DomainBox.mem_iff box _).mp hMem
  have hSup : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have h := hm.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro j
  have ht := hTipMem j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
    rw [hst] at ht
    dsimp only
    rw [ht.2]
    have hLe : fanDegree D tip ≤ maxTipFanDegree D :=
      Finset.le_sup (f := fanDegree D) ht.1
    omega

/-- Explicit verification that all `5` `D2PeelK4Hooks` slices (`fd[149,150,181,201,174]`)
and all `4` `K3HigherDEar` slices (`fd[129,133,161,132]`) pass `checkA0SliceParamGuard`
and `checkBuildTauIntCovers` (zero exceptions). -/
theorem d2Peel_5_and_k3HigherDEar_4_guards_ok :
    [149, 150, 181, 201, 174, 129, 133, 161, 132].all (fun fd =>
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, _) =>
        bun.slices.size == 1 &&
        let sl := bun.slices.getD 0 default
        sl.a == 0 &&
        checkA0SliceParamGuard bun sl &&
        checkBuildTauIntCovers (sliceAutoParams bun sl)
      | none => false) = true := by
  native_decide

/-! ## Section 4: General `factoredC6 = 1` Cut-Word Checker for all `65/65` `a = 0` Slices -/

/-- All `List Bool` cut words of length `len` containing at most `cap` `true` entries.
Covers all `65/65` `factoredC6 = 1, a = 0` slices (`e2 = 0`, both the `42` `e1 ≤ 1` slices
and the `23` `e1 = 2` slices, where `len = gT + gM + 2 ≤ 6` gives `≤ 22` words). -/
def boundedBoolWords : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | n + 1, 0 => [List.replicate (n + 1) false]
  | n + 1, k + 1 =>
      (boundedBoolWords n (k + 1)).map (false :: ·) ++
      (boundedBoolWords n k).map (true :: ·)

theorem mem_boundedBoolWords_of_count_le :
    ∀ {len cap : Nat} (w : List Bool), w.length = len → w.count true ≤ cap →
      w ∈ boundedBoolWords len cap
  | 0, _, [], _, _ => by simp [boundedBoolWords]
  | 0, _, _ :: _, hlen, _ => by cases hlen
  | n + 1, 0, w, hlen, hcnt => by
      have hallF : ∀ b ∈ w, b = false := fun b hb => by
        cases b with
        | false => rfl
        | true =>
          have hpos : 0 < w.count true := List.count_pos_iff.mpr hb
          omega
      have hwEq : w = List.replicate (n + 1) false := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _
          simp [hallF _ (List.getElem_mem hi1)]
      simp [boundedBoolWords, hwEq]
  | n + 1, k + 1, false :: rest, hlen, hcnt => by
      simp only [boundedBoolWords, List.mem_append, List.mem_map]
      left
      refine ⟨rest, mem_boundedBoolWords_of_count_le rest (by simpa using hlen) ?_, rfl⟩
      rw [List.count_cons_of_ne (by decide : false ≠ true)] at hcnt
      exact hcnt
  | n + 1, k + 1, true :: rest, hlen, hcnt => by
      simp only [boundedBoolWords, List.mem_append, List.mem_map]
      right
      refine ⟨rest, mem_boundedBoolWords_of_count_le rest (by simpa using hlen) ?_, rfl⟩
      rw [List.count_cons_self] at hcnt
      omega

/-- Check `checkFc6WordCovered` over every `(s1, s2, orient, gT, gM) ∈ ear2DomainItems env`
and every valid ear-cut word in `boundedBoolWords (gT + gM + 2) env.c.e1`. -/
def checkFc6AllEarCutWords (env : SliceEnv) (entries : List Fc6PortEntry) : Bool :=
  (ear2DomainItems env).all fun (s1, s2, orient, gT, gM) =>
    (boundedBoolWords (gT + gM + 2) env.c.e1).all
      (DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkFc6WordCovered env entries s1 s2 orient gT gM)

private theorem finRotate_iterate_val_pc {n : Nat} (x : Fin n) :
    ∀ k : Nat, ((finRotate n)^[k] x).val = (x.val + k) % n := by
  intro k
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private theorem finRotate_iterate_inj_pc {n : Nat} (x : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n)
    (heq : (finRotate n)^[a] x = (finRotate n)^[b] x) : a = b := by
  have hv := congrArg Fin.val heq
  rw [finRotate_iterate_val_pc x a, finRotate_iterate_val_pc x b] at hv
  have hx := x.isLt
  by_cases hxa : x.val + a < n <;> by_cases hxb : x.val + b < n
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb] at hv; omega
  · have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hxa, hb'] at hv; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', Nat.mod_eq_of_lt hxb] at hv; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', hb'] at hv; omega

private theorem materializeFc6Certs_getD_halfNeg_pc (env : SliceEnv) (entries : List Fc6PortEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    ((materializeFc6Certs env entries).getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
  unfold materializeFc6Certs
  have hlt : idx < (entries.map fun ent =>
      materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi).toArray.size := by
    simp [hidx]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp [materializeFc6Cert]

/-- **Kernel soundness theorem for `checkFc6AllEarCutWords`** (generalizing
`TwoDeep.PeeledSlices.fc6_weights_ok_of_checkFc6AllSingleModeWords` to ALL `e1: Nat`, `e2 = 0`,
covering all `65/65` `factoredC6 = 1, a = 0` slices including the `23` `e1 = 2` slices!). -/
theorem fc6_weights_ok_of_checkFc6AllEarCutWords
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv} {pi1 : Array Int}
    {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (he2Z : env.c.e2 = 0) (haZ : env.c.a = 0)
    (hMaxC2 : env.c.maxC2 = true) (hFac : env.p.factoredC6 = 1)
    (hCheck : checkFc6AllEarCutWords env entries = true)
    (hDomMem : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) :
    ∀ _ : env.p.factoredC6 = 1, ∀ j : Fin CD.R,
      let cert := materializeK4SliceCert env pi1 entries
      match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
          let s1 := DPState.ofShellSig (CD.core_sig j)
          let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = pairIdxOf env.c.pairs (cutPairToPair pL) ∧
            ent.pRi = pairIdxOf env.c.pairs (cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      | _ => True := by
  intro _ j
  let cert := materializeK4SliceCert env pi1 entries
  have hcertE1 : cert.e1 = env.c.e1 := rfl
  have hcertE2 : cert.e2 = env.c.e2 := rfl
  have hcertA : cert.a = env.c.a := rfl
  have hNoQuad : ∀ i : Fin cert.B0, isQuadBlock (E.blocks i) = false := by
    intro i
    cases hq : isQuadBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hpos : 0 < (Finset.univ.filter fun b : Fin cert.B0 => isQuadBlock (E.blocks b) = true).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hq⟩⟩
      have hqCnt : (Finset.univ.filter fun b : Fin cert.B0 => isQuadBlock (E.blocks b) = true).card = 0 :=
        CD.quad2_blocks_count.trans (hcertE2.trans he2Z)
      rw [hqCnt] at hpos; exact absurd hpos (by decide)
  have hNoLeaf : ∀ i : Fin cert.B0, isLeafBlock (E.blocks i) = false := by
    intro i
    cases hl : isLeafBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hpos : 0 < (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hl⟩⟩
      have hlCnt : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
        CD.leaf_blocks_count.trans (hcertA.trans haZ)
      rw [hlCnt] at hpos; exact absurd hpos (by decide)
  have hCutEqEar : ∀ i : Fin cert.B0, E.cutBit i = isSingleEarBlock (E.blocks i) := by
    intro i
    have hq := hNoQuad i; have hl := hNoLeaf i
    unfold K4ExcisedComplex.cutBit
    cases hb : E.blocks i <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.isCut, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  have hKindEq : ∀ i : Fin cert.B0, blockCutKind (E.blocks i) ≠ .ord ↔ E.cutBit i = true := by
    intro i
    have hq := hNoQuad i; have hl := hNoLeaf i
    rw [hCutEqEar i]
    cases hb : E.blocks i <;> simp [blockCutKind, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  have hKindToNat : ∀ i : Fin cert.B0,
      (blockCutKind (E.blocks i)).toNat = if E.cutBit i then 1 else 0 := by
    intro i
    have hq := hNoQuad i; have hl := hNoLeaf i
    rw [hCutEqEar i]
    cases hb : E.blocks i <;> simp [blockCutKind, K4CutKind.toNat, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  cases hst : CD.step j with
  | directSSO _ => simp
  | singlePocket _ _ _ _ _ _ _ _ => simp
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    have hDom := hDomMem j
    rw [hst] at hDom
    obtain ⟨hInDom, hgLeB0⟩ := hDom
    have hFanLen : fanB.length = gT + gM := by
      have hl := CD.step_len_ok j; rw [hst] at hl; exact hl
    have hB0Pos : 0 < cert.B0 := by
      change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega
    have hFlatLen :
        ((List.finRange CD.R).flatMap fun j' => CD.coreFanBnds j' ++ (CD.step j').fanBnds).length =
        cert.B0 := by
      have h := congrArg List.length CD.bnds_cyclic
      simpa only [List.length_map, List.length_finRange] using h
    have hTotLen :
        ((List.finRange CD.R).map fun k =>
          (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum = cert.B0 := by
      calc ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum
          = ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k ++ (CD.step k).fanBnds).length).sum := by
            congr 1; apply List.map_congr_left; intro k _; rw [List.length_append]
        _ = ((List.finRange CD.R).flatMap fun k =>
              CD.coreFanBnds k ++ (CD.step k).fanBnds).length := List.length_flatMap.symm
        _ = cert.B0 := hFlatLen
    have hFlatAt : ∀ (j' : Fin CD.R) (t : Nat) (ht : t < (CD.step j').fanBnds.length),
        ((CD.step j').fanBnds[t]'ht) =
          (finRotate cert.B0)^[CD.coreBndOffset j' + (CD.coreFanBnds j').length + t] CD.bnds_start := by
      intro j' t ht
      have htk : (List.finRange CD.R).take (j'.val + 1) =
          (List.finRange CD.R).take j'.val ++ [j'] := by
        rw [List.take_succ_eq_append_getElem (by simp [j'.isLt])]
        simp [List.getElem_finRange]
      have hOff : CD.coreBndOffset j' + (CD.coreFanBnds j').length + t < cert.B0 := by
        have hsum :
            (((List.finRange CD.R).take j'.val).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum +
            ((CD.coreFanBnds j').length + ((CD.step j').fanBnds).length) ≤
            ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum := by
          conv_rhs => rw [← List.take_append_drop (j'.val + 1) (List.finRange CD.R), htk]
          rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
          simp
        unfold K4CorridorDecomp.coreBndOffset
        omega
      have hLhs :
          (((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).getD
            (CD.coreBndOffset j' + (CD.coreFanBnds j').length + t) ⟨0, hB0Pos⟩) =
          (CD.step j').fanBnds[t]'ht := by
        have hdecomp : (List.finRange CD.R) =
            (List.finRange CD.R).take j'.val ++ [j'] ++ (List.finRange CD.R).drop (j'.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (j'.val + 1) (List.finRange CD.R), htk]
        have hprefLen :
            (((List.finRange CD.R).take j'.val).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).length =
            CD.coreBndOffset j' := by
          unfold K4CorridorDecomp.coreBndOffset
          rw [List.length_flatMap]
          congr 1; apply List.map_congr_left; intro k _; rw [List.length_append]
        set pref := ((List.finRange CD.R).take j'.val).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds
        set suff := ((List.finRange CD.R).drop (j'.val + 1)).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds
        have hFlatEq : ((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds) =
            pref ++ (CD.coreFanBnds j' ++ (CD.step j').fanBnds) ++ suff := by
          conv_lhs => rw [hdecomp, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
        rw [hFlatEq, List.getD_eq_getElem _ _ (by
          rw [List.length_append, List.length_append, hprefLen, List.length_append]; omega)]
        rw [List.getElem_append_left (by rw [List.length_append, hprefLen, List.length_append]; omega)]
        rw [List.getElem_append_right (by rw [hprefLen]; omega)]
        have hidx1 : CD.coreBndOffset j' + (CD.coreFanBnds j').length + t - pref.length =
            (CD.coreFanBnds j').length + t := by rw [hprefLen]; omega
        simp only [hidx1]
        rw [List.getElem_append_right (by omega)]
        simp
      have hRhs :
          (((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).getD
            (CD.coreBndOffset j' + (CD.coreFanBnds j').length + t) ⟨0, hB0Pos⟩) =
          (finRotate cert.B0)^[CD.coreBndOffset j' + (CD.coreFanBnds j').length + t] CD.bnds_start := by
        rw [CD.bnds_cyclic, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_finRange]; exact hOff)]
        simp only [List.getElem_map, List.getElem_finRange]
        rfl
      exact hLhs.symm.trans hRhs
    have hFanB_eq : ∀ (t : Nat) (ht : t < gT + gM),
        fanB[t]'(hFanLen.symm ▸ ht) = (finRotate cert.B0)^[t] (CD.stepStartPos j) := by
      intro t ht
      have hstB : (CD.step j).fanBnds = fanB := by rw [hst]; rfl
      have h := hFlatAt j t (by rw [hstB]; exact hFanLen.symm ▸ ht)
      simp only [hstB] at h
      rw [h]
      unfold K4CorridorDecomp.stepStartPos
      rw [← Function.iterate_add_apply, Nat.add_comm t]
    have hEndEq : (finRotate cert.B0)^[gT + gM] (CD.stepStartPos j) =
        CD.coreStartPos (finRotate CD.R j) := by
      unfold K4CorridorDecomp.stepStartPos K4CorridorDecomp.coreStartPos
      rw [← Function.iterate_add_apply,
        show gT + gM + (CD.coreBndOffset j + (CD.coreFanBnds j).length) =
          CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) by
          have hstB : (CD.step j).fanBnds = fanB := by rw [hst]; rfl
          rw [hstB, hFanLen]; omega]
      by_cases hlast : j.val + 1 < CD.R
      · have hrotVal : (finRotate CD.R j).val = j.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt hlast]
        have hOffNext : CD.coreBndOffset (finRotate CD.R j) =
            CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) := by
          unfold K4CorridorDecomp.coreBndOffset
          rw [hrotVal, List.take_succ_eq_append_getElem (by simp [j.isLt])]
          simp [List.getElem_finRange]
        rw [hOffNext]
      · have hlastEq : j.val + 1 = CD.R := by have := j.isLt; omega
        have hrot0 : (finRotate CD.R j).val = 0 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hlastEq,
            Nat.mod_self]
        have hOff0 : CD.coreBndOffset (finRotate CD.R j) = 0 := by
          unfold K4CorridorDecomp.coreBndOffset; rw [hrot0]; simp
        have hSumTot : CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) =
            cert.B0 := by
          have htk : (List.finRange CD.R).take (j.val + 1) = List.finRange CD.R :=
            List.take_of_length_le (by simp [hlastEq])
          have htk2 : (List.finRange CD.R).take (j.val + 1) =
              (List.finRange CD.R).take j.val ++ [j] := by
            rw [List.take_succ_eq_append_getElem (by simp [j.isLt])]
            simp [List.getElem_finRange]
          rw [htk2] at htk
          unfold K4CorridorDecomp.coreBndOffset
          calc (((List.finRange CD.R).take j.val).map fun k =>
                  (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum +
                ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length)
              = (((List.finRange CD.R).take j.val ++ [j]).map fun k =>
                  (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum := by
                rw [List.map_append, List.sum_append]; simp
            _ = cert.B0 := by rw [htk]; exact hTotLen
        rw [hOff0, hSumTot]
        apply Fin.ext
        rw [finRotate_iterate_val_pc CD.bnds_start cert.B0, Nat.add_mod_right,
          Nat.mod_eq_of_lt CD.bnds_start.isLt]
        simp
    let basePos : Fin cert.B0 := (finRotate cert.B0).symm (CD.stepStartPos j)
    let posOf : Nat → Fin cert.B0 := fun r => (finRotate cert.B0)^[r] basePos
    have hpos_succ : ∀ r : Nat, posOf (r + 1) = (finRotate cert.B0)^[r] (CD.stepStartPos j) := by
      intro r
      dsimp only [posOf, basePos]
      rw [Function.iterate_succ_apply, (finRotate cert.B0).apply_symm_apply]
    let w : List Bool := (List.range (gT + gM + 2)).map fun r => E.cutBit (posOf r)
    have hwLen : w.length = gT + gM + 2 := by simp [w]
    have hwCount : w.count true ≤ env.c.e1 := by
      have hposInj : Function.Injective (fun r : Fin (gT + gM + 2) => posOf r.val) := fun a b hab =>
        Fin.ext (finRotate_iterate_inj_pc basePos
          (by have := a.isLt; change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega)
          (by have := b.isLt; change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega) hab)
      let T : Finset (Fin (gT + gM + 2)) := Finset.univ.filter fun r => E.cutBit (posOf r.val) = true
      have hcntEq : w.count true = T.card := by
        have haux : w.count true = ((List.finRange (gT + gM + 2)).filter fun r => E.cutBit (posOf r.val)).length := by
          have hwEq : w = (List.finRange (gT + gM + 2)).map fun r => E.cutBit (posOf r.val) := by
            apply List.ext_getElem <;> simp [w]
          rw [hwEq, List.count_eq_length_filter, List.filter_map, List.length_map]
          congr 1
        rw [haux]
        have hnd : ((List.finRange (gT + gM + 2)).filter fun r => E.cutBit (posOf r.val)).Nodup :=
          (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext r; simp [T]
      have hsub : T.image (fun r => posOf r.val) ⊆
          Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true := by
        intro i hi
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hCutEqEar]; exact (Finset.mem_filter.mp hr).2⟩
      rw [hcntEq, ← Finset.card_image_of_injective T hposInj]
      exact (Finset.card_le_card hsub).trans (le_of_eq (CD.ear1_blocks_count.trans hcertE1))
    have hwMem : w ∈ boundedBoolWords (gT + gM + 2) env.c.e1 :=
      mem_boundedBoolWords_of_count_le w hwLen hwCount
    have hCov := List.all_eq_true.mp (List.all_eq_true.mp hCheck _ hInDom) w hwMem
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices.checkFc6WordCovered at hCov
    dsimp only at hCov
    obtain ⟨ent, hEntMem, hEntOk⟩ := List.any_eq_true.mp hCov
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hEntOk
    obtain ⟨⟨hs1, hs2, hor, hgT', hgM', hpLi, hpRi⟩, hWts⟩ := hEntOk
    obtain ⟨idx, hidx, hEntAt⟩ := List.mem_iff_getElem.mp hEntMem
    have hwAt : ∀ r (_hr : r < gT + gM + 2), w.getD r false = E.cutBit (posOf r) := fun r hr => by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
        Option.map_some, Option.getD_some]
    have hPL_eq : (w.getD 0 false, w.getD 1 false) = cutPairAt E (CD.stepStartPos j) := by
      unfold cutPairAt
      have h0 : w.getD 0 false = E.cutBit basePos := by
        rw [hwAt 0 (by omega)]; rfl
      have h1 : w.getD 1 false = E.cutBit (CD.stepStartPos j) := by
        rw [hwAt 1 (by omega), show (1 : Nat) = 0 + 1 from rfl, hpos_succ]; rfl
      rw [h0, h1]
    have hPR_eq : (w.getD (gT + gM) false, w.getD (gT + gM + 1) false) =
        cutPairAt E (CD.coreStartPos (finRotate CD.R j)) := by
      unfold cutPairAt
      have h0 : w.getD (gT + gM) false =
          E.cutBit ((finRotate cert.B0).symm (CD.coreStartPos (finRotate CD.R j))) := by
        rw [hwAt (gT + gM) (by omega)]
        congr 1
        dsimp only [posOf, basePos]
        apply (finRotate cert.B0).injective
        rw [(finRotate cert.B0).apply_symm_apply, ← hEndEq]
        calc (finRotate cert.B0) ((finRotate cert.B0)^[gT + gM] ((finRotate cert.B0).symm (CD.stepStartPos j)))
            = (finRotate cert.B0)^[(gT + gM) + 1] ((finRotate cert.B0).symm (CD.stepStartPos j)) := by
              rw [Function.iterate_succ_apply']
          _ = (finRotate cert.B0)^[gT + gM] (CD.stepStartPos j) := by
              rw [Function.iterate_succ_apply, (finRotate cert.B0).apply_symm_apply]
      have h1 : w.getD (gT + gM + 1) false = E.cutBit (CD.coreStartPos (finRotate CD.R j)) := by
        rw [hwAt (gT + gM + 1) (by omega), hpos_succ, hEndEq]
      rw [h0, h1]
    refine ⟨idx, hidx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hEntAt] using hs1
    · simpa [hEntAt] using hs2
    · simpa [hEntAt] using hor
    · simpa [hEntAt] using hgT'
    · simpa [hEntAt] using hgM'
    · rw [hEntAt, hpLi, hPL_eq]
    · rw [hEntAt, hpRi, hPR_eq]
    · intro t ht
      have hfcHalf : (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
        change ((if env.c.maxC2 && env.p.factoredC6 == 1 then materializeFc6Certs env entries else #[]).getD idx
          ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg
        simp only [hMaxC2, hFac, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact materializeFc6Certs_getD_halfNeg_pc env entries hidx
      rw [hfcHalf, hEntAt]
      have hwMid : w.getD (t + 1) false = E.cutBit (fanB[t]'(hFanLen.symm ▸ ht)) := by
        rw [hwAt (t + 1) (by omega), hpos_succ, ← hFanB_eq t ht]
      have hwPrev : w.getD t false =
          if t == 0 then (cutPairAt E (CD.stepStartPos j)).1
          else (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false := by
        by_cases ht0 : t = 0
        · subst ht0
          simp only [beq_self_eq_true, ↓reduceIte, cutPairAt]
          exact hwAt 0 (by omega)
        · have htm : t - 1 < fanB.length := by rw [hFanLen]; omega
          have hStep : w.getD t false = E.cutBit (posOf ((t - 1) + 1)) := by
            rw [hwAt t (by omega), show (t - 1) + 1 = t by omega]
          rw [hStep, hpos_succ, ← hFanB_eq (t - 1) (by omega)]
          simp only [beq_iff_eq, ht0, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem htm, Option.map_some, Option.getD_some]
          exact Bool.eq_iff_iff.mpr ((hKindEq _).symm.trans decide_eq_true_iff.symm)
      have hwNext : w.getD (t + 2) false =
          if t + 1 < gT + gM
          then (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false
          else (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 := by
        by_cases htl : t + 1 < gT + gM
        · have htp : t + 1 < fanB.length := by rw [hFanLen]; exact htl
          have hStep : w.getD (t + 2) false = E.cutBit (posOf ((t + 1) + 1)) :=
            hwAt (t + 2) (by omega)
          rw [hStep, hpos_succ, ← hFanB_eq (t + 1) htl]
          simp only [htl, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem htp, Option.map_some, Option.getD_some]
          exact Bool.eq_iff_iff.mpr ((hKindEq _).symm.trans decide_eq_true_iff.symm)
        · have htEq : t + 1 = gT + gM := by omega
          have hStep : w.getD (t + 2) false = E.cutBit (posOf ((gT + gM) + 1)) := by
            rw [hwAt (t + 2) (by omega)]; exact congrArg (fun k => E.cutBit (posOf k)) (by omega)
          rw [hStep, hpos_succ, hEndEq]
          simp only [htl, ↓reduceIte, cutPairAt]
      have hkdEq : ((fanB.map fun i => blockCutKind (E.blocks i)).getD t .ord).toNat =
          if w.getD (t + 1) false then 1 else 0 := by
        have htB : t < fanB.length := by rw [hFanLen]; exact ht
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem htB,
          Option.map_some, Option.getD_some, hwMid]
        exact hKindToNat _
      have hbpEq : (if w.getD t false = true then 1 else 0) =
          (if t == 0 then (if (cutPairAt E (CD.stepStartPos j)).1 then 1 else 0)
           else (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false then 1 else 0)) := by
        rw [hwPrev]; by_cases ht0 : t = 0 <;> simp [ht0]
      have hbnEq : (if w.getD (t + 2) false = true then 1 else 0) =
          (if t + 1 < gT + gM then (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false then 1 else 0)
           else (if (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 then 1 else 0)) := by
        rw [hwNext]; by_cases htl : t + 1 < gT + gM <;> simp [htl]
      have hw0 := hWts t ht
      rw [← hkdEq, hbpEq, hbnEq] at hw0
      exact hw0

end DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
