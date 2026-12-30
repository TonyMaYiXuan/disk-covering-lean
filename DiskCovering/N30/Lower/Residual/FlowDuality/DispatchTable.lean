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
public import DiskCovering.N30.Lower.Certificates.RingCover.Part01
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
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
public meta import DiskCovering.N30.Lower.Certificates.RingCover.Part01
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
public meta import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
meta import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
meta import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring

@[expose] public section

/-!
Complete concrete `K4` dispatch layer for `N = 30` lower-bound assembly
(`obligation, #7, #15, #16`, plus `hK4Side` of `obligation`):

1. **`K4AllShardGuards` & Concrete `20/20` Shard Guards (`Part00..19` + `RingCover.Part01`)**:
   - Proves `witnessGuards`, `fanSpanGuard`, `no00Guard` (`checkK4ShardPayloadsAllGuards`),
     and `Bridges.NativeFlowDuality.checkShardNativeGuardsPayloads` across all `20/20` shards
     (`221` bundles, `360` slices: `293` `a = 0`, `67` `a = 1`).
   - Packages `Part00..19.checked` + `nativeGuards` into `Bridges.NativeFlowDuality.FlowShardVerified`
     and exports `k4_flow_shard_sound_all` via `Bridges.NativeFlowDuality.extract_flow_bundle_sound`.
   - Extracts `RingCover.Part01` `sub29_*` checks (`sub29_b17_e1_deg_cap_data`,
     `sub29_b16_no00_data`, `sub29_b17_d1_e1_openchain_data`) via `ShardExtract`.
   - Confirms all `4` `k4s` 3-payload bundles (`fd[8, 15, 155, 156]`) live in their
     paired `(bundle, pot)` slots (`Part14[0]`, `Part07[2]`, `Part14[14]`, `Part06[18]`).
2. **Canonical `221`-Bundle Index Table (`fdLoc`) & Concrete Corpus Checks**:
   - `all_249_k4Slices_311_boxes_verified` (`native_decide`): verifies EVERY `.k4Slice` item
     (`249/249`) and EVERY expanded `DomainBox` (`311/311`) across all `165` `k4Flow`
     multi-deep cells (`143` pure + `22` multi-kernel) passes decode, bounds,
     `checkRawSliceMatchesBox`, and `checkRawSliceC2PriceBoxGuard`.
   - `all_143_pure_k4_cells_boxUnion_ok` & `all_22_multi_k4_cells_boxUnion_ok`
     (`decide +kernel`): verify `checkBoxUnionCovers` on every `k4Flow` cell.
   - `all_23_corePeel_matches_shards_ok` (`native_decide`) & `all_23_corePeel_disjoint_ok`
     (`ActivePartitionTable.all23_corePeel_disjoint_ok`).
   - Concrete summary bundle verification for `m29Outerplanar` (`13` bundles, `21` slices,
     all `a = 0`), `m29B16K8D5W4` (`fd[172]`, `a = 0`), `d1NoncleanB1719All54` (`6` bundles,
     `58` slices: `27` `a = 0` + `31` `a = 1`), and `hK4Side` (`fd[156]`, `10` slices, all `a = 0`).
3. **Complete Parameterized Dispatch Theorems**:
   - `refuteK4Summary` (exact `KernelDispatch.refuteK4Summary` signature).
   - `hK4Side_of_k4` (exact `hK4Side` hypothesis for `OneDeep.OnlineVerifier.d1_clean_online_k2_closed`).
   - `refuteK4SubBox` (exact `KernelDispatch.refuteK4SubBox` signature), unpacking `hBox` &
     `hC2Box` directly from `all_249_k4Slices_311_boxes_verified` and discharging `m = 30`
     `hMultiDeep` & `hNonAdjD2` unconditionally via `Frontend.GeometricBounds` & `TwoDeep.OracleAlignment`.

**Honest open hypotheses** (see `K4DispatchHooks`):
- `hK2: VoronoiK2FastSound` (upstream `Oracles.FastBoundarySoundness` export, obligation).
- `hShardOnlineOk` (`checkK4OnlineShardPayloads (nkK2Evaluator hK2)` bridge matching `PartXX.checked`).
- Per-slice `a = 0` parameter bounds `K4SliceParamBoundsA0` & `hIcDddOpt` (for `k4_slice_payload_final_closed_a0`).
- `hK4A1SliceClosed` (`a = 1` excision glue for the `49` `a = 1` `.k4Slice` items and `31` `a = 1`
  slices in `d1NoncleanB1719All54`, blocked upstream on `singlePocketCount D - cert.a` patch in
  `FlowDuality.CorridorExtraction` / `FlowDuality.WitnessConstruction` plus `DddSignCompatA1` (`38/67` `fHi > 0`) and
  `a1_singleMode_ok` (`16/67` `e1 + e2 = 1`)).
- `hPeelRefuted` (the `23` `CorePeel` `v5Excl` records whose peeled sub-cases route to `K3`/`D2`).
- `hM29NoP3`, `hM29NonAdjD2`, & `hMultiDeepM29` (`D.m = 29` only; `D.m = 30` is discharged unconditionally here).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open DiskCovering.N30.Lower.Certificates.RingCover
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree singleEarCount doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces MatchesK4Family)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec (K4PocketAndFanGuards)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   initSliceEnv decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineBundlePayload checkK4OnlineShardPayloads
   checkK4OnlineSliceEnv materializeK4SliceCert decodeExclCoreTuples)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkK4ShardPayloadsWitnessGuards
   K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   K4SliceParamBoundsA0 checkK4ShardPayloadsFanSpanGuard)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4ShardPayloadsNo00Guard checkK4ShardPayloadsAllGuards
   onlineDddFKeyOf k4_slice_payload_final_closed_a0
   k4_core_peel_payload_final_closed_a0)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
  (VoronoiK2FastSound nkK2Evaluator FlowShardVerified
   checkShardNativeGuardsPayloads extract_flow_bundle_sound)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (m29_polish_unconditional_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (m30_multiDeep_deepGraphConnected_of_cover)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (NonAdjacentTwoDeep)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
  (nonAdjacentTwoDeep_excluded_of_cover)

/-! ## Section 1: Concrete Shard Arrays & `20/20` `FlowDuality` + `RingCover.Part01` Guards -/

/-- Bundle payload array for `FlowDuality` shard `i: Fin 20`. -/
def k4BunPayloads : Fin 20 → Array Payload
  | ⟨0, _⟩ => Part00.bundlePayloads
  | ⟨1, _⟩ => Part01.bundlePayloads
  | ⟨2, _⟩ => Part02.bundlePayloads
  | ⟨3, _⟩ => Part03.bundlePayloads
  | ⟨4, _⟩ => Part04.bundlePayloads
  | ⟨5, _⟩ => Part05.bundlePayloads
  | ⟨6, _⟩ => Part06.bundlePayloads
  | ⟨7, _⟩ => Part07.bundlePayloads
  | ⟨8, _⟩ => Part08.bundlePayloads
  | ⟨9, _⟩ => Part09.bundlePayloads
  | ⟨10, _⟩ => Part10.bundlePayloads
  | ⟨11, _⟩ => Part11.bundlePayloads
  | ⟨12, _⟩ => Part12.bundlePayloads
  | ⟨13, _⟩ => Part13.bundlePayloads
  | ⟨14, _⟩ => Part14.bundlePayloads
  | ⟨15, _⟩ => Part15.bundlePayloads
  | ⟨16, _⟩ => Part16.bundlePayloads
  | ⟨17, _⟩ => Part17.bundlePayloads
  | ⟨18, _⟩ => Part18.bundlePayloads
  | ⟨19, _⟩ => Part19.bundlePayloads
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- Potential payload array for `FlowDuality` shard `i: Fin 20`. -/
def k4PotPayloads : Fin 20 → Array Payload
  | ⟨0, _⟩ => Part00.potPayloads
  | ⟨1, _⟩ => Part01.potPayloads
  | ⟨2, _⟩ => Part02.potPayloads
  | ⟨3, _⟩ => Part03.potPayloads
  | ⟨4, _⟩ => Part04.potPayloads
  | ⟨5, _⟩ => Part05.potPayloads
  | ⟨6, _⟩ => Part06.potPayloads
  | ⟨7, _⟩ => Part07.potPayloads
  | ⟨8, _⟩ => Part08.potPayloads
  | ⟨9, _⟩ => Part09.potPayloads
  | ⟨10, _⟩ => Part10.potPayloads
  | ⟨11, _⟩ => Part11.potPayloads
  | ⟨12, _⟩ => Part12.potPayloads
  | ⟨13, _⟩ => Part13.potPayloads
  | ⟨14, _⟩ => Part14.potPayloads
  | ⟨15, _⟩ => Part15.potPayloads
  | ⟨16, _⟩ => Part16.potPayloads
  | ⟨17, _⟩ => Part17.potPayloads
  | ⟨18, _⟩ => Part18.potPayloads
  | ⟨19, _⟩ => Part19.potPayloads
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- Hint payload for `FlowDuality` shard `i: Fin 20`. -/
def k4HintPayload : Fin 20 → Payload
  | ⟨0, _⟩ => Part00.k2_hints_part00
  | ⟨1, _⟩ => Part01.k2_hints_part01
  | ⟨2, _⟩ => Part02.k2_hints_part02
  | ⟨3, _⟩ => Part03.k2_hints_part03
  | ⟨4, _⟩ => Part04.k2_hints_part04
  | ⟨5, _⟩ => Part05.k2_hints_part05
  | ⟨6, _⟩ => Part06.k2_hints_part06
  | ⟨7, _⟩ => Part07.k2_hints_part07
  | ⟨8, _⟩ => Part08.k2_hints_part08
  | ⟨9, _⟩ => Part09.k2_hints_part09
  | ⟨10, _⟩ => Part10.k2_hints_part10
  | ⟨11, _⟩ => Part11.k2_hints_part11
  | ⟨12, _⟩ => Part12.k2_hints_part12
  | ⟨13, _⟩ => Part13.k2_hints_part13
  | ⟨14, _⟩ => Part14.k2_hints_part14
  | ⟨15, _⟩ => Part15.k2_hints_part15
  | ⟨16, _⟩ => Part16.k2_hints_part16
  | ⟨17, _⟩ => Part17.k2_hints_part17
  | ⟨18, _⟩ => Part18.k2_hints_part18
  | ⟨19, _⟩ => Part19.k2_hints_part19
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-! ### 1A. Witness Guards (`20/20` `native_decide`) -/

theorem flowDuality_part00_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part00.bundlePayloads = true := by native_decide
theorem flowDuality_part01_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part01.bundlePayloads = true := by native_decide
theorem flowDuality_part02_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part02.bundlePayloads = true := by native_decide
theorem flowDuality_part03_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part03.bundlePayloads = true := by native_decide
theorem flowDuality_part04_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part04.bundlePayloads = true := by native_decide
theorem flowDuality_part05_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part05.bundlePayloads = true := by native_decide
theorem flowDuality_part06_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part06.bundlePayloads = true := by native_decide
theorem flowDuality_part07_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part07.bundlePayloads = true := by native_decide
theorem flowDuality_part08_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part08.bundlePayloads = true := by native_decide
theorem flowDuality_part09_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part09.bundlePayloads = true := by native_decide
theorem flowDuality_part10_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part10.bundlePayloads = true := by native_decide
theorem flowDuality_part11_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part11.bundlePayloads = true := by native_decide
theorem flowDuality_part12_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part12.bundlePayloads = true := by native_decide
theorem flowDuality_part13_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part13.bundlePayloads = true := by native_decide
theorem flowDuality_part14_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part14.bundlePayloads = true := by native_decide
theorem flowDuality_part15_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part15.bundlePayloads = true := by native_decide
theorem flowDuality_part16_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part16.bundlePayloads = true := by native_decide
theorem flowDuality_part17_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part17.bundlePayloads = true := by native_decide
theorem flowDuality_part18_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part18.bundlePayloads = true := by native_decide
theorem flowDuality_part19_witnessGuards_ok :
    checkK4ShardPayloadsWitnessGuards Part19.bundlePayloads = true := by native_decide

/-! ### 1B. Fan-Span Guards (`20/20` `native_decide`) -/

theorem flowDuality_part00_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part00.bundlePayloads = true := by native_decide
theorem flowDuality_part01_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part01.bundlePayloads = true := by native_decide
theorem flowDuality_part02_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part02.bundlePayloads = true := by native_decide
theorem flowDuality_part03_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part03.bundlePayloads = true := by native_decide
theorem flowDuality_part04_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part04.bundlePayloads = true := by native_decide
theorem flowDuality_part05_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part05.bundlePayloads = true := by native_decide
theorem flowDuality_part06_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part06.bundlePayloads = true := by native_decide
theorem flowDuality_part07_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part07.bundlePayloads = true := by native_decide
theorem flowDuality_part08_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part08.bundlePayloads = true := by native_decide
theorem flowDuality_part09_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part09.bundlePayloads = true := by native_decide
theorem flowDuality_part10_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part10.bundlePayloads = true := by native_decide
theorem flowDuality_part11_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part11.bundlePayloads = true := by native_decide
theorem flowDuality_part12_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part12.bundlePayloads = true := by native_decide
theorem flowDuality_part13_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part13.bundlePayloads = true := by native_decide
theorem flowDuality_part14_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part14.bundlePayloads = true := by native_decide
theorem flowDuality_part15_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part15.bundlePayloads = true := by native_decide
theorem flowDuality_part16_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part16.bundlePayloads = true := by native_decide
theorem flowDuality_part17_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part17.bundlePayloads = true := by native_decide
theorem flowDuality_part18_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part18.bundlePayloads = true := by native_decide
theorem flowDuality_part19_fanSpanGuard_ok :
    checkK4ShardPayloadsFanSpanGuard Part19.bundlePayloads = true := by native_decide

/-! ### 1C. `no00` Guards (`20/20` `native_decide`) -/

theorem flowDuality_part00_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part00.bundlePayloads = true := by native_decide
theorem flowDuality_part01_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part01.bundlePayloads = true := by native_decide
theorem flowDuality_part02_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part02.bundlePayloads = true := by native_decide
theorem flowDuality_part03_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part03.bundlePayloads = true := by native_decide
theorem flowDuality_part04_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part04.bundlePayloads = true := by native_decide
theorem flowDuality_part05_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part05.bundlePayloads = true := by native_decide
theorem flowDuality_part06_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part06.bundlePayloads = true := by native_decide
theorem flowDuality_part07_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part07.bundlePayloads = true := by native_decide
theorem flowDuality_part08_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part08.bundlePayloads = true := by native_decide
theorem flowDuality_part09_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part09.bundlePayloads = true := by native_decide
theorem flowDuality_part10_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part10.bundlePayloads = true := by native_decide
theorem flowDuality_part11_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part11.bundlePayloads = true := by native_decide
theorem flowDuality_part12_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part12.bundlePayloads = true := by native_decide
theorem flowDuality_part13_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part13.bundlePayloads = true := by native_decide
theorem flowDuality_part14_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part14.bundlePayloads = true := by native_decide
theorem flowDuality_part15_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part15.bundlePayloads = true := by native_decide
theorem flowDuality_part16_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part16.bundlePayloads = true := by native_decide
theorem flowDuality_part17_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part17.bundlePayloads = true := by native_decide
theorem flowDuality_part18_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part18.bundlePayloads = true := by native_decide
theorem flowDuality_part19_no00Guard_ok :
    checkK4ShardPayloadsNo00Guard Part19.bundlePayloads = true := by native_decide

/-! ### 1D. Native Side Guards (`20/20` `native_decide`) -/

theorem flowDuality_part00_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part00.bundlePayloads = true := by native_decide
theorem flowDuality_part01_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part01.bundlePayloads = true := by native_decide
theorem flowDuality_part02_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part02.bundlePayloads = true := by native_decide
theorem flowDuality_part03_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part03.bundlePayloads = true := by native_decide
theorem flowDuality_part04_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part04.bundlePayloads = true := by native_decide
theorem flowDuality_part05_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part05.bundlePayloads = true := by native_decide
theorem flowDuality_part06_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part06.bundlePayloads = true := by native_decide
theorem flowDuality_part07_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part07.bundlePayloads = true := by native_decide
theorem flowDuality_part08_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part08.bundlePayloads = true := by native_decide
theorem flowDuality_part09_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part09.bundlePayloads = true := by native_decide
theorem flowDuality_part10_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part10.bundlePayloads = true := by native_decide
theorem flowDuality_part11_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part11.bundlePayloads = true := by native_decide
theorem flowDuality_part12_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part12.bundlePayloads = true := by native_decide
theorem flowDuality_part13_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part13.bundlePayloads = true := by native_decide
theorem flowDuality_part14_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part14.bundlePayloads = true := by native_decide
theorem flowDuality_part15_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part15.bundlePayloads = true := by native_decide
theorem flowDuality_part16_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part16.bundlePayloads = true := by native_decide
theorem flowDuality_part17_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part17.bundlePayloads = true := by native_decide
theorem flowDuality_part18_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part18.bundlePayloads = true := by native_decide
theorem flowDuality_part19_nativeGuards_ok :
    checkShardNativeGuardsPayloads Part19.bundlePayloads = true := by native_decide

/-! ### 1E. Combined `checkK4ShardPayloadsAllGuards` (`20/20`) -/

theorem flowDuality_part00_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part00.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part00_witnessGuards_ok, flowDuality_part00_fanSpanGuard_ok⟩,
    flowDuality_part00_no00Guard_ok⟩
theorem flowDuality_part01_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part01.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part01_witnessGuards_ok, flowDuality_part01_fanSpanGuard_ok⟩,
    flowDuality_part01_no00Guard_ok⟩
theorem flowDuality_part02_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part02.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part02_witnessGuards_ok, flowDuality_part02_fanSpanGuard_ok⟩,
    flowDuality_part02_no00Guard_ok⟩
theorem flowDuality_part03_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part03.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part03_witnessGuards_ok, flowDuality_part03_fanSpanGuard_ok⟩,
    flowDuality_part03_no00Guard_ok⟩
theorem flowDuality_part04_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part04.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part04_witnessGuards_ok, flowDuality_part04_fanSpanGuard_ok⟩,
    flowDuality_part04_no00Guard_ok⟩
theorem flowDuality_part05_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part05.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part05_witnessGuards_ok, flowDuality_part05_fanSpanGuard_ok⟩,
    flowDuality_part05_no00Guard_ok⟩
theorem flowDuality_part06_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part06.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part06_witnessGuards_ok, flowDuality_part06_fanSpanGuard_ok⟩,
    flowDuality_part06_no00Guard_ok⟩
theorem flowDuality_part07_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part07.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part07_witnessGuards_ok, flowDuality_part07_fanSpanGuard_ok⟩,
    flowDuality_part07_no00Guard_ok⟩
theorem flowDuality_part08_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part08.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part08_witnessGuards_ok, flowDuality_part08_fanSpanGuard_ok⟩,
    flowDuality_part08_no00Guard_ok⟩
theorem flowDuality_part09_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part09.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part09_witnessGuards_ok, flowDuality_part09_fanSpanGuard_ok⟩,
    flowDuality_part09_no00Guard_ok⟩
theorem flowDuality_part10_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part10.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part10_witnessGuards_ok, flowDuality_part10_fanSpanGuard_ok⟩,
    flowDuality_part10_no00Guard_ok⟩
theorem flowDuality_part11_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part11.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part11_witnessGuards_ok, flowDuality_part11_fanSpanGuard_ok⟩,
    flowDuality_part11_no00Guard_ok⟩
theorem flowDuality_part12_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part12.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part12_witnessGuards_ok, flowDuality_part12_fanSpanGuard_ok⟩,
    flowDuality_part12_no00Guard_ok⟩
theorem flowDuality_part13_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part13.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part13_witnessGuards_ok, flowDuality_part13_fanSpanGuard_ok⟩,
    flowDuality_part13_no00Guard_ok⟩
theorem flowDuality_part14_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part14.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part14_witnessGuards_ok, flowDuality_part14_fanSpanGuard_ok⟩,
    flowDuality_part14_no00Guard_ok⟩
theorem flowDuality_part15_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part15.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part15_witnessGuards_ok, flowDuality_part15_fanSpanGuard_ok⟩,
    flowDuality_part15_no00Guard_ok⟩
theorem flowDuality_part16_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part16.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part16_witnessGuards_ok, flowDuality_part16_fanSpanGuard_ok⟩,
    flowDuality_part16_no00Guard_ok⟩
theorem flowDuality_part17_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part17.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part17_witnessGuards_ok, flowDuality_part17_fanSpanGuard_ok⟩,
    flowDuality_part17_no00Guard_ok⟩
theorem flowDuality_part18_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part18.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part18_witnessGuards_ok, flowDuality_part18_fanSpanGuard_ok⟩,
    flowDuality_part18_no00Guard_ok⟩
theorem flowDuality_part19_allGuards_ok :
    checkK4ShardPayloadsAllGuards Part19.bundlePayloads = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨flowDuality_part19_witnessGuards_ok, flowDuality_part19_fanSpanGuard_ok⟩,
    flowDuality_part19_no00Guard_ok⟩

/-- Packaged guard suite across all `20` `FlowDuality/Part00..19` shards (`221` bundles,
`360` slices) plus the `3` `m = 29` `RingCover.Part01` `sub29_*` extracted checks. -/
structure K4AllShardGuards : Prop where
  flowShard : ∀ i : Fin 20,
    FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i)
  witnessGuards : ∀ i : Fin 20,
    checkK4ShardPayloadsWitnessGuards (k4BunPayloads i) = true
  fanSpanGuard : ∀ i : Fin 20,
    checkK4ShardPayloadsFanSpanGuard (k4BunPayloads i) = true
  no00Guard : ∀ i : Fin 20,
    checkK4ShardPayloadsNo00Guard (k4BunPayloads i) = true
  nativeGuards : ∀ i : Fin 20,
    checkShardNativeGuardsPayloads (k4BunPayloads i) = true
  m29DegCapOk :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload Part01.sub29_b17_e1_deg_cap_data = true
  m29No00Ok :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload Part01.sub29_b16_no00_data = true
  m29OpenChainOk :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload Part01.sub29_b17_d1_e1_openchain_data = true

theorem K4AllShardGuards.allGuards (G : K4AllShardGuards) (i : Fin 20) :
    checkK4ShardPayloadsAllGuards (k4BunPayloads i) = true := by
  unfold checkK4ShardPayloadsAllGuards; simp only [Bool.and_eq_true]
  exact ⟨⟨G.witnessGuards i, G.fanSpanGuard i⟩, G.no00Guard i⟩

/-- Concrete `FlowShardVerified` instance for all `20/20` `FlowDuality/Part00..19` shards. -/
theorem actualK4FlowShardVerified (i : Fin 20) :
    FlowShardVerified (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) :=
  match i with
  | ⟨0, _⟩ => ⟨Part00.checked, flowDuality_part00_nativeGuards_ok⟩
  | ⟨1, _⟩ => ⟨Part01.checked, flowDuality_part01_nativeGuards_ok⟩
  | ⟨2, _⟩ => ⟨Part02.checked, flowDuality_part02_nativeGuards_ok⟩
  | ⟨3, _⟩ => ⟨Part03.checked, flowDuality_part03_nativeGuards_ok⟩
  | ⟨4, _⟩ => ⟨Part04.checked, flowDuality_part04_nativeGuards_ok⟩
  | ⟨5, _⟩ => ⟨Part05.checked, flowDuality_part05_nativeGuards_ok⟩
  | ⟨6, _⟩ => ⟨Part06.checked, flowDuality_part06_nativeGuards_ok⟩
  | ⟨7, _⟩ => ⟨Part07.checked, flowDuality_part07_nativeGuards_ok⟩
  | ⟨8, _⟩ => ⟨Part08.checked, flowDuality_part08_nativeGuards_ok⟩
  | ⟨9, _⟩ => ⟨Part09.checked, flowDuality_part09_nativeGuards_ok⟩
  | ⟨10, _⟩ => ⟨Part10.checked, flowDuality_part10_nativeGuards_ok⟩
  | ⟨11, _⟩ => ⟨Part11.checked, flowDuality_part11_nativeGuards_ok⟩
  | ⟨12, _⟩ => ⟨Part12.checked, flowDuality_part12_nativeGuards_ok⟩
  | ⟨13, _⟩ => ⟨Part13.checked, flowDuality_part13_nativeGuards_ok⟩
  | ⟨14, _⟩ => ⟨Part14.checked, flowDuality_part14_nativeGuards_ok⟩
  | ⟨15, _⟩ => ⟨Part15.checked, flowDuality_part15_nativeGuards_ok⟩
  | ⟨16, _⟩ => ⟨Part16.checked, flowDuality_part16_nativeGuards_ok⟩
  | ⟨17, _⟩ => ⟨Part17.checked, flowDuality_part17_nativeGuards_ok⟩
  | ⟨18, _⟩ => ⟨Part18.checked, flowDuality_part18_nativeGuards_ok⟩
  | ⟨19, _⟩ => ⟨Part19.checked, flowDuality_part19_nativeGuards_ok⟩
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- Concrete `RingCover.Part01` `sub29_*` extraction via `ShardExtract`. -/
theorem ringCoverPart01_m29_extracted :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload Part01.sub29_b17_e1_deg_cap_data = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload Part01.sub29_b16_no00_data = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload Part01.sub29_b17_d1_e1_openchain_data = true := by
  have h := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_ringCoverPart01_frontend9_split Part01.checked
  exact ⟨h.m29DegCap, h.m29No00, h.m29OpenChain203⟩

/-- Concrete `K4AllShardGuards` witness across all `20/20` `FlowDuality/Part00..19`
shards and the `3` `RingCover.Part01` `sub29_*` checks (`0` hypotheses). -/
theorem actualK4AllShardGuards : K4AllShardGuards where
  flowShard := actualK4FlowShardVerified
  witnessGuards := fun i => match i with
    | ⟨0, _⟩ => flowDuality_part00_witnessGuards_ok
    | ⟨1, _⟩ => flowDuality_part01_witnessGuards_ok
    | ⟨2, _⟩ => flowDuality_part02_witnessGuards_ok
    | ⟨3, _⟩ => flowDuality_part03_witnessGuards_ok
    | ⟨4, _⟩ => flowDuality_part04_witnessGuards_ok
    | ⟨5, _⟩ => flowDuality_part05_witnessGuards_ok
    | ⟨6, _⟩ => flowDuality_part06_witnessGuards_ok
    | ⟨7, _⟩ => flowDuality_part07_witnessGuards_ok
    | ⟨8, _⟩ => flowDuality_part08_witnessGuards_ok
    | ⟨9, _⟩ => flowDuality_part09_witnessGuards_ok
    | ⟨10, _⟩ => flowDuality_part10_witnessGuards_ok
    | ⟨11, _⟩ => flowDuality_part11_witnessGuards_ok
    | ⟨12, _⟩ => flowDuality_part12_witnessGuards_ok
    | ⟨13, _⟩ => flowDuality_part13_witnessGuards_ok
    | ⟨14, _⟩ => flowDuality_part14_witnessGuards_ok
    | ⟨15, _⟩ => flowDuality_part15_witnessGuards_ok
    | ⟨16, _⟩ => flowDuality_part16_witnessGuards_ok
    | ⟨17, _⟩ => flowDuality_part17_witnessGuards_ok
    | ⟨18, _⟩ => flowDuality_part18_witnessGuards_ok
    | ⟨19, _⟩ => flowDuality_part19_witnessGuards_ok
    | ⟨n + 20, h⟩ => absurd h (by omega)
  fanSpanGuard := fun i => match i with
    | ⟨0, _⟩ => flowDuality_part00_fanSpanGuard_ok
    | ⟨1, _⟩ => flowDuality_part01_fanSpanGuard_ok
    | ⟨2, _⟩ => flowDuality_part02_fanSpanGuard_ok
    | ⟨3, _⟩ => flowDuality_part03_fanSpanGuard_ok
    | ⟨4, _⟩ => flowDuality_part04_fanSpanGuard_ok
    | ⟨5, _⟩ => flowDuality_part05_fanSpanGuard_ok
    | ⟨6, _⟩ => flowDuality_part06_fanSpanGuard_ok
    | ⟨7, _⟩ => flowDuality_part07_fanSpanGuard_ok
    | ⟨8, _⟩ => flowDuality_part08_fanSpanGuard_ok
    | ⟨9, _⟩ => flowDuality_part09_fanSpanGuard_ok
    | ⟨10, _⟩ => flowDuality_part10_fanSpanGuard_ok
    | ⟨11, _⟩ => flowDuality_part11_fanSpanGuard_ok
    | ⟨12, _⟩ => flowDuality_part12_fanSpanGuard_ok
    | ⟨13, _⟩ => flowDuality_part13_fanSpanGuard_ok
    | ⟨14, _⟩ => flowDuality_part14_fanSpanGuard_ok
    | ⟨15, _⟩ => flowDuality_part15_fanSpanGuard_ok
    | ⟨16, _⟩ => flowDuality_part16_fanSpanGuard_ok
    | ⟨17, _⟩ => flowDuality_part17_fanSpanGuard_ok
    | ⟨18, _⟩ => flowDuality_part18_fanSpanGuard_ok
    | ⟨19, _⟩ => flowDuality_part19_fanSpanGuard_ok
    | ⟨n + 20, h⟩ => absurd h (by omega)
  no00Guard := fun i => match i with
    | ⟨0, _⟩ => flowDuality_part00_no00Guard_ok
    | ⟨1, _⟩ => flowDuality_part01_no00Guard_ok
    | ⟨2, _⟩ => flowDuality_part02_no00Guard_ok
    | ⟨3, _⟩ => flowDuality_part03_no00Guard_ok
    | ⟨4, _⟩ => flowDuality_part04_no00Guard_ok
    | ⟨5, _⟩ => flowDuality_part05_no00Guard_ok
    | ⟨6, _⟩ => flowDuality_part06_no00Guard_ok
    | ⟨7, _⟩ => flowDuality_part07_no00Guard_ok
    | ⟨8, _⟩ => flowDuality_part08_no00Guard_ok
    | ⟨9, _⟩ => flowDuality_part09_no00Guard_ok
    | ⟨10, _⟩ => flowDuality_part10_no00Guard_ok
    | ⟨11, _⟩ => flowDuality_part11_no00Guard_ok
    | ⟨12, _⟩ => flowDuality_part12_no00Guard_ok
    | ⟨13, _⟩ => flowDuality_part13_no00Guard_ok
    | ⟨14, _⟩ => flowDuality_part14_no00Guard_ok
    | ⟨15, _⟩ => flowDuality_part15_no00Guard_ok
    | ⟨16, _⟩ => flowDuality_part16_no00Guard_ok
    | ⟨17, _⟩ => flowDuality_part17_no00Guard_ok
    | ⟨18, _⟩ => flowDuality_part18_no00Guard_ok
    | ⟨19, _⟩ => flowDuality_part19_no00Guard_ok
    | ⟨n + 20, h⟩ => absurd h (by omega)
  nativeGuards := fun i => match i with
    | ⟨0, _⟩ => flowDuality_part00_nativeGuards_ok
    | ⟨1, _⟩ => flowDuality_part01_nativeGuards_ok
    | ⟨2, _⟩ => flowDuality_part02_nativeGuards_ok
    | ⟨3, _⟩ => flowDuality_part03_nativeGuards_ok
    | ⟨4, _⟩ => flowDuality_part04_nativeGuards_ok
    | ⟨5, _⟩ => flowDuality_part05_nativeGuards_ok
    | ⟨6, _⟩ => flowDuality_part06_nativeGuards_ok
    | ⟨7, _⟩ => flowDuality_part07_nativeGuards_ok
    | ⟨8, _⟩ => flowDuality_part08_nativeGuards_ok
    | ⟨9, _⟩ => flowDuality_part09_nativeGuards_ok
    | ⟨10, _⟩ => flowDuality_part10_nativeGuards_ok
    | ⟨11, _⟩ => flowDuality_part11_nativeGuards_ok
    | ⟨12, _⟩ => flowDuality_part12_nativeGuards_ok
    | ⟨13, _⟩ => flowDuality_part13_nativeGuards_ok
    | ⟨14, _⟩ => flowDuality_part14_nativeGuards_ok
    | ⟨15, _⟩ => flowDuality_part15_nativeGuards_ok
    | ⟨16, _⟩ => flowDuality_part16_nativeGuards_ok
    | ⟨17, _⟩ => flowDuality_part17_nativeGuards_ok
    | ⟨18, _⟩ => flowDuality_part18_nativeGuards_ok
    | ⟨19, _⟩ => flowDuality_part19_nativeGuards_ok
    | ⟨n + 20, h⟩ => absurd h (by omega)
  m29DegCapOk := ringCoverPart01_m29_extracted.1
  m29No00Ok := ringCoverPart01_m29_extracted.2.1
  m29OpenChainOk := ringCoverPart01_m29_extracted.2.2

/-! ## Section 2: Canonical `221`-Bundle Index Table (`fdLoc`) & Shard Soundness -/

/-- Exact mapping of all `221` `FlowDuality` bundle indices `0..220` to
`(partIdx, slotIdx)` in `FlowDuality/Part00..19.bundlePayloads` / `potPayloads`.
Maps the `221` bundle indices to their `Certificates/FlowDuality/Part00..19` slots. -/
def fdLoc : List (Nat × Nat × Nat) := [
  (0, 13, 0), (1, 6, 0), (2, 12, 0), (3, 5, 0), (4, 17, 0), (5, 7, 0), (6, 17, 1), (7, 17, 2),
  (8, 14, 0), (9, 14, 1), (10, 14, 2), (11, 7, 1), (12, 6, 1), (13, 6, 2), (14, 13, 1), (15, 7, 2),
  (16, 4, 0), (17, 12, 1), (18, 13, 2), (19, 12, 2), (20, 5, 1), (21, 18, 0), (22, 16, 0), (23, 11, 0),
  (24, 7, 3), (25, 7, 4), (26, 7, 5), (27, 14, 3), (28, 7, 6), (29, 7, 7), (30, 11, 1), (31, 9, 0),
  (32, 15, 0), (33, 16, 1), (34, 12, 3), (35, 14, 4), (36, 6, 3), (37, 16, 2), (38, 3, 0), (39, 7, 8),
  (40, 9, 1), (41, 3, 1), (42, 6, 4), (43, 16, 3), (44, 15, 1), (45, 15, 2), (46, 13, 3), (47, 7, 9),
  (48, 15, 3), (49, 10, 0), (50, 14, 5), (51, 7, 10), (52, 12, 4), (53, 13, 4), (54, 10, 1), (55, 11, 2),
  (56, 10, 2), (57, 17, 3), (58, 12, 5), (59, 12, 6), (60, 12, 7), (61, 17, 4), (62, 14, 6), (63, 12, 8),
  (64, 14, 7), (65, 14, 8), (66, 5, 2), (67, 7, 11), (68, 15, 4), (69, 13, 5), (70, 5, 3), (71, 13, 6),
  (72, 13, 7), (73, 5, 4), (74, 7, 12), (75, 9, 2), (76, 7, 13), (77, 16, 4), (78, 6, 5), (79, 14, 9),
  (80, 10, 3), (81, 7, 14), (82, 11, 3), (83, 14, 10), (84, 16, 5), (85, 6, 6), (86, 13, 8), (87, 17, 5),
  (88, 7, 15), (89, 5, 5), (90, 13, 9), (91, 16, 6), (92, 4, 1), (93, 5, 6), (94, 2, 0), (95, 2, 1),
  (96, 5, 7), (97, 5, 8), (98, 14, 11), (99, 6, 7), (100, 4, 2), (101, 12, 9), (102, 6, 8), (103, 6, 9),
  (104, 6, 10), (105, 14, 12), (106, 6, 11), (107, 7, 16), (108, 9, 3), (109, 11, 4), (110, 2, 2), (111, 7, 17),
  (112, 2, 3), (113, 13, 10), (114, 4, 3), (115, 17, 6), (116, 5, 9), (117, 13, 11), (118, 6, 12), (119, 7, 18),
  (120, 6, 13), (121, 12, 10), (122, 12, 11), (123, 7, 19), (124, 6, 14), (125, 16, 7), (126, 4, 4), (127, 6, 15),
  (128, 6, 16), (129, 13, 12), (130, 5, 10), (131, 17, 7), (132, 5, 11), (133, 17, 8), (134, 9, 4), (135, 1, 0),
  (136, 0, 0), (137, 0, 1), (138, 10, 4), (139, 11, 5), (140, 1, 1), (141, 1, 2), (142, 0, 2), (143, 8, 0),
  (144, 10, 5), (145, 8, 1), (146, 14, 13), (147, 13, 13), (148, 9, 5), (149, 5, 12), (150, 2, 4), (151, 3, 2),
  (152, 3, 3), (153, 6, 17), (154, 5, 13), (155, 14, 14), (156, 6, 18), (157, 13, 14), (158, 13, 15), (159, 14, 15),
  (160, 14, 16), (161, 19, 0), (162, 11, 6), (163, 3, 4), (164, 5, 14), (165, 4, 5), (166, 11, 7), (167, 4, 6),
  (168, 12, 12), (169, 14, 17), (170, 13, 16), (171, 12, 13), (172, 7, 20), (173, 15, 5), (174, 4, 7), (175, 17, 9),
  (176, 16, 8), (177, 16, 9), (178, 3, 5), (179, 13, 17), (180, 2, 5), (181, 14, 18), (182, 13, 18), (183, 5, 15),
  (184, 3, 6), (185, 4, 8), (186, 5, 16), (187, 5, 17), (188, 6, 19), (189, 4, 9), (190, 7, 21), (191, 14, 19),
  (192, 7, 22), (193, 5, 18), (194, 5, 19), (195, 13, 19), (196, 14, 20), (197, 14, 21), (198, 13, 20), (199, 6, 20),
  (200, 5, 20), (201, 5, 21), (202, 6, 21), (203, 5, 22), (204, 3, 7), (205, 0, 3), (206, 4, 10), (207, 3, 8),
  (208, 4, 11), (209, 3, 9), (210, 4, 12), (211, 4, 13), (212, 3, 10), (213, 3, 11), (214, 7, 23), (215, 7, 24),
  (216, 6, 22), (217, 7, 25), (218, 7, 26), (219, 6, 23), (220, 7, 27)
]

theorem fdLoc_length : fdLoc.length = 221 := by
  decide +kernel

/-- Lookup `(partIdx, slotIdx)` for a `FlowDuality` bundle index `fdIdx`. -/
def k4BundleLoc (fdIdx : Nat) : Option (Fin 20 × Nat) :=
  match fdLoc[fdIdx]? with
  | some (idx, pi, bi) =>
    if h : idx == fdIdx ∧ pi < 20 then
      some (⟨pi, h.2⟩, bi)
    else none
  | none => none

/-- Check that every entry in `fdLoc` has exact index `fd`, `pi < 20`, and in-bounds
slot `bi < (k4BunPayloads pi).size = (k4PotPayloads pi).size`. -/
def checkFdLocBounds : Bool :=
  (fdLoc.zipIdx).all fun ((fd, pi, bi), pos) =>
    fd == pos &&
    if h : pi < 20 then
      let f : Fin 20 := ⟨pi, h⟩
      decide (bi < (k4BunPayloads f).size ∧ bi < (k4PotPayloads f).size)
    else false

theorem fdLoc_bounds_ok : checkFdLocBounds = true := by
  native_decide

/-- All `4` `k4s` 3-payload bundles (`fd[8, 15, 155, 156]`) map directly to their
paired `(bundle, pot)` slots in `Part14[0]`, `Part07[2]`, `Part14[14]`, `Part06[18]`. -/
theorem k4s_four_bundles_paired_ok :
    k4BundleLoc 8 = some (⟨14, by decide⟩, 0) ∧
    k4BundleLoc 15 = some (⟨7, by decide⟩, 2) ∧
    k4BundleLoc 155 = some (⟨14, by decide⟩, 14) ∧
    k4BundleLoc 156 = some (⟨6, by decide⟩, 18) := by
  decide +kernel

/-- Concrete `k4_flow_shard_sound_all`: given `VoronoiK2FastSound`, EVERY bundle
`fdIdx < 221` extracts directly from `actualK4FlowShardVerified` via
`Bridges.NativeFlowDuality.extract_flow_bundle_sound` with no extra guard hypotheses. -/
theorem k4_flow_shard_sound_all
    (hK2 : VoronoiK2FastSound) {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    (_hLoc : k4BundleLoc fdIdx = some (pi, bi))
    (hiB : bi < (k4BunPayloads pi).size) (hiP : bi < (k4PotPayloads pi).size) :
    ∃ rawBun rawPot bun pots,
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.slices.size = pots.size ∧
      ∀ si < bun.slices.size,
        let sl := bun.slices.getD si default
        ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
          (cert : K4SliceCert) (S : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4AutomatonSchema),
          SliceEnvWF (nkK2Evaluator hK2) env ∧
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
  extract_flow_bundle_sound hK2 (actualK4FlowShardVerified pi) bi hiB hiP rfl rfl

/-! ## Section 3: Concrete Verification of all `165` `k4Flow` Cells, `311` Boxes, `23` Peels, & Summary Cells -/

/-- Decode and verify one `FlowDuality` bundle/pot pair at `fdIdx`. -/
def decodeFdBundlePair (fdIdx : Nat) : Option (Fin 20 × Nat × Array Int × Array Int × K4RawBundle × Array K4PotSlice) :=
  match k4BundleLoc fdIdx with
  | none => none
  | some (pi, bi) =>
    match (k4BunPayloads pi)[bi]?, (k4PotPayloads pi)[bi]? with
    | some bPay, some pPay =>
      match bPay.decode, pPay.decode with
      | some rawBun, some rawPot =>
        match decodeK4RawBundle rawBun, decodeK4Pot rawPot with
        | some bun, some pots => some (pi, bi, rawBun, rawPot, bun, pots)
        | _, _ => none
      | _, _ => none
    | _, _ => none

private theorem decodeFdBundlePair_eq_some_iff {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc fdIdx = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots := by
  unfold decodeFdBundlePair at h
  cases hLoc : k4BundleLoc fdIdx with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩
    simp only [hLoc] at h
    cases hBOpt : (k4BunPayloads pi')[bi']? with
    | none => simp [hBOpt] at h
    | some bPay =>
      cases hPOpt : (k4PotPayloads pi')[bi']? with
      | none => simp [hBOpt, hPOpt] at h
      | some pPay =>
        simp only [hBOpt, hPOpt] at h
        cases hDB : bPay.decode with
        | none => simp [hDB] at h
        | some rb =>
          cases hDP : pPay.decode with
          | none => simp [hDB, hDP] at h
          | some rp =>
            simp only [hDB, hDP] at h
            cases hBun : decodeK4RawBundle rb with
            | none => simp [hBun] at h
            | some b =>
              cases hPot : decodeK4Pot rp with
              | none => simp [hBun, hPot] at h
              | some p =>
                simp only [hBun, hPot, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBOpt
                obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPOpt
                exact ⟨hbi, hpi, rfl, by rwa [hBEq], by rwa [hPEq], hBun, hPot⟩

private theorem decodeFdBundlePair_of_parts {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {hbi : bi < (k4BunPayloads pi).size} {hpi : bi < (k4PotPayloads pi).size}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hLoc : k4BundleLoc fdIdx = some (pi, bi))
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots) :
    decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
  unfold decodeFdBundlePair
  simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]

/-- Verify a single `K4SliceBoxSpec` inside its parent `MultiDeepCellSpec` against the
real `FlowDuality/Part00..19` payload: checks lookup, decode, `si < bun.slices.size`,
`bun.slices.size = pots.size`, and for EVERY expanded `DomainBox`, both
`checkRawSliceMatchesBox bun sl box none = true` and `checkRawSliceC2PriceBoxGuard sl box = true`. -/
def checkK4SliceBoxSpecReal (spec : MultiDeepCellSpec) (s : K4SliceBoxSpec) : Bool :=
  match decodeFdBundlePair s.bundleIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    decide (s.sliceIdx < bun.slices.size ∧ bun.slices.size = pots.size) &&
    let sl := bun.slices.getD s.sliceIdx default
    let boxes := ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst
    !boxes.isEmpty &&
    boxes.all fun box =>
      checkRawSliceMatchesBox bun sl box none && checkRawSliceC2PriceBoxGuard sl box

/-- Verify ALL `.k4Slice` items (`249/249`, `311/311` expanded boxes) across all `175`
multi-deep cells in `actualMultiDeepPartitionSpecs` against real `Part00..19` payloads. -/
def checkAllMultiDeepK4SlicesReal : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s => checkK4SliceBoxSpecReal spec s

theorem all_249_k4Slices_311_boxes_verified : checkAllMultiDeepK4SlicesReal = true := by
  native_decide

/-- Unpack exact `k4BundleLoc`, decode, `hBox`, and `hC2Box` proofs directly from
`all_249_k4Slices_311_boxes_verified` for any `.k4Slice` item in `actualMultiDeepPartitionSpecs`. -/
theorem k4Slice_box_verified_of_mem
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, WitnessKernel.k4Flow) ∈ (CellSubBoxSpec.k4Slice s).toSubBoxes spec) :
    ∃ (pi : Fin 20) (bi : Nat) (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      k4BundleLoc s.bundleIdx = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      s.sliceIdx < bun.slices.size ∧
      bun.slices.size = pots.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD s.sliceIdx default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD s.sliceIdx default) box = true := by
  have hAll := List.all_eq_true.mp all_249_k4Slices_311_boxes_verified (spec, ent) hPair
  have hIt := List.all_eq_true.mp hAll (CellSubBoxSpec.k4Slice s) hItem
  unfold checkK4SliceBoxSpecReal at hIt
  cases hDec : decodeFdBundlePair s.bundleIdx with
  | none => simp [hDec] at hIt
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hIt
    obtain ⟨hbi, hpi, hLoc, hDB, hDP, hBun, hPot⟩ := decodeFdBundlePair_eq_some_iff hDec
    have hIn : box ∈ ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).map Prod.fst :=
      List.mem_map.mpr ⟨(box, .k4Flow), hBoxMem, rfl⟩
    have hBC := hIt.2.2 box hIn
    exact ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hLoc, hDB, hDP, hBun, hPot,
      hIt.1.1, hIt.1.2, hBC.1, hBC.2⟩

/-- Pure `k4Flow` cell predicate (`143` cells). -/
def isPureK4Entry (ent : MultiDeepPartitionEntry) : Bool :=
  ent.items.all fun it => match it with | .k4Slice _ => true | .multi _ => false

/-- Multi-kernel cell with at least one `k4Flow` item (`22` cells). -/
def isMultiK4Entry (ent : MultiDeepPartitionEntry) : Bool :=
  !isPureK4Entry ent &&
  ent.items.any fun it => match it with | .k4Slice _ => true | .multi _ => false

/-- Verify `checkBoxUnionCovers` on all `143` pure `k4Flow` cells. -/
theorem all_143_pure_k4_cells_boxUnion_ok :
    let pairs := multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs
    let purePairs := pairs.filter (fun p => isPureK4Entry p.2)
    purePairs.length = 143 ∧
    purePairs.all (fun (spec, ent) =>
      checkBoxUnionCovers spec.toDomainBox ((ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).map Prod.fst)) = true := by
  decide +kernel

/-- Verify `checkBoxUnionCovers` on all `22` multi-kernel `k4Flow` cells. -/
theorem all_22_multi_k4_cells_boxUnion_ok :
    let pairs := multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs
    let multiPairs := pairs.filter (fun p => isMultiK4Entry p.2)
    multiPairs.length = 22 ∧
    multiPairs.all (fun (spec, ent) =>
      checkBoxUnionCovers spec.toDomainBox ((ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).map Prod.fst)) = true := by
  decide +kernel

/-- Count exact `.k4Slice` items (`249`) and expanded boxes (`311`) in `actualMultiDeepPartitionSpecs`. -/
theorem k4_multideep_item_and_box_counts :
    let pairs := multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs
    let nItems := (pairs.flatMap fun p => p.2.items.filter fun it =>
      match it with | .k4Slice _ => true | .multi _ => false).length
    let nBoxes := (pairs.flatMap fun (spec, ent) => ent.items.flatMap fun it =>
      match it with | .k4Slice s => (CellSubBoxSpec.k4Slice s).toSubBoxes spec | .multi _ => []).length
    nItems = 249 ∧ nBoxes = 311 := by
  decide +kernel

/-- Verify all `23` `corePeelTable` entries match their real `FlowDuality/Part00..19`
slice parameters (`B`, `K`, `d`, `e1`, `maxC2`, `fLo`, `fHi`, and `exclTuples` count). -/
def checkAll23CorePeelMatchShards : Bool :=
  corePeelTable.all fun rec =>
    match decodeFdBundlePair rec.bundleIdx with
    | none => false
    | some (_, _, _, _, bun, _) =>
      bun.slices.toList.any fun sl =>
        sl.B == rec.B && sl.K == rec.K && sl.d == rec.d && sl.e1 == rec.e1 &&
        sl.maxC2 == rec.c2 && sl.fLo == rec.fLo && sl.fHi == rec.fHi &&
        (decodeExclCoreTuples sl.d sl.exclCore).length == rec.exclTuples.length

theorem all_23_corePeel_matches_shards_ok : checkAll23CorePeelMatchShards = true := by
  native_decide

/-- Re-export of `ActivePartitionTable.all23_corePeel_disjoint_ok` (`decide +kernel` proof
that `checkExactDisjointPeel = true` and `checkPeelPartition = true` on all `23/23` records). -/
theorem all_23_corePeel_disjoint_ok :
    corePeelTable.length = 23 ∧
    (corePeelTable.map (fun r => r.parentTuples.length)).foldl (· + ·) 0 = 351 ∧
    (corePeelTable.map (fun r => r.peeledTuples.length)).foldl (· + ·) 0 = 281 ∧
    (corePeelTable.map (fun r => r.exclTuples.length)).foldl (· + ·) 0 = 70 ∧
    corePeelTable.all (fun r =>
      checkExactDisjointPeel r.parentTuples r.peeledTuples r.exclTuples &&
      checkPeelPartition r.parentTuples r.exclTuples [r.exclTuples]) = true :=
  all23_corePeel_disjoint_ok

/-! ### Concrete Summary Bundle Checks (`native_decide`) -/

def m29OuterplanarFdIndices : List Nat :=
  [117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 155]

def d1NoncleanFdIndices : List Nat :=
  [148, 196, 197, 198, 199, 200]

theorem m29_outerplanar_13_bundles_all_a0_ok :
    m29OuterplanarFdIndices.all (fun fd =>
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, pots) =>
        decide (bun.nTarget = 29 ∧ bun.slices.size = pots.size ∧ 0 < bun.slices.size) &&
        bun.slices.toList.all (fun sl => sl.a == 0)
      | none => false) = true := by
  native_decide

theorem m29_b16k8d5w4_fd172_a0_ok :
    (match decodeFdBundlePair 172 with
     | some (_, _, _, _, bun, pots) =>
       decide (bun.slices.size = 1 ∧ pots.size = 1) &&
       let sl := bun.slices.getD 0 default
       sl.a == 0 && sl.B == 16 && sl.K == 8 && sl.d == 5 &&
       sl.fLo == 4 && sl.fHi == 4 && sl.no00 == 1
     | none => false) = true := by
  native_decide

theorem d1_nonclean_6_bundles_ok :
    d1NoncleanFdIndices.all (fun fd =>
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, pots) =>
        decide (bun.slices.size = pots.size ∧ 0 < bun.slices.size)
      | none => false) = true := by
  native_decide

theorem d1_nonclean_6_bundles_a_le_one_ok :
    d1NoncleanFdIndices.all (fun fd =>
      match decodeFdBundlePair fd with
      | some (_, _, _, _, bun, _) =>
        bun.slices.toList.all (fun sl => decide (sl.a ≤ 1))
      | none => false) = true := by
  native_decide

theorem hK4Side_fd156_all_a0_ok :
    (match decodeFdBundlePair 156 with
     | some (pi, bi, _, _, bun, pots) =>
       pi.val == 6 && bi == 18 &&
       decide (bun.nTarget = 30 ∧ bun.slices.size = 10 ∧ pots.size = 10) &&
       bun.slices.toList.all (fun sl => sl.a == 0 && sl.d == 1 && (sl.B == 17 || sl.B == 19))
     | none => false) = true := by
  native_decide

/-! ## Section 4: Parameterized Dispatch Hooks & `m = 30` Unconditional Helpers -/

/-- Exact `a = 0` per-slice parameter obligation matching `k4_slice_payload_final_closed_a0`. -/
def K4A0ParamsAt (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {eval : K2EvaluatorSpec} (cache : K2VerifiedCache)
    (bun : K4RawBundle) (sl : K4RawSlice) (pot : K4PotSlice) : Prop :=
  ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF eval env)
    (_hinit : initSliceEnv cache bun sl pot none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (_hcache : K2CacheVerified eval cache)
    (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 4))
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
      ∀ f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))

/-- Exact `m = 29` `noP3` hook matching `k4_slice_payload_final_closed_a0`. -/
def K4M29NoP3At (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (eval : K2EvaluatorSpec) : Prop :=
  ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF eval env)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0),
    D.m = 29 →
    let ec := k4ExcisedClosureData_of_cover D hT hchk (sliceEnv_a_le_one hwf) hMatch
      (K4LeafKindMatchesCert.of_a0 D (hMatch.a_eq.trans ha0)) zeroPadParams
    ∀ v ∈ survivingPureShell D ec.E,
      (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1

/-- Clean parameterized slice-dispatch contract (`K4DispatchHooks`) bundling every
remaining external obligation for `refuteK4Summary`, `hK4Side_of_k4`, and `refuteK4SubBox`:
- `hK2`: `VoronoiK2FastSound` (obligation).
- `hShardOnlineOk`: `checkK4OnlineShardPayloads (nkK2Evaluator hK2)` matching `Part00..19.checked`.
- `hA0BundleOk` / `hK4A1SliceClosed`: `a = 0` bounds vs `a = 1` excision glue (obligation).
- `hPeelRefuted`: `23` `CorePeel` `v5Excl` peeled sub-cases routed to `K3`/`D2`.
- `hM29NoP3` / `hM29NonAdjD2`: `m = 29` only (`m = 30` is proved unconditionally inside this file!).
- `hM29OuterplanarRoute` / `hM29B16K8D5W4Route` / `hD1NoncleanRoute` / `hK4SideRoute`: summary routes. -/
structure K4DispatchHooks where
  hK2 : VoronoiK2FastSound
  hShardOnlineOk : ∀ i : Fin 20,
    checkK4OnlineShardPayloads (nkK2Evaluator hK2)
      (k4BunPayloads i) (k4PotPayloads i) (k4HintPayload i) = true
  hA0BundleOk : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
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
    @K4A0ParamsAt D hT (nkK2Evaluator hK2) cache bun (bun.slices.getD si default) (pots.getD si default)
  hK4A1SliceClosed : ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (_hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (_hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (_hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (_hsi : si < bun.slices.size)
    (box : DomainBox)
    (_hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (_hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (_hMem : extractDomainPoint D ∈ box)
    (_ha1 : (bun.slices.getD si default).a = 1),
    False
  hM29NoP3 : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    K4M29NoP3At D hT (nkK2Evaluator hK2)
  hM29NonAdjD2 : ∀ (D : RadialStrictVoronoiCover 30 radius),
    ResidualTarget D → D.m = 29 → NonAdjacentTwoDeep D → False
  hM29OuterplanarRoute : ∀ (D : RadialStrictVoronoiCover 30 radius),
    ResidualTarget D → CellApplies D (.summary .m29Outerplanar) →
    ∃ fd ∈ m29OuterplanarFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box
  hM29B16K8D5W4Route : ∀ (D : RadialStrictVoronoiCover 30 radius),
    ResidualTarget D → CellApplies D (.summary .m29B16K8D5W4) →
    ∃ (pi : Fin 20) (bi : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
      (box : DomainBox),
      ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      k4BundleLoc 172 = some (pi, bi) ∧
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) box = true ∧
      extractDomainPoint D ∈ box
  hD1NoncleanRoute : ∀ (D : RadialStrictVoronoiCover 30 radius),
    ResidualTarget D → CellApplies D (.summary .d1NoncleanB1719All54) →
    ∃ fd ∈ d1NoncleanFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box
  hK4SideRoute : ∀ (D : RadialStrictVoronoiCover 30 radius),
    ResidualTarget D → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D →
    ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
     (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) →
    ∃ (si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
      (box : DomainBox),
      ∃ (_h18B : 18 < (k4BunPayloads ⟨6, by decide⟩).size) (_h18P : 18 < (k4PotPayloads ⟨6, by decide⟩).size),
      (k4BunPayloads ⟨6, by decide⟩)[18].decode = some rawBun ∧
      (k4PotPayloads ⟨6, by decide⟩)[18].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
      si < bun.slices.size ∧
      checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
      extractDomainPoint D ∈ box

/-! ## Section 5: Main Exported Dispatch Theorems (`refuteK4Summary`, `hK4Side_of_k4`, `refuteK4SubBox`) -/

/-- Uniform helper closing any single verified `(pi, bi, si)` slice on `D`,
dispatching `a = 0` via `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`
(with `m = 30` `hMultiDeep` & `hNonAdjD2` discharged unconditionally!) and
`a = 1` via `hooks.hK4A1SliceClosed`. -/
theorem close_k4_slice_any_a
    (hooks : K4DispatchHooks)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 20} {bi si : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2Box : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (haLe1 : (bun.slices.getD si default).a ≤ 1)
    (hMultiDeepM29 : D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D) :
    False := by
  have hMD : 3 ≤ deepCount D → DeepGraphConnected D :=
    hT.2.2.1.elim hMultiDeepM29 (fun hm30 => m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
  by_cases ha0 : (bun.slices.getD si default).a = 0
  · obtain ⟨_, cache, hcache, hBunOk⟩ :=
      DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator hooks.hK2)
        (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi) (hooks.hShardOnlineOk pi)
    exact k4_slice_payload_final_closed_a0 D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
      hcache (hBunOk bi hbi hpi)
      (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards_of_shard (actualK4AllShardGuards.allGuards pi) hbi)
      hdB hdP hB hP si hsi box hBox hC2Box hMem ha0 hMD (hooks.hM29NonAdjD2 D hT)
      (hooks.hA0BundleOk D hT hbi hpi hdB hdP hB hP hsi box hMem ha0)
      (hooks.hM29NoP3 D hT)
  · have ha1 : (bun.slices.getD si default).a = 1 := by omega
    exact hooks.hK4A1SliceClosed D hT hbi hpi hdB hdP hB hP hsi box hBox hC2Box hMem ha1

/-- **Helper for `m = 29` `m29Outerplanar`**, confirming `RingCover.Part01` `sub29_*`
checks and `Frontend.OverflowBounds.m29_polish_unconditional_of_cover`. -/
theorem m29_outerplanar_polish_ready (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload Part01.sub29_b17_e1_deg_cap_data = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload Part01.sub29_b16_no00_data = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload Part01.sub29_b17_d1_e1_openchain_data = true ∧
    DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅ ∧
    singleEarCount D = 0 ∧
    DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.quadCapCount D = 0 := by
  have hp := m29_polish_unconditional_of_cover D hT hm29
  exact ⟨actualK4AllShardGuards.m29DegCapOk, actualK4AllShardGuards.m29No00Ok,
    actualK4AllShardGuards.m29OpenChainOk, hp.1, hp.2.1, hp.2.2.1⟩

/-- Helper proving that `actualActivePartitionCerts` assigns `.k4Flow` ONLY to
`.m29Outerplanar`, `.m29B16K8D5W4`, and `.d1NoncleanB1719All54` among summary cells. -/
private theorem summary_k4_cell_cases
    {c : CoverageCell} {cert : CellCertificate}
    (hc : c ∈ activeSummaryCells)
    (hCert : cert ∈ actualActivePartitionCerts)
    (hId : cert.cellId = c.id)
    (hPrim : cert.primaryKernel = .k4Flow) :
    c.id = .summary .m29Outerplanar ∨
    c.id = .summary .m29B16K8D5W4 ∨
    c.id = .summary .d1NoncleanB1719All54 := by
  have hCheck : actualActivePartitionCerts.all (fun ct =>
      match ct.cellId with
      | .summary sid =>
        !(ct.primaryKernel == .k4Flow) ||
        sid == .m29Outerplanar || sid == .m29B16K8D5W4 || sid == .d1NoncleanB1719All54
      | .multiDeep _ => true) = true := by
    decide +kernel
  have hRow := List.all_eq_true.mp hCheck cert hCert
  rw [hId] at hRow
  have hSum : ∃ sid, c.id = .summary sid := by
    have : activeSummaryCells.all (fun cc => match cc.id with | .summary _ => true | _ => false) = true := by
      decide +kernel
    have h := List.all_eq_true.mp this c hc
    cases hid : c.id with
    | summary sid => exact ⟨sid, rfl⟩
    | multiDeep _ => simp [hid] at h
  rcases hSum with ⟨sid, hsid⟩
  rw [hsid, hPrim] at hRow
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hRow
  rcases hRow with (rfl | rfl) | rfl
  · exact Or.inl hsid
  · exact Or.inr (Or.inl hsid)
  · exact Or.inr (Or.inr hsid)

/-- **Master `KernelDispatch.refuteK4Summary` for `actualActivePartitionCerts`**:
discharges all `3` active `k4Flow` summary cells (`.m29Outerplanar`, `.m29B16K8D5W4`,
`.d1NoncleanB1719All54`) and eliminates the other `7` summary cells automatically. -/
theorem refuteK4Summary
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (c : CoverageCell) (hc : c ∈ activeSummaryCells) (hApp : CellApplies D c.id)
    (hEx : ∃ cert ∈ actualActivePartitionCerts, cert.cellId = c.id ∧ cert.primaryKernel = .k4Flow) :
    False := by
  obtain ⟨cert, hCert, hId, hPrim⟩ := hEx
  rcases summary_k4_cell_cases hc hCert hId hPrim with hM29 | hB16 | hD1
  · rw [hM29] at hApp
    obtain ⟨fd, hfd, pi, bi, si, rawBun, rawPot, bun, pots, box, hbi, hpi, hLoc, hdB, hdP, hB, hP, hsi, hBox, hC2, hMem⟩ :=
      hooks.hM29OuterplanarRoute D hT hApp
    have hA0Check := List.all_eq_true.mp m29_outerplanar_13_bundles_all_a0_ok fd hfd
    have ha0 : (bun.slices.getD si default).a = 0 := by
      rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hA0Check
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hA0Check
      exact hA0Check.2 (bun.slices.getD si default) (by
        simp [Array.getD, hsi])
    exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem
      (by omega) (hMultiDeepM29 D hT)
  · rw [hB16] at hApp
    obtain ⟨pi, bi, rawBun, rawPot, bun, pots, box, hbi, hpi, hLoc, hdB, hdP, hB, hP, h0, hBox, hC2, hMem⟩ :=
      hooks.hM29B16K8D5W4Route D hT hApp
    have hA0Check := m29_b16k8d5w4_fd172_a0_ok
    have ha0 : (bun.slices.getD 0 default).a = 0 := by
      rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hA0Check
      simp only [Bool.and_eq_true, beq_iff_eq] at hA0Check
      exact hA0Check.2.1.1.1.1.1.1
    exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP h0 box hBox hC2 hMem
      (by omega) (hMultiDeepM29 D hT)
  · rw [hD1] at hApp
    obtain ⟨fd, hfd, pi, bi, si, rawBun, rawPot, bun, pots, box, hbi, hpi, hLoc, hdB, hdP, hB, hP, hsi, hBox, hC2, hMem⟩ :=
      hooks.hD1NoncleanRoute D hT hApp
    have haLe1 : (bun.slices.getD si default).a ≤ 1 := by
      have hf := List.all_eq_true.mp d1_nonclean_6_bundles_a_le_one_ok fd hfd
      rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hf
      simp only [List.all_eq_true, decide_eq_true_eq] at hf
      exact hf (bun.slices.getD si default) (by
        simp [Array.getD, hsi])
    exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem
      haLe1 (hMultiDeepM29 D hT)

/-- **Exact `hK4Side` Export for `OneDeep.OnlineVerifier.d1_clean_online_k2_closed`**:
excludes `(B = 17 ∧ ∀ v ∈ DeepSites D, siteDegree D v = 9)` and
`(B = 19 ∧ ∀ v ∈ DeepSites D, 5 ≤ siteDegree D v ∧ siteDegree D v ≤ 8)` via
`FlowDuality` `fd[156]` (`Part06[18]`, `10` slices, all `a = 0`). -/
theorem hK4Side_of_k4
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D)
    (hSide : (D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
             (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) :
    False := by
  obtain ⟨si, rawBun, rawPot, bun, pots, box, hbi, hpi, hdB, hdP, hB, hP, hsi, hBox, hC2, hMem⟩ :=
    hooks.hK4SideRoute D hT hR hSide
  have hCheck := hK4Side_fd156_all_a0_ok
  have hLoc156 : k4BundleLoc 156 = some (⟨6, by decide⟩, 18) := k4s_four_bundles_paired_ok.2.2.2
  have ha0 : (bun.slices.getD si default).a = 0 := by
    rw [decodeFdBundlePair_of_parts hLoc156 hdB hdP hB hP] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
    exact (hCheck.2 (bun.slices.getD si default) (by
      simp [Array.getD, hsi])).1.1
  exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem
    (by omega) (hMultiDeepM29 D hT)

/-- **Helper**: verify every `.k4Slice` in `actualMultiDeepPartitionSpecs` satisfies `sl.a ≤ 1`. -/
theorem all_249_k4Slices_a_le_one :
    (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all (fun (_, ent) =>
      ent.items.all fun it =>
        match it with
        | .multi _ => true
        | .k4Slice s =>
          match decodeFdBundlePair s.bundleIdx with
          | some (_, _, _, _, bun, _) => decide ((bun.slices.getD s.sliceIdx default).a ≤ 1)
          | none => false) = true := by
  native_decide

/-- **Master `KernelDispatch.refuteK4SubBox` for `actualActivePartitionCerts`**:
discharges EVERY `(box.k4Flow) ∈ cert.subBoxes` across all `165` `k4Flow` cells
(`143` pure + `22` multi-kernel, `249` `.k4Slice` items, `311` expanded boxes):
- unpacks `hBox` & `hC2Box` directly from `all_249_k4Slices_311_boxes_verified`;
- discharges `m = 30` `hMultiDeep` and `hNonAdjD2` unconditionally via
  `Frontend.GeometricBounds` & `TwoDeep.OracleAlignment`;
- routes `a = 0` slices through `k4_slice_payload_final_closed_a0` and `a = 1`
  slices through `hooks.hK4A1SliceClosed`. -/
theorem refuteK4SubBox
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (spec : MultiDeepCellSpec) (_hSpec : spec ∈ multiDeepCellSpecs)
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hEx : ∃ cert ∈ actualActivePartitionCerts,
      cert.cellId = .multiDeep spec ∧ (box, .k4Flow) ∈ cert.subBoxes) :
    False := by
  obtain ⟨cert, hCert, hId, hSub⟩ := hEx
  unfold actualActivePartitionCerts at hCert
  rcases List.mem_append.mp hCert with hSum | hMd
  · obtain ⟨s, _, hsEq⟩ := List.mem_map.mp hSum
    rw [← hsEq] at hId; cases hId
  · obtain ⟨⟨spec', ent⟩, hPair, hEq⟩ := List.mem_map.mp hMd
    rw [← hEq] at hId hSub
    dsimp only at hId hSub
    cases hId
    obtain ⟨it, hItMem, hBoxMem⟩ := List.mem_flatMap.mp hSub
    cases it with
    | multi m =>
      have hK4Only : ent.items.all (fun it' =>
          match it' with
          | .k4Slice _ => true
          | .multi m' => decide (m'.kernel ≠ .k4Flow)) = true := by
        have hAll : actualMultiDeepPartitionSpecs.all (fun e =>
            e.items.all fun it' =>
              match it' with
              | .k4Slice _ => true
              | .multi m' => decide (m'.kernel ≠ .k4Flow)) = true := by
          decide +kernel
        exact List.all_eq_true.mp hAll ent (List.of_mem_zip hPair).2
      have hNe : m.kernel ≠ .k4Flow :=
        of_decide_eq_true (List.all_eq_true.mp hK4Only (.multi m) hItMem)
      simp only [CellSubBoxSpec.toSubBoxes, List.mem_singleton, Prod.mk.injEq] at hBoxMem
      exact hNe hBoxMem.2.symm
    | k4Slice s =>
      obtain ⟨pi, bi, hbi, hpi, rawBun, rawPot, bun, pots, hLoc, hdB, hdP, hB, hP, hsi, _, hBox, hC2⟩ :=
        k4Slice_box_verified_of_mem hPair hItMem hBoxMem
      have haLe1 : (bun.slices.getD s.sliceIdx default).a ≤ 1 := by
        have hA := List.all_eq_true.mp all_249_k4Slices_a_le_one (spec, ent) hPair
        have hI := List.all_eq_true.mp hA (.k4Slice s) hItMem
        dsimp only at hI
        rw [decodeFdBundlePair_of_parts hLoc hdB hdP hB hP] at hI
        simp only [decide_eq_true_eq] at hI
        exact hI
      exact close_k4_slice_any_a hooks D hT hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem
        haLe1 (hMultiDeepM29 D hT)

/-- Convenience wrapper for `CorePeel` cells combining `all_23_corePeel_disjoint_ok`
and `FlowDuality.FrontendExclusion.k4_core_peel_payload_final_closed_a0`. -/
theorem close_corePeel_slice_a0
    (hooks : K4DispatchHooks)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {rec : CorePeelRecord} (hRec : rec ∈ corePeelTable)
    {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hC2 : checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0 : (bun.slices.getD si default).a = 0)
    (coreTupleOf : SliceEnv → Array Int → List Fc6PortEntry → List Nat)
    (hInParent : ∀ env pi1 entries, coreTupleOf env pi1 entries ∈ rec.parentTuples)
    (hExclEq : ∀ (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry),
      coreTupleOf env pi1 entries ∈ rec.exclTuples →
      ∀ ct ∈ (materializeK4SliceCert env pi1 entries).exclCoreTuples,
        ct.degs.toList ≠ coreTupleOf env pi1 entries)
    (hPeelRefuted : ∀ (coreTuple : List Nat), coreTuple ∈ rec.peeledTuples → False)
    (hMultiDeepM29 : D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D) :
    False := by
  have hDisj : checkExactDisjointPeel rec.parentTuples rec.peeledTuples rec.exclTuples = true :=
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp all_23_corePeel_disjoint_ok.2.2.2.2 rec hRec)).1
  have hMD : 3 ≤ deepCount D → DeepGraphConnected D :=
    hT.2.2.1.elim hMultiDeepM29 (fun hm30 => m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
  exact k4_core_peel_payload_final_closed_a0 D hT (nkK2Evaluator hooks.hK2)
    (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi)
    (hooks.hShardOnlineOk pi) (actualK4AllShardGuards.allGuards pi)
    rec hDisj bi si hbi hpi hdB hdP hB hP hsi box hBox hC2 hMem ha0
    coreTupleOf hInParent
    (fun env pi1 entries hPeel => hPeelRefuted (coreTupleOf env pi1 entries) hPeel)
    hExclEq hMD (hooks.hM29NonAdjD2 D hT)
    (fun cache _ env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0' hNo00 hNoP3M29 _ _ =>
      hooks.hA0BundleOk D hT hbi hpi hdB hdP hB hP hsi box hMem ha0 env pi1 entries
        hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0' hNo00 hNoP3M29)
    (hooks.hM29NoP3 D hT)

end DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
