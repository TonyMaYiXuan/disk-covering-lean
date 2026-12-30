module

public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public import DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch

/-!
`K4` peeled-slice adapter closing `TwoDeep.Dispatch.D2PeelCallbacks` (`fd[149, 150, 181, 201, 174]`)
for `TwoDeep.Dispatch` and `FlowDuality.DispatchTable`:

1. **Exact `5`-slice index & payload verification (`d2Peel_5_slices_decoded_ok`)**:
   - `fd[149] = Part05[12]` (`md[134]`, `B=18, K=10, d=2, e1=1, c2=1, gMax=2, excl=[[0,4,4]]`)
   - `fd[150] = Part02[4]`  (`md[63]`,  `B=17, K=11, d=2, e1=0, c2=1, gMax=3, excl=[[0,4,5]]`)
   - `fd[174] = Part04[7]`  (`md[134]`, `B=18, K=10, d=2, e1=1, c2=1, gMax=4, s1g=3, gThr=3, excl=[]`)
   - `fd[181] = Part14[18]` (`md[124]`, `B=18, K=10, d=2, e1=0, c2=0, gMax=4, s1g=4, gThr=4, excl=[[0,4,5]]`)
   - `fd[201] = Part05[21]` (`md[64]`,  `B=17, K=11, d=2, e1=0, c2=1, gMax=3, s1g=3, gThr=3, excl=[[0,4,4],[0,3,5]]`)
   Note: `fd[149, 150, 181, 201]` route directly through `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0`
   (avoiding the inverted `peeledTuples`/`exclTuples` polarity in `k4_core_peel_payload_final_closed_a0`).
   `hFd149` case-splits on `3 ≤ physicalEffFan ... s` internally (`pos → hFd174`, `neg → fd[149]`).

2. **Finite `factoredC6 = 1` single-ear / zero-ear cut-word checker (`checkFc6AllSingleModeWords`)**:
   - Explicitly checks that for every `(s1, s2, orient, gT, gM) ∈ ear2DomainItems env` and every
     valid cut word of length `g + 2` (`1` word for `e1 = 0`, `g + 3` words for `e1 = 1`),
     `entries` retains a matching index `(s1, s2, orient, gT, gM, pLi, pRi)` with
     `env.c.halfNeg < fc6GetW ent.edgeW t kd bp bn (env.c.halfNeg * 2)` at every `t < g`.
   - Proves `fc6_weights_ok_of_checkFc6AllSingleModeWords` matching `K4SliceParamBoundsA0.fc6_weights_ok`
     verbatim (handling lookup failure and filtered ports directly, zero circularity).

3. **Pure-degree `hFd174` bridge (`fd174_gThr_deg_witness`, `fd174_matches_and_guards`)**:
   - Uses `TwoDeep.AutomatonSpec.singleEar_outer_fan_structure` to derive
     `(neighbors D.center s ∩ D.interiorSites).card + 1 + 3 ≤ siteDegree D s` directly from
     `3 ≤ physicalEffFan ... s` (zero sector re-indexing), and routes `fd[174]` straight into
     `FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0_effFan`.

4. **Master export (`d2PeelCallbacks_of_k4: D2PeelK4Hooks → D2PeelCallbacks`)**:
   - Discharges `hMultiDeep`, `hNonAdjD2M29`, and `hNoP3M29` unconditionally (all `5` callbacks have
     `D.m = 30` and `deepCount D = 2`), reuses `FlowDuality.DispatchTable.actualK4AllShardGuards` and
     `FlowDuality.ExclusionBridge.checkK4OnlineShardPayloads_bundle_ok`, and isolates only `hK2`,
     `hShardOnlineOk`, and the `5` slice-level `K4SliceParamBoundsA0` / `hIcDddOpt` hooks.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites fanDegree siteDegree singleEarCount quadCapCount
   attachedLeafCount singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox maxCoreFanDegree maxTipFanDegree extractDomainPoint)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dddFaces_empty_of_deepCount_le_two TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (TwoDeepSectorData)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (extractCentralPatchData)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (physicalEffFan exists_unique_rimIdx singleEar_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring (d2OuterBoundaryRegime_of_quadCap_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4Ear2Orient K4CutPair K4CutKind K4CorridorDecomp K4PocketAndFanGuards K4PocketGuardsAt
   cutPairAt blockCutKind isSingleEarBlock isQuadBlock isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (K4ExcisedComplex)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell K4No00Guard)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry DPState
   initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox checkK4OnlineShardPayloads checkK4OnlineSliceEnv
   materializeK4SliceCert materializeFc6Cert materializeFc6Certs
   ear2DomainItems fc6GetW cutPairToPair pairIdxOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedCoreBlockCover_of_excised checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard K4LeafKindMatchesCert K4LeafExcisionStable
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   sliceEnv_a_le_one zeroPadParams)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (hM29Empty_of_cover hLayout_of_cover hCapDecomp_of_cover
   noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp
   canonicalizeCorridorDecomp_sameCert_gThr K4SliceParamBoundsA0)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (checkK4ShardPayloadsAllGuards checkK4BundlePayloadAllGuards_of_shard onlineDddFKeyOf
   k4_slice_payload_final_closed_a0 k4_slice_payload_final_closed_a0_effFan)
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality (VoronoiK2FastSound nkK2Evaluator)
open DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch (D2PeelCallbacks)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open scoped Classical

@[expose] public section

/-! ## Section 1: Exact `5`-Slice Locations & Decoded Payload Verification -/

/-- Exact shard bundle payload array for the `4` shards hosting `fd[149,150,174,181,201]`. -/
def peelBunPayloads : Fin 4 → Array Payload
  | ⟨0, _⟩ => Part02.bundlePayloads -- fd[150] at [4]
  | ⟨1, _⟩ => Part04.bundlePayloads -- fd[174] at [7]
  | ⟨2, _⟩ => Part05.bundlePayloads -- fd[149] at [12], fd[201] at [21]
  | ⟨3, _⟩ => Part14.bundlePayloads -- fd[181] at [18]

/-- Exact shard potential payload array for the `4` shards hosting `fd[149,150,174,181,201]`. -/
def peelPotPayloads : Fin 4 → Array Payload
  | ⟨0, _⟩ => Part02.potPayloads
  | ⟨1, _⟩ => Part04.potPayloads
  | ⟨2, _⟩ => Part05.potPayloads
  | ⟨3, _⟩ => Part14.potPayloads

/-- Exact shard K2 hint payload for the `4` shards hosting `fd[149,150,174,181,201]`. -/
def peelHintPayload : Fin 4 → Payload
  | ⟨0, _⟩ => Part02.k2_hints_part02
  | ⟨1, _⟩ => Part04.k2_hints_part04
  | ⟨2, _⟩ => Part05.k2_hints_part05
  | ⟨3, _⟩ => Part14.k2_hints_part14

/-- Canonical `(shardIdx, slotIdx)` lookup for the `5` D2 peeled `FlowDuality` bundles. -/
def peelBundleLoc : Nat → Option (Fin 4 × Nat)
  | 149 => some (⟨2, by decide⟩, 12)
  | 150 => some (⟨0, by decide⟩, 4)
  | 174 => some (⟨1, by decide⟩, 7)
  | 181 => some (⟨3, by decide⟩, 18)
  | 201 => some (⟨2, by decide⟩, 21)
  | _ => none

def decodePeelBundlePair (fdIdx : Nat) :
    Option (Fin 4 × Nat × Array Int × Array Int × K4RawBundle × Array K4PotSlice) :=
  match peelBundleLoc fdIdx with
  | none => none
  | some (pi, bi) =>
    match (peelBunPayloads pi)[bi]?, (peelPotPayloads pi)[bi]? with
    | some bPay, some pPay =>
      match bPay.decode, pPay.decode with
      | some rawBun, some rawPot =>
        match decodeK4RawBundle rawBun, decodeK4Pot rawPot with
        | some bun, some pots => some (pi, bi, rawBun, rawPot, bun, pots)
        | _, _ => none
      | _, _ => none
    | _, _ => none

theorem d2PeelFd149Loc : peelBundleLoc 149 = some (⟨2, by decide⟩, 12) := rfl
theorem d2PeelFd150Loc : peelBundleLoc 150 = some (⟨0, by decide⟩, 4) := rfl
theorem d2PeelFd174Loc : peelBundleLoc 174 = some (⟨1, by decide⟩, 7) := rfl
theorem d2PeelFd181Loc : peelBundleLoc 181 = some (⟨3, by decide⟩, 18) := rfl
theorem d2PeelFd201Loc : peelBundleLoc 201 = some (⟨2, by decide⟩, 21) := rfl

private theorem decodePeelBundlePair_unpack {fdIdx : Nat} {pi : Fin 4} {bi : Nat}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (h : decodePeelBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    ∃ (hbi : bi < (peelBunPayloads pi).size) (hpi : bi < (peelPotPayloads pi).size),
      peelBundleLoc fdIdx = some (pi, bi) ∧
      ((peelBunPayloads pi)[bi]'hbi).decode = some rawBun ∧
      ((peelPotPayloads pi)[bi]'hpi).decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots := by
  unfold decodePeelBundlePair at h
  cases hLoc : peelBundleLoc fdIdx with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩
    simp only [hLoc] at h
    cases hBOpt : (peelBunPayloads pi')[bi']? with
    | none => simp [hBOpt] at h
    | some bPay =>
      cases hPOpt : (peelPotPayloads pi')[bi']? with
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

/-- Local `DomainBox` constructor matching `TwoDeep.Dispatch.mkD2Box` identically (avoids requiring
a `meta` dynlib for `TwoDeep.Dispatch.mkD2Box` during `native_decide`). -/
def mkPeelBox (B K e1 c1Lo c1Hi c2 gCLo gCHi gTLo gTHi : Int) : DomainBox :=
  { m := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point 30
    B := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point B
    K := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point K
    d := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point 2
    e1 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point e1
    e2 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point 0
    a := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point 0
    c1 := ⟨c1Lo, c1Hi⟩
    c2 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point c2
    gCore := ⟨gCLo, gCHi⟩
    gTip := ⟨gTLo, gTHi⟩
    f := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point 0
    regime := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all }

/-- Exact `DomainBox`es for the `4` boxed `a = 0` peeled slices (`fd[149, 150, 181, 201]`). -/
def d2PeelBox149 : DomainBox := mkPeelBox 18 10 1 0 0 1 0 2 0 0
def d2PeelBox150 : DomainBox := mkPeelBox 17 11 0 0 0 1 3 3 0 0
def d2PeelBox181 : DomainBox := mkPeelBox 18 10 0 1 1 0 0 4 4 4
def d2PeelBox201A : DomainBox := mkPeelBox 17 11 0 1 1 1 3 3 1 3
def d2PeelBox201B : DomainBox := mkPeelBox 17 11 0 1 1 1 0 2 3 3

def checkBoxedPeelFd (fdIdx : Nat) (boxes : List DomainBox) : Bool :=
  match decodePeelBundlePair fdIdx with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    let sl := bun.slices.getD 0 default
    bun.nTarget == 30 && bun.slices.size == 1 && pots.size == 1 &&
    sl.a == 0 && sl.e2 == 0 && sl.fLo == 0 && sl.fHi == 0 &&
    boxes.all fun box => checkRawSliceMatchesBox bun sl box none && checkRawSliceC2PriceBoxGuard sl box

def checkFd174Header : Bool :=
  match decodePeelBundlePair 174 with
  | none => false
  | some (_, _, _, _, bun, pots) =>
    let sl := bun.slices.getD 0 default
    bun.kind == 101 && bun.nTarget == 30 && bun.slices.size == 1 && pots.size == 1 &&
    sl.B == 18 && sl.K == 10 && sl.d == 2 && sl.e1 == 1 && sl.a == 0 && sl.e2 == 0 &&
    sl.fLo == 0 && sl.fHi == 0 && sl.sMin == 0 && sl.exactS == 0 && sl.allowS1 == 1 &&
    sl.maxC2 == 1 && sl.gMax == 4 && sl.s1gMax == 3 && sl.gThrPrice == 3 &&
    sl.no00 == 0 && sl.factoredC6 == 1 && sl.exclCore.isEmpty

theorem d2Peel_5_slices_decoded_ok :
    checkBoxedPeelFd 149 [d2PeelBox149] = true ∧
    checkBoxedPeelFd 150 [d2PeelBox150] = true ∧
    checkBoxedPeelFd 181 [d2PeelBox181] = true ∧
    checkBoxedPeelFd 201 [d2PeelBox201A, d2PeelBox201B] = true ∧
    checkFd174Header = true := by
  native_decide

theorem peelShard_allGuards_ok (i : Fin 4) :
    checkK4ShardPayloadsAllGuards (peelBunPayloads i) = true := by
  have h0 : checkK4ShardPayloadsAllGuards Part02.bundlePayloads = true := by native_decide
  have h1 : checkK4ShardPayloadsAllGuards Part04.bundlePayloads = true := by native_decide
  have h2 : checkK4ShardPayloadsAllGuards Part05.bundlePayloads = true := by native_decide
  have h3 : checkK4ShardPayloadsAllGuards Part14.bundlePayloads = true := by native_decide
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem unpack_boxedPeelFd {fdIdx : Nat} {pi : Fin 4} {bi : Nat}
    {boxes : List DomainBox} {box : DomainBox}
    (hLoc : peelBundleLoc fdIdx = some (pi, bi))
    (hChk : checkBoxedPeelFd fdIdx boxes = true)
    (hMemB : box ∈ boxes) :
    ∃ (hbi : bi < (peelBunPayloads pi).size) (hpi : bi < (peelPotPayloads pi).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (peelBunPayloads pi)[bi].decode = some rawBun ∧
      (peelPotPayloads pi)[bi].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      0 < bun.slices.size ∧
      (bun.slices.getD 0 default).a = 0 ∧
      checkRawSliceMatchesBox bun (bun.slices.getD 0 default) box none = true ∧
      checkRawSliceC2PriceBoxGuard (bun.slices.getD 0 default) box = true := by
  unfold checkBoxedPeelFd at hChk
  cases hDec : decodePeelBundlePair fdIdx with
  | none => simp [hDec] at hChk
  | some tup =>
    rcases tup with ⟨pi', bi', rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hChk
    obtain ⟨hbi, hpi, hLoc', hdB, hdP, hB, hP⟩ := decodePeelBundlePair_unpack hDec
    have hEq := Option.some.inj (hLoc'.symm.trans hLoc)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hBC := hChk.2 box hMemB
    have hSz1 : bun.slices.size = 1 := hChk.1.1.1.1.1.1.2
    exact ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP,
      by omega, hChk.1.1.1.1.2, hBC.1, hBC.2⟩

private theorem unpack_fd174Header :
    ∃ (_h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
      (_h7P : 7 < (peelPotPayloads ⟨1, by decide⟩).size)
      (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice),
      (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun ∧
      (peelPotPayloads ⟨1, by decide⟩)[7].decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.kind = 101 ∧ bun.nTarget = 30 ∧ 0 < bun.slices.size ∧
      let sl := bun.slices.getD 0 default
      sl.B = 18 ∧ sl.K = 10 ∧ sl.d = 2 ∧ sl.e1 = 1 ∧ sl.a = 0 ∧ sl.e2 = 0 ∧
      sl.fLo = 0 ∧ sl.fHi = 0 ∧ sl.sMin = 0 ∧ sl.exactS = 0 ∧ sl.maxC2 = 1 ∧
      sl.gThrPrice = 3 ∧ sl.no00 = 0 ∧ sl.factoredC6 = 1 := by
  have hChk := d2Peel_5_slices_decoded_ok.2.2.2.2
  unfold checkFd174Header at hChk
  cases hDec : decodePeelBundlePair 174 with
  | none => simp [hDec] at hChk
  | some tup =>
    rcases tup with ⟨pi', bi', rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, beq_iff_eq, and_assoc] at hChk
    obtain ⟨hbi, hpi, hLoc', hdB, hdP, hB, hP⟩ := decodePeelBundlePair_unpack hDec
    have hEq := Option.some.inj (hLoc'.symm.trans d2PeelFd174Loc)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rcases hChk with ⟨hKind, hN, hSz, _, hB18, hK10, hD2, hE1, hA0, hE2, hFL, hFH,
      hSM, hEX, _, hC2, _, _, hGT, hN0, hFC, _⟩
    exact ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP,
      hKind, hN, by omega, hB18, hK10, hD2, hE1, hA0, hE2, hFL, hFH, hSM, hEX, hC2, hGT, hN0, hFC⟩

/-! ## Section 2: Finite `factoredC6 = 1` Single-Ear / Zero-Ear Cut-Word Checker -/

/-- Exact list of valid cut-bit words of length `g + 2` (window `[bPrev, b_0..., b_{g-1}, bNext]`)
with at most `e1` cut positions when `e1 ≤ 1` and `e2 = 0`:
`1` all-zero word for `e1 = 0`, and `g + 3` words (all-zero plus single cut at each index) for `e1 = 1`. -/
def singleModeCutWords (e1 g : Nat) : List (List Bool) :=
  if e1 == 0 then [List.replicate (g + 2) false]
  else List.replicate (g + 2) false ::
    (List.range (g + 2)).map fun k => (List.range (g + 2)).map fun i => decide (i = k)

theorem singleModeCutWords_length (e1 g : Nat) :
    (singleModeCutWords e1 g).length = if e1 == 0 then 1 else g + 3 := by
  unfold singleModeCutWords
  split_ifs <;> simp

private theorem mem_singleModeCutWords_of_count_le {e1 g : Nat} (he1 : e1 ≤ 1)
    (w : List Bool) (hlen : w.length = g + 2) (hcnt : w.count true ≤ e1) :
    w ∈ singleModeCutWords e1 g := by
  by_cases h0 : w.count true = 0
  · have hallF : ∀ b ∈ w, b = false := fun b hb => by
      cases b with
      | false => rfl
      | true =>
        have hpos : 0 < w.count true := List.count_pos_iff.mpr hb
        omega
    have hwEq : w = List.replicate (g + 2) false := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hmem : w[i] ∈ w := List.getElem_mem hi1
        simp [hallF _ hmem]
    unfold singleModeCutWords
    rw [hwEq]
    split_ifs <;> simp
  · have he1Eq : e1 = 1 := by omega
    have hcnt1 : w.count true = 1 := by omega
    have hmemT : true ∈ w := List.count_pos_iff.mp (by omega)
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hmemT
    have huniq : ∀ (i : Nat) (hi : i < w.length), w[i] = true → i = k := by
      intro i hi hwi
      by_contra hne
      have hpair : 2 ≤ w.count true := by
        have hsub : ∀ {xs : List Bool} {a b : Nat} (ha : a < xs.length) (hb : b < xs.length),
            a ≠ b → xs[a] = true → xs[b] = true → 2 ≤ xs.count true := by
          intro xs
          induction xs with
          | nil => intro a _ ha; cases ha
          | cons x xs ih =>
            intro a b ha hb hab hxa hxb
            cases a with
            | zero =>
              cases b with
              | zero => exact (hab rfl).elim
              | succ b' =>
                simp only [List.getElem_cons_zero] at hxa
                simp only [List.getElem_cons_succ] at hxb
                have hc : 1 ≤ xs.count true := List.count_pos_iff.mpr (hxb ▸ List.getElem_mem (by simpa using hb))
                rw [hxa, List.count_cons_self]
                omega
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_zero] at hxb
                simp only [List.getElem_cons_succ] at hxa
                have hc : 1 ≤ xs.count true := List.count_pos_iff.mpr (hxa ▸ List.getElem_mem (by simpa using ha))
                rw [hxb, List.count_cons_self]
                omega
              | succ b' =>
                simp only [List.getElem_cons_succ] at hxa hxb
                have hc := ih (by simpa using ha) (by simpa using hb) (by omega) hxa hxb
                cases x with
                | false =>
                  rw [List.count_cons_of_ne (by decide : false ≠ true)]
                  exact hc
                | true =>
                  rw [List.count_cons_self]
                  omega
        exact hsub hi hk hne hwi hwk
      omega
    have hwEq : w = (List.range (g + 2)).map (fun i => decide (i = k)) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        cases hwi : w[i] with
        | false =>
          have hne : i ≠ k := fun h => by subst h; rw [hwk] at hwi; cases hwi
          simp [hne]
        | true =>
          have heq : i = k := huniq i hi1 hwi
          simp [heq]
    unfold singleModeCutWords
    rw [he1Eq, hwEq]
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨k, by rw [← hlen]; exact hk, rfl⟩

/-- Explicit finite check verifying that `entries` retains a matching port entry
`(s1, s2, orient, gT, gM, pLi, pRi)` AND satisfies `env.c.halfNeg < fc6GetW` at every
step `t < gT + gM` for cut word `w` (explicitly rejecting lookup failures and filtered ports). -/
def checkFc6WordCovered (env : SliceEnv) (entries : List Fc6PortEntry)
    (s1 s2 : DPState) (orient : K4Ear2Orient) (gT gM : Nat) (w : List Bool) : Bool :=
  let g := gT + gM
  let pL : K4CutPair := (w.getD 0 false, w.getD 1 false)
  let pR : K4CutPair := (w.getD g false, w.getD (g + 1) false)
  let pLi := pairIdxOf env.c.pairs (cutPairToPair pL)
  let pRi := pairIdxOf env.c.pairs (cutPairToPair pR)
  entries.any fun ent =>
    decide (ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
      ent.pLi = pLi ∧ ent.pRi = pRi) &&
    (List.range g).all fun t =>
      decide (env.c.halfNeg < fc6GetW ent.edgeW t
        (if w.getD (t + 1) false then 1 else 0)
        (if w.getD t false then 1 else 0)
        (if w.getD (t + 2) false then 1 else 0)
        (env.c.halfNeg * 2))

/-- Check `checkFc6WordCovered` over every `(s1, s2, orient, gT, gM) ∈ ear2DomainItems env`
and every valid cut word in `singleModeCutWords env.c.e1 (gT + gM)`. -/
def checkFc6AllSingleModeWords (env : SliceEnv) (entries : List Fc6PortEntry) : Bool :=
  (ear2DomainItems env).all fun (s1, s2, orient, gT, gM) =>
    (singleModeCutWords env.c.e1 (gT + gM)).all (checkFc6WordCovered env entries s1 s2 orient gT gM)

private theorem finRotate_iterate_val' {n : Nat} (x : Fin n) :
    ∀ k : Nat, ((finRotate n)^[k] x).val = (x.val + k) % n := by
  intro k
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private theorem finRotate_iterate_inj {n : Nat} (x : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n)
    (heq : (finRotate n)^[a] x = (finRotate n)^[b] x) : a = b := by
  have hv := congrArg Fin.val heq
  rw [finRotate_iterate_val' x a, finRotate_iterate_val' x b] at hv
  have h1 : (x.val + a) % n = (x.val + b) % n := hv
  have hx := x.isLt
  by_cases hxa : x.val + a < n <;> by_cases hxb : x.val + b < n
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb] at h1; omega
  · have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hxa, hb'] at h1; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', Nat.mod_eq_of_lt hxb] at h1; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', hb'] at h1; omega

private theorem materializeFc6Certs_getD_halfNeg (env : SliceEnv) (entries : List Fc6PortEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    ((materializeFc6Certs env entries).getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
  unfold materializeFc6Certs
  have hlt : idx < (entries.map fun ent =>
      materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi).toArray.size := by
    simp [hidx]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp [materializeFc6Cert]

/-- **Kernel soundness theorem for `checkFc6AllSingleModeWords`**:
discharges `K4SliceParamBoundsA0.fc6_weights_ok` verbatim for any `a = 0, e2 = 0, e1 ≤ 1`
corridor decomposition whenever `checkFc6AllSingleModeWords env entries = true` and every
double pocket lies in `ear2DomainItems env` with `gT + gM + 2 ≤ cert.B0`. -/
theorem fc6_weights_ok_of_checkFc6AllSingleModeWords
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv} {pi1 : Array Int}
    {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (he1Le : env.c.e1 ≤ 1) (he2Z : env.c.e2 = 0) (haZ : env.c.a = 0)
    (hMaxC2 : env.c.maxC2 = true) (hFac : env.p.factoredC6 = 1)
    (hCheck : checkFc6AllSingleModeWords env entries = true)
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
        rw [finRotate_iterate_val' CD.bnds_start cert.B0, Nat.add_mod_right,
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
        Fin.ext (finRotate_iterate_inj basePos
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
    have hwMem : w ∈ singleModeCutWords env.c.e1 (gT + gM) :=
      mem_singleModeCutWords_of_count_le he1Le w hwLen hwCount
    have hCov := List.all_eq_true.mp (List.all_eq_true.mp hCheck _ hInDom) w hwMem
    unfold checkFc6WordCovered at hCov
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
        exact materializeFc6Certs_getD_halfNeg env entries hidx
      rw [hfcHalf, hEntAt]
      have hwMid : w.getD (t + 1) false = E.cutBit (fanB[t]'(hFanLen.symm ▸ ht)) := by
        rw [hwAt (t + 1) (by omega), hpos_succ, ← hFanB_eq t ht]
      have hwPrev : w.getD t false =
          if t == 0 then (cutPairAt E (CD.stepStartPos j)).1
          else (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false := by
        by_cases ht0 : t = 0
        · subst ht0; rw [hwAt 0 (by omega)]; rfl
        · have htBeq : (t == 0) = false := beq_false_of_ne ht0
          simp only [htBeq, Bool.false_eq_true, ↓reduceIte]
          rw [hwAt t (by omega), show t = (t - 1) + 1 by omega, hpos_succ, ← hFanB_eq (t - 1) (by omega),
            List.getD_eq_getElem _ _ (by simp [hFanLen]; omega), List.getElem_map]
          simp only [Nat.add_sub_cancel]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hKindEq])
      have hwNext : w.getD (t + 2) false =
          if t + 1 < gT + gM then
            (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false
          else (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 := by
        by_cases htN : t + 1 < gT + gM
        · simp only [htN, ↓reduceIte]
          rw [hwAt (t + 2) (by omega), show t + 2 = (t + 1) + 1 by omega, hpos_succ, ← hFanB_eq (t + 1) htN,
            List.getD_eq_getElem _ _ (by simp [hFanLen, htN]), List.getElem_map]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hKindEq])
        · have htEnd : t + 1 = gT + gM := by omega
          simp only [htN, ↓reduceIte, cutPairAt]
          rw [hwAt (t + 2) (by omega), show t + 2 = gT + gM + 1 by omega, hpos_succ, hEndEq]
      have hKdEq : ((fanB.map fun i => blockCutKind (E.blocks i)).getD t .ord).toNat =
          if w.getD (t + 1) false then 1 else 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hFanLen, ht]), List.getElem_map, hKindToNat, hwMid]
      have hbpEq : (if t == 0 then
            (if (cutPairAt E (CD.stepStartPos j)).1 then 1 else 0)
          else (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false then 1 else 0)) =
          if w.getD t false then 1 else 0 := by
        rw [hwPrev]; by_cases h0 : t = 0 <;> simp [h0]
      have hbnEq : (if t + 1 < gT + gM then
            (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false then 1 else 0)
          else (if (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 then 1 else 0)) =
          if w.getD (t + 2) false then 1 else 0 := by
        rw [hwNext]; by_cases hN : t + 1 < gT + gM <;> simp [hN]
      dsimp only
      rw [hKdEq, hbpEq, hbnEq]
      exact hWts t ht

/-! ## Section 3: Pure-Degree `fd[174]` Bridge (`singleEar_outer_fan_structure`) -/

/-- Zero-reindexing degree bridge for `hFd174`: converts
`3 ≤ physicalEffFan ... s` directly into the pure-degree disjunct of
`K4PocketGuardsAt.gThr_witness` via `TwoDeep.AutomatonSpec.singleEar_outer_fan_structure`. -/
theorem fd174_gThr_deg_witness
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hq0 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (he1 : singleEarCount D = 1)
    {cert : K4SliceCert} (ha0C : cert.a = 0) (hgThr : cert.gThrPrice = 3)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) :
    0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s) := by
  intro _
  right
  refine ⟨ha0C, ?_⟩
  obtain ⟨s, hsS, hsGe⟩ := hEff3
  let hCore := coreBlockCover_of_cover D hT ha0
  let hBnd := d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)
  let P := extractCentralPatchData D hT hCore
  let cd := extractSingleEarCutData D hT hCore P hBnd
  let idx := (exists_unique_rimIdx P hsS).choose
  have hidx : P.vertex idx = s := (exists_unique_rimIdx P hsS).choose_spec.1
  have hdegEq := (singleEar_outer_fan_structure D P cd idx).1
  rw [hidx] at hdegEq
  change 3 ≤ physicalEffFan D hT hCore hBnd s at hsGe
  have heffEq : physicalEffFan D hT hCore hBnd s =
      fanDegree D s + if s = cd.sCut then 1 else 0 := rfl
  refine ⟨s, hsS, ?_⟩
  change interiorNeighborCount D s + 1 + cert.gThrPrice ≤ siteDegree D s
  omega

/-- Direct `MatchesK4Family` + `K4PocketGuardsAt` constructor for `fd[174]` on `md[134]`
(`m=30, B=18, K=10, d=2, e1=1, e2=0, a=0, c1=0, c2=1`, `3 ≤ physicalEffFan`). -/
theorem fd174_matches_and_guards
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hq0 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (he1 : singleEarCount D = 1)
    (hm30 : D.m = 30) (hB18 : D.B = 18) (hd2 : deepCount D = 2)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s)
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot none = some env)
    (hKind101 : bun.kind = 101) (hN30 : bun.nTarget = 30)
    (hBS : sl.B = 18) (hKS : sl.K = 10) (hDS : sl.d = 2)
    (hE1S : sl.e1 = 1) (hAS : sl.a = 0) (hE2S : sl.e2 = 0)
    (hFLo : sl.fLo = 0) (hFHi : sl.fHi = 0) (hSMin : sl.sMin = 0) (hExS : sl.exactS = 0)
    (hMaxC2 : sl.maxC2 = 1) (hGThr : sl.gThrPrice = 3)
    (pi1 : Array Int) (entries : List Fc6PortEntry) :
    let cert := materializeK4SliceCert env pi1 entries
    MatchesK4Family D cert ∧
    K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D) := by
  intro cert
  obtain ⟨hwf, hbun, _, _, _, hBF, hB, hK, hd, he1c, ha, he2, hfLo, hfHi, hsMin,
    hexS, _, hmaxC2, hgThr, hnTgt⟩ := initSliceEnv_wf hcache hinit
  have hK10 : shellCount D = 10 := by
    have hs := site_decomposition D; omega
  have hddd0 : (dddFaces D).card = 0 := by
    rw [dddFaces_empty_of_deepCount_le_two D (by omega)]; simp
  have hKnd : cert.kind = .v4f := by
    have hk := hwf.kind_eq
    rw [hbun, hKind101] at hk
    simpa [cert, materializeK4SliceCert, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] using hk.symm
  have hMatch : MatchesK4Family D cert := {
    m_eq := by change D.m = env.c.nTarget; rw [hnTgt, hN30, hm30]
    BFull_eq := by change D.B = env.c.BFull; rw [hBF, hKind101, hBS, hB18]; rfl
    B_eq := by
      simp only [hKnd, reduceCtorEq, ↓reduceIte]
      change env.c.B = D.B; rw [hB, hBS, hB18]
    d_eq := by change deepCount D = env.c.d; rw [hd, hDS, hd2]
    e1_eq := by
      simp only [hKnd, reduceCtorEq, ↓reduceIte]
      change singleEarCount D = env.c.e1; rw [he1c, hE1S, he1]
    e2_eq := by change quadCapCount D = env.c.e2; rw [he2, hE2S, hq0]
    a_eq := by change attachedLeafCount D = env.c.a; rw [ha, hAS, ha0]
    K_eq := by change shellCount D = env.c.K + env.c.a; rw [hK, ha, hKS, hAS, hK10]
    f_ge := by change env.c.fLo ≤ (dddFaces D).card; rw [hfLo, hFLo, hddd0]
    f_le := by change (dddFaces D).card ≤ env.c.fHi; rw [hfHi, hFHi, hddd0]
    c2_zero := fun h _ => by
      change env.c.maxC2 = false at h; rw [hmaxC2, hMaxC2] at h; cases h
    c2_le_one := fun _ => by omega
  }
  have hGuards : K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D) := {
    sMin_le := by change env.c.sMin ≤ singlePocketCount D; rw [hsMin, hSMin]; omega
    exactS_eq := fun h => by
      change env.c.exactS = true at h
      rw [hexS, hExS] at h; cases h
    allowS1_false := fun _ => hc1
    c2_zero := fun h => hMatch.c2_zero h (by change env.c.a = 0; rw [ha, hAS])
    c2_le_one := hMatch.c2_le_one
    gThr_witness := fd174_gThr_deg_witness D hT hq0 ha0 he1
      (by change env.c.a = 0; rw [ha, hAS])
      (by change env.c.gThr = 3; rw [hgThr, hGThr]) hEff3
    c2_price_guard := fun _ h0 => by omega
  }
  exact ⟨hMatch, hGuards⟩

/-! ## Section 4: `D2PeelK4Hooks` & Master Export `d2PeelCallbacks_of_k4` -/

/-- Exact remaining upstream obligations needed to close all `5` `D2PeelCallbacks`
(`fd[149, 150, 181, 201, 174]`) on `D.m = 30, deepCount D = 2`.
Note:
- `hMultiDeep`, `hNonAdjD2M29`, and `hNoP3M29` are discharged unconditionally here (`D.m = 30, d = 2`).
- `fc6_weights_ok` inside `K4SliceParamBoundsA0` discharges directly from
  `fc6_weights_ok_of_checkFc6AllSingleModeWords` whenever `checkFc6AllSingleModeWords env entries = true`. -/
structure D2PeelK4Hooks where
  hK2 : VoronoiK2FastSound
  hShardOnlineOk : ∀ i : Fin 4,
    checkK4OnlineShardPayloads (nkK2Evaluator hK2)
      (peelBunPayloads i) (peelPotPayloads i) (peelHintPayload i) = true
  /-- Per-slice `a = 0` bounds for the `4` boxed peel slices (`fd[149, 150, 181, 201]`). -/
  hBoxedParams : ∀ (fdIdx : Nat) (_hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {pi : Fin 4} {bi : Nat} {cache : K2VerifiedCache}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (_hLoc : peelBundleLoc fdIdx = some (pi, bi))
    (_hbi : bi < (peelBunPayloads pi).size) (_hpi : bi < (peelPotPayloads pi).size)
    (_hdB : (peelBunPayloads pi)[bi].decode = some rawBun)
    (_hdP : (peelPotPayloads pi)[bi].decode = some rawPot)
    (_hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator hK2) env)
    (_hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (_hcache : K2CacheVerified (nkK2Evaluator hK2) cache)
    (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env = some entries)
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
        (neighbors D.center v ∩ survivingPureShell D ec.E).card ≤ 1)
    {box : DomainBox} (_hMem : extractDomainPoint D ∈ box)
    (_hBoxOk : (fdIdx = 149 → box = d2PeelBox149) ∧
              (fdIdx = 150 → box = d2PeelBox150) ∧
              (fdIdx = 181 → box = d2PeelBox181) ∧
              (fdIdx = 201 → box = d2PeelBox201A ∨ box = d2PeelBox201B))
    (_hPairOk : ∃ b : TwoDeepBridge D,
      let S := TwoDeepSectorData.ofBridge D b
      let pr := (min S.a0 S.a1, max S.a0 S.a1)
      (fdIdx = 149 → pr ∈ ([(2, 6), (3, 5)] : List (Nat × Nat))) ∧
      (fdIdx = 150 → pr ∈ ([(2, 7), (3, 6)] : List (Nat × Nat))) ∧
      (fdIdx = 181 → pr = (3, 6)) ∧
      (fdIdx = 201 → pr = (2, 6))),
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
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))
  /-- Per-slice `a = 0` bounds for `fd[174]` (`Part04[7]`, effective-fan route). -/
  hFd174Params : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cache : K2VerifiedCache}
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (_h7B : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
    (_h7P : 7 < (peelPotPayloads ⟨1, by decide⟩).size)
    (_hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
    (_hdP : (peelPotPayloads ⟨1, by decide⟩)[7].decode = some rawPot)
    (_hB : decodeK4RawBundle rawBun = some bun)
    (_hP : decodeK4Pot rawPot = some pots)
    (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry)
    (hwf : SliceEnvWF (nkK2Evaluator hK2) env)
    (_hinit : initSliceEnv cache bun (bun.slices.getD 0 default) (pots.getD 0 default) none = some env)
    (_hSlOk : checkK4OnlineSliceEnv env = true)
    (_hcache : K2CacheVerified (nkK2Evaluator hK2) cache)
    (_hEntSpec : env.c.maxC2 = true → env.p.factoredC6 = 1 → DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env = some entries)
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      (singlePocketCount D) (doublePocketCount D))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00 : (materializeK4SliceCert env pi1 entries).no00 = false)
    (_hc1 : singlePocketCount D = 0)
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
      hGuards.gThr_witness hConn hCoreE hWF hNoP3 (K4No00Guard.of_false hNo00)
    K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) ec.E env entries CDsub.val ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))

private theorem close_boxed_peel (hooks : D2PeelK4Hooks)
    {fdIdx : Nat} (hfd : fdIdx ∈ ([149, 150, 181, 201] : List Nat))
    {pi : Fin 4} {bi : Nat} (hLoc : peelBundleLoc fdIdx = some (pi, bi))
    {boxes : List DomainBox} {box : DomainBox}
    (hChk : checkBoxedPeelFd fdIdx boxes = true) (hMemB : box ∈ boxes)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (hMem : extractDomainPoint D ∈ box)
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
      (fdIdx = 201 → pr = (2, 6))) : False := by
  obtain ⟨hbi, hpi, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP, h0, ha0Sl, hBox, hC2⟩ :=
    unpack_boxedPeelFd hLoc hChk hMemB
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator hooks.hK2)
      (peelBunPayloads pi) (peelPotPayloads pi) (peelHintPayload pi) (hooks.hShardOnlineOk pi)
  exact k4_slice_payload_final_closed_a0 D hT (peelBunPayloads pi)[bi] (peelPotPayloads pi)[bi]
    hcache (hBunOk bi hbi hpi)
    (checkK4BundlePayloadAllGuards_of_shard (peelShard_allGuards_ok pi) hbi)
    hdB hdP hB hP 0 h0 box hBox hC2 hMem ha0Sl
    (fun h3 => by omega)
    (fun hm29 _ => by omega)
    (fun env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0 hNo00 hNoP3M29 =>
      hooks.hBoxedParams fdIdx hfd D hT hLoc hbi hpi hdB hdP hB hP
        env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0 hNo00 hNoP3M29
        hMem hBoxOk hPairOk)
    (fun _ _ _ _ _ _ _ hm29 => by omega)

private theorem close_fd174 (hooks : D2PeelK4Hooks)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hq0 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (he1 : singleEarCount D = 1)
    (hm30 : D.m = 30) (hB18 : D.B = 18) (hd2 : deepCount D = 2)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (hEff3 : ∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) :
    False := by
  let pi : Fin 4 := ⟨1, by decide⟩
  obtain ⟨h7B, h7P, rawBun, rawPot, bun, pots, hdB, hdP, hB, hP,
    hKind101, hN30, h0, hBS, hKS, hDS, hE1S, hAS, hE2S, hFLo, hFHi, hSMin, hExS,
    hMaxC2, hGThr, _, _⟩ := unpack_fd174Header
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    checkK4OnlineShardPayloads_bundle_ok (nkK2Evaluator hooks.hK2)
      (peelBunPayloads pi) (peelPotPayloads pi) (peelHintPayload pi) (hooks.hShardOnlineOk pi)
  exact k4_slice_payload_final_closed_a0_effFan D hT (peelBunPayloads pi)[7] (peelPotPayloads pi)[7]
    hcache (hBunOk 7 h7B h7P)
    (checkK4BundlePayloadAllGuards_of_shard (peelShard_allGuards_ok pi) h7B)
    hdB hdP hB hP 0 h0 hAS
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
      fd174_matches_and_guards D hT hq0 ha0 he1 hm30 hB18 hd2 hc1 hc2 hEff3
        hcache hinit hKind101 hN30 hBS hKS hDS hE1S hAS hE2S hFLo hFHi hSMin hExS
        hMaxC2 hGThr pi1 entries)
    (fun env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0' hNo00 hNoP3M29 =>
      hooks.hFd174Params D hT h7B h7P hdB hdP hB hP
        env pi1 entries hwf hinit hSlOk hcache' hEntSpec hchk hMatch hGuards hConn ha0' hNo00 hc1 hNoP3M29)
    (fun _ _ _ _ _ _ _ hm29 => by omega)

/-- **Master `TwoDeep.Dispatch.D2PeelCallbacks` constructor**: closes all `5` peeled callbacks
(`hFd149`, `hFd150`, `hFd181`, `hFd201`, `hFd174`) directly via `FlowDuality.DispatchTable` and
`FlowDuality.FrontendExclusion` for `TwoDeep.Dispatch`. -/
theorem d2PeelCallbacks_of_k4 (hooks : D2PeelK4Hooks) : D2PeelCallbacks where
  hFd149 := fun D hT hm30 hB18 hd2 he1 hq0 ha0 hc1 hc2 hgC hgT b hPr => by
    by_cases hEff3 : ∃ s ∈ ShellSites D,
        3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s
    · exact close_fd174 hooks D hT hq0 ha0 he1 hm30 hB18 hd2 hc1 hc2 hEff3
    · have hK10 : shellCount D = 10 := by have := site_decomposition D; omega
      have hf0 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D = 0 :=
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
      have hMem : extractDomainPoint D ∈ d2PeelBox149 := by
        simp [d2PeelBox149, mkPeelBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.mem,
          extractDomainPoint, hm30, hB18, hK10, hd2,
          he1, hq0, ha0, hc1, hc2, hf0]; cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp <;> omega
      exact close_boxed_peel hooks (by simp) d2PeelFd149Loc d2Peel_5_slices_decoded_ok.1 (by simp)
        D hT hm30 hd2 hMem
        ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        ⟨b, fun _ => hPr, fun h => by omega, fun h => by omega, fun h => by omega⟩
  hFd150 := fun D hT hm30 hB17 hd2 he1 hq0 ha0 hc1 hc2 hgC hgT b hPr => by
    have hK11 : shellCount D = 11 := by have := site_decomposition D; omega
    have hf0 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D = 0 :=
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    have hMem : extractDomainPoint D ∈ d2PeelBox150 := by
      simp [d2PeelBox150, mkPeelBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff,
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.mem,
        extractDomainPoint, hm30, hB17, hK11, hd2,
        he1, hq0, ha0, hc1, hc2, hgC, hgT, hf0]; cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp
    exact close_boxed_peel hooks (by simp) d2PeelFd150Loc d2Peel_5_slices_decoded_ok.2.1 (by simp)
      D hT hm30 hd2 hMem
      ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
      ⟨b, fun h => by omega, fun _ => hPr, fun h => by omega, fun h => by omega⟩
  hFd181 := fun D hT hm30 hB18 hd2 he1 hq0 ha0 hc1 hc2 hgC hgT b hPr => by
    have hK10 : shellCount D = 10 := by have := site_decomposition D; omega
    have hf0 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D = 0 :=
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    have hMem : extractDomainPoint D ∈ d2PeelBox181 := by
      simp [d2PeelBox181, mkPeelBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff,
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.mem,
        extractDomainPoint, hm30, hB18, hK10, hd2,
        he1, hq0, ha0, hc1, hc2, hgT, hf0]; cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp <;> omega
    exact close_boxed_peel hooks (by simp) d2PeelFd181Loc d2Peel_5_slices_decoded_ok.2.2.1 (by simp)
      D hT hm30 hd2 hMem
      ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
      ⟨b, fun h => by omega, fun h => by omega, fun _ => hPr, fun h => by omega⟩
  hFd201 := fun D hT hm30 hB17 hd2 he1 hq0 ha0 hc1 hc2 hgC hgTLo hgTHi hgOr b hPr => by
    have hK11 : shellCount D = 11 := by have := site_decomposition D; omega
    have hf0 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D = 0 :=
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)
    by_cases hgC3 : maxCoreFanDegree D = 3
    · have hMem : extractDomainPoint D ∈ d2PeelBox201A := by
        simp [d2PeelBox201A, mkPeelBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.mem,
          extractDomainPoint, hm30, hB17, hK11, hd2,
          he1, hq0, ha0, hc1, hc2, hgC3, hf0]; cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp <;> omega
      exact close_boxed_peel hooks (by simp) d2PeelFd201Loc d2Peel_5_slices_decoded_ok.2.2.2.1 (by simp)
        D hT hm30 hd2 hMem
        ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inl rfl⟩
        ⟨b, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hPr⟩
    · have hgT3 : maxTipFanDegree D = 3 := hgOr.resolve_left hgC3
      have hMem : extractDomainPoint D ∈ d2PeelBox201B := by
        simp [d2PeelBox201B, mkPeelBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.mem,
          extractDomainPoint, hm30, hB17, hK11, hd2,
          he1, hq0, ha0, hc1, hc2, hgT3, hf0]; cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp <;> omega
      exact close_boxed_peel hooks (by simp) d2PeelFd201Loc d2Peel_5_slices_decoded_ok.2.2.2.1 (by simp)
        D hT hm30 hd2 hMem
        ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inr rfl⟩
        ⟨b, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hPr⟩
  hFd174 := fun D hT hq0 ha0 he1 hm30 hB18 hd2 hc1 hc2 _ _ hEff3 =>
    close_fd174 hooks D hT hq0 ha0 he1 hm30 hB18 hd2 hc1 hc2 hEff3

end

end DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices
