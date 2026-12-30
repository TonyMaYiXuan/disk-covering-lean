module

public import DiskCovering.N30.Lower.Residual.TwoDeep.OracleExclusion
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Compact, clean `d = 2` (`k3TwoDeep`) residual assembly module closing all `12`
`k3TwoDeep` cells (`24` sub-boxes) in `ActivePartitionTable.actualActivePartitionCerts`
and matching `CoveragePartition.KernelDispatch.refuteK3TwoDeep` identically.

Design invariants:
- Imports no `SectorDP.Part00..07` shards and executes no `native_decide`
  (shard evaluations live in a separate `Bridges.NativeSectorDPFull` wired straight into
  `D2SectorGuards` via `checkK302PayloadFullTight d2Oracle`).
- Uses `Oracles.FastInstances.voronoiK2SectorSound` directly to instantiate `d2Oracle`.
- Discharges all `11` `e1 = 0` cells (`23` sub-boxes, `59` bundles, all mirror-only
  pairs, and all `13` `d2Split33` pairs / `33` bundles / `1,551` canonical buckets)
  directly via `D2OracleComplete.d2_full_dichotomy_final_closed`.
- Discharges the single `e1 = 1` cell (`md[134]`, `B = 18, c2 = 1, c1 = 0, gCore ≤ 2`)
  directly on `physicalEffFan ≤ 2` via `d2_bundle_e1_effFan_closed` (avoiding the
  unsatisfiable `maxCoreFanDegree + 1 ≤ 2` weakening in `d2_bundle_final_closed`),
  leaving only the genuinely outside `fanDegree cd.sCut = 2` (`physicalEffFan = 3`)
  slice in `D2PeelCallbacks.hFd174`.
- Exposes explicit peeled `K4` callbacks (`D2PeelCallbacks`: `hFd149`, `hFd150`,
  `hFd181`, `hFd201`, plus `hFd174`) for the `4` `corePeelTable` sub-boxes that
  strictly complement `d2BundleTable[5, 59, 7, 57..58]`.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (dualFaceWeight dualBoundaryWeight ownerPrev)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites pureShellSites deepShellSites shellBoundaryEdges fanDegree
   singleEarCount quadCapCount attachedLeafCount singlePocketCount doublePocketCount
   RegimeD2 boundaryEdgeFace siteDegree DeepSites)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval RegimeSet DomainBox maxCoreFanDegree maxTipFanDegree extractDomainPoint)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D2BundleSpec d2BundleTable d2BundleTable_summary_ok
   d2Split33Table selectOwned actualActivePartitionCerts)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (pureShell_pocket_conservation_of_cover deep_star_deg_cap_unconditional_of_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (CoreBlockCover)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier (blockEarDelta IsSubseq checkD2BundlePartition)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (TwoDeepSectorData enumerateD2Buckets PhysicalD2SectorLayout evalD2StepReal
   evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2OuterBoundaryRegime extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces
   extractSingleEarCutData physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2GeneratedTransitionsContain D2OracleMatchesPhysical)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2EndState physGNxt0 physCh0 physGNxt1 physCh1 physicalEffFan
   extractStepRimData0 extractStepRimData1 physSingleEarCutPos physStepChoice
   walkNode walkStepSpec walkPrefixL walkPrefixE
   buildD2PortFanSpec buildD2BaseSddFaces buildD2BasePiAngleNum buildD2SooFan_spec
   walkNode_invariants_and_admissible walkNode_prevO_eq d2_physical_telescoping_partition_of_data
   d2XyOn M0Q activeGamEntries gamEq8CoeffsQ gamFracQ)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline (OnlineK2Oracle array_getD_eq_getElem)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (K302FullCert decodeK302FullCert D2RawTrans D2BuilderStateExt
   buildOneBucket302 ceilRatS64_ge mkCheckedBucketDP302
   shiftBucketDP shiftSectorTrans d2_k2Oracle302_of_cover K302VerifiedBundle
   defaultBucketDP)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (regimeD2_of_m30_d2 toCovBucket ofCovBucket
   pureShellSites_eq_singlePocketSites_of_c2_zero
   reflectBoundaryEquiv reflectEdgeEquiv reflectFaceEquiv
   reflectBoundaryEquiv_prev reflectBoundaryEquiv_next reflectBoundaryEquiv_owner
   reflectFaceEquiv_val reflectCover_ShellSites reflectCover_isSingleEar_iff
   reflectCover_boundaryEdgeFace reflectCover_fanDegree
   optReflectCover optReflectCover_residualTarget optReflectCover_m optReflectCover_B
   optReflectCover_deepCount optReflectCover_attachedLeafCount
   optReflectCover_singlePocketCount optReflectCover_doublePocketCount
   optReflectCover_pockets optReflectCover_d2OuterBoundaryRegime
   exists_reflected_canonical_gX_le_gY)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
  (twoDeepBridge_of_cover d2OuterBoundaryRegime_of_quadCap_zero K302StrongBundle)
open DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment
open DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
open DiskCovering.N30.Lower.Residual.TwoDeep.OracleExclusion
open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Concrete `d2Oracle`, `D2BundleGuard`, and `D2PeelCallbacks` -/

/-- Zero-premise online K2 oracle instantiated directly from `Oracles.FastInstances`. -/
def d2Oracle : OnlineK2Oracle :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.toOnlineK2Oracle DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2SectorSound

/-- Exact verified bundle contract for slot `spec = d2BundleTable[bi]`, matching
`TwoDeep.OracleCore.checkK302PayloadFullTight d2Oracle` plus decoded header,
`aPairs`, and `exclBkts` alignment (plugged directly from `Bridges.NativeSectorDPFull`
and `Bridges.NativeSectorDPFull`). -/
def D2BundleGuard (spec : D2BundleSpec) : Prop :=
  ∃ (payload : Payload) (data : Array Int) (cert : K302FullCert),
    checkK302PayloadFullTight d2Oracle payload = true ∧
    payload.decode = some data ∧
    decodeK302FullCert data = some cert ∧
    cert.hd.nTarget = 30 ∧
    cert.hd.B = spec.B ∧
    cert.hd.e1f = spec.e1 ∧
    cert.hd.gmc = spec.gMax ∧
    cert.hd.gmt = spec.s1GMax ∧
    cert.hd.gmm = spec.gMinMax ∧
    cert.hd.ac4 = (spec.allowC4 != 0) ∧
    cert.hd.ac6 = (spec.allowC6 != 0) ∧
    (∀ p ∈ spec.aPairs, p ∈ cert.aPairs.toList) ∧
    (spec.isMirrorOnlyExcl = false → spec.isCanonicalSplit = false → cert.exclBkts = []) ∧
    (spec.isMirrorOnlyExcl = true →
      ∀ b ∈ cert.exclBkts, (toCovBucket b).isCanonical = false) ∧
    (∀ sp ∈ d2Split33Table, ∀ p < sp.bundleIdxs.length,
      sp.bundleIdxs.getD p 0 = spec.bundleIdx →
      ∀ b ∈ selectOwned (DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumCanonByL sp.a0 sp.a1) sp.owners p,
        ofCovBucket b ∉ cert.exclBkts)

/-- All `60` `SectorDP` bundle guards indexed by `ActivePartitionTable.d2BundleTable`. -/
abbrev D2SectorGuards : Prop :=
  ∀ bi (hbi : bi < 60),
    D2BundleGuard (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi))

/-- Exact `K4` peeled-slice callbacks needed alongside `D2SectorGuards` across the
`12` `k3TwoDeep` cells (`corePeelTable` bundles `149, 150, 181, 201`, plus the
excised-`g_eff = 3` slice of `fd[174]` on `md[134]`). -/
structure D2PeelCallbacks : Prop where
  /-- `fd[149]` on `md[134]` (`B=18, d=2, e1=1, c2=1, c1=0, gCore≤2, gTip=0`, `g_eff ≤ 2`). -/
  hFd149 : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    D.m = 30 → D.B = 18 → deepCount D = 2 →
    singleEarCount D = 1 → quadCapCount D = 0 → attachedLeafCount D = 0 →
    singlePocketCount D = 0 → doublePocketCount D = 1 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    ∀ (b : TwoDeepBridge D),
      let S := TwoDeepSectorData.ofBridge D b
      (min S.a0 S.a1, max S.a0 S.a1) ∈ ([(2, 6), (3, 5)] : List (Nat × Nat)) → False
  /-- `fd[150]` on `md[63]` (`B=17, d=2, e1=0, c2=1, c1=0, gCore=3, gTip=0`). -/
  hFd150 : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    D.m = 30 → D.B = 17 → deepCount D = 2 →
    singleEarCount D = 0 → quadCapCount D = 0 → attachedLeafCount D = 0 →
    singlePocketCount D = 0 → doublePocketCount D = 1 →
    maxCoreFanDegree D = 3 → maxTipFanDegree D = 0 →
    ∀ (b : TwoDeepBridge D),
      let S := TwoDeepSectorData.ofBridge D b
      (min S.a0 S.a1, max S.a0 S.a1) ∈ ([(2, 7), (3, 6)] : List (Nat × Nat)) → False
  /-- `fd[181]` on `md[124]` (`B=18, d=2, e1=0, c2=0, c1=1, gCore≤4, gTip=4`). -/
  hFd181 : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    D.m = 30 → D.B = 18 → deepCount D = 2 →
    singleEarCount D = 0 → quadCapCount D = 0 → attachedLeafCount D = 0 →
    singlePocketCount D = 1 → doublePocketCount D = 0 →
    maxCoreFanDegree D ≤ 4 → maxTipFanDegree D = 4 →
    ∀ (b : TwoDeepBridge D),
      let S := TwoDeepSectorData.ofBridge D b
      (min S.a0 S.a1, max S.a0 S.a1) = (3, 6) → False
  /-- `fd[201]` on `md[64]` (`B=17, d=2, e1=0, c2=1, c1=1`, `max(gCore, gTip) = 3`). -/
  hFd201 : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    D.m = 30 → D.B = 17 → deepCount D = 2 →
    singleEarCount D = 0 → quadCapCount D = 0 → attachedLeafCount D = 0 →
    singlePocketCount D = 1 → doublePocketCount D = 1 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (maxCoreFanDegree D = 3 ∨ maxTipFanDegree D = 3) →
    ∀ (b : TwoDeepBridge D),
      let S := TwoDeepSectorData.ofBridge D b
      (min S.a0 S.a1, max S.a0 S.a1) = (2, 6) → False
  /-- `fd[174]` boundary mismatch on `md[134]`: raw `maxCoreFanDegree D ≤ 2` while
  `physicalEffFan cd.sCut = fanDegree cd.sCut + 1 = 3` (outside `b18_e1_p44_k302`). -/
  hFd174 : ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hq0 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (he1 : singleEarCount D = 1),
    D.m = 30 → D.B = 18 → deepCount D = 2 →
    singlePocketCount D = 0 → doublePocketCount D = 1 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    (∃ s ∈ ShellSites D,
      3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s) →
    False

/-! ## Section 2: Exact `24`-Sub-Box `k3TwoDeep` Catalog Verified by `decide +kernel` -/

def mkD2Box (B K e1 c1Lo c1Hi c2 gCLo gCHi gTLo gTHi : Int) : DomainBox :=
  { m := IntInterval.point 30
    B := IntInterval.point B
    K := IntInterval.point K
    d := IntInterval.point 2
    e1 := IntInterval.point e1
    e2 := IntInterval.point 0
    a := IntInterval.point 0
    c1 := ⟨c1Lo, c1Hi⟩
    c2 := IntInterval.point c2
    gCore := ⟨gCLo, gCHi⟩
    gTip := ⟨gTLo, gTHi⟩
    f := IntInterval.point 0
    regime := RegimeSet.all }

/-- Exact `24` `k3TwoDeep` sub-boxes appearing across the `12` `d = 2` cells in
`ActivePartitionTable.actualActivePartitionCerts`. -/
def expectedK3TwoDeepBoxes : List DomainBox := [
  mkD2Box 16 12 0 0 0 1 0 2 0 0, -- md[16]
  mkD2Box 16 12 0 1 1 1 0 2 1 2, -- md[17]
  mkD2Box 17 11 0 0 0 0 0 2 0 0, -- md[60]
  mkD2Box 17 11 0 1 1 0 0 2 1 2, -- md[61]
  mkD2Box 17 11 0 1 1 0 3 3 1 3, -- md[61]
  mkD2Box 17 11 0 1 1 0 0 2 3 3, -- md[61]
  mkD2Box 17 11 0 2 5 0 0 2 1 2, -- md[62]
  mkD2Box 17 11 0 2 5 0 3 3 1 3, -- md[62]
  mkD2Box 17 11 0 2 5 0 0 2 3 3, -- md[62]
  mkD2Box 17 11 0 0 0 1 0 2 0 0, -- md[63]
  mkD2Box 17 11 0 0 0 1 3 3 0 0, -- md[63]
  mkD2Box 17 11 0 1 1 1 0 2 1 2, -- md[64]
  mkD2Box 17 11 0 1 1 1 3 3 1 3, -- md[64]
  mkD2Box 17 11 0 1 1 1 0 2 3 3, -- md[64]
  mkD2Box 18 10 0 0 0 0 0 3 0 0, -- md[123]
  mkD2Box 18 10 0 1 1 0 0 2 1 2, -- md[124]
  mkD2Box 18 10 0 1 1 0 3 4 1 3, -- md[124]
  mkD2Box 18 10 0 1 1 0 0 2 3 3, -- md[124]
  mkD2Box 18 10 0 1 1 0 0 4 4 4, -- md[124]
  mkD2Box 18 10 0 2 5 0 0 2 1 2, -- md[125]
  mkD2Box 18 10 0 2 5 0 3 3 1 3, -- md[125]
  mkD2Box 18 10 0 2 5 0 0 2 3 3, -- md[125]
  mkD2Box 18 10 0 0 0 1 0 3 0 0, -- md[126]
  mkD2Box 18 10 1 0 0 1 0 2 0 0  -- md[134]
]

/-- Every `.k3TwoDeep` sub-box inside `actualActivePartitionCerts` lies in
`expectedK3TwoDeepBoxes`. -/
def checkAllK3TwoDeepBoxesListed : Bool :=
  actualActivePartitionCerts.all fun cert =>
    cert.subBoxes.all fun sb =>
      if sb.2 == .k3TwoDeep then expectedK3TwoDeepBoxes.contains sb.1 else true

theorem allK3TwoDeepBoxes_listed_ok : checkAllK3TwoDeepBoxesListed = true := by
  decide +kernel

/-! ## Section 3: Exact `e1 = 1` `physicalEffFan` Closure (`md[134]`) -/

private lemma reflectCover_sCut_eq {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hBnd : D2OuterBoundaryRegime D true) :
    let D' := optReflectCover true D
    let hT' := optReflectCover_residualTarget true D hT
    let hCore := coreBlockCover_of_cover D hT ha0
    let hCore' := coreBlockCover_of_cover D' hT' ((optReflectCover_attachedLeafCount true D hT.1).trans ha0)
    let hBnd' := optReflectCover_d2OuterBoundaryRegime true D hT.1 hBnd
    let P := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.extractCentralPatchData D hT hCore
    let P' := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.extractCentralPatchData D' hT' hCore'
    (extractSingleEarCutData D' hT' hCore' P' hBnd').sCut =
      (extractSingleEarCutData D hT hCore P hBnd).sCut := by
  intro D' hT' hCore hCore' hBnd' P P'
  let cd := extractSingleEarCutData D hT hCore P hBnd
  let cd' := extractSingleEarCutData D' hT' hCore' P' hBnd'
  have hkEar' : cd'.kEar = reflectBoundaryEquiv D cd.kEar := by
    have hS' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D' (reflectBoundaryEquiv D cd.kEar) :=
      (reflectCover_isSingleEar_iff D hT.1 cd.kEar).mpr cd.isSingle
    have h2 : reflectBoundaryEquiv D cd.kEar ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D' :=
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges_subset_ooo D' hS'.1)
        (by rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.earOwnedEdges_of_isSingleEar D' hS']; simp)
    have hNotNext : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D'
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D' cd'.kEar) := fun hraw => by
      have hnn := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D' hraw
      rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at hnn
      exact hnn cd'.isSingle.1
    rw [cd'.ooo_eq, Finset.mem_insert, Finset.mem_singleton] at h2
    exact (h2.resolve_left fun hEq => hNotNext (hEq ▸ hS'.1)).symm
  have hEarVal : cd'.fEar.val = cd.fEar.val := by
    have hKeq : cd'.kEar = reflectEdgeEquiv D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D cd.kEar) := by
      rw [hkEar']
      change reflectBoundaryEquiv D cd.kEar =
        reflectBoundaryEquiv D (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D cd.kEar))
      rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
    rw [cd'.fEar_eq, hKeq, reflectCover_boundaryEdgeFace D hT.1]
    have hprev : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D cd.kEar) =
        boundaryEdgeFace D cd.kEar := cd.isSingle.1
    rw [cd.fEar_eq, hprev]
  have hBackVal : cd'.fBack.val = cd.fBack.val := by
    have hoP' : D'.boundary.owner cd'.kPrev = D.boundary.owner cd.kNext := by
      rw [cd'.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, hkEar',
        reflectBoundaryEquiv_prev D hT.1 cd.kEar, reflectBoundaryEquiv_owner, cd.kNext_eq]
    have hoN' : D'.boundary.owner cd'.kNext = D.boundary.owner cd.kPrev := by
      rw [cd'.kNext_eq, hkEar', reflectBoundaryEquiv_next D hT.1 cd.kEar,
        reflectBoundaryEquiv_owner, cd.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]
    have hne_f : reflectFaceEquiv D cd.fBack ≠ cd'.fEar := fun h => by
      have hv := congrArg Subtype.val h
      rw [reflectFaceEquiv_val, hEarVal] at hv
      exact cd.fBack_ne_fEar (Subtype.ext hv)
    have hnePN' : D'.boundary.owner cd'.kPrev ≠ D'.boundary.owner cd'.kNext := by
      intro hEq
      have hCard3 : cd'.fBack.val.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp cd'.fBack.property).1).2
      rw [cd'.fBack_val, hEq] at hCard3
      have hle : ({D'.boundary.owner cd'.kNext, D'.boundary.owner cd'.kNext, cd'.sCut} :
          Finset (Fin D'.m)).card ≤ 2 := by
        have : ({D'.boundary.owner cd'.kNext, D'.boundary.owner cd'.kNext, cd'.sCut} :
            Finset (Fin D'.m)) = {D'.boundary.owner cd'.kNext, cd'.sCut} := by ext x; simp
        rw [this]; exact Finset.card_le_two
      omega
    have hpair_le := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two
      D'.normalizedCover (Finset.univ : Finset (Fin D'.m)) hnePN'
    have hfEarVal' : cd'.fEar.val =
        {D'.boundary.owner cd'.kPrev, D'.boundary.owner cd'.kEar, D'.boundary.owner cd'.kNext} := by
      rw [cd'.fEar_eq, cd'.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, cd'.kNext_eq]
      exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D' cd'.isSingle.1
    let PF := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D'.center
      Finset.univ (D'.boundary.owner cd'.kPrev) (D'.boundary.owner cd'.kNext)
    have hm1 : cd'.fEar ∈ PF := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
       by rw [hfEarVal']; simp, by rw [hfEarVal']; simp⟩
    have hm2 : cd'.fBack ∈ PF := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
       by rw [cd'.fBack_val]; simp, by rw [cd'.fBack_val]; simp⟩
    have hm3 : reflectFaceEquiv D cd.fBack ∈ PF := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
       by rw [reflectFaceEquiv_val, hoP', cd.fBack_val]; simp,
       by rw [reflectFaceEquiv_val, hoN', cd.fBack_val]; simp⟩
    have hsub : ({cd'.fEar, cd'.fBack} : Finset D'.Face) ⊆ PF := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have heqPF : PF = {cd'.fEar, cd'.fBack} :=
      (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair cd'.fBack_ne_fEar.symm]; exact hpair_le)).symm
    rw [heqPF, Finset.mem_insert, Finset.mem_singleton] at hm3
    simpa only [reflectFaceEquiv_val] using (congrArg Subtype.val (hm3.resolve_left hne_f)).symm
  have hmem : cd'.sCut ∈ cd.fBack.val := by rw [← hBackVal, cd'.fBack_val]; simp
  rw [cd.fBack_val, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hsS : cd'.sCut ∈ ShellSites D := by rw [← reflectCover_ShellSites]; exact cd'.sCut_shell
  have hne1 : cd'.sCut ≠ D.boundary.owner cd.kPrev := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_boundary_shell D)
      ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mpr ⟨cd.kPrev, rfl⟩) (h ▸ hsS)
  have hne2 : cd'.sCut ≠ D.boundary.owner cd.kNext := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_boundary_shell D)
      ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mpr ⟨cd.kNext, rfl⟩) (h ▸ hsS)
  exact (hmem.resolve_left hne1).resolve_left hne2

private lemma optReflectCover_physicalEffFan_true_le (isR : Bool)
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hBnd : D2OuterBoundaryRegime D true)
    {g : Nat} (hg : ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0) hBnd s ≤ g) :
    ∀ s ∈ ShellSites (optReflectCover isR D),
      physicalEffFan (optReflectCover isR D) (optReflectCover_residualTarget isR D hT)
        (coreBlockCover_of_cover (optReflectCover isR D) (optReflectCover_residualTarget isR D hT)
          ((optReflectCover_attachedLeafCount isR D hT.1).trans ha0))
        (optReflectCover_d2OuterBoundaryRegime isR D hT.1 hBnd) s ≤ g := by
  cases isR with
  | false => exact hg
  | true =>
    intro s hs
    have hsD : s ∈ ShellSites D := by rw [← reflectCover_ShellSites D]; exact hs
    have hCut := reflectCover_sCut_eq hT ha0 hBnd
    have hEq : physicalEffFan (optReflectCover true D) (optReflectCover_residualTarget true D hT)
        (coreBlockCover_of_cover (optReflectCover true D) (optReflectCover_residualTarget true D hT)
          ((optReflectCover_attachedLeafCount true D hT.1).trans ha0))
        (optReflectCover_d2OuterBoundaryRegime true D hT.1 hBnd) s =
        physicalEffFan D hT (coreBlockCover_of_cover D hT ha0) hBnd s := by
      unfold physicalEffFan; dsimp only
      rw [hCut, reflectCover_fanDegree D hT.1 s]
    exact (le_of_eq hEq).trans (hg s hsD)

set_option maxHeartbeats 600000 in
private theorem bkt_om_e1_effFan
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D}
    {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card}
    {hBnd : D2OuterBoundaryRegime D true}
    {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
    {bi : Nat} (hbi : bi < cert.activeBkts.size) (hSV : StrongVerifiedSpec sb vb)
    (hAux : checkK302AuxGuardsTight cert = true)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : (cert.hd.e1f != 0) = true)
    (hBktEq : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket =
      (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket)
    (hgC : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmc)
    (hgT : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hGmm0 : cert.hd.gmm = 0) :
    let tr := extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
    let dp := vb.unifiedCert.bucketDPs.getD bi defaultBucketDP
    ∃ auto : D2GeneratedTransitionsContain vb.unifiedCert dp tr,
      Nonempty (D2OracleMatchesPhysical D vb.unifiedCert dp tr auto) := by
  let tr := extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
  let dp := vb.unifiedCert.bucketDPs.getD bi defaultBucketDP
  let b := bktAt cert bi
  let P := patchOf D hT hCore
  let L := tr.layout
  let g0 := extractStepGeo0 S hCore hPockets
  let g1 := extractStepGeo1 S hCore hPockets
  let eff := physicalEffFan D hT hCore hBnd
  let gn0 := physGNxt0 D hT S hCore hBnd
  let gn1 := physGNxt1 D hT S hCore hBnd
  let ch0 := physCh0 D hT S hCore hPockets hBnd
  let ch1 := physCh1 D hT S hCore hPockets hBnd
  let uc := vb.unifiedCert
  have hBL : b = L.toBucket := (vb.bucketDPs_bucket bi hbi).symm.trans hBktEq
  obtain ⟨hEX, hEY, hWL0, hWL1, hE0E, hE1E⟩ :=
    _eff_eq (D := D) (hT := hT) (hReg := hReg) (S := S) (hCore := hCore)
      (hPockets := hPockets) (hBnd := hBnd)
  have hPX0 : eff bridge.pX = b.gX := hEX.trans (by rw [hBL]; rfl)
  have hPY0 : eff bridge.pY = b.gY := hEY.trans (by rw [hBL]; rfl)
  have hPL0 : walkPrefixL S.a0 gn0 ch0 S.a0 = b.L0 := hWL0.trans (by rw [hBL]; rfl)
  have hPL1 : walkPrefixL S.a1 gn1 ch1 S.a1 = b.L1 := hWL1.trans (by rw [hBL]; rfl)
  have ha0E : S.a0 = b.a0 := by rw [hBL]; rfl
  have ha1E : S.a1 = b.a1 := by rw [hBL]; rfl
  have hET : (pureShellSites D).card = cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1 := by
    have := S.shellCount_eq_core_add_pure; have := hReg.2.2.2; omega
  have hKV : ∀ {u v : Fin D.m} {fD : D.Face} (g : DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.D2StepGeometry D u v fD)
      (rm : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2StepRimData D P u v fD g),
      match physStepChoice rm eff with
      | .c2 => True
      | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt
      | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt := fun g rm => by
    unfold physStepChoice
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      have h4 := g.c4_spec hk; have r4 := rm.c4_rim hk
      exact ⟨by cases h : cert.hd.ac4 <;>
        [exact absurd (hC4 h) (Finset.card_pos.mpr ⟨g.oppApex, h4.1⟩).ne'; rfl],
        r4.1 ▸ DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.singlePocket_effFan_ge_one D hT S hCore hBnd h4.1,
        hgT rm.tipA (r4.1 ▸ (Finset.mem_filter.mp h4.1).1)⟩
    | c6 d =>
      obtain ⟨w', _, _, _, hD, _⟩ := g.c6_spec d hk; have r6 := rm.c6_rim d hk
      exact ⟨by cases h : cert.hd.ac6 <;>
        [exact absurd (hC6 h) (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hD⟩).ne'; rfl],
        hgT rm.tipA r6.1, hgT rm.tipB r6.2.1⟩
  have hGE0 : gn0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b.gY := by
    change eff (S.core0 (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ) = b.gY
    rw [show (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ =
        ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext (by dsimp; have := S.a0_ge_two; omega),
      S.core0_end]; exact hPY0
  have hGE1 : gn1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b.gX := by
    change eff (S.core1 (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ) = b.gX
    rw [show (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ =
        ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext (by dsimp; have := S.a1_ge_two; omega),
      S.core1_end]; exact hPX0
  have hGI0 : ∀ r : Fin S.a0, r.val + 1 < S.a0 → gn0 r ≤ cert.hd.gmc := fun r _ =>
    hgC _ (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
  have hGI1 : ∀ r : Fin S.a1, r.val + 1 < S.a1 → gn1 r ≤ cert.hd.gmc := fun r _ =>
    hgC _ (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
  have hPC : (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).pockets0.card +
      (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).pockets1.card =
      (pureShellSites D).card := by
    change L.pockets0.card + L.pockets1.card = (pureShellSites D).card
    rw [← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union]
  have hW0 : walkPrefixE S.a0 ch0 S.a0 ≤ cert.hd.K - b.a0 - b.a1 := by
    have h1 := sb.hd_sum; rw [hE0E, ← ha0E, ← ha1E]; omega
  have hW1 : walkPrefixE S.a1 ch1 S.a1 ≤ cert.hd.K - b.a0 - b.a1 := by
    have h1 := sb.hd_sum; rw [hE1E, ← ha0E, ← ha1E]; omega
  have hw0 := walkNode_invariants_and_admissible uc bi b false S.a0 gn0 ch0 ha0E S.a0_ge_two hGE0
    (fun r hr => hSV.unified_gmc_eq ▸ hGI0 r hr)
    (fun r => by
      have h := hKV (g0 r) (extractStepRimData0 D hT S hCore hPockets hBnd r)
      dsimp only [ch0, physCh0]
      rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]
      cases hc : physStepChoice (extractStepRimData0 D hT S hCore hPockets hBnd r) eff with
      | c2 => trivial
      | c4 _ => simp only [hc] at h ⊢; exact h
      | c6 _ _ _ => simp only [hc] at h ⊢; exact h)
    hPL0 (hSV.unified_K_eq ▸ hW0)
  have hw1 := walkNode_invariants_and_admissible uc bi b true S.a1 gn1 ch1 ha1E S.a1_ge_two hGE1
    (fun r hr => hSV.unified_gmc_eq ▸ hGI1 r hr)
    (fun r => by
      have h := hKV (g1 r) (extractStepRimData1 D hT S hCore hPockets hBnd r)
      dsimp only [ch1, physCh1]
      rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]
      cases hc : physStepChoice (extractStepRimData1 D hT S hCore hPockets hBnd r) eff with
      | c2 => trivial
      | c4 _ => simp only [hc] at h ⊢; exact h
      | c6 _ _ _ => simp only [hc] at h ⊢; exact h)
    hPL1 (hSV.unified_K_eq ▸ hW1)
  obtain ⟨stP, hPW, hSe, hXy, hTi, hK3, hH3, hE1P, hFc, hMF, _, hExF, hbbE⟩ :=
    hSV.bkt_fullWF bi hbi
  obtain ⟨_, _, _, _, tc0, _, hbiM, htc0, hTS⟩ := sb.bkt_spec bi hbi
  have hIl : ∀ i < tc0.rtb.ilamA.size, 0 ≤ tc0.rtb.ilamA.getD i 0 := hTS.ilam_nonneg
  have hEx := by
    have hExB : ∀ (b0 : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2Bucket) (h0 : S.a0 = b0.a0) (h1 : S.a1 = b0.a1)
        (hbg : b0 = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
        (hX0 : eff bridge.pX = b0.gX) (hY0 : eff bridge.pY = b0.gY)
        (hL0 : walkPrefixL S.a0 gn0 ch0 S.a0 = b0.L0) (hL1 : walkPrefixL S.a1 gn1 ch1 S.a1 = b0.L1)
        (hW0' : walkPrefixE S.a0 ch0 S.a0 ≤ cert.hd.K - b0.a0 - b0.a1)
        (hW1' : walkPrefixE S.a1 ch1 S.a1 ≤ cert.hd.K - b0.a0 - b0.a1)
        (hGE0' : gn0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b0.gY)
        (hGE1' : gn1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b0.gX)
        (hAd0 : ∀ r : Fin S.a0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.d2StepAdmissible uc b0 false
          (walkNode uc bi b0 false S.a0 gn0 ch0 r.val (Nat.le_of_lt r.isLt)) (gn0 r) (ch0 r))
        (hAd1 : ∀ r : Fin S.a1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.d2StepAdmissible uc b0 true
          (walkNode uc bi b0 true S.a1 gn1 ch1 r.val (Nat.le_of_lt r.isLt)) (gn1 r) (ch1 r))
        (eE0 eE1 : D2EndState)
        (hEnd0 : walkNode uc bi b0 false S.a0 gn0 ch0 S.a0 le_rfl = .endNode eE0 ∧
          eE0.eCur = walkPrefixE S.a0 ch0 S.a0)
        (hEnd1 : walkNode uc bi b0 true S.a1 gn1 ch1 S.a1 le_rfl = .endNode eE1 ∧
          eE1.eCur = walkPrefixE S.a1 ch1 S.a1)
        (hEF' : D2BuilderStateExt
          (buildOneBucket302 stP cert sb.gamMeta (sb.bktGams.getD bi []) bi b0).2 sb.stFin),
      let bb := (buildOneBucket302 stP cert sb.gamMeta (sb.bktGams.getD bi []) bi b0).1
      List.Forall₂ (FaceIdxMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl)
        [bb.fSddX, bb.fSddY] (buildD2BaseSddFaces uc bi b0) ∧
      ∃ (p0 p1 : List D2RawTrans) (end0 end1 : Nat) (e0 e1 : D2EndState)
        (jn : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2JoinSpec),
        walkNode uc bi b0 false S.a0 gn0 ch0 S.a0 le_rfl = .endNode e0 ∧
        walkNode uc bi b0 true S.a1 gn1 ch1 S.a1 le_rfl = .endNode e1 ∧
        IsSubseq p0 bb.sec0Trans.toList ∧ p0.length = S.a0 ∧
        p0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
          some end0 ∧
        (∀ r : Fin S.a0, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
          (p0.getD r.val default) (walkStepSpec uc bi b0 false S.a0 gn0 ch0 r)) ∧
        IsSubseq p1 bb.sec1Trans.toList ∧ p1.length = S.a1 ∧
        p1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
          some end1 ∧
        (∀ r : Fin S.a1, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
          (p1.getD r.val default) (walkStepSpec uc bi b0 true S.a1 gn1 ch1 r)) ∧
        jn ∈ bb.joins.toList ∧ jn.end0 = end0 ∧ jn.end1 = end1 ∧
        jn.fanXIdx < bb.fansX.size ∧ jn.fanYIdx < bb.fansY.size ∧
        FanMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
          (bb.fansX.getD jn.fanXIdx default).fs.toList
          (bb.fansX.getD jn.fanXIdx default).bs.toList
          (bb.fansX.getD jn.fanXIdx default).cs.toList
          (buildD2PortFanSpec uc bi b0 false e1.lastOut e0.firstOut) ∧
        FanMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
          (bb.fansY.getD jn.fanYIdx default).fs.toList
          (bb.fansY.getD jn.fanYIdx default).bs.toList
          (bb.fansY.getD jn.fanYIdx default).cs.toList
          (buildD2PortFanSpec uc bi b0 true e0.lastOut e1.firstOut) :=
      fun b0 h0 h1 hbg hX0 hY0 hL0 hL1 hW0' hW1' hGE0' hGE1' hAd0 hAd1 eE0 eE1 hEnd0 hEnd1 hEF' => by
        cases b0 with | mk ba0 ba1 bL0 bL1 bgX bgY =>
        dsimp only at h0 h1 hX0 hY0 hL0 hL1 hW0' hW1' hGE0' hGE1'; subst h0; subst h1
        exact buildOneBucket302_exact_atoms (sb := sb) hSV.unified_den_eq hSV.unified_eqDen_eq
          hSV.unified_eq8_eq hSV.unified_gam_eq hSV.unified_flags_eq hSV.unified_e1_eq
          hSV.unified_gmc_eq hSV.unified_gmt_eq hSV.unified_gmm_eq hSV.unified_ac4_eq
          hSV.unified_ac6_eq (hSV.unified_K_eq.trans (by have := sb.hd_sum; omega))
          hbi hPW hSV.stFin_fullWF hSe hXy hTi hK3 hH3 hE1P hFc hMF sb.maps tc0.rtb hIl
          ⟨S.a0, S.a1, bL0, bL1, bgX, bgY⟩ hbg gn0 ch0 gn1 ch1 S.a0_ge_two S.a1_ge_two
          (fun k hk => hAd0 ⟨k, hk⟩) (fun k hk => hAd1 ⟨k, hk⟩)
          (fun _ _ _ ⟨hfc, _⟩ => by have he10 := (sb.hd_fc200_guard hfc).1; rw [he10] at hE1; cases hE1)
          (fun _ _ _ ⟨hfc, _⟩ => by have he10 := (sb.hd_fc200_guard hfc).1; rw [he10] at hE1; cases hE1)
          (fun ee0 ee1 he0 he1 => by
            have h0E := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2DagNode.endNode.inj (he0.symm.trans hEnd0.1)
            have h1E := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2DagNode.endNode.inj (he1.symm.trans hEnd1.1)
            refine ⟨?_, fun hg3 => by omega⟩
            rw [h0E, h1E, hEnd0.2, hEnd1.2, hE0E, hE1E]
            have hsum := sb.hd_sum
            dsimp only at hPC ⊢
            omega) hEF'
    exact hExB b ha0E ha1E rfl hPX0 hPY0 hPL0 hPL1 hW0 hW1 hGE0 hGE1 hw0.2.2 hw1.2.2
      hw0.2.1.choose hw1.2.1.choose
      ⟨hw0.2.1.choose_spec.1, hw0.2.1.choose_spec.2.2.2.1⟩
      ⟨hw1.2.1.choose_spec.1, hw1.2.1.choose_spec.2.2.2.1⟩ hExF
  rw [hbbE, ← hSV.builtAll_eq] at hEx
  set bb := vb.builtAll.getD bi default
  set tid := cert.bktTid.getD bi 0
  obtain ⟨hSddM, p0, p1, _, _, ee0, ee1, jn, hE0, hE1s, hSub0, hLen0, hWk0, hTr0,
    hSub1, hLen1, hWk1, hTr1, hJnM, hJn0, hJn1, hFXL, hFYL, hFXM, hFYM⟩ := hEx
  have hNE : bb.joins.isEmpty = false := by
    cases h : bb.joins.isEmpty <;> [rfl; (exfalso; simp [Array.isEmpty_iff.mp h] at hJnM)]
  obtain ⟨tc', htidL, htc', hDPE⟩ := hSV.bkt_dp_eq bi hbi
    (by dsimp only [bb] at hNE; rwa [hSV.builtAll_eq] at hNE)
  have htcE : tc' = tc0 := Option.some.inj (htc'.symm.trans htc0); subst tc'
  have hU := hTS.used_spec bi hbiM; dsimp only at hU; rw [← hSV.builtAll_eq] at hU
  have hHd := buildOneBucket302_header_fields hSe hXy cert rfl sb.gamMeta (sb.bktGams.getD bi []) bi b
  rw [hbbE, ← hSV.builtAll_eq] at hHd
  have hCB := by
    have h := buildOneBucket302_cutAligned (hE1P.trans hE1) cert sb.gamMeta (sb.bktGams.getD bi []) bi b
    rw [hbbE, ← hSV.builtAll_eq] at h; exact h
  have hXyL : d2XyOn uc.flags b = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1 := fun h => by
    rw [hSV.unified_flags_eq] at h; unfold d2XyOn at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  obtain ⟨ctx⟩ := k302_matchCtx_exists (D := D) (hT := hT) (hReg := hReg) (S := S)
    (hCore := hCore) (hPockets := hPockets) (hBnd := hBnd) (sb := sb) (vb := vb)
    (bi := bi) (hbi := hbi) (tid := tid) (htid := hSV.tidArr_eq.symm ▸ htidL)
    (tc := tc0) (htc := hSV.tidArr_eq ▸ htc') (hIlam := hTS.ilam_nonneg) (e0 := ee0) (e1 := ee1)
    hSV hN hB hE1 hBL hgC hgT hC4 hC6 hE0 hE1s
  let s0 := k302_secData0 ctx hPX0 hPY0 ⟨ha0E, hGE0, hGI0, fun _ => hKV _ _, hPL0, hW0⟩ hXyL hE0
  let s1 := k302_secData1 ctx hPX0 hPY0 hPL0 ⟨ha1E, hGE1, hGI1, fun _ => hKV _ _, hPL1, hW1⟩ hXyL hE1s
  let oc := d2_k2Oracle302_of_cover D hT ctx.W vb.oracle ∅ (fun _ => 0)
    (fun _ h => (Finset.notMem_empty _ h).elim) ∅ (fun _ => 0)
    (fun _ h => (Finset.notMem_empty _ h).elim) none
  obtain ⟨hfV, _, _⟩ := d2_k2Oracle302_empty_vals D hT ctx.W vb.oracle
  have ev := _evR (hT := hT) (tid := tid) (tc := tc0) (hIlam := hIl) hSV ctx.W
  have hDP : dp = shiftBucketDP (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0)
      (mkCheckedBucketDP302 sb.maps tc0.rtb sb.gamMeta sb.bktGams cert.hd.den.toNat
        (M0Q * M0Q) tc0.fRemap tc0.bOrdRemap tc0.bCutRemap bb) := by
    dsimp only [dp, tid, bb]; rw [hSV.builtAll_eq]; exact hDPE
  have hT0 : dp.sec0Trans.toList = bb.sec0Trans.toList.map (_mkT vb sb tid tc0) := by
    rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map, Function.comp_def, _mkT]
  have hT1 : dp.sec1Trans.toList = bb.sec1Trans.toList.map (_mkT vb sb tid tc0) := by
    rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map, Function.comp_def, _mkT]
  have hFX : dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩ =
      _mkF vb tid tc0 (bb.fansX.getD jn.fanXIdx default) := by
    rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, hNE, array_getD_eq_getElem _ hFXL,
      Array.getElem?_eq_getElem hFXL, _mkF]
  have hFY : dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩ =
      _mkF vb tid tc0 (bb.fansY.getD jn.fanYIdx default) := by
    rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, hNE, array_getD_eq_getElem _ hFYL,
      Array.getElem?_eq_getElem hFYL, _mkF]
  have cX := hCB.2.2.1 _ (array_getD_eq_getElem _ hFXL default ▸ List.getElem_mem hFXL)
  have cY := hCB.2.2.2 _ (array_getD_eq_getElem _ hFYL default ▸ List.getElem_mem hFYL)
  have c0 := fun (r : Fin S.a0) =>
    hCB.1 _ (_sub_mem hSub0 _ (List.getElem_mem (n := r.val) (by rw [hLen0]; exact r.isLt)))
  have c1 := fun (r : Fin S.a1) =>
    hCB.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem (n := r.val) (by rw [hLen1]; exact r.isLt)))
  have t0 : ∀ r : Fin S.a0, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
      (p0[r.val]'(by rw [hLen0]; exact r.isLt)) (walkStepSpec uc bi b false S.a0 gn0 ch0 r) :=
    fun r => by have h := hTr0 r; rwa [List.getD_eq_getElem _ _ (by rw [hLen0]; exact r.isLt)] at h
  have t1 : ∀ r : Fin S.a1, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
      (p1[r.val]'(by rw [hLen1]; exact r.isLt)) (walkStepSpec uc bi b true S.a1 gn1 ch1 r) :=
    fun r => by have h := hTr1 r; rwa [List.getD_eq_getElem _ _ (by rw [hLen1]; exact r.isLt)] at h
  let hSC {sj : Bool}
      (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid
        (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hIl ee0 ee1 sj)
      (rs : List D2RawTrans) (hL : rs.length = s.a) (sc : Fin D.m) (ac : Nat)
      (rC : Fin s.a) (ci : Nat) : Prop :=
    ∃ hc : ci < (rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs.size,
      (0 < rC.val ∧ sc = s.core rC.castSucc ∧ ci = (s.ch rC).tipFanSum + ac) ∨
      ((s.geo rC).kind = .c4 ∧ sc = (s.rim rC).tipA ∧ ci = ac) ∨
      (∃ d, (s.geo rC).kind = .c6 d ∧ sc = (s.rim rC).tipA ∧ ci = ac) ∨
      (∃ d, (s.geo rC).kind = .c6 d ∧ sc = (s.rim rC).tipB ∧ ci = eff (s.rim rC).tipA + ac)
  have hSecC : ∀ {sj : Bool}
      (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid
        (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hIl ee0 ee1 sj)
      rs hL (hU1 : uc.e1Flag = true)
      (ht : ∀ r : Fin s.a, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl
        (rs[r.val]'(by rw [hL]; exact r.isLt)) (walkStepSpec uc bi b sj s.a s.gNxt s.ch r))
      sc ac (_ : ac < eff sc),
      ((∃ i : Fin (s.a + 1), 0 < i.val ∧ i.val < s.a ∧ s.core i = sc) ∨
        ∃ rC : Fin s.a, sc ∈ (s.geo rC).pocketSites) →
      ∃ rC ci, hSC s rs hL sc ac rC ci := fun {sj} s rs hL hU1 ht sc ac ha hM => by
    rcases hM with ⟨i, h0, hl, rfl⟩ | ⟨rC, hm⟩
    · let rC : Fin s.a := ⟨i.val, hl⟩
      obtain ⟨st, hst, htE, _, hg, _, _⟩ := walkNode_prevO_eq uc bi b sj s.a s.gNxt s.ch
        s.haEq s.haGe2 s.hGEnd (fun r hr => hSV.unified_gmc_eq ▸ s.hGInt r hr)
        (fun r => by
          have h := s.hChValid r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]
          exact h)
        s.hWalkL (by rw [hSV.unified_K_eq]; exact s.hWalkE) rC.val h0 rC.isLt
      obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_core uc bi b sj st
        (s.gNxt rC) (s.ch rC) hU1 (htE.symm ▸ h0)
        (by
          rw [hg, s.hGNxtDef, show (⟨rC.val - 1, by dsimp [rC]; omega⟩ : Fin s.a).succ =
            rC.castSucc from Fin.ext (by dsimp [rC]; omega)]; exact ha)
      exact ⟨rC, _, by
        have h := (list_forall2_getElem (ht rC).2.2.2.1).1
        rw [walkStepSpec, hst] at h; rw [← Array.length_toList, h]; exact hcl, Or.inl ⟨h0, rfl, rfl⟩⟩
    · cases hk : (s.geo rC).kind with
      | c2 => rw [((s.geo rC).c2_spec hk).2.1] at hm; cases hm
      | c4 =>
        have hs := Finset.mem_singleton.mp (by
          rwa [((s.geo rC).c4_spec hk).2.1, ← ((s.rim rC).c4_rim hk).1] at hm)
        obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c4 uc bi b sj _
          (s.gNxt rC) (eff (s.rim rC).tipA) hU1 (hs ▸ ha)
        have hch : s.ch rC = .c4 (eff (s.rim rC).tipA) := by
          rw [s.hChDef]; unfold physStepChoice; simp [hk, eff]
        exact ⟨rC, ac, by
          have h := (list_forall2_getElem (ht rC).2.2.2.1).1
          rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl,
          Or.inr (Or.inl ⟨hk, hs, rfl⟩)⟩
      | c6 d =>
        rw [((s.rim rC).c6_rim d hk).2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hm
        have hch : s.ch rC = .c6 d (eff (s.rim rC).tipA) (eff (s.rim rC).tipB) := by
          rw [s.hChDef]; unfold physStepChoice; simp [hk, eff]
        rcases hm with hs | hs
        · obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c6A uc bi b sj _
            (s.gNxt rC) d (eff (s.rim rC).tipA) (eff (s.rim rC).tipB) hU1 (hs ▸ ha)
          exact ⟨rC, ac, by
            have h := (list_forall2_getElem (ht rC).2.2.2.1).1
            rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl,
            Or.inr (Or.inr (Or.inl ⟨d, hk, hs, rfl⟩))⟩
        · obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c6B uc bi b sj _
            (s.gNxt rC) d (eff (s.rim rC).tipA) (eff (s.rim rC).tipB) hU1 (hs ▸ ha)
          exact ⟨rC, eff (s.rim rC).tipA + ac, by
            have h := (list_forall2_getElem (ht rC).2.2.2.1).1
            rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl,
            Or.inr (Or.inr (Or.inr ⟨d, hk, hs, rfl⟩))⟩
  let cd := extractSingleEarCutData D hT hCore P hBnd
  let ac := physSingleEarCutPos D hT hCore hBnd
  have hU1 : uc.e1Flag = true := hSV.unified_e1_eq.trans hE1
  have hCut : ∃ cl : Option D2CutPlacement,
      (match uc.e1Flag, cl with
       | false, none => True
       | true, some (.sec0 i c) => ∃ hi : i < (p0.map (_mkT vb sb tid tc0)).length,
           c ∈ (p0.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧
           c.ordFaceIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧
           c.ordBndIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
       | true, some (.sec1 i c) => ∃ hi : i < (p1.map (_mkT vb sb tid tc0)).length,
           c ∈ (p1.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧
           c.ordFaceIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧
           c.ordBndIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
       | true, some (.portX c) =>
           c ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧
           c.ordFaceIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧
           c.ordBndIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
       | true, some (.portY c) =>
           c ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧
           c.ordFaceIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧
           c.ordBndIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
       | _, _ => False) ∧
      ((cd.sCut = bridge.pX ∧ ∃ hc : ac.val < (bb.fansX.getD jn.fanXIdx default).cs.size,
          cl = some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[ac.val]'hc)))) ∨
       (cd.sCut = bridge.pY ∧ ∃ hc : ac.val < (bb.fansY.getD jn.fanYIdx default).cs.size,
          cl = some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[ac.val]'hc)))) ∨
       (∃ rC ci, ∃ h : hSC s0 p0 hLen0 cd.sCut ac.val rC ci,
          cl = some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'h.choose)))) ∨
       (∃ rC ci, ∃ h : hSC s1 p1 hLen1 cd.sCut ac.val rC ci,
          cl = some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'h.choose))))) := by
    have hs := cd.sCut_shell; rw [S.shellSites_eq_union.1, ← L.pockets_union] at hs
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (((hX | hY) | hI) | hI) | (hP | hP)
    · have hc : ac.val < (bb.fansX.getD jn.fanXIdx default).cs.size := by
        have h := (list_forall2_getElem hFXM.2.2).1; dsimp only [buildD2PortFanSpec] at h
        rw [((buildD2SooFan_spec uc bi b _ _ _ _ _ _ _ _).2.2 hU1).choose] at h
        dsimp only at h; rw [Array.length_toList] at h; rw [h, ← hPX0, ← hX]; exact ac.isLt
      exact ⟨some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[ac.val]'hc))),
        by rw [hU1, hFX]; exact _cmf _ cX hc, Or.inl ⟨hX, hc, rfl⟩⟩
    · have hc : ac.val < (bb.fansY.getD jn.fanYIdx default).cs.size := by
        have h := (list_forall2_getElem hFYM.2.2).1; dsimp only [buildD2PortFanSpec] at h
        rw [((buildD2SooFan_spec uc bi b _ _ _ _ _ _ _ _).2.2 hU1).choose] at h
        dsimp only at h; rw [Array.length_toList] at h; rw [h, ← hPY0, ← hY]; exact ac.isLt
      exact ⟨some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[ac.val]'hc))),
        by rw [hU1, hFY]; exact _cmf _ cY hc, Or.inr (Or.inl ⟨hY, hc, rfl⟩)⟩
    · obtain ⟨i, f, hi⟩ := Finset.mem_image.mp hI
      obtain ⟨rC, ci, hx⟩ := hSecC s0 p0 hLen0 hU1 t0 _ ac.val ac.isLt
        (Or.inl ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, hi⟩)
      exact ⟨some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'hx.choose))),
        by rw [hU1]; exact ⟨by rw [List.length_map, hLen0]; exact rC.isLt,
          by rw [List.getElem_map]; exact _cmt _ (c0 rC) hx.choose⟩, Or.inr (Or.inr (Or.inl ⟨rC, ci, hx, rfl⟩))⟩
    · obtain ⟨i, f, hi⟩ := Finset.mem_image.mp hI
      obtain ⟨rC, ci, hx⟩ := hSecC s1 p1 hLen1 hU1 t1 _ ac.val ac.isLt
        (Or.inl ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, hi⟩)
      exact ⟨some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'hx.choose))),
        by rw [hU1]; exact ⟨by rw [List.length_map, hLen1]; exact rC.isLt,
          by rw [List.getElem_map]; exact _cmt _ (c1 rC) hx.choose⟩, Or.inr (Or.inr (Or.inr ⟨rC, ci, hx, rfl⟩))⟩
    · obtain ⟨rC, _, hsr⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨rC', ci, hx⟩ := hSecC s0 p0 hLen0 hU1 t0 _ ac.val ac.isLt (Or.inr ⟨rC, hsr⟩)
      exact ⟨some (.sec0 rC'.val (_mkC vb tid tc0 ((p0[rC'.val]'(by rw [hLen0]; exact rC'.isLt)).cs[ci]'hx.choose))),
        by rw [hU1]; exact ⟨by rw [List.length_map, hLen0]; exact rC'.isLt,
          by rw [List.getElem_map]; exact _cmt _ (c0 rC') hx.choose⟩, Or.inr (Or.inr (Or.inl ⟨rC', ci, hx, rfl⟩))⟩
    · obtain ⟨rC, _, hsr⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨rC', ci, hx⟩ := hSecC s1 p1 hLen1 hU1 t1 _ ac.val ac.isLt (Or.inr ⟨rC, hsr⟩)
      exact ⟨some (.sec1 rC'.val (_mkC vb tid tc0 ((p1[rC'.val]'(by rw [hLen1]; exact rC'.isLt)).cs[ci]'hx.choose))),
        by rw [hU1]; exact ⟨by rw [List.length_map, hLen1]; exact rC'.isLt,
          by rw [List.getElem_map]; exact _cmt _ (c1 rC') hx.choose⟩, Or.inr (Or.inr (Or.inr ⟨rC', ci, hx, rfl⟩))⟩
  let cl := hCut.choose
  let auto : D2GeneratedTransitionsContain uc dp tr := {
    e1_match := hU1
    eTot_match := by
      rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302]
      rw [hHd.2.2.1, ← ha0E, ← ha1E]; exact hET
    jn := jn, jn_mem := by rw [hDP]; exact hJnM
    sec0Path := p0.map (_mkT vb sb tid tc0), sec1Path := p1.map (_mkT vb sb tid tc0)
    sec0_sub := by rw [hT0]; exact list_isSubseq_map _ hSub0
    sec1_sub := by rw [hT1]; exact list_isSubseq_map _ hSub1
    sec0_len := by simp [hLen0], sec1_len := by simp [hLen1]
    sec0_kinds := fun r => by
      simp only [List.getElem_map, _mkT, shiftSectorTrans]; rw [(t0 r).1]
      exact DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind _ _
    sec1_kinds := fun r => by
      simp only [List.getElem_map, _mkT, shiftSectorTrans]; rw [(t1 r).1]
      exact DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind _ _
    sec0_walk := (list_foldl_walk_map D2RawTrans.src D2RawTrans.dst
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.src DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.dst _
      (fun _ => rfl) (fun _ => rfl) _ _).trans (hJn0 ▸ hWk0)
    sec1_walk := (list_foldl_walk_map D2RawTrans.src D2RawTrans.dst
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.src DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.dst _
      (fun _ => rfl) (fun _ => rfl) _ _).trans (hJn1 ▸ hWk1)
    h3_active := fun hg3 => by rw [hSV.unified_gmm_eq, hGmm0] at hg3; omega
    cutLoc := cl, cut_valid := hCut.choose_spec.1 }
  have hSdd := k302_base_sdd_le_match ctx bb.fSddX bb.fSddY hSddM hU.1 hU.2.1
  have uX := hU.2.2.2.2.1 _ (array_getD_eq_getElem _ hFXL default ▸ List.getElem_mem hFXL)
  have uY := hU.2.2.2.2.2 _ (array_getD_eq_getElem _ hFYL default ▸ List.getElem_mem hFYL)
  have pX := k302_port_le_match hAux hE1 ctx false (fun h => by cases h) _ _ _ hFXM (fun _ => cX) uX.1 uX.2.1 uX.2.2
  have pY := k302_port_le_match hAux hE1 ctx true (fun _ => by change eff bridge.pX + _ = _; rw [hPX0, hPL0]) _ _ _ hFYM (fun _ => cY) uY.1 uY.2.1 uY.2.2
  have S0 := _sec_le hAux hE1 s0 p0 hLen0 t0 (fun r _ => c0 r)
    (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).1)
    (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).2.1)
    (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).2.2)
  have S1 := _sec_le hAux hE1 s1 p1 hLen1 t1 (fun r _ => c1 r)
    (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).1)
    (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).2.1)
    (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).2.2)
  have hPd := k302_paidVerts_sum_eq ctx (fun r => _pv_eq s0 r) (fun r => _pv_eq s1 r)
  have hBF : (dp.baseFaceIdxs.toList.map oc.faceVal).sum =
      fvOf vb tid tc0 bb.fSddX + fvOf vb tid tc0 bb.fSddY := by
    rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302, oc, fvOf, fSlotOf]
    simp only [Array.toList_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hfV]
  have hBP : (if dp.basePiAngleNum == 0 then (0 : ℝ) else ((dp.basePiAngleNum : ℝ) / (uc.den : ℝ)) * Real.pi) =
      ((buildD2BasePiAngleNum uc b (dTOf sb tc0 hIl) : ℝ) / (cert.hd.den : ℝ)) * Real.pi := by
    have hE : dp.basePiAngleNum = buildD2BasePiAngleNum uc b (dTOf sb tc0 hIl) := by
      rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302, buildD2BasePiAngleNum, dTOf,
        DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring.dualTableOf302]
      rw [hHd.2.2.2.2.1, hHd.2.2.2.2.2.1, hHd.2.2.2.2.2.2.1, hHd.2.2.2.2.2.2.2, hSV.unified_flags_eq]
    rw [hE, hSV.unified_den_eq]
    by_cases h0 : buildD2BasePiAngleNum uc b (dTOf sb tc0 hIl) = 0 <;> simp [h0]
  have hGZ : uc.gamEntries.isEmpty = true := by
    have x := hAux; unfold checkK302AuxGuardsTight at x
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at x
    rw [hSV.unified_gam_eq]
    exact x.1.1.resolve_left (by intro h0; rw [h0] at hE1; cases hE1)
  have hz := gam_shifts_zero_of_empty_loc uc bi b hGZ
  have hB0N : (0 : ℝ) ≤ (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by
    have hB0 : ((activeGamEntries uc bi).foldl
        (fun a g => a + (-4) * M0Q ^ 2 * (gamEq8CoeffsQ uc g).2.1 * gamFracQ uc g) 0 : ℚ) ≤
        (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by
      rw [hDP]; dsimp [shiftBucketDP, mkCheckedBucketDP302]
      rw [hHd.1, ← gam_base_b0_eq hSV hbi]; exact ceilRatS64_ge _
    simpa only [hz.1, List.foldl_nil, Rat.cast_zero] using hB0
  rw [show sddGamShiftLoc D bridge uc bi = 0 by
    unfold sddGamShiftLoc; rw [hz.2.1 false, hz.2.1 true]; simp, add_zero] at hSdd
  have gX := fanGamShiftM0_zero_of_empty D ctx.bndNode uc bi b bridge.pX 0 b.gX 0 (some false) false hGZ rfl
  have gY := fanGamShiftM0_zero_of_empty D ctx.bndNode uc bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false hGZ rfl
  have eG0' : ∀ r : Fin s0.a, secGamShiftK s0 r = 0 := fun r => by
    have hZ0 := hz.2.2.2.1
    have hZ1 := hz.2.2.2.2.1
    have hZ2 := hz.2.2.2.2.2.2.1
    dsimp only [uc] at hZ0 hZ1 hZ2
    unfold secGamShiftK
    simp only [hZ0, Rat.cast_zero, zero_mul, ite_self, zero_add]
    exact Finset.sum_eq_zero fun _ _ => by unfold arcGamTermM0; simp [hZ1 false, hZ2]
  have eG1' : ∀ r : Fin s1.a, secGamShiftK s1 r = 0 := fun r => by
    have hZ0 := hz.2.2.2.1
    have hZ1 := hz.2.2.2.2.1
    have hZ2 := hz.2.2.2.2.2.2.1
    dsimp only [uc] at hZ0 hZ1 hZ2
    unfold secGamShiftK
    simp only [hZ0, Rat.cast_zero, zero_mul, ite_self, zero_add]
    exact Finset.sum_eq_zero fun _ _ => by unfold arcGamTermM0; simp [hZ1 true, hZ2]
  have hTl := d2_physical_telescoping_partition_of_data D hT hReg S hCore hPockets ctx.W
  have hCS : (dualFaceWeight ctx.W bridge.fX + dualFaceWeight ctx.W bridge.fY) +
      (∑ r : Fin S.a0, (dualFaceWeight ctx.W (S.dss0 r) + ∑ f ∈ (g0 r).sssFaces, dualFaceWeight ctx.W f)) +
      (∑ r : Fin S.a1, (dualFaceWeight ctx.W (S.dss1 r) + ∑ f ∈ (g1 r).sssFaces, dualFaceWeight ctx.W f)) +
      (∑ f ∈ DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces P, dualFaceWeight ctx.W f) +
      (∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) =
      (dualFaceWeight ctx.W bridge.fX + dualFaceWeight ctx.W bridge.fY) +
      (∑ k ∈ shellBoundaryEdges D bridge.pX,
        (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) +
      (∑ k ∈ shellBoundaryEdges D bridge.pY,
        (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) +
      (∑ r : Fin S.a0, secPhysAtomsK s0 r) + (∑ r : Fin S.a1, secPhysAtomsK s1 r) := by
    rw [DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.ssoFaces_sum_by_step D hT hReg S hCore hPockets hBnd (dualFaceWeight ctx.W),
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.shellSites_sum_by_step D hT hReg S hCore hPockets
          (fun s => ∑ k ∈ shellBoundaryEdges D s,
            (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k))]
    simp only [secPhysAtomsK, s0, s1, k302_secData0, k302_secData1, g0, g1, Finset.sum_add_distrib]
    ring
  have hpt := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  let cw : ℝ := dualFaceWeight ctx.W cd.fBack + DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.dualCutBoundaryWeight ctx.W cd.kPrev 0 0
  have i0 : ∀ r : Fin S.a0, 0 < r.val → S.core0 r.castSucc ∈ S.internalCore0 := fun r hr =>
    Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
  have i1 : ∀ r : Fin S.a1, 0 < r.val → S.core1 r.castSucc ∈ S.internalCore1 := fun r hr =>
    Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
  have dX0 : Disjoint ({bridge.pX} : Finset (Fin D.m)) S.internalCore0 :=
    Finset.disjoint_left.mpr fun _ a c => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp at a; simp [a]) c
  have dY0 : Disjoint ({bridge.pY} : Finset (Fin D.m)) S.internalCore0 :=
    Finset.disjoint_left.mpr fun _ a c => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp at a; simp [a]) c
  have dX1 : Disjoint ({bridge.pX} : Finset (Fin D.m)) S.internalCore1 :=
    Finset.disjoint_left.mpr fun _ a c => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp at a; simp [a]) c
  have dY1 : Disjoint ({bridge.pY} : Finset (Fin D.m)) S.internalCore1 :=
    Finset.disjoint_left.mpr fun _ a c => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp at a; simp [a]) c
  have p01 : ∀ (r : Fin S.a0) (r' : Fin S.a1), Disjoint (g1 r').pocketSites (g0 r).pocketSites :=
    fun r r' => Finset.disjoint_left.mpr fun _ a c =>
      Finset.disjoint_left.mp hpt.2.2.1 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, c⟩)
        (Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, a⟩)
  have mC : ∀ {sj : Bool}
      (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid
        (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hIl ee0 ee1 sj)
      rs hL rC ci ac,
      hSC s rs hL cd.sCut ac rC ci →
      (0 < rC.val ∧ cd.sCut = s.core rC.castSucc) ∨ cd.sCut ∈ (s.geo rC).pocketSites := by
    intro sj s rs hL rC ci ac hx
    rcases hx.2 with ⟨a, b, _⟩ | ⟨hk, hs, _⟩ | ⟨d, hk, hs, _⟩ | ⟨d, hk, hs, _⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (by rw [((s.geo rC).c4_spec hk).2.1, ← ((s.rim rC).c4_rim hk).1, hs]; exact Finset.mem_singleton_self _)
    · exact Or.inr (by rw [((s.rim rC).c6_rim d hk).2.2.2.1, hs]; exact Finset.mem_insert_self _ _)
    · exact Or.inr (by rw [((s.rim rC).c6_rim d hk).2.2.2.1, hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hFn : ∀ {d0 d1 cx cy c0 c1 : ℝ}, 0 ≤ d0 → 0 ≤ d1 → cx + cy + c0 + c1 = cw →
      (∑ k ∈ shellBoundaryEdges D bridge.pX, (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) + cx ≤
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) →
      (∑ k ∈ shellBoundaryEdges D bridge.pY, (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) + cy ≤
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) →
      (∑ r : Fin S.a0, secPhysAtomsK s0 r) + c0 + d0 ≤
        ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map
          fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        (∑ r : Fin S.a0, ((2 * ((walkStepSpec uc bi b false S.a0 gn0 ch0 r).paidVerts.map (dTOf sb tc0 hIl).pInt).sum : Int) : ℝ) / (cert.hd.den : ℝ) * Real.pi) →
      (∑ r : Fin S.a1, secPhysAtomsK s1 r) + c1 + d1 ≤
        ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map
          fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        (∑ r : Fin S.a1, ((2 * ((walkStepSpec uc bi b true S.a1 gn1 ch1 r).paidVerts.map (dTOf sb tc0 hIl).pInt).sum : Int) : ℝ) / (cert.hd.den : ℝ) * Real.pi) →
      ∃ d eq : ℝ, 0 ≤ d ∧ 0 ≤ eq ∧
        (∑ f : D.Face, dualFaceWeight ctx.W f) + (∑ k : Fin D.B, dualBoundaryWeight ctx.W k) -
          2 * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) + d + eq ≤
        (dp.baseFaceIdxs.toList.map oc.faceVal).sum +
          (if dp.basePiAngleNum == 0 then 0 else ((dp.basePiAngleNum : ℝ) / (uc.den : ℝ)) * Real.pi) +
          (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
          ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map
            fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
          ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map
            fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
          evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) +
          evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) :=
    fun {d0 d1 _ _ _ _} hd0 hd1 hcs hx hy h0 h1 =>
      ⟨d0 + d1, 0, add_nonneg hd0 hd1, le_rfl, by
        rw [hTl.2 cd ctx.hWwL ctx.hWwR, hCS, hBF, hBP]; dsimp [cw] at hcs
        linarith only [hSdd, hx, hy, h0, h1, hPd, hB0N, hcs]⟩
  have hNoP : ∀ (p : Fin D.m), (p = bridge.pX ∨ p = bridge.pY) → cd.sCut = p →
      (∀ r : Fin S.a0, (0 < r.val → S.core0 r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (g0 r).pocketSites) ∧
      (∀ r : Fin S.a1, (0 < r.val → S.core1 r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (g1 r).pocketSites) := fun p hp hs =>
    ⟨fun r => ⟨fun hr he => Finset.disjoint_left.mp (hp.elim (· ▸ dX0) (· ▸ dY0)) (Finset.mem_singleton_self _) (hs ▸ he ▸ i0 r hr),
      fun hm => Finset.disjoint_left.mp S.shellSites_eq_union.2 (hs ▸ by rw [S.deepShellSites_eq_union]; rcases hp with rfl | rfl <;> simp) (s0.hPocketsSub r hm)⟩,
     fun r => ⟨fun hr he => Finset.disjoint_left.mp (hp.elim (· ▸ dX1) (· ▸ dY1)) (Finset.mem_singleton_self _) (hs ▸ he ▸ i1 r hr),
      fun hm => Finset.disjoint_left.mp S.shellSites_eq_union.2 (hs ▸ by rw [S.deepShellSites_eq_union]; rcases hp with rfl | rfl <;> simp) (s1.hPocketsSub r hm)⟩⟩
  have hSl : ∃ d eq : ℝ, 0 ≤ d ∧ 0 ≤ eq ∧
      (∑ f : D.Face, dualFaceWeight ctx.W f) + (∑ k : Fin D.B, dualBoundaryWeight ctx.W k) -
        2 * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) + d + eq ≤
      (dp.baseFaceIdxs.toList.map oc.faceVal).sum +
        (if dp.basePiAngleNum == 0 then 0 else ((dp.basePiAngleNum : ℝ) / (uc.den : ℝ)) * Real.pi) +
        (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
        ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map
          fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map
          fun s => evalD2StepReal uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal
          (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal
          (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) := by
    rcases hCut.choose_spec.2 with ⟨hsX, hcX, hL⟩ | ⟨hsY, hcY, hL⟩ | ⟨rC, ci, hx, hL⟩ | ⟨rC, ci, hx, hL⟩
    · obtain ⟨_, hP⟩ := pX.2 rfl hsX.symm
      have hQ := pY.1 (Or.inr fun _ => hsX ▸ bridge.pX_ne_pY.symm)
      simp only [↓reduceIte, Bool.false_eq_true] at hP hQ
      unfold fanGamShiftM0 at hQ; rw [gY, add_zero] at hQ
      obtain ⟨n0, n1⟩ := hNoP _ (Or.inl rfl) hsX
      obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => n0)
      obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => n1)
      simp only [eG0', Finset.sum_const_zero, add_zero] at hl0
      simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
      have hCL : cl = some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[ac.val]'hcX))) := hL
      exact hFn hd0 hd1 (cx := cw) (cy := 0) (c0 := 0) (c1 := 0) (by ring)
        (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.2 _ cX hcX]; exact hP)
        (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
    · obtain ⟨_, hP⟩ := pY.2 rfl hsY.symm
      have hQ := pX.1 (Or.inr fun _ => hsY ▸ bridge.pX_ne_pY)
      simp only [↓reduceIte, Bool.false_eq_true] at hP hQ
      unfold fanGamShiftM0 at hQ; rw [gX, add_zero] at hQ
      obtain ⟨n0, n1⟩ := hNoP _ (Or.inr rfl) hsY
      obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => n0)
      obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => n1)
      simp only [eG0', Finset.sum_const_zero, add_zero] at hl0
      simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
      have hCL : cl = some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[ac.val]'hcY))) := hL
      exact hFn hd0 hd1 (cx := 0) (cy := cw) (c0 := 0) (c1 := 0) (by ring)
        (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hQ)
        (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.2 _ cY hcY]; exact hP)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
    · obtain ⟨ho, ho1, nx, ny⟩ := _sec_disj s0 s1 i0 i1 S.internalCore0_disjoint_internalCore1
        dX0 dY0 (fun _ _ h => hpt.1 (Finset.mem_univ _) (Finset.mem_univ _) h.symm) p01 S.core0_inj
        (mC s0 p0 hLen0 rC ci _ hx)
      have hP := pX.1 (Or.inr fun _ => nx); have hQ := pY.1 (Or.inr fun _ => ny)
      simp only [↓reduceIte, Bool.false_eq_true] at hP hQ
      unfold fanGamShiftM0 at hP hQ; rw [gX, add_zero] at hP; rw [gY, add_zero] at hQ
      obtain ⟨d0, hd0, hl0⟩ := S0.2 rfl rC ci hx.choose ho hx.2
      obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => ho1)
      simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
      have hCL : cl = some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'hx.choose))) := hL
      exact hFn hd0 hd1 (cx := 0) (cy := 0) (c0 := cw) (c1 := 0) (by ring)
        (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hP)
        (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; exact hl0)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
    · obtain ⟨ho, ho0, nx, ny⟩ := _sec_disj s1 s0 i1 i0 S.internalCore0_disjoint_internalCore1.symm
        dX1 dY1 (fun _ _ h => hpt.2.1 (Finset.mem_univ _) (Finset.mem_univ _) h.symm)
        (fun r r' => (p01 r' r).symm) S.core1_inj (mC s1 p1 hLen1 rC ci _ hx)
      have hP := pX.1 (Or.inr fun _ => nx); have hQ := pY.1 (Or.inr fun _ => ny)
      simp only [↓reduceIte, Bool.false_eq_true] at hP hQ
      unfold fanGamShiftM0 at hP hQ; rw [gX, add_zero] at hP; rw [gY, add_zero] at hQ
      obtain ⟨d1, hd1, hl1⟩ := S1.2 rfl rC ci hx.choose ho hx.2
      obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => ho0)
      simp only [eG0', Finset.sum_const_zero, add_zero] at hl0
      have hCL : cl = some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'hx.choose))) := hL
      exact hFn hd0 hd1 (cx := 0) (cy := 0) (c0 := 0) (c1 := cw) (by ring)
        (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hP)
        (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0)
        (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; exact hl1)
  exact ⟨auto, ⟨{
    W := ctx.W
    hpsi := fun k => by rw [ctx.hWwL k, ctx.hWwR (ownerPrev D k)]; norm_num
    oracleCert := oc
    delaunaySlack := hSl.choose
    eq78Slack := hSl.choose_spec.choose
    delaunaySlack_nonneg := hSl.choose_spec.choose_spec.1
    eq78Slack_nonneg := hSl.choose_spec.choose_spec.2.1
    partition_atom_le := hSl.choose_spec.choose_spec.2.2 }⟩⟩

/-- Exact `e1Flag = true, gmm = 0, exclBkts = []` `d = 2` bundle exclusion using
`physicalEffFan ≤ gmc/gmt` directly (no spurious `maxCoreFanDegree + 1 ≤ gmc`). -/
theorem d2_bundle_e1_effFan_closed
    {spec : D2BundleSpec} (hg : D2BundleGuard spec)
    (hExclNil : spec.isMirrorOnlyExcl = false)
    (hNoSplit : spec.isCanonicalSplit = false)
    (hGmm0 : spec.gMinMax = 0)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2) (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (he1 : singleEarCount D = 1)
    (hB : spec.B = D.B) (hE1 : spec.e1 = 1)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ spec.aPairs)
    (hgEff : ∀ s ∈ ShellSites D,
      physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
        (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)) s ≤
      min spec.gMax spec.s1GMax)
    (hC4 : spec.allowC4 = 0 → singlePocketCount D = 0)
    (hC6 : spec.allowC6 = 0 → doublePocketCount D = 0) : False := by
  obtain ⟨payload, data, cert, hPay, hDec, hCert, hN, hBc, hE1c, hGmc, hGmt, hGmm,
    hAc4, hAc6, hAPairs, hExNil, _, _⟩ := hg
  have hExclNil' : cert.exclBkts = [] := hExNil hExclNil hNoSplit
  have hGmm0' : cert.hd.gmm = 0 := hGmm.trans hGmm0
  let hBnd0 := d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1)
  obtain ⟨isR, bridge', S', hC', _, hPr⟩ :=
    exists_reflected_canonical_gX_le_gY D hT hm30 hd2 bridge ha0 hPockets hBnd0
  let D' := optReflectCover isR D
  let hT' := optReflectCover_residualTarget isR D hT
  have hm' := (optReflectCover_m isR D).trans hm30
  have hd' := (optReflectCover_deepCount isR D).trans hd2
  have ha' := (optReflectCover_attachedLeafCount isR D hT.1).trans ha0
  let hReg := regimeD2_of_m30_d2 D' hT' hm' hd'
  let hCore := coreBlockCover_of_cover D' hT' ha'
  let hPockets' := optReflectCover_pockets isR D hPockets
  let hBnd := optReflectCover_d2OuterBoundaryRegime isR D hT.1 hBnd0
  let L := physicalD2SectorLayout_of_data D' hT' hReg S' hCore hPockets' hBnd
  obtain ⟨_, _, hD', hC'', hRun, hAux⟩ := checkK302PayloadFullTight_sound hPay
  rcases Option.some.inj (hDec.symm.trans hD') with rfl
  rcases Option.some.inj (hCert.symm.trans hC'') with rfl
  obtain ⟨sb, vb, hSV⟩ := k302_verifiedBundle_of_payload hRun hDec hCert
  have hB' : cert.hd.B = D'.B := (hBc.trans hB).trans (optReflectCover_B isR D).symm
  have hE1' : cert.hd.e1f = 1 := hE1c.trans hE1
  have hEn : enumerateD2Buckets cert.aPairs 30 D'.B cert.hd.gmc cert.hd.gmt
      cert.hd.gmm cert.hd.ac4 cert.hd.ac6 1 1 = some vb.enumBkts := by
    simpa [hN, hB', hE1', vb.header_zm] using vb.enum_eq
  have hCE := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_canonicalize_of_isCanonical hC'
  have hgEff' := optReflectCover_physicalEffFan_true_le isR hT ha0 hBnd0 hgEff
  have hgCE : ∀ s ∈ deepShellSites D', physicalEffFan D' hT' hCore hBnd s ≤ cert.hd.gmc :=
    fun s hs => (hgEff' s (Finset.mem_filter.mp hs).1).trans (by rw [hGmc]; exact Nat.min_le_left _ _)
  have hgTE : ∀ s ∈ pureShellSites D', physicalEffFan D' hT' hCore hBnd s ≤ cert.hd.gmt :=
    fun s hs => (hgEff' s (Finset.mem_filter.mp hs).1).trans (by rw [hGmt]; exact Nat.min_le_right _ _)
  have hC4' : cert.hd.ac4 = false → singlePocketCount D' = 0 := fun h => by
    rw [optReflectCover_singlePocketCount]
    exact hC4 (by rw [hAc4] at h; cases hc : spec.allowC4 <;> simp_all)
  have hC6' : cert.hd.ac6 = false → doublePocketCount D' = 0 := fun h => by
    rw [optReflectCover_doublePocketCount]
    exact hC6 (by rw [hAc6] at h; cases hc : spec.allowC6 <;> simp_all)
  have hE1B : (cert.hd.e1f != 0) = true := by rw [hE1']; rfl
  have hPairsLe := (DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumerateD2Buckets_sound hEn).2.2.2.2.1
  have hL0Hi : L.L0 ≤ (S'.a0 - 1) * cert.hd.gmc + L.pockets0.card * cert.hd.gmt := by
    rw [← DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore0_add_pockets0 D' hT' hReg S' hCore hPockets' hBnd]
    have h1 : (∑ s ∈ S'.internalCore0, physicalEffFan D' hT' hCore hBnd s) ≤
        S'.internalCore0.card * cert.hd.gmc := by
      calc _ ≤ ∑ _s ∈ S'.internalCore0, cert.hd.gmc :=
            Finset.sum_le_sum fun s hs => hgCE s (by rw [S'.deepShellSites_eq_union]; simp [hs])
        _ = _ := by simp
    have h2 : (∑ s ∈ L.pockets0, physicalEffFan D' hT' hCore hBnd s) ≤
        L.pockets0.card * cert.hd.gmt := by
      calc _ ≤ ∑ _s ∈ L.pockets0, cert.hd.gmt :=
            Finset.sum_le_sum fun s hs => hgTE s (by rw [← L.pockets_union]; exact Finset.mem_union_left _ hs)
        _ = _ := by simp
    have hC0 : S'.internalCore0.card = S'.a0 - 1 := S'.internalCore0_card
    rw [hC0] at h1
    exact Nat.add_le_add h1 h2
  have hL1Hi : L.L1 ≤ (S'.a1 - 1) * cert.hd.gmc + L.pockets1.card * cert.hd.gmt := by
    rw [← DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore1_add_pockets1 D' hT' hReg S' hCore hPockets' hBnd]
    have h1 : (∑ s ∈ S'.internalCore1, physicalEffFan D' hT' hCore hBnd s) ≤
        S'.internalCore1.card * cert.hd.gmc := by
      calc _ ≤ ∑ _s ∈ S'.internalCore1, cert.hd.gmc :=
            Finset.sum_le_sum fun s hs => hgCE s (by rw [S'.deepShellSites_eq_union]; simp [hs])
        _ = _ := by simp
    have h2 : (∑ s ∈ L.pockets1, physicalEffFan D' hT' hCore hBnd s) ≤
        L.pockets1.card * cert.hd.gmt := by
      calc _ ≤ ∑ _s ∈ L.pockets1, cert.hd.gmt :=
            Finset.sum_le_sum fun s hs => hgTE s (by rw [← L.pockets_union]; exact Finset.mem_union_right _ hs)
        _ = _ := by simp
    have hC1 : S'.internalCore1.card = S'.a1 - 1 := S'.internalCore1_card
    rw [hC1] at h1
    exact Nat.add_le_add h1 h2
  have hPM' : (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ cert.aPairs.toList := by
    rw [hCE]
    have hPr' : (L.toBucket.a0, L.toBucket.a1) =
        (min (TwoDeepSectorData.ofBridge D bridge).a0 (TwoDeepSectorData.ofBridge D bridge).a1,
         max (TwoDeepSectorData.ofBridge D bridge).a0 (TwoDeepSectorData.ofBridge D bridge).a1) := by
      exact hPr
    rw [hPr']
    exact hAPairs _ hPairMem
  have hMemCanon : L.toBucket ∈ vb.enumBkts.toList := by
    have hEffEq := _eff_eq (D := D') (hT := hT') (hReg := hReg) (S := S') (hCore := hCore)
      (hPockets := hPockets') (hBnd := hBnd)
    obtain ⟨bs, hE', hm⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.PhysicalD2SectorLayout.canonicalBucket_mem_enumerateD2Buckets
      hReg L hPairsLe hPM'
      (by have hx := hgCE bridge'.pX (by rw [S'.deepShellSites_eq_union]; simp); rw [hEffEq.1] at hx; exact hx)
      (by have hy := hgCE bridge'.pY (by rw [S'.deepShellSites_eq_union]; simp); rw [hEffEq.2.1] at hy; exact hy)
      (by
        intro r; let g := extractStepGeo0 S' hCore hPockets' r
        change match g.kind with | .c2 => True | .c4 => cert.hd.ac4 = true | .c6 _ => cert.hd.ac6 = true
        cases hk : g.kind with
        | c2 => trivial
        | c4 => cases hc : cert.hd.ac4 <;> [exact absurd (hC4' hc) (Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩).ne'; rfl]
        | c6 d => cases hc : cert.hd.ac6 <;> [exact absurd (hC6' hc) (by obtain ⟨w', _, _, _, hD, _⟩ := g.c6_spec d hk; exact (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hD⟩).ne'); rfl])
      (by
        intro r; let g := extractStepGeo1 S' hCore hPockets' r
        change match g.kind with | .c2 => True | .c4 => cert.hd.ac4 = true | .c6 _ => cert.hd.ac6 = true
        cases hk : g.kind with
        | c2 => trivial
        | c4 => cases hc : cert.hd.ac4 <;> [exact absurd (hC4' hc) (Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩).ne'; rfl]
        | c6 d => cases hc : cert.hd.ac6 <;> [exact absurd (hC6' hc) (by obtain ⟨w', _, _, _, hD, _⟩ := g.c6_spec d hk; exact (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hD⟩).ne'); rfl])
      hL0Hi hL1Hi (Or.inl hGmm0')
    have hEq := Option.some.inj (hE'.symm.trans hEn)
    rw [← hEq, ← hCE]; exact hm
  have hCv := List.all_eq_true.mp vb.family_complement L.toBucket hMemCanon
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_map] at hCv
  rcases hCv with ⟨_, rfl, dp, hM, hEq⟩ | hEx
  · exact DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.d2_bucket_partition_excluded (bundles := [vb.unifiedCert])
      (expectedBkts := [L.toBucket])
      (by
        unfold checkD2BundlePartition
        simp only [List.all_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem,
          decide_eq_true_eq, List.mem_map]
        intro _ hb; subst hb; exact ⟨vb.unifiedCert, rfl, ⟨dp, hM, hEq⟩⟩)
      (by simp [vb.check_bundle]) (List.mem_singleton_self L.toBucket)
      (fun _ hc dp' hM' hEq' => by
        simp only [List.mem_singleton] at hc; subst hc
        have hmem := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hM')
        have hD : vb.unifiedCert.bucketDPs.getD hmem.choose defaultBucketDP = dp' := by
          rw [array_getD_eq_getElem _ hmem.choose_spec.choose, hmem.choose_spec.choose_spec]
        have hEx := bkt_om_e1_effFan (hReg := hReg) (hbi := by rw [← vb.bucketDPs_size]; exact hmem.choose_spec.choose)
          hSV hAux hN hB' hE1B (by rw [hD]; exact hEq') hgCE hgTE hC4' hC6' hGmm0'
        exact DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.d2BucketRealization_of_cover hT' vb.check_bundle hM'
          (hD ▸ DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2PhysicalBinding_of_generated_cert
            (extractD2PhysicalSectorTrace_of_data D' hT' hReg S' hCore hPockets' hBnd)
            hEx.choose (Classical.choice hEx.choose_spec)))
  · rw [hExclNil'] at hEx; cases hEx

/-! ## Section 4: Fast Combinatorial Helpers & Single/Mirror/`d2Split33` Wrappers -/

private theorem sector_pair_eq_of_bridges {D : RadialStrictVoronoiCover 30 radius}
    (b0 b' : TwoDeepBridge D) :
    let S0 := TwoDeepSectorData.ofBridge D b0
    let S' := TwoDeepSectorData.ofBridge D b'
    (min S'.a0 S'.a1, max S'.a0 S'.a1) = (min S0.a0 S0.a1, max S0.a0 S0.a1) := by
  intro S0 S'
  have hb0 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sector_pair_bounds S0
  have hb' := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sector_pair_bounds S'
  have hp : ({b'.d0, b'.d1} : Finset (Fin D.m)) = {b0.d0, b0.d1} :=
    b'.deep_eq.symm.trans b0.deep_eq
  have hm : b'.d0 ∈ ({b0.d0, b0.d1} : Finset (Fin D.m)) ∧
      b'.d1 ∈ ({b0.d0, b0.d1} : Finset (Fin D.m)) := by rw [← hp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hM : max (siteDegree D b'.d0) (siteDegree D b'.d1) =
      max (siteDegree D b0.d0) (siteDegree D b0.d1) := by
    rcases hm.1 with a | a <;> rcases hm.2 with b | b
    · exact absurd (a.trans b.symm) b'.d0_ne_d1
    · rw [a, b]
    · rw [a, b, max_comm]
    · exact absurd (a.trans b.symm) b'.d0_ne_d1
  exact Prod.ext (by omega) (by omega)

private def checkPairsRange (sumLo sumHi maxA : Nat) (excl target : List (Nat × Nat)) : Bool :=
  (List.range (maxA + 1)).all fun a0 =>
    (List.range (maxA + 1)).all fun a1 =>
      if decide (2 ≤ a0) && decide (a0 ≤ a1) && decide (sumLo ≤ a0 + a1) &&
          decide (a0 + a1 ≤ sumHi) && !excl.contains (a0, a1) then
        target.contains (a0, a1)
      else true

private theorem mem_of_checkPairsRange {sumLo sumHi maxA : Nat}
    {excl target : List (Nat × Nat)}
    (h : checkPairsRange sumLo sumHi maxA excl target = true)
    {a0 a1 : Nat} (h2 : 2 ≤ a0) (hord : a0 ≤ a1) (hmax : a1 ≤ maxA)
    (hlo : sumLo ≤ a0 + a1) (hhi : a0 + a1 ≤ sumHi) (hne : (a0, a1) ∉ excl) :
    (a0, a1) ∈ target := by
  have h0 := List.all_eq_true.mp h a0 (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 a1 (List.mem_range.mpr (by omega))
  have hne' : excl.contains (a0, a1) = false := by
    cases hx : excl.contains (a0, a1) <;> [rfl; exact absurd (List.contains_iff_mem.mp hx) hne]
  simp only [h2, hord, hlo, hhi, hne', decide_true, Bool.true_and, Bool.not_false,
    ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h1
  exact h1

private theorem pureShell_card_le_core_sum_of_c2_zero
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd2 : deepCount D = 2) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hc2 : doublePocketCount D = 0) :
    (pureShellSites D).card ≤ S.a0 + S.a1 := by
  let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
  let hCore := coreBlockCover_of_cover D hT ha0
  let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  have hSumLe : ∀ (n : Nat) (f : Fin n → DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2BlockKind),
      (∀ r : Fin n, blockEarDelta (f r) ≤ 1) →
      ((List.finRange n).map fun r => blockEarDelta (f r)).sum ≤ n := by
    intro n f hf
    have hAux : ∀ (xs : List (Fin n)), (xs.map fun r => blockEarDelta (f r)).sum ≤ xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons x rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hf x; omega
    simpa using hAux (List.finRange n)
  have h0 : L.pockets0.card ≤ S.a0 := by
    rw [← L.ears0_eq]
    refine hSumLe S.a0 L.blockKind0 fun r => ?_
    let g := extractStepGeo0 S hCore hPockets r
    change blockEarDelta g.kind ≤ 1
    cases hk : g.kind with
    | c2 => decide
    | c4 => decide
    | c6 d =>
      obtain ⟨w', _, _, _, hDbl, _⟩ := g.c6_spec d hk
      have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, hDbl⟩
      omega
  have h1 : L.pockets1.card ≤ S.a1 := by
    rw [← L.ears1_eq]
    refine hSumLe S.a1 L.blockKind1 fun r => ?_
    let g := extractStepGeo1 S hCore hPockets r
    change blockEarDelta g.kind ≤ 1
    cases hk : g.kind with
    | c2 => decide
    | c4 => decide
    | c6 d =>
      obtain ⟨w', _, _, _, hDbl, _⟩ := g.c6_spec d hk
      have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, hDbl⟩
      omega
  have hPC : L.pockets0.card + L.pockets1.card = (pureShellSites D).card := by
    rw [← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union]
  omega

private theorem fanDegree_pureShell_le_max {D : RadialStrictVoronoiCover 30 radius}
    {g : Nat} (hgC : maxCoreFanDegree D ≤ g) (hgT : maxTipFanDegree D ≤ g) :
    ∀ s ∈ pureShellSites D, fanDegree D s ≤ g := fun s hs => by
  by_cases htip : s ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketSites D
  · exact (Finset.le_sup (f := fanDegree D) htip).trans hgT
  · exact (Finset.le_sup (f := fanDegree D)
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hs).1, htip⟩)).trans hgC

private theorem fanDegree_pureShell_le_tip_of_c2_zero {D : RadialStrictVoronoiCover 30 radius}
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hc2 : doublePocketCount D = 0) {g : Nat} (hgT : maxTipFanDegree D ≤ g) :
    ∀ s ∈ pureShellSites D, fanDegree D s ≤ g := fun s hs => by
  rw [pureShellSites_eq_singlePocketSites_of_c2_zero D hPockets hc2] at hs
  exact (Finset.le_sup (f := fanDegree D) hs).trans hgT

private theorem sector_pair_eq_bounds {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    {maxDeg : Nat} (hDeg : ∀ z ∈ DeepSites D, siteDegree D z ≤ maxDeg) :
    2 ≤ min S.a0 S.a1 ∧ min S.a0 S.a1 ≤ max S.a0 S.a1 ∧
    max S.a0 S.a1 + 2 ≤ maxDeg ∧
    min S.a0 S.a1 + max S.a0 S.a1 + (pureShellSites D).card = shellCount D := by
  have hb := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sector_pair_bounds S
  have hd0 := hDeg bridge.d0 bridge.d0_mem_deep
  have hd1 := hDeg bridge.d1 bridge.d1_mem_deep
  exact ⟨hb.1, hb.2.1, by omega, hb.2.2.1⟩

private theorem d2_close_single (hSG : D2SectorGuards) (bi : Nat) (hbi : bi < 60)
    (hMir : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).isMirrorOnlyExcl = false)
    (hSpl : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).isCanonicalSplit = false)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2) (ha0 : attachedLeafCount D = 0)
    (hq0 : quadCapCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (he1 : singleEarCount D = 0)
    (hB : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).B = D.B)
    (hE1 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).e1 = 0)
    (hPair : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b';
      (min S.a0 S.a1, max S.a0 S.a1) ∈
        (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).aPairs)
    (hgC : maxCoreFanDegree D ≤ (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMax)
    (hgT : ∀ s ∈ pureShellSites D, fanDegree D s ≤
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).s1GMax)
    (hC4 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC4 = 0 →
      singlePocketCount D = 0)
    (hC6 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC6 = 0 →
      doublePocketCount D = 0)
    (hMM : 0 < (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax →
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax ≤ maxCoreFanDegree D ∨
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax ≤ maxTipFanDegree D) :
    False := by
  obtain ⟨payload, data, cert, hPay, hDec, hCert, hN, hBc, hE1c, hGmc, hGmt, hGmm,
    hAc4, hAc6, hAPairs, hExNil, _, _⟩ := hSG bi hbi
  exact d2_full_dichotomy_final_closed D hT hm30 hd2 ha0 hq0 hPockets false (by simpa using he1)
    (.single payload data cert hPay hDec hCert hN (hBc.trans hB)
      (by simp [hE1c, hE1]) (fun b' => hAPairs _ (hPair b'))
      (by simpa [hGmc] using hgC) (fun s hs => by simpa [hGmt] using hgT s hs)
      (fun h => hC4 (by rw [hAc4] at h; cases h' : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC4 <;> simp_all))
      (fun h => hC6 (by rw [hAc6] at h; cases h' : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC6 <;> simp_all))
      (by simpa [hGmm] using hMM) (hExNil hMir hSpl))

private theorem d2_close_mirror (hSG : D2SectorGuards) (bi : Nat) (hbi : bi < 60)
    (hMir : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).isMirrorOnlyExcl = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2) (ha0 : attachedLeafCount D = 0)
    (hq0 : quadCapCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (he1 : singleEarCount D = 0)
    (hB : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).B = D.B)
    (hE1 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).e1 = 0)
    (hPair : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b';
      (min S.a0 S.a1, max S.a0 S.a1) ∈
        (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).aPairs)
    (hgC : maxCoreFanDegree D ≤ (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMax)
    (hgT : ∀ s ∈ pureShellSites D, fanDegree D s ≤
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).s1GMax)
    (hC4 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC4 = 0 →
      singlePocketCount D = 0)
    (hC6 : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC6 = 0 →
      doublePocketCount D = 0)
    (hMM : 0 < (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax →
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax ≤ maxCoreFanDegree D ∨
      (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).gMinMax ≤ maxTipFanDegree D) :
    False := by
  obtain ⟨payload, data, cert, hPay, hDec, hCert, hN, hBc, hE1c, hGmc, hGmt, hGmm,
    hAc4, hAc6, hAPairs, _, hExMir, _⟩ := hSG bi hbi
  exact d2_full_dichotomy_final_closed D hT hm30 hd2 ha0 hq0 hPockets false (by simpa using he1)
    (.mirror payload data cert hPay hDec hCert (hExMir hMir) hN (hBc.trans hB)
      (by simp [hE1c, hE1]) (fun b' => hAPairs _ (hPair b'))
      (by simpa [hGmc] using hgC) (fun s hs => by simpa [hGmt] using hgT s hs)
      (fun h => hC4 (by rw [hAc4] at h; cases h' : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC4 <;> simp_all))
      (fun h => hC6 (by rw [hAc6] at h; cases h' : (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi)).allowC6 <;> simp_all))
      (by simpa [hGmm] using hMM))

private def checkSplit33BundleMeta : Bool :=
  d2Split33Table.all fun sp =>
    (List.range sp.bundleIdxs.length).all fun p =>
      let bi := sp.bundleIdxs.getD p 0
      match d2BundleTable[bi]? with
      | none => false
      | some s =>
        decide (bi < 60) && (s.bundleIdx == bi) &&
        (s.B == 17) && (s.e1 == 0) && (s.gMax == 3) && (s.s1GMax == 3) &&
        (s.gMinMax == 3) && (s.allowC4 == 1) && (s.allowC6 == 0) &&
        s.aPairs.contains (sp.a0, sp.a1)

private theorem split33BundleMeta_ok : checkSplit33BundleMeta = true := by
  decide +kernel

private theorem mk_split33_assign (hSG : D2SectorGuards) :
    ∀ sp ∈ d2Split33Table, ∃ payloads, D2Split33PairOk d2Oracle sp payloads := by
  intro sp hsp
  have hMeta := List.all_eq_true.mp split33BundleMeta_ok sp hsp
  have hPart : ∀ p < sp.bundleIdxs.length,
      let bi := sp.bundleIdxs.getD p 0
      ∃ (pl : Payload) (data : Array Int) (cert : K302FullCert),
        checkK302PayloadFullTight d2Oracle pl = true ∧
        pl.decode = some data ∧ decodeK302FullCert data = some cert ∧
        cert.hd.nTarget = 30 ∧ cert.hd.B = 17 ∧ cert.hd.e1f = 0 ∧
        cert.hd.gmc = 3 ∧ cert.hd.gmt = 3 ∧ cert.hd.gmm = 3 ∧
        cert.hd.ac4 = true ∧ cert.hd.ac6 = false ∧
        (sp.a0, sp.a1) ∈ cert.aPairs.toList ∧
        ∀ b ∈ selectOwned (DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumCanonByL sp.a0 sp.a1) sp.owners p,
          ofCovBucket b ∉ cert.exclBkts := by
    intro p hp
    have hM := List.all_eq_true.mp hMeta p (List.mem_range.mpr hp)
    dsimp only at hM
    set bi := sp.bundleIdxs.getD p 0
    have hlt : bi < d2BundleTable.length := by
      cases h : d2BundleTable[bi]? with
      | none => simp [h] at hM
      | some s => exact (List.getElem?_eq_some_iff.mp h).1
    have hlt60 : bi < 60 := by rw [← d2BundleTable_summary_ok.1]; exact hlt
    rw [List.getElem?_eq_getElem hlt] at hM
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hM
    rcases hM with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hBIdx⟩, hB17⟩, hE1⟩, hGm⟩, hGt⟩, hGmm⟩, hAc4⟩, hAc6⟩, hPair⟩
    obtain ⟨pl, data, cert, hPay, hDec, hCert, hN, hBc, hE1c, hGmc, hGmt, hGmmC,
      hAc4c, hAc6c, hAPairs, _, _, hExSpl⟩ := hSG bi hlt60
    exact ⟨pl, data, cert, hPay, hDec, hCert, hN,
      hBc.trans hB17, hE1c.trans hE1, hGmc.trans hGm, hGmt.trans hGt, hGmmC.trans hGmm,
      by rw [hAc4c, hAc4]; rfl, by rw [hAc6c, hAc6]; rfl,
      hAPairs _ hPair, hExSpl sp hsp p hp hBIdx.symm⟩
  let pls : List Payload := (List.range sp.bundleIdxs.length).map fun p =>
    if h : p < sp.bundleIdxs.length then (hPart p h).choose else ⟨0, ""⟩
  refine ⟨pls, by simp [pls], ?_, ?_⟩
  · intro pl hpl
    rcases List.mem_map.mp hpl with ⟨p, hp, rfl⟩
    have hlt : p < sp.bundleIdxs.length := List.mem_range.mp hp
    simp only [hlt, ↓reduceDIte]
    exact (hPart p hlt).choose_spec.choose_spec.choose_spec.1
  · dsimp only
    intro p hp
    exact ⟨(hPart p hp).choose, (hPart p hp).choose_spec.choose,
      (hPart p hp).choose_spec.choose_spec.choose, by simp [pls, hp],
      (hPart p hp).choose_spec.choose_spec.choose_spec.2⟩

private theorem d2_close_split33 (hSG : D2SectorGuards)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : deepCount D = 2) (ha0 : attachedLeafCount D = 0)
    (hq0 : quadCapCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB17 : D.B = 17) (he1 : singleEarCount D = 0)
    (hPair : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b';
      (min S.a0 S.a1, max S.a0 S.a1) ∈
        ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] : List (Nat × Nat)))
    (hgC : maxCoreFanDegree D ≤ 3) (hgT : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3)
    (hC6 : doublePocketCount D = 0)
    (hMM : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D) : False :=
  d2_full_dichotomy_final_closed D hT hm30 hd2 ha0 hq0 hPockets false (by simpa using he1)
    (.split33 hB17 rfl hPair hgC hgT hC6 hMM (mk_split33_assign hSG))

/-! ## Section 5: Master `refuteK3TwoDeep_of_guards` Theorem (`12` Cells, `24` Sub-Boxes) -/

private theorem check_b0_pairs_ok :
    checkPairsRange 6 10 7 [(4, 5)] (d2BundleTable[0]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = true := by
  decide +kernel

private theorem check_b6_pairs_ok :
    checkPairsRange 5 9 6 [(4, 5)] (d2BundleTable[6]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = true := by
  decide +kernel

private theorem check_b20_pairs_ok :
    checkPairsRange 5 8 6 [(4, 4)] (d2BundleTable[20]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = true := by
  decide +kernel

private theorem check_b35_pairs_ok :
    checkPairsRange 10 10 6 [] (d2BundleTable[35]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = true := by
  decide +kernel

private theorem check_b36_pairs_ok :
    checkPairsRange 11 11 9 [] (d2BundleTable[36]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = true := by
  decide +kernel

private theorem check_split33_pairs_ok :
    checkPairsRange 6 10 7 []
      [(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] = true := by
  decide +kernel

private theorem check_16_0_pairs_ok :
    checkPairsRange 10 10 7 [] [(3,7),(4,6),(5,5)] = true := by decide +kernel
private theorem check_16_1_pairs_ok :
    checkPairsRange 9 9 7 [] [(2,7),(3,6),(4,5)] = true := by decide +kernel
private theorem check_17_c2_1_pairs_ok :
    checkPairsRange 8 8 7 [] [(2,6),(3,5),(4,4)] = true := by decide +kernel
private theorem check_18_c2_0_c1_1_pairs_ok :
    checkPairsRange 9 9 6 [] [(3,6),(4,5)] = true := by decide +kernel
private theorem check_18_c2_1_c1_0_pairs_ok :
    checkPairsRange 8 8 6 [] [(2,6),(3,5),(4,4)] = true := by decide +kernel

private theorem constPair_of_eq {D : RadialStrictVoronoiCover 30 radius}
    (b0 : TwoDeepBridge D) {p : Nat × Nat} {ps : List (Nat × Nat)}
    (h0 : (min (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1,
           max (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1) = p)
    (hp : p ∈ ps) :
    ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b';
      (min S.a0 S.a1, max S.a0 S.a1) ∈ ps := fun b' => by
  show (min (TwoDeepSectorData.ofBridge D b').a0 (TwoDeepSectorData.ofBridge D b').a1,
        max (TwoDeepSectorData.ofBridge D b').a0 (TwoDeepSectorData.ofBridge D b').a1) ∈ ps
  rw [sector_pair_eq_of_bridges b0 b', h0]; exact hp

/-- Discharges every `k3TwoDeep` sub-box inside `ActivePartitionTable.actualActivePartitionCerts`,
matching the Exact type signature of `CoveragePartition.KernelDispatch.refuteK3TwoDeep`. -/
theorem refuteK3TwoDeep_of_guards
    (hSG : D2SectorGuards) (hPeels : D2PeelCallbacks) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
    ∀ spec ∈ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs, ∀ box : DomainBox,
      extractDomainPoint D ∈ box →
    (∃ cert ∈ actualActivePartitionCerts,
      cert.cellId = .multiDeep spec ∧ (box, .k3TwoDeep) ∈ cert.subBoxes) → False := by
  intro D hT spec _ box hIn ⟨cert, hcertMem, _, hsbMem⟩
  have hListed : box ∈ expectedK3TwoDeepBoxes := by
    have h1 := List.all_eq_true.mp allK3TwoDeepBoxes_listed_ok cert hcertMem
    have h2 := List.all_eq_true.mp h1 (box, .k3TwoDeep) hsbMem
    simpa using h2
  have hP := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.domainPoint_mem_props hIn
  have hProps : ∀ (hB hK he1 hc1L hc1H hc2 hgCL hgCH hgTL hgTH : Int),
      box = mkD2Box hB hK he1 hc1L hc1H hc2 hgCL hgCH hgTL hgTH →
      D.m = 30 ∧ (D.B : Int) = hB ∧ (shellCount D : Int) = hK ∧ deepCount D = 2 ∧
      (singleEarCount D : Int) = he1 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
      (hc1L ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ hc1H) ∧
      (doublePocketCount D : Int) = hc2 ∧
      (hgCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ hgCH) ∧
      (hgTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ hgTH) := by
    intro hB hK he1 hc1L hc1H hc2 hgCL hgCH hgTL hgTH hbox
    subst hbox
    dsimp only [mkD2Box, IntInterval.point] at hP
    refine ⟨(by omega : D.m = 30), (by omega : (D.B : Int) = hB),
      (by omega : (shellCount D : Int) = hK), (by omega : deepCount D = 2),
      (by omega : (singleEarCount D : Int) = he1), (by omega : quadCapCount D = 0),
      (by omega : attachedLeafCount D = 0),
      (by omega : hc1L ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ hc1H),
      (by omega : (doublePocketCount D : Int) = hc2),
      (by omega : hgCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ hgCH),
      (by omega : hgTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ hgTH)⟩
  simp only [expectedK3TwoDeepBoxes, List.mem_cons, List.not_mem_nil, or_false] at hListed
  rcases hListed with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h
  -- 1. md[16]: B=16, K=12, e1=0, c1=0, c2=1, gCore≤2, gTip=0 -> bundles [8,9,10]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 16 12 0 0 0 1 0 2 0 0 h
    have hB16 : D.B = 16 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.1 hB16 hE0
    have hT' := fanDegree_pureShell_le_max (D := D) (g := 2) (by omega) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_16_0_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact d2_close_mirror hSG 8 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 9 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 10 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 2. md[17]: B=16, K=12, e1=0, c1=1, c2=1, gCore≤2, gTip∈[1,2] -> bundles [14,15,16]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 16 12 0 1 1 1 0 2 1 2 h
    have hB16 : D.B = 16 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.1 hB16 hE0
    have hT' := fanDegree_pureShell_le_max (D := D) (g := 2) (by omega) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_16_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact d2_close_mirror hSG 14 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 15 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 16 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB16.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 3. md[60]: B=17, K=11, e1=0, c1=0, c2=0, gCore≤2, gTip=0 -> bundle [36]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 0 0 0 0 2 0 0 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    exact d2_close_single hSG 36 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
      (fun b' => by
        have hx := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sector_pair_bounds (TwoDeepSectorData.ofBridge D b')
        exact mem_of_checkPairsRange check_b36_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (Nat.le_trans (by omega) (by decide : 2 ≤ _))
      (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 2 ≤ _))
      (fun _ => by omega) (fun _ => by omega) (fun h => absurd h (by decide))
  -- 4. md[61] [0,2]x[1,2]: B=17, c1=1, c2=0 -> bundle [0]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 0 0 2 1 2 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    exact d2_close_single hSG 0 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
      (fun b' => by
        have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
        exact mem_of_checkPairsRange check_b0_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by intro he; rw [List.mem_singleton] at he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega))
      (Nat.le_trans (by omega) (by decide : 2 ≤ _))
      (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 2 ≤ _))
      (fun h => absurd h (by decide)) (fun _ => by omega) (fun h => absurd h (by decide))
  -- 5. md[61] [3,3]x[1,3]: B=17, c1=1, c2=0 -> d2Split33
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 0 3 3 1 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    exact d2_close_split33 hSG D hT hm30 hd2 ha0 hq0 hPk hB17 hE0
      (fun b' => by have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg; exact mem_of_checkPairsRange check_split33_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (by omega) (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega)) (by omega) (Or.inl (by omega))
  -- 6. md[61] [0,2]x[3,3]: B=17, c1=1, c2=0 -> d2Split33
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 0 0 2 3 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    exact d2_close_split33 hSG D hT hm30 hd2 ha0 hq0 hPk hB17 hE0
      (fun b' => by have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg; exact mem_of_checkPairsRange check_split33_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (by omega) (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega)) (by omega) (Or.inr (by omega))
  -- 7. md[62] [0,2]x[1,2]: B=17, c1∈[2,5], c2=0 -> bundles [0,1]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 2 5 0 0 2 1 2 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    have hT' := fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (g := 2) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    by_cases h45 : (min (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1,
        max (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1) = (4, 5)
    · exact d2_close_single hSG 1 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 h45 (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 0 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (fun b' => by
          have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
          have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2
            (TwoDeepSectorData.ofBridge D b') ha0 hPk
            (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
          exact mem_of_checkPairsRange check_b0_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega)
            (fun hm => h45 ((sector_pair_eq_of_bridges b0 b').symm.trans (List.mem_singleton.mp hm))))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega) (fun h => absurd h (by decide))
  -- 8. md[62] [3,3]x[1,3]: B=17, c1∈[2,5], c2=0 -> d2Split33
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 2 5 0 3 3 1 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    exact d2_close_split33 hSG D hT hm30 hd2 ha0 hq0 hPk hB17 hE0
      (fun b' => by
        have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
        have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2 (TwoDeepSectorData.ofBridge D b') ha0 hPk
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
        exact mem_of_checkPairsRange check_split33_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (by omega) (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega)) (by omega) (Or.inl (by omega))
  -- 9. md[62] [0,2]x[3,3]: B=17, c1∈[2,5], c2=0 -> d2Split33
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 2 5 0 0 2 3 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    exact d2_close_split33 hSG D hT hm30 hd2 ha0 hq0 hPk hB17 hE0
      (fun b' => by
        have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
        have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2 (TwoDeepSectorData.ofBridge D b') ha0 hPk
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
        exact mem_of_checkPairsRange check_split33_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (by omega) (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega)) (by omega) (Or.inr (by omega))
  -- 10. md[63] [0,2]x[0,0]: B=17, c1=0, c2=1 -> bundles [11,12,13]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 0 0 1 0 2 0 0 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    have hT' := fanDegree_pureShell_le_max (D := D) (g := 2) (by omega) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_16_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact d2_close_mirror hSG 11 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 12 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 13 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 11. md[63] [3,3]x[0,0]: B=17, c1=0, c2=1 -> (4,5) mirror [59], (2,7)|(3,6) hFd150
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 0 0 1 3 3 0 0 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_16_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact hPeels.hFd150 D hT hm30 hB17 hd2 hE0 hq0 ha0 (by omega) (by omega) (by omega) (by omega) b0 (by simp [hPr])
    · exact hPeels.hFd150 D hT hm30 hB17 hd2 hE0 hq0 ha0 (by omega) (by omega) (by omega) (by omega) b0 (by simp [hPr])
    · exact d2_close_mirror hSG 59 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_max (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide))
        (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 12. md[64] [0,2]x[1,2]: B=17, c1=1, c2=1 -> bundles [17,18,19]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 1 0 2 1 2 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    have hT' := fanDegree_pureShell_le_max (D := D) (g := 2) (by omega) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_17_c2_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact d2_close_mirror hSG 17 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_mirror hSG 18 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 19 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 13. md[64] [3,3]x[1,3]: B=17, c1=1, c2=1 -> [57,58] + hFd201
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 1 3 3 1 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_17_c2_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact hPeels.hFd201 D hT hm30 hB17 hd2 hE0 hq0 ha0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) b0 hPr
    · exact d2_close_mirror hSG 57 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_max (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
    · exact d2_close_single hSG 58 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_max (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 14. md[64] [0,2]x[3,3]: B=17, c1=1, c2=1 -> [57,58] + hFd201
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 17 11 0 1 1 1 0 2 3 3 h
    have hB17 : D.B = 17 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB17 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_17_c2_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact hPeels.hFd201 D hT hm30 hB17 hd2 hE0 hq0 ha0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) b0 hPr
    · exact d2_close_mirror hSG 57 (by decide) rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_max (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
    · exact d2_close_single hSG 58 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB17.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_max (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 15. md[123]: B=18, K=10, e1=0, c1=0, c2=0, gCore≤3, gTip=0 -> bundle [35]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 0 0 0 0 3 0 0 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    exact d2_close_single hSG 35 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
      (fun b' => by have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg; exact mem_of_checkPairsRange check_b35_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega) (by simp))
      (Nat.le_trans (by omega) (by decide : 4 ≤ _))
      (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 4 ≤ _))
      (fun _ => by omega) (fun _ => by omega) (fun h => absurd h (by decide))
  -- 16. md[124] [0,2]x[1,2]: B=18, c1=1, c2=0 -> (3,6) [20], (4,5) [21]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 1 1 0 0 2 1 2 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    have hT' := fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (g := 2) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_18_c2_0_c1_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr
    · exact d2_close_single hSG 20 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 21 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 17. md[124] [3,4]x[1,3]: B=18, c1=1, c2=0 -> (3,6) [6], (4,5) [7]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 1 1 0 3 4 1 3 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_18_c2_0_c1_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr
    · exact d2_close_single hSG 6 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 4 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega)
        (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
    · exact d2_close_single hSG 7 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 4 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 4 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega)
        (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 18. md[124] [0,2]x[3,3]: B=18, c1=1, c2=0 -> (3,6) [6], (4,5) [7]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 1 1 0 0 2 3 3 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_18_c2_0_c1_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr
    · exact d2_close_single hSG 6 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 4 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 3 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega)
        (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
    · exact d2_close_single hSG 7 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 4 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 4 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega)
        (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 19. md[124] [0,4]x[4,4]: B=18, c1=1, c2=0 -> (4,5) [7], (3,6) hFd181
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 1 1 0 0 4 4 4 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_18_c2_0_c1_1_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr
    · exact hPeels.hFd181 D hT hm30 hB18 hd2 hE0 hq0 ha0 (by omega) (by omega) (by omega) (by omega) b0 hPr
    · exact d2_close_single hSG 7 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 4 ≤ _))
        (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 4 ≤ _))
        (fun h => absurd h (by decide)) (fun _ => by omega)
        (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 20. md[125] [0,2]x[1,2]: B=18, c1∈[2,5], c2=0 -> (4,4) [21], rest [20]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 2 5 0 0 2 1 2 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    have hT' := fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (g := 2) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    by_cases h44 : (min (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1,
        max (TwoDeepSectorData.ofBridge D b0).a0 (TwoDeepSectorData.ofBridge D b0).a1) = (4, 4)
    · exact d2_close_single hSG 21 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 h44 (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 20 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (fun b' => by
          have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
          have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2
            (TwoDeepSectorData.ofBridge D b') ha0 hPk
            (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
          exact mem_of_checkPairsRange check_b20_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega)
            (fun hm => h44 ((sector_pair_eq_of_bridges b0 b').symm.trans (List.mem_singleton.mp hm))))
        (Nat.le_trans (by omega) (by decide : 2 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 2 ≤ _))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 21. md[125] [3,3]x[1,3]: B=18, c1∈[2,5], c2=0 -> bundle [6]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 2 5 0 3 3 1 3 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    exact d2_close_single hSG 6 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
      (fun b' => by
        have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
        have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2 (TwoDeepSectorData.ofBridge D b') ha0 hPk
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
        exact mem_of_checkPairsRange check_b6_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega)
          (fun hm => by have h := List.mem_singleton.mp hm; have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega))
      (Nat.le_trans (by omega) (by decide : 4 ≤ _))
      (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 3 ≤ _))
      (fun h => absurd h (by decide)) (fun _ => by omega)
      (fun _ => Or.inl (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 22. md[125] [0,2]x[3,3]: B=18, c1∈[2,5], c2=0 -> bundle [6]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 2 5 0 0 2 3 3 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    exact d2_close_single hSG 6 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
      (fun b' => by
        have hx := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b') hDeg
        have hLo := pureShell_card_le_core_sum_of_c2_zero hT hm30 hd2 (TwoDeepSectorData.ofBridge D b') ha0 hPk
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false (by simpa using hE0)) (by omega)
        exact mem_of_checkPairsRange check_b6_pairs_ok hx.1 hx.2.1 (by omega) (by omega) (by omega)
          (fun hm => by have h := List.mem_singleton.mp hm; have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega))
      (Nat.le_trans (by omega) (by decide : 4 ≤ _))
      (fun s hs => Nat.le_trans (fanDegree_pureShell_le_tip_of_c2_zero hPk (by omega) (by omega) s hs) (by decide : 3 ≤ _))
      (fun h => absurd h (by decide)) (fun _ => by omega)
      (fun _ => Or.inr (Nat.le_trans (by decide : _ ≤ 3) (by omega)))
  -- 23. md[126]: B=18, K=10, e1=0, c1=0, c2=1, gCore≤3, gTip=0 -> bundles [2,3,4]
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 0 0 0 1 0 3 0 0 h
    have hB18 : D.B = 18 := by omega
    have hE0 : singleEarCount D = 0 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.1 hB18 hq0 hE0
    have hT' := fanDegree_pureShell_le_max (D := D) (g := 3) (by omega) (by omega)
    let b0 := twoDeepBridge_of_cover D hT hm30 hd2
    have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
    have hCase := mem_of_checkPairsRange check_18_c2_1_c1_0_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
    rcases hCase with hPr | hPr | hPr
    · exact d2_close_single hSG 2 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 3 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 3 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 3 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact d2_close_single hSG 4 (by decide) rfl rfl D hT hm30 hd2 ha0 hq0 hPk hE0 hB18.symm rfl
        (constPair_of_eq b0 hPr (by simp [d2BundleTable]))
        (Nat.le_trans (by omega) (by decide : 3 ≤ _))
        (fun s hs => Nat.le_trans (hT' s hs) (by decide : 3 ≤ _))
        (fun _ => by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  -- 24. md[134]: B=18, K=10, e1=1, c1=0, c2=1, gCore≤2, gTip=0 -> bundle [5] + hFd149 + hFd174
  · obtain ⟨hm30, hB, hK, hd2, he1, hq0, ha0, hc1, hc2, hgC, hgT⟩ := hProps 18 10 1 0 0 1 0 2 0 0 h
    have hB18 : D.B = 18 := by omega
    have hE1 : singleEarCount D = 1 := by omega
    have hPk := pureShell_pocket_conservation_of_cover D hT hm30
    have hDeg := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.2 hB18 hq0 hE1
    by_cases hEff3 : ∃ s ∈ ShellSites D,
        3 ≤ physicalEffFan D hT (coreBlockCover_of_cover D hT ha0)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using hE1)) s
    · exact hPeels.hFd174 D hT hq0 ha0 hE1 hm30 hB18 hd2 (by omega) (by omega) (by omega) (by omega) hEff3
    · push Not at hEff3
      let b0 := twoDeepBridge_of_cover D hT hm30 hd2
      have hb := sector_pair_eq_bounds (TwoDeepSectorData.ofBridge D b0) hDeg
      have hCase := mem_of_checkPairsRange check_18_c2_1_c1_0_pairs_ok hb.1 hb.2.1 (by omega) (by omega) (by omega) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
      rcases hCase with hPr | hPr | hPr
      · exact hPeels.hFd149 D hT hm30 hB18 hd2 hE1 hq0 ha0 (by omega) (by omega) (by omega) (by omega) b0 (by simp [hPr])
      · exact hPeels.hFd149 D hT hm30 hB18 hd2 hE1 hq0 ha0 (by omega) (by omega) (by omega) (by omega) b0 (by simp [hPr])
      · exact d2_bundle_e1_effFan_closed (hSG 5 (by decide)) rfl rfl rfl
          D hT hm30 hd2 b0 ha0 hq0 hPk hE1 hB18.symm rfl
          (by rw [show (d2BundleTable[5]'(by rw [d2BundleTable_summary_ok.1]; decide)).aPairs = [(4, 4)] by decide]; simp [hPr])
          (fun s hs => Nat.le_trans (by have := hEff3 s hs; omega : _ ≤ 2) (by decide : 2 ≤ _))
          (fun _ => by omega) (fun h => absurd h (by decide))

end

end DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch
