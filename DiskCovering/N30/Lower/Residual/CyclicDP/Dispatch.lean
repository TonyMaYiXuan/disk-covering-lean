module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.GlobalOracle
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part00
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part01
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part02
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part03
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
public import DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
public import DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds

/-!
`K3` (`k3Weighted` + `k3Tree`), `K5` (`GlobalOracle`), and `D1` (`oneDeepRing`)
dispatch module for `ActivePartitionTable.actualActivePartitionCerts`:

- **obligation (D1 half)**: `refuteOneDeepRing` closes all `3` `.oneDeepRing` summary
  cells in `actualActivePartitionCerts`:
  - `.d1CleanB1516` unconditionally via `Frontend.OverflowBounds.d1CleanB1516_closed`,
  - `.d1CleanB1719Main` and `.d1CleanB1719Missing3` via
    `OneDeep.OnlineVerifier.d1_clean_online_k2_closed` (parameterized over `hK2`, `hK4Side`,
    `hC2Le1`, `d1Payload`, `hD1Pay`).
- **obligation (guard interface)**: `K3ShardGuards` mirrors the exact boolean
  theorems proved in `CyclicDP.ShardGuards` (`PhysLeaf 14/14` online-sum & readiness,
  `PTree 64/64` catalog validity, `CyclicDP/Part00..03` `4/4` readiness,
  `GlobalOracle` `17/17` Hermitian + `3/3` Schur-RLT readiness) without directly
  importing `CyclicDP.ShardGuards`.
- **obligation (`K3` + `K5` per-cell dispatch)**:
  - `refuteK5Obstruction`: proved unconditionally (`0` `.k5Obstruction` sub-boxes
    appear directly in `actualActivePartitionCerts`; all `20` `GlobalOracle` bundles
    live inside `k3Tree` cells `md[25, 66, 70]`). Plus standalone
    `globalOracle_k5_*_closed` helpers bound directly to `GlobalOracle.checked`.
  - `refuteK3Weighted`: `decide +kernel`-verified classification of all `10`
    `k3Weighted` cells (`22` sub-boxes: `7` clean `e1 = 0` cells + `3` excised-ear
    `e1 = 1` cells `md[78, 79, 136]`), wired to `CyclicDP.SkeletonMatch.k3_cyclicDP_*_closed`
    with `CyclicDP.Part00..03.checked` and `K3ShardGuards` discharged automatically.
  - `refuteK3Tree`: `decide +kernel`-verified classification of all `10` `k3Tree`
    cells (`20` sub-boxes, all `a = e1 = e2 = c2 = 0`), wired to
    `CyclicDP.SkeletonMatch.k3_partitionTree_cell_assembly_closed` with
    `PartitionTree.checked`, `GlobalOracle.checked`, and `K3ShardGuards`
    (`ptree_catalogValid_ok`, `physLeaf_onlineSum_ok`) discharged automatically.

Zero `sorry`, zero `native_decide`, zero unfolding of irreducible `Payload` literals.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K301FullCert decodeK301FullCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DomainSpec SkelMeta LeafObligation PhysLeafCert)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree boundaryPrev seven_le_boundary oooBoundaryEdges
   zeroFanCount isSingleEar singleEarCount quadCapCount attachedLeafCount
   doublePocketCount RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   checkPhysLeafWordComplete dpShift excisedEarWord excisedCutPos
   domainPoint_mem_props NativeCandDischarge
   canonicalDihedralWord_length excisedEarWord_length excisedEarWord_sum_eq_B0
   excisedCutPos_lt_sum)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (GlobalOracleK5ShardWitness attachedLeafCount_zero_of_domainBox
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalAt k301LocalAt_fst buildE1StepTrace)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (mkSkelMeta301 befEdgeCount aftEdgeCount stepBndEdgeCount stepBndEdgeCounts_sum_eq_word_sum)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0 Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (checkPhysLeafOnlineSumPayload CyclicDPAutoMode)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkPTreeCatalogValid checkPTreeCatalogCoversHShell checkPhysLeafBundleReady
   checkCyclicDPBundleReady checkGlobalOracleReady
   PartitionTreeActiveWitness skelCatalogMatch_of_checkPTreeCoversHShell
   findGlobalOracleHermitianK1 findGlobalOracleHermitianIso findGlobalOracleSchurK1
   globalOracleK5_of_hermitianK1_find globalOracleK5_of_hermitianIso_find
   globalOracleK5_of_schurK1_find globalOracle_k5_leaf_closed
   k3_cyclicDP_cell_assembly_closed k3_cyclicDP_clean_box_assembly_closed
   k3_cyclicDP_excisedEar_box_assembly_closed k3_cyclicDP_gBounds_group_assembly_closed
   k3_partitionTree_cell_assembly_closed k3_partitionTree_skelPartition_assembly_closed)
open DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier
  (checkD1Online40RowsPayload d1_clean_online_k2_closed)

@[expose] public section

/-! ### Section 0: Exact Guard Interface & Shard Bridge Theorems -/

/-- Check that a `PartitionTree` payload decodes and satisfies `checkPTreeCatalogValid`. -/
def checkPTreePayloadCatalogValid (p : Payload) : Bool :=
  match decodePartitionTreeBundleFromPayload p with
  | some b => checkPTreeCatalogValid b
  | none => false

/-- Check that a `PhysLeaf` payload decodes and satisfies `checkPhysLeafBundleReady`. -/
def checkPhysLeafPayloadReady (p : Payload) : Bool :=
  match decodePhysLeafBundleFromPayload p with
  | some cert => checkPhysLeafBundleReady cert
  | none => false

/-- Check that a `CyclicDP` payload decodes and satisfies `checkCyclicDPBundleReady`. -/
def checkCyclicDPPayloadReady (p : Payload) : Bool :=
  match p.decode with
  | some arr =>
    match decodeK301FullCert arr with
    | some cert => checkCyclicDPBundleReady cert
    | none => false
  | none => false

/-- Exact `K3` + `K5` shard guard bundle matching `CyclicDP.ShardGuards` verbatim.
Passed as an explicit hypothesis so `CyclicDP.Dispatch` compiles standalone
without requiring `CyclicDP.ShardGuards` beforehand. -/
structure K3ShardGuards where
  physLeafTolFace : Int
  physLeafTolBnd : Int
  physLeaf_onlineSum_ok :
    PartitionTree.physLeafPayloads.all
      (fun p => checkPhysLeafOnlineSumPayload p physLeafTolFace physLeafTolBnd) = true
  physLeaf_ready_ok :
    PartitionTree.physLeafPayloads.all checkPhysLeafPayloadReady = true
  ptree_catalogValid_ok :
    PartitionTree.ptreePayloads.all checkPTreePayloadCatalogValid = true
  cyclicDP_part00_ready_ok :
    CyclicDP.Part00.payloads.all checkCyclicDPPayloadReady = true
  cyclicDP_part01_ready_ok :
    CyclicDP.Part01.payloads.all checkCyclicDPPayloadReady = true
  cyclicDP_part02_ready_ok :
    CyclicDP.Part02.payloads.all checkCyclicDPPayloadReady = true
  cyclicDP_part03_ready_ok :
    CyclicDP.Part03.payloads.all checkCyclicDPPayloadReady = true
  globalOracle_ready_ok :
    checkGlobalOracleReady GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads = true

/-- Combined `45`-bundle array spanning `CyclicDP.Part00..03`. -/
def cyclicDPAllPayloads : Array Payload :=
  CyclicDP.Part00.payloads ++ CyclicDP.Part01.payloads ++
  CyclicDP.Part02.payloads ++ CyclicDP.Part03.payloads

/-- Exact shard-level native check for `PartitionTree` (`64` ptree + `14` physLeaf). -/
theorem ptree_shard_native_ok :
    (PartitionTree.ptreePayloads.all checkNativePTreePayload &&
     PartitionTree.physLeafPayloads.all checkNativePhysLeafPayload) = true :=
  PartitionTree.checked

/-- Exact shard-level native check for `GlobalOracle` (`17` Hermitian + `3` Schur-RLT). -/
theorem globalOracle_shard_native_ok :
    (GlobalOracle.hermitianPayloads.all checkNativeHermitianPayload &&
     GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
     GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true :=
  GlobalOracle.checked

/-- Exact bundle counts for `PartitionTree` and `GlobalOracle` arrays. -/
theorem k3_k5_shard_sizes :
    PartitionTree.ptreePayloads.size = 64 ∧
    PartitionTree.physLeafPayloads.size = 14 ∧
    GlobalOracle.hermitianPayloads.size = 17 ∧
    GlobalOracle.schurPayloads.size = 3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Combined native check across all `45` bundles in `CyclicDP.Part00..03`. -/
theorem cyclicDP_allPayloads_native_ok :
    cyclicDPAllPayloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true := by
  unfold cyclicDPAllPayloads
  have h01 : (CyclicDP.Part00.payloads ++ CyclicDP.Part01.payloads).all
      (fun p => match p.decode with
        | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
        | none => false) = true := by
    rw [Array.all_append]
    exact (Bool.and_eq_true _ _).mpr ⟨CyclicDP.Part00.checked, CyclicDP.Part01.checked⟩
  have h012 : (CyclicDP.Part00.payloads ++ CyclicDP.Part01.payloads ++
      CyclicDP.Part02.payloads).all
      (fun p => match p.decode with
        | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
        | none => false) = true := by
    rw [Array.all_append]
    exact (Bool.and_eq_true _ _).mpr ⟨h01, CyclicDP.Part02.checked⟩
  rw [Array.all_append]
  exact (Bool.and_eq_true _ _).mpr ⟨h012, CyclicDP.Part03.checked⟩

/-- Combined `checkCyclicDPPayloadReady` across all `45` bundles in `CyclicDP.Part00..03`. -/
theorem K3ShardGuards.cyclicDP_allPayloads_ready_ok (hGuards : K3ShardGuards) :
    cyclicDPAllPayloads.all checkCyclicDPPayloadReady = true := by
  unfold cyclicDPAllPayloads
  have h01 : (CyclicDP.Part00.payloads ++ CyclicDP.Part01.payloads).all
      checkCyclicDPPayloadReady = true := by
    rw [Array.all_append]
    exact (Bool.and_eq_true _ _).mpr
      ⟨hGuards.cyclicDP_part00_ready_ok, hGuards.cyclicDP_part01_ready_ok⟩
  have h012 : (CyclicDP.Part00.payloads ++ CyclicDP.Part01.payloads ++
      CyclicDP.Part02.payloads).all checkCyclicDPPayloadReady = true := by
    rw [Array.all_append]
    exact (Bool.and_eq_true _ _).mpr ⟨h01, hGuards.cyclicDP_part02_ready_ok⟩
  rw [Array.all_append]
  exact (Bool.and_eq_true _ _).mpr ⟨h012, hGuards.cyclicDP_part03_ready_ok⟩

/-- Extract `checkPTreeCatalogValid b = true` for any slot `i < 64` in `PartitionTree.ptreePayloads`. -/
theorem K3ShardGuards.ptree_catalogValid_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < PartitionTree.ptreePayloads.size)
    {p : Payload} (hp : PartitionTree.ptreePayloads[i] = p)
    {b : PartitionTreeBundle} (hDec : decodePartitionTreeBundleFromPayload p = some b) :
    checkPTreeCatalogValid b = true := by
  have hSlot := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hGuards.ptree_catalogValid_ok i hi hp
  unfold checkPTreePayloadCatalogValid at hSlot
  rwa [hDec] at hSlot

/-- Extract `checkPhysLeafOnlineSumPayload` for any slot `i < 14` in `PartitionTree.physLeafPayloads`. -/
theorem K3ShardGuards.physLeaf_onlineSum_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < PartitionTree.physLeafPayloads.size)
    {p : Payload} (hp : PartitionTree.physLeafPayloads[i] = p) :
    checkPhysLeafOnlineSumPayload p hGuards.physLeafTolFace hGuards.physLeafTolBnd = true :=
  DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hGuards.physLeaf_onlineSum_ok i hi hp

/-- Extract `checkPhysLeafBundleReady` for any slot `i < 14` in `PartitionTree.physLeafPayloads`. -/
theorem K3ShardGuards.physLeaf_ready_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < PartitionTree.physLeafPayloads.size)
    {p : Payload} (hp : PartitionTree.physLeafPayloads[i] = p)
    {cert : PhysLeafCert} (hDec : decodePhysLeafBundleFromPayload p = some cert) :
    checkPhysLeafBundleReady cert = true := by
  have hSlot := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hGuards.physLeaf_ready_ok i hi hp
  unfold checkPhysLeafPayloadReady at hSlot
  rwa [hDec] at hSlot

/-- Extract `checkCyclicDPBundleReady` for any slot `i < 45` in `cyclicDPAllPayloads`. -/
theorem K3ShardGuards.cyclicDP_ready_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < cyclicDPAllPayloads.size)
    {p : Payload} (hp : cyclicDPAllPayloads[i] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert) :
    checkCyclicDPBundleReady cert = true := by
  have hSlot := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hGuards.cyclicDP_allPayloads_ready_ok i hi hp
  unfold checkCyclicDPPayloadReady at hSlot
  rw [hDec] at hSlot
  dsimp only at hSlot
  rwa [hCert] at hSlot

/-- Extract `checkCyclicDPBundleReady` from any single `CyclicDP.Part00..03` shard array. -/
theorem cyclicDP_ready_of_shard {payloads : Array Payload}
    (hReadyOk : payloads.all checkCyclicDPPayloadReady = true)
    (i : Nat) (hi : i < payloads.size)
    {p : Payload} (hp : payloads[i] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert) :
    checkCyclicDPBundleReady cert = true := by
  have hSlot := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hReadyOk i hi hp
  unfold checkCyclicDPPayloadReady at hSlot
  rw [hDec] at hSlot
  dsimp only at hSlot
  rwa [hCert] at hSlot

/-- Extract `GlobalOracle` Hermitian decode readiness for any slot `i < 17`. -/
theorem K3ShardGuards.hermitian_decodes_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < GlobalOracle.hermitianPayloads.size) :
    (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload GlobalOracle.hermitianPayloads[i]).isSome = true := by
  have hL := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.and_left hGuards.globalOracle_ready_ok
  exact DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all hL i hi

/-- Extract `GlobalOracle` Schur-RLT decode readiness for any slot `i < 3`. -/
theorem K3ShardGuards.schur_decodes_at (hGuards : K3ShardGuards)
    (i : Nat) (hi : i < GlobalOracle.schurPayloads.size) :
    (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload GlobalOracle.schurPayloads[i]).isSome = true := by
  have hR := DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.and_right hGuards.globalOracle_ready_ok
  exact DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all hR i hi

/-! ### Section 1: `D1` Summary Dispatch (`refuteOneDeepRing`, obligation D1 half) -/

/-- Check that every `.oneDeepRing` summary cell in `actualActivePartitionCerts`
is one of `.d1CleanB1516`, `.d1CleanB1719Main`, or `.d1CleanB1719Missing3`. -/
def checkOneDeepRingSummaryCases : Bool :=
  activeSummaryCells.all fun c =>
    actualActivePartitionCerts.all fun cert =>
      !(decide (cert.cellId = c.id) && decide (cert.primaryKernel = .oneDeepRing)) ||
      (decide (c.id = .summary .d1CleanB1516) ||
       decide (c.id = .summary .d1CleanB1719Main) ||
       decide (c.id = .summary .d1CleanB1719Missing3))

theorem checkOneDeepRingSummaryCases_ok : checkOneDeepRingSummaryCases = true := by
  decide +kernel

theorem oneDeepRing_summary_cases
    {c : CoverageCell} (hc : c ∈ activeSummaryCells)
    {cert : CellCertificate} (hcert : cert ∈ actualActivePartitionCerts)
    (hid : cert.cellId = c.id) (hk : cert.primaryKernel = .oneDeepRing) :
    c.id = .summary .d1CleanB1516 ∨
    c.id = .summary .d1CleanB1719Main ∨
    c.id = .summary .d1CleanB1719Missing3 := by
  have h1 := List.all_eq_true.mp checkOneDeepRingSummaryCases_ok c hc
  have h2 := List.all_eq_true.mp h1 cert hcert
  simp only [hid, hk, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Exact `KernelDispatch.refuteOneDeepRing` handler closing all `3` `.oneDeepRing`
summary cells: `.d1CleanB1516` unconditionally via `Frontend.OverflowBounds`, and
`.d1CleanB1719Main` / `.d1CleanB1719Missing3` via `OneDeep.OnlineVerifier.d1_clean_online_k2_closed`. -/
theorem refuteOneDeepRing
    (hK2 : VoronoiK2OnlineUbSound)
    (hK4Side : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D →
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (hC2Le1 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D → doublePocketCount D ≤ 1)
    (d1Payload : Payload)
    (hD1Pay : checkD1Online40RowsPayload d1Payload = true) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ c ∈ activeSummaryCells, CellApplies D c.id →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = c.id ∧ cert.primaryKernel = .oneDeepRing) → False := by
  intro D hT c hc hApp ⟨cert, hcert, hid, hk⟩
  rcases oneDeepRing_summary_cases hc hcert hid hk with hEq | hEq | hEq
  · rw [hEq] at hApp
    exact DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.d1CleanB1516_closed D hT hApp
  · rw [hEq] at hApp
    have hR : RegimeD1Clean D := hApp.1
    exact d1_clean_online_k2_closed D hT hR (hC2Le1 D hT hR) (hK4Side D hT hR) hK2 d1Payload hD1Pay
  · rw [hEq] at hApp
    have hR : RegimeD1Clean D := hApp.1
    exact d1_clean_online_k2_closed D hT hR (hC2Le1 D hT hR) (hK4Side D hT hR) hK2 d1Payload hD1Pay

/-! ### Section 2: `GlobalOracle` / `K5` Dispatch (`refuteK5Obstruction` + helpers) -/

/-- No sub-box in `actualActivePartitionCerts` carries tag `.k5Obstruction`
(all `20` `GlobalOracle` bundles are referenced inside `k3Tree` cells `md[25, 66, 70]`). -/
def checkNoDirectK5SubBox : Bool :=
  actualActivePartitionCerts.all fun cert =>
    cert.subBoxes.all fun sb => sb.2 != .k5Obstruction

theorem checkNoDirectK5SubBox_ok : checkNoDirectK5SubBox = true := by
  decide +kernel

/-- Exact `KernelDispatch.refuteK5Obstruction` handler (unconditional, `0` hypotheses). -/
theorem refuteK5Obstruction :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k5Obstruction) ∈ cert.subBoxes) → False := by
  intro _ _ _ _ _ _ ⟨cert, hcert, _, hsb⟩
  have h1 := List.all_eq_true.mp checkNoDirectK5SubBox_ok cert hcert
  have h2 := List.all_eq_true.mp h1 _ hsb
  simp at h2

/-- Standalone `GlobalOracle` `K5` closure directly bound to `GlobalOracle.checked`. -/
theorem globalOracle_k5_witness_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (w : GlobalOracleK5ShardWitness D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads) :
    False :=
  globalOracle_k5_leaf_closed D hT ha0 he1 hq0 globalOracle_shard_native_ok w

/-- Close `D` via an exact-`k1Faces` Hermitian match in `GlobalOracle.hermitianPayloads`. -/
theorem globalOracle_k5_hermitianK1_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianK1 GlobalOracle.hermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = some (idx, cert)) :
    False :=
  globalOracle_k5_witness_closed D hT ha0 he1 hq0
    (globalOracleK5_of_hermitianK1_find D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads hFind)

/-- Close `D` via a dihedral-isomorphic Hermitian match in `GlobalOracle.hermitianPayloads`. -/
theorem globalOracle_k5_hermitianIso_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianIso GlobalOracle.hermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    False :=
  globalOracle_k5_witness_closed D hT ha0 he1 hq0
    (globalOracleK5_of_hermitianIso_find D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads
      isoShift isoMirror isoMap isoInv hFind)

/-- Close `D` via a dihedral-isomorphic Schur-RLT match in `GlobalOracle.schurPayloads`. -/
theorem globalOracle_k5_schurK1_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : SchurRLTCert}
    (hFind : findGlobalOracleSchurK1 GlobalOracle.schurPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    False :=
  globalOracle_k5_witness_closed D hT ha0 he1 hq0
    (globalOracleK5_of_schurK1_find D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads
      isoShift isoMirror isoMap isoInv hFind)

/-! ### Section 3: Exact `k3Weighted` & `k3Tree` Cell/Sub-Box Classification -/

/-- Exact list of `(idx, spec, ent)` indices in `multiDeepCellSpecs` owning at least
one sub-box tagged with kernel `k`. -/
def actualKernelCellIndices (k : WitnessKernel) : List Nat :=
  ((multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).zipIdx).filterMap fun ((spec, ent), i) =>
    if (ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).any (fun sb => sb.2 == k) then
      some i
    else none

/-- Exact list of `(spec, box)` sub-box pairs in `actualActivePartitionCerts`
tagged with kernel `k`. -/
def actualKernelSubBoxes (k : WitnessKernel) : List (MultiDeepCellSpec × DomainBox) :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).flatMap fun (spec, ent) =>
    (ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).filterMap fun sb =>
      if sb.2 == k then some (spec, sb.1) else none

theorem k3Weighted_cell_indices_eq :
    actualKernelCellIndices .k3Weighted = [19, 20, 21, 22, 67, 68, 69, 78, 79, 136] := by
  decide +kernel

theorem k3Weighted_cell_count : (actualKernelCellIndices .k3Weighted).length = 10 := by
  decide +kernel

theorem k3Weighted_subBox_count : (actualKernelSubBoxes .k3Weighted).length = 22 := by
  decide +kernel

theorem k3Tree_cell_indices_eq :
    actualKernelCellIndices .k3Tree = [13, 19, 25, 26, 28, 66, 70, 71, 128, 129] := by
  decide +kernel

theorem k3Tree_cell_count : (actualKernelCellIndices .k3Tree).length = 10 := by
  decide +kernel

theorem k3Tree_subBox_count : (actualKernelSubBoxes .k3Tree).length = 20 := by
  decide +kernel

/-- Every `k3Weighted` sub-box has `a ≤ 0`, `e2 ≤ 0`, and either `e1 ≤ 0` (`7` clean
cells) or `e1 = 1` (`3` excised-ear cells `md[78, 79, 136]`). -/
def checkK3WeightedSubBoxParams : Bool :=
  (actualKernelSubBoxes .k3Weighted).all fun (_, box) =>
    decide (box.a.hi ≤ 0 ∧ box.e2.hi ≤ 0 ∧ (box.e1.hi ≤ 0 ∨ (box.e1.lo = 1 ∧ box.e1.hi = 1)))

theorem checkK3WeightedSubBoxParams_ok : checkK3WeightedSubBoxParams = true := by
  decide +kernel

theorem k3Weighted_subBox_params {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Weighted) :
    box.a.hi ≤ 0 ∧ box.e2.hi ≤ 0 ∧ (box.e1.hi ≤ 0 ∨ (box.e1.lo = 1 ∧ box.e1.hi = 1)) := by
  have h := List.all_eq_true.mp checkK3WeightedSubBoxParams_ok (spec, box) hMem
  exact decide_eq_true_eq.mp h

/-- Every `k3Tree` sub-box has `a ≤ 0`, `e1 ≤ 0`, and `e2 ≤ 0`. -/
def checkK3TreeSubBoxParams : Bool :=
  (actualKernelSubBoxes .k3Tree).all fun (_, box) =>
    decide (box.a.hi ≤ 0 ∧ box.e1.hi ≤ 0 ∧ box.e2.hi ≤ 0)

theorem checkK3TreeSubBoxParams_ok : checkK3TreeSubBoxParams = true := by
  decide +kernel

theorem k3Tree_subBox_params {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) :
    box.a.hi ≤ 0 ∧ box.e1.hi ≤ 0 ∧ box.e2.hi ≤ 0 := by
  have h := List.all_eq_true.mp checkK3TreeSubBoxParams_ok (spec, box) hMem
  exact decide_eq_true_eq.mp h

/-- Extract membership in `actualKernelSubBoxes k` from any `KernelDispatch` sub-box goal. -/
theorem mem_actualKernelSubBoxes_of_cert {k : WitnessKernel}
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hEx : ∃ cert ∈ actualActivePartitionCerts,
      cert.cellId = .multiDeep spec ∧ (box, k) ∈ cert.subBoxes) :
    (spec, box) ∈ actualKernelSubBoxes k := by
  obtain ⟨cert, hcert, hid, hsb⟩ := hEx
  unfold actualActivePartitionCerts at hcert
  rcases List.mem_append.mp hcert with hSum | hMd
  · rw [List.mem_map] at hSum
    obtain ⟨s, _, rfl⟩ := hSum
    cases hid
  · rw [List.mem_map] at hMd
    obtain ⟨⟨spec', ent'⟩, hPairMem, rfl⟩ := hMd
    simp only [CellId.multiDeep.injEq] at hid
    subst hid
    unfold actualKernelSubBoxes
    rw [List.mem_flatMap]
    refine ⟨(spec', ent'), hPairMem, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨(box, k), hsb, by simp⟩

/-! ### Section 4: `k3Weighted` Dispatch (`10` cells, `22` sub-boxes, obligation) -/

/-- Exact dispatch-ready witness for one `k3Weighted` sub-box `(spec, box)` backed
by `cyclicDPAllPayloads` (`CyclicDP.Part00..03.checked` and `K3ShardGuards`
discharged automatically). Covers clean `e1 = 0` (`7` cells), excised-ear `e1 = 1`
(`md[78, 79, 136]`), and general `CyclicDPAutoMode` dispatch. -/
inductive K3WeightedSubBoxWitness
    (hGuards : K3ShardGuards)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (spec : MultiDeepCellSpec) (box : DomainBox)
    (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0) : Type where
  | ofCleanBox
      (he1Hi : box.e1.hi ≤ 0)
      (idx : Nat) (hIdx : idx < cyclicDPAllPayloads.size)
      (p : Payload) (heq : cyclicDPAllPayloads[idx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hBoxB : box.B.lo = (cert.B : Int) ∧ box.B.hi = (cert.B : Int))
      (K : Nat) (hBoxK : box.K.lo = (K : Int) ∧ box.K.hi = (K : Int))
      (hSkelsK : ∀ sk ∈ cert.skels.toList, sk.K = K)
      (hGmcOk : (box.gCore.hi ≤ (cert.gmc : Int) ∧ box.gTip.hi ≤ (cert.gmc : Int)) ∨
        (D.m = 30 ∧ gReqByB D.B ≤ cert.gmc))
      (hGmtOk : cert.gmc ≤ cert.gmt)
      (skIdx skShift : Nat) (mirror : Bool)
      (hFind :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        findSkelIdxByHShellDihedral cert.skels
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
          some (skIdx, skShift, mirror))
      (hGBounds :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
          lo ≤ (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ∧
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        ¬ ∃ i < K,
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD
            ((i + 1) % K) 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD ((i + 1) % K) 0 = 3)
      (match301 :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        let hSkLt : skIdx < cert.skels.size :=
          (findSkelIdxByHShellDihedral_sound D hT ha0 hK hFind).1
        let hSkK : (cert.skels.getD skIdx default).K = K := by
          have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
            simp [Array.getD, hSkLt]
          rw [hg]; exact hSkelsK _ (Array.getElem_mem_toList hSkLt)
        Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
          cert.modeId cert.psiMode (hK.trans hSkK.symm) skShift mirror)
  | ofExcisedEar
      (he1 : singleEarCount D = 1)
      (hq0 : quadCapCount D = 0)
      (idx : Nat) (hIdx : idx < cyclicDPAllPayloads.size)
      (p : Payload) (heq : cyclicDPAllPayloads[idx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (hE1Eq1 : cert.e1Flag = 1) (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
      (hB : D.B = cert.B)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
      (rCut : Nat)
      (hrCut : rCut < (excisedEarWord
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
          (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
          (dpShift (cert.skels.getD skIdx default).K
            (earFu0 (cert.skels.getD skIdx default) cert.modeId)
            skShift mirror) mirror) tCut).getD tCut 0)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
            (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
            (dpShift (cert.skels.getD skIdx default).K
              (earFu0 (cert.skels.getD skIdx default) cert.modeId)
              skShift mirror) mirror) tCut).getD t 0 ≤ cert.gmc)
      (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let meta_ := mkSkelMeta301 sk cert.modeId
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId)
              skShift mirror) mirror) tCut
        meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
      (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId)
              skShift mirror) mirror) tCut
        ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
          lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId)
              skShift mirror) mirror) tCut
        ¬ ∃ t < sk.K,
          w.getD t 0 = 0 ∧
          sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
          w.getD ((t + 1) % sk.K) 0 = 0 ∧
          sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3)
      (hExcMatch : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar)
        (hOOO : oooBoundaryEdges D =
          {boundaryPrev D kEar, kEar}),
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let dpSh := dpShift sk.K
          (earFu0 sk cert.modeId) skShift mirror
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
        let stepEdgeCounts := (List.range sk.K).map fun t =>
          stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
        let B0 := cert.B - 1
        let cutPos := excisedCutPos w tCut rCut
        let h7 := seven_le_boundary D
        let hB3 : 3 ≤ B0 := by omega
        let hWLen : w.length = sk.K :=
          (excisedEarWord_length _ _).trans
            (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
        let hWSum : w.sum = B0 := by
          dsimp only [B0]; rw [← hB]
          exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
        let hCut : cutPos < B0 := by
          rw [← hWSum]
          exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
        let hSecLen : stepEdgeCounts.length = sk.K := by simp [stepEdgeCounts]
        let hSecSum : stepEdgeCounts.sum = B0 := by
          dsimp only [stepEdgeCounts]; rw [← hWLen]
          exact (stepBndEdgeCounts_sum_eq_word_sum w
            (by rw [hWLen]; exact Nat.zero_lt_of_lt htCut)).trans hWSum
        let hStepCnt : ∀ t < sk.K, stepEdgeCounts.getD t 0 =
            befEdgeCount (k301LocalAt w t).1 +
            aftEdgeCount
              (k301LocalAt w ((t + 1) % sk.K)).1 :=
          fun t ht => by
            simp only [stepEdgeCounts, List.getD, List.getElem?_map, List.getElem?_range ht,
              Option.map_some, Option.getD_some, k301LocalAt_fst,
              stepBndEdgeCount]
        let tr := DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.buildE1MoveTrace sk.K cert.psiMode B0 cutPos w hB3 hCut hPsi
          stepEdgeCounts hSecLen hSecSum hStepCnt
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode 1 hK
          skShift mirror kEar hEar.1 w
          (buildE1StepTrace true
            (if cert.psiMode == 0 then .off else .cutEp) B0 cutPos stepEdgeCounts) tr)
  | ofAutoMode
      (idx : Nat) (hIdx : idx < cyclicDPAllPayloads.size)
      (p : Payload) (heq : cyclicDPAllPayloads[idx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (mode : CyclicDPAutoMode D hT
        (attachedLeafCount_zero_of_domainBox hInBox haHi) cert skIdx)

/-- Per-sub-box `k3Weighted` dispatch provider covering all `10` cells (`22` sub-boxes). -/
abbrev K3WeightedDispatchWitness (hGuards : K3ShardGuards) : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Weighted)
    (hInBox : extractDomainPoint D ∈ box),
    let hp := k3Weighted_subBox_params hMem
    Nonempty (K3WeightedSubBoxWitness hGuards D hT spec box hInBox hp.1 hp.2.1)

/-- Exact `KernelDispatch.refuteK3Weighted` handler covering all `10` `k3Weighted`
cells (`22` sub-boxes) in `actualActivePartitionCerts`. -/
theorem refuteK3Weighted
    (hK2 : VoronoiK2OnlineUbSound)
    (hGuards : K3ShardGuards)
    (hK3W : K3WeightedDispatchWitness hGuards) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Weighted) ∈ cert.subBoxes) → False := by
  intro D hT spec _ box hInBox hEx
  have hMem := mem_actualKernelSubBoxes_of_cert hEx
  have hp := k3Weighted_subBox_params hMem
  obtain ⟨w⟩ := hK3W D hT hMem hInBox
  cases w with
  | ofCleanBox he1Hi idx hIdx p heq data hDec cert hCert hE1Zero hC2Zero
      hBoxB K hBoxK hSkelsK hGmcOk hGmtOk skIdx skShift mirror hFind hGBounds hNoOrd00 match301 =>
    exact k3_cyclicDP_clean_box_assembly_closed hK2 D hT hInBox hp.1 he1Hi hp.2.1
      cyclicDP_allPayloads_native_ok idx hIdx heq hDec hCert
      (hGuards.cyclicDP_ready_at idx hIdx heq hDec hCert)
      hE1Zero hC2Zero hBoxB hBoxK hSkelsK hGmcOk hGmtOk hFind hGBounds hNoOrd00 match301
  | ofExcisedEar he1 hq0 idx hIdx p heq data hDec cert hCert hE1Eq1 hPsi hB
      skIdx hSkLt hK skShift mirror tCut htCut rCut hrCut hCoreLe hTipBounds
      hGBounds hNoOrd00 hExcMatch =>
    exact k3_cyclicDP_excisedEar_box_assembly_closed hK2 D hT
      (attachedLeafCount_zero_of_domainBox hInBox hp.1) he1 hq0
      cyclicDP_allPayloads_native_ok idx hIdx heq hDec hCert
      (hGuards.cyclicDP_ready_at idx hIdx heq hDec hCert)
      hE1Eq1 hPsi hB hSkLt hK skShift mirror tCut htCut rCut hrCut hCoreLe hTipBounds
      hGBounds hNoOrd00 hExcMatch
  | ofAutoMode idx hIdx p heq data hDec cert hCert skIdx hSkLt mode =>
    exact k3_cyclicDP_cell_assembly_closed hK2 D hT
      (attachedLeafCount_zero_of_domainBox hInBox hp.1)
      cyclicDP_allPayloads_native_ok idx hIdx heq hDec hCert
      (hGuards.cyclicDP_ready_at idx hIdx heq hDec hCert) hSkLt mode

/-- Re-export of the `4`-group `d = 3` `g_bounds` dispatch helper. -/
theorem k3Weighted_gBounds_group_closed
    {grp : D3GBoundsGroup} (hGrp : grp ∈ d3GBoundsGroups)
    {gMax : Nat} (hGMax : (gMax : Int) = grp.gMaxReq)
    {word : List Nat} (hLen : word.length = grp.isTip.length)
    (hLe : ∀ i < grp.isTip.length, word.getD i 0 ≤ gMax)
    (hTip : ∀ i < grp.isTip.length, grp.isTip.getD i false = true → 1 ≤ word.getD i 0)
    (hClose : ∀ bIdx ∈ grp.bundleIdxs, ∀ spec : D3CyclicBundleSpec,
      d3CyclicBundleTable[bIdx]? = some spec →
      (∀ c ∈ spec.gBounds, c.pos < word.length →
        c.lo ≤ (word.getD c.pos 0 : Int) ∧ (word.getD c.pos 0 : Int) ≤ c.hi) →
      False) :
    False :=
  k3_cyclicDP_gBounds_group_assembly_closed hGrp hGMax hLen hLe hTip hClose

/-! ### Section 5: `k3Tree` Dispatch (`10` cells, `20` sub-boxes, obligation) -/

/-- Exact dispatch-ready witness for one `k3Tree` sub-box `(spec, box)` backed
by `PartitionTree.checked`, `GlobalOracle.checked`, and `K3ShardGuards`
(`ptree_catalogValid_ok` and `physLeaf_onlineSum_ok` discharged automatically). -/
structure K3TreeSubBoxWitness
    (hGuards : K3ShardGuards)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (spec : MultiDeepCellSpec) (box : DomainBox)
    (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0) : Type where
  ptIdx : Nat
  hPtIdx : ptIdx < PartitionTree.ptreePayloads.size
  ptPayload : Payload
  hPtEq : PartitionTree.ptreePayloads[ptIdx] = ptPayload
  b : PartitionTreeBundle
  hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b
  hBoxN : box.m.lo = (b.dom.nTarget : Int) ∧ box.m.hi = (b.dom.nTarget : Int)
  hBoxB : box.B.lo = (b.dom.B : Int) ∧ box.B.hi = (b.dom.B : Int)
  hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int)
  hBoxD : box.d.lo = (b.dom.d : Int) ∧ box.d.hi = (b.dom.d : Int)
  hBoxGMax : (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
    (D.m = 30 ∧ gReqByB D.B ≤ b.dom.gMax)
  hBoxRegime : match b.dom.regime with
    | .all => True
    | .bh => box.regime.hasZ = false
    | .z => box.regime.hasBH = false
  hCat :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    checkPTreeCatalogCoversHShell b
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) = true
  hActive :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        Nonempty (PartitionTreeActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror
          PartitionTree.physLeafPayloads)
  hCand :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        NativeCandDischarge D hT ha0
  hK5 :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        GlobalOracleK5ShardWitness D hT ha0
          GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads

/-- Helper building a `PartitionTreeActiveWitness.ofPhysLeafOnlineSum` straight from
`K3ShardGuards` (no caller-supplied `hSumOk` proof required). -/
def ptActivePhysLeaf_of_guards
    (hGuards : K3ShardGuards)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size)
    (p : Payload) (heq : PartitionTree.physLeafPayloads[j] = p)
    (cert : PhysLeafCert) (hDec : decodePhysLeafBundleFromPayload p = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (hComplete : checkPhysLeafWordComplete cert sk.sid
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) :
    PartitionTreeActiveWitness D hT ha0 dom sk ob hK shift mirror
      PartitionTree.physLeafPayloads :=
  .ofPhysLeafOnlineSum j hj p heq cert hDec hN hB
    hGuards.physLeafTolFace hGuards.physLeafTolBnd hComplete
    (hGuards.physLeaf_onlineSum_at j hj heq)

/-- Per-sub-box `k3Tree` dispatch provider covering all `10` cells (`20` sub-boxes). -/
abbrev K3TreeDispatchWitness (hGuards : K3ShardGuards) : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ {spec : MultiDeepCellSpec} {box : DomainBox}
      (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
      (hInBox : extractDomainPoint D ∈ box),
      let hp := k3Tree_subBox_params hMem
      Nonempty (K3TreeSubBoxWitness hGuards D hT spec box hInBox hp.1 hp.2.1 hp.2.2)

/-- Exact `KernelDispatch.refuteK3Tree` handler covering all `10` `k3Tree`
cells (`20` sub-boxes) in `actualActivePartitionCerts`. -/
theorem refuteK3Tree
    (hK2 : VoronoiK2OnlineUbSound)
    (hGuards : K3ShardGuards)
    (hK3T : K3TreeDispatchWitness hGuards) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False := by
  intro D hT hNoCand spec _ box hInBox hEx
  have hMem := mem_actualKernelSubBoxes_of_cert hEx
  have hp := k3Tree_subBox_params hMem
  obtain ⟨w⟩ := hK3T D hT hNoCand hMem hInBox
  exact k3_partitionTree_cell_assembly_closed hK2 D hT hInBox hp.1 hp.2.1 hp.2.2
    ptree_shard_native_ok globalOracle_shard_native_ok
    w.ptIdx w.hPtIdx w.hPtEq w.hPtDec
    (hGuards.ptree_catalogValid_at w.ptIdx w.hPtIdx w.hPtEq w.hPtDec)
    w.hBoxN w.hBoxB w.hBoxK w.hBoxD w.hBoxGMax w.hBoxRegime
    w.hCat w.hActive w.hCand w.hK5

/-- Re-export of the `13`-cell skeleton-partition dispatch helper. -/
theorem k3Tree_skelPartition_closed
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels)
    (hClose : ∀ part ∈ sp.parts, (∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2) → False) :
    False :=
  k3_partitionTree_skelPartition_assembly_closed hSp hSid hClose

/-! ### Section 6: Combined `K3` + `D1` + `K5` Dispatch Bundle -/

/-- Exact 4-field slice of `CoveragePartition.KernelDispatch` owned by `CyclicDP.Dispatch`. -/
structure K3D1DispatchSlice where
  refuteOneDeepRing :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ c ∈ activeSummaryCells, CellApplies D c.id →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = c.id ∧ cert.primaryKernel = .oneDeepRing) → False
  refuteK3Weighted :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Weighted) ∈ cert.subBoxes) → False
  refuteK3Tree :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False
  refuteK5Obstruction :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k5Obstruction) ∈ cert.subBoxes) → False

/-- Assemble all `4` `KernelDispatch` fields (`oneDeepRing`, `k3Weighted`,
`k3Tree`, `k5Obstruction`) in one call for `Complete`. -/
theorem mkK3D1DispatchSlice
    (hK2 : VoronoiK2OnlineUbSound)
    (hGuards : K3ShardGuards)
    (hK4Side : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D →
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (hC2Le1 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D → doublePocketCount D ≤ 1)
    (d1Payload : Payload)
    (hD1Pay : checkD1Online40RowsPayload d1Payload = true)
    (hK3W : K3WeightedDispatchWitness hGuards)
    (hK3T : K3TreeDispatchWitness hGuards) :
    K3D1DispatchSlice where
  refuteOneDeepRing := refuteOneDeepRing hK2 hK4Side hC2Le1 d1Payload hD1Pay
  refuteK3Weighted := refuteK3Weighted hK2 hGuards hK3W
  refuteK3Tree := refuteK3Tree hK2 hGuards hK3T
  refuteK5Obstruction := refuteK5Obstruction

end

end DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
