module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public import DiskCovering.N30.Lower.Certificates.GlobalOracle
public import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public import DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
public import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public import DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracle
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
meta import DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances

/-!
Non-`corePeel` closure & critical audit layer for `PartitionTree.Dispatch`
(`Field #8`: `CoveragePartition.KernelDispatch.refuteK3Tree`).

Defines the non-`corePeel` obligation types and replacements corresponding to
`PartitionTree.Dispatch`, addressing the `B = 17` candidate split (`md[70]`) and
the `SkelBank00` binding invariants for `PartitionTree`:

1. **`hCand14` — Critical `B = 17` audit (`md[70]` `[42, 43, 46]`)**:
   - `md[25]` (`[0, 1, 3, 4, 5, 6, 7, 8, 9, 11]`, `10` bundles, `B = 16, K = 10, d = 4, cSS = 0`):
     `11` `.cand` leaves = `16` `(sid, word)` pairs, all `16/16` matching `FAM_07` (`B = 16`).
   - `md[26]` (`[58]`, `k3_n30_ear_w1_f2_k4e_5666_10of10_ptree`, `B = 16, K = 10, d = 4, cSS = 1`):
     NOTE `e1 = 0, e2 = 0, c1 = 1` (NOT `e1 = 1`! `c_SS = 1` is `singlePocketCount = 1`).
     `5` `.cand` leaves = `5` `(sid, word)` pairs (`sids ∈ {1452, 1454, 1485, 1487, 1489}`),
     all `5/5` matching `FAM_07` (`B = 16`).
     Together, `ptreeCandB16Idxs` (`11/14` bundles) = `16` `.cand` leaves = `21/21` `FAM_07`
     candidates (`84/84` $V_4$ embeddings, ALL `D.B = 16`), discharged by
     `k3TreeCand11_of_findCand21`.
   - `md[70]` (`[42, 43, 46]`, `3` bundles, **`B = 17, K = 9, d = 4, cSS = 0`**):
     `5` `.cand` leaves = `369` `(sid, word)` pairs (`[42]`: `116+116=232`, `[43]`: `5+116=121`,
     `[46]`: `16`), **NONE** in `FAM_07`! Every constructor of `NativeCandDischarge` requires
     `D.B = 16`, so `candB17_not_nativeCandDischarge` proves `K3TreeCand14Obligation` is
     **unprovable** on `[42, 43, 46]`. Their actual certificate exit is
     `PartitionTree.physLeafPayloads[8..13]` (`B = 17`, verified by
     `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok`) + `GlobalOracle.hermitianPayloads[14]`
     (`n30_b17_k9_d4_k4e2232_mirror_x_zf_bundle_herm`, `2` certs), wired in
     `candB17_excluded_of_physLeaf_or_oracle`.

2. **`hK5Nine` (`9/64` bundles, `17` `.k5` leaves, `335/335` certificate exact-sid words)**:
   - `md[25]` (`B = 16, K = 10, d = 4`): `[6(sid 312), 8(sid 314)]` (`2` `.k5` leaves, `71` words).
   - `md[66]` (`B = 17, K = 10, d = 3`): `[27(33), 28(34), 31(7), 34(33), 35(34), 37(6), 38(7)]`
     (`15` `.k5` leaves, `264` words).
   - Wires all `9/9` bundles to `globalOracleAllHermitianPayloads` (`GlobalOracle` `17` +
     `GlobalOracleShared` `1`/`2` certs) + `GlobalOracle.schurPayloads` (`3`) via
     `globalOracleAllK5_of_{hermitianK1,hermitianIso,schurK1}` and `k3TreeK5Nine_of_match`.

3. **`hActiveRest` (`7/7` `PhysPart00` + `1,039/1,039` `DPPart00..07`)**:
   - Verifies exact `7/7` `PhysPart00` headers (`nTarget = 30`, `B = [16,16,16,17,18,18,18]`,
     paired with `(pt=5,lid=1), (pt=6,lid=1), (pt=19,lid=3), (pt=30,lid=1), (pt=51,lid=0,1,2)`).
   - Discharges `Schema3SidOutcome` for both `.ofWordIn` (via
     `Bridges.NativePartitionTreeLeaves.schema3WordIn_excluded` and `k3OracleValid_of_schema3Certs`)
     and `.ofBucketedDP` (via `FixedSkeletonDP.fixed_skeleton_dp_excluded`).
   - Notes two signature constraints in `PartitionTree.Dispatch`:
     (a) `K3TreeActiveLeafObligation`'s `hSkAlign` quantifies `∀ sk: SkelS3, sk.hShell = hSk.sk.hShell`
         over *all* `SkelS3` instead of binding `sk` to `SkelBank00.find?`;
     (b) `K3Tree{ActiveLeaf,Cand14,K5Nine}Obligation` omit `hPtDec` (`b` bound to
         `PartitionTree.ptreePayloads[ptIdx]`).

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 DPBundleS3 DPLeafS3 BndTableS3 K2PoolS3 TermSpecS3
   decodeSkelBankS3 decodeDPBundleS3 compileConstraintsS3
   buildDPGraphS3 evalWordOneTableS3 nextStatesS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox extractDomainPoint)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysLeafCert K3OracleValid evalTableTermReal
   validatePartitionTree wordInObligation FixedSkeletonDPRealization
   fixed_skeleton_dp_excluded)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (attachedLeafCount oooBoundaryEdges singleEarCount quadCapCount)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation ofNKPartitionTreeBundle)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound Schema3SidOutcome schema3WordIn_excluded trFixedSkeletonDPCert
   physLeafTolDefault7 physLeaf7_active_excluded)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkNativeHermitianPayload checkNativeSchurPayload
   checkPhysLeafWordComplete checkPhysLeafWordComplete_sound
   domainPoint_mem_props NativeCandDischarge)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree
   GlobalOracleK5ShardWitness globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (checkPhysLeafOnlineSumPayload physLeaf_onlineSum_payload_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (findGlobalOracleHermitianK1 findGlobalOracleHermitianIso findGlobalOracleSchurK1
   globalOracleK5_of_hermitianK1_find globalOracleK5_of_hermitianIso_find
   globalOracleK5_of_schurK1_find rotateWordLeft)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
  (ptreeCandBundleIdxs ptreeK5BundleIdxs nativeCandDischarge_of_findCand21)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables (k3TreeSubBoxTable)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)

@[expose] public section

/-! ## Section 1: Exact `PartitionTree.Dispatch` Mirror Types -/

/-- Combined Hermitian array mirroring `PartitionTree.Dispatch.globalOracleAllHermitianPayloads`:
`GlobalOracle` (`17`) + `GlobalOracleShared` (`1` payload, `2` certs) = `18` payloads. -/
def globalOracleAllHermitianPayloads : Array Payload :=
  GlobalOracle.hermitianPayloads ++ GlobalOracleShared.hermitianPayloads

theorem globalOracleAllHermitianPayloads_size :
    globalOracleAllHermitianPayloads.size = 18 := rfl

theorem globalOracle_schurPayloads_size :
    GlobalOracle.schurPayloads.size = 3 := rfl

/-- Mirror of `PartitionTree.Dispatch.K3TreeLeafGuards`. -/
structure K3TreeLeafGuards : Prop where
  physPart00_size : PhysPart00.payloads.size = 7
  physPart00_default7_all :
    ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (PhysPart00.payloads[j]'(by rw [physPart00_size]; omega))
        (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2 = true
  globalOracleShared_herm_all_ok :
    GlobalOracleShared.hermitianPayloads.all checkNativeHermitianPayload = true
  dpPart_all64_verified :
    ∀ (_hK2 : VoronoiK2OnlineUbSound) (pi : Nat), pi < 64 →
      ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
        (piBun nChk : Nat) (mIn mOut : K2Memo),
        SkelBank00.skel_bank_2054.decode = some skelData ∧
        decodeSkelBankS3 skelData = some sb ∧
        PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt ∧
        NKK2MemoSound 218039432 1000000000 mIn ∧
        checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut)

theorem globalOracleAll_shard_native_ok_of_shared
    (hShared : GlobalOracleShared.hermitianPayloads.all checkNativeHermitianPayload = true) :
    (globalOracleAllHermitianPayloads.all checkNativeHermitianPayload &&
     GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
     GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true := by
  have hGO : (GlobalOracle.hermitianPayloads.all checkNativeHermitianPayload &&
      GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
      GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true :=
    GlobalOracle.checked
  simp only [Bool.and_eq_true] at hGO
  unfold globalOracleAllHermitianPayloads
  rw [Array.all_append]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hGO.1.1, hShared⟩, hGO.1.2⟩, hGO.2⟩

theorem globalOracleShared_herm_all_ok_native :
    GlobalOracleShared.hermitianPayloads.all checkNativeHermitianPayload = true := by
  native_decide

theorem globalOracleAll_shard_native_ok_unconditional :
    (globalOracleAllHermitianPayloads.all checkNativeHermitianPayload &&
     GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
     GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true :=
  globalOracleAll_shard_native_ok_of_shared globalOracleShared_herm_all_ok_native

/-! ## Section 2: `hK5Nine` (`9/64` Bundles, `17` `.k5` Leaves, `335/335` certificate Words) -/

/-- Exact K5 witness builders searching `globalOracleAllHermitianPayloads` (`17 + 1` payloads)
and `GlobalOracle.schurPayloads` (`3` payloads). -/
theorem globalOracleAllK5_of_hermitianK1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianK1 globalOracleAllHermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      globalOracleAllHermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_hermitianK1_find D hT ha0
    globalOracleAllHermitianPayloads GlobalOracle.schurPayloads hFind

theorem globalOracleAllK5_of_hermitianIso
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianIso globalOracleAllHermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      globalOracleAllHermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_hermitianIso_find D hT ha0
    globalOracleAllHermitianPayloads GlobalOracle.schurPayloads
    isoShift isoMirror isoMap isoInv hFind

theorem globalOracleAllK5_of_schurK1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : SchurRLTCert}
    (hFind : findGlobalOracleSchurK1 GlobalOracle.schurPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      globalOracleAllHermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_schurK1_find D hT ha0
    globalOracleAllHermitianPayloads GlobalOracle.schurPayloads
    isoShift isoMirror isoMap isoInv hFind

/-- Exact metadata table for all `9/9` K5-bearing `PartitionTree` bundles (`17` `.k5` leaves):
`(ptIdx, B, K, d, nK5Leaves)`. -/
def k5NineExpected : List (Nat × Nat × Nat × Nat × Nat) :=
  [(6, 16, 10, 4, 1), (8, 16, 10, 4, 1),
   (27, 17, 10, 3, 6), (28, 17, 10, 3, 2), (31, 17, 10, 3, 2),
   (34, 17, 10, 3, 2), (35, 17, 10, 3, 1), (37, 17, 10, 3, 1), (38, 17, 10, 3, 1)]

def checkK5NineBundleHeaders : Bool :=
  (k5NineExpected.map (·.1) == ptreeK5BundleIdxs) &&
  ((k5NineExpected.map (·.2.2.2.2)).sum == 17) &&
  k5NineExpected.all fun (pi, expB, expK, expD, expNK5) =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        let nK5 := (obs.filter fun o => match o.kind with | .k5 => true | _ => false).length
        (b.dom.nTarget == 30) && (b.dom.B == expB) && (b.dom.K == expK) &&
        (b.dom.d == expD) && (b.dom.cSS == 0) && (nK5 == expNK5)

theorem k5Nine_bundle_headers_and_leaf_count_ok :
    checkK5NineBundleHeaders = true := by
  native_decide

/-- Verify all `18` Hermitian payloads (`17` `GlobalOracle` + `1` `GlobalOracleShared`)
and all `3` Schur-RLT payloads decode cleanly with `n = 30` and `B ∈ {16, 17}`. -/
def checkGlobalOracleAllDecodes : Bool :=
  (globalOracleAllHermitianPayloads.size == 18) &&
  (GlobalOracle.schurPayloads.size == 3) &&
  globalOracleAllHermitianPayloads.all (fun p =>
    match decodeHermitianPayload p with
    | none => false
    | some arr =>
      !arr.isEmpty && arr.toList.all fun c : HermitianCert =>
        c.n == 30 && (c.B == 16 || c.B == 17)) &&
  GlobalOracle.schurPayloads.all (fun p =>
    match decodeSchurPayload p with
    | none => false
    | some arr =>
      !arr.isEmpty && arr.toList.all fun c : SchurRLTCert =>
        c.n == 30 && c.B == 17)

theorem globalOracleAll_decodes_ok : checkGlobalOracleAllDecodes = true := by
  native_decide

/-- Disjunctive K5 certificate-lookup hit covering all three `GlobalOracle` /
`GlobalOracleShared` search paths (`HermitianK1`, `HermitianIso`, `SchurK1`). -/
inductive K3TreeK5NineMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : Prop where
  | ofHermK1 (idx : Nat) (cert : HermitianCert)
      (hFind : findGlobalOracleHermitianK1 globalOracleAllHermitianPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = some (idx, cert))
  | ofHermIso (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (idx : Nat) (cert : HermitianCert)
      (hFind : findGlobalOracleHermitianIso globalOracleAllHermitianPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv = some (idx, cert))
  | ofSchurK1 (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (idx : Nat) (cert : SchurRLTCert)
      (hFind : findGlobalOracleSchurK1 GlobalOracle.schurPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv = some (idx, cert))

theorem K3TreeK5NineMatch.toWitness
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hM : K3TreeK5NineMatch D hT ha0) :
    GlobalOracleK5ShardWitness D hT ha0
      globalOracleAllHermitianPayloads GlobalOracle.schurPayloads := by
  cases hM with
  | ofHermK1 _ _ hF => exact globalOracleAllK5_of_hermitianK1 D hT ha0 hF
  | ofHermIso sh mir mp iv _ _ hF =>
    exact globalOracleAllK5_of_hermitianIso D hT ha0 sh mir mp iv hF
  | ofSchurK1 sh mir mp iv _ _ hF =>
    exact globalOracleAllK5_of_schurK1 D hT ha0 sh mir mp iv hF

/-- Exact mirror of `PartitionTree.Dispatch.K3TreeK5NineObligation`. -/
abbrev K3TreeK5NineObligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (_hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
    (b : PartitionTreeBundle)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror)),
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        GlobalOracleK5ShardWitness D hT ha0
          globalOracleAllHermitianPayloads GlobalOracle.schurPayloads

/-- Discharges `K3TreeK5NineObligation` from per-cover `K3TreeK5NineMatch` hits
(the `D`-to-`cert` K1-face isomorphism across the `9` bundles / `17` `.k5` leaves).
Note: `PartitionTree.Dispatch.K3TreeK5NineObligation` also omits `hPtDec`, which is
added in `K3TreeK5NineBoundObligation` below. -/
theorem k3TreeK5Nine_of_match
    (hMatch :
      ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
        {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
        (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (_hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
        (b : PartitionTreeBundle)
        (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
        {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
        (hFindSkel :
          let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
          let hK : shellCount D = b.dom.K := by
            have hp := (domainPoint_mem_props hInBox).2.2.1; omega
          findPTreeSkelCatalogMatch b
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
            some (sid, skCat, shift, mirror)),
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = b.dom.K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
        ∀ (obs : List LeafObligation),
          validatePartitionTree b.dom b.nLeaves b.tree = some obs →
          ∀ (ob : LeafObligation) (ws : List (List Nat)),
            ob ∈ obs → ob.kind = .k5 →
            (.wordInSet ws, true) ∈ ob.constraints →
            DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
            K3TreeK5NineMatch D hT ha0) :
    K3TreeK5NineObligation := by
  intro D hT box hInBox haHi ptIdx hK5 b hBoxK sid skCat shift mirror hFindSkel
    ha0 hK hSk obs hVal ob ws hob hk hc hw
  exact (hMatch D hT hInBox haHi ptIdx hK5 b hBoxK hFindSkel obs hVal ob ws hob hk hc hw).toWitness

/-- Bug-fixed `K5` obligation binding `b` to `PartitionTree.ptreePayloads[ptIdx]`. -/
abbrev K3TreeK5NineBoundObligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (_hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror)),
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        GlobalOracleK5ShardWitness D hT ha0
          globalOracleAllHermitianPayloads GlobalOracle.schurPayloads

/-! ## Section 3: `hCand14` — `11/14` `B = 16` Closure & Critical `md[70]` (`B = 17`) Audit -/

/-- Exact `11/14` `B = 16` candidate bundles (`md[25]` `[0,1,3..9,11]` + `md[26]` `[58]`),
accounting for all `16` `.cand` leaves = `21/21` `FAM_07` candidate leaves (`84/84` $V_4$). -/
def ptreeCandB16Idxs : List Nat :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 58]

/-- Exact `3/14` **`B = 17`** bundles (`md[70]` `[42, 43, 46]`, `5` `.cand` leaves = `369`
`(sid, word)` pairs) that are NOT `FAM_07` candidates and exit to `physLeafPayloads[8..13]`
+ `GlobalOracle.hermitianPayloads[14]` instead of `NativeCandDischarge`. -/
def ptreeCandB17Idxs : List Nat :=
  [42, 43, 46]

/-- Exact disjoint partition of `ptreeCandBundleIdxs` (`14`) into `11` (`B = 16`) + `3` (`B = 17`). -/
theorem cand14_partition_ok :
    (ptreeCandB16Idxs.length == 11 &&
     ptreeCandB17Idxs.length == 3 &&
     ptreeCandB16Idxs.all (fun i => !ptreeCandB17Idxs.contains i) &&
     ptreeCandBundleIdxs.all (fun i =>
       ptreeCandB16Idxs.contains i || ptreeCandB17Idxs.contains i) &&
     (ptreeCandB16Idxs ++ ptreeCandB17Idxs).all (fun i =>
       ptreeCandBundleIdxs.contains i)) = true := by
  decide +kernel

/-- Verify exact decoded `(nTarget, B, K, d, cSS, nCand)` for all `11` `B = 16` bundles
(`16` `.cand` leaves total: `11` in `md[25]` `cSS = 0` + `5` in `md[26]` `[58]` `cSS = 1`)
and all `3` `B = 17` bundles (`5` `.cand` leaves total in `md[70]`). -/
def checkCand14HeadersAndCounts : Bool :=
  let countCand (pi : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => none
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => none
      | some obs =>
        let nC := (obs.filter fun o => match o.kind with | .cand => true | _ => false).length
        some (b.dom.nTarget, b.dom.B, b.dom.K, b.dom.d, b.dom.cSS, nC)
  let ok16 := ptreeCandB16Idxs.all fun pi =>
    match countCand pi with
    | some (nT, B, K, d, cSS, nC) =>
      (nT == 30) && (B == 16) && (K == 10) && (d == 4) &&
      (cSS == (if pi == 58 then 1 else 0)) &&
      (nC == (if pi == 58 then 5 else if pi == 1 then 2 else 1))
    | none => false
  let ok17 := ptreeCandB17Idxs.all fun pi =>
    match countCand pi with
    | some (nT, B, K, d, cSS, nC) =>
      (nT == 30) && (B == 17) && (K == 9) && (d == 4) && (cSS == 0) &&
      (nC == (if pi == 46 then 1 else 2))
    | none => false
  let md26E1Zero :=
    k3TreeSubBoxTable.any fun e =>
      e.cellIdx == 26 && e.ptreeIdxs.contains 58 && e.gCoreLo == 0
  ok16 && ok17 && md26E1Zero

theorem cand14_b16_b17_headers_ok : checkCand14HeadersAndCounts = true := by
  native_decide

/-- **Unconditional Proof of `md[70]` Gap**: `NativeCandDischarge` has only three
constructors (`ofK1Iso`, `ofWordSetComplete`, `ofMatchesCandidateLeaf`), all requiring
`D.B = 16`. Hence NO cover `D` with `D.B = 17` (`md[70]`, `[42, 43, 46]`) can satisfy
`NativeCandDischarge D hT ha0`, proving `PartitionTree.Dispatch.K3TreeCand14Obligation`
must be split into `ptreeCandB16Idxs` (`11`) + `ptreeCandB17Idxs` (`3`). -/
theorem candB17_not_nativeCandDischarge
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hB17 : D.B = 17) :
    ¬ NativeCandDischarge D hT ha0 := by
  intro h
  cases h with
  | ofK1Iso _ hB16 _ _ _ _ _ => omega
  | ofWordSetComplete _ hB16 _ _ => omega
  | ofMatchesCandidateLeaf hB16 _ _ => omega

/-- Verify that `md[70]`'s actual certificate exit bundles are all present and `B = 17`-aligned:
- `PartitionTree.physLeafPayloads[8..13]` (`sk183_degs5_5`, `sk183_16`,
  `k4e2232_7nonmir_g0..2`, `k4e2232_h112`), all already online-K2 verified in
  `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok` (`tol = 10^15`);
- `GlobalOracle.hermitianPayloads[14]` (`n30_b17_k9_d4_k4e2232_mirror_x_zf_bundle_herm`,
  `2` certs, `n = 30, B = 17, K = 9, d = 4`). -/
def checkCandB17MD70ExitReady : Bool :=
  ([8, 9, 10, 11, 12, 13] : List Nat).all (fun j =>
    match PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload with
    | none => false
    | some c => (c.nTarget == 30) && (c.B == 17)) &&
  (match GlobalOracle.hermitianPayloads[14]?.bind decodeHermitianPayload with
   | none => false
   | some arr =>
     (arr.size == 2) && arr.toList.all fun c : HermitianCert =>
       c.n == 30 && c.B == 17 && c.K == 9 && c.d == 4)

theorem candB17_md70_phys_and_oracle_ready_ok :
    checkCandB17MD70ExitReady = true := by
  native_decide

/-- Exact `B = 17` replacement discharge for `md[70]` (`[42, 43, 46]`): closes via
`PartitionTree.physLeafPayloads[8..13]` (reusing `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok`)
OR `GlobalOracle.hermitianPayloads[14]` (reusing `GlobalOracle.checked`). -/
theorem candB17_excluded_of_physLeaf_or_oracle
    (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hExit :
      (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert) (sid : Nat),
        j ∈ ([8, 9, 10, 11, 12, 13] : List Nat) ∧
        decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
        cert.nTarget = D.m ∧ cert.B = D.B ∧
        checkPhysLeafWordComplete cert sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) ∨
      (∃ (cert : HermitianCert) (certs : Array HermitianCert) (h14 : 14 < GlobalOracle.hermitianPayloads.size),
        decodeHermitianPayload (GlobalOracle.hermitianPayloads[14]'h14) = some certs ∧
        cert ∈ certs.toList ∧
        DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.checkHermitianK1Match D.m D.B
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) cert = true)) :
    False := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  rcases hExit with ⟨j, hj, cert, sid, _, hDec, hN, hB, hComp⟩ | ⟨cert, certs, h14, hDec, hMem, hMatch⟩
  · have hSumOk := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok j hj
    exact physLeaf_onlineSum_payload_excluded_of_cover hK2 D hT ha0 hClean
      (PartitionTree.physLeafPayloads[j]'hj) hDec hN hB sid
      DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolFace DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolBnd
      (checkPhysLeafWordComplete_sound hComp) hSumOk
  · exact globalOracle_k5_shard_final_closed D hT ha0 he1 hq0 GlobalOracle.checked
      (.ofHermitianK1 14 h14 (GlobalOracle.hermitianPayloads[14]'h14) rfl certs hDec cert hMem hMatch)

/-- Clean `11/14` `B = 16` candidate obligation (`md[25]` `[0,1,3..9,11]` + `md[26]` `[58]`). -/
abbrev K3TreeCand11Obligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
      (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (_hCand11 : ptIdx ∈ ptreeCandB16Idxs)
      (b : PartitionTreeBundle)
      (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
      {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
      (hFindSkel :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = b.dom.K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        findPTreeSkelCatalogMatch b
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
          some (sid, skCat, shift, mirror)),
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .cand →
          (.wordInSet ws, true) ∈ ob.constraints →
          DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          NativeCandDischarge D hT ha0

/-- Closes `K3TreeCand11Obligation` directly via `nativeCandDischarge_of_findCand21` + `hNoCand`.
(Notice `hNoCand` gives `¬ MatchesCandidateLeaf D hB k`, so any `findCand21K1Iso` hit yields
`NativeCandDischarge`, which is also immediately contradictory via `candidate_leaf_excluded`!) -/
theorem k3TreeCand11_of_findCand21
    (hFind21 :
      ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
        {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
        (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (_hCand11 : ptIdx ∈ ptreeCandB16Idxs)
        (b : PartitionTreeBundle)
        (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
        {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
        (hFindSkel :
          let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
          let hK : shellCount D = b.dom.K := by
            have hp := (domainPoint_mem_props hInBox).2.2.1; omega
          findPTreeSkelCatalogMatch b
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
            some (sid, skCat, shift, mirror)),
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = b.dom.K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
        ∀ (obs : List LeafObligation),
          validatePartitionTree b.dom b.nLeaves b.tree = some obs →
          ∀ (ob : LeafObligation) (ws : List (List Nat)),
            ob ∈ obs → ob.kind = .cand →
            (.wordInSet ws, true) ∈ ob.constraints →
            DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
            ∃ (candShift : Nat) (isoMap isoInv : Array Nat) (k : Fin 21),
              D.m = 30 ∧ D.B = 16 ∧
              DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findCand21K1Iso
                (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k) :
    K3TreeCand11Obligation := by
  intro D hT _hNoCand box hInBox haHi ptIdx hCand11 b hBoxK sid skCat shift mirror hFindSkel
    ha0 hK hSk obs hVal ob ws hobMem hkind hc hw
  obtain ⟨candShift, isoMap, isoInv, k, hm, hB, hFind⟩ :=
    hFind21 D hT hInBox haHi ptIdx hCand11 b hBoxK hFindSkel obs hVal ob ws hobMem hkind hc hw
  exact nativeCandDischarge_of_findCand21 D hT ha0 hm hB candShift isoMap isoInv hFind

/-! ## Section 4: `hActiveRest` (`7/7` `PhysPart00` + `1,039/1,039` `DPPart00..07`) -/

/-- Exact `(ptIdx, lid)` table for the `7/7` active `LEAF_MODE_PHYS` leaves in
`PartitionTreeLeaves.PhysPart00.payloads` (index `4`, `pt=51, lid=0`, uses
`tol = 184467440737095`; all other `6` use `tol = 10^15`). -/
def physPart00Owners : List (Nat × Nat × Nat × Nat) :=
  [(5, 1, 16, 10), (6, 1, 16, 10), (19, 3, 16, 10), (30, 1, 17, 10),
   (51, 0, 18, 9), (51, 1, 18, 9), (51, 2, 18, 9)]

def checkPhysPart00Headers : Bool :=
  (PhysPart00.payloads.size == 7) &&
  (List.range 7).all fun j =>
    match PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload, physPart00Owners[j]? with
    | some cert, some (pi, lid, expB, expK) =>
      (cert.nTarget == 30) && (cert.B == expB) &&
      (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
       | none => false
       | some b =>
         (b.dom.B == expB) && (b.dom.K == expK) &&
         (match validatePartitionTreeFast b.dom b.nLeaves b.tree with
          | none => false
          | some obs => obs.any fun o => o.kind == .active lid))
    | _, _ => false

theorem physPart00_headers_ok : checkPhysPart00Headers = true := by
  native_decide

/-- Verify every `.wordInSet` constraint across all `64/64` `PartitionTree` bundles has
all words of exact length `b.dom.K` (discharging the `exclWords` length side-condition
across all `1,039/1,039` active DP leaves). -/
def checkPTreeAll64WordInSetLen : Bool :=
  (List.range 64).all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.constraints.all fun (pr, _) =>
            match pr with
            | .wordInSet ws => ws.all fun w => w.length == b.dom.K
            | _ => true

theorem ptree_all64_wordInSet_len_ok : checkPTreeAll64WordInSetLen = true := by
  native_decide

/-- Direct `K3OracleValid` constructor from `Schema3SidOutcome`'s `hFCert` and `hBCert`. -/
theorem k3OracleValid_of_schema3Certs
    {uNum uDen : Int} {pool : K2PoolS3} {faceB bndB : Array Int}
    (hFB : faceB.size = pool.fList.size) (hBB : bndB.size = pool.bList.size)
    {faceVal bndVal : Nat → ℝ}
    (hFLe : ∀ (i : Nat) (hi : i < pool.fList.size),
      K2FaceCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
        (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0) →
      faceVal i ≤ (faceB.getD i 0 : ℝ) / (S : ℝ))
    (hBLe : ∀ (j : Nat) (hj : j < pool.bList.size),
      K2BoundaryCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
        (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen (pool.bList[j]'hj))) (bndB.getD j 0) →
      bndVal j ≤ (bndB.getD j 0 : ℝ) / (S : ℝ))
    (hFCert : ∀ (i : Nat) (hi : i < pool.fList.size),
      K2FaceCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
        (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0))
    (hBCert : ∀ (j : Nat) (hj : j < pool.bList.size),
      K2BoundaryCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
        (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen (pool.bList[j]'hj))) (bndB.getD j 0)) :
    K3OracleValid faceB bndB faceVal bndVal where
  face_le idx hidx := hFLe idx (by omega) (hFCert idx (by omega))
  bnd_le idx hidx := hBLe idx (by omega) (hBCert idx (by omega))

/-- Real-cover dual-weight realization discharging BOTH constructors of
`Bridges.NativePartitionTreeLeaves.Schema3SidOutcome` (`ofWordIn` via `schema3WordIn_excluded`
and `ofBucketedDP` via `fixed_skeleton_dp_excluded`). -/
theorem schema3SidOutcome_excluded
    {bun : DPBundleS3} (hDenPos : 0 < bun.den)
    {dom : NativeKernel.VoronoiK3.DomainSpec} (hKPos : 0 < dom.K)
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (outcome : Schema3SidOutcome bun dom sk sid word resolved)
    (hWordInReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          K2FaceCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
            (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          K2BoundaryCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
            (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (tb : BndTableS3) (isZMode : Bool) (pl' : K2PoolS3),
        let res := buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl' }
        ∃ (faceVal bndVal : Nat → ℝ) (path : Nat → Nat × Nat)
          (tTm nTm : Nat → TermSpecS3),
          K3OracleValid faceB bndB faceVal bndVal ∧
          path 0 ∈ res.2.1 ∧
          (∀ t < dom.K, (path t).1 = word.getD t 0) ∧
          (∀ t < dom.K, path ((t + 1) % dom.K) ∈ nextStatesS3 isZMode tb.modeId dom.gMax (path t)) ∧
          (∀ t < dom.K, (res.2.2.2.1.getD t (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] =
            some (tTm t)) ∧
          (∀ t < dom.K, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some (nTm t)) ∧
          word.length = dom.K ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.1.toList, idx < faceB.size) ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.2.1.toList, idx < bndB.size) ∧
          0 ≤ evalTableTermReal bun.den faceVal bndVal ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den faceVal bndVal ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
              evalTableTermReal bun.den faceVal bndVal ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum)
    (hDPReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          K2FaceCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
            (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          K2BoundaryCert (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
            (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
        (_ : dpCert.den = bun.den) (_ : dpCert.K = dom.K)
        (_ : dpCert.faceBounds = faceB) (_ : dpCert.bndBounds = bndB)
        (isEar : Bool) (fu : Nat),
        DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.WordMatchesDPFilter (trFixedSkeletonDPCert dpCert).filter
          (if isEar then rotateWordLeft fu word else word) none →
        Nonempty (FixedSkeletonDPRealization (trFixedSkeletonDPCert dpCert))) :
    False := by
  cases outcome with
  | ofWordIn _ faceB bndB pool hFB hBB hFC hBC tb _ _ _ _ isZMode v hvNeg hEval =>
    obtain ⟨pl', hEv⟩ := hEval
    obtain ⟨faceVal, bndVal, path, tTm, nTm, hO, hSt, hFst, hNxt, hEd, hNd, hWL, hIF, hIB, hTel⟩ :=
      hWordInReal faceB bndB pool hFB hBB hFC hBC tb isZMode pl'
    exact schema3WordIn_excluded (ne_of_gt hDenPos) hKPos hO hWL path hSt hFst hNxt
      tTm hEd nTm hNd hIF hIB hEv hvNeg hTel
  | ofBucketedDP faceB bndB pool hFB hBB hFC hBC dpCert hDen hK _ hFBR hBBR hChk isEar fu hFilt =>
    obtain ⟨real⟩ := hDPReal faceB bndB pool hFB hBB hFC hBC dpCert hDen hK hFBR hBBR isEar fu hFilt
    exact fixed_skeleton_dp_excluded hChk real

/-- Bug-fixed active-leaf obligation fixing `PartitionTree.Dispatch.K3TreeActiveLeafObligation`:
1. binds `b` to `PartitionTree.ptreePayloads[ptIdx]`, and
2. binds `sk` in `hSkAlign` to the skeleton returned by `sb.find? #[b.dom.K, b.dom.d, b.dom.cSS, hSk.sk.sid]`
   (instead of quantifying `∀ sk: SkelS3, sk.hShell = hSk.sk.hShell`, which is false!). -/
abbrev K3TreeActiveLeafFixedObligation (hG : K3TreeLeafGuards) : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror)),
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        (∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
          decodePhysLeafBundleFromPayload
            (PhysPart00.payloads[j]'(by rw [hG.physPart00_size]; omega)) = some cert ∧
          cert.nTarget = D.m ∧ cert.B = D.B ∧
          checkPhysLeafWordComplete cert hSk.sk.sid
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) ∨
        (∃ (dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
            (piBun nChk : Nat) (mIn mOut : K2Memo),
          PartitionTree.ptreePayloads[ptIdx]?.bind (fun p : Payload => p.decode) = some pt ∧
          NKK2MemoSound 218039432 1000000000 mIn ∧
          checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) ∧
          (match NativeKernel.VoronoiK3.decodePartitionTreeBundle pt with
           | some ptb => ofNKPartitionTreeBundle ptb = b | none => False) ∧
          (∀ bun, decodeDPBundleS3 dp = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf) ∧
          (∀ sk : SkelS3,
            sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
              Int.ofNat b.dom.cSS, Int.ofNat hSk.sk.sid] = some sk →
            sk.hShell = hSk.sk.hShell ∧
            (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips)) ∧
          (∀ domNK sk obNK, ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
            ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
              w.length = domNK.K) ∧
          (∀ bun domNK sk resolved,
            Schema3SidOutcome bun domNK sk hSk.sk.sid
              (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) resolved →
            False))

/-- Mirror of `PartitionTree.Dispatch.K3TreeActiveLeafObligation` (verbatim, retaining the
over-quantified `∀ sk: SkelS3` for type compatibility). -/
abbrev K3TreeActiveLeafObligation (hG : K3TreeLeafGuards) : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (b : PartitionTreeBundle)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror)),
    let _ := hG.dpPart_all64_verified DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound ptIdx hPtLt
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        (∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
          decodePhysLeafBundleFromPayload
            (PhysPart00.payloads[j]'(by rw [hG.physPart00_size]; omega)) = some cert ∧
          cert.nTarget = D.m ∧ cert.B = D.B ∧
          checkPhysLeafWordComplete cert hSk.sk.sid
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) ∨
        (∃ (dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
            (piBun nChk : Nat) (mIn mOut : K2Memo),
          PartitionTree.ptreePayloads[ptIdx]?.bind (fun p : Payload => p.decode) = some pt ∧
          NKK2MemoSound 218039432 1000000000 mIn ∧
          checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) ∧
          (match NativeKernel.VoronoiK3.decodePartitionTreeBundle pt with
           | some ptb => ofNKPartitionTreeBundle ptb = b | none => False) ∧
          (∀ bun, decodeDPBundleS3 dp = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf) ∧
          (∀ sk : SkelS3, sk.hShell = hSk.sk.hShell ∧
            (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips)) ∧
          (∀ domNK sk obNK, ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
            ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
              w.length = domNK.K) ∧
          (∀ bun domNK sk resolved,
            Schema3SidOutcome bun domNK sk hSk.sk.sid
              (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) resolved →
            False))

/-- Helper proving `hSkAlign` in `K3TreeActiveLeafObligation` is literally unprovable
(no `SkelMeta` equals every `SkelS3.hShell`). -/
theorem k3TreeActiveLeaf_unscoped_hSkAlign_false (skMeta : SkelMeta) :
    ¬ (∀ sk : SkelS3, sk.hShell = skMeta.hShell) := by
  intro h
  have h0 := h { (default : SkelS3) with hShell := #[] }
  have h1 := h { (default : SkelS3) with hShell := #[3] }
  have hEq : (#[] : Array Nat) = #[3] := h0.trans h1.symm
  have hSz := congrArg Array.size hEq
  simp at hSz

/-- End-to-end `False` theorem for any active `PhysPart00` leaf directly from `hG`. -/
theorem physPart00_active_leaf_excluded (hG : K3TreeLeafGuards)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    (j : Nat) (hj7 : j < 7) {cert : PhysLeafCert} {sid : Nat}
    (hDec : decodePhysLeafBundleFromPayload
      (PhysPart00.payloads[j]'(by rw [hG.physPart00_size]; omega)) = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (hComp : checkPhysLeafWordComplete cert sid
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT (attachedLeafCount_zero_of_domainBox hInBox haHi))
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT (attachedLeafCount_zero_of_domainBox hInBox haHi)) = true) :
    False := by
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  exact physLeaf7_active_excluded DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
    D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) hClean
    hG.physPart00_size hG.physPart00_default7_all j hj7 hDec hN hB hComp

end

end DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
