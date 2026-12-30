module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart01
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart02
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart03
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart04
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart05
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart06
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart07
public import DiskCovering.N30.Lower.Certificates.GlobalOracle
public import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter
public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeHigherD
public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
public import DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring
public import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
public import DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
public import DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart01
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart02
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart03
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart04
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart05
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart06
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart07
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracle
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeHigherD
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition

/-!
Complete end-to-end closure of Field #8 (`CoveragePartition.KernelDispatch.refuteK3Tree`)
eliminating ALL FIVE of:
- `#29 k3TreePhys7WordMatch`
- `#30 k3TreeSchema3Realization`
- `#31 k3TreeCand11Find21`
- `#32 k3TreeCandB17Exit`
- `#33 k3TreeK5NineMatch`

Architecture (avoids `findPTreeSkelCatalogMatch` and `hShell` twin ambiguity):
1. Obtain the TRUE geometric `(sd, sb, sid, sk, mir, shSk, hWF, hSkK, core: SkelS3CoreAlign)`:
   - `d ∈ {4, 5}` (`md[25, 26, 28, 70, 71]`): directly from
     `PartitionTree.SchemaThreeHigherD.d45_coreAlign_all5_of_corePeel hCorePeel`.
   - `d ∈ {2, 3}` (`md[13, 19, 66, 128, 129]`): directly from
     `PartitionTree.SchemaThreeOuter` (`d2_coreAlign_of_hShell`, `d3_f1_coreAlign_of_hShell`,
     `d3_cSS1_coreAlign_of_hShell`, and `d3_f0_coreAlign_of_hShell` with exact
     `isBothLong4444` twin swap keeping `sid'` inside the exact same `ptIdx`).
2. Extract `hHShell`, `(dddFaces D').card = sk.dddEdgeNbrs.size`, deep vertex degrees
   (for `md[26]` `pt = 58` `deg56`), `hEarFmPos` (for `cSS = 1`), and `D4EdgeChord (0, 2)`
   directly from `core: SkelS3CoreAlign` via Euler's formula (`centralFaces_eq_core` —
   zero link-walking).
3. Route `D':= optReflectCover mir D` at `(shSk, false)` via
   `CyclicDP.AutomatonSpec.routePartitionTree_of_coreBlockCover` and dispatch all leaf kinds:
   - `.active lid` in `physPart00OwnerPairs`: `physPart00_all7_excluded_unconditional`
   - `.active lid` Engine-0 (`cSS = 0`): `checkK3Schema3Bundle_engine0_excluded_of_align`
   - `.active lid` Engine-3 (`cSS = 1`): `checkK3Schema3BundleFixed_engine3_excluded_of_align`
     (using `hDPFixed` pending Patch #1 fixing `NativeKernel:20549`)
   - `.cand` `B = 16` (`ptreeCandB16Idxs`): `cand11_all21_excluded_unconditional`
     (all `21/21` match at `(0, false)`)
   - `.cand` `B = 17` (`ptreeCandB17Idxs`): `candB17` via `findDih02Pres` +
     `d4EdgeChord_transport_dih02` + `d4_cSS0_f2_centralCore_realized_of_hShell`
   - `.k5` (`ptreeK5BundleIdxs`): `k5Nine_all335_excluded_unconditional` via
     `findDih02Pres` / `findDihAt` + `d4EdgeChord_transport_dih02`

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent touch_iff)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3 (V301 E301)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 DPBundleS3 DPLeafS3 DPTableRefS3 BndTableS3 decodeSkelS3 decodeSkelBankS3 decodeDPBundleS3
   mkSkelMetaS3 statesForModeS3 nextStatesS3 compileConstraintsS3
   checkK3Schema3BundleWithMemo evalPoolOnlineS3)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf candidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount adjacent_of_face site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges siteDegree
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior
   shell_union_deep_eq_interior boundaryEdgeFace_val site_trichotomy)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData centralPatch_size_eq_shellCount centralPatch_size_pos
   centralFaces centralFaces_card_eq shellRing clean_face_partition ssoFaces sooFacesClean)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysWordTri PhysLeafCert validatePartitionTree
   wordInObligation wordInObligation_props)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (findSkelBySid findSkelBySid_mem canonicalDihedralWord_length
   canonicalDihedralWord_sum_of_clean checkPhysLeafWordComplete
   checkPhysLeafWordComplete_sound domainPoint_mem_props)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord canonicalDihedralHShell
   checkBundleSkelsMeta_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (rotateWordLeft rotateWordLeft_length rotateWordLeft_getD checkPTreeCatalogValid_sound)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq checkPartitionTreeBundleFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation ofNKPartitionTreeBundle nk_decodePartitionTreeBundle_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound nkK2Memo_empty_sound evalPoolOnlineS3_sound
   checkK3Schema3BundleWithMemo_sound physLeafTolDefault7)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (physLeaf_onlineSum_payload_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
  (ptree_shard_native_ok actualKernelSubBoxes k3Tree_subBox_params mem_actualKernelSubBoxes_of_cert)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
  (K3TreeSubBoxEntry k3TreeSubBoxTable treeEntryMatchesBox checkK3TreePTreeReal
   k3TreePTreeReal_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
  (ptreeCandBundleIdxs ptreeK5BundleIdxs ptree_no_cand_of_not_mem ptree_no_k5_of_not_mem)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cRing_shell cRing_inj posTri_of_dir sso_dir_eq)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar (K3HigherDEarCorePeelHyp)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
  (optReflectCover optReflectCover_m optReflectCover_B optReflectCover_deepCount
   optReflectCover_singlePocketCount optReflectCover_doublePocketCount
   optReflectCover_residualTarget optReflectCover_attachedLeafCount
   optReflectCover_oooBoundaryEdges_empty centralFacesOfTri triFacesOfPhys
   k5_hermitian_iso_excluded_of_rotatedPatch)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
  (physPart00Owners globalOracleAllHermitianPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
  (wordOfFaces candLeafWord obPosWords dihWords)
open DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
  (ptreeCandB16Idxs ptreeCandB17Idxs cand14_partition_ok)
open DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
  (k3TreeLeafGuards_concrete physPart00OwnerPairs all64_skelBank_aligned_sound
   dpPart_all64_verified_with_owner ptree_exclWords_len_ok candB17_wordSums_ok candWordSum_eq_of_check)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
  (schema3_word_path_exists checkOneLeafSidS3Fixed checkK3Schema3Bundle_engine0_excluded_of_align)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
  (checkSkelS3WF skelBank_all2054_wf_ok skelBank_wf_of_find
   dpPart_all64_staticMeta_ok dpPart_staticMeta_sound
   SkelS3CoreAlign checkDPEng3FixedBundles
   checkK3Schema3BundleFixedWithMemo checkK3Schema3BundleFixed_engine3_excluded_of_align)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter
  (skelS3WFProps_of_check dssAtFull_ear_spec earFm_fanDeg_pos_of_hShell2
   skelS3CoverAlign_of_coreAlign skelS3CoverAlignE3_of_coreAlign
   checkD2Core checkD3F0General checkD3F1General checkD3CSS1Core checkD23CoreShape
   dpPart_all_d23_core_ok dpPart_d23_core_sound
   d2_coreAlign_of_hShell d3_f1_coreAlign_of_hShell isBothLong4444
   d3_f0_coreAlign_of_hShell d3_cSS1_coreAlign_of_hShell
   optReflect_residualTarget optReflect_attachedLeafCount optReflect_shellCount
   rotateWordLeft_sum_eq)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeHigherD
  (d45_coreAlign_all5_of_corePeel)
open DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
  (checkD4CSS0F2CentralForm D4EdgeChord d4_cSS0_f2_centralCore_realized_dichotomy
   d4_cSS0_f2_centralCore_realized_of_hShell candLeafHShell
   physPart00_all7_excluded_unconditional cand11_all21_excluded_unconditional
   k5Nine_all335_excluded_unconditional)
open DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring
  (rotL dihAt checkDihAtEq checkDih02PresAt findDih02Pres
   pureShellSites_optReflect_empty_of_pockets_zero d4EdgeChord_transport_dih02
   candB17_all369_pres_and_self232_ok k5Nine_all335_pres_and_pt6_self_ok)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Decidable Structural Guards on `SkelBank00` & `PartitionTree` -/

/-- Exact list of interior neighbor IDs (`< K`: shell, `K + k`: deep) of shell vertex `i` in `sk`. -/
def skelIntNbrs (sk : SkelS3) (i : Nat) : List Nat :=
  let sddNbrs := (sk.sddEdgeNbrs.getD i #[]).toList.flatMap fun (du, dv, _, _, _) =>
    [sk.K + du, sk.K + dv]
  let dssNbrs := (List.range sk.Kp).flatMap fun u =>
    let a := sk.i2f.getD u 0
    let b := sk.i2f.getD ((u + 1) % sk.Kp) 0
    if a == i then [b, sk.K + sk.dssDeep.getD u 0]
    else if b == i then [a, sk.K + sk.dssDeep.getD u 0]
    else []
  let earNbrs := sk.ears.toList.flatMap fun (rep, fm) =>
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % sk.Kp) 0
    if i == fu then [fm, fv]
    else if i == fm then [fu, fv]
    else if i == fv then [fu, fm]
    else []
  let cycNbrs := [(i + 1) % sk.K, (i + sk.K - 1) % sk.K]
  (sddNbrs ++ dssNbrs ++ earNbrs ++ cycNbrs).dedup

/-- Exact list of neighbor IDs (`< K`: shell, `K + k`: deep) of deep vertex `z` in `sk`. -/
def skelDeepNbrs (sk : SkelS3) (z : Nat) : List Nat :=
  let dddN := sk.dddEdgeNbrs.toList.flatMap fun (a, b, c, _, _, _) =>
    (if a == z then [sk.K + b, sk.K + c] else []) ++
    (if b == z then [sk.K + a, sk.K + c] else []) ++
    (if c == z then [sk.K + a, sk.K + b] else [])
  let sddN := (List.range sk.K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.flatMap fun (du, dv, _, _, _) =>
      (if du == z then [i, sk.K + dv] else []) ++
      (if dv == z then [i, sk.K + du] else [])
  let dssN := (List.range sk.Kp).flatMap fun u =>
    if sk.dssDeep.getD u 0 == z then
      [sk.i2f.getD u 0, sk.i2f.getD ((u + 1) % sk.Kp) 0]
    else []
  (dddN ++ sddN ++ dssN).dedup

def skelHasChord (sk : SkelS3) (a b : Nat) : Bool :=
  (a != b) &&
  sk.dddEdgeNbrs.any fun (x, y, z, _, _, _) =>
    let vs := [x, y, z]
    vs.contains a && vs.contains b

/-- Check `∀ sk ∈ SkelBank00`, `skelIntNbrs sk i` has length `sk.hShell[i]` for every `i < sk.K`. -/
def checkSkelBankIntDegEqHShell : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | none => false
  | some sd =>
    match NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
    | none => false
    | some (sks, _) =>
      sks.all fun sk =>
        (List.range sk.K).all fun i => (skelIntNbrs sk i).length == sk.hShell.getD i 0

theorem skelBank_intDeg_eq_hShell_ok : checkSkelBankIntDegEqHShell = true := by
  native_decide

/-- Check `∀ (K, d, cSS, sid)` in `SkelBank00`, EVERY higher-D class (`md[25, 26, 28, 70, 71]`)
is 100% covered by the owning `ptreeIdxs` (with exact `deg56` filter for `md[26]` `g=3` `pt=58`). -/
def checkHigherDSkelBankCovered : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    let sidsOf (pts : List Nat) : List Nat :=
      pts.flatMap fun pi =>
        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | none => []
        | some b => b.dom.sids
    let cov (K d cSS : Nat) (pred : SkelS3 → Bool) (pts : List Nat) : Bool :=
      let pool := sidsOf pts
      (List.range 2500).all fun sid =>
        match sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] with
        | none => true
        | some sk => !pred sk || pool.contains sid
    let isDeg56 (sk : SkelS3) : Bool :=
      (List.range sk.d).all fun z =>
        let deg := (skelDeepNbrs sk z).length
        5 ≤ deg && deg ≤ 6
    -- md[25] (10,4,0) bh & z
    cov 10 4 0 (fun _ => true) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] &&
    cov 10 4 0 (fun _ => true) [12, 13, 14, 15, 16, 17, 18, 19] &&
    -- md[26] (10,4,1) f=1; f=2 le2; f=2 g3 (deg56)
    cov 10 4 1 (fun sk => sk.dddEdgeNbrs.size == 1) [57] &&
    cov 10 4 1 (fun sk => sk.dddEdgeNbrs.size == 2) [63, 58] &&
    cov 10 4 1 (fun sk => sk.dddEdgeNbrs.size == 2 && isDeg56 sk) [58] &&
    -- md[28] (9,5,0) f≤3 bh & z
    cov 9 5 0 (fun sk => sk.dddEdgeNbrs.size ≤ 3) [24] &&
    cov 9 5 0 (fun sk => sk.dddEdgeNbrs.size ≤ 3) [25] &&
    -- md[70] (9,4,0) bh & z
    cov 9 4 0 (fun _ => true) [39, 40, 41, 42, 43] &&
    cov 9 4 0 (fun _ => true) [44, 45, 46] &&
    -- md[71] (9,4,1) f=2
    cov 9 4 1 (fun sk => sk.dddEdgeNbrs.size == 2) [59, 60]

theorem higherD_skelBank_covered_ok : checkHigherDSkelBankCovered = true := by
  native_decide

/-- Check `cand11` (`11/11` bundles, `21/21` `FAM_07` words incl. `pt = 58` `cSS = 1`):
every `(ptIdx, ob, sid, w)` matches a concrete `k: Fin 21` at `(shift = 0, mirror = false)`
AND `sk` carries the exact `(0, 2)` chord in `sk.dddEdgeNbrs`. -/
def checkCand11All21Exact0 : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    ptreeCandB16Idxs.all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        (b.dom.B == 16) && (b.dom.K == 10) && (b.dom.d == 4) &&
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          obs.all fun ob =>
            ob.kind != .cand ||
            ob.sids.all fun sid =>
              match sb.find? #[10, 4, Int.ofNat b.dom.cSS, Int.ofNat sid] with
              | none => false
              | some sk =>
                let hS := sk.hShell.toList
                let chOk :=
                  if b.dom.cSS == 0 then
                    match (List.range 10).filter (fun i => hS.getD i 0 == 4) with
                    | [p0, _, p2, _] =>
                      skelHasChord sk (sk.dssDeep.getD p0 0) (sk.dssDeep.getD p2 0)
                    | _ => false
                  else
                    match sk.ears.toList with
                    | [(_, fm)] =>
                      let keep := (List.range 10).filter (· != fm)
                      let hS' := keep.map fun i =>
                        if i == (fm + 9) % 10 || i == (fm + 1) % 10 then hS.getD i 0 - 1 else hS.getD i 0
                      match (List.range 9).filter (fun r => hS'.getD r 0 == 4) with
                      | [q0, _, q2, _] =>
                        skelHasChord sk (sk.dssDeep.getD q0 0) (sk.dssDeep.getD q2 0)
                      | _ => false
                    | _ => false
                chOk &&
                (obPosWords ob).all fun w =>
                  (List.finRange 21).any fun k =>
                    let lf := candidateLeaf k
                    (lf.cSS == b.dom.cSS) &&
                    (candLeafHShell lf == hS) &&
                    ((candLeafWord lf).map (· - 1) == w)

theorem cand11_all21_exact0_ok : checkCand11All21Exact0 = true := by
  native_decide

/-- Check `physPart00` (`d = 4` leaves `j = 0,1,2`), `candB17` (`369` pairs), and `k5Nine`
(`pt ∈ {6, 8}`) ALL satisfy `(0, 2)` chord in `SkelBank00`, AND `physPart00` `d = 3` leaves
have `sk.dddEdgeNbrs.size = 1`. -/
def checkOther3FamiliesCoreChord : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    let hasCh02 (K : Nat) (sk : SkelS3) : Bool :=
      let hS := sk.hShell.toList
      hS.all (fun x => x == 3 || x == 4) &&
      match (List.range K).filter (fun i => hS.getD i 0 == 4) with
      | [p0, _, p2, _] => skelHasChord sk (sk.dssDeep.getD p0 0) (sk.dssDeep.getD p2 0)
      | _ => false
    let physOk := physPart00OwnerPairs.all fun (pi, lid) =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          obs.all fun ob =>
            ob.kind != .active lid ||
            ob.sids.all fun sid =>
              match sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d, Int.ofNat b.dom.cSS, Int.ofNat sid] with
              | none => false
              | some sk =>
                if b.dom.d == 4 then hasCh02 b.dom.K sk
                else (b.dom.d == 3) && (sk.dddEdgeNbrs.size == 1)
    let b17Ok := ptreeCandB17Idxs.all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          obs.all fun ob =>
            ob.kind != .cand ||
            ob.sids.all fun sid =>
              match sb.find? #[9, 4, 0, Int.ofNat sid] with
              | none => false
              | some sk => hasCh02 9 sk
    let k5Ok := ptreeK5BundleIdxs.all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          obs.all fun ob =>
            ob.kind != .k5 ||
            ob.sids.all fun sid =>
              match sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d, 0, Int.ofNat sid] with
              | none => false
              | some sk =>
                if b.dom.d == 4 then hasCh02 b.dom.K sk
                else (b.dom.d == 3) &&
                  (sk.dddEdgeNbrs.size == 0 || sk.dddEdgeNbrs.size == 1)
    physOk && b17Ok && k5Ok

theorem other3_families_coreChord_ok : checkOther3FamiliesCoreChord = true := by
  native_decide

/-- Check all `15` unique `isBothLong4444` `d = 3, cSS = 0, f = 0` skeletons have an exact
dihedral twin `(sid', s', m')` in the SAME `ptIdx` swapping `[p0, p1) ∪ [p2, p3)` onto
`sk'.dssDeep = 1`. -/
def checkBothLong4444TwinSamePt : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    ([20, 26, 33, 48, 54] : List Nat).all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        let K := b.dom.K
        b.dom.sids.all fun sid =>
          match sb.find? #[Int.ofNat K, 3, 0, Int.ofNat sid] with
          | none => false
          | some sk =>
            if !(sk.dddEdgeNbrs.size == 0 && isBothLong4444 sk) then true
            else
              let hS := sk.hShell.toList
              match (List.range K).filter (fun i => hS.getD i 0 == 4) with
              | [p0, p1, p2, p3] =>
                b.dom.sids.any fun sid' =>
                  match sb.find? #[Int.ofNat K, 3, 0, Int.ofNat sid'] with
                  | none => false
                  | some sk' =>
                    checkD3F0General sk' &&
                    ((List.range K).flatMap fun s => [(s, false), (s, true)]).any fun (s, m) =>
                      (dihAt hS s m == sk'.hShell.toList) &&
                      ((List.range K).all fun j =>
                        let v := if m then (s % K + K - j) % K else (s + j) % K
                        let oe := if m then (v + K - 1) % K else v
                        let in02 := (p0 ≤ oe && oe < p1) || (p2 ≤ oe && oe < p3)
                        (sk'.dssDeep.getD j 0 == 1) == in02)
              | _ => false

theorem bothLong4444_twin_samePt_ok : checkBothLong4444TwinSamePt = true := by
  native_decide

/-- Check all `64` `PartitionTree` bundles have `b.dom.sids` contained in `b.skels` and
matching `SkelBank00` keys `[K, d, cSS, sid]`, plus `obPosWords` uniqueness for `cand11`. -/
def checkAll64SidsInSkelsAndSB : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    (List.range 64).all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        b.dom.sids.all fun sid =>
          (findSkelBySid b.skels sid).isSome &&
          (sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
            Int.ofNat b.dom.cSS, Int.ofNat sid]).isSome

theorem all64_sids_in_skels_and_sb_ok : checkAll64SidsInSkelsAndSB = true := by
  native_decide

/-- Helper extracting `checkSkelS3WF` + `skelIntNbrs` length = `hShell` from `SkelBank00`. -/
theorem skelBank_intDeg_of_find
    {skelData : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSkDec : SkelBank00.skel_bank_2054.decode = some skelData)
    (hSb : decodeSkelBankS3 skelData = some sb)
    {key : Array Int} {sk : SkelS3} (hFind : sb.find? key = some sk) :
    ∀ i < sk.K, (skelIntNbrs sk i).length = sk.hShell.getD i 0 := by
  have h := skelBank_intDeg_eq_hShell_ok
  unfold checkSkelBankIntDegEqHShell at h
  rw [hSkDec] at h; dsimp only at h
  unfold decodeSkelBankS3 at hSb
  cases hRead : NativeKernel.IntStream.readArray decodeSkelS3 skelData 0 with
  | none => rw [hRead] at h; cases h
  | some pr =>
    rcases pr with ⟨sks, p⟩
    rw [hRead] at h hSb; dsimp only at h hSb
    by_cases hSz : (p != skelData.size) = true
    · simp only [Bind.bind, Option.bind, hSz, ↓reduceIte] at hSb; cases hSb
    · simp only [Bind.bind, Option.bind, hSz, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hSb
      subst hSb
      let P : SkelS3 → Prop := fun s => ∀ i < s.K, (skelIntNbrs s i).length = s.hShell.getD i 0
      have hFold : ∀ (L : List SkelS3) (m0 : K2Map (Array Int) SkelS3),
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => P s) m0.buckets →
          (∀ s ∈ L, P s) →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => P s)
            (L.foldl (fun (m : K2Map (Array Int) SkelS3) s =>
              m.insert #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid] s) m0).buckets := by
        intro L; induction L with
        | nil => intro _ hm _; exact hm
        | cons s rest ih =>
          intro m0 hm hL
          simp only [List.foldl_cons]
          exact ih _ (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_insert_entrySound hm (hL s List.mem_cons_self))
            (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      have hEnt := hFold sks.toList (K2Map.empty (max 64 (sks.size * 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_empty_entrySound _ _)
        (fun s hs i hi => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
          have hAt := Array.all_eq_true.mp h j (by simpa using hj)
          exact beq_iff_eq.mp (List.all_eq_true.mp hAt i (List.mem_range.mpr hi)))
      rw [Array.foldl_toList] at hEnt
      exact DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
        intro a b hab
        change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
          a.getD i 0 == b.getD i 0) = true at hab
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i
            (fun j => a.getD j 0 == b.getD j 0) = true →
            ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
          intro n i; induction hk : n - i generalizing i with
          | zero => intro _ _ h1 h2; omega
          | succ _ ih =>
            intro ha j hj1 hj2
            rw [NativeKernel.IntStream.allIdxAux] at ha
            simp only [show i < n by omega, ↓reduceIte] at ha
            cases hbi : (a.getD i 0 == b.getD i 0) with
            | false => rw [hbi] at ha; cases ha
            | true =>
              rw [hbi] at ha
              exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi
                    else ih (i + 1) (by omega) ha j (by omega) hj2
        apply Array.ext hab.1; intro i hi1 hi2
        simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1) hEnt hFind

/-! ## Section 2: Zero-Link-Walking `SkelS3CoreAlign` → Cover Properties -/

section CoreProps

variable {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
variable {sk : SkelS3} {hK : shellCount D = sk.K} {sh : Nat} {hWF : checkSkelS3WF sk = true}

/-- Vertex map `vOf` from abstract skeleton vertex IDs (`< K` shell, `K + k` deep) into `Fin D.m`. -/
private noncomputable def coreVOf (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF) (id : Nat) : Fin D.m :=
  let hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  if id < sk.K then cRing D hT ha0 hK sh ⟨id % sk.K, Nat.mod_lt _ hKP⟩
  else (core.deepBij ⟨(id - sk.K) % sk.d, Nat.mod_lt _ core.hdPos⟩).val

private lemma coreVOf_inj (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    {a b : Nat} (ha : a < sk.K + sk.d) (hb : b < sk.K + sk.d)
    (heq : coreVOf core a = coreVOf core b) : a = b := by
  have hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  unfold coreVOf at heq
  by_cases c1 : a < sk.K <;> by_cases c2 : b < sk.K
  · simp only [c1, c2, ↓reduceIte] at heq
    have hv := congrArg Fin.val (cRing_inj D hT ha0 hK sh heq)
    simpa [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] using hv
  · exfalso
    simp only [c1, c2, ↓reduceIte] at heq
    have hs := cRing_shell D hT ha0 hK sh ⟨a % sk.K, Nat.mod_lt _ hKP⟩
    rw [heq] at hs
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs (core.deepBij _).property
  · exfalso
    simp only [c1, c2, ↓reduceIte] at heq
    have hs := cRing_shell D hT ha0 hK sh ⟨b % sk.K, Nat.mod_lt _ hKP⟩
    rw [← heq] at hs
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs (core.deepBij _).property
  · simp only [c1, c2, ↓reduceIte] at heq
    have hv := congrArg Fin.val (core.deepBij.injective (Subtype.ext heq))
    have ha' : (a - sk.K) % sk.d = a - sk.K := Nat.mod_eq_of_lt (by omega)
    have hb' : (b - sk.K) % sk.d = b - sk.K := Nat.mod_eq_of_lt (by omega)
    dsimp only at hv; omega

private lemma face_val_of_dirE (f : D.Face) {a b c : Fin D.m}
    (h : dirE f = {(a, b), (b, c), (c, a)}) : f.val = {a, b, c} := by
  have hD := posTri_of_dir D h
  exact hD.2.2.2.2.2.2.2.2.2

private lemma deep_card_of_val {f : D.Face} {a b c : Fin D.m}
    (hv : f.val = {a, b, c}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (f.val ∩ DeepSites D).card =
      (if a ∈ DeepSites D then 1 else 0) +
      (if b ∈ DeepSites D then 1 else 0) +
      (if c ∈ DeepSites D then 1 else 0) := by
  rw [hv]
  by_cases ha : a ∈ DeepSites D <;> by_cases hb : b ∈ DeepSites D <;> by_cases hc : c ∈ DeepSites D
  all_goals simp [ha, hb, hc, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
    Finset.card_insert_of_notMem, hab, hbc, hca.symm]

private lemma face_mem_centralFaces_of_sub {f : D.Face} {a b c : Fin D.m}
    (hv : f.val = {a, b, c})
    (ha : a ∈ D.interiorSites) (hb : b ∈ D.interiorSites) (hc : c ∈ D.interiorSites) :
    f ∈ centralFaces D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
  intro x hx; rw [hv] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma core_ddd_faces_spec (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (j : Fin sk.dddEdgeNbrs.size) {d0 d1 d2 f12 f20 f01 : Nat}
    (hJ : sk.dddEdgeNbrs[j] = (d0, d1, d2, f12, f20, f01)) :
    let z k := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val
    (core.dddFace j).val = {z d0, z d1, z d2} ∧
    core.dddFace j ∈ centralFaces D ∧
    ((core.dddFace j).val ∩ DeepSites D).card = 3 ∧
    z d0 ≠ z d1 ∧ z d1 ≠ z d2 ∧ z d0 ≠ z d2 := by
  have hd := core.hDDD_dir j
  dsimp only at hd; rw [hJ] at hd
  have hP := posTri_of_dir D hd
  have hv := face_val_of_dirE _ hd
  have hI (k : Nat) := DeepSites_subset_interior D (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
  have hM (k : Nat) := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
  exact ⟨hv, face_mem_centralFaces_of_sub hv (hI _) (hI _) (hI _),
    by rw [deep_card_of_val hv hP.1 hP.2.1 hP.2.2.1.symm]; simp [hM],
    hP.1, hP.2.1, hP.2.2.1⟩

private lemma core_sdd_faces_spec (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size)
    {du dv fd fsv fsu : Nat}
    (hJ : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default = (du, dv, fd, fsv, fsu)) :
    let s := cRing D hT ha0 hK sh i
    let z k := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val
    (core.sddFace i j).val = {s, z du, z dv} ∧
    core.sddFace i j ∈ centralFaces D ∧
    ((core.sddFace i j).val ∩ DeepSites D).card = 2 ∧
    s ≠ z du ∧ z du ≠ z dv ∧ s ≠ z dv := by
  have hd := core.hSDD_dir i j
  dsimp only at hd; simp only [hJ] at hd
  have hP := posTri_of_dir D hd
  have hv := face_val_of_dirE _ hd
  have hS := cRing_shell D hT ha0 hK sh i
  have hNS : cRing D hT ha0 hK sh i ∉ DeepSites D :=
    Finset.disjoint_left.mp (disjoint_shell_deep D) hS
  have hM (k : Nat) := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
  exact ⟨hv, face_mem_centralFaces_of_sub hv (ShellSites_subset_interior D hS)
    (DeepSites_subset_interior D (hM _)) (DeepSites_subset_interior D (hM _)),
    by rw [deep_card_of_val hv hP.1 hP.2.1 hP.2.2.1.symm]; simp [hNS, hM],
    hP.1, hP.2.1, hP.2.2.1⟩

private lemma core_dss_faces_spec (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (u : Fin sk.Kp) :
    let hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKP⟩
    let z k := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val
    (core.dssFace u).val =
      {sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0),
       z (sk.dssDeep.getD u.val 0)} ∧
    core.dssFace u ∈ centralFaces D ∧
    ((core.dssFace u).val ∩ DeepSites D).card = 1 := by
  have hd := core.hDSS_dir u
  have hP := posTri_of_dir D hd
  have hv := face_val_of_dirE _ hd
  have hS (idx : Nat) := cRing_shell D hT ha0 hK sh
    ⟨idx % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
  have hNS (idx : Nat) := Finset.disjoint_left.mp (disjoint_shell_deep D) (hS idx)
  have hM (k : Nat) := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
  exact ⟨hv, face_mem_centralFaces_of_sub hv (ShellSites_subset_interior D (hS _))
    (ShellSites_subset_interior D (hS _)) (DeepSites_subset_interior D (hM _)), by
    rw [deep_card_of_val hv hP.1 hP.2.1 hP.2.2.1.symm]; simp [hNS, hM]⟩

private lemma core_ear_faces_spec (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (e : Fin sk.ears.size) {rep fm : Nat} (hE : sk.ears[e] = (rep, fm)) :
    let hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKP⟩
    (core.earFace e).val =
      {sAt (sk.i2f.getD rep 0), sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)} ∧
    core.earFace e ∈ centralFaces D ∧
    ((core.earFace e).val ∩ DeepSites D).card = 0 ∧
    sAt (sk.i2f.getD rep 0) ≠ sAt fm ∧ sAt fm ≠ sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0) ∧
    sAt (sk.i2f.getD rep 0) ≠ sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0) := by
  have hd := core.hEar_dir e
  dsimp only at hd; rw [hE] at hd
  have hP := posTri_of_dir D hd
  have hv := face_val_of_dirE _ hd
  have hS (idx : Nat) := cRing_shell D hT ha0 hK sh
    ⟨idx % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
  have hNS (idx : Nat) := Finset.disjoint_left.mp (disjoint_shell_deep D) (hS idx)
  exact ⟨hv, face_mem_centralFaces_of_sub hv (ShellSites_subset_interior D (hS _))
    (ShellSites_subset_interior D (hS _)) (ShellSites_subset_interior D (hS _)),
    by rw [deep_card_of_val hv hP.1 hP.2.1 hP.2.2.1.symm]; simp [hNS],
    hP.1, hP.2.1, hP.2.2.1⟩

/-- **Zero-link-walking Euler equality**: `centralFaces D` is literally the disjoint union
of the `ddd`, `sdd`, `dss`, and `ear` faces of `core: SkelS3CoreAlign`. -/
theorem centralFaces_eq_core (_hm30 : D.m = 30)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF) :
    let Fddd : Finset D.Face := Finset.univ.image core.dddFace
    let Fsdd : Finset D.Face :=
      (Finset.univ : Finset (Σ i : Fin sk.K, Fin (sk.sddEdgeNbrs.getD i.val #[]).size)).image
        (fun p => core.sddFace p.1 p.2)
    let Fdss : Finset D.Face := Finset.univ.image core.dssFace
    let Fear : Finset D.Face := Finset.univ.image core.earFace
    centralFaces D = Fddd ∪ Fsdd ∪ Fdss ∪ Fear := by
  intro Fddd Fsdd Fdss Fear
  have P := skelS3WFProps_of_check hWF
  have hD : deepCount D = sk.d := by
    have h1 := Fintype.card_congr core.deepBij
    simp only [Fintype.card_fin] at h1
    change (DeepSites D).card = sk.d
    rw [← Fintype.card_coe (DeepSites D), ← h1]
  have hSub : Fddd ∪ Fsdd ∪ Fdss ∪ Fear ⊆ centralFaces D := by
    intro f hf
    simp only [Fddd, Fsdd, Fdss, Fear, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ((⟨j, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨u, rfl⟩) | ⟨e, rfl⟩
    · rcases hJ : sk.dddEdgeNbrs[j] with ⟨a, b, c, f1, f2, f3⟩
      exact (core_ddd_faces_spec core j hJ).2.1
    · rcases hJ : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨a, b, c, f1, f2⟩
      exact (core_sdd_faces_spec core i j hJ).2.1
    · exact (core_dss_faces_spec core u).2.1
    · rcases hE : sk.ears[e] with ⟨rep, fm⟩
      exact (core_ear_faces_spec core e hE).2.1
  have hDisj (A B : Finset D.Face) (mA mB : Nat) (hne : mA ≠ mB)
      (hA : ∀ f ∈ A, (f.val ∩ DeepSites D).card = mA)
      (hB : ∀ f ∈ B, (f.val ∩ DeepSites D).card = mB) : Disjoint A B :=
    Finset.disjoint_left.mpr fun f hfA hfB => hne ((hA f hfA).symm.trans (hB f hfB))
  have hcDDD : ∀ f ∈ Fddd, (f.val ∩ DeepSites D).card = 3 := by
    intro f hf; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    rcases hJ : sk.dddEdgeNbrs[j] with ⟨a, b, c, f1, f2, f3⟩
    exact (core_ddd_faces_spec core j hJ).2.2.1
  have hcSDD : ∀ f ∈ Fsdd, (f.val ∩ DeepSites D).card = 2 := by
    intro f hf; obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hf
    rcases hJ : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨a, b, c, f1, f2⟩
    exact (core_sdd_faces_spec core i j hJ).2.2.1
  have hcDSS : ∀ f ∈ Fdss, (f.val ∩ DeepSites D).card = 1 := by
    intro f hf; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf; exact (core_dss_faces_spec core u).2.2
  have hcEar : ∀ f ∈ Fear, (f.val ∩ DeepSites D).card = 0 := by
    intro f hf; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
    rcases hE : sk.ears[e] with ⟨rep, fm⟩
    exact (core_ear_faces_spec core e hE).2.2.1
  have hCardU : (Fddd ∪ Fsdd ∪ Fdss ∪ Fear).card =
      Fddd.card + Fsdd.card + Fdss.card + Fear.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hDisj Fddd Fsdd 3 2 (by decide) hcDDD hcSDD
    · exact Finset.disjoint_union_left.mpr
        ⟨hDisj Fddd Fdss 3 1 (by decide) hcDDD hcDSS,
         hDisj Fsdd Fdss 2 1 (by decide) hcSDD hcDSS⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hDisj Fddd Fear 3 0 (by decide) hcDDD hcEar,
           hDisj Fsdd Fear 2 0 (by decide) hcSDD hcEar⟩,
         hDisj Fdss Fear 1 0 (by decide) hcDSS hcEar⟩
  have hC1 : Fddd.card = sk.dddEdgeNbrs.size := by
    rw [Finset.card_image_of_injective _ core.hDDD_inj, Finset.card_fin]
  have hC2 : Fsdd.card = (sk.sddEdgeNbrs.toList.map (·.size)).sum := by
    rw [Finset.card_image_of_injective _ (fun p1 p2 h => by
      obtain ⟨hi, hj⟩ := core.hSDD_inj p1.1 p2.1 p1.2 p2.2 h
      cases p1; cases p2; dsimp only at hi hj; subst hi; congr; exact Fin.ext hj)]
    rw [Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hL : sk.sddEdgeNbrs.toList = (List.range sk.K).map (fun i => sk.sddEdgeNbrs.getD i #[]) := by
      apply List.ext_getElem
      · simp [P.hSddSz]
      · intro i hi1 hi2
        have hlt : i < sk.sddEdgeNbrs.size := by simpa using hi1
        simp [Array.getD, hlt]
    rw [hL, List.map_map, Function.comp_def]
    have hSum : ∀ (n : Nat) (f : Nat → Nat),
        ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
      intro n f; induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
    rw [hSum]
  have hC3 : Fdss.card = sk.Kp := by
    rw [Finset.card_image_of_injective _ core.hDSS_inj, Finset.card_fin]
  have hC4 : Fear.card = sk.ears.size := by
    rw [Finset.card_image_of_injective _ core.hEar_inj, Finset.card_fin]
  have hCent := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0)
  have hCardEq : (centralFaces D).card = (Fddd ∪ Fsdd ∪ Fdss ∪ Fear).card := by
    rw [hCardU, hC1, hC2, hC3, hC4, P.hEuler]; omega
  exact (Finset.eq_of_subset_of_card_le hSub hCardEq.le).symm

/-- Exact `(FlowAndDPRealization.dddFaces D).card = sk.dddEdgeNbrs.size` from `SkelS3CoreAlign`. -/
theorem dddFaces_card_of_coreAlign (hm30 : D.m = 30)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF) :
    (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = sk.dddEdgeNbrs.size := by
  have hEq : DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D = Finset.univ.image core.dddFace := by
    ext f; constructor
    · intro hf
      have hfD := (mem_dddFaces_iff D f).mp hf
      have hFC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ f,
        fun v hv => DeepSites_subset_interior D (hfD hv)⟩
      rw [centralFaces_eq_core hm30 core] at hFC
      have hC3 : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hFC ⊢
      rcases hFC with ((⟨j, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨u, rfl⟩) | ⟨e, rfl⟩
      · exact ⟨j, rfl⟩
      · rcases hJ : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨a, b, c, f1, f2⟩
        have h2 := (core_sdd_faces_spec core i j hJ).2.2.1; rw [hC3] at h2; omega
      · have h2 := (core_dss_faces_spec core u).2.2; rw [hC3] at h2; omega
      · rcases hE : sk.ears[e] with ⟨rep, fm⟩
        have h2 := (core_ear_faces_spec core e hE).2.2.1; rw [hC3] at h2; omega
    · intro hf
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      refine (mem_dddFaces_iff D _).mpr ?_
      rcases hJ : sk.dddEdgeNbrs[j] with ⟨a, b, c, f1, f2, f3⟩
      rw [(core_ddd_faces_spec core j hJ).1]
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact (core.deepBij _).property
  rw [hEq, Finset.card_image_of_injective _ core.hDDD_inj, Finset.card_fin]

/-- Exact `hShell` equality from `SkelS3CoreAlign` + `skelBank_intDeg_of_find`
(zero link-walking, works for ALL `2,054/2,054` skeletons across `d ∈ {2,3,4,5}`, `cSS ∈ {0,1}`). -/
theorem hHShell_of_coreAlign (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (hIntDeg : ∀ i < sk.K, (skelIntNbrs sk i).length = sk.hShell.getD i 0) :
    (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList := by
  have P := skelS3WFProps_of_check hWF
  have hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  have hI2fLt (u : Nat) (hu : u < sk.Kp) : sk.i2f.getD u 0 < sk.K := by
    by_cases h0 : sk.cSS = 0
    · obtain ⟨_, hKp, hI2f⟩ := P.hCSS0 h0
      have hL := congrArg (fun xs : List Nat => xs.getD u 0) hI2f
      have hArr : sk.i2f.toList.getD u 0 = sk.i2f.getD u 0 := by
        simp [List.getD, Array.getD, P.hI2fSz, hu]
      rw [hArr, List.getD_eq_getElem _ _ (by simp [hKp ▸ hu]), List.getElem_range] at hL
      rw [hL]; exact hKp ▸ hu
    · have h1 : sk.cSS = 1 := by have := P.hCSS1; omega
      obtain ⟨_, fm, _, _, _, _, _, hI2f, _⟩ := P.hCSS1_ear h1
      have hMem : sk.i2f.getD u 0 ∈ (List.range sk.K).filter (· != fm) := by
        rw [← hI2f]
        have hu' : u < sk.i2f.size := P.hI2fSz ▸ hu
        simp [Array.getD, hu']
      exact List.mem_range.mp (List.mem_of_mem_filter hMem)
  have hEarLt (rep fm : Nat) (h : sk.ears.toList = [(rep, fm)]) : fm < sk.K := by
    have h1 : sk.cSS = 1 := by
      have hC := P.hCSS1
      by_contra h0; have := (P.hCSS0 (by omega)).1; rw [← Array.length_toList, h] at this; cases this
    obtain ⟨rep', fm', hE, _, _, hFmEq, _, _, _⟩ := P.hCSS1_ear h1
    rw [h] at hE; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hE
    rw [hE.2, hFmEq]; exact Nat.mod_lt _ hKP
  have hKpPos : 0 < sk.Kp := by
    by_cases h0 : sk.cSS = 0
    · have := (P.hCSS0 h0).2.1; omega
    · have hC := P.hCSS1; obtain ⟨_, _, _, hKp1, _, _, _, _, _⟩ := P.hCSS1_ear (by omega)
      have := P.hK3; omega
  have hNbrLt (i : Nat) (hi : i < sk.K) : ∀ id ∈ skelIntNbrs sk i, id < sk.K + sk.d := by
    intro id hid
    rw [skelIntNbrs, List.mem_dedup] at hid
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hid
    rcases hid with ((⟨⟨du, dv, _, _, _⟩, hm, hId⟩ | ⟨u, hu, hId⟩) | ⟨⟨rep, fm⟩, hm, hId⟩) | hC
    · have hB := P.hSDD_lt i hi _ hm
      rcases hId with rfl | rfl
      · exact Nat.add_lt_add_left hB.1 sk.K
      · exact Nat.add_lt_add_left hB.2.1 sk.K
    · by_cases hA : sk.i2f.getD u 0 = i
      · rw [ite_eq_left (by simp only [beq_iff_eq]; exact hA)] at hId
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
        rcases hId with rfl | rfl
        · have := hI2fLt ((u + 1) % sk.Kp) (Nat.mod_lt _ hKpPos); omega
        · have := P.hDSS_lt u hu; omega
      · by_cases hB : sk.i2f.getD ((u + 1) % sk.Kp) 0 = i
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact hA),
              ite_eq_left (by simp only [beq_iff_eq]; exact hB)] at hId
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
          rcases hId with rfl | rfl
          · have := hI2fLt u hu; omega
          · have := P.hDSS_lt u hu; omega
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact hA),
              ite_eq_right (by simp only [beq_iff_eq]; exact hB)] at hId
          cases hId
    · have h1 : sk.cSS = 1 := by
        have hC := P.hCSS1
        by_contra h0; have := (P.hCSS0 (by omega)).1
        exact absurd (List.length_pos_of_mem hm) (by rw [Array.length_toList, this]; omega)
      obtain ⟨rep', fm', hE, _, hRepLt, _, _, _, _⟩ := P.hCSS1_ear h1
      have hEq : (rep, fm) = (rep', fm') := by simpa [hE] using hm
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hFuLt := hI2fLt rep hRepLt
      have hFvLt := hI2fLt ((rep + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
      have hFmLt := hEarLt rep fm hE
      have hId' : id ∈ (if i == sk.i2f.getD rep 0 then [fm, sk.i2f.getD ((rep + 1) % sk.Kp) 0]
          else if i == fm then [sk.i2f.getD rep 0, sk.i2f.getD ((rep + 1) % sk.Kp) 0]
          else if i == sk.i2f.getD ((rep + 1) % sk.Kp) 0 then [sk.i2f.getD rep 0, fm]
          else []) := hId
      split_ifs at hId' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hId' <;>
        rcases hId' with rfl | rfl <;> omega
    · rcases hC with rfl | rfl
      · exact Nat.lt_add_right sk.d (Nat.mod_lt (i + 1) hKP)
      · exact Nat.lt_add_right sk.d (Nat.mod_lt (i + sk.K - 1) hKP)
  have hAdjOfMem (i : Fin sk.K) (id : Nat) (hid : id ∈ skelIntNbrs sk i.val) :
      coreVOf core id ∈ neighbors D.center (cRing D hT ha0 hK sh i) ∩ D.interiorSites := by
    have hVInt : coreVOf core id ∈ D.interiorSites := by
      unfold coreVOf; split_ifs
      · exact ShellSites_subset_interior D (cRing_shell D hT ha0 hK sh _)
      · exact DeepSites_subset_interior D (core.deepBij _).property
    have hSiEq : coreVOf core i.val = cRing D hT ha0 hK sh i := by
      unfold coreVOf; simp [i.isLt, Nat.mod_eq_of_lt i.isLt]
    rw [Finset.mem_inter]; refine ⟨?_, hVInt⟩
    rw [skelIntNbrs, List.mem_dedup] at hid
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hid
    have hAdjFace (f : D.Face) (a b : Fin D.m) (ha : a ∈ f.val) (hb : b ∈ f.val) (hne : a ≠ b) :
        b ∈ neighbors D.center a :=
      mem_neighbors.mpr (adjacent_of_face D f hne ha hb)
    rcases hid with ((⟨⟨du, dv, fd, fsv, fsu⟩, hm, hId⟩ | ⟨u, hu, hId⟩) | ⟨⟨rep, fm⟩, hm, hId⟩) | hC
    · obtain ⟨j, hj, hJEq⟩ := List.getElem_of_mem hm
      have hj' : j < (sk.sddEdgeNbrs.getD i.val #[]).size := by simpa using hj
      have hG : (sk.sddEdgeNbrs.getD i.val #[]).getD j default = (du, dv, fd, fsv, fsu) := by
        simp only [Array.getD, dite_eq_left hj']; exact (Array.getElem_toList hj').symm.trans hJEq
      have hSpec := core_sdd_faces_spec core i ⟨j, hj'⟩ hG
      have hVal := hSpec.1
      rcases hId with rfl | rfl
      · have hE : coreVOf core (sk.K + du) = (core.deepBij ⟨du % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
          unfold coreVOf; simp [show ¬(sk.K + du < sk.K) by omega]
        rw [hE]; exact hAdjFace _ _ _ (by rw [hVal]; simp) (by rw [hVal]; simp) hSpec.2.2.2.1
      · have hE : coreVOf core (sk.K + dv) = (core.deepBij ⟨dv % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
          unfold coreVOf; simp [show ¬(sk.K + dv < sk.K) by omega]
        rw [hE]; exact hAdjFace _ _ _ (by rw [hVal]; simp) (by rw [hVal]; simp) hSpec.2.2.2.2.2
    · have hSpec := core_dss_faces_spec core ⟨u, hu⟩
      have hVal := hSpec.1; dsimp only at hVal
      have hP := posTri_of_dir D (core.hDSS_dir ⟨u, hu⟩)
      by_cases hA : sk.i2f.getD u 0 = i.val
      · rw [ite_eq_left (by simp only [beq_iff_eq]; exact hA)] at hId
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
        have hS1 : cRing D hT ha0 hK sh ⟨sk.i2f.getD u 0 % sk.K, Nat.mod_lt _ hKP⟩ = cRing D hT ha0 hK sh i := by
          congr 1; exact Fin.ext (show sk.i2f.getD u 0 % sk.K = i.val by rw [hA, Nat.mod_eq_of_lt i.isLt])
        rcases hId with rfl | rfl
        · have hB := hI2fLt ((u + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
          have hE : coreVOf core (sk.i2f.getD ((u + 1) % sk.Kp) 0) =
              cRing D hT ha0 hK sh ⟨sk.i2f.getD ((u + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKP⟩ := by
            unfold coreVOf; rw [ite_eq_left hB]
          rw [hE]
          exact hAdjFace _ _ _ (by rw [hVal, hS1]; simp) (by rw [hVal]; simp) (by rw [← hS1]; exact hP.1)
        · have hE : coreVOf core (sk.K + sk.dssDeep.getD u 0) =
              (core.deepBij ⟨sk.dssDeep.getD u 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
            unfold coreVOf; rw [ite_eq_right (by omega)]; simp
          rw [hE]
          exact hAdjFace _ _ _ (by rw [hVal, hS1]; simp) (by rw [hVal]; simp) (by rw [← hS1]; exact hP.2.2.1)
      · by_cases hB : sk.i2f.getD ((u + 1) % sk.Kp) 0 = i.val
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact hA),
              ite_eq_left (by simp only [beq_iff_eq]; exact hB)] at hId
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
          have hS2 : cRing D hT ha0 hK sh ⟨sk.i2f.getD ((u + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKP⟩ = cRing D hT ha0 hK sh i := by
            congr 1; exact Fin.ext (show sk.i2f.getD ((u + 1) % sk.Kp) 0 % sk.K = i.val by rw [hB, Nat.mod_eq_of_lt i.isLt])
          rcases hId with rfl | rfl
          · have hL := hI2fLt u hu
            have hE : coreVOf core (sk.i2f.getD u 0) =
                cRing D hT ha0 hK sh ⟨sk.i2f.getD u 0 % sk.K, Nat.mod_lt _ hKP⟩ := by
              unfold coreVOf; rw [ite_eq_left hL]
            rw [hE]
            exact hAdjFace _ _ _ (by rw [hVal, hS2]; simp) (by rw [hVal]; simp) (by rw [← hS2]; exact hP.1.symm)
          · have hE : coreVOf core (sk.K + sk.dssDeep.getD u 0) =
                (core.deepBij ⟨sk.dssDeep.getD u 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
              unfold coreVOf; rw [ite_eq_right (by omega)]; simp
            rw [hE]
            exact hAdjFace _ _ _ (by rw [hVal, hS2]; simp) (by rw [hVal]; simp) (by rw [← hS2]; exact hP.2.1)
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact hA),
              ite_eq_right (by simp only [beq_iff_eq]; exact hB)] at hId
          cases hId
    · obtain ⟨e, he, hEEq⟩ := List.getElem_of_mem hm
      have he' : e < sk.ears.size := by simpa using he
      have hG : sk.ears[e]'he' = (rep, fm) := (Array.getElem_toList he').symm.trans hEEq
      have hSpec := core_ear_faces_spec core ⟨e, he'⟩ hG
      have hVal := hSpec.1; dsimp only at hVal
      have h1 : sk.cSS = 1 := by
        have hC := P.hCSS1; by_contra h0; have := (P.hCSS0 (by omega)).1; omega
      obtain ⟨rep', fm', hE, _, hRepLt, _, _, _, _⟩ := P.hCSS1_ear h1
      have hEq : (rep, fm) = (rep', fm') := by simpa [hE] using hm
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hFuLt := hI2fLt rep hRepLt
      have hFvLt := hI2fLt ((rep + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
      have hFmLt := hEarLt rep fm hE
      have hEFu : coreVOf core (sk.i2f.getD rep 0) =
          cRing D hT ha0 hK sh ⟨sk.i2f.getD rep 0 % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; rw [ite_eq_left hFuLt]
      have hEFm : coreVOf core fm =
          cRing D hT ha0 hK sh ⟨fm % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; rw [ite_eq_left hFmLt]
      have hEFv : coreVOf core (sk.i2f.getD ((rep + 1) % sk.Kp) 0) =
          cRing D hT ha0 hK sh ⟨sk.i2f.getD ((rep + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; rw [ite_eq_left hFvLt]
      dsimp only at hId
      by_cases c1 : i.val = sk.i2f.getD rep 0
      · rw [ite_eq_left (by simp only [beq_iff_eq]; exact c1)] at hId
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
        have hS1 := congrArg (coreVOf core) c1; rw [hSiEq, hEFu] at hS1
        rcases hId with rfl | rfl
        · rw [hEFm]; exact hAdjFace _ _ _ (by rw [hVal, ← hS1]; simp) (by rw [hVal]; simp) (by rw [hS1]; exact hSpec.2.2.2.1)
        · rw [hEFv]; exact hAdjFace _ _ _ (by rw [hVal, ← hS1]; simp) (by rw [hVal]; simp) (by rw [hS1]; exact hSpec.2.2.2.2.2)
      · by_cases c2 : i.val = fm
        · rw [ite_eq_right (by simp only [beq_iff_eq]; exact c1),
              ite_eq_left (by simp only [beq_iff_eq]; exact c2)] at hId
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
          have hS2 := congrArg (coreVOf core) c2; rw [hSiEq, hEFm] at hS2
          rcases hId with rfl | rfl
          · rw [hEFu]; exact hAdjFace _ _ _ (by rw [hVal, ← hS2]; simp) (by rw [hVal]; simp) (by rw [hS2]; exact hSpec.2.2.2.1.symm)
          · rw [hEFv]; exact hAdjFace _ _ _ (by rw [hVal, ← hS2]; simp) (by rw [hVal]; simp) (by rw [hS2]; exact hSpec.2.2.2.2.1)
        · by_cases c3 : i.val = sk.i2f.getD ((rep + 1) % sk.Kp) 0
          · rw [ite_eq_right (by simp only [beq_iff_eq]; exact c1),
                ite_eq_right (by simp only [beq_iff_eq]; exact c2),
                ite_eq_left (by simp only [beq_iff_eq]; exact c3)] at hId
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
            have hS3 := congrArg (coreVOf core) c3; rw [hSiEq, hEFv] at hS3
            rcases hId with rfl | rfl
            · rw [hEFu]; exact hAdjFace _ _ _ (by rw [hVal, ← hS3]; simp) (by rw [hVal]; simp) (by rw [hS3]; exact hSpec.2.2.2.2.2.symm)
            · rw [hEFm]; exact hAdjFace _ _ _ (by rw [hVal, ← hS3]; simp) (by rw [hVal]; simp) (by rw [hS3]; exact hSpec.2.2.2.2.1.symm)
          · rw [ite_eq_right (by simp only [beq_iff_eq]; exact c1),
                ite_eq_right (by simp only [beq_iff_eq]; exact c2),
                ite_eq_right (by simp only [beq_iff_eq]; exact c3)] at hId
            cases hId
    · have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
      have hStepAdj (j : Fin sk.K) :
          cRing D hT ha0 hK sh ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKP⟩ ∈
          neighbors D.center (cRing D hT ha0 hK sh j) := by
        have hD := DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.sso_dir_eq D hT ha0 hK sh j
        have hP := posTri_of_dir D hD
        exact hAdjFace _ _ _ (by rw [hP.2.2.2.2.2.2.2.2.2]; simp)
          (by rw [hP.2.2.2.2.2.2.2.2.2]; simp) hP.1.symm
      rcases hC with rfl | rfl
      · have hE : coreVOf core ((i.val + 1) % sk.K) =
            cRing D hT ha0 hK sh ⟨(i.val + 1) % sk.K, Nat.mod_lt _ hKP⟩ := by
          unfold coreVOf; simp [Nat.mod_lt _ hKP]
        rw [hE]; exact hStepAdj i
      · have hE : coreVOf core ((i.val + sk.K - 1) % sk.K) =
            cRing D hT ha0 hK sh ⟨(i.val + sk.K - 1) % sk.K, Nat.mod_lt _ hKP⟩ := by
          unfold coreVOf; simp [Nat.mod_lt _ hKP]
        rw [hE]
        have hPrev : ((i.val + sk.K - 1) % sk.K + 1) % sk.K = i.val := by
          have := P.hK3
          by_cases c : i.val = 0
          · rw [c, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K),
                show sk.K - 1 + 1 = sk.K by omega, Nat.mod_self]
          · rw [show i.val + sk.K - 1 = (i.val - 1) + sk.K by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.val - 1 < sk.K),
                show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hA := hStepAdj ⟨(i.val + sk.K - 1) % sk.K, Nat.mod_lt _ hKP⟩
        rw [show (⟨((i.val + sk.K - 1) % sk.K + 1) % sk.K, Nat.mod_lt _ hKP⟩ : Fin sk.K) = i
            from Fin.ext hPrev] at hA
        exact mem_neighbors.mpr (mem_neighbors.mp hA).symm
  have hSetEq (i : Fin sk.K) :
      neighbors D.center (cRing D hT ha0 hK sh i) ∩ D.interiorSites =
      ((skelIntNbrs sk i.val).toFinset).image (coreVOf core) := by
    ext v; constructor
    · intro hv
      obtain ⟨hvAdj, hvInt⟩ := Finset.mem_inter.mp hv
      have hadj := mem_neighbors.mp hvAdj
      let ed := edgeOfAdjacent hadj
      obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half ed
      have htc := (touch_iff f ed).mpr ⟨hf1, hf2⟩
      have hSiF : cRing D hT ha0 hK sh i ∈ f.val := htc (by simp [ed, edgeOfAdjacent])
      have hvF : v ∈ f.val := htc (by simp [ed, edgeOfAdjacent])
      have hNeV : v ≠ cRing D hT ha0 hK sh i := hadj.1.symm
      have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
      have hfMem : f ∈ centralFaces D ∪ ssoFaces (cPatch D hT ha0) ∪ sooFacesClean D := by
        rw [hPart.2.2.2]; exact Finset.mem_univ f
      rw [Finset.mem_image]
      have hMemI (id : Nat) (h1 : id ∈ skelIntNbrs sk i.val) (h2 : coreVOf core id = v) :
          ∃ id ∈ (skelIntNbrs sk i.val).toFinset, coreVOf core id = v :=
        ⟨id, List.mem_toFinset.mpr h1, h2⟩
      have hCycMem (id : Nat) (h : id = (i.val + 1) % sk.K ∨ id = (i.val + sk.K - 1) % sk.K) :
          id ∈ skelIntNbrs sk i.val := by
        rw [skelIntNbrs, List.mem_dedup]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr h
      rcases Finset.mem_union.mp hfMem with h12 | h3
      · rcases Finset.mem_union.mp h12 with hC | hSSO
        · rw [centralFaces_eq_core hm30 core] at hC
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC
          rcases hC with ((⟨j, rfl⟩ | ⟨⟨i', j⟩, rfl⟩) | ⟨u, rfl⟩) | ⟨e, rfl⟩
          · exfalso
            rcases hJ : sk.dddEdgeNbrs[j] with ⟨a, b, c, f1, f2, f3⟩
            rw [(core_ddd_faces_spec core j hJ).1] at hSiF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF
            have hs := cRing_shell D hT ha0 hK sh i
            rcases hSiF with h | h | h <;>
              exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ (core.deepBij _).property)
          · rcases hTuple : (sk.sddEdgeNbrs.getD i'.val #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
            have hSpec := (core_sdd_faces_spec core i' j hTuple).1
            rw [hSpec] at hSiF hvF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF hvF
            have hSiEq : i' = i := by
              rcases hSiF with h | h | h
              · exact (cRing_inj D hT ha0 hK sh h).symm
              · exact absurd (h ▸ (core.deepBij _).property)
                  (Finset.disjoint_left.mp (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh i))
              · exact absurd (h ▸ (core.deepBij _).property)
                  (Finset.disjoint_left.mp (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh i))
            subst hSiEq
            have hTupleMem : (du, dv, fd, fsv, fsu) ∈ (sk.sddEdgeNbrs.getD i'.val #[]).toList := by
              rw [← hTuple]; simp only [Array.getD, dite_eq_left j.isLt]; exact Array.getElem_mem_toList j.isLt
            rcases hvF with rfl | rfl | rfl
            · exact absurd rfl hNeV
            · refine hMemI (sk.K + du) ?_ (by unfold coreVOf; simp [show ¬(sk.K + du < sk.K) by omega])
              rw [skelIntNbrs, List.mem_dedup]
              simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
              exact Or.inl (Or.inl (Or.inl ⟨(du, dv, fd, fsv, fsu), hTupleMem, Or.inl rfl⟩))
            · refine hMemI (sk.K + dv) ?_ (by unfold coreVOf; simp [show ¬(sk.K + dv < sk.K) by omega])
              rw [skelIntNbrs, List.mem_dedup]
              simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
              exact Or.inl (Or.inl (Or.inl ⟨(du, dv, fd, fsv, fsu), hTupleMem, Or.inr rfl⟩))
          · have hSpec := (core_dss_faces_spec core u).1; dsimp only at hSpec
            rw [hSpec] at hSiF hvF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF hvF
            set a := sk.i2f.getD u.val 0
            set b := sk.i2f.getD ((u.val + 1) % sk.Kp) 0
            set dz := sk.dssDeep.getD u.val 0
            have haLt := hI2fLt u.val u.isLt
            have hbLt := hI2fLt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
            have hEa : coreVOf core a = cRing D hT ha0 hK sh ⟨a % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; rw [ite_eq_left haLt]
            have hEb : coreVOf core b = cRing D hT ha0 hK sh ⟨b % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; rw [ite_eq_left hbLt]
            have hEz : coreVOf core (sk.K + dz) = (core.deepBij ⟨dz % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
              unfold coreVOf; rw [ite_eq_right (by omega)]; simp
            rcases hSiF with hS1 | hS2 | hS3
            · have haEq : a = i.val := by
                have := congrArg Fin.val (cRing_inj D hT ha0 hK sh hS1); dsimp only at this
                rw [Nat.mod_eq_of_lt haLt] at this; exact this.symm
              rcases hvF with rfl | rfl | rfl
              · exact absurd hS1.symm hNeV
              · refine hMemI b ?_ hEb
                rw [skelIntNbrs, List.mem_dedup]
                simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                exact Or.inl (Or.inl (Or.inr ⟨u.val, u.isLt, by simp [a, b, haEq]⟩))
              · refine hMemI (sk.K + dz) ?_ hEz
                rw [skelIntNbrs, List.mem_dedup]
                simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                exact Or.inl (Or.inl (Or.inr ⟨u.val, u.isLt, by simp [a, dz, haEq]⟩))
            · have hbEq : b = i.val := by
                have := congrArg Fin.val (cRing_inj D hT ha0 hK sh hS2); dsimp only at this
                rw [Nat.mod_eq_of_lt hbLt] at this; exact this.symm
              rcases hvF with rfl | rfl | rfl
              · refine hMemI a ?_ hEa
                rw [skelIntNbrs, List.mem_dedup]
                simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                by_cases hAB : a = i.val
                · exfalso
                  have hAB' : (⟨a % sk.K, Nat.mod_lt _ hKP⟩ : Fin sk.K) = ⟨b % sk.K, Nat.mod_lt _ hKP⟩ :=
                    Fin.ext (show a % sk.K = b % sk.K by rw [hAB, hbEq])
                  exact hNeV (hS2.symm ▸ (congrArg (cRing D hT ha0 hK sh) hAB'))
                · refine Or.inl (Or.inl (Or.inr ⟨u.val, u.isLt, ?_⟩))
                  rw [ite_eq_right (by simpa [a] using hAB), ite_eq_left (by simpa [b] using hbEq)]
                  exact List.mem_cons_self
              · exact absurd hS2.symm hNeV
              · refine hMemI (sk.K + dz) ?_ hEz
                rw [skelIntNbrs, List.mem_dedup]
                simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                refine Or.inl (Or.inl (Or.inr ⟨u.val, u.isLt, ?_⟩))
                by_cases hAB : a = i.val
                · rw [ite_eq_left (by simpa [a] using hAB)]; simp [dz]
                · rw [ite_eq_right (by simpa [a] using hAB), ite_eq_left (by simpa [b] using hbEq)]; simp [dz]
            · exact absurd (hS3 ▸ (core.deepBij _).property)
                (Finset.disjoint_left.mp (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh i))
          · rcases hPair : sk.ears[e] with ⟨rep, fm⟩
            have hSpec := (core_ear_faces_spec core e hPair).1
            rw [hSpec] at hSiF hvF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF hvF
            have hPairMem : (rep, fm) ∈ sk.ears.toList := by
              rw [← hPair]; exact Array.getElem_mem_toList e.isLt
            have h1 : sk.cSS = 1 := by
              have hC := P.hCSS1; by_contra h0; have := (P.hCSS0 (by omega)).1; exact absurd e.isLt (by omega)
            obtain ⟨rep', fm', hEL, _, hRepLt, _, _, _, _⟩ := P.hCSS1_ear h1
            have hEq : (rep, fm) = (rep', fm') := by simpa [hEL] using hPairMem
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have hFuLt := hI2fLt rep hRepLt
            have hFvLt := hI2fLt ((rep + 1) % sk.Kp) (Nat.mod_lt _ (by omega))
            have hFmLt := hEarLt rep fm hEL
            set fu := sk.i2f.getD rep 0
            set fv := sk.i2f.getD ((rep + 1) % sk.Kp) 0
            have hEFu : coreVOf core fu = cRing D hT ha0 hK sh ⟨fu % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; simp [hFuLt]
            have hEFm : coreVOf core fm = cRing D hT ha0 hK sh ⟨fm % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; simp [hFmLt]
            have hEFv : coreVOf core fv = cRing D hT ha0 hK sh ⟨fv % sk.K, Nat.mod_lt _ hKP⟩ := by unfold coreVOf; simp [hFvLt]
            have hEarM (id : Nat) (hm' : id ∈ (if i.val == fu then [fm, fv]
                else if i.val == fm then [fu, fv]
                else if i.val == fv then [fu, fm] else [])) : id ∈ skelIntNbrs sk i.val := by
              rw [skelIntNbrs, List.mem_dedup]
              simp only [List.mem_append, List.mem_flatMap]
              exact Or.inl (Or.inr ⟨(rep, fm), hPairMem, hm'⟩)
            rcases hSiF with hS1 | hS2 | hS3
            · have hc1 : i.val = fu := by
                have := congrArg Fin.val (cRing_inj D hT ha0 hK sh hS1); dsimp only at this
                rw [Nat.mod_eq_of_lt hFuLt] at this; exact this
              rcases hvF with rfl | rfl | rfl
              · exact absurd hS1.symm hNeV
              · exact hMemI fm (hEarM fm (by simp [hc1])) hEFm
              · exact hMemI fv (hEarM fv (by simp [hc1])) hEFv
            · have hc2 : i.val = fm := by
                have := congrArg Fin.val (cRing_inj D hT ha0 hK sh hS2); dsimp only at this
                rw [Nat.mod_eq_of_lt hFmLt] at this; exact this
              rcases hvF with rfl | rfl | rfl
              · exact hMemI fu (hEarM fu (by
                  by_cases h12 : fm = fu
                  · exfalso; exact hNeV (hS2.symm ▸ congrArg (cRing D hT ha0 hK sh) (Fin.ext (by dsimp only; rw [h12])))
                  · simp [hc2, beq_false_of_ne h12])) hEFu
              · exact absurd hS2.symm hNeV
              · exact hMemI fv (hEarM fv (by
                  by_cases h12 : fm = fu
                  · exfalso; exact (core_ear_faces_spec core e hPair).2.2.2.1
                      (congrArg (cRing D hT ha0 hK sh) (Fin.ext (by dsimp only; rw [h12])))
                  · simp [hc2, beq_false_of_ne h12])) hEFv
            · have hc3 : i.val = fv := by
                have := congrArg Fin.val (cRing_inj D hT ha0 hK sh hS3); dsimp only at this
                rw [Nat.mod_eq_of_lt hFvLt] at this; exact this
              rcases hvF with rfl | rfl | rfl
              · exact hMemI fu (hEarM fu (by
                  by_cases h31 : fv = fu
                  · exfalso; exact hNeV (hS3.symm ▸ congrArg (cRing D hT ha0 hK sh) (Fin.ext (by dsimp only; rw [h31])))
                  · by_cases h32 : fv = fm
                    · rw [ite_eq_right (by simpa [hc3] using h31), ite_eq_left (by simp [hc3, h32])]; simp
                    · rw [ite_eq_right (by simpa [hc3] using h31), ite_eq_right (by simpa [hc3] using h32), ite_eq_left (by simp [hc3])]; simp)) hEFu
              · exact hMemI fm (hEarM fm (by
                  by_cases h31 : fv = fu
                  · rw [ite_eq_left (by simp [hc3, h31])]; simp
                  · by_cases h32 : fv = fm
                    · exfalso; exact hNeV (hS3.symm ▸ by congr 1; exact Fin.ext (by simp [h32]))
                    · rw [ite_eq_right (by simpa [hc3] using h31), ite_eq_right (by simpa [hc3] using h32), ite_eq_left (by simp [hc3])]; simp)) hEFm
              · exact absurd hS3.symm hNeV
        · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hSSO
          have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
          let j : Fin sk.K := ⟨(idxP.val + sk.K - sh % sk.K) % sk.K, Nat.mod_lt _ hKP⟩
          have hIdx : (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j).cast hSz.symm = idxP := by
            apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, j]
            have hs' : sh % sk.K < sk.K := Nat.mod_lt _ hKP
            have hsd : sh - sh % sk.K = sk.K * (sh / sk.K) := by have := Nat.div_add_mod sh sk.K; omega
            have hModLe : sh % sk.K ≤ sh := Nat.mod_le sh sk.K
            rw [Nat.add_mod_mod, show sh + (idxP.val + sk.K - sh % sk.K) = idxP.val + (sh - sh % sk.K) + sk.K by omega,
              Nat.add_mod_right, hsd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hSz ▸ idxP.isLt)]
          have hD := sso_dir_eq D hT ha0 hK sh j; dsimp only at hD; rw [hIdx] at hD
          have hV := (posTri_of_dir D hD).2.2.2.2.2.2.2.2.2
          rw [hV] at hSiF hvF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF hvF
          have hNB (b : Fin D.B) : D.boundary.owner b ∉ D.interiorSites := fun hI => by
            have hU := shell_union_deep_eq_interior D
            rw [← hU] at hI
            rcases Finset.mem_union.mp hI with hS | hDp
            · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary b) hS
            · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary b) hDp
          have hSiB : cRing D hT ha0 hK sh i ∈ D.interiorSites :=
            ShellSites_subset_interior D (cRing_shell D hT ha0 hK sh i)
          rcases hSiF with h1 | h2 | h3
          · have hJ1 : (j.val + 1) % sk.K = i.val := congrArg Fin.val (cRing_inj D hT ha0 hK sh h1.symm)
            rcases hvF with hv1 | hv2 | hv3
            · exact absurd (hv1.trans h1.symm) hNeV
            · refine hMemI j.val (hCycMem _ (Or.inr ?_)) (by rw [hv2]; unfold coreVOf; simp [j.isLt, Nat.mod_eq_of_lt j.isLt])
              rw [← hJ1]
              by_cases c : j.val + 1 < sk.K
              · rw [Nat.mod_eq_of_lt c, show j.val + 1 + sk.K - 1 = j.val + sk.K by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              · rw [show j.val + 1 = sk.K by omega, Nat.mod_self, Nat.zero_add,
                    Nat.mod_eq_of_lt (by have := P.hK3; omega : sk.K - 1 < sk.K)]; omega
            · exact absurd (hv3 ▸ hvInt) (hNB _)
          · have hJ2 : j.val = i.val := congrArg Fin.val (cRing_inj D hT ha0 hK sh h2.symm)
            rcases hvF with hv1 | hv2 | hv3
            · refine hMemI ((i.val + 1) % sk.K) (hCycMem _ (Or.inl rfl))
                (by rw [hv1]; unfold coreVOf; simp [Nat.mod_lt _ hKP, hJ2])
            · exact absurd (hv2.trans h2.symm) hNeV
            · exact absurd (hv3 ▸ hvInt) (hNB _)
          · exact absurd (h3 ▸ hSiB) (hNB _)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
        rw [boundaryEdgeFace_val D k] at hSiF hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hSiF hvF
        have hNB (b : Fin D.B) : D.boundary.owner b ∉ D.interiorSites := fun hI => by
          have hU := shell_union_deep_eq_interior D
          rw [← hU] at hI
          rcases Finset.mem_union.mp hI with hS | hDp
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary b) hS
          · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary b) hDp
        have hSiB := ShellSites_subset_interior D (cRing_shell D hT ha0 hK sh i)
        rcases hSiF with h | h | h
        · exact absurd (h ▸ hSiB) (hNB _)
        · exact absurd (h ▸ hSiB) (hNB _)
        · rcases hvF with hv1 | hv2 | hv3
          · exact absurd (hv1 ▸ hvInt) (hNB _)
          · exact absurd (hv2 ▸ hvInt) (hNB _)
          · exact absurd (hv3.trans h.symm) hNeV
    · intro hv
      obtain ⟨id, hid, rfl⟩ := Finset.mem_image.mp hv
      exact hAdjOfMem i id (List.mem_toFinset.mp hid)
  apply List.ext_getElem
  · simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, P.hHSz]
  · intro idx h1 h2
    have hi : idx < sk.K := by simpa [P.hHSz] using h2
    have hL : (canonicalDihedralHShell D hT ha0 hK sh false).toList[idx]'h1 =
        interiorNeighborCount D (cRing D hT ha0 hK sh ⟨idx, hi⟩) := by
      have hSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = sk.K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hG := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false) hi 0
      rw [show (canonicalDihedralHShell D hT ha0 hK sh false).toList[idx]'h1 =
          (canonicalDihedralHShell D hT ha0 hK sh false).getD idx 0 by
        simp [Array.getD, hSz, hi]]
      exact hG
    rw [hL]; unfold interiorNeighborCount
    rw [hSetEq ⟨idx, hi⟩, Finset.card_image_of_injOn (fun a ha b hb heq =>
      coreVOf_inj core (hNbrLt idx hi a (List.mem_toFinset.mp ha))
        (hNbrLt idx hi b (List.mem_toFinset.mp hb)) heq)]
    rw [List.toFinset_card_of_nodup (by rw [skelIntNbrs]; exact List.nodup_dedup _)]
    have hR : sk.hShell.toList[idx]'h2 = sk.hShell.getD idx 0 := by
      simp [Array.getD, P.hHSz, hi]
    rw [hR]; exact hIntDeg idx hi

/-- Exact deep-site degree equality from `SkelS3CoreAlign` (links `md26_f2_g3_deg56` to `pt = 58`). -/
theorem siteDegree_deep_eq_of_coreAlign (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF) (z : Fin sk.d) :
    siteDegree D (core.deepBij z).val = (skelDeepNbrs sk z.val).length := by
  have P := skelS3WFProps_of_check hWF
  have hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  have hI2fLt (u : Nat) (hu : u < sk.Kp) : sk.i2f.getD u 0 < sk.K := by
    by_cases h0 : sk.cSS = 0
    · obtain ⟨_, hKp, hI2f⟩ := P.hCSS0 h0
      have hL := congrArg (fun xs : List Nat => xs.getD u 0) hI2f
      have hArr : sk.i2f.toList.getD u 0 = sk.i2f.getD u 0 := by simp [List.getD, Array.getD, P.hI2fSz, hu]
      rw [hArr, List.getD_eq_getElem _ _ (by simp [hKp ▸ hu]), List.getElem_range] at hL
      rw [hL]; exact hKp ▸ hu
    · have h1 : sk.cSS = 1 := by have := P.hCSS1; omega
      obtain ⟨_, fm, _, _, _, _, _, hI2f, _⟩ := P.hCSS1_ear h1
      have hMem : sk.i2f.getD u 0 ∈ (List.range sk.K).filter (· != fm) := by
        rw [← hI2f]; have hu' : u < sk.i2f.size := P.hI2fSz ▸ hu
        simp [Array.getD, hu']
      exact List.mem_range.mp (List.mem_of_mem_filter hMem)
  have hKpPos : 0 < sk.Kp := by
    by_cases h0 : sk.cSS = 0
    · have := (P.hCSS0 h0).2.1; omega
    · have hC := P.hCSS1; obtain ⟨_, _, _, hKp1, _, _, _, _, _⟩ := P.hCSS1_ear (by omega)
      have := P.hK3; omega
  have hNbrLt (id : Nat) (hid : id ∈ skelDeepNbrs sk z.val) : id < sk.K + sk.d := by
    rw [skelDeepNbrs, List.mem_dedup] at hid
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hid
    rcases hid with (⟨⟨a, b, c, _, _, _⟩, hm, hId⟩ | ⟨i, hi, ⟨du, dv, _, _, _⟩, hm, hId⟩) | ⟨u, hu, hId⟩
    · have hB := P.hDDD_lt _ hm; dsimp only at hB
      rcases hId with (h | h) | h <;> (split_ifs at h <;> simp at h) <;> rcases h with rfl | rfl <;> omega
    · have hB := P.hSDD_lt i hi _ hm; dsimp only at hB
      rcases hId with h | h <;> (split_ifs at h <;> simp at h) <;> rcases h with rfl | rfl <;> omega
    · split_ifs at hId
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
        rcases hId with rfl | rfl
        · have := hI2fLt u hu; omega
        · have := hI2fLt ((u + 1) % sk.Kp) (Nat.mod_lt _ hKpPos); omega
      · cases hId
  have hEq : neighbors D.center (core.deepBij z).val =
      (skelDeepNbrs sk z.val).toFinset.image (coreVOf core) := by
    have hZMem := (core.deepBij z).property
    have hZNoB (b : Fin D.B) : (core.deepBij z).val ≠ D.boundary.owner b := fun h =>
      Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary b) hZMem
    have hEz : coreVOf core (sk.K + z.val) = (core.deepBij z).val := by
      unfold coreVOf; simp [show ¬(sk.K + z.val < sk.K) by omega, Nat.mod_eq_of_lt z.isLt]
    ext v; constructor
    · intro hv
      have hadj := mem_neighbors.mp hv
      let ed := edgeOfAdjacent hadj
      obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half ed
      have htc := (touch_iff f ed).mpr ⟨hf1, hf2⟩
      have hzF : (core.deepBij z).val ∈ f.val := htc (by simp [ed, edgeOfAdjacent])
      have hvF : v ∈ f.val := htc (by simp [ed, edgeOfAdjacent])
      have hNeV : v ≠ (core.deepBij z).val := hadj.1.symm
      have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
      have hfMem : f ∈ centralFaces D ∪ ssoFaces (cPatch D hT ha0) ∪ sooFacesClean D := by
        rw [hPart.2.2.2]; exact Finset.mem_univ f
      have hInC : f ∈ centralFaces D := by
        rcases Finset.mem_union.mp hfMem with h12 | h3
        · rcases Finset.mem_union.mp h12 with hC | hSSO
          · exact hC
          · exfalso
            obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hSSO
            have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
            let j : Fin sk.K := ⟨(idxP.val + sk.K - sh % sk.K) % sk.K, Nat.mod_lt _ hKP⟩
            have hIdx : (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j).cast hSz.symm = idxP := by
              apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, j]
              have hs' : sh % sk.K < sk.K := Nat.mod_lt _ hKP
              have hsd : sh - sh % sk.K = sk.K * (sh / sk.K) := by have := Nat.div_add_mod sh sk.K; omega
              have hModLe : sh % sk.K ≤ sh := Nat.mod_le sh sk.K
              rw [Nat.add_mod_mod, show sh + (idxP.val + sk.K - sh % sk.K) = idxP.val + (sh - sh % sk.K) + sk.K by omega,
                Nat.add_mod_right, hsd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hSz ▸ idxP.isLt)]
            have hD := sso_dir_eq D hT ha0 hK sh j; dsimp only at hD; rw [hIdx] at hD
            rw [(posTri_of_dir D hD).2.2.2.2.2.2.2.2.2] at hzF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
            rcases hzF with h | h | h
            · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh _) hZMem
            · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh _) hZMem
            · exact hZNoB _ h
        · exfalso
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
          rw [boundaryEdgeFace_val D k] at hzF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
          rcases hzF with h | h | h
          · exact hZNoB _ h
          · exact hZNoB _ h
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D)
              (by rw [h]; exact (by
                have hAp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_mem_boundary_or_shell D k
                exact hAp.resolve_left (fun hb => Finset.disjoint_left.mp (disjoint_boundary_deep D) hb (h ▸ hZMem)))) hZMem
      rw [centralFaces_eq_core hm30 core] at hInC
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hInC
      rw [Finset.mem_image]
      have hPack (id : Nat) (h1 : id ∈ skelDeepNbrs sk z.val) (h2 : coreVOf core id = v) :
          ∃ id ∈ (skelDeepNbrs sk z.val).toFinset, coreVOf core id = v :=
        ⟨id, List.mem_toFinset.mpr h1, h2⟩
      have hZd (k : Nat) (hk : k < sk.d) (heq : (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val = (core.deepBij z).val) :
          k = z.val := by
        have := congrArg Fin.val (core.deepBij.injective (Subtype.ext heq))
        simpa [Nat.mod_eq_of_lt hk] using this
      rcases hInC with ((⟨j, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨u, rfl⟩) | ⟨e, rfl⟩
      · rcases hT3 : sk.dddEdgeNbrs[j] with ⟨a, b, c, f1, f2, f3⟩
        have hSpec := (core_ddd_faces_spec core j hT3).1
        have hB := P.hDDD_lt _ (hT3 ▸ Array.getElem_mem_toList j.isLt)
        rw [hSpec] at hzF hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF hvF
        have hMemT : (a, b, c, f1, f2, f3) ∈ sk.dddEdgeNbrs.toList := hT3 ▸ Array.getElem_mem_toList j.isLt
        have hEd (k : Nat) : coreVOf core (sk.K + k) = (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
          unfold coreVOf; simp [show ¬(sk.K + k < sk.K) by omega]
        rcases hzF with hz | hz | hz
        · have haZ := hZd a hB.1 hz.symm
          rcases hvF with rfl | rfl | rfl
          · exact absurd hz.symm hNeV
          · refine hPack (sk.K + b) ?_ (hEd b)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [haZ]⟩)
          · refine hPack (sk.K + c) ?_ (hEd c)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [haZ]⟩)
        · have hbZ := hZd b hB.2.1 hz.symm
          rcases hvF with rfl | rfl | rfl
          · refine hPack (sk.K + a) ?_ (hEd a)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [hbZ]⟩)
          · exact absurd hz.symm hNeV
          · refine hPack (sk.K + c) ?_ (hEd c)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [hbZ]⟩)
        · have hcZ := hZd c hB.2.2.1 hz.symm
          rcases hvF with rfl | rfl | rfl
          · refine hPack (sk.K + a) ?_ (hEd a)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [hcZ]⟩)
          · refine hPack (sk.K + b) ?_ (hEd b)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl ⟨(a, b, c, f1, f2, f3), hMemT, by simp [hcZ]⟩)
          · exact absurd hz.symm hNeV
      · rcases hT5 : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
        have hSpec := (core_sdd_faces_spec core i j hT5).1
        have hMemT : (du, dv, fd, fsv, fsu) ∈ (sk.sddEdgeNbrs.getD i.val #[]).toList := by
          rw [← hT5]; simp only [Array.getD, dite_eq_left j.isLt]; exact Array.getElem_mem_toList j.isLt
        have hB := P.hSDD_lt i.val i.isLt _ hMemT
        rw [hSpec] at hzF hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF hvF
        have hEd (k : Nat) : coreVOf core (sk.K + k) = (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
          unfold coreVOf; simp [show ¬(sk.K + k < sk.K) by omega]
        have hEi : coreVOf core i.val = cRing D hT ha0 hK sh i := by
          unfold coreVOf; simp [i.isLt, Nat.mod_eq_of_lt i.isLt]
        rcases hzF with hz | hz | hz
        · exact absurd (hz ▸ cRing_shell D hT ha0 hK sh i) (Finset.disjoint_left.mp (disjoint_shell_deep D) · hZMem)
        · have huZ := hZd du hB.1 hz.symm
          rcases hvF with rfl | rfl | rfl
          · refine hPack i.val ?_ hEi
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inr ⟨i.val, i.isLt, (du, dv, fd, fsv, fsu), hMemT, by simp [huZ]⟩)
          · exact absurd hz.symm hNeV
          · refine hPack (sk.K + dv) ?_ (hEd dv)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inr ⟨i.val, i.isLt, (du, dv, fd, fsv, fsu), hMemT, by simp [huZ]⟩)
        · have hvZ := hZd dv hB.2.1 hz.symm
          rcases hvF with rfl | rfl | rfl
          · refine hPack i.val ?_ hEi
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inr ⟨i.val, i.isLt, (du, dv, fd, fsv, fsu), hMemT, by simp [hvZ]⟩)
          · refine hPack (sk.K + du) ?_ (hEd du)
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inl (Or.inr ⟨i.val, i.isLt, (du, dv, fd, fsv, fsu), hMemT, by simp [hvZ]⟩)
          · exact absurd hz.symm hNeV
      · have hSpec := (core_dss_faces_spec core u).1; dsimp only at hSpec
        rw [hSpec] at hzF hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF hvF
        rcases hzF with hz | hz | hz
        · exact absurd (hz ▸ cRing_shell D hT ha0 hK sh _) (Finset.disjoint_left.mp (disjoint_shell_deep D) · hZMem)
        · exact absurd (hz ▸ cRing_shell D hT ha0 hK sh _) (Finset.disjoint_left.mp (disjoint_shell_deep D) · hZMem)
        · have hdZ := hZd (sk.dssDeep.getD u.val 0) (P.hDSS_lt u.val u.isLt) hz.symm
          have haLt := hI2fLt u.val u.isLt
          have hbLt := hI2fLt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ (by
            rcases Nat.eq_zero_or_pos sk.Kp with h | hp; · exact absurd u.isLt (by omega)
            · exact hp))
          rcases hvF with rfl | rfl | rfl
          · refine hPack (sk.i2f.getD u.val 0) ?_ (by unfold coreVOf; rw [ite_eq_left haLt])
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨u.val, u.isLt, by simp [hdZ]⟩
          · refine hPack (sk.i2f.getD ((u.val + 1) % sk.Kp) 0) ?_ (by unfold coreVOf; rw [ite_eq_left hbLt])
            rw [skelDeepNbrs, List.mem_dedup]; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨u.val, u.isLt, by simp [hdZ]⟩
          · exact absurd hz.symm hNeV
      · exfalso
        rcases hE : sk.ears[e] with ⟨rep, fm⟩
        rw [(core_ear_faces_spec core e hE).1] at hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with hz | hz | hz <;>
          exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hz ▸ cRing_shell D hT ha0 hK sh _) hZMem
    · intro hv
      obtain ⟨id, hid, rfl⟩ := Finset.mem_image.mp hv
      have hid' := List.mem_toFinset.mp hid
      rw [skelDeepNbrs, List.mem_dedup] at hid'
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hid'
      have hAdjF (f : D.Face) (a b : Fin D.m) (ha : a ∈ f.val) (hb : b ∈ f.val) (hne : a ≠ b) :
          b ∈ neighbors D.center a := mem_neighbors.mpr (adjacent_of_face D f hne ha hb)
      have hEd (k : Nat) : coreVOf core (sk.K + k) = (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val := by
        unfold coreVOf; simp [show ¬(sk.K + k < sk.K) by omega]
      rcases hid' with (⟨⟨a, b, c, f1, f2, f3⟩, hm, hId⟩ | ⟨i, hi, ⟨du, dv, fd, fsv, fsu⟩, hm, hId⟩) | ⟨u, hu, hId⟩
      · obtain ⟨j, hj, hJEq⟩ := List.getElem_of_mem hm
        have hj' : j < sk.dddEdgeNbrs.size := by simpa using hj
        have hT3 : sk.dddEdgeNbrs[j]'hj' = (a, b, c, f1, f2, f3) := (Array.getElem_toList hj').symm.trans hJEq
        have hSpec := core_ddd_faces_spec core ⟨j, hj'⟩ hT3
        have hVal := hSpec.1
        have hB := P.hDDD_lt _ hm
        have hZF (k : Nat) (hk : k < sk.d) (he : k = z.val) :
            (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val = (core.deepBij z).val := by
          apply congrArg Subtype.val; apply congrArg core.deepBij; apply Fin.ext; dsimp only; rw [he, Nat.mod_eq_of_lt z.isLt]
        rcases hId with (h | h) | h
        · split_ifs at h with hEq
          · have hzE := beq_iff_eq.mp hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> rw [hEd]
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF a hB.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF a hB.1 hzE]; exact hSpec.2.2.2.1)
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF a hB.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF a hB.1 hzE]; exact hSpec.2.2.2.2.2)
          · cases h
        · split_ifs at h with hEq
          · have hzE := beq_iff_eq.mp hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> rw [hEd]
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF b hB.2.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF b hB.2.1 hzE]; exact hSpec.2.2.2.1.symm)
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF b hB.2.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF b hB.2.1 hzE]; exact hSpec.2.2.2.2.1)
          · cases h
        · split_ifs at h with hEq
          · have hzE := beq_iff_eq.mp hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> rw [hEd]
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF c hB.2.2.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF c hB.2.2.1 hzE]; exact hSpec.2.2.2.2.2.symm)
            · exact hAdjF _ _ _ (by rw [hVal, ← hZF c hB.2.2.1 hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF c hB.2.2.1 hzE]; exact hSpec.2.2.2.2.1.symm)
          · cases h
      · obtain ⟨j, hj, hJEq⟩ := List.getElem_of_mem hm
        have hj' : j < (sk.sddEdgeNbrs.getD i #[]).size := by simpa using hj
        have hT5 : (sk.sddEdgeNbrs.getD i #[]).getD j default = (du, dv, fd, fsv, fsu) := by
          simp only [Array.getD, dite_eq_left hj']; exact (Array.getElem_toList hj').symm.trans hJEq
        have hSpec := core_sdd_faces_spec core ⟨i, hi⟩ ⟨j, hj'⟩ hT5
        have hVal := hSpec.1
        have hEi : coreVOf core i = cRing D hT ha0 hK sh ⟨i, hi⟩ := by unfold coreVOf; simp [hi, Nat.mod_eq_of_lt hi]
        have hZF (k : Nat) (he : k = z.val) :
            (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val = (core.deepBij z).val := by
          apply congrArg Subtype.val; apply congrArg core.deepBij; apply Fin.ext; dsimp only; rw [he, Nat.mod_eq_of_lt z.isLt]
        rcases hId with h | h
        · split_ifs at h with hEq
          · have hzE := beq_iff_eq.mp hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · rw [hEi]; exact hAdjF _ _ _ (by rw [hVal, ← hZF du hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF du hzE]; exact hSpec.2.2.2.1.symm)
            · rw [hEd]; exact hAdjF _ _ _ (by rw [hVal, ← hZF du hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF du hzE]; exact hSpec.2.2.2.2.1)
          · cases h
        · split_ifs at h with hEq
          · have hzE := beq_iff_eq.mp hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · rw [hEi]; exact hAdjF _ _ _ (by rw [hVal, ← hZF dv hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF dv hzE]; exact hSpec.2.2.2.2.2.symm)
            · rw [hEd]; exact hAdjF _ _ _ (by rw [hVal, ← hZF dv hzE]; simp) (by rw [hVal]; simp) (by rw [← hZF dv hzE]; exact hSpec.2.2.2.2.1.symm)
          · cases h
      · split_ifs at hId with hEq
        · have hzE := beq_iff_eq.mp hEq
          have hVal := (core_dss_faces_spec core ⟨u, hu⟩).1; dsimp only at hVal
          have hP := posTri_of_dir D (core.hDSS_dir ⟨u, hu⟩)
          have hZF : (core.deepBij ⟨sk.dssDeep.getD u 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).val = (core.deepBij z).val := by
            apply congrArg Subtype.val; apply congrArg core.deepBij; apply Fin.ext; change sk.dssDeep.getD u 0 % sk.d = z.val; rw [hzE, Nat.mod_eq_of_lt z.isLt]
          have haLt := hI2fLt u hu
          have hbLt := hI2fLt ((u + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hId
          rcases hId with rfl | rfl
          · rw [show coreVOf core (sk.i2f.getD u 0) = cRing D hT ha0 hK sh ⟨sk.i2f.getD u 0 % sk.K, Nat.mod_lt _ hKP⟩
              by unfold coreVOf; rw [ite_eq_left haLt]]
            exact hAdjF _ _ _ (by rw [hVal, ← hZF]; simp) (by rw [hVal]; simp) (by rw [← hZF]; exact hP.2.2.1.symm)
          · rw [show coreVOf core (sk.i2f.getD ((u + 1) % sk.Kp) 0) = cRing D hT ha0 hK sh ⟨sk.i2f.getD ((u + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKP⟩
              by unfold coreVOf; rw [ite_eq_left hbLt]]
            exact hAdjF _ _ _ (by rw [hVal, ← hZF]; simp) (by rw [hVal]; simp) (by rw [← hZF]; exact hP.2.1.symm)
        · cases hId
  change (neighbors D.center (core.deepBij z).val).card = _
  rw [hEq, Finset.card_image_of_injOn (fun a ha b hb heq =>
    coreVOf_inj core (hNbrLt a (List.mem_toFinset.mp ha))
      (hNbrLt b (List.mem_toFinset.mp hb)) heq)]
  exact List.toFinset_card_of_nodup (by rw [skelDeepNbrs]; exact List.nodup_dedup _)

/-- Direct `D4EdgeChord` extraction from `SkelS3CoreAlign` whenever `sk.dddEdgeNbrs` contains
the chord between the deep vertices of rim edges `a0` and `a2`. -/
theorem d4EdgeChord_of_coreAlign
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    {q0 q2 : Nat} (hq0 : q0 < sk.Kp) (hq2 : q2 < sk.Kp)
    (hCh : skelHasChord sk (sk.dssDeep.getD q0 0) (sk.dssDeep.getD q2 0) = true) :
    let a0 := sk.i2f.getD q0 0; let b0 := sk.i2f.getD ((q0 + 1) % sk.Kp) 0
    let a2 := sk.i2f.getD q2 0; let b2 := sk.i2f.getD ((q2 + 1) % sk.Kp) 0
    D4EdgeChord D hT ha0 sh a0 b0 a2 b2 := by
  intro a0 b0 a2 b2
  have P := skelS3WFProps_of_check hWF
  have hKP : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  have hD0Lt : sk.dssDeep.getD q0 0 < sk.d := P.hDSS_lt q0 hq0
  have hD2Lt : sk.dssDeep.getD q2 0 < sk.d := P.hDSS_lt q2 hq2
  have hSpec0 := core_dss_faces_spec core ⟨q0, hq0⟩
  have hSpec2 := core_dss_faces_spec core ⟨q2, hq2⟩
  have hVtx (idx : Nat) :
      (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotatePatch
        (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh).vertex
        ⟨idx % (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotatePatch
          (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh).size,
         Nat.mod_lt _ (centralPatch_size_pos D hT _)⟩ =
      cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKP⟩ := by
    have hSz := (centralPatch_size_eq_shellCount
      (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh)).trans hK
    have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh
      ⟨idx % sk.K, Nat.mod_lt _ hKP⟩
    simpa [shellRing, hSz, cRing] using hS
  unfold skelHasChord at hCh
  simp only [Bool.and_eq_true, bne_iff_ne] at hCh
  obtain ⟨hNe02, hAny⟩ := hCh
  obtain ⟨j, hj, hBoth⟩ := Array.any_iff_exists.mp hAny
  rcases hT3 : sk.dddEdgeNbrs[j]'hj with ⟨x, y, z, f1, f2, f3⟩
  rw [hT3] at hBoth
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hBoth
  have hJSpec := (core_ddd_faces_spec core ⟨j, hj⟩ hT3).1
  have hInF (w : Nat) (hw : w ∈ [x, y, z]) :
      (core.deepBij ⟨w % sk.d, Nat.mod_lt _ core.hdPos⟩).val ∈ (core.dddFace ⟨j, hj⟩).val := by
    rw [hJSpec]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  refine ⟨(core.deepBij ⟨sk.dssDeep.getD q0 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).val,
    (core.deepBij ⟨sk.dssDeep.getD q2 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).val,
    core.dssFace ⟨q0, hq0⟩, core.dssFace ⟨q2, hq2⟩,
    (core.deepBij _).property, (core.deepBij _).property,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (core_dss_faces_spec core ⟨q0, hq0⟩).2.2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (core_dss_faces_spec core ⟨q2, hq2⟩).2.2⟩,
    by rw [hVtx, hSpec0.1]; simp [a0],
    by rw [hVtx, hSpec0.1]; simp [b0],
    by rw [hSpec0.1]; simp,
    by rw [hVtx, hSpec2.1]; simp [a2],
    by rw [hVtx, hSpec2.1]; simp [b2],
    by rw [hSpec2.1]; simp,
    adjacent_of_face D (core.dddFace ⟨j, hj⟩)
      (fun he => hNe02 (by
        have hM := congrArg Fin.val (core.deepBij.injective (Subtype.ext he))
        dsimp only at hM
        rw [Nat.mod_eq_of_lt hD0Lt, Nat.mod_eq_of_lt hD2Lt] at hM
        exact hM))
      (hInF _ hBoth.2.2.1) (hInF _ hBoth.2.2.2)⟩

end CoreProps

/-! ## Section 3: Engine-3 Fixed Checker Hypothesis & Memo-Sound Extraction -/

/-- Engine-3 verification hypothesis: `checkDPEng3FixedBundles` holds on `SkelBank00`
(discharged unconditionally in `PartitionTree.EngineThreeGuard`). -/
abbrev K3Engine3DPFixedHyp : Prop :=
  ∀ (sd : Array Int), SkelBank00.skel_bank_2054.decode = some sd →
    checkDPEng3FixedBundles sd = true

/-- Exact `7` Engine-3 (`cSS = 1`) `(dpPayloads, li, pi)` bundles (`pt ∈ [57..63]`). -/
def eng3Pairs : List (Array Payload × Nat × Nat) :=
  [(DPPart01.payloads, 6, 62), (DPPart03.payloads, 8, 57),
   (DPPart04.payloads, 6, 58), (DPPart04.payloads, 7, 60),
   (DPPart04.payloads, 8, 63), (DPPart05.payloads, 8, 59),
   (DPPart07.payloads, 9, 61)]

def checkAllCSS1InEng3 : Bool :=
  (List.range 64).all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b => (b.dom.cSS != 1) || ([57, 58, 59, 60, 61, 62, 63].contains pi)

theorem all_cSS1_in_eng3_ok : checkAllCSS1InEng3 = true := by
  native_decide

theorem cSS1_mem_eng3_ptIdx {pi : Nat} (hPi : pi < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPi)) = some b)
    (hC1 : b.dom.cSS = 1) :
    pi ∈ [57, 58, 59, 60, 61, 62, 63] := by
  have h := List.all_eq_true.mp all_cSS1_in_eng3_ok pi (List.mem_range.mpr hPi)
  have hPtSz : pi < PartitionTree.ptreePayloads.size := by show pi < 64; exact hPi
  rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at h
  dsimp only at h
  rw [hC1] at h
  simpa using h

private theorem checkOneLeafSidS3Fixed_memo_sound (hK2 : VoronoiK2OnlineUbSound)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sd : Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    {res : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)} {mA mO : K2Memo} {tolOrd tolCut : Int} {ok : Bool}
    (huN : bun.uNum = 218039432) (huD : bun.uDen = 1000000000)
    (hmA : NKK2MemoSound 218039432 1000000000 mA)
    (h : checkOneLeafSidS3Fixed bun dom sk sd ob res mA tolOrd tolCut = some (ok, mO)) :
    NKK2MemoSound 218039432 1000000000 mO := by
  unfold checkOneLeafSidS3Fixed at h
  by_cases hct : (compileConstraintsS3 dom sk sd ob.constraints).contradiction = true
  · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
  · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h
    cases hEar : (sk.cSS == 1)
    · simp only [hEar, Bool.not_false, ↓reduceIte] at h
      unfold NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 at h
      simp only [hct, hEar, Bool.false_eq_true, Bool.false_and, Bool.not_false,
        Bool.true_and, ↓reduceIte] at h
      by_cases hg2 : ((dom.regime == .all) && ((res.head?.map (·.1.modeId)).getD 4 != 4)) = true
      · simp only [hg2, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ hmA
      · simp only [hg2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
        cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA _ _ with
        | none => rw [hp] at h; cases h
        | some pr =>
          rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
          have hm1 := (evalPoolOnlineS3_sound hK2 huN huD (by rwa [huN, huD]) hp).1
          rw [huN, huD] at hm1
          cases hwi : (compileConstraintsS3 dom sk sd ob.constraints).wordIn with
          | some _ => simp only [hwi, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
          | none =>
            simp only [hwi] at h
            by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps
                (compileConstraintsS3 dom sk sd ob.constraints).exclWords ob.k5ExclWords = true
            · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
            · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hEar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hg1 : (((res.head?.map (·.1.modeId)).getD 4 == 6) && dom.regime != .bh) = true
      · simp only [hg1, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ hmA
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
        cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA _ _ with
        | none => rw [hp] at h; cases h
        | some pr =>
          rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
          have hm1 := (evalPoolOnlineS3_sound hK2 huN huD (by rwa [huN, huD]) hp).1
          rw [huN, huD] at hm1
          cases hwi : (compileConstraintsS3 dom sk sd ob.constraints).wordIn with
          | some _ =>
            simp only [hwi, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            exact h.2 ▸ hmA
          | none =>
            simp only [hwi] at h
            by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps
                (compileConstraintsS3 dom sk sd ob.constraints).exclWords ob.k5ExclWords = true
            · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
            · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h

private theorem checkK3Schema3BundleFixedWithMemo_memo_sound (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int} {sb : K2Map (Array Int) SkelS3}
    {m0 m1 : K2Memo} {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 m0)
    (hChk : checkK3Schema3BundleFixedWithMemo dpData ptreeData sb m0 = some (pi, nChk, m1)) :
    NKK2MemoSound 218039432 1000000000 m1 := by
  unfold checkK3Schema3BundleFixedWithMemo at hChk
  simp only [Bind.bind, Option.bind] at hChk
  cases hBun : decodeDPBundleS3 dpData with
  | none => rw [hBun] at hChk; cases hChk
  | some bun =>
    rw [hBun] at hChk; dsimp only at hChk
    cases hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
    | none => rw [hPtb] at hChk; cases hChk
    | some ptb =>
      rw [hPtb] at hChk; dsimp only at hChk
      by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
          bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
          bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
          bun.den ≤ 0) = true
      · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
      · simp only [hHdr, Bool.false_eq_true, ↓reduceIte] at hChk
        have hHdrP : bun.uNum = 218039432 ∧ bun.uDen = 1000000000 := by
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
            decide_eq_false_iff_not, not_le] at hHdr
          exact ⟨hHdr.1.1.2, hHdr.1.2⟩
        cases hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree with
        | none => rw [hVal] at hChk; cases hChk
        | some obs =>
          rw [hVal] at hChk; dsimp only at hChk
          cases hBt : forIn (m := Option) bun.baseTables
              (#[] : Array (Array V301 × Array E301 × Array V301)) _ with
          | none => rw [hBt] at hChk; cases hChk
          | some btUniv =>
            rw [hBt] at hChk; dsimp only at hChk
            cases hObs : forIn (m := Option) obs (m0, 0) _ with
            | none => rw [hObs] at hChk; cases hChk
            | some finP =>
              rw [hObs] at hChk; dsimp only at hChk
              by_cases hNc : (finP.2 != bun.leaves.size) = true
              · simp only [hNc, ↓reduceIte] at hChk; cases hChk
              · simp only [hNc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hChk
                have hFinM : finP.1 = m1 := hChk.2.2
                rw [← hFinM]
                have hSidM : ∀ (x : NativeKernel.VoronoiK3.LeafObligation) (res) (L : List Nat) (ma mb : K2Memo),
                    NKK2MemoSound 218039432 1000000000 ma →
                    forIn (m := Option) L ma (fun sid' m => do
                      let sk' ← sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                        Int.ofNat ptb.dom.cSS, Int.ofNat sid']
                      let (ok, m') ← checkOneLeafSidS3Fixed bun ptb.dom sk' sid' x res m
                        (NativeKernel.VoronoiK2.S / 50000) (NativeKernel.VoronoiK2.S / 50000)
                      if !ok then none else pure (ForInStep.yield m')) = some mb →
                    NKK2MemoSound 218039432 1000000000 mb := by
                  intro x res L; induction L with
                  | nil =>
                    intro ma mb hma hF
                    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF
                    exact hF ▸ hma
                  | cons sd _ ihS =>
                    intro ma mb hma hF; simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
                    cases hsk : sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                        Int.ofNat ptb.dom.cSS, Int.ofNat sd] with
                    | none => rw [hsk] at hF; cases hF
                    | some sk' =>
                      rw [hsk] at hF; dsimp only at hF
                      cases hc : checkOneLeafSidS3Fixed bun ptb.dom sk' sd x res ma
                          (NativeKernel.VoronoiK2.S / 50000) (NativeKernel.VoronoiK2.S / 50000) with
                      | none => rw [hc] at hF; cases hF
                      | some pr =>
                        rcases pr with ⟨ok, m'⟩; rw [hc] at hF; cases ok
                        · simp at hF
                        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
                          exact ihS m' mb (checkOneLeafSidS3Fixed_memo_sound hK2 hHdrP.1 hHdrP.2 hma hc) hF
                have hObsM : ∀ (L : List NativeKernel.VoronoiK3.LeafObligation) (s0 s1 : K2Memo × Nat)
                    (f : NativeKernel.VoronoiK3.LeafObligation → K2Memo × Nat →
                      Option (ForInStep (K2Memo × Nat))),
                    (∀ x s fs, NKK2MemoSound 218039432 1000000000 s.1 → f x s = some fs →
                      ∃ s', fs = ForInStep.yield s' ∧ NKK2MemoSound 218039432 1000000000 s'.1) →
                    NKK2MemoSound 218039432 1000000000 s0.1 →
                    forIn L s0 f = some s1 →
                    NKK2MemoSound 218039432 1000000000 s1.1 := by
                  intro L; induction L with
                  | nil =>
                    intro s0 s1 _ _ hm hF
                    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF
                    exact hF ▸ hm
                  | cons x xs ih =>
                    intro s0 s1 f hSt hm hF
                    simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
                    cases hfx : f x s0 with
                    | none => rw [hfx] at hF; cases hF
                    | some fs =>
                      obtain ⟨s', rfl, hm'⟩ := hSt x s0 fs hm hfx
                      rw [hfx] at hF; dsimp only at hF
                      exact ih s' s1 f hSt hm' hF
                exact hObsM obs (m0, 0) finP _ (fun x s fs hm hs => by
                  cases hk : x.kind with
                  | empty | cand | k5 =>
                    simp only [hk, Option.pure_def, Option.some.injEq] at hs; subst hs
                    exact ⟨s, rfl, hm⟩
                  | active lid =>
                    simp only [hk] at hs
                    cases hlf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                        m.insert #[Int.ofNat lf'.leafId] lf')
                        (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] with
                    | none =>
                      simp only [hlf, Option.pure_def, Option.some.injEq] at hs; subst hs
                      exact ⟨s, rfl, hm⟩
                    | some lf =>
                      simp only [hlf] at hs
                      by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
                      · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                        cases hR : forIn (m := Option) lf.refs [] _ with
                        | none => rw [hR] at hs; cases hs
                        | some res =>
                          rw [hR] at hs; dsimp only at hs
                          cases hSid : forIn (m := Option) x.sids s.1 _ with
                          | none => rw [hSid] at hs; cases hs
                          | some mNext =>
                            rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                            exact ⟨(mNext, s.2 + 1), rfl, hSidM x res x.sids s.1 mNext hm hSid⟩) hm0 hObs

theorem eng3_fixed_extract (hDPFixed : K3Engine3DPFixedHyp) (hK2 : VoronoiK2OnlineUbSound)
    {sd : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {pls : Array Payload} {li pi : Nat}
    (hMem : (pls, li, pi) ∈ eng3Pairs) :
    ∃ (dp pt : Array Int) (mIn mOut : K2Memo) (piBun nChk : Nat),
      pls[li]?.bind (·.decode) = some dp ∧
      PartitionTree.ptreePayloads[pi]?.bind (·.decode) = some pt ∧
      NKK2MemoSound 218039432 1000000000 mIn ∧
      checkK3Schema3BundleFixedWithMemo dp pt sb mIn = some (piBun, nChk, mOut) := by
  have hGo := hDPFixed sd hSd
  unfold checkDPEng3FixedBundles at hGo
  rw [hSb] at hGo; dsimp only at hGo
  have hWalk : ∀ (xs : List (Array Payload × Nat × Nat)) (m : K2Memo),
      NKK2MemoSound 218039432 1000000000 m →
      checkDPEng3FixedBundles.go sb xs m = true →
      (pls, li, pi) ∈ xs →
      ∃ (dp pt : Array Int) (mIn mOut : K2Memo) (piBun nChk : Nat),
        pls[li]?.bind (·.decode) = some dp ∧
        PartitionTree.ptreePayloads[pi]?.bind (·.decode) = some pt ∧
        NKK2MemoSound 218039432 1000000000 mIn ∧
        checkK3Schema3BundleFixedWithMemo dp pt sb mIn = some (piBun, nChk, mOut) := by
    intro xs; induction xs with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨pls', li', pi'⟩
      intro m hm hG hM
      rw [checkDPEng3FixedBundles.go] at hG
      cases hDp : pls'[li']?.bind (·.decode) with
      | none => rw [hDp] at hG; cases hG
      | some dp' =>
        rw [hDp] at hG
        cases hPt : PartitionTree.ptreePayloads[pi']?.bind (·.decode) with
        | none => rw [hPt] at hG; cases hG
        | some pt' =>
          rw [hPt] at hG; dsimp only at hG
          cases hChk : checkK3Schema3BundleFixedWithMemo dp' pt' sb m with
          | none => rw [hChk] at hG; cases hG
          | some triple =>
            rcases triple with ⟨piBun, nChk, m'⟩; rw [hChk] at hG; dsimp only at hG
            rcases List.mem_cons.mp hM with hEq | hRest
            · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨dp', pt', m, m', piBun, nChk, hDp, hPt, hm, hChk⟩
            · exact ih m' (checkK3Schema3BundleFixedWithMemo_memo_sound hK2 hm hChk) hG hRest
  exact hWalk eng3Pairs (NativeKernel.VoronoiK2.K2Memo.empty 4096)
    (nkK2Memo_empty_sound 218039432 1000000000 4096 2048) hGo hMem


/-! ## Section 4: `d = 3, f = 0` `isBothLong4444` Exact Same-`ptIdx` Twin Swap -/

/-- Extra structural check for the `15` unique `isBothLong4444` skeletons:
`hShell ∈ {3, 4}` with exactly `4` fours `[p0, p1, p2, p3]`, and `sk.dssDeep == 1` agrees
with either `in02` or `!in02` everywhere. -/
def checkBothLong4444Struct : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    ([20, 26, 33, 48, 54] : List Nat).all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        let K := b.dom.K
        b.dom.sids.all fun sid =>
          match sb.find? #[Int.ofNat K, 3, 0, Int.ofNat sid] with
          | none => false
          | some sk =>
            if !(sk.dddEdgeNbrs.size == 0 && isBothLong4444 sk) then true
            else
              let hS := sk.hShell.toList
              hS.all (fun x => x == 3 || x == 4) &&
              match (List.range K).filter (fun i => hS.getD i 0 == 4) with
              | [p0, p1, p2, p3] =>
                (List.range K).all (fun i =>
                  (sk.dssDeep.getD i 0 == 1) ==
                    !((p0 ≤ i && i < p1) || (p2 ≤ i && i < p3)))
              | _ => false

theorem bothLong4444_struct_ok : checkBothLong4444Struct = true := by
  native_decide

/-- Check `physPart00` `d = 4` & `d = 3` triangulations match `SkelBank00` `hShell` exactly
at `(tri.B, tri.word.length, tri.sid)` (independent of bundle index `j`). -/
def checkPhysPart00TriHShell : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    (List.range 7).all fun j =>
      match PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
      | some cert =>
        cert.words.toList.all fun tri =>
          let K := tri.word.length
          let d := 30 - tri.B - K
          match sb.find? #[Int.ofNat K, Int.ofNat d, 0, Int.ofNat tri.sid] with
          | none => false
          | some sk =>
            DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces tri.B K (triFacesOfPhys tri) ==
              sk.hShell.toList
      | none => false

theorem physPart00_tri_hShell_ok : checkPhysPart00TriHShell = true := by
  native_decide

/-- Check all `21` `cand11` (`ptreeCandB16Idxs`) `.cand` obligations have unique positive `.wordInSet`. -/
theorem cand11_pos_uniq_ok :
    DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.checkBundleKindPosUniq ptreeCandB16Idxs .cand = true := by
  native_decide

/-- Check all `10` skeletons in `pt = 58` (`cSS = 1, K = 10, d = 4`) have a unique `2` in `hShell`. -/
def checkPt58UniqueTwo : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3,
        PartitionTree.ptreePayloads[58]?.bind decodePartitionTreeBundleFromPayload with
  | some sb, some b =>
    b.dom.sids.all fun sid =>
      match sb.find? #[10, 4, 1, Int.ofNat sid] with
      | none => false
      | some sk => ((List.range 10).filter (fun i => sk.hShell.toList.getD i 0 == 2)).length == 1
  | _, _ => false

theorem pt58_unique_two_ok : checkPt58UniqueTwo = true := by
  native_decide

/-- Check every non-`PhysPart00` active leaf in all `7` Engine-3 (`cSS = 1`) bundles is present
in `bun.leaves` of `eng3Pairs`. -/
def checkEng3ActiveOwners : Bool :=
  eng3Pairs.all fun (pls, li, pi) =>
    match pls[li]?.bind (fun p => p.decode >>= decodeDPBundleS3),
          PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | some bun, some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        let leafMap := bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf =>
          m.insert #[Int.ofNat lf.leafId] lf) (K2Map.empty (max 32 (bun.leaves.size * 2)))
        obs.all fun ob =>
          match ob.kind with
          | .active lid =>
            physPart00OwnerPairs.contains (pi, lid) ||
            (leafMap.find? #[Int.ofNat lid]).isSome
          | _ => true
    | _, _ => false

theorem eng3_active_owners_ok : checkEng3ActiveOwners = true := by
  native_decide

/-- Helper: in any clean `d = 3, f = 0` cover whose `hShell` has exactly `4` fours at
`[p0, p1, p2, p3]` and all remaining entries `3`, every `dssFace` on `in02` vs `!in02`
satisfies a clean dichotomy: EITHER every `dssFace` on `!in02` touches a `deepDegree = 2`
vertex, OR every `dssFace` on `in02` touches a `deepDegree = 2` vertex. -/
private theorem d3_f0_arc_mid_dichotomy
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPure : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3) (hF0 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS : List Nat} (hHLen : hS.length = K)
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (h34 : ∀ i < K, hS.getD i 0 = 3 ∨ hS.getD i 0 = 4)
    {p0 p1 p2 p3 : Nat}
    (hFilt : (List.range K).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3]) :
    let hKP : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    let in02 (i : Nat) : Bool := (p0 ≤ i && i < p1) || (p2 ≤ i && i < p3)
    (∀ i : Fin K, in02 i.val = false →
      ∀ (f : D.Face) (z : Fin D.m), f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D → z ∈ DeepSites D →
        cRing D hT ha0 hK sh i ∈ f.val →
        cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ ∈ f.val →
        z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D z = 2) ∨
    (∀ i : Fin K, in02 i.val = true →
      ∀ (f : D.Face) (z : Fin D.m), f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D → z ∈ DeepSites D →
        cRing D hT ha0 hK sh i ∈ f.val →
        cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ ∈ f.val →
        z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D z = 2) := by
  intro hKP in02
  have hFiltMem (i : Nat) : (i < K ∧ hS.getD i 0 = 4) ↔ (i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3) := by
    constructor
    · rintro ⟨hi, h4⟩
      have hm : i ∈ [p0, p1, p2, p3] := hFilt ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4⟩
      simpa using hm
    · intro hm
      have hm' : i ∈ (List.range K).filter (fun j => hS.getD j 0 == 4) := by rw [hFilt]; simpa using hm
      obtain ⟨hr, hb⟩ := List.mem_filter.mp hm'
      exact ⟨List.mem_range.mp hr, beq_iff_eq.mp hb⟩
  have hOrd : p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < K := by
    have hPair : ((List.range K).filter fun i => hS.getD i 0 == 4).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_range)
    rw [hFilt] at hPair
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hPair
    have hp3 : p3 < K := ((hFiltMem p3).mpr (Or.inr (Or.inr (Or.inr rfl)))).1
    exact ⟨hPair.1.1, hPair.2.1.1, hPair.2.2.1, hp3⟩
  have ⟨hP01, hP12, hP23, hP3K⟩ := hOrd
  obtain ⟨C, hCLen, st, s0, _, hNext, _, hCShell, hVRL, hShRing, hIntDeg, _, _, _⟩ :=
    DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deepRing_clean_props D hT ha0 hm30 hPure hClean hK
  let idx (t : Nat) : Fin C.length := ⟨(s0 + sh + t) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hIdxRot (t : Nat) : finRotate C.length (idx t) = idx (t + 1) := by
    apply Fin.ext; rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change ((s0 + sh + t) % C.length + 1) % C.length = (s0 + sh + (t + 1)) % C.length
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hCIdx (t : Nat) :
      C.vertex (idx t) = cRing D hT ha0 hK sh ⟨t % K, Nat.mod_lt _ hKP⟩ := by
    have h1 := hShRing ⟨(sh + t % K) % K, Nat.mod_lt _ hKP⟩
    have hEqC : (⟨(s0 + (sh + t % K) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx t := by
      apply Fin.ext; dsimp [idx]
      rw [hCLen, Nat.add_mod_mod, show s0 + (sh + t % K) = (s0 + sh) + t % K by omega,
          Nat.add_mod_mod]
    rw [hEqC] at h1
    rw [← h1]; unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
    simp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, Bool.false_eq_true, ↓reduceIte]
  have hDdsLen (i : Nat) (hi : i < K) : (st (idx i)).ddsF.length = hS.getD i 0 - 3 := by
    have hI := hIntDeg (idx i)
    have hV : C.vertex (idx i) = cRing D hT ha0 hK sh ⟨i, hi⟩ := by
      rw [hCIdx i]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hi)
    have hI' : interiorNeighborCount D (cRing D hT ha0 hK sh ⟨i, hi⟩) = 3 + (st (idx i)).ddsF.length :=
      (congrArg (interiorNeighborCount D) hV.symm).trans hI
    have hG := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK sh false hi
    have hHS : hS.getD i 0 = interiorNeighborCount D (cRing D hT ha0 hK sh ⟨i, hi⟩) := by
      rw [← hHSEq]
      have hSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have h1 : (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 =
          (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 := by
        simp [List.getD, Array.getD, hSz, hi]
      rw [h1]; exact hG
    omega
  have hStepEq (i : Nat) (hi : i < K) (hne : i ≠ p0 ∧ i ≠ p1 ∧ i ≠ p2 ∧ i ≠ p3) :
      (st (idx i)).vL = (st (idx i)).vR := by
    have hH3 : hS.getD i 0 = 3 := by
      rcases h34 i hi with h3 | h4
      · exact h3
      · exfalso; rcases (hFiltMem i).mp ⟨hi, h4⟩ with rfl | rfl | rfl | rfl <;> simp_all
    have hL0 : (st (idx i)).ddsF.length = 0 := by rw [hDdsLen i hi, hH3]
    have hVL1 : (st (idx i)).ddsV.length = 1 := by rw [(st (idx i)).hLen, hL0]
    cases hv : (st (idx i)).ddsV with
    | nil => simp [hv] at hVL1
    | cons a tl =>
      cases tl with
      | cons _ _ => simp [hv] at hVL1
      | nil =>
        have h1 := (st (idx i)).ddsV_head
        have h2 := (st (idx i)).ddsV_last
        rw [hv] at h1 h2; simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact h1.symm.trans h2
  have hStepAdj (p : Nat) (hp : p = p0 ∨ p = p1 ∨ p = p2 ∨ p = p3) :
      (st (idx p)).vL ≠ (st (idx p)).vR ∧ VoronoiAdjacent D.center (st (idx p)).vL (st (idx p)).vR := by
    have hPM := (hFiltMem p).mpr hp
    have hL1 : (st (idx p)).ddsF.length = 1 := by rw [hDdsLen p hPM.1, hPM.2]
    have hVL2 : (st (idx p)).ddsV.length = 2 := by rw [(st (idx p)).hLen, hL1]
    cases hv : (st (idx p)).ddsV with
    | nil => simp [hv] at hVL2
    | cons a tl =>
      cases tl with
      | nil => simp [hv] at hVL2
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [hv] at hVL2
        | nil =>
          have h1 := (st (idx p)).ddsV_head
          have h2 := (st (idx p)).ddsV_last
          rw [hv] at h1 h2
          simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.some.injEq] at h1 h2
          have hf0 := (st (idx p)).ddsF_verts 0 (by omega)
          have hA : (st (idx p)).vL ∈ ((st (idx p)).ddsF[0]'(by omega)).val := by
            rw [hf0]; simp [hv, h1]
          have hB : (st (idx p)).vR ∈ ((st (idx p)).ddsF[0]'(by omega)).val := by
            rw [hf0]; simp [hv, h2]
          have hNe : (st (idx p)).vL ≠ (st (idx p)).vR := by
            intro heq
            have hCard : ((st (idx p)).ddsF[0]'(by omega)).val.card = 3 :=
              ((st (idx p)).ddsF[0]'(by omega)).card
            have hSub : ((st (idx p)).ddsF[0]'(by omega)).val.card ≤ 2 := by
              have hEq2 : ({C.vertex (idx p), (st (idx p)).ddsV[0]'(by omega),
                  (st (idx p)).ddsV[1]'(by omega)} : Finset (Fin D.m)) =
                {C.vertex (idx p), (st (idx p)).vL} := by
                simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ, h1, h2, heq]
                ext x; simp
              rw [hf0, hEq2]
              exact (Finset.card_insert_le _ _).trans (by simp)
            omega
          exact ⟨hNe, adjacent_of_face D ((st (idx p)).ddsF[0]'(by omega)) hNe hA hB⟩
  let vAt (t : Nat) : Fin D.m := (st (idx t)).vR
  have hConst (a b : Nat) (hab : a ≤ b) (hbK : b < K)
      (hNo : ∀ j, a < j → j ≤ b → j ≠ p0 ∧ j ≠ p1 ∧ j ≠ p2 ∧ j ≠ p3) :
      vAt b = vAt a := by
    induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ m ih =>
      by_cases hE : a = m + 1
      · subst hE; rfl
      · have h1 := (hStepEq (m + 1) hbK (hNo (m + 1) (by omega) le_rfl)).symm
        have h2 := hVRL (idx m); rw [hIdxRot m] at h2
        exact h1.trans (h2.symm.trans (ih (by omega) (by omega) fun j h1 h2 => hNo j h1 (by omega)))
  set z0 := vAt p0; set z1 := vAt p1; set z2 := vAt p2; set z3 := vAt p3
  have hz0M : z0 ∈ DeepSites D := (st (idx p0)).vR_mem
  have hz1M : z1 ∈ DeepSites D := (st (idx p1)).vR_mem
  have hz2M : z2 ∈ DeepSites D := (st (idx p2)).vR_mem
  have hz3M : z3 ∈ DeepSites D := (st (idx p3)).vR_mem
  have hL1 : (st (idx p1)).vL = z0 := by
    have h1 := hConst p0 (p1 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
    have h2 := hVRL (idx (p1 - 1)); rw [hIdxRot (p1 - 1), show p1 - 1 + 1 = p1 by omega] at h2
    exact h2.symm.trans h1
  have hL2 : (st (idx p2)).vL = z1 := by
    have h1 := hConst p1 (p2 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
    have h2 := hVRL (idx (p2 - 1)); rw [hIdxRot (p2 - 1), show p2 - 1 + 1 = p2 by omega] at h2
    exact h2.symm.trans h1
  have hL3 : (st (idx p3)).vL = z2 := by
    have h1 := hConst p2 (p3 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
    have h2 := hVRL (idx (p3 - 1)); rw [hIdxRot (p3 - 1), show p3 - 1 + 1 = p3 by omega] at h2
    exact h2.symm.trans h1
  have hL0 : (st (idx p0)).vL = z3 := by
    have hKId : idx K = idx 0 := Fin.ext (by
      dsimp [idx]; rw [show s0 + sh + K = (s0 + sh) + C.length by omega, Nat.add_mod_right])
    have h1 := hConst p3 (K - 1) (by omega) (by omega) (fun j h1 _ => by omega)
    have h2 := hVRL (idx (K - 1)); rw [hIdxRot (K - 1), show K - 1 + 1 = K by omega, hKId] at h2
    by_cases hp0z : p0 = 0
    · rw [hp0z]; exact h2.symm.trans h1
    · have h0v : vAt 0 = (st (idx 0)).vL := (hStepEq 0 (by omega) (by omega)).symm
      have h3 := hConst 0 (p0 - 1) (Nat.zero_le _) (by omega) (fun j _ h2' => by omega)
      have h4 := hVRL (idx (p0 - 1)); rw [hIdxRot (p0 - 1), show p0 - 1 + 1 = p0 by omega] at h4
      exact h4.symm.trans (h3.trans (h0v.trans (h2.symm.trans h1)))
  have ⟨hNe01, hAdj01⟩ := hStepAdj p1 (Or.inr (Or.inl rfl)); rw [hL1] at hNe01 hAdj01
  have ⟨hNe12, hAdj12⟩ := hStepAdj p2 (Or.inr (Or.inr (Or.inl rfl))); rw [hL2] at hNe12 hAdj12
  have ⟨hNe23, hAdj23⟩ := hStepAdj p3 (Or.inr (Or.inr (Or.inr rfl))); rw [hL3] at hNe23 hAdj23
  have ⟨hNe30, hAdj30⟩ := hStepAdj p0 (Or.inl rfl); rw [hL0] at hNe30 hAdj30
  have hArcVal (i : Nat) (hi : i < K) :
      vAt i = if p0 ≤ i ∧ i < p1 then z0 else if p1 ≤ i ∧ i < p2 then z1
              else if p2 ≤ i ∧ i < p3 then z2 else z3 := by
    by_cases c0 : p0 ≤ i ∧ i < p1
    · rw [ite_eq_left c0]; exact hConst p0 i c0.1 hi (fun j h1 h2 => by omega)
    · rw [ite_eq_right c0]; by_cases c1 : p1 ≤ i ∧ i < p2
      · rw [ite_eq_left c1]; exact hConst p1 i c1.1 hi (fun j h1 h2 => by omega)
      · rw [ite_eq_right c1]; by_cases c2 : p2 ≤ i ∧ i < p3
        · rw [ite_eq_left c2]; exact hConst p2 i c2.1 hi (fun j h1 h2 => by omega)
        · rw [ite_eq_right c2]
          by_cases c3 : p3 ≤ i
          · exact hConst p3 i c3 hi (fun j h1 _ => by omega)
          · have h3 := hConst p3 (K - 1) (by omega) (by omega) (fun j h1 _ => by omega)
            have hKId : idx K = idx 0 := Fin.ext (by
              dsimp [idx]; rw [show s0 + sh + K = (s0 + sh) + C.length by omega, Nat.add_mod_right])
            have h2 := hVRL (idx (K - 1)); rw [hIdxRot (K - 1), show K - 1 + 1 = K by omega, hKId] at h2
            have h0v : vAt 0 = z3 :=
              (hStepEq 0 (by omega) (by omega)).symm.trans (h2.symm.trans h3)
            exact (hConst 0 i (Nat.zero_le _) hi (fun j _ h2' => by omega)).trans h0v
  have hFaceZ (i : Fin K) (f : D.Face) (z : Fin D.m)
      (hf : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D) (hz : z ∈ DeepSites D)
      (h1 : cRing D hT ha0 hK sh i ∈ f.val)
      (h2 : cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ ∈ f.val)
      (h3 : z ∈ f.val) : z = vAt i.val := by
    have hCi : C.vertex (idx i.val) = cRing D hT ha0 hK sh i := by
      rw [hCIdx i.val]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hCn : C.vertex (finRotate C.length (idx i.val)) =
        cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ := by
      rw [hIdxRot, hCIdx]
    have hS1 := (hNext (idx i.val)).symm.trans hCn
    have hFO := (st (idx i.val)).fOut_val
    have hFNe : f = (st (idx i.val)).fOut := by
      have hSub : ({cRing D hT ha0 hK sh i,
          cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩} : Finset (Fin D.m)) ⊆ f.val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hNe : cRing D hT ha0 hK sh i ≠ cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ := fun heq => by
        have hv := congrArg Fin.val (cRing_inj D hT ha0 hK sh heq); dsimp only at hv
        by_cases c : i.val + 1 < K
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [show i.val + 1 = K by omega, Nat.mod_self] at hv
          have := hP01; have := hP12; have := hP23; have := hP3K; omega
      let hEd := edgeOfAdjacent (adjacent_of_face D f hNe h1 h2)
      by_contra hFNe'
      have hSSOD : ∃ fS ∈ ssoFaces (cPatch D hT ha0),
          cRing D hT ha0 hK sh i ∈ fS.val ∧
          cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ ∈ fS.val := by
        have hD := sso_dir_eq D hT ha0 hK sh i
        have hP := posTri_of_dir D hD
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          by rw [hP.2.2.2.2.2.2.2.2.2]; simp, by rw [hP.2.2.2.2.2.2.2.2.2]; simp⟩
      obtain ⟨fS, hFS, hS1', hS2'⟩ := hSSOD
      have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
      have hFC : f ∈ centralFaces D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun v hv => by
          have hFe : f.val = {cRing D hT ha0 hK sh i,
              cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩, z} := by
            have hCard : f.val.card = 3 := f.card
            have hSub3 : {cRing D hT ha0 hK sh i,
                cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩, z} ⊆ f.val := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hD1 : cRing D hT ha0 hK sh i ≠ z := fun h =>
              Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh i) hz
            have hD2 : cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩ ≠ z := fun h =>
              Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh _) hz
            exact (Finset.eq_of_subset_of_card_le hSub3 (by
              rw [Finset.card_insert_of_notMem (by simp [hNe, hD1]),
                  Finset.card_insert_of_notMem (by simp [hD2]), Finset.card_singleton]; omega)).symm
          rw [hFe] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact ShellSites_subset_interior D (cRing_shell D hT ha0 hK sh _)
          · exact ShellSites_subset_interior D (cRing_shell D hT ha0 hK sh _)
          · exact DeepSites_subset_interior D hz⟩
      have hOC : (st (idx i.val)).fOut ∈ centralFaces D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
          rw [hFO] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact DeepSites_subset_interior D (st (idx i.val)).vR_mem
          · exact ShellSites_subset_interior D (hCShell _)
          · exact ShellSites_subset_interior D (by rw [← hNext]; exact hCShell _)⟩
      have hfNeS : f ≠ fS := fun h => Finset.disjoint_left.mp hPart.1 hFC (h ▸ hFS)
      have hoNeS : (st (idx i.val)).fOut ≠ fS := fun h => Finset.disjoint_left.mp hPart.1 hOC (h ▸ hFS)
      have hCardLe2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two
        D.normalizedCover hEd
      have hSub3 : ({f, (st (idx i.val)).fOut, fS} : Finset D.Face) ⊆
          Finset.univ.filter (fun g => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g hEd) := by
        intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
        have hEdV : hEd.val = {cRing D hT ha0 hK sh i,
            cRing D hT ha0 hK sh ⟨(i.val + 1) % K, Nat.mod_lt _ hKP⟩} := by
          simp [hEd, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent]
        rcases hg with hg | hg | hg <;> (rw [hg]; change hEd.val ⊆ _; rw [hEdV])
        · exact Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)
        · exact Finset.insert_subset (by rw [hFO]; simp [hCi]) (Finset.singleton_subset_iff.mpr (by rw [hFO]; simp [hS1]))
        · exact Finset.insert_subset hS1' (Finset.singleton_subset_iff.mpr hS2')
      have hC3 : ({f, (st (idx i.val)).fOut, fS} : Finset D.Face).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hFNe', hfNeS]),
            Finset.card_insert_of_notMem (by simp [hoNeS]), Finset.card_singleton]
      have hCLe : 3 ≤ (Finset.univ.filter (fun g => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g hEd)).card :=
        hC3 ▸ Finset.card_le_card hSub3
      exact absurd hCLe (by omega)
    rw [hFNe, hFO] at h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with rfl | h | h
    · rfl
    · exact absurd hz (Finset.disjoint_left.mp (disjoint_shell_deep D) (h.symm ▸ hCShell (idx i.val)))
    · exact absurd hz (Finset.disjoint_left.mp (disjoint_shell_deep D) (((hNext (idx i.val)).trans h.symm) ▸ hCShell (finRotate C.length (idx i.val))))
  have hSub4 : ({z0, z1, z2, z3} : Finset (Fin D.m)) ⊆ DeepSites D := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hDeg2OfEq {a b c : Fin D.m} (haD : a ∈ DeepSites D) (hB : b ∈ DeepSites D) (hC : c ∈ DeepSites D)
      (hBC : b ≠ c) (hAB : VoronoiAdjacent D.center a b) (hAC : VoronoiAdjacent D.center a c) :
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D a = 2 := by
    have hGe : 2 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D a := by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree
      have hSub2 : ({b, c} : Finset (Fin D.m)) ⊆ neighbors D.center a ∩ DeepSites D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hAB, hB⟩
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hAC, hC⟩
      simpa [Finset.card_pair hBC] using Finset.card_le_card hSub2
    have hLe : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D a ≤ 2 := by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree
      have hSub' : neighbors D.center a ∩ DeepSites D ⊆ (DeepSites D).erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨(mem_neighbors.mp (Finset.mem_inter.mp hx).1).1.symm, (Finset.mem_inter.mp hx).2⟩
      have hc := Finset.card_le_card hSub'
      rw [Finset.card_erase_of_mem haD, show (DeepSites D).card = 3 from by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3]] at hc
      omega
    omega
  have hFOutImg : Finset.univ.image (fun t : Fin K => (st (idx t.val)).fOut) =
      DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D := by
    have hSub : Finset.univ.image (fun t : Fin K => (st (idx t.val)).fOut) ⊆
        DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D := by
      intro f hf; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf; exact (st (idx t.val)).fOut_dss
    have hInj : Function.Injective (fun t : Fin K => (st (idx t.val)).fOut) := fun a b hab => by
      dsimp only at hab
      have hVa := (st (idx a.val)).fOut_val
      have hVb := (st (idx b.val)).fOut_val
      have hEqS : ({C.vertex (idx a.val), C.vertex (finRotate C.length (idx a.val))} : Finset (Fin D.m)) =
          {C.vertex (idx b.val), C.vertex (finRotate C.length (idx b.val))} := by
        ext x; constructor <;> intro hx
        · have hxF : x ∈ (st (idx b.val)).fOut.val := by
            rw [← hab, hVa, ← hNext]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> simp
          rw [hVb, ← hNext] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
          rcases hxF with hVR | h1 | h2
          · exfalso; have hSx : x ∈ ShellSites D := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact hCShell _
            exact Finset.disjoint_left.mp (disjoint_shell_deep D) hSx (hVR ▸ (st (idx b.val)).vR_mem)
          · exact Or.inl h1
          · exact Or.inr h2
        · have hxF : x ∈ (st (idx a.val)).fOut.val := by
            rw [hab, hVb, ← hNext]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> simp
          rw [hVa, ← hNext] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
          rcases hxF with hVR | h1 | h2
          · exfalso; have hSx : x ∈ ShellSites D := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact hCShell _
            exact Finset.disjoint_left.mp (disjoint_shell_deep D) hSx (hVR ▸ (st (idx a.val)).vR_mem)
          · exact Or.inl h1
          · exact Or.inr h2
      have hModEq (x y : Nat) (hx : x < K) (hy : y < K) (h : (s0 + sh + x) % K = (s0 + sh + y) % K) : x = y := by
        set c := (s0 + sh) % K
        have hc := Nat.mod_lt (s0 + sh) hKP
        have h1 : (s0 + sh + x) % K = (c + x) % K := by rw [Nat.add_mod (s0 + sh) x K, Nat.add_mod c x K, Nat.mod_mod]
        have h2 : (s0 + sh + y) % K = (c + y) % K := by rw [Nat.add_mod (s0 + sh) y K, Nat.add_mod c y K, Nat.mod_mod]
        rw [h1, h2] at h
        by_cases cx : c + x < K <;> by_cases cy : c + y < K
        · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_of_lt cy] at h; omega
        · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt cy] at h; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      have hShiftMod (z : Nat) : (s0 + sh + (z + 1)) % K = (s0 + sh + (z + 1) % K) % K := by
        rw [Nat.add_mod (s0 + sh) (z + 1) K, Nat.add_mod (s0 + sh) ((z + 1) % K) K, Nat.mod_mod]
      have hMemB : C.vertex (idx a.val) ∈ ({C.vertex (idx b.val), C.vertex (finRotate C.length (idx b.val))} : Finset (Fin D.m)) := by
        rw [← hEqS]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemB
      rcases hMemB with h1 | h2
      · have hv := congrArg Fin.val (C.vertex_injective h1); dsimp [idx] at hv; rw [hCLen] at hv
        exact Fin.ext (hModEq a.val b.val a.isLt b.isLt hv)
      · exfalso
        have hi := C.vertex_injective h2
        have hMemB2 : C.vertex (finRotate C.length (idx a.val)) ∈
            ({C.vertex (idx b.val), C.vertex (finRotate C.length (idx b.val))} : Finset (Fin D.m)) := by
          rw [← hEqS]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hMemB2
        have hK4 : 4 ≤ K := by omega
        rcases hMemB2 with h3 | h4
        · have hi2 := C.vertex_injective h3
          rw [hIdxRot] at hi2; rw [hIdxRot] at hi
          have hv1 := congrArg Fin.val hi; have hv2 := congrArg Fin.val hi2
          dsimp [idx] at hv1 hv2; rw [hCLen] at hv1 hv2
          have h1' : a.val = (b.val + 1) % K := by
            rw [hShiftMod b.val] at hv1
            exact hModEq a.val ((b.val + 1) % K) a.isLt (Nat.mod_lt _ hKP) hv1
          have h2' : (a.val + 1) % K = b.val := by
            rw [hShiftMod a.val] at hv2
            exact hModEq ((a.val + 1) % K) b.val (Nat.mod_lt _ hKP) b.isLt hv2
          have haL := a.isLt; have hbL := b.isLt
          by_cases ca : a.val + 1 < K <;> by_cases cb : b.val + 1 < K
          · rw [Nat.mod_eq_of_lt ca] at h2'; rw [Nat.mod_eq_of_lt cb] at h1'; omega
          · rw [Nat.mod_eq_of_lt ca] at h2'; rw [show b.val + 1 = K by omega, Nat.mod_self] at h1'; omega
          · rw [show a.val + 1 = K by omega, Nat.mod_self] at h2'; rw [Nat.mod_eq_of_lt cb] at h1'; omega
          · rw [show a.val + 1 = K by omega, Nat.mod_self] at h2'; rw [show b.val + 1 = K by omega, Nat.mod_self] at h1'; omega
        · have hi2 := C.vertex_injective h4; rw [hIdxRot, hIdxRot] at hi2; rw [hIdxRot] at hi
          have hv1 := congrArg Fin.val hi; have hv2 := congrArg Fin.val hi2
          dsimp [idx] at hv1 hv2; rw [hCLen] at hv1 hv2
          have hEqAB : (a.val + 1) % K = (b.val + 1) % K := by
            rw [hShiftMod a.val, hShiftMod b.val] at hv2
            exact hModEq _ _ (Nat.mod_lt _ hKP) (Nat.mod_lt _ hKP) hv2
          have haEqB : a.val = b.val := by
            have haL := a.isLt; have hbL := b.isLt
            by_cases ca : a.val + 1 < K <;> by_cases cb : b.val + 1 < K
            · rw [Nat.mod_eq_of_lt ca, Nat.mod_eq_of_lt cb] at hEqAB; omega
            · rw [Nat.mod_eq_of_lt ca, show b.val + 1 = K by omega, Nat.mod_self] at hEqAB; omega
            · rw [show a.val + 1 = K by omega, Nat.mod_self, Nat.mod_eq_of_lt cb] at hEqAB; omega
            · omega
          rw [haEqB, hShiftMod b.val] at hv1
          have hSelf := hModEq b.val ((b.val + 1) % K) b.isLt (Nat.mod_lt _ hKP) hv1
          have hbL := b.isLt
          by_cases cb : b.val + 1 < K
          · rw [Nat.mod_eq_of_lt cb] at hSelf; omega
          · rw [show b.val + 1 = K by omega, Nat.mod_self] at hSelf; omega
    have hCent := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0)
    have hPartC := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter.centralFaces_card_partition_o D
    have hEul : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D).card + (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card + 2 = 2 * deepCount D := by
      have h := (DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deepRing_clean_props D hT ha0 hm30 hPure hClean hK)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hE, _⟩ := h; exact hE
    have hSzP := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
    refine Finset.eq_of_subset_of_card_le hSub ?_
    rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
    omega
  have hCovAll : ∀ w ∈ DeepSites D, w = z0 ∨ w = z1 ∨ w = z2 ∨ w = z3 := by
    intro w hw
    by_contra hNot
    push Not at hNot
    have hGe4 : 4 ≤ siteDegree D w :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DeepSites_subset_interior D hw)
    have hDDLe2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D w ≤ 2 := by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree
      have hSub' : neighbors D.center w ∩ DeepSites D ⊆ (DeepSites D).erase w := fun x hx =>
        Finset.mem_erase.mpr ⟨(mem_neighbors.mp (Finset.mem_inter.mp hx).1).1.symm, (Finset.mem_inter.mp hx).2⟩
      have hc := Finset.card_le_card hSub'
      rw [Finset.card_erase_of_mem hw, show (DeepSites D).card = 3 from by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3]] at hc; omega
    have hHasSh : ∃ s ∈ ShellSites D, VoronoiAdjacent D.center w s := by
      by_contra hNoSh; push Not at hNoSh
      have hSub : neighbors D.center w ⊆ neighbors D.center w ∩ DeepSites D := fun x hx => by
        refine Finset.mem_inter.mpr ⟨hx, ?_⟩
        rcases site_trichotomy D x with hb | hs | hd
        · exfalso
          obtain ⟨b, hbEq⟩ := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D x).mp hb
          have hInt := DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hw (mem_neighbors.mp hx)
          exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp hInt) (hbEq ▸ D.boundary.owner_boundary b)
        · exact absurd (mem_neighbors.mp hx) (hNoSh x hs)
        · exact hd
      have := Finset.card_le_card hSub
      change siteDegree D w ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D w at this
      omega
    obtain ⟨s, hs, hWS⟩ := hHasSh
    obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hWS)
    have htc := (touch_iff f (edgeOfAdjacent hWS)).mpr ⟨hf1, hf2⟩
    have hwF : w ∈ f.val := htc (by simp [edgeOfAdjacent])
    have hsF : s ∈ f.val := htc (by simp [edgeOfAdjacent])
    have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
    have hfC : f ∈ centralFaces D := by
      have hM : f ∈ centralFaces D ∪ ssoFaces (cPatch D hT ha0) ∪ sooFacesClean D := by
        rw [hPart.2.2.2]; exact Finset.mem_univ f
      rcases Finset.mem_union.mp hM with h12 | h3
      · rcases Finset.mem_union.mp h12 with hC | hSSO
        · exact hC
        · exfalso
          obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hSSO
          have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
          let j : Fin K := ⟨(idxP.val + K - sh % K) % K, Nat.mod_lt _ hKP⟩
          have hD := sso_dir_eq D hT ha0 hK sh j
          have hIdxEq : (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j).val = idxP.val := by
            dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, j]
            have hSh := Nat.mod_lt sh hKP; have hI := idxP.isLt
            rw [Nat.add_mod_mod]
            rw [show sh + (idxP.val + K - sh % K) = idxP.val + (sh / K + 1) * K by
              have hdm := Nat.div_add_mod sh K
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (sh / K) K]; omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hCastEq : (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j).cast
              (by exact (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK |>.symm) = idxP :=
            Fin.ext hIdxEq
          have hV := (posTri_of_dir D hD).2.2.2.2.2.2.2.2.2
          have hIdxEq' : Fin.cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j) = idxP := hCastEq
          rw [show (cPatch D hT ha0).outsideFace idxP =
              (cPatch D hT ha0).outsideFace (Fin.cast _ (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx hKP sh false j)) by
            congr 1; exact hCastEq.symm] at hwF
          rw [hV] at hwF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
          rcases hwF with h | h | h
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh _) hw
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ cRing_shell D hT ha0 hK sh _) hw
          · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hw
      · exfalso
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
        rw [boundaryEdgeFace_val D k] at hwF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
        rcases hwF with h | h | h
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hw
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hw
        · have hAp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_mem_boundary_or_shell D k
          exact hAp.elim
            (fun hb => Finset.disjoint_left.mp (disjoint_boundary_deep D) hb (h ▸ hw))
            (fun hs' => Finset.disjoint_left.mp (disjoint_shell_deep D) hs' (h ▸ hw))
    have hDCard12 : (f.val ∩ DeepSites D).card = 1 ∨ (f.val ∩ DeepSites D).card = 2 := by
      have hSubC : f.val ∩ DeepSites D ⊆ f.val := Finset.inter_subset_left
      have hFC : f.val.card = 3 := f.card
      have hGe1 : 1 ≤ (f.val ∩ DeepSites D).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwF, hw⟩⟩
      have hLt3 : (f.val ∩ DeepSites D).card < 3 := by
        have hSN : s ∉ f.val ∩ DeepSites D := fun h =>
          Finset.disjoint_left.mp (disjoint_shell_deep D) hs (Finset.mem_inter.mp h).2
        have hLt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSubC, fun heq => hSN (heq.symm ▸ (show s ∈ f.val from hsF))⟩)
        omega
      omega
    obtain ⟨t, ht⟩ : ∃ t : Fin K, cRing D hT ha0 hK sh t = s := by
      have hImg : Finset.univ.image (cRing D hT ha0 hK sh) = ShellSites D := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact cRing_shell D hT ha0 hK sh t) ?_
        rw [Finset.card_image_of_injective _ (cRing_inj D hT ha0 hK sh), Finset.card_fin,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card, hK]
      rw [← hImg] at hs; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs; exact ⟨t, rfl⟩
    rcases hDCard12 with h1 | h2
    · have hDss : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ f, h1⟩
      rw [← hFOutImg] at hDss
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hDss
      rw [(st (idx i.val)).fOut_val] at hwF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
      rcases hwF with hwEq | h | h
      · have hAv := hArcVal i.val i.isLt
        rw [show (st (idx i.val)).vR = vAt i.val from rfl] at hwEq
        rw [hwEq, hAv] at hNot
        by_cases c0 : p0 ≤ i.val ∧ i.val < p1
        · rw [ite_eq_left c0] at hNot; exact hNot.1 rfl
        · rw [ite_eq_right c0] at hNot
          by_cases c1 : p1 ≤ i.val ∧ i.val < p2
          · rw [ite_eq_left c1] at hNot; exact hNot.2.1 rfl
          · rw [ite_eq_right c1] at hNot
            by_cases c2 : p2 ≤ i.val ∧ i.val < p3
            · rw [ite_eq_left c2] at hNot; exact hNot.2.2.1 rfl
            · rw [ite_eq_right c2] at hNot; exact hNot.2.2.2 rfl
      · exact absurd hw (Finset.disjoint_left.mp (disjoint_shell_deep D) (h.symm ▸ hCShell (idx i.val)))
      · exact absurd hw (Finset.disjoint_left.mp (disjoint_shell_deep D) (((hNext (idx i.val)).trans h.symm) ▸ hCShell (finRotate C.length (idx i.val))))
    · have hDds : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ f, h2⟩
      have hInF : f ∈ (st (idx t.val)).ddsF := by
        refine ((st (idx t.val)).ddsF_iff f).mpr (Finset.mem_inter.mpr ⟨?_, hDds⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rw [hCIdx, show (⟨t.val % K, Nat.mod_lt _ hKP⟩ : Fin K) = t from Fin.ext (Nat.mod_eq_of_lt t.isLt), ht]; exact hsF⟩
      have hT4 : t.val = p0 ∨ t.val = p1 ∨ t.val = p2 ∨ t.val = p3 := by
        have hPos : 0 < (st (idx t.val)).ddsF.length := List.length_pos_of_mem hInF
        rw [hDdsLen t.val t.isLt] at hPos
        exact (hFiltMem t.val).mp ⟨t.isLt, by rcases h34 t.val t.isLt with h | h <;> omega⟩
      have hL1' : (st (idx t.val)).ddsF.length = 1 := by
        have hM := (hFiltMem t.val).mpr hT4; rw [hDdsLen t.val hM.1, hM.2]
      obtain ⟨r, hr, hFr⟩ := List.getElem_of_mem hInF
      have hr0 : r = 0 := by omega
      subst hr0
      have hvL2 : (st (idx t.val)).ddsV.length = 2 := by rw [(st (idx t.val)).hLen, hL1']
      have hfV := (st (idx t.val)).ddsF_verts 0 (by omega)
      rw [hFr] at hfV; rw [hfV] at hwF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
      rcases hwF with h | h | h
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hCShell _) hw
      · have hHdLem : ∀ (L : List (Fin D.m)) (x : Fin D.m) (hL : L.length = 2),
            L.head? = some x → L[0]'(by omega) = x := fun L x hL hH => by
          cases L with
          | nil => simp at hL
          | cons a _ => simp at hH ⊢; exact hH
        have hHd := hHdLem _ _ hvL2 (st (idx t.val)).ddsV_head
        rw [hHd] at h
        rcases hT4 with ht' | ht' | ht' | ht' <;> rw [ht'] at h
        · rw [hL0] at h; exact hNot.2.2.2 h
        · rw [hL1] at h; exact hNot.1 h
        · rw [hL2] at h; exact hNot.2.1 h
        · rw [hL3] at h; exact hNot.2.2.1 h
      · have hTlLem : ∀ (L : List (Fin D.m)) (x : Fin D.m) (hL : L.length = 2),
            L.getLast? = some x → L[1]'(by omega) = x := fun L x hL hT => by
          cases L with
          | nil => simp at hL
          | cons a tl => cases tl with
            | nil => simp at hL
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp at hL
              | nil => simp at hT ⊢; exact hT
        have hTl := hTlLem _ _ hvL2 (st (idx t.val)).ddsV_last
        rw [hTl] at h
        rcases hT4 with ht' | ht' | ht' | ht' <;> rw [ht'] at h
        · exact hNot.1 h
        · exact hNot.2.1 h
        · exact hNot.2.2.1 h
        · exact hNot.2.2.2 h
  have hNe01' : z0 ≠ z1 := hNe01
  have hNe12' : z1 ≠ z2 := hNe12
  have hNe23' : z2 ≠ z3 := hNe23
  have hNe30' : z3 ≠ z0 := hNe30
  have hAdj30' : VoronoiAdjacent D.center z3 z0 := hAdj30
  have hDich : (z1 = z3 ∧ z0 ≠ z2) ∨ (z0 = z2 ∧ z1 ≠ z3) := by
    by_cases h13 : z1 = z3
    · by_cases h02 : z0 = z2
      · exfalso
        have hSub2 : DeepSites D ⊆ {z0, z1} := fun w hw => by
          rcases hCovAll w hw with rfl | rfl | rfl | rfl <;> simp [h02, h13]
        have hC := (Finset.card_le_card hSub2).trans (Finset.card_insert_le z0 {z1})
        rw [Finset.card_singleton, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3] at hC; omega
      · exact Or.inl ⟨h13, h02⟩
    · by_cases h02 : z0 = z2
      · exact Or.inr ⟨h02, h13⟩
      · exfalso
        have hCard4 : ({z0, z1, z2, z3} : Finset (Fin D.m)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNe01', h02, hNe30'.symm⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNe12', h13⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hNe23'),
              Finset.card_singleton]
        have hC := Finset.card_le_card hSub4
        rw [hCard4, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3] at hC; omega
  rcases hDich with ⟨h13, h02⟩ | ⟨h02, h13⟩
  · left
    intro i hF f z hf hz h1 h2 h3
    rw [hFaceZ i f z hf hz h1 h2 h3, hArcVal i.val i.isLt]
    have hZ : ¬(p0 ≤ i.val ∧ i.val < p1) ∧ ¬(p2 ≤ i.val ∧ i.val < p3) := by
      simp only [in02, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hF
      exact ⟨fun h => by rcases hF.1 with h' | h' <;> omega, fun h => by rcases hF.2 with h' | h' <;> omega⟩
    rw [ite_eq_right hZ.1, ite_eq_right hZ.2]
    split_ifs
    · exact hDeg2OfEq hz1M hz0M hz2M h02 hAdj01.symm hAdj12
    · exact hDeg2OfEq hz3M hz0M hz2M h02 hAdj30' hAdj23.symm
  · right
    intro i hT' f z hf hz h1 h2 h3
    rw [hFaceZ i f z hf hz h1 h2 h3, hArcVal i.val i.isLt]
    simp only [in02, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT'
    rcases hT' with hA | hC
    · rw [ite_eq_left hA]
      exact hDeg2OfEq hz0M hz1M hz3M h13 hAdj01 hAdj30'.symm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hC]
      exact hDeg2OfEq hz2M hz1M hz3M h13 hAdj12.symm hAdj23

/-! ## Section 5: `k3Tree_entry_match_for_subBox` & Unified True `SkelS3CoreAlign` Extraction -/

/-- Local copy of `PartitionTree.Dispatch.k3Tree_entry_match_for_subBox` (which is `private`). -/
private theorem k3Tree_entry_match_for_subBox {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) :
    ∃ (i : Nat) (e : K3TreeSubBoxEntry),
      e ∈ k3TreeSubBoxTable ∧
      treeEntryMatchesBox e i box = true ∧
      (∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size) ∧
      (∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) := by
  have hIdxEx : ∃ i : Nat, (i, spec, box) ∈ DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.actualKernelSubBoxesIndexed .k3Tree := by
    rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.actualKernelSubBoxesIndexed_map_eq .k3Tree, List.mem_map] at hMem
    obtain ⟨⟨i, spec', box'⟩, hIn, hEq⟩ := hMem
    cases hEq; exact ⟨i, hIn⟩
  obtain ⟨i, hiMem⟩ := hIdxEx
  have hM := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.k3TreeTable_matches_apt_ok
  have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.k3TreeTable_real_ptree_ok
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.checkK3TreeTableMatchesAPT at hM
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.checkK3TreeTableRealPTree at hR
  simp only [Bool.and_eq_true, beq_iff_eq] at hM
  obtain ⟨⟨⟨⟨⟨⟨hLenE, hLenA⟩, hZipM⟩, _⟩, _⟩, _⟩, _⟩ := hM
  have hLen : k3TreeSubBoxTable.length =
      (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.actualKernelSubBoxesIndexed .k3Tree).length := by omega
  obtain ⟨j, hjA, hEqA⟩ := List.getElem_of_mem hiMem
  have hjE : j < k3TreeSubBoxTable.length := by omega
  have hPairM : treeEntryMatchesBox (k3TreeSubBoxTable[j]'hjE) i box = true := by
    have hjZ : j < (List.zipWith (fun e (i, _, box) => treeEntryMatchesBox e i box)
        k3TreeSubBoxTable (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hZipM _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hPairR : (k3TreeSubBoxTable[j]'hjE).ptreeIdxs.all (checkK3TreePTreeReal box) = true := by
    have hjZ : j < (List.zipWith (fun e (_, _, box) =>
        e.ptreeIdxs.all (checkK3TreePTreeReal box))
        k3TreeSubBoxTable (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables.actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hR _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hEM := hPairM
  unfold treeEntryMatchesBox at hPairM
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPairM
  refine ⟨i, k3TreeSubBoxTable[j]'hjE, List.getElem_mem hjE, hEM, ?_, ?_⟩
  · intro idx hidx; exact hPairM.1.1.1.1.2 idx hidx
  · intro idx hidx; exact List.all_eq_true.mp hPairR idx hidx

/-- Unified true-skeleton witness bundle (no `findPTreeSkelCatalogMatch` twin ambiguity):
works across all `10` `k3Tree` cells / `20` sub-boxes, returning the exact cover `D'`
(obtained by `optReflectCover` from `D`), exact `ptIdx ∈ e.ptreeIdxs`, exact `SkelBank00`
entry `sk`, and exact `core: SkelS3CoreAlign D' ... sk hSkK shSk hWF`. -/
structure K3TrueCoreWitness (D : C30) (hT : ResidualTarget D) (box : DomainBox)
    (e : K3TreeSubBoxEntry) : Type where
  D' : C30
  hT' : ResidualTarget D'
  ha0' : attachedLeafCount D' = 0
  hm30' : D'.m = 30
  hB' : D'.B = D.B
  hD' : deepCount D' = deepCount D
  hc1' : singlePocketCount D' = singlePocketCount D
  hc2' : doublePocketCount D' = doublePocketCount D
  he1' : singleEarCount D' = singleEarCount D
  hq0' : quadCapCount D' = quadCapCount D
  hPure' : pureShellSites D = ∅ → pureShellSites D' = ∅
  hZ' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D' = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D
  hMaxG' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D' = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D
  hClean' : oooBoundaryEdges D' = ∅
  ptIdx : Nat
  hPtMem : ptIdx ∈ e.ptreeIdxs
  hPtLt : ptIdx < 64
  b : PartitionTreeBundle
  hPtDec : decodePartitionTreeBundleFromPayload
    (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b
  hBoxGMax : (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
    (D'.m = 30 ∧ gReqByB D'.B ≤ b.dom.gMax)
  sd : Array Int
  sb : K2Map (Array Int) SkelS3
  hSd : SkelBank00.skel_bank_2054.decode = some sd
  hSb : decodeSkelBankS3 sd = some sb
  sid : Nat
  hSidDom : sid ∈ b.dom.sids
  skCat : SkelMeta
  hSkCatFind : findSkelBySid b.skels sid = some skCat
  sk : SkelS3
  hSkFind : sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
    Int.ofNat b.dom.cSS, Int.ofNat sid] = some sk
  shSk : Nat
  hWF : checkSkelS3WF sk = true
  hSkK : shellCount D' = sk.K
  core : SkelS3CoreAlign D' hT' ha0' sk hSkK shSk hWF

/-- Helper: obtain `ptIdx ∈ pts` containing `sid` from `checkHigherDSkelBankCovered = true`. -/
private theorem higherD_find_pt_of_cov
    {K d cSS : Nat} {pred : SkelS3 → Bool} {pts : List Nat}
    {sd : Array Int} {sb : K2Map (Array Int) SkelS3}
    (_hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (_hSb : decodeSkelBankS3 sd = some sb)
    (hCov : (List.range 2500).all (fun sid =>
      match sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] with
      | none => true
      | some sk => !pred sk ||
        (pts.flatMap fun pi =>
          match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | none => [] | some b => b.dom.sids).contains sid) = true)
    {sid : Nat} (hSidLt : sid < 2500) {sk : SkelS3}
    (hFind : sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk)
    (hPred : pred sk = true) :
    ∃ (pi : Nat) (b : PartitionTreeBundle),
      pi ∈ pts ∧
      PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload = some b ∧
      sid ∈ b.dom.sids := by
  have hAt := List.all_eq_true.mp hCov sid (List.mem_range.mpr hSidLt)
  rw [hFind] at hAt; simp only [hPred, Bool.not_true, Bool.false_or, List.contains_eq_mem,
    decide_eq_true_eq] at hAt
  obtain ⟨pi, hPi, hIn⟩ := List.mem_flatMap.mp hAt
  cases hDec : PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
  | none => rw [hDec] at hIn; cases hIn
  | some b => rw [hDec] at hIn; exact ⟨pi, b, hPi, hDec, hIn⟩

/-- Helper: every `SkelS3` `sid` in `SkelBank00` has `sid < 2500`. -/
def checkSkelBankSidLt2500 : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | none => false
  | some sd =>
    match NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
    | none => false
    | some (sks, _) => sks.all fun sk => decide (sk.sid < 2500)

theorem skelBank_sid_lt_2500_ok : checkSkelBankSidLt2500 = true := by
  native_decide

private theorem skelBank_sid_lt_2500_of_find
    {sd : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {key : Array Int} {sk : SkelS3} (hFind : sb.find? key = some sk) :
    sk.sid < 2500 := by
  have h := skelBank_sid_lt_2500_ok
  unfold checkSkelBankSidLt2500 at h
  rw [hSd] at h; dsimp only at h
  unfold decodeSkelBankS3 at hSb
  cases hRead : NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
  | none => rw [hRead] at h; cases h
  | some pr =>
    rcases pr with ⟨sks, p⟩; rw [hRead] at h hSb; dsimp only at h hSb
    by_cases hSz : (p != sd.size) = true
    · simp only [Bind.bind, Option.bind, hSz, ↓reduceIte] at hSb; cases hSb
    · simp only [Bind.bind, Option.bind, hSz, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hSb
      subst hSb
      have hFold : ∀ (L : List SkelS3) (m0 : K2Map (Array Int) SkelS3),
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => s.sid < 2500) m0.buckets →
          (∀ s ∈ L, s.sid < 2500) →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => s.sid < 2500)
            (L.foldl (fun (m : K2Map (Array Int) SkelS3) s =>
              m.insert #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid] s) m0).buckets := by
        intro L; induction L with
        | nil => intro _ hm _; exact hm
        | cons s rest ih =>
          intro m0 hm hL; simp only [List.foldl_cons]
          exact ih _ (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_insert_entrySound hm (hL s List.mem_cons_self))
            (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      have hEnt := hFold sks.toList (K2Map.empty (max 64 (sks.size * 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_empty_entrySound _ _)
        (fun s hs => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
          exact of_decide_eq_true (Array.all_eq_true.mp h j (by simpa using hj)))
      rw [Array.foldl_toList] at hEnt
      exact DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
        intro a b hab
        change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
          a.getD i 0 == b.getD i 0) = true at hab
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun j => a.getD j 0 == b.getD j 0) = true →
            ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
          intro n i; induction hk : n - i generalizing i with
          | zero => intro _ _ h1 h2; omega
          | succ _ ih =>
            intro ha j hj1 hj2; rw [NativeKernel.IntStream.allIdxAux] at ha
            simp only [show i < n by omega, ↓reduceIte] at ha
            cases hbi : (a.getD i 0 == b.getD i 0) with
            | false => rw [hbi] at ha; cases ha
            | true =>
              rw [hbi] at ha
              exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
        apply Array.ext hab.1; intro i hi1 hi2
        simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1)
        hEnt hFind

/-- Helper: verify `sid` in `SkelBank00` has key `[K, d, cSS, sid]` matching `sk.sid = sid`. -/
private theorem skelBank_sid_eq_of_find
    {sd : Array Int} {sb : K2Map (Array Int) SkelS3}
    (_hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {K d cSS sid : Nat} {sk : SkelS3}
    (hFind : sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk) :
    sk.sid = sid := by
  unfold decodeSkelBankS3 at hSb
  cases hRead : NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
  | none => rw [hRead] at hSb; cases hSb
  | some pr =>
    rcases pr with ⟨sks, p⟩; rw [hRead] at hSb
    by_cases hSz : (p != sd.size) = true
    · simp only [Bind.bind, Option.bind, hSz, ↓reduceIte] at hSb; cases hSb
    · simp only [Bind.bind, Option.bind, hSz, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hSb
      subst hSb
      let P : Array Int → SkelS3 → Prop := fun k s => k = #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid]
      have hFold : ∀ (L : List SkelS3) (m0 : K2Map (Array Int) SkelS3),
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound P m0.buckets →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound P
            (L.foldl (fun (m : K2Map (Array Int) SkelS3) s =>
              m.insert #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid] s) m0).buckets := by
        intro L; induction L with
        | nil => intro _ hm; exact hm
        | cons s rest ih =>
          intro m0 hm; simp only [List.foldl_cons]
          exact ih _ (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_insert_entrySound hm rfl)
      have hEnt := hFold sks.toList (K2Map.empty (max 64 (sks.size * 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_empty_entrySound _ _)
      rw [Array.foldl_toList] at hEnt
      have hEq : #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] =
          #[Int.ofNat sk.K, Int.ofNat sk.d, Int.ofNat sk.cSS, Int.ofNat sk.sid] :=
        DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
          intro a b hab
          change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
            a.getD i 0 == b.getD i 0) = true at hab
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun j => a.getD j 0 == b.getD j 0) = true →
              ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
            intro n i; induction hk : n - i generalizing i with
            | zero => intro _ _ h1 h2; omega
            | succ _ ih =>
              intro ha j hj1 hj2; rw [NativeKernel.IntStream.allIdxAux] at ha
              simp only [show i < n by omega, ↓reduceIte] at ha
              cases hbi : (a.getD i 0 == b.getD i 0) with
              | false => rw [hbi] at ha; cases ha
              | true =>
                rw [hbi] at ha
                exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
          apply Array.ext hab.1; intro i hi1 hi2
          simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1)
          hEnt hFind
      have h3 := congrArg (fun a : Array Int => a[3]!) hEq
      change Int.ofNat sid = Int.ofNat sk.sid at h3; exact (Int.ofNat.inj h3).symm

/-- Helper: extract `skCat` from `all64_sids_in_skels_and_sb_ok`. -/
private theorem findSkelBySid_some_of_dom
    {ptIdx : Nat} (hPtLt : ptIdx < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {sid : Nat} (hSid : sid ∈ b.dom.sids) :
    ∃ skCat, findSkelBySid b.skels sid = some skCat := by
  have h := all64_sids_in_skels_and_sb_ok
  unfold checkAll64SidsInSkelsAndSB at h
  cases hSd : SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => rw [hSd] at h; cases h
  | some sb =>
    rw [hSd] at h; dsimp only at h
    have hPi := List.all_eq_true.mp h ptIdx (List.mem_range.mpr hPtLt)
    have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
    rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hPi
    have hS := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hPi sid hSid)
    exact Option.isSome_iff_exists.mp hS.1

/-- Decidable check verifying every `d ≤ 3` bundle among the `29` lower-D `k3Tree` bundles
has `sk.K = b.dom.K ∧ sk.d = b.dom.d ∧ sk.cSS = b.dom.cSS ∧ checkD23CoreShape sk = true`
for every `sid ∈ b.dom.sids`. -/
def checkAllD23SidsCoreShape : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    ([23, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
      48, 49, 54, 47, 50, 51, 52, 53, 55, 56, 61, 62] : List Nat).all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        decide (b.dom.d ≤ 3) &&
        b.dom.sids.all fun s =>
          match sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
              Int.ofNat b.dom.cSS, Int.ofNat s] with
          | none => false
          | some sk => checkD23CoreShape sk

theorem all_d23_sids_coreShape_ok : checkAllD23SidsCoreShape = true := by
  native_decide

/-- Extract `(sk.K = K, sk.d = d, sk.cSS = cSS, sk.sid = sid)` from any `SkelBank00` lookup. -/
private theorem skelBank_hdr_of_find
    {sd : Array Int} {sb : K2Map (Array Int) SkelS3}
    (_hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {K d cSS sid : Nat} {sk : SkelS3}
    (hFind : sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk) :
    sk.K = K ∧ sk.d = d ∧ sk.cSS = cSS ∧ sk.sid = sid := by
  unfold decodeSkelBankS3 at hSb
  cases hRead : NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
  | none => rw [hRead] at hSb; cases hSb
  | some pr =>
    rcases pr with ⟨sks, p⟩; rw [hRead] at hSb
    by_cases hSz : (p != sd.size) = true
    · simp only [Bind.bind, Option.bind, hSz, ↓reduceIte] at hSb; cases hSb
    · simp only [Bind.bind, Option.bind, hSz, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hSb
      subst hSb
      let P : Array Int → SkelS3 → Prop := fun k s =>
        k = #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid]
      have hFold : ∀ (L : List SkelS3) (m0 : K2Map (Array Int) SkelS3),
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound P m0.buckets →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound P
            (L.foldl (fun (m : K2Map (Array Int) SkelS3) s =>
              m.insert #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid] s) m0).buckets := by
        intro L; induction L with
        | nil => intro _ hm; exact hm
        | cons s rest ih =>
          intro m0 hm; simp only [List.foldl_cons]
          exact ih _ (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_insert_entrySound hm rfl)
      have hEnt := hFold sks.toList (K2Map.empty (max 64 (sks.size * 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_empty_entrySound _ _)
      rw [Array.foldl_toList] at hEnt
      have hEq : #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] =
          #[Int.ofNat sk.K, Int.ofNat sk.d, Int.ofNat sk.cSS, Int.ofNat sk.sid] :=
        DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
          intro a b hab
          change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
            a.getD i 0 == b.getD i 0) = true at hab
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun j => a.getD j 0 == b.getD j 0) = true →
              ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
            intro n i; induction hk : n - i generalizing i with
            | zero => intro _ _ h1 h2; omega
            | succ _ ih =>
              intro ha j hj1 hj2; rw [NativeKernel.IntStream.allIdxAux] at ha
              simp only [show i < n by omega, ↓reduceIte] at ha
              cases hbi : (a.getD i 0 == b.getD i 0) with
              | false => rw [hbi] at ha; cases ha
              | true =>
                rw [hbi] at ha
                exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
          apply Array.ext hab.1; intro i hi1 hi2
          simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1)
          hEnt hFind
      have h0 := congrArg (fun a : Array Int => a[0]!) hEq
      have h1 := congrArg (fun a : Array Int => a[1]!) hEq
      have h2 := congrArg (fun a : Array Int => a[2]!) hEq
      have h3 := congrArg (fun a : Array Int => a[3]!) hEq
      change Int.ofNat K = Int.ofNat sk.K at h0
      change Int.ofNat d = Int.ofNat sk.d at h1
      change Int.ofNat cSS = Int.ofNat sk.cSS at h2
      change Int.ofNat sid = Int.ofNat sk.sid at h3
      exact ⟨(Int.ofNat.inj h0).symm, (Int.ofNat.inj h1).symm, (Int.ofNat.inj h2).symm, (Int.ofNat.inj h3).symm⟩

/-- Helper: `hShell` equality under any dihedral action `(s, m)` using `optReflectCover m`. -/
private theorem optReflect_hShell_dih
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS ohS : List Nat} (hHLen : hS.length = K) (hOLen : ohS.length = K)
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (s : Nat) (m : Bool) (hDH : dihAt hS s m = ohS) :
    ∃ (sh' : Nat) (hK' : shellCount (optReflectCover m D) = K),
      (canonicalDihedralHShell (optReflectCover m D) (optReflect_residualTarget m D hT)
        (optReflect_attachedLeafCount m D hT ha0) hK' sh' false).toList = ohS := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hGetH (xs : List Nat) (j : Nat) (hj : j < xs.length) :
      xs.getD j 0 = xs[j]'hj := by simp [List.getD, hj]
  cases m with
  | false =>
    refine ⟨(sh + s) % K, hK, ?_⟩
    apply List.ext_getElem (by
      rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hOLen])
    intro j h1 h2
    have hj : j < K := hOLen ▸ h2
    have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK ((sh + s) % K) false hj
    have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s + j) hKPos)
    have hRing : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK ((sh + s) % K) false ⟨j, hj⟩ =
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false ⟨(s + j) % K, Nat.mod_lt _ hKPos⟩ := by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hDih : (dihAt hS s false).getD j 0 = hS.getD ((s + j) % K) 0 := by
      unfold dihAt; simp [List.getD, hHLen, hj]
    have hEq : (canonicalDihedralHShell D hT ha0 hK ((sh + s) % K) false).toList.getD j 0 = ohS.getD j 0 := by
      have hSz1 : (canonicalDihedralHShell D hT ha0 hK ((sh + s) % K) false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      rw [show (canonicalDihedralHShell D hT ha0 hK ((sh + s) % K) false).toList.getD j 0 =
          (canonicalDihedralHShell D hT ha0 hK ((sh + s) % K) false).getD j 0 by simp [List.getD, Array.getD, hSz1, hj]]
      rw [hL, hRing, ← hR, show (canonicalDihedralHShell D hT ha0 hK sh false).getD ((s + j) % K) 0 =
          hS.getD ((s + j) % K) 0 by rw [← hHSEq]; simp [List.getD, Array.getD, hHSz, Nat.mod_lt _ hKPos]]
      rw [← hDih, hDH]
    rw [← hGetH _ j h1, ← hGetH ohS j h2]; exact hEq
  | true =>
    obtain ⟨sh0, _, hRMir⟩ := DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK
    let sh' := (sh0 + K - (sh + s) % K) % K
    have hK' : shellCount (optReflectCover true D) = K := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK
    have hRing (j : Nat) (hj : j < K) :
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing (optReflectCover true D) (optReflect_residualTarget true D hT)
          (optReflect_attachedLeafCount true D hT ha0) hK' sh' false ⟨j, hj⟩ =
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false ⟨(s % K + K - j) % K, Nat.mod_lt _ hKPos⟩ := by
      change DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D)
        (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT)
        ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0)
        ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK)
        ((sh0 + K - (sh + s) % K) % K) false ⟨j, hj⟩ = _
      rw [hRMir (sh + s) ⟨j, hj⟩]
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      rw [Nat.add_mod_mod]
      set a := sh % K; set b := s % K
      have ha := Nat.mod_lt sh hKPos; have hb := Nat.mod_lt s hKPos
      rw [show (sh + s) % K = (a + b) % K by rw [Nat.add_mod sh, Nat.add_mod a],
          show (sh + (b + K - j)) % K = (a + (b + K - j)) % K by rw [Nat.add_mod sh, Nat.add_mod a]; simp [a]]
      by_cases hc : a + b < K
      · rw [Nat.mod_eq_of_lt hc]; congr 1; omega
      · rw [show (a + b) % K = a + b - K by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
            show a + (b + K - j) = (a + b - K + K - j) + K by omega, Nat.add_mod_right]
    refine ⟨sh', hK', ?_⟩
    apply List.ext_getElem (by
      rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hOLen])
    intro j h1 h2
    have hj : j < K := hOLen ▸ h2
    have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD (optReflectCover true D)
      (optReflect_residualTarget true D hT) (optReflect_attachedLeafCount true D hT ha0) hK' sh' false hj
    have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s % K + K - j) hKPos)
    have hDih : (dihAt hS s true).getD j 0 = hS.getD ((s % K + K - j) % K) 0 := by
      unfold dihAt; simp [List.getD, hHLen, hj]
    have hEq : (canonicalDihedralHShell (optReflectCover true D) (optReflect_residualTarget true D hT)
        (optReflect_attachedLeafCount true D hT ha0) hK' sh' false).toList.getD j 0 = ohS.getD j 0 := by
      have hSz1 : (canonicalDihedralHShell (optReflectCover true D) (optReflect_residualTarget true D hT)
          (optReflect_attachedLeafCount true D hT ha0) hK' sh' false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      rw [show (canonicalDihedralHShell (optReflectCover true D) (optReflect_residualTarget true D hT)
          (optReflect_attachedLeafCount true D hT ha0) hK' sh' false).toList.getD j 0 =
          (canonicalDihedralHShell (optReflectCover true D) (optReflect_residualTarget true D hT)
          (optReflect_attachedLeafCount true D hT ha0) hK' sh' false).getD j 0 by simp [List.getD, Array.getD, hSz1, hj]]
      rw [hL, hRing j hj]
      change interiorNeighborCount (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D) _ = _
      rw [DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D, ← hR,
          show (canonicalDihedralHShell D hT ha0 hK sh false).getD ((s % K + K - j) % K) 0 =
          hS.getD ((s % K + K - j) % K) 0 by rw [← hHSEq]; simp [List.getD, Array.getD, hHSz, Nat.mod_lt _ hKPos]]
      rw [← hDih, hDH]
    rw [← hGetH _ j h1, ← hGetH ohS j h2]; exact hEq

/-- Extracted helper for `isBothLong4444` twin swap so `obtain_true_coreAlign_for_k3Tree_subBox`
remains compact. -/
private theorem bothLong4444_swap_hMid
    (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
    (hClean0 : oooBoundaryEdges D0 = ∅)
    {K' : Nat} (hK0' : shellCount D0 = K') (sh0 : Nat)
    {sk sk' : SkelS3} (hWF : checkSkelS3WF sk = true) (hWF' : checkSkelS3WF sk' = true)
    (hSK1 : sk.K = K') (hSK'1 : sk'.K = K')
    (hHS0 : (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).toList = sk.hShell.toList)
    {p0 p1 p2 p3 s' : Nat} {m' : Bool}
    (hShF : dihAt sk.hShell.toList s' m' = sk'.hShell.toList)
    (hIn02 : ∀ x < K', (sk'.dssDeep.getD x 0 == 1) =
      let v := if m' then (s' % K' + K' - x) % K' else (s' + x) % K'
      let oe := if m' then (v + K' - 1) % K' else v
      ((p0 ≤ oe && oe < p1) || (p2 ≤ oe && oe < p3)))
    (h02Mid : ∀ i : Fin sk.K, ((p0 ≤ i.val && i.val < p1) || (p2 ≤ i.val && i.val < p3)) = true →
      ∀ (f : D0.Face) (z : Fin D0.m), f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D0 → z ∈ DeepSites D0 →
        cRing D0 hT0 ha00 (hK0'.trans hSK1.symm) sh0 i ∈ f.val →
        cRing D0 hT0 ha00 (hK0'.trans hSK1.symm) sh0 ⟨(i.val + 1) % sk.K,
          Nat.mod_lt _ ((hK0'.trans hSK1.symm) ▸ shellCount_pos_of_residual D0 hT0)⟩ ∈ f.val →
        z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D0 z = 2) :
    let D1 := optReflectCover m' D0
    let hT1 := optReflect_residualTarget m' D0 hT0
    let ha01 := optReflect_attachedLeafCount m' D0 hT0 ha00
    let hSkK1 : shellCount D1 = sk'.K := by
      cases m' <;> [exact hK0'.trans hSK'1.symm; exact ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D0).trans hK0').trans hSK'1.symm]
    ∃ sh1 : Nat,
      (canonicalDihedralHShell D1 hT1 ha01 hSkK1 sh1 false).toList = sk'.hShell.toList ∧
      (isBothLong4444 sk' = true →
        ∀ j : Fin sk'.K, sk'.dssDeep.getD j.val 0 = 1 →
          ∀ (f : D1.Face) (z : Fin D1.m), f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D1 → z ∈ DeepSites D1 →
            cRing D1 hT1 ha01 hSkK1 sh1 j ∈ f.val →
            cRing D1 hT1 ha01 hSkK1 sh1 ⟨(j.val + 1) % sk'.K,
              Nat.mod_lt _ (hSkK1 ▸ shellCount_pos_of_residual D1 hT1)⟩ ∈ f.val →
            z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D1 z = 2) := by
  have hKP' : 0 < K' := hK0' ▸ shellCount_pos_of_residual D0 hT0
  have hSkK0 : shellCount D0 = sk.K := hK0'.trans hSK1.symm
  have hHLenSk : sk.hShell.toList.length = K' := by
    rw [Array.length_toList, (skelS3WFProps_of_check hWF).hHSz, hSK1]
  have hHLenSk' : sk'.hShell.toList.length = K' := by
    rw [Array.length_toList, (skelS3WFProps_of_check hWF').hHSz, hSK'1]
  have hSz0 : (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).size = K' := by
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hGet0 (t : Nat) (ht : t < K') :
      (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).getD t 0 = sk.hShell.toList.getD t 0 := by
    rw [← hHS0]; simp [List.getD, Array.getD, hSz0, ht]
  cases m' with
  | false =>
    let sh1 := (sh0 + s') % K'
    have hRMap (t : Nat) (ht : t < K') :
        cRing (optReflectCover false D0) (optReflect_residualTarget false D0 hT0)
          (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1 ⟨t, by rw [hSK'1]; exact ht⟩ =
        cRing D0 hT0 ha00 hK0' sh0 ⟨(s' + t) % K', Nat.mod_lt _ hKP'⟩ := by
      change shellRing (cPatch D0 hT0 ha00) _ = shellRing (cPatch D0 hT0 ha00) _
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, sh1]
      rw [hSK'1, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hRMap0 (t : Nat) (ht : t < K') :
        cRing D0 hT0 ha00 hK0' sh0 ⟨t, ht⟩ = cRing D0 hT0 ha00 hSkK0 sh0 ⟨t, by rw [hSK1]; exact ht⟩ := by
      change shellRing (cPatch D0 hT0 ha00) _ = shellRing (cPatch D0 hT0 ha00) _
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]; rw [hSK1]
    have hHS1 : (canonicalDihedralHShell (optReflectCover false D0) (optReflect_residualTarget false D0 hT0)
        (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1 false).toList = sk'.hShell.toList := by
      apply List.ext_getElem (by
        rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hHLenSk', hSK'1])
      intro i hi1 hi2
      have hi : i < K' := by rw [← hHLenSk']; exact hi2
      have hiSk : i < sk'.K := by rw [hSK'1]; exact hi
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD (optReflectCover false D0)
        (optReflect_residualTarget false D0 hT0) (optReflect_attachedLeafCount false D0 hT0 ha00)
        (hK0'.trans hSK'1.symm) sh1 false hiSk
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D0 hT0 ha00 hK0' sh0 false (Nat.mod_lt (s' + i) hKP')
      have hE : (canonicalDihedralHShell (optReflectCover false D0) (optReflect_residualTarget false D0 hT0)
          (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1 false).getD i 0 =
          sk'.hShell.toList.getD i 0 := by
        rw [hL]
        change interiorNeighborCount D0 (cRing (optReflectCover false D0) (optReflect_residualTarget false D0 hT0) (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1 ⟨i, hiSk⟩) = _
        rw [hRMap i hi,
          show interiorNeighborCount D0 (cRing D0 hT0 ha00 hK0' sh0 ⟨(s' + i) % K', Nat.mod_lt _ hKP'⟩) =
              (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).getD ((s' + i) % K') 0 from hR.symm,
          hGet0 ((s' + i) % K') (Nat.mod_lt _ hKP'),
          show sk.hShell.toList.getD ((s' + i) % K') 0 = (dihAt sk.hShell.toList s' false).getD i 0 by
            unfold dihAt; simp [List.getD, hHLenSk, hi], hShF]
      have hSz1 : (canonicalDihedralHShell (optReflectCover false D0) (optReflect_residualTarget false D0 hT0)
          (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1 false).size = sk'.K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hSz1]; exact hiSk), Option.getD_some] at hE
      exact hE
    refine ⟨sh1, hHS1, fun _ j hJ1 f z hf hz hf1 hf2 hf3 => ?_⟩
    have hJlt : j.val < K' := by rw [← hSK'1]; exact j.isLt
    have hIn02J := hIn02 j.val hJlt
    rw [hJ1, beq_self_eq_true] at hIn02J
    set oe := (s' + j.val) % K'
    have hOE_lt : oe < sk.K := by rw [hSK1]; exact Nat.mod_lt _ hKP'
    have hNxt : (s' + (j.val + 1) % K') % K' = (oe + 1) % sk.K := by
      rw [hSK1]; dsimp [oe]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    have hf1' : cRing D0 hT0 ha00 hSkK0 sh0 ⟨oe, hOE_lt⟩ ∈ f.val := by
      rw [← hRMap0 oe (Nat.mod_lt _ hKP'), ← hRMap j.val hJlt]; exact hf1
    have hf2' : cRing D0 hT0 ha00 hSkK0 sh0 ⟨(oe + 1) % sk.K, Nat.mod_lt _ (by omega)⟩ ∈ f.val := by
      have hJ1K : (j.val + 1) % K' < K' := Nat.mod_lt _ hKP'
      have hC := hRMap ((j.val + 1) % K') hJ1K
      have hEq : cRing (optReflectCover false D0) (optReflect_residualTarget false D0 hT0)
          (optReflect_attachedLeafCount false D0 hT0 ha00) (hK0'.trans hSK'1.symm) sh1
          ⟨(j.val + 1) % sk'.K, Nat.mod_lt _ (by omega)⟩ =
          cRing D0 hT0 ha00 hSkK0 sh0 ⟨(oe + 1) % sk.K, Nat.mod_lt _ (by omega)⟩ := by
        have hCastJ : (⟨(j.val + 1) % sk'.K, Nat.mod_lt _ (by omega)⟩ : Fin sk'.K) =
            ⟨(j.val + 1) % K', by omega⟩ := Fin.ext (by simp [hSK'1])
        rw [hCastJ, hC, hRMap0 _ (Nat.mod_lt _ hKP')]; congr 1; exact Fin.ext hNxt
      rw [← hEq]; exact hf2
    exact h02Mid ⟨oe, hOE_lt⟩ hIn02J.symm f z hf hz hf1' hf2' hf3
  | true =>
    obtain ⟨shR0, _, hRMir0⟩ := DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_canonicalDihedralRing_mirror D0 hT0 ha00 (Or.inl hClean0) hK0'
    let D1 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D0
    have hT1 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D0 hT0
    have ha01 := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D0 hT0.1).trans ha00
    have hK1 : shellCount D1 = K' := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D0).trans hK0'
    have hSkK1 : shellCount D1 = sk'.K := hK1.trans hSK'1.symm
    let sh1 := (shR0 + K' - (sh0 + s') % K') % K'
    have hRMap (t : Nat) (ht : t < K') :
        cRing D1 hT1 ha01 hSkK1 sh1 ⟨t, by rw [hSK'1]; exact ht⟩ =
        cRing D0 hT0 ha00 hK0' sh0 ⟨(s' % K' + K' - t) % K', Nat.mod_lt _ hKP'⟩ := by
      have hCast : cRing D1 hT1 ha01 hSkK1 sh1 ⟨t, by rw [hSK'1]; exact ht⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D1 hT1 ha01 hK1 sh1 false ⟨t, ht⟩ := by
        change shellRing (cPatch D1 hT1 ha01) _ = shellRing (cPatch D1 hT1 ha01) _
        congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]; rw [hSK'1]
      rw [hCast, hRMir0 (sh0 + s') ⟨t, ht⟩]
      change shellRing (cPatch D0 hT0 ha00) _ = shellRing (cPatch D0 hT0 ha00) _
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      rw [Nat.add_mod_mod]
      set a := sh0 % K'; set b := s' % K'
      have ha := Nat.mod_lt sh0 hKP'; have hb := Nat.mod_lt s' hKP'
      rw [show (sh0 + s') % K' = (a + b) % K' by rw [Nat.add_mod sh0, Nat.add_mod a],
          show (sh0 + (b + K' - t)) % K' = (a + (b + K' - t)) % K' by rw [Nat.add_mod sh0, Nat.add_mod a]; simp [a]]
      by_cases hc : a + b < K'
      · rw [Nat.mod_eq_of_lt hc]; congr 1; omega
      · rw [show (a + b) % K' = a + b - K' by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
            show a + (b + K' - t) = (a + b - K' + K' - t) + K' by omega, Nat.add_mod_right]
    have hRMap0 (t : Nat) (ht : t < K') :
        cRing D0 hT0 ha00 hK0' sh0 ⟨t, ht⟩ = cRing D0 hT0 ha00 hSkK0 sh0 ⟨t, by rw [hSK1]; exact ht⟩ := by
      change shellRing (cPatch D0 hT0 ha00) _ = shellRing (cPatch D0 hT0 ha00) _
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]; rw [hSK1]
    have hHS1 : (canonicalDihedralHShell D1 hT1 ha01 hSkK1 sh1 false).toList = sk'.hShell.toList := by
      apply List.ext_getElem (by
        rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hHLenSk', hSK'1])
      intro i hi1 hi2
      have hi : i < K' := by rw [← hHLenSk']; exact hi2
      have hiSk : i < sk'.K := by rw [hSK'1]; exact hi
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D1 hT1 ha01 hSkK1 sh1 false hiSk
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D0 hT0 ha00 hK0' sh0 false (Nat.mod_lt (s' % K' + K' - i) hKP')
      have hE : (canonicalDihedralHShell D1 hT1 ha01 hSkK1 sh1 false).getD i 0 = sk'.hShell.toList.getD i 0 := by
        rw [hL]
        change interiorNeighborCount D1 (cRing D1 hT1 ha01 hSkK1 sh1 ⟨i, hiSk⟩) = _
        rw [hRMap i hi]
        change interiorNeighborCount (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D0) _ = _
        rw [show interiorNeighborCount (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D0)
              (cRing D0 hT0 ha00 hK0' sh0 ⟨(s' % K' + K' - i) % K', Nat.mod_lt _ hKP'⟩) =
              interiorNeighborCount D0
              (cRing D0 hT0 ha00 hK0' sh0 ⟨(s' % K' + K' - i) % K', Nat.mod_lt _ hKP'⟩) from
            DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D0 _,
          show interiorNeighborCount D0 (cRing D0 hT0 ha00 hK0' sh0 ⟨(s' % K' + K' - i) % K', Nat.mod_lt _ hKP'⟩) =
              (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).getD ((s' % K' + K' - i) % K') 0 from
            (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D0 hT0 ha00 hK0' sh0 false (Nat.mod_lt _ hKP')).symm,
          hGet0 ((s' % K' + K' - i) % K') (Nat.mod_lt _ hKP'),
          show sk.hShell.toList.getD ((s' % K' + K' - i) % K') 0 = (dihAt sk.hShell.toList s' true).getD i 0 by
            unfold dihAt; simp [List.getD, hHLenSk, hi], hShF]
      have hSz1 : (canonicalDihedralHShell D1 hT1 ha01 hSkK1 sh1 false).size = sk'.K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hSz1]; exact hiSk), Option.getD_some] at hE
      exact hE
    refine ⟨sh1, hHS1, fun _ j hJ1 f z hf hz hf1 hf2 hf3 => ?_⟩
    have hJlt : j.val < K' := by rw [← hSK'1]; exact j.isLt
    have hIn02J := hIn02 j.val hJlt
    rw [hJ1, beq_self_eq_true] at hIn02J
    set v := (s' % K' + K' - j.val) % K'
    set oe := (v + K' - 1) % K'
    have hOE_lt : oe < sk.K := by rw [hSK1]; exact Nat.mod_lt _ hKP'
    have hInv : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D1 z = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D0 z := by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree
      rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_neighbors D0, DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_DeepSites D0]
    let f0 : D0.Face := ⟨f.val, by
      change f.val ∈ D0.faces; rw [← DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_faces D0]; exact f.property⟩
    have hf0 : f0 ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D0 := by
      have hc := (Finset.mem_filter.mp hf).2
      change (f.val ∩ DeepSites (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D0)).card = 1 at hc
      rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_DeepSites D0] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f0, hc⟩
    have hz0 : z ∈ DeepSites D0 := by rwa [← DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_DeepSites D0]
    have hOE1 : (oe + 1) % sk.K = v := by
      rw [hSK1]; dsimp [oe]; have hv : v < K' := Nat.mod_lt _ hKP'
      by_cases hv0 : v = 0
      · rw [hv0, show (0 + K' - 1) % K' = K' - 1 by simp [Nat.mod_eq_of_lt (by omega : K' - 1 < K')],
            show K' - 1 + 1 = K' by omega, Nat.mod_self]
      · rw [show v + K' - 1 = (v - 1) + K' by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v - 1 < K'), show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]
    have hV1 : (s' % K' + K' - (j.val + 1) % K') % K' = oe := by
      dsimp [oe, v]; have hsL := Nat.mod_lt s' hKP'
      have hEq1 : ((s' % K' + K' - j.val) % K' + K' - 1) % K' = (s' % K' + K' - j.val + K' - 1) % K' := by
        rw [show (s' % K' + K' - j.val) % K' + K' - 1 = (s' % K' + K' - j.val) % K' + (K' - 1) by omega,
          Nat.mod_add_mod, show (s' % K' + K' - j.val) + (K' - 1) = s' % K' + K' - j.val + K' - 1 by omega]
      rw [hEq1]
      by_cases hjN : j.val + 1 < K'
      · rw [Nat.mod_eq_of_lt hjN,
          show s' % K' + K' - j.val + K' - 1 = (s' % K' + K' - (j.val + 1)) + K' by omega, Nat.add_mod_right]
      · rw [show j.val + 1 = K' by omega, Nat.mod_self, Nat.sub_zero,
          show s' % K' + K' - j.val + K' - 1 = s' % K' + K' by omega]
    have hM1 : cRing D0 hT0 ha00 hSkK0 sh0 ⟨oe, hOE_lt⟩ ∈ f0.val := by
      have hCastJ : (⟨(j.val + 1) % sk'.K, Nat.mod_lt _ (by omega)⟩ : Fin sk'.K) =
          ⟨(j.val + 1) % K', by have := Nat.mod_lt (j.val + 1) hKP'; omega⟩ :=
        Fin.ext (by simp [hSK'1])
      have hEq : cRing D1 hT1 ha01 hSkK1 sh1 ⟨(j.val + 1) % sk'.K, Nat.mod_lt _ (by omega)⟩ =
          cRing D0 hT0 ha00 hSkK0 sh0 ⟨oe, hOE_lt⟩ := by
        rw [hCastJ, hRMap ((j.val + 1) % K') (Nat.mod_lt _ hKP'), hRMap0 _ (Nat.mod_lt _ hKP')]
        congr 1; exact Fin.ext hV1
      change _ ∈ f.val; rw [← hEq]; exact hf2
    have hM2 : cRing D0 hT0 ha00 hSkK0 sh0 ⟨(oe + 1) % sk.K, Nat.mod_lt _ (by omega)⟩ ∈ f0.val := by
      have hEq : cRing D1 hT1 ha01 hSkK1 sh1 j =
          cRing D0 hT0 ha00 hSkK0 sh0 ⟨(oe + 1) % sk.K, Nat.mod_lt _ (by omega)⟩ := by
        have hJeq : j = ⟨j.val, by omega⟩ := rfl
        rw [hJeq, hRMap j.val hJlt, hRMap0 _ (Nat.mod_lt _ hKP')]
        congr 1; exact Fin.ext hOE1.symm
      change _ ∈ f.val; rw [← hEq]; exact hf1
    exact hInv.trans (h02Mid ⟨oe, hOE_lt⟩ hIn02J.symm f0 z hf0 hz0 hM1 hM2 hf3)

/-- Helper: extract `K3TrueCoreWitness` for ANY `(D, spec, box)` in one of the `10` `k3Tree`
cells (`20/20` sub-boxes). no `findPTreeSkelCatalogMatch` twin ambiguity. -/
private theorem obtain_true_coreAlign_for_k3Tree_subBox
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (D : C30) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) :
    Nonempty (K3TrueCoreWitness D hT box e) := by
  have ⟨haHi, _, _⟩ := k3Tree_subBox_params hMem
  have ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have hm30 : D.m = 30 := by
    have hM30 := List.all_eq_true.mp (by native_decide :
      (actualKernelSubBoxes .k3Tree).all (fun (_, b) => b.m.lo == 30 && b.m.hi == 30) = true) (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hM30
    have := hp.1; omega
  have he1_0 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0_0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1_0 hq0_0
  have hCntBox := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.k3Tree_actual_box_counts_ok (spec, box) hMem
  simp only [Bool.and_eq_true, beq_iff_eq] at hCntBox
  have hBoxM := hMatch; unfold treeEntryMatchesBox at hBoxM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBoxM
  have hfMem : box.f.lo ≤ (dddFaceCount D : Int) ∧ (dddFaceCount D : Int) ≤ box.f.hi := by
    have hM := (DomainBox.mem_iff _ _).mp hInBox
    have hf := hM.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at hf
    exact ⟨of_decide_eq_true hf.1, of_decide_eq_true hf.2⟩
  have hFCardEq : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = dddFaceCount D :=
    DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.dddFaces_card_eq_dddFaceCount D
  have hGCMem : box.gCore.lo ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ box.gCore.hi := by
    have hM := (DomainBox.mem_iff _ _).mp hInBox
    have hg := hM.2.2.2.2.2.2.2.2.2.1
    simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at hg
    exact ⟨of_decide_eq_true hg.1, of_decide_eq_true hg.2⟩
  have hGTMem : box.gTip.lo ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have hM := (DomainBox.mem_iff _ _).mp hInBox
    have hg := hM.2.2.2.2.2.2.2.2.2.2.1
    simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at hg
    exact ⟨of_decide_eq_true hg.1, of_decide_eq_true hg.2⟩
  have hZMem : (match box.regime.hasBH, box.regime.hasZ with
      | true, true => True | true, false => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D = 0
      | false, true => 0 < DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D | false, false => False) := by
    have hz := hp.2.2.2.2.2.2.2.2.2.2.2
    cases hBH : box.regime.hasBH <;> cases hZ : box.regime.hasZ
    · exfalso; cases hr : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> simp [RegimeSet.mem, hBH, hZ, hr] at hz
    · exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.regime_match_of_regimeSet (rk := .z) hz hBH
    · exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.regime_match_of_regimeSet (rk := .bh) hz hZ
    · trivial
  have hBLo (pi : Nat) (hPi : pi ∈ e.ptreeIdxs) (Bexp Kexp Dexp : Nat)
      (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp
        | none => false) = true) :
      D.B = Bexp ∧ shellCount D = Kexp ∧ deepCount D = Dexp ∧
      box.B.lo = Bexp ∧ box.K.lo = Kexp ∧ box.d.lo = Dexp := by
    have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
    cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
    | none => rw [hD] at hOk; cases hOk
    | some b =>
      simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
      have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hCovAll := higherD_skelBank_covered_ok
  unfold checkHigherDSkelBankCovered at hCovAll
  by_cases h5 : e.cellIdx ∈ [25, 26, 28, 70, 71]
  · -- Higher-D (`d ∈ {4, 5}`): directly from `d45_coreAlign_all5_of_corePeel hCorePeel`
    have hCases5 :
        e = ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2], [0, 15, 16], []⟩ ∨
        e = ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [12, 13, 14, 15, 16, 17, 18, 19], [3, 4], [], []⟩ ∨
        e = ⟨26, 0, 3, 1, 3, 1, 1, RegimeSet.all, [57], [], [], []⟩ ∨
        e = ⟨26, 0, 2, 1, 2, 2, 2, RegimeSet.all, [63, 58], [], [], []⟩ ∨
        e = ⟨26, 3, 3, 1, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
        e = ⟨26, 0, 2, 3, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
        e = ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.bhOnly, [24], [], [], []⟩ ∨
        e = ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.zOnly, [25], [], [], []⟩ ∨
        e = ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [39, 40, 41, 42, 43], [5, 6, 7, 8, 9, 10, 11, 12, 13], [14], []⟩ ∨
        e = ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [44, 45, 46], [9], [], []⟩ ∨
        e = ⟨71, 0, 3, 1, 3, 2, 2, RegimeSet.all, [59, 60], [], [], []⟩ := by
      simp only [k3TreeSubBoxTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | (exfalso; revert h5; decide) | simp
    have hPack (K d cSS : Nat) (hK : shellCount D = K) (hd : deepCount D = d)
        (hc1 : singlePocketCount D = cSS) (hc2 : doublePocketCount D = 0)
        (hCSSRow : cSS = if e.cellIdx ∈ [26, 71, 129] then 1 else 0)
        (hCls :
          (deepCount D = 4 ∧ singlePocketCount D = 0 ∧ D.B = 16 ∧ shellCount D = 10) ∨
          (deepCount D = 4 ∧ singlePocketCount D = 0 ∧ D.B = 17 ∧ shellCount D = 9) ∨
          (deepCount D = 5 ∧ singlePocketCount D = 0 ∧ D.B = 16 ∧ shellCount D = 9 ∧ (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3) ∨
          (deepCount D = 4 ∧ singlePocketCount D = 1 ∧ D.B = 16 ∧ shellCount D = 10 ∧
            ((DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 ∨ (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2) ∧
            maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3) ∨
          (deepCount D = 4 ∧ singlePocketCount D = 1 ∧ D.B = 17 ∧ shellCount D = 9 ∧
            (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 ∧
            maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3))
        (pred : SkelS3 → Bool)
        (hPredOk : ∀ (D' : C30) (hT' : ResidualTarget D') (ha0' : attachedLeafCount D' = 0)
          (sk : SkelS3) (hWF : checkSkelS3WF sk = true) (hSkK : shellCount D' = sk.K) (sh : Nat),
          D'.m = 30 → D'.B = D.B → deepCount D' = d → singlePocketCount D' = cSS →
          doublePocketCount D' = 0 → singleEarCount D' = 0 → quadCapCount D' = 0 →
          maxCoreFanDegree D' = maxCoreFanDegree D → maxTipFanDegree D' = maxTipFanDegree D →
          SkelS3CoreAlign D' hT' ha0' sk hSkK sh hWF →
          (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D').card = (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card →
          sk.K = K → sk.d = d → sk.cSS = cSS →
          pred sk = true)
        (hCovRow : ∀ sd sb, SkelBank00.skel_bank_2054.decode = some sd →
          decodeSkelBankS3 sd = some sb →
          (List.range 2500).all (fun sid =>
            match sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] with
            | none => true
            | some sk => !pred sk ||
              (e.ptreeIdxs.flatMap fun pi =>
                match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
                | none => [] | some b => b.dom.sids).contains sid) = true)
        (hNe47 : ∀ pi ∈ e.ptreeIdxs, pi ≠ 47) :
        Nonempty (K3TrueCoreWitness D hT box e) := by
      obtain ⟨sd, sb, sid, sk, mir, shSk, hWF, hSkK, hSd, hSb, hFind, hCoreN⟩ :=
        d45_coreAlign_all5_of_corePeel hCorePeel D hT ha0 hm30 hc2 he1_0 hq0_0 hCls
      obtain ⟨core⟩ := hCoreN
      have hFind' : sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk := by
        simpa [hK, hd, hc1] using hFind
      have hSK := skelBank_hdr_of_find hSd hSb hFind'
      let D' := optReflectCover mir D
      have hT' := optReflect_residualTarget mir D hT
      have ha0' := optReflect_attachedLeafCount mir D hT ha0
      have hm30' := (optReflectCover_m mir D).trans hm30
      have hB' := optReflectCover_B mir D
      have hD' := optReflectCover_deepCount mir D
      have hc1' := optReflectCover_singlePocketCount mir D
      have hc2' := optReflectCover_doublePocketCount mir D
      have he1' := (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_singleEarCount mir D hT).trans he1_0
      have hq0' := (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_quadCapCount mir D hT).trans hq0_0
      have hClean' := optReflectCover_oooBoundaryEdges_empty mir D hT he1_0 hq0_0
      have hPred := hPredOk D' hT' ha0' sk hWF hSkK shSk hm30' hB' (hD'.trans hd)
        (hc1'.trans hc1) (hc2'.trans hc2) he1' hq0'
        (by cases mir <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_maxCoreFanDegree D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D)])
        (by cases mir <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_maxTipFanDegree D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D)])
        core (by cases mir <;> [rfl; exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_dddFaces_card D]) hSK.1 hSK.2.1 hSK.2.2.1
      have hSidLt := skelBank_sid_eq_of_find hSd hSb hFind' ▸ skelBank_sid_lt_2500_of_find hSd hSb hFind'
      obtain ⟨ptIdx, b, hPtMem, hPtDec0, hSidDom⟩ :=
        higherD_find_pt_of_cov hSd hSb (hCovRow sd sb hSd hSb) hSidLt hFind' hPred
      have hPtLt : ptIdx < 64 := hIdxLe ptIdx hPtMem
      have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
      have hPtDec : decodePartitionTreeBundleFromPayload
          (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b := by
        simpa [Array.getElem?_eq_getElem hPtSz] using hPtDec0
      have hS := k3TreePTreeReal_sound (hReal ptIdx hPtMem) hPtSz rfl hPtDec
      obtain ⟨skCat, hSkCatFind⟩ := findSkelBySid_some_of_dom hPtLt hPtDec hSidDom
      have hDomEq : b.dom.K = K ∧ b.dom.d = d ∧ b.dom.cSS = cSS := by
        have hKb := hS.2.2.1; have hDb := hS.2.2.2.1
        have hKp := hp.2.2.1; have hDp := hp.2.2.2.1
        have hC := List.all_eq_true.mp (by native_decide : k3TreeSubBoxTable.all (fun e' =>
          e'.ptreeIdxs.all fun pi =>
            match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
            | some b' => b'.dom.cSS == (if e'.cellIdx ∈ [26, 71, 129] then 1 else 0)
            | none => false) = true) e he
        have hCP := List.all_eq_true.mp hC ptIdx hPtMem
        rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hCP
        exact ⟨by omega, by omega, (beq_iff_eq.mp hCP).trans hCSSRow.symm⟩
      have hFindB : sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
          Int.ofNat b.dom.cSS, Int.ofNat sid] = some sk := by
        rwa [hDomEq.1, hDomEq.2.1, hDomEq.2.2]
      exact ⟨{
        D' := D', hT' := hT', ha0' := ha0', hm30' := hm30', hB' := hB', hD' := hD',
        hc1' := hc1', hc2' := hc2', he1' := he1'.trans he1_0.symm, hq0' := hq0'.trans hq0_0.symm,
        hPure' := fun hP => by cases mir <;> [exact hP; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D).trans hP],
        hZ' := by cases mir <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_zeroFanCount D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D)],
        hMaxG' := by cases mir <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_maxFanDegree D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D)],
        hClean' := hClean', ptIdx := ptIdx, hPtMem := hPtMem, hPtLt := hPtLt,
        b := b, hPtDec := hPtDec,
        hBoxGMax := Or.inl (hS.2.2.2.2.1 (hNe47 ptIdx hPtMem)),
        sd := sd, sb := sb, hSd := hSd, hSb := hSb,
        sid := sid, hSidDom := hSidDom, skCat := skCat, hSkCatFind := hSkCatFind,
        sk := sk, hSkFind := hFindB, shSk := shSk, hWF := hWF, hSkK := hSkK, core := core }⟩

    have hCovUnp {sd sb} (hSd : SkelBank00.skel_bank_2054.decode = some sd)
        (hSb : decodeSkelBankS3 sd = some sb) :
        (List.range 2500).all (fun sid => match sb.find? #[10, 4, 0, Int.ofNat sid] with | none => true | some _ => ([0,1,2,3,4,5,6,7,8,9,10,11].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[10, 4, 0, Int.ofNat sid] with | none => true | some _ => ([12,13,14,15,16,17,18,19].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[10, 4, 1, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size == 1) || ([57].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[10, 4, 1, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size == 2) || ([63,58].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[10, 4, 1, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size == 2 && (List.range sk.d).all fun z => let deg := (skelDeepNbrs sk z).length; 5 ≤ deg && deg ≤ 6) || ([58].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[9, 5, 0, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size ≤ 3) || ([24].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[9, 5, 0, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size ≤ 3) || ([25].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[9, 4, 0, Int.ofNat sid] with | none => true | some _ => ([39,40,41,42,43].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[9, 4, 0, Int.ofNat sid] with | none => true | some _ => ([44,45,46].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true ∧
        (List.range 2500).all (fun sid => match sb.find? #[9, 4, 1, Int.ofNat sid] with | none => true | some sk => !(sk.dddEdgeNbrs.size == 2) || ([59,60].flatMap fun pi => match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with | none => [] | some b => b.dom.sids).contains sid) = true := by
      have hB : SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 = some sb := by rw [hSd]; exact hSb
      have h := hCovAll
      rw [hB] at h; dsimp only at h
      simp only [Bool.and_eq_true] at h
      exact ⟨by simpa using h.1.1.1.1.1.1.1.1.1, by simpa using h.1.1.1.1.1.1.1.1.2,
             by simpa using h.1.1.1.1.1.1.1.2, by simpa using h.1.1.1.1.1.1.2,
             by simpa using h.1.1.1.1.1.2, by simpa using h.1.1.1.1.2,
             by simpa using h.1.1.1.2, by simpa using h.1.1.2,
             by simpa using h.1.2, by simpa using h.2⟩
    have hBoxM' : (box.gCore.lo == e.gCoreLo && box.gCore.hi == e.gCoreHi &&
        box.gTip.lo == e.gTipLo && box.gTip.hi == e.gTipHi &&
        box.f.lo == e.fLo && box.f.hi == e.fHi && box.regime == e.regime) = true := by
      unfold treeEntryMatchesBox at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
      exact ⟨⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩, h7.symm⟩
    have hP0_16 : box.B.lo = 16 → box.K.lo = 10 → box.d.lo = 4 → box.gCore.lo = 0 → box.gCore.hi = 3 → box.gTip.lo = 0 → box.gTip.hi = 0 → box.f.lo = 0 → box.f.hi = 2 →
        singlePocketCount D = 0 ∧ doublePocketCount D = 0 := fun hB hK hD h1 h2 h3 h4 h5 h6 => by
      have hAll := (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
        !(b.B.lo == 16 && b.K.lo == 10 && b.d.lo == 4 && b.gCore.lo == 0 && b.gCore.hi == 3 &&
          b.gTip.lo == 0 && b.gTip.hi == 0 && b.f.lo == 0 && b.f.hi == 2) ||
        (b.c1.lo == 0 && b.c1.hi == 0 && b.c2.lo == 0 && b.c2.hi == 0)) = true)
      have hAt := List.all_eq_true.mp hAll (spec, box) hMem
      simp only [hB, hK, hD, h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
      have hc1 := hp.2.2.2.2.2.2.2.1; have hc2 := hp.2.2.2.2.2.2.2.2.1; omega
    have hP1_16 : box.B.lo = 16 → box.K.lo = 10 → box.d.lo = 4 →
        (box.gTip.lo ≠ 0 ∨ box.gTip.hi ≠ 0) →
        singlePocketCount D = 1 ∧ doublePocketCount D = 0 := fun hB hK hD hgt => by
      have hAll := (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
        !(b.B.lo == 16 && b.K.lo == 10 && b.d.lo == 4 && (b.gTip.lo != 0 || b.gTip.hi != 0)) ||
        (b.c1.lo == 1 && b.c1.hi == 1 && b.c2.lo == 0 && b.c2.hi == 0)) = true)
      have hAt := List.all_eq_true.mp hAll (spec, box) hMem
      have hGTB : (box.gTip.lo != 0 || box.gTip.hi != 0) = true := by rcases hgt with h | h <;> simp [h]
      simp only [hB, hK, hD, hGTB, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
      have hc1 := hp.2.2.2.2.2.2.2.1; have hc2 := hp.2.2.2.2.2.2.2.2.1; omega
    have hP0_9 : box.B.lo = 16 → box.K.lo = 9 → box.d.lo = 5 →
        singlePocketCount D = 0 ∧ doublePocketCount D = 0 := fun hB hK hD => by
      have hAll := (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
        !(b.B.lo == 16 && b.K.lo == 9 && b.d.lo == 5) ||
        (b.c1.lo == 0 && b.c1.hi == 0 && b.c2.lo == 0 && b.c2.hi == 0)) = true)
      have hAt := List.all_eq_true.mp hAll (spec, box) hMem
      simp only [hB, hK, hD, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
      have hc1 := hp.2.2.2.2.2.2.2.1; have hc2 := hp.2.2.2.2.2.2.2.2.1; omega
    have hP0_17 : box.B.lo = 17 → box.K.lo = 9 → box.d.lo = 4 → box.gTip.lo = 0 → box.gTip.hi = 0 →
        singlePocketCount D = 0 ∧ doublePocketCount D = 0 := fun hB hK hD h1 h2 => by
      have hAll := (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
        !(b.B.lo == 17 && b.K.lo == 9 && b.d.lo == 4 && b.gTip.lo == 0 && b.gTip.hi == 0) ||
        (b.c1.lo == 0 && b.c1.hi == 0 && b.c2.lo == 0 && b.c2.hi == 0)) = true)
      have hAt := List.all_eq_true.mp hAll (spec, box) hMem
      simp only [hB, hK, hD, h1, h2, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
      have hc1 := hp.2.2.2.2.2.2.2.1; have hc2 := hp.2.2.2.2.2.2.2.2.1; omega
    have hP1_17 : box.B.lo = 17 → box.K.lo = 9 → box.d.lo = 4 →
        (box.gTip.lo ≠ 0 ∨ box.gTip.hi ≠ 0) →
        singlePocketCount D = 1 ∧ doublePocketCount D = 0 := fun hB hK hD hgt => by
      have hAll := (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
        !(b.B.lo == 17 && b.K.lo == 9 && b.d.lo == 4 && (b.gTip.lo != 0 || b.gTip.hi != 0)) ||
        (b.c1.lo == 1 && b.c1.hi == 1 && b.c2.lo == 0 && b.c2.hi == 0)) = true)
      have hAt := List.all_eq_true.mp hAll (spec, box) hMem
      have hGTB : (box.gTip.lo != 0 || box.gTip.hi != 0) = true := by rcases hgt with h | h <;> simp [h]
      simp only [hB, hK, hD, hGTB, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
      have hc1 := hp.2.2.2.2.2.2.2.1; have hc2 := hp.2.2.2.2.2.2.2.2.1; omega
    rcases hCases5 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 0 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_16 bL kL dL hBoxM'.1.1.1.1.1.1 hBoxM'.1.1.1.1.1.2 hBoxM'.1.1.1.1.2 hBoxM'.1.1.1.2 hBoxM'.1.1.2 hBoxM'.1.2
      exact hPack 10 4 0 hK hd hc1 hc2 rfl (Or.inl ⟨hd, hc1, hB, hK⟩) (fun _ => true)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 12 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_16 bL kL dL hBoxM'.1.1.1.1.1.1 hBoxM'.1.1.1.1.1.2 hBoxM'.1.1.1.1.2 hBoxM'.1.1.1.2 hBoxM'.1.1.2 hBoxM'.1.2
      exact hPack 10 4 0 hK hd hc1 hc2 rfl (Or.inl ⟨hd, hc1, hB, hK⟩) (fun _ => true)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 57 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP1_16 bL kL dL (Or.inl (by omega))
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      have hGC3 : maxCoreFanDegree D ≤ 3 := by omega
      have hGT3 : maxTipFanDegree D ≤ 3 := by omega
      exact hPack 10 4 1 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, Or.inl hF1, hGC3, hGT3⟩))))
        (fun sk => sk.dddEdgeNbrs.size == 1)
        (fun _ _ _ _ _ _ _ hm30' _ _ _ _ _ _ _ _ core hFc _ _ _ => by
          rw [← dddFaces_card_of_coreAlign hm30' core, hFc, hF1]; rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 63 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP1_16 bL kL dL (Or.inl (by omega))
      have hF2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
      have hGC3 : maxCoreFanDegree D ≤ 3 := by omega
      have hGT3 : maxTipFanDegree D ≤ 3 := by omega
      exact hPack 10 4 1 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, Or.inr hF2, hGC3, hGT3⟩))))
        (fun sk => sk.dddEdgeNbrs.size == 2)
        (fun _ _ _ _ _ _ _ hm30' _ _ _ _ _ _ _ _ core hFc _ _ _ => by
          rw [← dddFaces_card_of_coreAlign hm30' core, hFc, hF2]; rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 58 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP1_16 bL kL dL (Or.inl (by omega))
      have hF2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
      have hGC3 : maxCoreFanDegree D = 3 := by omega
      have hGT3 : maxTipFanDegree D ≤ 3 := by omega
      have hDeg56 := (DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar.k3HigherDEarDegBoundsEx_of_corePeel hCorePeel).md26_f2_g3_deg56
        D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hF2 (Or.inl hGC3) (by omega) hGT3
      exact hPack 10 4 1 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, Or.inr hF2, by omega, hGT3⟩))))
        (fun sk => sk.dddEdgeNbrs.size == 2 && (List.range sk.d).all fun z =>
          let deg := (skelDeepNbrs sk z).length; 5 ≤ deg && deg ≤ 6)
        (fun D' hT' _ sk _ _ _ hm30' hB' hd' hc1' hc2' he1' hq0' hGCEq hGTEq core hFc _ _ _ => by
          have hCl' := oooBoundaryEdges_empty_of_counts_zero D' hT' he1' hq0'
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
          refine ⟨by rw [← dddFaces_card_of_coreAlign hm30' core, hFc]; exact hF2, fun z hz => ?_⟩
          rw [← siteDegree_deep_eq_of_coreAlign hm30' hCl' core ⟨z, hz⟩]
          have hSD := (DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar.k3HigherDEarDegBoundsEx_of_corePeel hCorePeel).md26_f2_g3_deg56
            D' hT' hm30' (hB'.trans hB) (by omega) hd' hc1' hc2' he1' hq0'
            (hFc.trans hF2) (Or.inl (hGCEq.trans hGC3)) (by omega) (hGTEq ▸ hGT3)
          exact hSD _ (core.deepBij ⟨z, hz⟩).property)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 58 (by simp) 16 10 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP1_16 bL kL dL (Or.inl (by omega))
      have hF2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
      have hGC3 : maxCoreFanDegree D ≤ 3 := by omega
      have hGT3 : maxTipFanDegree D = 3 := by omega
      have hDeg56 := (DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar.k3HigherDEarDegBoundsEx_of_corePeel hCorePeel).md26_f2_g3_deg56
        D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hF2 (Or.inr hGT3) hGC3 (by omega)
      exact hPack 10 4 1 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, Or.inr hF2, hGC3, by omega⟩))))
        (fun sk => sk.dddEdgeNbrs.size == 2 && (List.range sk.d).all fun z =>
          let deg := (skelDeepNbrs sk z).length; 5 ≤ deg && deg ≤ 6)
        (fun D' hT' _ sk _ _ _ hm30' hB' hd' hc1' hc2' he1' hq0' hGCEq hGTEq core hFc _ _ _ => by
          have hCl' := oooBoundaryEdges_empty_of_counts_zero D' hT' he1' hq0'
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
          refine ⟨by rw [← dddFaces_card_of_coreAlign hm30' core, hFc]; exact hF2, fun z hz => ?_⟩
          rw [← siteDegree_deep_eq_of_coreAlign hm30' hCl' core ⟨z, hz⟩]
          have hSD := (DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar.k3HigherDEarDegBoundsEx_of_corePeel hCorePeel).md26_f2_g3_deg56
            D' hT' hm30' (hB'.trans hB) (by omega) hd' hc1' hc2' he1' hq0'
            (hFc.trans hF2) (Or.inr (hGTEq.trans hGT3)) (hGCEq ▸ hGC3) (by omega)
          exact hSD _ (core.deepBij ⟨z, hz⟩).property)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 24 (by simp) 16 9 5 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_9 bL kL dL
      have hF3 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3 := by omega
      exact hPack 9 5 0 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, hF3⟩)))
        (fun sk => sk.dddEdgeNbrs.size ≤ 3)
        (fun _ _ _ _ _ _ _ hm30' _ _ _ _ _ _ _ _ core hFc _ _ _ => by
          rw [← dddFaces_card_of_coreAlign hm30' core, hFc]; exact decide_eq_true hF3)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 25 (by simp) 16 9 5 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_9 bL kL dL
      have hF3 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3 := by omega
      exact hPack 9 5 0 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inl ⟨hd, hc1, hB, hK, hF3⟩)))
        (fun sk => sk.dddEdgeNbrs.size ≤ 3)
        (fun _ _ _ _ _ _ _ hm30' _ _ _ _ _ _ _ _ core hFc _ _ _ => by
          rw [← dddFaces_card_of_coreAlign hm30' core, hFc]; exact decide_eq_true hF3)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 39 (by simp) 17 9 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_17 bL kL dL hBoxM'.1.1.1.1.2 hBoxM'.1.1.1.2
      exact hPack 9 4 0 hK hd hc1 hc2 rfl (Or.inr (Or.inl ⟨hd, hc1, hB, hK⟩)) (fun _ => true)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 44 (by simp) 17 9 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP0_17 bL kL dL hBoxM'.1.1.1.1.2 hBoxM'.1.1.1.2
      exact hPack 9 4 0 hK hd hc1 hc2 rfl (Or.inr (Or.inl ⟨hd, hc1, hB, hK⟩)) (fun _ => true)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.2.2.2.2.1) (by decide)
    · have ⟨hB, hK, hd, bL, kL, dL⟩ := hBLo 59 (by simp) 17 9 4 (by native_decide)
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoxM'
      have ⟨hc1, hc2⟩ := hP1_17 bL kL dL (Or.inl (by omega))
      have hF2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
      have hGC3 : maxCoreFanDegree D ≤ 3 := by omega
      have hGT3 : maxTipFanDegree D ≤ 3 := by omega
      exact hPack 9 4 1 hK hd hc1 hc2 rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, hc1, hB, hK, hF2, hGC3, hGT3⟩))))
        (fun sk => sk.dddEdgeNbrs.size == 2)
        (fun _ _ _ _ _ _ _ hm30' _ _ _ _ _ _ _ _ core hFc _ _ _ => by
          rw [← dddFaces_card_of_coreAlign hm30' core, hFc, hF2]; rfl)
        (fun sd sb hSd hSb => (hCovUnp hSd hSb).2.2.2.2.2.2.2.2.2) (by decide)
  · -- Lower-D (`d ∈ {2, 3}`): catalog + `PartitionTree.SchemaThreeOuter` + exact same-`ptIdx` `isBothLong4444` twin swap
    obtain ⟨cat⟩ := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.k3TreeCatalog_all10_of_corePeel hCorePeel D hT hMem hInBox iCell e he hMatch hIdxLe hReal
    have hPtLt : cat.ptIdx < 64 := hIdxLe cat.ptIdx cat.hPtMem
    have hPtSz : cat.ptIdx < PartitionTree.ptreePayloads.size := by show cat.ptIdx < 64; exact hPtLt
    have hS := k3TreePTreeReal_sound (hReal cat.ptIdx cat.hPtMem) hPtSz rfl cat.hPtDec
    have hK0 : shellCount D = cat.b.dom.K := by have := hp.2.2.1; omega
    have hCov := cat.hCat
    obtain ⟨sid, skCat, sh, mir, hFindSkel⟩ : ∃ sid sk sh mir,
        DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findPTreeSkelCatalogMatch cat.b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
          some (sid, sk, sh, mir) := by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.checkPTreeCatalogCoversHShell at hCov
      cases hf : DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findPTreeSkelCatalogMatch cat.b (canonicalDihedralHShell D hT ha0 hK0 0 false) with
      | none => simp [hf] at hCov
      | some q => rcases q with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
    let hSkM := DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
    cases hSd : SkelBank00.skel_bank_2054.decode with
    | none =>
      exfalso; have := skelBank_all2054_wf_ok; unfold DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.checkSkelBankS3WF at this; simp [hSd] at this
    | some sd =>
      cases hSb : decodeSkelBankS3 sd with
      | none =>
        exfalso
        have hOk : (SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3).isSome = true := by
          native_decide
        rw [hSd, Option.bind_some, hSb] at hOk; cases hOk
      | some sb =>
        obtain ⟨hSkCatMem, hSidEq⟩ := findSkelBySid_mem hSkM.hFind
        have hSidIn : hSkM.sk.sid ∈ cat.b.dom.sids := hSidEq.symm ▸ hSkM.hSidInDom
        have hSbSome : (sb.find? #[Int.ofNat cat.b.dom.K, Int.ofNat cat.b.dom.d,
            Int.ofNat cat.b.dom.cSS, Int.ofNat hSkM.sk.sid]).isSome = true := by
          have h := all64_sids_in_skels_and_sb_ok; unfold checkAll64SidsInSkelsAndSB at h
          rw [hSd] at h; dsimp only [Option.bind] at h; rw [hSb] at h; dsimp only at h
          have hPi := List.all_eq_true.mp h cat.ptIdx (List.mem_range.mpr hPtLt)
          rw [Array.getElem?_eq_getElem hPtSz] at hPi
          dsimp only [Option.bind] at hPi
          rw [cat.hPtDec] at hPi
          exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hPi hSkM.sk.sid hSidIn)).2
        obtain ⟨sk, hSkFind⟩ := Option.isSome_iff_exists.mp hSbSome
        have hWF := skelBank_wf_of_find hSd hSb hSkFind
        have hAl := all64_skelBank_aligned_sound hSd hSb hPtLt cat.hPtDec hSkCatMem hSkFind
        have hBoxGMax (D1 : C30) (hm1 : D1.m = 30) (hB1 : D1.B = D.B) :
            (box.gCore.hi ≤ (cat.b.dom.gMax : Int) ∧ box.gTip.hi ≤ (cat.b.dom.gMax : Int)) ∨
            (D1.m = 30 ∧ gReqByB D1.B ≤ cat.b.dom.gMax) := by
          by_cases h47 : cat.ptIdx = 47
          · rcases cat.hGMax47 h47 with hL | ⟨_, hR⟩
            · exact Or.inl hL
            · exact Or.inr ⟨hm1, hB1 ▸ hR⟩
          · exact Or.inl (hS.2.2.2.2.1 h47)
        have hPts29 : cat.ptIdx ∈ ([23, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
            48, 49, 54, 47, 50, 51, 52, 53, 55, 56, 61, 62] : List Nat) := by
          have hSub : ∀ e' ∈ k3TreeSubBoxTable,
              e'.cellIdx ∈ [25, 26, 28, 70, 71] ∨
              e'.ptreeIdxs.all (fun pi =>
                ([23, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                  48, 49, 54, 47, 50, 51, 52, 53, 55, 56, 61, 62] : List Nat).contains pi) = true := by
            intro e' he'
            exact ((Bool.or_eq_true _ _).mp (List.all_eq_true.mp (by native_decide : k3TreeSubBoxTable.all (fun e'' =>
              ([25, 26, 28, 70, 71].contains e''.cellIdx) ||
              e''.ptreeIdxs.all (fun pi =>
                ([23, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                  48, 49, 54, 47, 50, 51, 52, 53, 55, 56, 61, 62] : List Nat).contains pi)) = true) e' he')).imp (by simp) id
          have hRow := (hSub e he).resolve_left h5
          have hIn := List.all_eq_true.mp hRow cat.ptIdx cat.hPtMem
          simpa using hIn
        have hD23Pair : cat.b.dom.d ≤ 3 ∧ checkD23CoreShape sk = true := by
          have h := all_d23_sids_coreShape_ok
          unfold checkAllD23SidsCoreShape at h
          have hB : SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 = some sb := by rw [hSd]; exact hSb
          rw [hB] at h; dsimp only at h
          have hPi := List.all_eq_true.mp h cat.ptIdx hPts29
          rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, cat.hPtDec] at hPi
          dsimp only at hPi
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hPi
          have hS := hPi.2 hSkM.sk.sid hSidIn
          rw [hSkFind] at hS
          exact ⟨hPi.1, hS⟩
        have hSK := skelBank_hdr_of_find hSd hSb hSkFind
        have hShape : checkD23CoreShape sk = true := hD23Pair.2
        have hD0Ex : ∃ (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
            (hm300 : D0.m = 30) (hB0 : D0.B = D.B) (hD0 : deepCount D0 = deepCount D)
            (hc10 : singlePocketCount D0 = singlePocketCount D)
            (hc20 : doublePocketCount D0 = doublePocketCount D)
            (he10 : singleEarCount D0 = 0) (hq00 : quadCapCount D0 = 0)
            (hPure0 : pureShellSites D = ∅ → pureShellSites D0 = ∅)
            (hZ0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D)
            (hMaxG0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D)
            (hClean0 : oooBoundaryEdges D0 = ∅)
            (hK0' : shellCount D0 = cat.b.dom.K) (sh0 : Nat),
            (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).toList = sk.hShell.toList := by
          cases hMir : hSkM.mirror with
          | false =>
            refine ⟨D, hT, ha0, hm30, rfl, rfl, rfl, rfl, he1_0, hq0_0, id, rfl, rfl, hClean, hK0, hSkM.shift, ?_⟩
            have hHS := hSkM.hHShell; rw [hMir] at hHS
            rw [hAl.1]; exact congrArg Array.toList hHS.symm
          | true =>
            obtain ⟨shR, _, hRMir⟩ := DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK0
            let D0 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D
            have hT0 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT
            have ha00 := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0
            have hK0' := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK0
            let sh0 := (shR + cat.b.dom.K - hSkM.shift % cat.b.dom.K) % cat.b.dom.K
            refine ⟨D0, hT0, ha00, hm30, DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_B D, DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_deepCount D,
              DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_singlePocketCount D,
              DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_doublePocketCount D,
              (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_singleEarCount true D hT).trans he1_0,
              (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_quadCapCount true D hT).trans hq0_0,
              fun hP => (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D).trans hP,
              DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_zeroFanCount D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D),
              DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_maxFanDegree D (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D),
              optReflectCover_oooBoundaryEdges_empty true D hT he1_0 hq0_0, hK0', sh0, ?_⟩
            have hHS := hSkM.hHShell; rw [hMir] at hHS
            rw [hAl.1, congrArg Array.toList hHS]
            apply List.ext_getElem (by
              simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
            intro j h1 h2
            have hj : j < cat.b.dom.K := by
              simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
            have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D0 hT0 ha00 hK0' sh0 false hj
            have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK0 hSkM.shift true hj
            have hRing := hRMir hSkM.shift ⟨j, hj⟩
            have hSz1 : (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).size = cat.b.dom.K := by
              simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
            have hSz2 : (canonicalDihedralHShell D hT ha0 hK0 hSkM.shift true).size = cat.b.dom.K := by
              simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
            change (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).toList[j]'h1 =
              (canonicalDihedralHShell D hT ha0 hK0 hSkM.shift true).toList[j]'h2
            rw [show (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).toList[j]'h1 =
                (canonicalDihedralHShell D0 hT0 ha00 hK0' sh0 false).getD j 0 by simp [Array.getD, hSz1, hj]]
            rw [show (canonicalDihedralHShell D hT ha0 hK0 hSkM.shift true).toList[j]'h2 =
                (canonicalDihedralHShell D hT ha0 hK0 hSkM.shift true).getD j 0 by simp [Array.getD, hSz2, hj]]
            rw [hL, hR, hRing]; exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D _
        obtain ⟨D0, hT0, ha00, hm300, hB0, hD0Eq, hc10, hc20, he10, hq00, hPure0, hZ0, hMaxG0, hClean0, hK0', sh0, hHS0⟩ := hD0Ex
        have hSkK0 : shellCount D0 = sk.K := hK0'.trans hSK.1.symm
        have hDEq0 : deepCount D0 = sk.d := by rw [hD0Eq]; have := hS.2.2.2.1; omega
        have hPockets : (sk.cSS = 0 → singlePocketCount D = 0 ∧ doublePocketCount D = 0) ∧
            (sk.cSS = 1 → singlePocketCount D = 1 ∧ doublePocketCount D = 0) := by
          have hC1P := hp.2.2.2.2.2.2.2.1; have hC2P := hp.2.2.2.2.2.2.2.2.1
          have hC0Chk := List.all_eq_true.mp (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
            !(b.d.lo ≤ 3) || ((b.gTip.lo == 0 && b.gTip.hi == 0) == (b.c1.lo == 0 && b.c1.hi == 0) &&
              b.c2.lo == 0 && b.c2.hi == 0 &&
              (b.gTip.lo == 0 || (b.c1.lo == 1 && b.c1.hi == 1)))) = true) (spec, box) hMem
          have hTabChk := List.all_eq_true.mp (by native_decide : k3TreeSubBoxTable.all (fun e' =>
            ([25, 26, 28, 70, 71].contains e'.cellIdx) ||
            e'.ptreeIdxs.all fun pi =>
              match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
              | some b' => b'.dom.cSS == (if e'.cellIdx == 129 then 1 else 0) &&
                  (e'.gTipLo == 0) == (b'.dom.cSS == 0) && (e'.gTipHi == 0) == (b'.dom.cSS == 0)
              | none => false) = true) e he
          have hGT0 : e.cellIdx = 129 → box.gTip.lo = 1 ∧ box.gTip.hi = 3 := fun h129 => by
            have hT129 := List.all_eq_true.mp (by native_decide : k3TreeSubBoxTable.all (fun e' =>
              e'.cellIdx != 129 || (e'.gTipLo == 1 && e'.gTipHi == 3)) = true) e he
            simp only [h129, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hT129
            unfold treeEntryMatchesBox at hMatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, g1⟩, g2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
            omega
          have hDLe3' : box.d.lo ≤ 3 := by
            have hS' := hS.2.2.2.1; have hD' := hD23Pair.1; omega
          have hB1 := (Bool.or_eq_true _ _).mp hC0Chk |>.resolve_left (by simp [hDLe3'])
          have hB2 := (Bool.or_eq_true _ _).mp hTabChk |>.resolve_left (by simp [h5])
          have hBP := List.all_eq_true.mp hB2 cat.ptIdx cat.hPtMem
          rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, cat.hPtDec] at hBP
          simp only [Bool.and_eq_true, beq_iff_eq] at hB1 hBP
          have hCSS_eq : sk.cSS = cat.b.dom.cSS := hSK.2.2.1
          have hBoxGT : box.gTip.lo = e.gTipLo ∧ box.gTip.hi = e.gTipHi := by
            unfold treeEntryMatchesBox at hMatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, g1⟩, g2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
            exact ⟨g1.symm, g2.symm⟩
          constructor
          · intro h0
            have hc0' : cat.b.dom.cSS = 0 := by omega
            have hGTZ : box.gTip.lo = 0 ∧ box.gTip.hi = 0 := by
              have e1 : e.gTipLo = 0 := by simp [hc0'] at hBP; exact hBP.1.2
              have e2 : e.gTipHi = 0 := by simp [hc0'] at hBP; exact hBP.2
              omega
            have hC1Z : box.c1.lo = 0 ∧ box.c1.hi = 0 := by
              have := hB1.1.1.1; simp [hGTZ.1, hGTZ.2] at this; exact this
            exact ⟨by omega, by omega⟩
          · intro h1
            have hc1' : cat.b.dom.cSS = 1 := by omega
            have h129 : e.cellIdx = 129 := by
              by_contra hNe; have := hBP.1.1; simp [hNe] at this; omega
            have ⟨gl, gh⟩ := hGT0 h129
            have hC1O : box.c1.lo = 1 ∧ box.c1.hi = 1 := by
              have := hB1.2; simp [gl] at this; exact this
            exact ⟨by omega, by omega⟩
        have hPure0OfCSS0 (h0 : sk.cSS = 0) : pureShellSites D0 = ∅ :=
          hPure0 (by
            have ⟨hc1z, hc2z⟩ := hPockets.1 h0
            have hPE := DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.pureShellSites_optReflect_empty_of_pockets_zero
              D hT hm30 hc1z hc2z false
            simpa [optReflectCover] using hPE)
        -- Dispatch `d = 2`, `d = 3 cSS = 1`, `d = 3 cSS = 0 f = 1`, and `d = 3 cSS = 0 f = 0` (with twin swap!)
        unfold checkD23CoreShape at hShape
        by_cases hd2 : sk.d = 2
        · simp only [hd2, beq_self_eq_true, ↓reduceIte] at hShape
          have h0 : sk.cSS = 0 := by
            unfold checkD2Core at hShape; dsimp only at hShape
            cases hps : (List.range sk.K).filter (fun i => sk.hShell.toList.getD i 0 == 4) with
            | nil => rw [hps] at hShape; cases hShape
            | cons a tl => cases tl with
              | nil => rw [hps] at hShape; cases hShape
              | cons b tl2 => cases tl2 with
                | cons _ _ => rw [hps] at hShape; cases hShape
                | nil => rw [hps] at hShape; simp only [Bool.and_eq_true, beq_iff_eq] at hShape; exact hShape.1.1.1.1.1.1.1.1.2
          have hHS0' : (canonicalDihedralHShell D0 hT0 ha00 hSkK0 sh0 false).toList = sk.hShell.toList := by
            have hgen : ∀ (k1 k2 : Nat) (hk1 : shellCount D0 = k1) (hk2 : shellCount D0 = k2), k1 = k2 →
                canonicalDihedralHShell D0 hT0 ha00 hk1 sh0 false = canonicalDihedralHShell D0 hT0 ha00 hk2 sh0 false := by
              rintro k1 _ hk1 hk2 rfl; rfl
            rw [hgen _ _ hSkK0 hK0' hSK.1]; exact hHS0
          exact ⟨{
            D' := D0, hT' := hT0, ha0' := ha00, hm30' := hm300, hB' := hB0, hD' := hD0Eq,
            hc1' := hc10, hc2' := hc20, he1' := he10.trans he1_0.symm, hq0' := hq00.trans hq0_0.symm,
            hPure' := hPure0, hZ' := hZ0, hMaxG' := hMaxG0, hClean' := hClean0, ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
            b := cat.b, hPtDec := cat.hPtDec, hBoxGMax := hBoxGMax D0 hm300 hB0,
            sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := hSkM.sk.sid, hSidDom := hSidIn,
            skCat := hSkM.sk, hSkCatFind := hSidEq.symm ▸ hSkM.hFind, sk := sk, hSkFind := hSkFind, shSk := sh0,
            hWF := hWF, hSkK := hSkK0,
            core := d2_coreAlign_of_hShell D0 hT0 ha00 hm300 (hPure0OfCSS0 h0) hClean0
              (by rw [hDEq0, hd2]) sk hWF hShape hSkK0 sh0 hHS0' }⟩
        · have hd3 : sk.d = 3 := by
            simp only [beq_false_of_ne hd2, Bool.false_eq_true, ↓reduceIte] at hShape
            by_contra hne; simp [beq_false_of_ne hne] at hShape
          simp only [hd3, beq_self_eq_true, ↓reduceIte] at hShape
          have hHS0' : (canonicalDihedralHShell D0 hT0 ha00 hSkK0 sh0 false).toList = sk.hShell.toList := by
            have hgen : ∀ (k1 k2 : Nat) (hk1 : shellCount D0 = k1) (hk2 : shellCount D0 = k2), k1 = k2 →
                canonicalDihedralHShell D0 hT0 ha00 hk1 sh0 false = canonicalDihedralHShell D0 hT0 ha00 hk2 sh0 false := by
              rintro k1 _ hk1 hk2 rfl; rfl
            rw [hgen _ _ hSkK0 hK0' hSK.1]; exact hHS0
          by_cases hc1 : sk.cSS = 1
          · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hShape
            have ⟨hc1v, hc2v⟩ := hPockets.2 hc1
            exact ⟨{
              D' := D0, hT' := hT0, ha0' := ha00, hm30' := hm300, hB' := hB0, hD' := hD0Eq,
              hc1' := hc10, hc2' := hc20, he1' := he10.trans he1_0.symm, hq0' := hq00.trans hq0_0.symm,
              hPure' := hPure0, hZ' := hZ0, hMaxG' := hMaxG0, hClean' := hClean0, ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
              b := cat.b, hPtDec := cat.hPtDec, hBoxGMax := hBoxGMax D0 hm300 hB0,
              sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := hSkM.sk.sid, hSidDom := hSidIn,
              skCat := hSkM.sk, hSkCatFind := hSidEq.symm ▸ hSkM.hFind, sk := sk, hSkFind := hSkFind, shSk := sh0,
              hWF := hWF, hSkK := hSkK0,
              core := d3_cSS1_coreAlign_of_hShell D0 hT0 ha00 hm300 hClean0
                (by rw [hDEq0, hd3]) (hc10.trans hc1v) (hc20.trans hc2v) sk hWF hShape hSkK0 sh0 hHS0' }⟩
          · have hc0 : sk.cSS = 0 := by have := (skelS3WFProps_of_check hWF).hCSS1; omega
            simp only [hc0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hShape
            by_cases hddd0 : sk.dddEdgeNbrs.size = 0
            · simp only [hddd0, beq_self_eq_true, ↓reduceIte] at hShape
              by_cases hBL : isBothLong4444 sk = true
              · -- Exact same-`ptIdx` `isBothLong4444` twin swap
                have hPt5 : cat.ptIdx ∈ ([20, 26, 33, 48, 54] : List Nat) := by
                  have hF0Ok : (match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
                      | none => false
                      | some sb' =>
                        ([20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                          48, 49, 54, 47, 50, 51, 52, 53, 55, 56] : List Nat).all (fun pi =>
                          match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
                          | some b' => b'.dom.sids.all fun s =>
                              match sb'.find? #[Int.ofNat b'.dom.K, 3, 0, Int.ofNat s] with
                              | some sk' => !(sk'.dddEdgeNbrs.size == 0 && isBothLong4444 sk') ||
                                  ([20, 26, 33, 48, 54].contains pi)
                              | none => false
                          | none => false)) = true := by native_decide
                  rw [hSd, Option.bind_some, hSb] at hF0Ok; dsimp only at hF0Ok
                  have hM : cat.ptIdx ∈ ([20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                      48, 49, 54, 47, 50, 51, 52, 53, 55, 56] : List Nat) := by
                    have hChkM : ([23, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                        48, 49, 54, 47, 50, 51, 52, 53, 55, 56, 61, 62] : List Nat).all (fun pi =>
                        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
                        | some b' => !(b'.dom.d == 3 && b'.dom.cSS == 0) ||
                            ([20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
                              48, 49, 54, 47, 50, 51, 52, 53, 55, 56] : List Nat).contains pi
                        | none => false) = true := by native_decide
                    have hAtM := List.all_eq_true.mp hChkM cat.ptIdx hPts29
                    rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, cat.hPtDec] at hAtM
                    have hDC : cat.b.dom.d = 3 ∧ cat.b.dom.cSS = 0 := ⟨by rw [← hSK.2.1, hd3], by rw [← hSK.2.2.1, hc0]⟩
                    simpa [hDC.1, hDC.2] using hAtM
                  have hAt := List.all_eq_true.mp hF0Ok cat.ptIdx hM
                  rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, cat.hPtDec] at hAt
                  have hSAt := List.all_eq_true.mp hAt hSkM.sk.sid hSidIn
                  rw [show sb.find? #[Int.ofNat cat.b.dom.K, 3, 0, Int.ofNat hSkM.sk.sid] = some sk by
                    rwa [← hSK.2.1, ← hSK.2.2.1, hd3, hc0] at hSkFind] at hSAt
                  simpa [hddd0, hBL] using hSAt
                have hStruct := bothLong4444_struct_ok; unfold checkBothLong4444Struct at hStruct
                rw [hSd] at hStruct; dsimp only [Option.bind] at hStruct; rw [hSb] at hStruct
                dsimp only [Bind.bind, Option.bind] at hStruct
                have hSP := List.all_eq_true.mp hStruct cat.ptIdx hPt5
                rw [show PartitionTree.ptreePayloads[cat.ptIdx]? = some (PartitionTree.ptreePayloads[cat.ptIdx]'hPtSz)
                  from Array.getElem?_eq_getElem hPtSz] at hSP
                dsimp only [Option.bind] at hSP; rw [cat.hPtDec] at hSP
                have hSS := List.all_eq_true.mp hSP hSkM.sk.sid hSidIn
                have hF30 : sb.find? #[Int.ofNat cat.b.dom.K, 3, 0, Int.ofNat hSkM.sk.sid] = some sk := by
                  rwa [← hSK.2.1, ← hSK.2.2.1, hd3, hc0] at hSkFind
                rw [hF30] at hSS
                simp only [hddd0, hBL, beq_self_eq_true, Bool.and_self, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSS
                have h34 : ∀ i < sk.K, sk.hShell.toList.getD i 0 = 3 ∨ sk.hShell.toList.getD i 0 = 4 := fun i hi => by
                  have hL : i < sk.hShell.toList.length := by rw [Array.length_toList, (skelS3WFProps_of_check hWF).hHSz]; exact hi
                  have h := List.all_eq_true.mp hSS.1 _ (List.getElem_mem hL)
                  simp only [Bool.or_eq_true, beq_iff_eq] at h
                  simp only [List.getD, List.getElem?_eq_getElem hL, Option.getD_some]
                  exact h
                have hH4 := hSS.2
                generalize hFilt : (List.range cat.b.dom.K).filter (fun i => sk.hShell.toList.getD i 0 == 4) = ps at hH4
                match ps with
                | [p0, p1, p2, p3] =>
                  have hD0_f0 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D0).card = 0 := by
                    have hSum : (sk.hShell.toList.map (· - 3)).sum = 4 := by
                      have hLenK : sk.hShell.toList.length = cat.b.dom.K := by
                        rw [Array.length_toList, (skelS3WFProps_of_check hWF).hHSz, hSK.1]
                      have hEq : (sk.hShell.toList.map (· - 3)).sum =
                          ((List.range cat.b.dom.K).map fun i => if sk.hShell.toList.getD i 0 == 4 then 1 else 0).sum := by
                        congr 1; apply List.ext_getElem (by simp [hLenK])
                        intro i h1 h2; have hi : i < cat.b.dom.K := by simpa using h2
                        simp only [List.getElem_map, List.getElem_range]
                        have hL : i < sk.hShell.toList.length := hLenK.symm ▸ hi
                        rcases h34 i (hSK.1.symm ▸ hi) with h3 | h4
                        · simp only [List.getD, List.getElem?_eq_getElem hL, Option.getD_some] at h3 ⊢
                          rw [h3]; rfl
                        · simp only [List.getD, List.getElem?_eq_getElem hL, Option.getD_some] at h4 ⊢
                          rw [h4]; rfl
                      rw [hEq]
                      have hCnt : ∀ (L : List Nat) (p : Nat → Bool),
                          (L.map fun i => if p i then 1 else 0).sum = (L.filter p).length := fun L p => by
                        induction L with
                        | nil => simp
                        | cons x xs ih =>
                          rw [List.map_cons, List.sum_cons, List.filter_cons]
                          by_cases hx : p x <;> simp [hx, ih]; omega
                      rw [hCnt, hFilt]; rfl
                    have h := (DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.d3_dddFaces_card_of_hShell D0 hT0 ha00 hm300 (hPure0OfCSS0 hc0) hClean0 (by rw [hDEq0, hd3]) hK0' sh0 hHS0).2
                    omega
                  have hDich := d3_f0_arc_mid_dichotomy D0 hT0 ha00 hm300 (hPure0OfCSS0 hc0) hClean0
                    (by rw [hDEq0, hd3]) hD0_f0 hSkK0 sh0 (by rw [Array.length_toList, (skelS3WFProps_of_check hWF).hHSz])
                    hHS0' h34 (by rwa [hSK.1])
                  -- Helper invoking `d3_f0_coreAlign_of_hShell` on `(D1, sk', sh1)` for the twin `sid'`.
                  have hSwapToTwin :
                      (∀ i : Fin sk.K, ((p0 ≤ i.val && i.val < p1) || (p2 ≤ i.val && i.val < p3)) = true →
                        ∀ (f : D0.Face) (z : Fin D0.m), f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D0 → z ∈ DeepSites D0 →
                          cRing D0 hT0 ha00 hSkK0 sh0 i ∈ f.val →
                          cRing D0 hT0 ha00 hSkK0 sh0 ⟨(i.val + 1) % sk.K, Nat.mod_lt _ (hSkK0 ▸ shellCount_pos_of_residual D0 hT0)⟩ ∈ f.val →
                          z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D0 z = 2) →
                      Nonempty (K3TrueCoreWitness D hT box e) := fun h02Mid => by
                    have hTw := bothLong4444_twin_samePt_ok; unfold checkBothLong4444TwinSamePt at hTw
                    rw [hSd] at hTw; dsimp only [Option.bind] at hTw; rw [hSb] at hTw; dsimp only at hTw
                    have hTP := List.all_eq_true.mp hTw cat.ptIdx hPt5
                    rw [Array.getElem?_eq_getElem hPtSz] at hTP; dsimp only [Option.bind] at hTP; rw [cat.hPtDec] at hTP
                    have hTS := List.all_eq_true.mp hTP hSkM.sk.sid hSidIn
                    rw [hF30] at hTS
                    simp only [hddd0, hBL, beq_self_eq_true, Bool.and_self, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, hFilt] at hTS
                    obtain ⟨sid', hSid'Dom, hTwOk⟩ := List.any_eq_true.mp hTS
                    cases hF' : sb.find? #[Int.ofNat cat.b.dom.K, 3, 0, Int.ofNat sid'] with
                    | none => rw [hF'] at hTwOk; cases hTwOk
                    | some sk' =>
                      rw [hF'] at hTwOk; simp only [Bool.and_eq_true] at hTwOk
                      obtain ⟨⟨s', m'⟩, _, hSMOk⟩ := List.any_eq_true.mp hTwOk.2
                      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hSMOk
                      have hWF' := skelBank_wf_of_find hSd hSb hF'
                      have hSK' := skelBank_hdr_of_find hSd hSb hF'
                      obtain ⟨skCat', hSkCat'⟩ := findSkelBySid_some_of_dom hPtLt cat.hPtDec hSid'Dom
                      let D1 := optReflectCover m' D0
                      have hT1 := optReflect_residualTarget m' D0 hT0
                      have ha01 := optReflect_attachedLeafCount m' D0 hT0 ha00
                      have hK1 : shellCount D1 = cat.b.dom.K := by
                        cases m' <;> [exact hK0'; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D0).trans hK0']
                      have hSkK1 : shellCount D1 = sk'.K := hK1.trans hSK'.1.symm
                      have hMidAndSh := bothLong4444_swap_hMid D0 hT0 ha00 hClean0 hK0' sh0
                        hWF hWF' hSK.1 hSK'.1 hHS0 hSMOk.1 hSMOk.2 h02Mid
                      obtain ⟨sh1, hHS1', hMid1⟩ := hMidAndSh
                      exact ⟨{
                        D' := D1, hT' := hT1, ha0' := ha01,
                        hm30' := (optReflectCover_m m' D0).trans hm300,
                        hB' := (optReflectCover_B m' D0).trans hB0,
                        hD' := (optReflectCover_deepCount m' D0).trans hD0Eq,
                        hc1' := (optReflectCover_singlePocketCount m' D0).trans hc10,
                        hc2' := (optReflectCover_doublePocketCount m' D0).trans hc20,
                        he1' := ((DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_singleEarCount m' D0 hT0).trans he10).trans he1_0.symm,
                        hq0' := ((DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.optReflectCover_quadCapCount m' D0 hT0).trans hq00).trans hq0_0.symm,
                        hPure' := fun hP => by cases m' <;> [exact hPure0 hP; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D0).trans (hPure0 hP)],
                        hZ' := (show DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D1 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount D0 by
                          cases m' <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_zeroFanCount D0 (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D0)]).trans hZ0,
                        hMaxG' := (show DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D1 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D0 by
                          cases m' <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_maxFanDegree D0 (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D0)]).trans hMaxG0,
                        hClean' := optReflectCover_oooBoundaryEdges_empty m' D0 hT0 he10 hq00,
                        ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
                        b := cat.b, hPtDec := cat.hPtDec,
                        hBoxGMax := hBoxGMax D1 ((optReflectCover_m m' D0).trans hm300) ((optReflectCover_B m' D0).trans hB0),
                        sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := sid', hSidDom := hSid'Dom,
                        skCat := skCat', hSkCatFind := hSkCat', sk := sk',
                        hSkFind := by rwa [show cat.b.dom.d = 3 by rw [← hSK.2.1, hd3],
                          show cat.b.dom.cSS = 0 by rw [← hSK.2.2.1, hc0]],
                        shSk := sh1, hWF := hWF', hSkK := hSkK1,
                        core := d3_f0_coreAlign_of_hShell D1 hT1 ha01 ((optReflectCover_m m' D0).trans hm300)
                          (by cases m' <;> [exact hPure0OfCSS0 hc0; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D0).trans (hPure0OfCSS0 hc0)])
                          (optReflectCover_oooBoundaryEdges_empty m' D0 hT0 he10 hq00)
                          (by rw [(optReflectCover_deepCount m' D0), hDEq0, hd3])
                          sk' hWF' hTwOk.1 hSkK1 sh1 hHS1' hMid1 }⟩
                  rcases hDich with hNot02Mid | h02Mid
                  · exact ⟨{
                      D' := D0, hT' := hT0, ha0' := ha00, hm30' := hm300, hB' := hB0, hD' := hD0Eq,
                      hc1' := hc10, hc2' := hc20, he1' := he10.trans he1_0.symm, hq0' := hq00.trans hq0_0.symm,
                      hPure' := hPure0, hZ' := hZ0, hMaxG' := hMaxG0, hClean' := hClean0, ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
                      b := cat.b, hPtDec := cat.hPtDec, hBoxGMax := hBoxGMax D0 hm300 hB0,
                      sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := hSkM.sk.sid, hSidDom := hSidIn,
                      skCat := hSkM.sk, hSkCatFind := hSidEq.symm ▸ hSkM.hFind, sk := sk, hSkFind := hSkFind, shSk := sh0,
                      hWF := hWF, hSkK := hSkK0,
                      core := d3_f0_coreAlign_of_hShell D0 hT0 ha00 hm300 (hPure0OfCSS0 hc0) hClean0
                        (by rw [hDEq0, hd3]) sk hWF hShape hSkK0 sh0 hHS0' (fun _ i hI1 =>
                          hNot02Mid i (by
                            have h := List.all_eq_true.mp hH4 i.val (List.mem_range.mpr (by omega))
                            rw [hI1] at h
                            simp only [beq_self_eq_true, Bool.true_beq, Bool.not_eq_true'] at h
                            simpa [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                              decide_eq_false_iff_not, not_le, not_lt] using h)) }⟩
                  · exact hSwapToTwin h02Mid
                | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hH4
              · exact ⟨{
                  D' := D0, hT' := hT0, ha0' := ha00, hm30' := hm300, hB' := hB0, hD' := hD0Eq,
                  hc1' := hc10, hc2' := hc20, he1' := he10.trans he1_0.symm, hq0' := hq00.trans hq0_0.symm,
                  hPure' := hPure0, hZ' := hZ0, hMaxG' := hMaxG0, hClean' := hClean0, ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
                  b := cat.b, hPtDec := cat.hPtDec, hBoxGMax := hBoxGMax D0 hm300 hB0,
                  sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := hSkM.sk.sid, hSidDom := hSidIn,
                  skCat := hSkM.sk, hSkCatFind := hSidEq.symm ▸ hSkM.hFind, sk := sk, hSkFind := hSkFind, shSk := sh0,
                  hWF := hWF, hSkK := hSkK0,
                  core := d3_f0_coreAlign_of_hShell D0 hT0 ha00 hm300 (hPure0OfCSS0 hc0) hClean0
                    (by rw [hDEq0, hd3]) sk hWF hShape hSkK0 sh0 hHS0' (fun h => absurd h hBL) }⟩
            · simp only [beq_false_of_ne hddd0, Bool.false_eq_true, ↓reduceIte] at hShape
              exact ⟨{
                D' := D0, hT' := hT0, ha0' := ha00, hm30' := hm300, hB' := hB0, hD' := hD0Eq,
                hc1' := hc10, hc2' := hc20, he1' := he10.trans he1_0.symm, hq0' := hq00.trans hq0_0.symm,
                hPure' := hPure0, hZ' := hZ0, hMaxG' := hMaxG0, hClean' := hClean0, ptIdx := cat.ptIdx, hPtMem := cat.hPtMem, hPtLt := hPtLt,
                b := cat.b, hPtDec := cat.hPtDec, hBoxGMax := hBoxGMax D0 hm300 hB0,
                sd := sd, sb := sb, hSd := hSd, hSb := hSb, sid := hSkM.sk.sid, hSidDom := hSidIn,
                skCat := hSkM.sk, hSkCatFind := hSidEq.symm ▸ hSkM.hFind, sk := sk, hSkFind := hSkFind, shSk := sh0,
                hWF := hWF, hSkK := hSkK0,
                core := d3_f1_coreAlign_of_hShell D0 hT0 ha00 hm300 (hPure0OfCSS0 hc0) hClean0
                  (by rw [hDEq0, hd3]) sk hWF hShape hSkK0 sh0 hHS0' }⟩

/-! ## Section 6: Master `refuteK3Tree_complete` Theorem (Exact `KernelDispatch.refuteK3Tree` Signature) -/

private lemma findDih02Pres_sound {K : Nat} {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (h : findDih02Pres K hS w ohS ow = some (s, m)) :
    checkDih02PresAt K hS w ohS ow s m = true :=
  (List.find?_eq_some_iff_append.mp h).1

private lemma findDihAt_sound {K : Nat} {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (h : DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.findDihAt K hS w ohS ow = some (s, m)) :
    DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.checkDihAtEq hS w ohS ow s m = true :=
  (List.find?_eq_some_iff_append.mp h).1

private lemma mod_add_mod_cyc' {K a b : Nat} : (a + b % K) % K = (a + b) % K := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma rotateWordLeft_perm' (k : Nat) (w : List Nat) (hw : 0 < w.length) :
    (rotateWordLeft k w).Perm w := by
  let rot1 (xs : List Nat) : List Nat :=
    (List.range xs.length).map fun i => xs.getD ((i + 1) % xs.length) 0
  have hPerm1 : ∀ xs : List Nat, (rot1 xs).Perm xs := fun xs => by
    cases xs with
    | nil => simp [rot1]
    | cons a tl =>
      have hEq : rot1 (a :: tl) = tl ++ [a] := by
        apply List.ext_getElem (by simp [rot1])
        intro i h1 h2
        have hi : i < tl.length + 1 := by simpa [rot1] using h1
        simp only [rot1, List.getElem_map, List.getElem_range, List.length_cons]
        by_cases hc : i < tl.length
        · rw [Nat.mod_eq_of_lt (by omega : i + 1 < tl.length + 1), List.getElem_append_left hc]
          simp [List.getD, hc]
        · have hi' : i = tl.length := by omega
          subst hi'
          simp [Nat.mod_self, List.getD]
      rw [hEq]; exact List.perm_append_singleton a tl
  have hRotEq : ∀ n xs, 0 < xs.length →
      rotateWordLeft n xs = (rot1^[n]) xs := fun n => by
    induction n with
    | zero =>
      intro xs _
      apply List.ext_getElem (by simp [rotateWordLeft_length])
      intro i h1 h2
      have hi : i < xs.length := h2
      have hG := rotateWordLeft_getD 0 xs hi 0
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hi, List.getD, List.getElem?_eq_getElem hi,
        Option.getD_some] at hG
      simpa [List.getD, h1, h2] using hG
    | succ n ih =>
      intro xs hxs
      rw [Function.iterate_succ_apply', ← ih xs hxs]
      apply List.ext_getElem (by simp [rot1, rotateWordLeft_length])
      intro i h1 h2
      have hi : i < xs.length := by simpa [rot1, rotateWordLeft_length] using h1
      have hLen : (rotateWordLeft n xs).length = xs.length := rotateWordLeft_length n xs
      have hL : (rotateWordLeft (n + 1) xs).getD i 0 = xs.getD ((n + 1 + i) % xs.length) 0 :=
        rotateWordLeft_getD (n + 1) xs hi 0
      have hR : (rot1 (rotateWordLeft n xs)).getD i 0 = xs.getD ((n + (i + 1) % xs.length) % xs.length) 0 := by
        simp only [rot1, hLen, List.getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some]
        exact rotateWordLeft_getD n xs (Nat.mod_lt _ hxs) 0
      have hIdx : (n + (i + 1) % xs.length) % xs.length = (n + 1 + i) % xs.length := by
        rw [mod_add_mod_cyc']; congr 1; omega
      have hEq : (rotateWordLeft (n + 1) xs).getD i 0 = (rot1 (rotateWordLeft n xs)).getD i 0 :=
        hL.trans (by rw [← hIdx]; exact hR.symm)
      simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at hEq
      exact hEq
  rw [hRotEq k w hw]
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hPerm1 _).trans ih

private lemma hPi_add_real' (den x y : Int) :
    (if x + y == 0 then (0 : ℝ) else ((x + y : Int) : ℝ) / (den : ℝ) * Real.pi) =
    (if x == 0 then 0 else (x : ℝ) / (den : ℝ) * Real.pi) +
    (if y == 0 then 0 else (y : ℝ) / (den : ℝ) * Real.pi) := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  by_cases hxy : x + y = 0
  · have hy' : y = -x := by omega
    subst hy'
    simp only [add_neg_cancel, beq_self_eq_true, ↓reduceIte, hx, neg_eq_zero,
      beq_iff_eq, Int.cast_neg, neg_div]
    ring
  · simp only [hx, hy, hxy, beq_iff_eq, ↓reduceIte]; push_cast; ring

private lemma resolveRef_inv' (bun : DPBundleS3)
    (btUniv : Array (Array V301 × Array E301 × Array V301))
    (P : BndTableS3 → Prop) (refs : List DPTableRefS3)
    (a0 a1 : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (h0 : ∀ r ∈ a0, P r.1)
    (hRef : ∀ ref ∈ refs, ∀ pa' lxa' lea' p1a' p2a',
      let bt := bun.baseTables.getD ref.bid default
      let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
      P (NativeKernel.VoronoiK3Leaves.mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'))
    (h : forIn (m := Option) refs a0 (fun ref res => do
      if bun.baseTables.size ≤ ref.bid then none
      else
        let bt := bun.baseTables.getD ref.bid default
        let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
        let pa' ← NativeKernel.VoronoiK3.applySparseDelta bt.p ref.sp
        let lxa' ← NativeKernel.VoronoiK3.applySparseDelta bt.lx ref.slx
        let lea' ← NativeKernel.VoronoiK3.applySparseDelta bt.le ref.sle
        let p1a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p1 ref.sp1
        let p2a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p2 ref.sp2
        let tb := NativeKernel.VoronoiK3Leaves.mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'
        let mt : NativeKernel.VoronoiK3.MotherPriceTable := ⟨bt.L, bt.p, bt.lx, bt.le, bt.p1, bt.p2, #[]⟩
        let df : NativeKernel.VoronoiK3.PriceTableDiff := ⟨ref.dL, ref.sp, ref.slx, ref.sle, ref.sp1, ref.sp2, []⟩
        pure (ForInStep.yield (res ++ [(tb, ref.bid, df, mt)]))) = some a1) :
    (∀ r ∈ a1, P r.1) ∧ (a0 ≠ [] ∨ refs ≠ [] → a1 ≠ []) := by
  induction refs generalizing a0 with
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨h0, fun hne => hne.resolve_right (by simp)⟩
  | cons ref rs ih =>
    simp only [List.forIn_cons, Bind.bind, Option.bind] at h
    by_cases hsz : bun.baseTables.size ≤ ref.bid
    · simp only [hsz, ↓reduceIte] at h; cases h
    · simp only [hsz, ↓reduceIte] at h
      cases hp : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p ref.sp with
      | none => rw [hp] at h; cases h
      | some pa' => rw [hp] at h; dsimp only at h; cases hlx : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).lx ref.slx with
        | none => rw [hlx] at h; cases h
        | some lxa' => rw [hlx] at h; dsimp only at h; cases hle : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).le ref.sle with
          | none => rw [hle] at h; cases h
          | some lea' => rw [hle] at h; dsimp only at h; cases hp1 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p1 ref.sp1 with
            | none => rw [hp1] at h; cases h
            | some p1a' => rw [hp1] at h; dsimp only at h; cases hp2 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p2 ref.sp2 with
              | none => rw [hp2] at h; cases h
              | some p2a' =>
                rw [hp2] at h; dsimp only at h
                have hNext := ih _ (fun r hr => by
                  rcases List.mem_append.mp hr with hl | hrr
                  · exact h0 r hl
                  · rcases List.mem_singleton.mp hrr with rfl
                    exact hRef ref List.mem_cons_self pa' lxa' lea' p1a' p2a')
                  (fun rf hrf => hRef rf (List.mem_cons_of_mem _ hrf)) h
                exact ⟨hNext.1, fun _ => hNext.2 (Or.inl (by simp))⟩

/-- Engine-0 outcome exclusion exposing `modeId = 0 ∨ modeId = 1` directly to `hAlign`. -/
private theorem schema3BoundOutcome_engine0_excluded_of_mode
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hBHPos : dom.regime = .bh → ∀ i < dom.K, 1 ≤ word.getD i 0)
    (hMode01 : ∀ r ∈ resolved, r.1.modeId = 0 ∨ r.1.modeId = 1)
    (outcome : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.Schema3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (_hM : modeId = 0 ∨ modeId = 1) (isZMode : Bool) (path : Nat → Nat × Nat),
      (∀ t, path t ∈ statesForModeS3 isZMode modeId dom.gMax) →
      (∀ t < sk.K, (path t).1 = word.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId dom.gMax (path t)) →
      DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.SkelS3CoverAlign D hT ha0 sk modeId dom.gMax isZMode word path mirror) :
    False := by
  have hKPos : 0 < dom.K := by omega
  have hSkKPos : 0 < sk.K := hSkK ▸ hKPos
  cases outcome with
  | ofWordIn _ _ hDenPos hNotEar isZMode hIsZ hNotAll hDenR faceB bndB finPool hFB hBB hFC hBC tb bid df mt hMem
      plIn hWfIn hExtFin v hvNeg hEval =>
    have hTbDen : tb.den = bun.den := hDenR (tb, bid, df, mt) hMem
    have hTbDenPos : 0 < tb.den := hTbDen.symm ▸ hDenPos
    have hOk0 : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TBS3Ok tb
        { modeId := tb.modeId, den := bun.den, collectOnly := false, tb := tb,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
      ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
    have hSp := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := isZMode) hOk0 hGMaxB
    set res := NativeKernel.VoronoiK3Leaves.buildDPGraphS3 sk dom.gMax isZMode
      { modeId := tb.modeId, den := bun.den, collectOnly := false, tb := tb,
        coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
    have hWLo : !isZMode = true → ∀ i < sk.K, 1 ≤ word.getD i 0 := fun hZ i hi => by
      cases hr : dom.regime with
      | z => simp [hIsZ, hr] at hZ
      | bh => exact hBHPos hr i (by omega)
      | all => exact absurd hr hNotAll
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists hSkKPos (hSkK.symm ▸ hWLen) hWSum (fun i hi => hWLe i (by omega)) hWLo
    have hM01Tb := hMode01 (tb, bid, df, mt) hMem
    have hAlign0 := hAlign tb.modeId hM01Tb isZMode path hPMem hPFst hPNxt
    have hNotE : (mkSkelMetaS3 sk tb.modeId).isEar = false := by
      rcases hM01Tb with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have hFixFin := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hSp.2.2.2.1
    have hNodeEx : ∀ t < sk.K, ∃ tm, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some tm ∧
        let ie := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.nodeIntEmits (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0)
        DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models tb finPool tm
          (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0) ++ ie.1) ie.2
          (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum tb (-2 * tb.pv ((mkSkelMetaS3 sk tb.modeId).sv t (word.getD t 0)))
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0) ++ ie.1) ie.2) := by
      intro t ht
      have hGe : (if (mkSkelMetaS3 sk tb.modeId).isEar && t == (mkSkelMetaS3 sk tb.modeId).fm
          then 1 else (if isZMode then 0 else 1)) ≤ word.getD t 0 := by
        simp only [hNotE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hZ : isZMode with | true => exact Nat.zero_le _ | false => exact hWLo (by simp [hZ]) t ht
      obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 t ht (word.getD t 0) (hWLe t (by omega)) hGe
      exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
    have hTransEx : ∀ t < sk.K, ∃ tm,
        (res.2.2.2.1.getD t (K2Map.empty 4)).find?
          #[Int.ofNat (path t).1, Int.ofNat (path t).2,
            Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
        let te := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.transEmits sk (mkSkelMetaS3 sk tb.modeId) isZMode t (path t) (path ((t + 1) % sk.K))
        DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models tb finPool tm te.1 te.2 (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum tb 0 te.1 te.2) := by
      intro t ht
      obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 t ht (path t) (hPMem t) (path ((t + 1) % sk.K)) (hPNxt t)
        (by simp [hNotE]) (by simp [hNotE])
      exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
    let nTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
    let tTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
    have hO : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.K3OracleValid faceB bndB
        (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) :=
      ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTel := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.schema3_telescoping_of_align D hT ha0 hAlign0 hTbDenPos rfl hFB hBB hFC hBC
      res.1 nTm tTm (#[], #[], 0) hFixFin
      (fun t ht => by simp only [nTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hNodeEx t ht).choose_spec.2)
      (fun t ht => by simp only [tTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hTransEx t ht).choose_spec.2)
      (by simp [show (sk.cSS == 1) = false from beq_false_of_ne hNotEar]; exact DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_empty tb finPool 0)
    have hTel' : 0 ≤ DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
          (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
        ((List.range dom.K).map fun t =>
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
      rw [← hTbDen, ← hSkK]; simpa [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal] using hTel
    refine DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.schema3WordIn_excluded (ne_of_gt hDenPos) hKPos hO hWLen path
      (by rw [hSp.1]; exact hPMem 0) (fun t ht => hPFst t (by omega))
      (fun t ht => by rw [← hSkK]; exact hPNxt t)
      tTm (fun t ht => by simp only [tTm, show t < sk.K by omega, ↓reduceDIte]; rw [← hSkK]; exact (hTransEx t (by omega)).choose_spec.1)
      nTm (fun t ht => by simp only [nTm, show t < sk.K by omega, ↓reduceDIte]; exact (hNodeEx t (by omega)).choose_spec.1)
      (fun tm htm idx hidx => by
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with (hEq | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · rw [hEq] at hidx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          have hi' : i < res.1.1.size := by simpa using hi
          rw [hFB]; simpa [Array.getD, hi'] using (hFixFin.f_at i (by rw [← hFixFin.f_len]; exact hi')).1
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [nTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hNodeEx t (by omega)).choose).1.size := by simpa using hi
          have hAt := ((hNodeEx t (by omega)).choose_spec.2.f_at i (by rw [← (hNodeEx t (by omega)).choose_spec.2.f_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hFB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [tTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hTransEx t (by omega)).choose).1.size := by simpa using hi
          have hAt := ((hTransEx t (by omega)).choose_spec.2.f_at i (by rw [← (hTransEx t (by omega)).choose_spec.2.f_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hFB]; exact hAt)
      (fun tm htm idx hidx => by
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with (hEq | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · rw [hEq] at hidx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          have hi' : i < res.1.2.1.size := by simpa using hi
          have hAt := (hFixFin.b_at i (by rw [← hFixFin.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [nTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hNodeEx t (by omega)).choose).2.1.size := by simpa using hi
          have hAt := ((hNodeEx t (by omega)).choose_spec.2.b_at i (by rw [← (hNodeEx t (by omega)).choose_spec.2.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [tTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hTransEx t (by omega)).choose).2.1.size := by simpa using hi
          have hAt := ((hTransEx t (by omega)).choose_spec.2.b_at i (by rw [← (hTransEx t (by omega)).choose_spec.2.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt)
      hEval hvNeg hTel'
  | ofEngine0DP _ _ hDenPos hNotEar isZMode hIsZ hDenR faceB bndB finPool hFB hBB hFC hBC
      mode0 _ hNotAll hAllModes graphs hGLen hGraphAt hDPAt =>
    have hWLo : !isZMode = true → ∀ i < sk.K, 1 ≤ word.getD i 0 := fun hZ i hi => by
      cases hr : dom.regime with
      | z => simp [hIsZ, hr] at hZ
      | bh => exact hBHPos hr i (by omega)
      | all => exact absurd hr hNotAll
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists hSkKPos (hSkK.symm ▸ hWLen) hWSum (fun i hi => hWLe i (by omega)) hWLo
    obtain ⟨dpCert, hDen, hK, hKF, hKT, hFBRef, hBBRef, hC2, hE1, hPsi, hEarFm, hChk, hFilt,
      hStartMem, hFixAt, hEdgeAt⟩ := hDPAt (path 0) (hPMem 0) (hPFst 0 hSkKPos)
    let stIdx := fun s => (statesForModeS3 isZMode mode0 dom.gMax).findIdx? (· == s) |>.getD 0
    let mkEdge (t : Nat) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge :=
      let sc := path t; let sn := path ((t + 1) % dom.K)
      let tms := graphs.map fun g =>
        let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
        if t == dom.K - 1 then eTm
        else NativeKernel.VoronoiK3Leaves.mergeTmS3 eTm
          (((g.2.2.2.1.getD (t + 1) #[]).getD sn.1 none).getD (#[], #[], 0))
      { srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray }
    let cycleSteps := (List.range dom.K).map mkEdge
    have hKCert : (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).K = dom.K := hK
    have hKFCert : (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).filter.K = dom.K := hKF
    have hRoll := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.schema3_dp_rollout_of_filter
      (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).filter
      (by rw [hKFCert]; exact hK3) hC2 hE1 hPsi word hFilt (fun t => stIdx (path t))
      cycleSteps (by rw [hKFCert]; simp [cycleSteps]) (fun t ht => by
        have htD : t < dom.K := by rw [← hKFCert]; exact ht
        have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
        rw [hGet]; simp only [mkEdge, hKFCert, hPFst t (by omega),
          hPFst ((t + 1) % dom.K) (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos),
          hEarFm, List.contains_nil, Bool.false_eq_true, IsEmpty.forall_iff, and_self])
    obtain ⟨states, hStsLen, hInit, hAdv, hAcc⟩ := hRoll
    have hStsLenK : states.length = (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).K := by
      rw [hStsLen, hKFCert, hKCert]
    have hO : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.K3OracleValid (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).faceBounds
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).bndBounds
        (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) := by
      simp only [DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert, hFBRef, hBBRef]; exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTelAll : ∀ j < (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).kTables,
        0 ≤ DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ((DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) +
            (cycleSteps.map fun tr =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
      intro j hj
      have hjR : j < resolved.length := by simpa [DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert, hKT] using hj
      set r := resolved[j]'hjR
      obtain ⟨plIn, hWfIn, hExtFin, hGEq⟩ := hGraphAt j hjR
      have hTbDen : r.1.den = bun.den := hDenR r (List.getElem_mem hjR)
      have hTbDenPos : 0 < r.1.den := hTbDen.symm ▸ hDenPos
      have hOk0 : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TBS3Ok r.1
          { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
        ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
      have hSp := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := isZMode) hOk0 hGMaxB
      set res := NativeKernel.VoronoiK3Leaves.buildDPGraphS3 sk dom.gMax isZMode
        { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
      have hMdEq : r.1.modeId = mode0 := hAllModes r (List.getElem_mem hjR)
      have hM01R := hMode01 r (List.getElem_mem hjR)
      have hAlignJ := hAlign r.1.modeId hM01R isZMode path (fun t => by rw [hMdEq]; exact hPMem t)
        hPFst (fun t => by rw [hMdEq]; exact hPNxt t)
      have hNotE : (mkSkelMetaS3 sk r.1.modeId).isEar = false := by
        unfold mkSkelMetaS3
        rcases hM01R with h0 | h1
        · simp [h0]
        · simp [h1]
      have hNodeEx : ∀ t < sk.K, ∃ tm, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some tm ∧
          let ie := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.nodeIntEmits (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0)
          DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models r.1 finPool tm
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0) ++ ie.1) ie.2
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum r.1 (-2 * r.1.pv ((mkSkelMetaS3 sk r.1.modeId).sv t (word.getD t 0)))
              (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0) ++ ie.1) ie.2) := by
        intro t ht
        have hGe : (if (mkSkelMetaS3 sk r.1.modeId).isEar && t == (mkSkelMetaS3 sk r.1.modeId).fm
            then 1 else (if isZMode then 0 else 1)) ≤ word.getD t 0 := by
          simp only [hNotE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hZ : isZMode with | true => exact Nat.zero_le _ | false => exact hWLo (by simp [hZ]) t ht
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 t ht (word.getD t 0) (hWLe t (by omega)) hGe
        exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
      have hTransEx : ∀ t < sk.K, ∃ tm,
          (res.2.2.2.1.getD t (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
          let te := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.transEmits sk (mkSkelMetaS3 sk r.1.modeId) isZMode t (path t) (path ((t + 1) % sk.K))
          DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models r.1 finPool tm te.1 te.2 (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum r.1 0 te.1 te.2) := by
        intro t ht
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 t ht (path t) (by rw [hMdEq]; exact hPMem t)
          (path ((t + 1) % sk.K)) (by rw [hMdEq]; exact hPNxt t) (by simp [hNotE]) (by simp [hNotE])
        exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
      let nTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
      let tTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
      have hTel := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.schema3_telescoping_of_align D hT ha0 hAlignJ hTbDenPos rfl hFB hBB hFC hBC
        res.1 nTm tTm (#[], #[], 0) (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hSp.2.2.2.1)
        (fun t ht => by simp only [nTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hNodeEx t ht).choose_spec.2)
        (fun t ht => by simp only [tTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hTransEx t ht).choose_spec.2)
        (by simp [show (sk.cSS == 1) = false from beq_false_of_ne hNotEar]; exact DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_empty r.1 finPool 0)
      have hMergeR (a b : NativeKernel.VoronoiK3Leaves.TermSpecS3) :
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ⟨(NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).1, (NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).2.1,
             (NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).2.2⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal NativeKernel.VoronoiK3Leaves.mergeTmS3
        simp only [Array.toList_append, List.map_append, List.sum_append]
        rw [hPi_add_real']; ring
      have hFixReal :
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ((DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ := by
        have h := hFixAt j hjR; rw [hGEq] at h; dsimp only at h
        rw [hPFst 0 hSkKPos] at h; rw [h, (hNodeEx 0 hSkKPos).choose_spec.1]
        simp only [nTm, hSkKPos, ↓reduceDIte]; exact hMergeR res.1 _
      have hStepReal : ∀ t < dom.K,
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩) =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩ +
          (if t = dom.K - 1 then 0 else
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) := by
        intro t ht
        have hjG : j < graphs.length := hGLen.symm ▸ hjR
        have hGetJ : (mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩ =
            let g := graphs[j]'hjG
            let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2]).getD (#[], #[], 0)
            let tm := if t == dom.K - 1 then eTm else
              NativeKernel.VoronoiK3Leaves.mergeTmS3 eTm
                (((g.2.2.2.1.getD (t + 1) #[]).getD (path ((t + 1) % dom.K)).1 none).getD (#[], #[], 0))
            ⟨tm.1, tm.2.1, tm.2.2⟩ := by simp [mkEdge, Array.getD, hjG]
        rw [hGetJ, show graphs[j]'hjG = graphs.getD j (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) by
          simp [List.getD, hjG], hGEq]; dsimp only
        rw [show (res.2.2.2.1.getD t (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] = some (tTm t) by
              have hM := (hTransEx t (by omega)).choose_spec.1
              have hEqKey : #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                  Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] =
                #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                  Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] := by
                simp [hSkK]
              simp only [tTm, show t < sk.K by omega, ↓reduceDIte]
              rw [hEqKey]; exact hM,
            Option.getD_some]
        by_cases hLast : t = dom.K - 1
        · simp [hLast]
        · have ht1 : t + 1 < sk.K := by omega
          rw [show (t == dom.K - 1) = false from beq_false_of_ne hLast]
          have hMod : (t + 1) % dom.K = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hN := (hNodeEx (t + 1) ht1).choose_spec.1
          have hNT : nTm (t + 1) = (hNodeEx (t + 1) ht1).choose := by simp only [nTm, ht1, ↓reduceDIte]
          rw [hMod, hPFst (t + 1) ht1, hN, Option.getD_some, ← hNT]; simp only [hLast, ↓reduceIte]; exact hMergeR _ _
      have hCyclSum :
          ((List.range dom.K).map fun t =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
          ((List.range dom.K).map fun t =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
        rw [List.map_congr_left fun t ht => hStepReal t (List.mem_range.mp ht), List.sum_map_add, List.sum_map_add]
        have hShift : ((List.range dom.K).map fun t =>
            if t = dom.K - 1 then (0 : ℝ) else
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩).sum +
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
            ((List.range dom.K).map fun t =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩).sum := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dom.K ≠ 0)
          rw [hk, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.succ_sub_one, ↓reduceIte]
          have h1 : ((List.range k).map fun t =>
              if t = k then (0 : ℝ) else DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) =
              (List.range k).map fun t => DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩ :=
            List.map_congr_left fun t ht => by simp only [show t ≠ k by have := List.mem_range.mp ht; omega, ↓reduceIte]
          rw [h1]; conv_rhs => rw [← List.range_succ, List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; ring
        linarith
      rw [show (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den = bun.den from hDen, hFixReal,
          show (cycleSteps.map fun tr =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
            ((List.range dom.K).map fun t =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum by
            simp [cycleSteps, List.map_map, Function.comp_def]]
      have hZero : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
          (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨#[], #[], 0⟩ = 0 := by
        simp [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal]
      rw [hTbDen, hSkK] at hTel; linarith [hZero, hTel, hCyclSum]
    exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.fixed_skeleton_dp_excluded hChk
      { faceVal := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB
        bndVal := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB
        oracle := hO
        s0Local := stIdx (path 0)
        g0 := word.getD 0 0
        e1Prox0 := 0
        hStartMem := by rwa [hPFst 0 hSkKPos] at hStartMem
        hProxMem := by simp [hE1, hPsi]
        cycleSteps := cycleSteps
        hKPos := by rw [hKCert]; exact hKPos
        hLen := by simp [cycleSteps, hKCert]
        hStepMem := fun t ht => by
          have htD : t < dom.K := by rw [← hKCert]; exact ht
          have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
          rw [hGet]; exact hEdgeAt t htD (path t) (hPMem t) (path ((t + 1) % dom.K)) (hSkK ▸ hPNxt t)
        states := states
        hStatesLen := hStsLenK
        hInit := hInit
        hAdvance := fun t ht => hAdv t (by rw [hKFCert, ← hKCert]; exact ht)
        hAccept := by simpa only [hKFCert, ← hKCert] using hAcc
        telescoping := hTelAll }

/-- Engine-3 outcome exclusion exposing `modeId = 4 ∨ modeId = 5` directly to `hAlign`. -/
private theorem schema3BoundOutcome_engine3_excluded_of_mode
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hSkWF : checkSkelS3WF sk = true)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hEarFmWordPos : ∀ mode0, mode0 = 4 ∨ mode0 = 5 →
      1 ≤ (rotateWordLeft (mkSkelMetaS3 sk mode0).fu word).getD 1 0)
    (outcome : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.Schema3Engine3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (_hM : modeId = 4 ∨ modeId = 5) (path : Nat → Nat × Nat),
      let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
      (∀ t, path t ∈ statesForModeS3 true modeId dom.gMax) →
      (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId dom.gMax (path t)) →
      DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.SkelS3CoverAlignE3 D hT ha0 sk modeId dom.gMax true execWord path mirror) :
    False := by
  have hKPos : 0 < dom.K := by omega
  have hSkKPos : 0 < sk.K := hSkK ▸ hKPos
  cases outcome with
  | ofEngine3DP _ _ hDenPos hEar mode0 _ hMode45 hAllModes hDenR
      faceB bndB finPool hFB hBB hFC hBC graphs hGLen hGraphAt hDPAt =>
    set m0 := mkSkelMetaS3 sk mode0
    set execWord := rotateWordLeft m0.fu word
    have hExecLen : execWord.length = dom.K := by rw [rotateWordLeft_length, hWLen]
    have hExecSum : 0 < execWord.sum := by
      have hP := rotateWordLeft_perm' m0.fu word (by omega)
      rwa [hP.sum_eq]
    have hExecLe : ∀ i < dom.K, execWord.getD i 0 ≤ dom.gMax := fun i hi => by
      have := rotateWordLeft_getD m0.fu word (by rw [hWLen]; exact hi) 0
      rw [hWLen] at this; rw [this]; exact hWLe _ (Nat.mod_lt _ hKPos)
    have hEarSpec := dssAtFull_ear_spec hSkWF hEar hMode45
    have hFmEq : m0.fm = (m0.fu + 1) % dom.K := by rw [← hSkK]; exact hEarSpec.2.2.2.2.2.1
    have hFuLt : m0.fu < dom.K := by rw [← hSkK]; exact hEarSpec.2.2.2.2.2.2.2.2.2.1
    have hPNeFm : ∀ t < dom.K, (m0.fu + t) % dom.K = m0.fm → t = 1 := fun t ht heq => by
      rw [hFmEq] at heq
      have h1 : (m0.fu % dom.K + t) % dom.K = (m0.fu % dom.K + 1) % dom.K := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
      have hpm : m0.fu % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hd (z : Nat) (hz : z < dom.K) :
          (m0.fu % dom.K + z) % dom.K = if m0.fu % dom.K + z < dom.K then m0.fu % dom.K + z else m0.fu % dom.K + z - dom.K := by
        by_cases c : m0.fu % dom.K + z < dom.K
        · simp only [c, ↓reduceIte]; exact Nat.mod_eq_of_lt c
        · simp only [c, ↓reduceIte]
          rw [show m0.fu % dom.K + z = (m0.fu % dom.K + z - dom.K) + dom.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hd t ht, hd 1 (by omega)] at h1; split_ifs at h1 <;> omega
    have hFmPos : 1 ≤ execWord.getD 1 0 := hEarFmWordPos mode0 hMode45
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists (isZMode := true) hSkKPos (hSkK.symm ▸ hExecLen) hExecSum
        (fun i hi => hExecLe i (by omega)) (fun h => by cases h)
    obtain ⟨dpCert, hDen, hK, hKF, hKT, hFBRef, hBBRef, hC2, hE1, hPsi, hEarFu, hEarFm,
      hChk, hFilt, hStartMem, hFixAt, hEdgeAt⟩ := hDPAt (path 0) (hPMem 0) (hPFst 0 hSkKPos)
    let stIdx := fun s => (statesForModeS3 true mode0 dom.gMax).findIdx? (· == s) |>.getD 0
    let mkEdge (t : Nat) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge :=
      let pCur := (m0.fu + t) % dom.K
      let pNxt := (m0.fu + (t + 1) % dom.K) % dom.K
      let sc := path t; let sn := path ((t + 1) % dom.K)
      let tms := graphs.map fun g =>
        let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
        if t == dom.K - 1 then eTm
        else
          let nTm := ((g.2.2.2.1.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
          let base := NativeKernel.VoronoiK3Leaves.mergeTmS3 eTm nTm
          if t == 1 then NativeKernel.VoronoiK3Leaves.mergeTmS3 base (g.2.2.2.2.2 ((path 0).1, sc.1, sn.1)) else base
      { srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0,
        earCarryG := if t == 1 then (path 0).1 else 0,
        tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray }
    let cycleSteps := (List.range dom.K).map mkEdge
    have hKCert : (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).K = dom.K := hK
    have hKFCert : (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).filter.K = dom.K := hKF
    have hRoll := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.schema3_dp_rollout_of_filter
      (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).filter
      (by rw [hKFCert]; exact hK3) hC2 hE1 hPsi execWord hFilt (fun t => stIdx (path t))
      cycleSteps (by rw [hKFCert]; simp [cycleSteps]) (fun t ht => by
        have htD : t < dom.K := by rw [← hKFCert]; exact ht
        have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
        rw [hGet]; simp only [mkEdge, hKFCert, hPFst t (by omega),
          hPFst ((t + 1) % dom.K) (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos),
          hEarFm, List.contains_eq_mem, List.mem_singleton, true_and]
        intro ht1; simp only [decide_eq_true_eq] at ht1; subst ht1
        simp only [DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.expectedEarCarryG, hEarFu, List.contains_eq_mem, List.mem_singleton,
          show (1 : Nat) ≠ 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
          show 0 < (1 : Nat) by decide, Nat.sub_self, decide_true, Bool.and_self]
        exact hPFst 0 hSkKPos)
    obtain ⟨states, hStsLen, hInit, hAdv, hAcc⟩ := hRoll
    have hStsLenK : states.length = (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).K := by
      rw [hStsLen, hKFCert, hKCert]
    have hO : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.K3OracleValid (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).faceBounds
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).bndBounds
        (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) := by
      simp only [DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert, hFBRef, hBBRef]; exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTelAll : ∀ j < (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).kTables,
        0 ≤ DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ((DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) +
            (cycleSteps.map fun tr =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
      intro j hj
      have hjR : j < resolved.length := by simpa [DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert, hKT] using hj
      set r := resolved[j]'hjR
      obtain ⟨plIn, hWfIn, hExtFin, hGEq⟩ := hGraphAt j hjR
      have hTbDen : r.1.den = bun.den := hDenR r (List.getElem_mem hjR)
      have hTbDenPos : 0 < r.1.den := hTbDen.symm ▸ hDenPos
      have hOk0 : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TBS3Ok r.1
          { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
        ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
      have hSp := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := true) hOk0 hGMaxB
      set res := NativeKernel.VoronoiK3Leaves.buildDPGraphS3 sk dom.gMax true
        { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
      have hMdEq : r.1.modeId = mode0 := hAllModes r (List.getElem_mem hjR)
      have hIsE : (mkSkelMetaS3 sk r.1.modeId).isEar = true := by
        rw [hMdEq]; unfold mkSkelMetaS3; rcases hMode45 with h | h <;> simp [h]
      have hAlignJ := hAlign r.1.modeId (hMdEq.symm ▸ hMode45) path
        (fun t => by rw [hMdEq]; exact hPMem t)
        (by rw [hMdEq]; exact hPFst)
        (fun t => by rw [hMdEq]; exact hPNxt t)
      have hNodeEx : ∀ t < sk.K, ∃ tm,
          (res.2.2.1.getD ((m0.fu + t) % sk.K) #[]).getD (execWord.getD t 0) none = some tm ∧
          let p := (m0.fu + t) % sk.K
          let ie := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.nodeIntEmits (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0)
          DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models r.1 finPool tm
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0) ++ ie.1) ie.2
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum r.1 (-2 * r.1.pv ((mkSkelMetaS3 sk r.1.modeId).sv p (execWord.getD t 0)))
              (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0) ++ ie.1) ie.2) := by
        intro t ht
        set p := (m0.fu + t) % sk.K
        have hp : p < sk.K := Nat.mod_lt _ hSkKPos
        have hGe : (if (mkSkelMetaS3 sk r.1.modeId).isEar && p == (mkSkelMetaS3 sk r.1.modeId).fm
            then 1 else 0) ≤ execWord.getD t 0 := by
          by_cases hpf : p = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : t = 1 := hPNeFm t (by omega) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            subst ht1; simp [hIsE, hpf]; exact hFmPos
          · simp [hIsE, beq_false_of_ne hpf]
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 p hp (execWord.getD t 0) (hExecLe t (by omega)) hGe
        exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
      have hTransEx : ∀ t < sk.K, ∃ tm,
          let p := (m0.fu + t) % sk.K
          (res.2.2.2.1.getD p (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
          let te := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.transEmits sk (mkSkelMetaS3 sk r.1.modeId) true p (path t) (path ((t + 1) % sk.K))
          DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models r.1 finPool tm te.1 te.2 (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum r.1 0 te.1 te.2) := by
        intro t ht
        set p := (m0.fu + t) % sk.K
        have hp : p < sk.K := Nat.mod_lt _ hSkKPos
        have hOkC : !((mkSkelMetaS3 sk r.1.modeId).isEar && p == (mkSkelMetaS3 sk r.1.modeId).fm && (path t).1 == 0) = true := by
          by_cases hpf : p = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : t = 1 := hPNeFm t (by omega) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            have : (path t).1 ≠ 0 := by rw [hPFst t ht, ht1]; omega
            simp [beq_false_of_ne this]
          · simp [beq_false_of_ne hpf]
        have hOkN : !((mkSkelMetaS3 sk r.1.modeId).isEar && (p + 1) % sk.K == (mkSkelMetaS3 sk r.1.modeId).fm && (path ((t + 1) % sk.K)).1 == 0) = true := by
          have hpN : (p + 1) % sk.K = (m0.fu + (t + 1) % sk.K) % sk.K := by
            dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc, mod_add_mod_cyc']
          rw [hpN]
          by_cases hpf : (m0.fu + (t + 1) % sk.K) % sk.K = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : (t + 1) % sk.K = 1 := hPNeFm _ (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            have : (path ((t + 1) % sk.K)).1 ≠ 0 := by rw [hPFst _ (Nat.mod_lt _ hSkKPos), ht1]; omega
            simp [beq_false_of_ne this]
          · rw [show ((m0.fu + (t + 1) % sk.K) % sk.K == (mkSkelMetaS3 sk r.1.modeId).fm) = false from beq_false_of_ne hpf]
            simp
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 p hp (path t) (by rw [hMdEq]; exact hPMem t)
          (path ((t + 1) % sk.K)) (by rw [hMdEq]; exact hPNxt t) hOkC hOkN
        exact ⟨tm, htm, DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hMod⟩
      let nTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
      let tTm (t : Nat) : NativeKernel.VoronoiK3Leaves.TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
      let earTm : NativeKernel.VoronoiK3Leaves.TermSpecS3 := res.2.2.2.2.1 (execWord.getD 0 0, execWord.getD 1 0, execWord.getD 2 0)
      have hEarM : DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.TermS3Models r.1 finPool earTm
          (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.earCoreEmits sk (mkSkelMetaS3 sk r.1.modeId) (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)) []
          (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.emitsPiNum r.1 0
            (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.earCoreEmits sk (mkSkelMetaS3 sk r.1.modeId) (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)) []) :=
        DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.buildDPGraphS3_earCore_spec hOk0 hGMaxB hIsE
          (hExecLe 0 hKPos) hFmPos (hExecLe 1 (by omega)) (hExecLe 2 (by omega)))
      have hTel := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.schema3_telescoping_of_alignE3 D hT ha0 hAlignJ hTbDenPos rfl hFB hBB hFC hBC
        res.1 nTm tTm earTm (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.termS3Models_mono hExtFin hSp.2.2.2.1)
        (fun t ht => by simp only [nTm, ht, ↓reduceDIte]; simpa only [hMdEq] using (hNodeEx t ht).choose_spec.2)
        (fun t ht => by simp only [tTm, ht, ↓reduceDIte]; simpa only [hMdEq] using (hTransEx t ht).choose_spec.2)
        (by simpa only [hMdEq] using hEarM)
      have hMergeR (a b : NativeKernel.VoronoiK3Leaves.TermSpecS3) :
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ⟨(NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).1, (NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).2.1,
             (NativeKernel.VoronoiK3Leaves.mergeTmS3 a b).2.2⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal NativeKernel.VoronoiK3Leaves.mergeTmS3
        simp only [Array.toList_append, List.map_append, List.sum_append]
        rw [hPi_add_real']; ring
      have hFixReal :
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ((DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ := by
        have h := hFixAt j hjR; rw [hGEq] at h; dsimp only at h
        rw [hPFst 0 hSkKPos] at h; rw [h]
        have hN0 : (res.2.2.1.getD m0.fu #[]).getD (execWord.getD 0 0) none = some (hNodeEx 0 hSkKPos).choose := by
          have h := (hNodeEx 0 hSkKPos).choose_spec.1
          have hMod0 : (m0.fu + 0) % sk.K = m0.fu := by rw [Nat.add_zero, Nat.mod_eq_of_lt (hSkK.symm ▸ hFuLt)]
          simpa only [hMod0] using h
        rw [hN0]; simp only [nTm, hSkKPos, ↓reduceDIte]; exact hMergeR res.1 _
      have hStepReal : ∀ t < dom.K,
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
            ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩) =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩ +
          (if t = dom.K - 1 then 0 else
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) +
          (if t = 1 then
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩
           else 0) := by
        intro t ht
        have hjG : j < graphs.length := hGLen.symm ▸ hjR
        have hGetJ : (mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩ =
            let pCur := (m0.fu + t) % dom.K
            let pNxt := (m0.fu + (t + 1) % dom.K) % dom.K
            let g := graphs[j]'hjG
            let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2]).getD (#[], #[], 0)
            let tm := if t == dom.K - 1 then eTm else
              let nTm' := ((g.2.2.2.1.getD pNxt #[]).getD (path ((t + 1) % dom.K)).1 none).getD (#[], #[], 0)
              let base := NativeKernel.VoronoiK3Leaves.mergeTmS3 eTm nTm'
              if t == 1 then NativeKernel.VoronoiK3Leaves.mergeTmS3 base (g.2.2.2.2.2 ((path 0).1, (path t).1, (path ((t + 1) % dom.K)).1)) else base
            ⟨tm.1, tm.2.1, tm.2.2⟩ := by simp [mkEdge, Array.getD, hjG]
        rw [hGetJ, show graphs[j]'hjG = graphs.getD j (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) by
          simp [List.getD, hjG], hGEq]; dsimp only
        have hT := (hTransEx t (by omega)).choose_spec.1
        have hT1 : tTm t = (hTransEx t (by omega)).choose := by simp only [tTm, show t < sk.K by omega, ↓reduceDIte]
        rw [show (m0.fu + t) % dom.K = (m0.fu + t) % sk.K by rw [hSkK],
            show (t + 1) % dom.K = (t + 1) % sk.K by rw [hSkK], hT, Option.getD_some, ← hT1]
        by_cases hLast : t = dom.K - 1
        · simp [hLast, show dom.K - 1 ≠ 1 by omega]
        · have ht1 : t + 1 < sk.K := by omega
          rw [show (t == dom.K - 1) = false from beq_false_of_ne hLast]
          have hMod : (t + 1) % sk.K = t + 1 := Nat.mod_eq_of_lt ht1
          have hN := (hNodeEx (t + 1) ht1).choose_spec.1
          have hNT : nTm (t + 1) = (hNodeEx (t + 1) ht1).choose := by simp only [nTm, ht1, ↓reduceDIte]
          rw [hMod, hPFst (t + 1) ht1, show (m0.fu + (t + 1)) % dom.K = (m0.fu + (t + 1)) % sk.K by rw [hSkK],
              hN, Option.getD_some, ← hNT]
          by_cases hEq1 : t = 1
          · subst hEq1
            simp only [beq_self_eq_true, ↓reduceIte, hLast, hPFst 0 hSkKPos, hPFst 1 (by omega)]
            exact (hMergeR _ _).trans (by rw [hMergeR])
          · simp only [beq_false_of_ne hEq1, hEq1, Bool.false_eq_true, ↓reduceIte, hLast, add_zero]
            exact hMergeR (tTm t) (nTm (t + 1))
      have hCyclSum :
          ((List.range dom.K).map fun t =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum +
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
          ((List.range dom.K).map fun t =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
        rw [List.map_congr_left fun t ht => hStepReal t (List.mem_range.mp ht),
            List.sum_map_add, List.sum_map_add, List.sum_map_add]
        have hEarSum : ((List.range dom.K).map fun t =>
            if t = 1 then DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum =
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ := by
          have hAux : ∀ (L : List Nat), L.Nodup → (1 ∈ L) →
              (L.map fun t => if t = 1 then DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum =
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons a rest ih =>
              intro hnd hmem; simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | hr
              · simp only [↓reduceIte]
                have hz : (rest.map fun t => if t = 1 then DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                    (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum = 0 :=
                  List.sum_eq_zero fun x hx => by
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                    simp [show y ≠ 1 from fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hy)]
                linarith
              · have ha : a ≠ 1 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hr)
                simp only [ha, ↓reduceIte, zero_add]
                exact ih (List.nodup_cons.mp hnd).2 hr
          exact hAux (List.range dom.K) List.nodup_range (List.mem_range.mpr (by omega))
        have hShift : ((List.range dom.K).map fun t =>
            if t = dom.K - 1 then (0 : ℝ) else
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩).sum +
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
            ((List.range dom.K).map fun t =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩).sum := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dom.K ≠ 0)
          rw [hk, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.succ_sub_one, ↓reduceIte]
          have h1 : ((List.range k).map fun t =>
              if t = k then (0 : ℝ) else DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) =
              (List.range k).map fun t => DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩ :=
            List.map_congr_left fun t ht => by simp only [show t ≠ k by have := List.mem_range.mp ht; omega, ↓reduceIte]
          rw [h1]; conv_rhs => rw [← List.range_succ, List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; ring
        linarith [hEarSum, hShift]
      rw [show (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.trFixedSkeletonDPCert dpCert).den = bun.den from hDen, hFixReal,
          show (cycleSteps.map fun tr =>
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
              (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
              (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
            ((List.range dom.K).map fun t =>
              DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalTableTermReal bun.den
                (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB) (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB)
                ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum by
            simp [cycleSteps, List.map_map, Function.comp_def]]
      rw [hTbDen, hSkK] at hTel; linarith [hTel, hCyclSum]
    exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.fixed_skeleton_dp_excluded hChk
      { faceVal := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal faceB
        bndVal := DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal bndB
        oracle := hO
        s0Local := stIdx (path 0)
        g0 := execWord.getD 0 0
        e1Prox0 := 0
        hStartMem := by rwa [hPFst 0 hSkKPos] at hStartMem
        hProxMem := by simp [hE1, hPsi]
        cycleSteps := cycleSteps
        hKPos := by rw [hKCert]; exact hKPos
        hLen := by simp [cycleSteps, hKCert]
        hStepMem := fun t ht => by
          have htD : t < dom.K := by rw [← hKCert]; exact ht
          have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
          have hOkC : !((m0.fu + t) % dom.K == m0.fm && (path t).1 == 0) = true := by
            by_cases hpf : (m0.fu + t) % dom.K = m0.fm
            · have ht1 : t = 1 := hPNeFm t htD hpf
              have : (path t).1 ≠ 0 := by rw [hPFst t (by omega), ht1]; omega
              simp [beq_false_of_ne this]
            · simp [beq_false_of_ne hpf]
          have hOkN : !((m0.fu + (t + 1) % dom.K) % dom.K == m0.fm && (path ((t + 1) % dom.K)).1 == 0) = true := by
            by_cases hpf : (m0.fu + (t + 1) % dom.K) % dom.K = m0.fm
            · have ht1 : (t + 1) % dom.K = 1 := hPNeFm _ (Nat.mod_lt _ hKPos) hpf
              have : (path ((t + 1) % dom.K)).1 ≠ 0 := by rw [hPFst _ (hSkK.symm ▸ Nat.mod_lt _ hKPos), ht1]; omega
              simp [beq_false_of_ne this]
            · rw [show ((m0.fu + (t + 1) % dom.K) % dom.K == m0.fm) = false from beq_false_of_ne hpf]
              simp
          rw [hGet]; exact hEdgeAt t htD (path t) (hPMem t) (path ((t + 1) % dom.K)) (hSkK ▸ hPNxt t) hOkC hOkN
        states := states
        hStatesLen := hStsLenK
        hInit := hInit
        hAdvance := fun t ht => hAdv t (by rw [hKFCert, ← hKCert]; exact ht)
        hAccept := by simpa only [hKFCert, ← hKCert] using hAcc
        telescoping := hTelAll }

private theorem checkK3Schema3Bundle_engine0_excluded_of_mode
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int} {skelBank : K2Map (Array Int) SkelS3}
    {memo0 memoFin : K2Memo} {tolOrd tolCut : Int} {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 memo0)
    (hChk : checkK3Schema3BundleWithMemo dpData ptreeData skelBank memo0 tolOrd tolCut =
      some (pi, nChk, memoFin))
    {bun : DPBundleS3} {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hBun : decodeDPBundleS3 dpData = some bun)
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb)
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs)
    (hK3 : 3 ≤ ptb.dom.K) (hGMaxB : ptb.dom.gMax < 2 ^ 16)
    (hNotAll : ptb.dom.regime ≠ .all)
    {ob : NativeKernel.VoronoiK3.LeafObligation} (hob : ob ∈ obs)
    {lid : Nat} (hkind : ob.kind = .active lid)
    {lf : DPLeafS3}
    (hLf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf')
      (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf)
    {sid : Nat} (hsid : sid ∈ ob.sids)
    {sk : SkelS3} {skMeta : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
    (hSkFind : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
      Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk)
    (hNotEar : sk.cSS ≠ 1) (hSkK : sk.K = ptb.dom.K)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 ptb.dom sk sid ob.constraints).exclWords, w.length = ptb.dom.K)
    (hAllModes : ∀ (r1 r2 : DPTableRefS3), r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
      (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId)
    (hMode01 : ∀ r ∈ lf.refs.toList,
      (bun.baseTables.getD r.bid default).modeId = 0 ∨
      (bun.baseTables.getD r.bid default).modeId = 1)
    {word : List Nat} (hWSumPos : 0 < word.sum)
    (hwin : wordInObligation (ofNKDomainSpec ptb.dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (_hM : modeId = 0 ∨ modeId = 1) (isZMode : Bool) (path : Nat → Nat × Nat),
      (∀ t, path t ∈ statesForModeS3 isZMode modeId ptb.dom.gMax) →
      (∀ t < sk.K, (path t).1 = word.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId ptb.dom.gMax (path t)) →
      DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.SkelS3CoverAlign D hT ha0 sk modeId ptb.dom.gMax isZMode word path mirror) :
    False := by
  have hKPos : 0 < ptb.dom.K := by omega
  obtain ⟨_, hWLen, _, hWMax, _, hReg, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = ptb.dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWLe : ∀ i < ptb.dom.K, word.getD i 0 ≤ ptb.dom.gMax := fun i hi => by
    have hlt : i < word.length := by omega
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ (by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt))
  have hBHPos : ptb.dom.regime = .bh → ∀ i < ptb.dom.K, 1 ≤ word.getD i 0 := fun hr i hi => by
    have hbh : (ofNKDomainSpec ptb.dom).regime = .bh := by unfold ofNKDomainSpec; dsimp only; rw [hr]; rfl
    simp only [hbh, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
    have hlt : i < word.length := by omega
    have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)
    omega
  unfold checkK3Schema3BundleWithMemo at hChk
  simp only [hBun, hPtb, Bind.bind, Option.bind] at hChk
  by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
      bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
      bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
      bun.den ≤ 0) = true
  · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
  · simp only [hHdr, Bool.false_eq_true, ↓reduceIte, hVal] at hChk
    have hHdrP : bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den := by
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at hHdr
      exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
    cases hBtLoop : (forIn (m := Option) bun.baseTables
        (#[] : Array (Array V301 × Array E301 × Array V301)) _) with
    | none => rw [hBtLoop] at hChk; cases hChk
    | some btUniv =>
      rw [hBtLoop] at hChk; dsimp only at hChk
      cases hObsLoop : (forIn (m := Option) obs (memo0, 0) _) with
      | none => rw [hObsLoop] at hChk; cases hChk
      | some finPair =>
        have hMemoOne : ∀ {sk' : SkelS3} {sd : Nat} {ob' : NativeKernel.VoronoiK3.LeafObligation}
            {res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)} {mA mO : K2Memo} {ok : Bool},
            NKK2MemoSound 218039432 1000000000 mA →
            NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk' sd ob' res' mA tolOrd tolCut = some (ok, mO) →
            NKK2MemoSound 218039432 1000000000 mO := by
          intro sk' sd ob' res' mA mO ok hmA h
          unfold NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 at h
          by_cases hct : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).contradiction = true
          · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
          · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hg1 : ((sk'.cSS == 1) && ((res'.head?.map (·.1.modeId)).getD 4 == 6) && ptb.dom.regime != .bh) = true
            · simp only [hg1, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
            · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hg2 : (!(sk'.cSS == 1) && (ptb.dom.regime == .all) && ((res'.head?.map (·.1.modeId)).getD 4 != 4)) = true
              · simp only [hg2, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
              · simp only [hg2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
                cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA tolOrd tolCut with
                | none => rw [hp] at h; cases h
                | some pr =>
                  rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
                  have hm1 := (evalPoolOnlineS3_sound hK2 hHdrP.1 hHdrP.2.1 (by rwa [hHdrP.1, hHdrP.2.1]) hp).1
                  rw [hHdrP.1, hHdrP.2.1] at hm1
                  cases hwi : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).wordIn with
                  | some _ =>
                    simp only [hwi] at h
                    by_cases he : (sk'.cSS == 1) = true
                    · simp only [he, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
                    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                  | none =>
                    simp only [hwi] at h
                    by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).exclWords ob'.k5ExclWords = true
                    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases he : (!(sk'.cSS == 1)) = true
                      · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                      · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                    · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h
        have hSidEx : ∀ (x' : NativeKernel.VoronoiK3.LeafObligation)
            (res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)) (L : List Nat) (mA mB : K2Memo),
            NKK2MemoSound 218039432 1000000000 mA →
            forIn (m := Option) L mA (fun sid' m => do
              let sk' ← skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                Int.ofNat ptb.dom.cSS, Int.ofNat sid']
              let (ok, m') ← NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk' sid' x' res' m tolOrd tolCut
              if !ok then none else pure (ForInStep.yield m')) = some mB →
            NKK2MemoSound 218039432 1000000000 mB ∧
            (∀ sd ∈ L, ∀ sk', skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
              Int.ofNat ptb.dom.cSS, Int.ofNat sd] = some sk' →
              ∃ mIn mOut, NKK2MemoSound 218039432 1000000000 mIn ∧
                NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk' sd x' res' mIn tolOrd tolCut = some (true, mOut)) := by
          intro x' res' L; induction L with
          | nil => intro mA mB hmA hF; simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF; subst hF; exact ⟨hmA, fun _ h => by cases h⟩
          | cons sd _ ihS =>
            intro mA mB hmA hF; simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hsk' : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d, Int.ofNat ptb.dom.cSS, Int.ofNat sd] with
            | none => rw [hsk'] at hF; cases hF
            | some sk' =>
              rw [hsk'] at hF; dsimp only at hF
              cases hc : NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk' sd x' res' mA tolOrd tolCut with
              | none => rw [hc] at hF; cases hF
              | some okm =>
                rcases okm with ⟨ok, mOut⟩; rw [hc] at hF; cases ok
                · simp at hF
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
                  have hRec := ihS mOut mB (hMemoOne hmA hc) hF
                  exact ⟨hRec.1, fun s2 hmem sk2 hsk2 => by
                    rcases List.mem_cons.mp hmem with rfl | hr
                    · rw [hsk'] at hsk2; cases hsk2; exact ⟨mA, mOut, hmA, hc⟩
                    · exact hRec.2 s2 hr sk2 hsk2⟩
        have hForEach : ∀ (L : List NativeKernel.VoronoiK3.LeafObligation) (s0 s1 : K2Memo × Nat)
            (f : NativeKernel.VoronoiK3.LeafObligation → K2Memo × Nat → Option (ForInStep (K2Memo × Nat))),
            (∀ x s fs, NKK2MemoSound 218039432 1000000000 s.1 → f x s = some fs →
              ∃ s', fs = ForInStep.yield s' ∧ NKK2MemoSound 218039432 1000000000 s'.1 ∧
                (x = ob → ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
                  (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0) ∧
                  (∀ r ∈ resolved, r.1.modeId = 0 ∨ r.1.modeId = 1) ∧
                  NKK2MemoSound 218039432 1000000000 mIn ∧
                  NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))) →
            NKK2MemoSound 218039432 1000000000 s0.1 →
            forIn L s0 f = some s1 → ob ∈ L →
            ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
              (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0) ∧
              (∀ r ∈ resolved, r.1.modeId = 0 ∨ r.1.modeId = 1) ∧
              NKK2MemoSound 218039432 1000000000 mIn ∧
              NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut) := by
          intro L; induction L with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons x xs ih =>
            intro s0 s1 f hSt hm hF hM
            simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hfx : f x s0 with
            | none => rw [hfx] at hF; cases hF
            | some fs =>
              obtain ⟨s', rfl, hm', hOb⟩ := hSt x s0 fs hm hfx
              rw [hfx] at hF; dsimp only at hF
              rcases List.mem_cons.mp hM with rfl | hr
              · exact hOb rfl
              · exact ih s' s1 f hSt hm' hF hr
        have hRes := hForEach obs (memo0, 0) finPair _ (fun x s fs hm hs => by
          by_cases hx : x = ob
          · subst hx
            simp only [hkind, hLf] at hs
            by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
            · simp only [hEmpty, ↓reduceIte] at hs; cases hs
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
              have hRefNE : lf.refs.toList ≠ [] := fun hn => by
                have hsz : lf.refs.size = 0 := by simpa [Array.length_toList] using congrArg List.length hn
                simp [Array.isEmpty, hsz] at hEmpty
              cases hR : forIn (m := Option) lf.refs [] _ with
              | none => rw [hR] at hs; cases hs
              | some resolved =>
                rw [hR] at hs; dsimp only at hs
                rw [← Array.forIn_toList] at hR
                obtain ⟨hDenR, hNEf⟩ := resolveRef_inv' bun btUniv (fun tb => tb.den = bun.den)
                  lf.refs.toList [] resolved (by simp) (fun _ _ _ _ _ _ _ => rfl) hR
                have hResNE := hNEf (Or.inr hRefNE)
                have hAllM : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (resolveRef_inv' bun btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    intro r hr; rw [hM r hr]
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ => simpa using (hM r0 (hResC ▸ List.mem_cons_self)).symm
                have hM01Res : ∀ r ∈ resolved, r.1.modeId = 0 ∨ r.1.modeId = 1 :=
                  (resolveRef_inv' bun btUniv (fun tb => tb.modeId = 0 ∨ tb.modeId = 1)
                    lf.refs.toList [] resolved (by simp) (fun rf hrf _ _ _ _ _ => hMode01 rf hrf) hR).1
                cases hSid : forIn (m := Option) x.sids s.1 _ with
                | none => rw [hSid] at hs; cases hs
                | some mNext =>
                  rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                  obtain ⟨hmN, hHit⟩ := hSidEx x resolved x.sids s.1 mNext hm hSid
                  exact ⟨(mNext, s.2 + 1), rfl, hmN, fun _ =>
                    let ⟨mi, mo, hmi, hco⟩ := hHit sid hsid sk hSkFind
                    ⟨resolved, mi, mo, hResNE, hDenR, hAllM, hM01Res, hmi, hco⟩⟩
          · cases hk : x.kind with
            | empty | cand | k5 =>
              simp only [hk, Option.pure_def, Option.some.injEq] at hs; subst hs
              exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
            | active lid' =>
              simp only [hk] at hs
              cases hlf' : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                  m.insert #[Int.ofNat lf'.leafId] lf')
                  (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid'] with
              | none =>
                simp only [hlf', Option.pure_def, Option.some.injEq] at hs; subst hs
                exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
              | some lf' =>
                simp only [hlf'] at hs
                by_cases hEmpty : (lf'.refs.isEmpty || 3 < lf'.refs.size) = true
                · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                  cases hR : forIn (m := Option) lf'.refs [] _ with
                  | none => rw [hR] at hs; cases hs
                  | some res' =>
                    rw [hR] at hs; dsimp only at hs
                    cases hSid : forIn (m := Option) x.sids s.1 _ with
                    | none => rw [hSid] at hs; cases hs
                    | some mNext =>
                      rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                      exact ⟨(mNext, s.2 + 1), rfl, (hSidEx x res' x.sids s.1 mNext hm hSid).1, fun heq => absurd heq hx⟩) hm0 hObsLoop hob
        obtain ⟨resolved, mIn, mOut, hResNE, hDenR, hAllM, hM01Res, hmIn, hOneChk⟩ := hRes
        have hOut := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.checkOneLeafSidS3_bound_sound hK2 hHdrP.1 hHdrP.2.1 hHdrP.2.2 hNotAll hGMaxB
          hNotEar hResNE hDenR hAllM (by rwa [hHdrP.1, hHdrP.2.1]) hOneChk hKPos hH hEar hExclLen hwin
        exact schema3BoundOutcome_engine0_excluded_of_mode D hT ha0 hK3 hSkK hGMaxB hWLenD hWSumPos hWLe hBHPos
          hM01Res hOut.2 mirror hAlign

private theorem checkK3Schema3BundleFixed_engine3_excluded_of_mode
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int} {skelBank : K2Map (Array Int) SkelS3}
    {memo0 memoFin : K2Memo} {tolOrd tolCut : Int} {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 memo0)
    (hChk : checkK3Schema3BundleFixedWithMemo dpData ptreeData skelBank memo0 tolOrd tolCut =
      some (pi, nChk, memoFin))
    {bun : DPBundleS3} {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hBun : decodeDPBundleS3 dpData = some bun)
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb)
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs)
    (hK3 : 3 ≤ ptb.dom.K) (hGMaxB : ptb.dom.gMax < 2 ^ 16)
    {ob : NativeKernel.VoronoiK3.LeafObligation} (hob : ob ∈ obs)
    {lid : Nat} (hkind : ob.kind = .active lid)
    {lf : DPLeafS3}
    (hLf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf')
      (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf)
    {sid : Nat} (hsid : sid ∈ ob.sids)
    {sk : SkelS3} {skMeta : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
    (hSkFind : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
      Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk)
    (hEar : sk.cSS = 1) (hSkK : sk.K = ptb.dom.K) (hSkWF : checkSkelS3WF sk = true)
    (hH : sk.hShell = skMeta.hShell)
    (hEarM : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 ptb.dom sk sid ob.constraints).exclWords, w.length = ptb.dom.K)
    (hAllModes : ∀ (r1 r2 : DPTableRefS3), r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
      (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId)
    (hMode45 : ∀ r ∈ lf.refs.toList,
      (bun.baseTables.getD r.bid default).modeId = 4 ∨
      (bun.baseTables.getD r.bid default).modeId = 5)
    {word : List Nat} (hWSumPos : 0 < word.sum)
    (hEarFmWordPos : ∀ mode0, mode0 = 4 ∨ mode0 = 5 →
      1 ≤ (rotateWordLeft (mkSkelMetaS3 sk mode0).fu word).getD 1 0)
    (hwin : wordInObligation (ofNKDomainSpec ptb.dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (_hM : modeId = 4 ∨ modeId = 5) (path : Nat → Nat × Nat),
      let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
      (∀ t, path t ∈ statesForModeS3 true modeId ptb.dom.gMax) →
      (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId ptb.dom.gMax (path t)) →
      DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.SkelS3CoverAlignE3 D hT ha0 sk modeId ptb.dom.gMax true execWord path mirror) :
    False := by
  obtain ⟨_, hWLen, _, hWMax, _, _, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = ptb.dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWLe : ∀ i < ptb.dom.K, word.getD i 0 ≤ ptb.dom.gMax := fun i hi => by
    have hlt : i < word.length := by omega
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ (by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt))
  unfold checkK3Schema3BundleFixedWithMemo at hChk
  simp only [hBun, hPtb, Bind.bind, Option.bind] at hChk
  by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
      bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
      bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
      bun.den ≤ 0) = true
  · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
  · simp only [hHdr, Bool.false_eq_true, ↓reduceIte, hVal] at hChk
    have hHdrP : bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den := by
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at hHdr
      exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
    cases hBtLoop : (forIn (m := Option) bun.baseTables
        (#[] : Array (Array V301 × Array E301 × Array V301)) _) with
    | none => rw [hBtLoop] at hChk; cases hChk
    | some btUniv =>
      rw [hBtLoop] at hChk; dsimp only at hChk
      cases hObsLoop : (forIn (m := Option) obs (memo0, 0) _) with
      | none => rw [hObsLoop] at hChk; cases hChk
      | some finPair =>
        have hMemoOne : ∀ {sk' : SkelS3} {sd : Nat} {ob' : NativeKernel.VoronoiK3.LeafObligation}
            {res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)} {mA mO : K2Memo} {ok : Bool},
            NKK2MemoSound 218039432 1000000000 mA →
            checkOneLeafSidS3Fixed bun ptb.dom sk' sd ob' res' mA tolOrd tolCut = some (ok, mO) →
            NKK2MemoSound 218039432 1000000000 mO := by
          intro sk' sd ob' res' mA mO ok hmA h
          have := checkOneLeafSidS3Fixed_memo_sound hK2 hHdrP.1 hHdrP.2.1 hmA h
          exact this
        have hSidEx : ∀ (x' : NativeKernel.VoronoiK3.LeafObligation)
            (res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)) (L : List Nat) (mA mB : K2Memo),
            NKK2MemoSound 218039432 1000000000 mA →
            forIn (m := Option) L mA (fun sid' m => do
              let sk' ← skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                Int.ofNat ptb.dom.cSS, Int.ofNat sid']
              let (ok, m') ← checkOneLeafSidS3Fixed bun ptb.dom sk' sid' x' res' m tolOrd tolCut
              if !ok then none else pure (ForInStep.yield m')) = some mB →
            NKK2MemoSound 218039432 1000000000 mB ∧
            (∀ sd ∈ L, ∀ sk', skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
              Int.ofNat ptb.dom.cSS, Int.ofNat sd] = some sk' →
              ∃ mIn mOut, NKK2MemoSound 218039432 1000000000 mIn ∧
                checkOneLeafSidS3Fixed bun ptb.dom sk' sd x' res' mIn tolOrd tolCut = some (true, mOut)) := by
          intro x' res' L; induction L with
          | nil => intro mA mB hmA hF; simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF; subst hF; exact ⟨hmA, fun _ h => by cases h⟩
          | cons sd _ ihS =>
            intro mA mB hmA hF; simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hsk' : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d, Int.ofNat ptb.dom.cSS, Int.ofNat sd] with
            | none => rw [hsk'] at hF; cases hF
            | some sk' =>
              rw [hsk'] at hF; dsimp only at hF
              cases hc : checkOneLeafSidS3Fixed bun ptb.dom sk' sd x' res' mA tolOrd tolCut with
              | none => rw [hc] at hF; cases hF
              | some okm =>
                rcases okm with ⟨ok, mOut⟩; rw [hc] at hF; cases ok
                · simp at hF
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
                  have hRec := ihS mOut mB (hMemoOne hmA hc) hF
                  exact ⟨hRec.1, fun s2 hmem sk2 hsk2 => by
                    rcases List.mem_cons.mp hmem with rfl | hr
                    · rw [hsk'] at hsk2; cases hsk2; exact ⟨mA, mOut, hmA, hc⟩
                    · exact hRec.2 s2 hr sk2 hsk2⟩
        have hForEach : ∀ (L : List NativeKernel.VoronoiK3.LeafObligation) (s0 s1 : K2Memo × Nat)
            (f : NativeKernel.VoronoiK3.LeafObligation → K2Memo × Nat → Option (ForInStep (K2Memo × Nat))),
            (∀ x s fs, NKK2MemoSound 218039432 1000000000 s.1 → f x s = some fs →
              ∃ s', fs = ForInStep.yield s' ∧ NKK2MemoSound 218039432 1000000000 s'.1 ∧
                (x = ob → ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
                  (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4) ∧
                  ((resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨ (resolved.head?.map (·.1.modeId)).getD 4 = 5) ∧
                  NKK2MemoSound 218039432 1000000000 mIn ∧
                  checkOneLeafSidS3Fixed bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))) →
            NKK2MemoSound 218039432 1000000000 s0.1 →
            forIn L s0 f = some s1 → ob ∈ L →
            ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
              (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4) ∧
              ((resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨ (resolved.head?.map (·.1.modeId)).getD 4 = 5) ∧
              NKK2MemoSound 218039432 1000000000 mIn ∧
              checkOneLeafSidS3Fixed bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut) := by
          intro L; induction L with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons x xs ih =>
            intro s0 s1 f hSt hm hF hM
            simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hfx : f x s0 with
            | none => rw [hfx] at hF; cases hF
            | some fs =>
              obtain ⟨s', rfl, hm', hOb⟩ := hSt x s0 fs hm hfx
              rw [hfx] at hF; dsimp only at hF
              rcases List.mem_cons.mp hM with rfl | hr
              · exact hOb rfl
              · exact ih s' s1 f hSt hm' hF hr
        have hRes := hForEach obs (memo0, 0) finPair _ (fun x s fs hm hs => by
          by_cases hx : x = ob
          · subst hx
            simp only [hkind, hLf] at hs
            by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
            · simp only [hEmpty, ↓reduceIte] at hs; cases hs
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
              have hRefNE : lf.refs.toList ≠ [] := fun hn => by
                have hsz : lf.refs.size = 0 := by simpa [Array.length_toList] using congrArg List.length hn
                simp [Array.isEmpty, hsz] at hEmpty
              cases hR : forIn (m := Option) lf.refs [] _ with
              | none => rw [hR] at hs; cases hs
              | some resolved =>
                rw [hR] at hs; dsimp only at hs
                rw [← Array.forIn_toList] at hR
                obtain ⟨hDenR, hNEf⟩ := resolveRef_inv' bun btUniv (fun tb => tb.den = bun.den)
                  lf.refs.toList [] resolved (by simp) (fun _ _ _ _ _ _ _ => rfl) hR
                have hResNE := hNEf (Or.inr hRefNE)
                have hAllM : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (resolveRef_inv' bun btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    intro r hr; rw [hM r hr]
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ => simpa using (hM r0 (hResC ▸ List.mem_cons_self)).symm
                have hM45 : (resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨
                    (resolved.head?.map (·.1.modeId)).getD 4 = 5 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (resolveRef_inv' bun btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ =>
                      simpa [hM r0 (hResC ▸ List.mem_cons_self)] using hMode45 hd (hRL ▸ List.mem_cons_self)
                cases hSid : forIn (m := Option) x.sids s.1 _ with
                | none => rw [hSid] at hs; cases hs
                | some mNext =>
                  rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                  obtain ⟨hmN, hHit⟩ := hSidEx x resolved x.sids s.1 mNext hm hSid
                  exact ⟨(mNext, s.2 + 1), rfl, hmN, fun _ =>
                    let ⟨mi, mo, hmi, hco⟩ := hHit sid hsid sk hSkFind
                    ⟨resolved, mi, mo, hResNE, hDenR, hAllM, hM45, hmi, hco⟩⟩
          · cases hk : x.kind with
            | empty | cand | k5 =>
              simp only [hk, Option.pure_def, Option.some.injEq] at hs; subst hs
              exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
            | active lid' =>
              simp only [hk] at hs
              cases hlf' : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                  m.insert #[Int.ofNat lf'.leafId] lf')
                  (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid'] with
              | none =>
                simp only [hlf', Option.pure_def, Option.some.injEq] at hs; subst hs
                exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
              | some lf' =>
                simp only [hlf'] at hs
                by_cases hEmpty : (lf'.refs.isEmpty || 3 < lf'.refs.size) = true
                · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                  cases hR : forIn (m := Option) lf'.refs [] _ with
                  | none => rw [hR] at hs; cases hs
                  | some res' =>
                    rw [hR] at hs; dsimp only at hs
                    cases hSid : forIn (m := Option) x.sids s.1 _ with
                    | none => rw [hSid] at hs; cases hs
                    | some mNext =>
                      rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                      exact ⟨(mNext, s.2 + 1), rfl, (hSidEx x res' x.sids s.1 mNext hm hSid).1, fun heq => absurd heq hx⟩) hm0 hObsLoop hob
        obtain ⟨resolved, mIn, mOut, hResNE, hDenR, hAllM, hM45, hmIn, hOneChk⟩ := hRes
        have hOut := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.checkOneLeafSidS3Fixed_bound_sound hK2 hHdrP.1 hHdrP.2.1 hHdrP.2.2 hK3 hGMaxB
          hEar hSkK hSkWF hResNE hDenR hAllM hM45 (by rwa [hHdrP.1, hHdrP.2.1]) hOneChk hH hEarM hExclLen hwin
        exact schema3BoundOutcome_engine3_excluded_of_mode D hT ha0 hK3 hSkK hGMaxB hSkWF hWLenD hWSumPos hWLe
          hEarFmWordPos hOut.2 mirror hAlign

/-- Static metadata lookup for ANY `(dpPayloads, li, pi)` pair in `DPPart00..07`. -/
private theorem dpPart_staticMeta_of_pair
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hMemShard : (dpPayloads = DPPart00.payloads ∧ pairs = DPCheckHelper.dpPart00Pairs) ∨
      (dpPayloads = DPPart01.payloads ∧ pairs = DPCheckHelper.dpPart01Pairs) ∨
      (dpPayloads = DPPart02.payloads ∧ pairs = DPCheckHelper.dpPart02Pairs) ∨
      (dpPayloads = DPPart03.payloads ∧ pairs = DPCheckHelper.dpPart03Pairs) ∨
      (dpPayloads = DPPart04.payloads ∧ pairs = DPCheckHelper.dpPart04Pairs) ∨
      (dpPayloads = DPPart05.payloads ∧ pairs = DPCheckHelper.dpPart05Pairs) ∨
      (dpPayloads = DPPart06.payloads ∧ pairs = DPCheckHelper.dpPart06Pairs) ∨
      (dpPayloads = DPPart07.payloads ∧ pairs = DPCheckHelper.dpPart07Pairs))
    {sd dp pt : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    (hPt : PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun)
    {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle pt = some ptb)
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs) :
    (0 < bun.den ∧ bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧
     3 ≤ ptb.dom.K ∧ 2 ≤ ptb.dom.d ∧ ptb.dom.d ≤ 5 ∧ ptb.dom.cSS ≤ 1 ∧
     ptb.dom.gMax < 2 ^ 16 ∧ 0 < ptb.dom.B ∧
     (ptb.dom.cSS = 0 → ptb.dom.regime ≠ .all) ∧
     (ptb.dom.cSS = 1 → ptb.dom.regime = .all)) ∧
    (∀ ob ∈ obs, ∀ lid, ob.kind = .active lid → ∀ lf,
      (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
        m.insert #[Int.ofNat lf'.leafId] lf')
        (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf →
      (1 ≤ lf.refs.size ∧ lf.refs.size ≤ 3) ∧
      (∀ r1 r2 : DPTableRefS3, r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
        (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId) ∧
      (∀ r ∈ lf.refs.toList,
        if ptb.dom.cSS = 0 then
          (bun.baseTables.getD r.bid default).modeId = 0 ∨ (bun.baseTables.getD r.bid default).modeId = 1
        else
          (bun.baseTables.getD r.bid default).modeId = 4 ∨ (bun.baseTables.getD r.bid default).modeId = 5) ∧
      (∀ sid ∈ ob.sids, ∀ sk,
        sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
          Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk →
        sk.cSS = ptb.dom.cSS ∧ sk.K = ptb.dom.K ∧ sk.d = ptb.dom.d)) := by
  have hAll := dpPart_all64_staticMeta_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.checkDPPartAll64StaticMeta at hAll
  rw [hSd, Option.bind_some, hSb] at hAll; dsimp only at hAll
  simp only [Bool.and_eq_true] at hAll
  rcases hMemShard with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.1.1.1.1.1 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.1.1.1.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.1.1.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.1.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.1.2 hMem hDp hPt hBun hPtb hVal
  · exact dpPart_staticMeta_sound (_skelData := sd) hAll.2 hMem hDp hPt hBun hPtb hVal

/-- Extract active-leaf metadata directly from `DPPart00..07` using only `pi`. -/
private theorem dpPart_staticMeta_of_pi
    {sd dp pt : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSd : SkelBank00.skel_bank_2054.decode = some sd)
    (hSb : decodeSkelBankS3 sd = some sb)
    {pi : Nat} (hPi : pi < 64)
    {b : PartitionTreeBundle}
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPi)) = some b)
    {obs : List DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation}
    (_hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation} (_hobMem : ob ∈ obs)
    {lid : Nat} (_hkind : ob.kind = .active lid)
    (hDpOk : ∃ (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) (li : Nat),
      ((dpPayloads = DPPart00.payloads ∧ pairs = DPCheckHelper.dpPart00Pairs) ∨
       (dpPayloads = DPPart01.payloads ∧ pairs = DPCheckHelper.dpPart01Pairs) ∨
       (dpPayloads = DPPart02.payloads ∧ pairs = DPCheckHelper.dpPart02Pairs) ∨
       (dpPayloads = DPPart03.payloads ∧ pairs = DPCheckHelper.dpPart03Pairs) ∨
       (dpPayloads = DPPart04.payloads ∧ pairs = DPCheckHelper.dpPart04Pairs) ∨
       (dpPayloads = DPPart05.payloads ∧ pairs = DPCheckHelper.dpPart05Pairs) ∨
       (dpPayloads = DPPart06.payloads ∧ pairs = DPCheckHelper.dpPart06Pairs) ∨
       (dpPayloads = DPPart07.payloads ∧ pairs = DPCheckHelper.dpPart07Pairs)) ∧
      (li, pi) ∈ pairs ∧
      dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    (hPt : PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun)
    {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle pt = some ptb)
    {obsNK : List NativeKernel.VoronoiK3.LeafObligation}
    (hValNK : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obsNK)
    {obNK : NativeKernel.VoronoiK3.LeafObligation} (hObNK : obNK ∈ obsNK)
    (hKindNK : obNK.kind = .active lid)
    {lf : DPLeafS3}
    (hLf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf')
      (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf) :
    (∀ r1 r2 : DPTableRefS3, r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
      (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId) ∧
    (∀ r ∈ lf.refs.toList,
      if ptb.dom.cSS = 0 then
        (bun.baseTables.getD r.bid default).modeId = 0 ∨ (bun.baseTables.getD r.bid default).modeId = 1
      else
        (bun.baseTables.getD r.bid default).modeId = 4 ∨ (bun.baseTables.getD r.bid default).modeId = 5) := by
  obtain ⟨dpPayloads, pairs, li, hSh, hMem, hDp⟩ := hDpOk
  have hM := (dpPart_staticMeta_of_pair hSh hSd hSb hMem hDp hPt hBun hPtb hValNK).2 obNK hObNK lid hKindNK lf hLf
  exact ⟨hM.2.1, hM.2.2.1⟩

/-- Verified `eng3_active_owners_ok` extractor giving `hLf` directly for `bunF`. -/
private theorem eng3_active_owner_extract
    {pls : Array Payload} {li pi : Nat} (hEng : (pls, li, pi) ∈ eng3Pairs)
    {dpF pt : Array Int} (hDpF : pls[li]?.bind (fun p : Payload => p.decode) = some dpF)
    (_hPt : PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt)
    {bunF : DPBundleS3} (hBunF : decodeDPBundleS3 dpF = some bunF)
    (hPi : pi < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPi)) = some b)
    {obs : List DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation} (hobMem : ob ∈ obs)
    {lid : Nat} (hkind : ob.kind = .active lid)
    (hNotPhys : (pi, lid) ∉ physPart00OwnerPairs) :
    ∃ lf : DPLeafS3,
      (bunF.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
        m.insert #[Int.ofNat lf'.leafId] lf')
        (K2Map.empty (max 32 (bunF.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf := by
  have h := List.all_eq_true.mp eng3_active_owners_ok (pls, li, pi) hEng
  dsimp only at h
  have hBindD : pls[li]?.bind (fun p => p.decode >>= decodeDPBundleS3) = some bunF := by
    cases hA : pls[li]? with
    | none => simp [hA] at hDpF
    | some p => simp only [hA, Option.bind_some] at hDpF ⊢; rw [hDpF]; exact hBunF
  have hPtSz : pi < PartitionTree.ptreePayloads.size := by show pi < 64; exact hPi
  have hBindP : PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload = some b := by
    rw [Array.getElem?_eq_getElem hPtSz]; dsimp only [Option.bind]; exact hPtDec
  rw [hBindD, hBindP] at h; dsimp only at h
  rw [show validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at h
  dsimp only at h
  have hOb := List.all_eq_true.mp h ob hobMem
  rw [hkind] at hOb; dsimp only at hOb
  have hSome := (Bool.or_eq_true _ _).mp hOb |>.resolve_left (by simp [hNotPhys])
  exact Option.isSome_iff_exists.mp hSome

/-- Exact `tri.B = b.dom.B` check for all `PhysPart00` triangulations matching `(b.dom.sids, b.dom.K)`. -/
def checkPhysPart00TriBMatch : Bool :=
  (List.range 7).all fun j =>
    match PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
    | none => false
    | some cert =>
      cert.words.toList.all fun tri =>
        physPart00OwnerPairs.all fun (pi, _) =>
          match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | none => false
          | some b =>
            !(b.dom.sids.contains tri.sid && tri.word.length == b.dom.K) ||
            (tri.B == b.dom.B)

theorem physPart00_tri_B_match_ok : checkPhysPart00TriBMatch = true := by
  native_decide

/-- Check every `physPart00OwnerPairs` entry has `b.dom.cSS = 0`. -/
theorem physPart00_cSS0_ok :
    physPart00OwnerPairs.all (fun (pi, _) =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | some b => b.dom.cSS == 0 | none => false) = true := by
  native_decide

/-- Check every `k3Tree` sub-box with `d = 4` and `gTip.lo ≠ 0` has `c1 = 1 ∧ c2 = 0`. -/
theorem k3Tree_d4_gTipPos_pockets_ok :
    (actualKernelSubBoxes .k3Tree).all (fun (_, b) =>
      !(b.d.lo == 4 && b.d.hi == 4 && b.gTip.lo != 0) ||
      (b.c1.lo == 1 && b.c1.hi == 1 && b.c2.lo == 0 && b.c2.hi == 0)) = true := by
  native_decide

/-- Check every `cand11` bundle with `cSS = 1` is `pt = 58` and only appears in `md[26]` (`gTip.lo ≥ 1`). -/
theorem cand11_cSS1_gTipPos_ok :
    ptreeCandB16Idxs.all (fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | some b => (b.dom.cSS != 1) ||
          (pi == 58 && k3TreeSubBoxTable.all fun e =>
            !e.ptreeIdxs.contains pi || (1 ≤ e.gTipLo))
      | none => false) = true := by
  native_decide

/-- Helper: positive word in `ob.constraints` equals `obPosWords ob` when `checkBundleKindPosUniq` holds. -/
private lemma ob_pos_word_mem_of_check {idxs : List Nat} {k : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafKind}
    (hOk : DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.checkBundleKindPosUniq idxs k = true)
    {pi : Nat} (hPi : pi < 64) (hMem : pi ∈ idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPi)) = some b)
    {obs : List DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = k)
    {ws : List (List Nat)} (hWsMem : (.wordInSet ws, true) ∈ ob.constraints) :
    ws = obPosWords ob := by
  have h := List.all_eq_true.mp hOk pi hMem
  have hPtSz : pi < PartitionTree.ptreePayloads.size := by show pi < 64; exact hPi
  rw [Array.getElem?_eq_getElem hPtSz] at h; dsimp only [Option.bind] at h; rw [hPtDec] at h; dsimp only at h
  rw [show validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at h
  dsimp only at h
  have hO := List.all_eq_true.mp h ob hobMem
  rw [hkind] at hO; simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hO
  have hP := List.all_eq_true.mp hO.2 (.wordInSet ws, true)
    (List.mem_filter.mpr ⟨hWsMem, rfl⟩)
  exact beq_iff_eq.mp hP

/-- Helper: transport `(hShell, word)` through `checkDihAtEq hS w ohS ow s m = true` (`d = 3`). -/
private lemma checkDihAtEq_transport
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (hWEq : canonicalDihedralWord D hT ha0 hK sh false = w)
    (hOhLen : ohS.length = K) (hOwLen : ow.length = K)
    (hEq : checkDihAtEq hS w ohS ow s m = true) :
    ∃ (sh' : Nat) (hK' : shellCount (optReflectCover m D) = K),
      (canonicalDihedralHShell (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false).toList = ohS ∧
      canonicalDihedralWord (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false = ow := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hHSz : hS.length = K := by
    rw [← hHSEq, Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hWSz : w.length = K := by rw [← hWEq]; exact canonicalDihedralWord_length D hT ha0 hK sh false
  unfold checkDihAtEq at hEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
  obtain ⟨⟨_, hDH⟩, hDW⟩ := hEq
  cases m with
  | false =>
    refine ⟨sh + s, hK, ?_, ?_⟩
    · apply List.ext_getElem (by
        rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hOhLen])
      intro j h1 h2
      have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK (sh + s) false hj
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s + j) hKPos)
      have hSz1 : (canonicalDihedralHShell D hT ha0 hK (sh + s) false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hSz0 : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hRg : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK (sh + s) false ⟨j, hj⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false ⟨(s + j) % K, Nat.mod_lt _ hKPos⟩ := by
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
        congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
        rw [mod_add_mod_cyc', Nat.add_assoc]
      have hE : (canonicalDihedralHShell D hT ha0 hK (sh + s) false).getD j 0 = ohS.getD j 0 := by
        rw [hL, hRg, ← hR,
          show (canonicalDihedralHShell D hT ha0 hK sh false).getD ((s + j) % K) 0 =
            hS.getD ((s + j) % K) 0 by rw [← hHSEq]; simp [List.getD, Array.getD, hSz0, Nat.mod_lt _ hKPos],
          ← hDH]; unfold dihAt; simp [List.getD, hHSz, hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSz1.symm ▸ hj), Option.getD_some] at hE
      exact hE
    · apply List.ext_getElem (by rw [canonicalDihedralWord_length, hOwLen])
      intro j h1 h2
      have hj : j < K := by rwa [← canonicalDihedralWord_length D hT ha0 hK (sh + s) false]
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD D hT ha0 hK (sh + s) false hj
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD D hT ha0 hK sh false (Nat.mod_lt (s + j) hKPos)
      have hRg : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK (sh + s) false ⟨j, hj⟩ =
          DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false ⟨(s + j) % K, Nat.mod_lt _ hKPos⟩ := by
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
        congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
        rw [mod_add_mod_cyc', Nat.add_assoc]
      have hE : (canonicalDihedralWord D hT ha0 hK (sh + s) false).getD j 0 = ow.getD j 0 := by
        rw [hL, hRg, ← hR, hWEq, ← hDW]; unfold dihAt; simp [List.getD, hWSz, hj]
      have h1' : j < (canonicalDihedralWord D hT ha0 hK (sh + s) false).length := h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2,
          Option.getD_some, Option.getD_some] at hE
      exact hE
  | true =>
    obtain ⟨sh0, _, hRMir⟩ := DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK
    let sh' := (sh0 + K - (sh + s) % K) % K
    have hK' : shellCount (optReflectCover true D) = K := (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK
    have hRing (j : Nat) (hj : j < K) :
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing (optReflectCover true D) (optReflectCover_residualTarget true D hT)
          ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false ⟨j, hj⟩ =
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK sh false ⟨(s % K + K - j) % K, Nat.mod_lt _ hKPos⟩ := by
      have h1 := hRMir (sh + s) ⟨j, hj⟩
      change DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D)
        (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT)
        ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0)
        ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK) sh' false ⟨j, hj⟩ = _
      rw [h1]
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
      congr 1; apply Fin.ext; dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      rw [Nat.add_mod_mod]
      set a := sh % K; set b := s % K
      have ha := Nat.mod_lt sh hKPos; have hb := Nat.mod_lt s hKPos
      rw [show (sh + s) % K = (a + b) % K by rw [Nat.add_mod sh, Nat.add_mod a],
          show (sh + (b + K - j)) % K = (a + (b + K - j)) % K by rw [Nat.add_mod sh, Nat.add_mod a]; simp [a]]
      by_cases hc : a + b < K
      · rw [Nat.mod_eq_of_lt hc]; congr 1; omega
      · rw [show (a + b) % K = a + b - K by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
            show a + (b + K - j) = (a + b - K + K - j) + K by omega, Nat.add_mod_right]
    refine ⟨sh', hK', ?_, ?_⟩
    · apply List.ext_getElem (by
        rw [Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell, hOhLen])
      intro j h1 h2
      have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD (optReflectCover true D)
        (optReflectCover_residualTarget true D hT) ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false hj
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s % K + K - j) hKPos)
      have hSz1 : (canonicalDihedralHShell (optReflectCover true D) (optReflectCover_residualTarget true D hT)
          ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hSz0 : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
        simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hE : (canonicalDihedralHShell (optReflectCover true D) (optReflectCover_residualTarget true D hT)
          ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).getD j 0 = ohS.getD j 0 := by
        rw [hL, hRing j hj]
        change interiorNeighborCount (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D) _ = _
        rw [DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D, ← hR,
          show (canonicalDihedralHShell D hT ha0 hK sh false).getD ((s % K + K - j) % K) 0 =
            hS.getD ((s % K + K - j) % K) 0 by rw [← hHSEq]; simp [List.getD, Array.getD, hSz0, Nat.mod_lt _ hKPos],
          ← hDH]; unfold dihAt; simp [List.getD, hHSz, hj]
      simpa [List.getD, Array.getD, hSz1, hj, h2] using hE
    · apply List.ext_getElem (by rw [canonicalDihedralWord_length, hOwLen])
      intro j h1 h2
      have hj : j < K := by rwa [← canonicalDihedralWord_length (optReflectCover true D) _ _ hK' sh' false]
      have hL := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD (optReflectCover true D)
        (optReflectCover_residualTarget true D hT) ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false hj
      have hR := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD D hT ha0 hK sh false (Nat.mod_lt (s % K + K - j) hKPos)
      have hE : (canonicalDihedralWord (optReflectCover true D) (optReflectCover_residualTarget true D hT)
          ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).getD j 0 = ow.getD j 0 := by
        rw [hL, hRing j hj]
        change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D) _ = _
        rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_fanDegree D hT.1, ← hR, hWEq, ← hDW]
        unfold dihAt; simp [List.getD, hWSz, hj]
      simpa [List.getD, h1, h2] using hE

/-- Helper: `hB17` direct `candB17` exclusion using parity-preserving `findDih02Pres` +
`d4EdgeChord_transport_dih02` (zero `(1,3)` twin collision!). -/
private theorem candB17_kill_via_pres
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hPure : pureShellSites D = ∅)
    (hM : D.m = 30) (hB : D.B = 17)
    (sh : Nat) (hK : shellCount D = 9)
    {hS w : List Nat}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (hWEq : canonicalDihedralWord D hT ha0 hK sh false = w)
    (h34 : hS.all (fun x => x == 3 || x == 4) = true)
    (hChord02 : ∀ p0 p1 p2 p3,
      (List.range 9).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3] →
      D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1))
    (hHit :
      (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.candB17PhysLeafIdxsFixed.filterMap fun j =>
        (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
          (fun (_, c) => c.words.toList.any fun t =>
            (findDih02Pres 9 hS w (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true) :
    False := by
  have hD4 : deepCount D = 4 := by have := site_decomposition D; omega
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hCoreTab := DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.candB17_all369_coreForm_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.checkCandB17All369CoreForm at hCoreTab
  have hPTab := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.candB17_all369_paired_k1_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkCandB17All369PairedK1 at hPTab
  simp only [Bool.and_eq_true] at hCoreTab hPTab
  have hPureM (m : Bool) : pureShellSites (optReflectCover m D) = ∅ := by
    cases m <;> [exact hPure; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D).trans hPure]
  rcases hHit with hP | h14 | h17
  · obtain ⟨⟨j, cert⟩, hCMem, hTA⟩ := List.any_eq_true.mp hP
    obtain ⟨j', hjMem, hMap⟩ := List.mem_filterMap.mp hCMem
    cases hOpt : PartitionTree.physLeafPayloads[j']?.bind decodePhysLeafBundleFromPayload with
    | none => rw [hOpt] at hMap; simp at hMap
    | some c' =>
      rw [hOpt] at hMap; simp only [Option.map_some, Option.some.injEq] at hMap; cases hMap
      have hjLt : j < PartitionTree.physLeafPayloads.size := by
        by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hOpt; cases hOpt
      rw [Array.getElem?_eq_getElem hjLt] at hOpt
      obtain ⟨tri, hTriMem, hSome⟩ := List.any_eq_true.mp hTA
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hSome
      obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
      have hwiSz : wi < cert.words.size := by simpa using hwiLt
      have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
        exact (Array.getElem_toList hwiSz).symm.trans hwiEq
      have hPO := List.all_eq_true.mp hPTab.1.1.1.2 (j, cert) hCMem
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPO
      have hTO := hPO.2 tri hTriMem
      have hCO := List.all_eq_true.mp hCoreTab.1 j hjMem
      dsimp only [Option.bind] at hOpt
      rw [Array.getElem?_eq_getElem hjLt] at hCO; dsimp only [Option.bind] at hCO; rw [hOpt] at hCO
      have hCF := List.all_eq_true.mp hCO tri hTriMem
      obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure hClean hD4 hK sh
        hHSEq hWEq h34 (findDih02Pres_sound hFind) hChord02
      have hD4' : deepCount (optReflectCover m D) = 4 := (optReflectCover_deepCount m D).trans hD4
      have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        ((optReflectCover_m m D).trans hM) (hPureM m)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hD4' hK' sh'
        (centralFacesOfTri 17 (triFacesOfPhys tri)) (by rwa [hHS'])
        (fun a b c d hp => hCh' a b c d (by rwa [← hHS']))
      exact DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.candB17_excluded_of_physLeaf5_13_or_H14_H17 hK2 (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hK' sh' _ hCore
        (Or.inl ⟨j, hjLt, cert, wi, hwiSz, hjMem, hOpt,
          by rw [optReflectCover_m, hM]; exact hPO.1.1,
          by rw [optReflectCover_B, hB]; exact hPO.1.2,
          by rw [hTriGet]; exact hTO.1.1,
          by rw [hTriGet]; unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shiftedK1Faces; rw [optReflectCover_B, hB, hW']; exact hTO.2⟩)
  · have h14Sz : 14 < globalOracleAllHermitianPayloads.size := by decide
    cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[14]'h14Sz) with
    | none => simp [Array.getElem?_eq_getElem h14Sz, hD] at h14
    | some arr =>
      simp only [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD, Option.getD_some] at h14
      obtain ⟨cert, hcMem, hcOk⟩ := List.any_eq_true.mp h14
      simp only [Bool.and_eq_true, beq_iff_eq] at hcOk
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hcOk.2
      have hHO := List.all_eq_true.mp hPTab.1.1.2.2 cert
        (List.mem_append_left _ (by simp only [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD, Option.getD_some]; exact hcMem))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHO
      have hCO := List.all_eq_true.mp hCoreTab.2 14 (by simp)
      rw [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD] at hCO
      have hCF := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hCO cert hcMem) |>.resolve_left (by simp [hcOk.1.1])
      simp only [Bool.and_eq_true, beq_iff_eq] at hCF
      obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure hClean hD4 hK sh
        hHSEq hWEq h34 (findDih02Pres_sound hFind) hChord02
      have hD4' : deepCount (optReflectCover m D) = 4 := (optReflectCover_deepCount m D).trans hD4
      have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        ((optReflectCover_m m D).trans hM) (hPureM m)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hD4' hK' sh'
        (centralFacesOfTri 17 cert.k1Faces.toList) (by rw [hHS']; exact hCF.1.2)
        (fun a b c d hp => hCh' a b c d (by rwa [← hHS']))
      let id30 := (List.range 30).toArray
      exact k5_hermitian_iso_excluded_of_rotatedPatch (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hK' sh'
        (centralFacesOfTri 17 cert.k1Faces.toList) hCore 14 h14Sz arr hD cert hcMem
        (by rw [optReflectCover_m, hM]; exact hHO.1.1.1)
        (by rw [optReflectCover_B, hB]; exact hcOk.1.1) hHO.1.1.2 0 false id30 id30
        (by rw [hHO.1.1.1, hcOk.1.1, ← hCF.1.1]; unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shiftedK1Faces; rw [optReflectCover_B, hB, hW']; exact hCF.2)
  · have h17Sz : 17 < globalOracleAllHermitianPayloads.size := by decide
    cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[17]'h17Sz) with
    | none => simp [Array.getElem?_eq_getElem h17Sz, hD] at h17
    | some arr =>
      simp only [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD, Option.getD_some] at h17
      obtain ⟨cert, hcMem, hcOk⟩ := List.any_eq_true.mp h17
      simp only [Bool.and_eq_true, beq_iff_eq] at hcOk
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hcOk.2
      have hHO := List.all_eq_true.mp hPTab.1.1.2.2 cert
        (List.mem_append_right _ (by simp only [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD, Option.getD_some]; exact hcMem))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHO
      have hCO := List.all_eq_true.mp hCoreTab.2 17 (by simp)
      rw [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD] at hCO
      have hCF := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hCO cert hcMem) |>.resolve_left (by simp [hcOk.1.1])
      simp only [Bool.and_eq_true, beq_iff_eq] at hCF
      obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure hClean hD4 hK sh
        hHSEq hWEq h34 (findDih02Pres_sound hFind) hChord02
      have hD4' : deepCount (optReflectCover m D) = 4 := (optReflectCover_deepCount m D).trans hD4
      have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        ((optReflectCover_m m D).trans hM) (hPureM m)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hD4' hK' sh'
        (centralFacesOfTri 17 cert.k1Faces.toList) (by rw [hHS']; exact hCF.1.2)
        (fun a b c d hp => hCh' a b c d (by rwa [← hHS']))
      let id30 := (List.range 30).toArray
      exact k5_hermitian_iso_excluded_of_rotatedPatch (optReflectCover m D)
        (optReflectCover_residualTarget m D hT) ((optReflectCover_attachedLeafCount m D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hK' sh'
        (centralFacesOfTri 17 cert.k1Faces.toList) hCore 17 h17Sz arr hD cert hcMem
        (by rw [optReflectCover_m, hM]; exact hHO.1.1.1)
        (by rw [optReflectCover_B, hB]; exact hcOk.1.1) hHO.1.1.2 0 false id30 id30
        (by rw [hHO.1.1.1, hcOk.1.1, ← hCF.1.1]; unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shiftedK1Faces; rw [optReflectCover_B, hB, hW']; exact hCF.2)

/-- Helper: check `hShellOfFaces B K fs` has length `K` and `wordOfFaces B K fs` has length `K`
for every `H[0..17] ∪ S[0..2]` certificate (`k5Nine_all335_coreForm_ok`). -/
private lemma k5_coreForm_lens {B K : Nat} {fs : Array TriFace}
    (hCoreOk :
      (let d := 30 - B - K
       let dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
       if d == 3 && dddCnt == 0 then DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.checkD3F0CentralForm K
         (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if d == 3 && dddCnt == 1 then DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm K
         (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if d == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm K
         (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else false) = true) :
    (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList).length = K ∧
    (30 - B - K = 3 →
      ((DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList).map (· - 3)).sum =
      4 - ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length ∧
      ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length ≤ 1) := by
  set dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
  set hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces B K fs.toList
  have hLenHS : hS.length = K := by simp [hS, DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces]
  refine ⟨hLenHS, fun hD3 => ?_⟩
  by_cases c0 : dddCnt = 0
  · simp only [hD3, c0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
    unfold DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.checkD3F0CentralForm at hCoreOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hCoreOk
    have hAll345 := hCoreOk.1.1.2; have hMatch := hCoreOk.2
    have hEq : (hS.map (· - 3)).sum =
        ((List.range K).map fun i => (if hS.getD i 0 == 4 then 1 else 0) + (if hS.getD i 0 == 5 then 2 else 0)).sum := by
      congr 1; apply List.ext_getElem (by simp [hLenHS])
      intro i h1 h2; have hi : i < hS.length := by simpa using h1
      have hV := List.all_eq_true.mp hAll345 _ (List.getElem_mem hi)
      simp only [Bool.or_eq_true, beq_iff_eq] at hV
      simp only [List.getElem_map, List.getElem_range, List.getD]
      rcases hV with (h3 | h4) | h5
      · simp [hi, h3]
      · simp [hi, h4]
      · simp [hi, h5]
    rw [hEq, c0]
    have hSplit : ∀ (L : List Nat) (f g : Nat → Nat),
        (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := fun L f g => by
      induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
    have hCnt : ∀ (L : List Nat) (p : Nat → Bool),
        (L.map fun i => if p i then 1 else 0).sum = (L.filter p).length := fun L p => by
      induction L with | nil => simp | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]; by_cases hx : p x <;> simp [hx, ih]; omega
    have hCnt2 : ∀ (L : List Nat) (p : Nat → Bool),
        (L.map fun i => if p i then 2 else 0).sum = 2 * (L.filter p).length := fun L p => by
      induction L with | nil => simp | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]; by_cases hx : p x <;> simp [hx, ih]; omega
    rw [hSplit, hCnt, hCnt2]
    split at hMatch
    · rename_i h5 h4; rw [h5, h4]; exact ⟨rfl, by omega⟩
    · rename_i h5 h4; rw [h5, h4]; exact ⟨rfl, by omega⟩
    · cases hMatch
  · by_cases c1 : dddCnt = 1
    · simp only [hD3, c1, beq_self_eq_true, Bool.and_self, show (1 == 0) = false by decide,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hCoreOk
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm at hCoreOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hCoreOk
      have hAll34 := hCoreOk.1.1.1.2; have hP3 := hCoreOk.1.1.2
      have hEq : (hS.map (· - 3)).sum =
          ((List.range K).map fun i => if hS.getD i 0 == 4 then 1 else 0).sum := by
        congr 1; apply List.ext_getElem (by simp [hLenHS])
        intro i h1 h2; have hi : i < hS.length := by simpa using h1
        have hV := List.all_eq_true.mp hAll34 _ (List.getElem_mem hi)
        simp only [Bool.or_eq_true, beq_iff_eq] at hV
        simp only [List.getElem_map, List.getElem_range, List.getD]
        rcases hV with h3 | h4
        · simp [hi, h3]
        · simp [hi, h4]
      have hCnt : ∀ (L : List Nat) (p : Nat → Bool),
          (L.map fun i => if p i then 1 else 0).sum = (L.filter p).length := fun L p => by
        induction L with | nil => simp | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]; by_cases hx : p x <;> simp [hx, ih]; omega
      rw [hEq, hCnt, hP3, c1]; exact ⟨rfl, by omega⟩
    · simp only [hD3, beq_false_of_ne c0, beq_false_of_ne c1, show (3 == 4) = false by decide,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hCoreOk

/-- Tiny reusable helper: for any `cSS = 0` `SkelS3CoreAlign` with `4`-positions `[p0, p1, p2, p3]`,
`skelHasChord` yields exact `D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1)` with zero modulo mismatch. -/
private lemma d4EdgeChord_css0_of_coreAlign
    {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {sk : SkelS3} {K : Nat} (hK : shellCount D = sk.K) (sh : Nat)
    {hWF : checkSkelS3WF sk = true} (hC0 : sk.cSS = 0) (hSKK : sk.K = K)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    {p0 p1 p2 p3 : Nat}
    (hp : (List.range K).filter (fun i => sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3])
    (hCh : skelHasChord sk (sk.dssDeep.getD p0 0) (sk.dssDeep.getD p2 0) = true) :
    D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1) := by
  have hP := skelS3WFProps_of_check hWF
  obtain ⟨_, hKp, hI2fL⟩ := hP.hCSS0 hC0
  have hPair : ([p0, p1, p2, p3] : List Nat).Pairwise (· < ·) :=
    hp ▸ (List.pairwise_lt_range).filter _
  have h01 : p0 < p1 := (List.pairwise_cons.mp hPair).1 p1 (by simp)
  have h12 : p1 < p2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hPair).2).1 p2 (by simp)
  have h23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hPair).2).2).1 p3 (by simp)
  have h3K : p3 < K :=
    List.mem_range.mp (List.mem_filter.mp (hp ▸ (by simp : p3 ∈ [p0, p1, p2, p3]))).1
  have hp01 : p0 + 1 < sk.K := by omega
  have hp21 : p2 + 1 < sk.K := by omega
  have hI2f : ∀ i < sk.K, sk.i2f.getD i 0 = i := fun i hi => by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hI2fL]
    simp [hi]
  have hC02 := d4EdgeChord_of_coreAlign core (by omega : p0 < sk.Kp) (by omega : p2 < sk.Kp) hCh
  rw [hI2f p0 (by omega), hI2f p2 (by omega), hKp,
      Nat.mod_eq_of_lt hp01, Nat.mod_eq_of_lt hp21, hI2f (p0 + 1) hp01, hI2f (p2 + 1) hp21] at hC02
  exact hC02

private def checkHermitianWordLen : Bool :=
  (List.range globalOracleAllHermitianPayloads.size).all fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => false
    | some arr => arr.toList.all fun c => c.word.size == c.K

private theorem hermitian_word_len_ok : checkHermitianWordLen = true := by native_decide

/-- Cast helper for `canonicalDihedralHShell` when `k1 = k2`. -/
private lemma canonicalDihedralHShell_cast
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {k1 k2 : Nat} (hk1 : shellCount D = k1) (hk2 : shellCount D = k2) (heq : k1 = k2) (sh : Nat) :
    canonicalDihedralHShell D hT ha0 hk1 sh false =
    canonicalDihedralHShell D hT ha0 hk2 sh false := by
  subst heq; rfl

/-- Cast helper for `canonicalDihedralWord` when `k1 = k2`. -/
private lemma canonicalDihedralWord_cast
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {k1 k2 : Nat} (hk1 : shellCount D = k1) (hk2 : shellCount D = k2) (heq : k1 = k2) (sh : Nat) :
    canonicalDihedralWord D hT ha0 hk1 sh false =
    canonicalDihedralWord D hT ha0 hk2 sh false := by
  subst heq; rfl

/-- **Complete End-to-End Closure of Field #8 (`CoveragePartition.KernelDispatch.refuteK3Tree`)**:
eliminates ALL FIVE open premises `#29 k3TreePhys7WordMatch`, `#30 k3TreeSchema3Realization`,
`#31 k3TreeCand11Find21`, `#32 k3TreeCandB17Exit`, `#33 k3TreeK5NineMatch` in ONE shot,
with **ZERO** `findPTreeSkelCatalogMatch` twin collisions.

Exact remaining parameters:
- `hCorePeel: PartitionTree.HigherDEar.K3HigherDEarCorePeelHyp` (`fd[129, 133, 161, 132]` degree bounds)
- `hDPFixed: K3Engine3DPFixedHyp` (`checkDPEng3FixedBundles` on `SkelBank00`, discharged by `PartitionTree.EngineThreeGuard`) -/
theorem refuteK3Tree_complete
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (hDPFixed : K3Engine3DPFixedHyp) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False := by
  intro D hT _hNoCand spec _ box hInBox hEx
  have hMem := mem_actualKernelSubBoxes_of_cert hEx
  have ⟨haHi, _, _⟩ := k3Tree_subBox_params hMem
  have hp := domainPoint_mem_props hInBox
  obtain ⟨iCell, e, he, hMatch, hIdxLe, hReal⟩ := k3Tree_entry_match_for_subBox hMem
  obtain ⟨W⟩ := obtain_true_coreAlign_for_k3Tree_subBox hCorePeel D hT hMem hInBox iCell e he hMatch hIdxLe hReal
  have hK2 := DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
  have hPtSz : W.ptIdx < PartitionTree.ptreePayloads.size := by show W.ptIdx < 64; exact W.hPtLt
  have hS := k3TreePTreeReal_sound (hReal W.ptIdx W.hPtMem) hPtSz rfl W.hPtDec
  have hMetaOk := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.ptree_catalogValid_all_ok W.ptIdx hPtSz
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.checkPTreePayloadCatalogValid at hMetaOk
  rw [W.hPtDec] at hMetaOk
  have hMetaSound := checkPTreeCatalogValid_sound hMetaOk
  have hShard := Array.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ptree_shard_native_ok).1 W.ptIdx hPtSz
  have hShard' : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[W.ptIdx]'hPtSz) = true := by
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkNativePTreePayload at hShard
    unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload
    cases hPay : (PartitionTree.ptreePayloads[W.ptIdx]'hPtSz).decode with
    | none => simp [hPay] at hShard
    | some arr =>
      simp only [hPay] at hShard ⊢
      rwa [DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPartitionTreeBundleFromArray_eq] at hShard
  obtain ⟨b', obs, hDec', hVal, hEmptyOk⟩ := checkPartitionTreeBundleFromPayload_sound _ hShard'
  rw [W.hPtDec] at hDec'; cases hDec'
  have hSK := skelBank_hdr_of_find W.hSd W.hSb W.hSkFind
  have hKDom : shellCount W.D' = W.b.dom.K := W.hSkK.trans hSK.1
  have hKPos : 0 < W.b.dom.K := hKDom ▸ shellCount_pos_of_residual W.D' W.hT'
  have hIntDeg := skelBank_intDeg_of_find W.hSd W.hSb W.hSkFind
  have hHShell := hHShell_of_coreAlign W.hm30' W.hClean' W.core hIntDeg
  have hSkAlign := all64_skelBank_aligned_sound W.hSd W.hSb W.hPtLt W.hPtDec
    (findSkelBySid_mem W.hSkCatFind).1
    (by rw [(findSkelBySid_mem W.hSkCatFind).2]; exact W.hSkFind)
  have hSkMetaS := checkBundleSkelsMeta_sound hMetaSound.1
  have hHSzDom : W.skCat.hShell.size = W.b.dom.K := by
    rw [← hSkAlign.1, (skelS3WFProps_of_check W.hWF).hHSz, hSK.1]
  have hm30D : D.m = 30 := by
    have hM30 := List.all_eq_true.mp (by native_decide :
      (actualKernelSubBoxes .k3Tree).all (fun (_, b) => b.m.lo == 30 && b.m.hi == 30) = true) (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hM30; have := hp.1; omega
  let word := canonicalDihedralWord W.D' W.hT' W.ha0' W.hSkK W.shSk false
  have hWLen : word.length = W.sk.K := canonicalDihedralWord_length W.D' W.hT' W.ha0' W.hSkK W.shSk false
  have hWLenDom : word.length = W.b.dom.K := hWLen.trans hSK.1
  have hWSumB : word.sum = W.b.dom.B := by
    rw [canonicalDihedralWord_sum_of_clean W.D' W.hT' W.ha0' W.hClean' W.hSkK W.shSk false, W.hB']
    have := hS.2.1; omega
  have hWSumPos : 0 < word.sum := by
    rw [hWSumB]; have hBPos := List.all_eq_true.mp (by native_decide :
      (actualKernelSubBoxes .k3Tree).all (fun (_, bx) => 1 ≤ bx.B.lo) = true) (spec, box) hMem
    have hB1 : 1 ≤ box.B.lo := of_decide_eq_true hBPos
    have := hS.2.1; omega
  have hGMax : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree W.D' ≤ W.b.dom.gMax := by
    rw [W.hMaxG']
    rcases W.hBoxGMax with ⟨hgC, hgT⟩ | ⟨_, hgR⟩
    · exact DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.maxFanDegree_le_of_domainBox hInBox hgC hgT
    · exact DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.maxFanDegree_le_of_gReqByB D hT hm30D (W.hB' ▸ hgR)
  have hWLe : ∀ i < W.sk.K, word.getD i 0 ≤ W.b.dom.gMax := fun i hi => by
    rw [show word.getD i 0 = (canonicalDihedralWord W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD i 0 from rfl,
        DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD W.D' W.hT' W.ha0' W.hSkK W.shSk false hi]
    exact (Finset.le_sup (f := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree W.D')
      (cRing_shell W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨i, hi⟩)).trans hGMax
  have hWordAt : ∀ t : Fin W.sk.K,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree W.D' (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk t) = word.getD t.val 0 :=
    fun t => (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_getD W.D' W.hT' W.ha0' W.hSkK W.shSk false t.isLt).symm
  have hEarTipsPos : W.skCat.earTips.all (fun fm => 1 ≤ word.getD fm 0) = true := by
    rw [List.all_eq_true]; intro tip hTip
    have hTipLt := (hSkMetaS.2 W.skCat (findSkelBySid_mem W.hSkCatFind).1 tip hTip).1
    have hTipDeg := (hSkMetaS.2 W.skCat (findSkelBySid_mem W.hSkCatFind).1 tip hTip).2
    have hTipSk : tip < W.sk.K := hSK.1.symm ▸ hTipLt
    rw [show word.getD tip 0 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree W.D'
        (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨tip, hTipSk⟩) from (hWordAt ⟨tip, hTipSk⟩).symm]
    refine decide_eq_true (earFm_fanDeg_pos_of_hShell2 W.D' W.hT' W.ha0' W.hClean' W.hSkK W.shSk _ ?_)
    have hHSz : (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).size = W.sk.K := by
      simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
    rw [show interiorNeighborCount W.D' (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨tip, hTipSk⟩) =
          (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD tip 0 from
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD W.D' W.hT' W.ha0' W.hSkK W.shSk false hTipSk).symm,
      show (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD tip 0 =
        W.sk.hShell.toList.getD tip 0 by rw [← hHShell]; simp [List.getD, Array.getD, hHSz, hTipSk]]
    rw [hSkAlign.1]
    simpa [List.getD, Array.getD, hTipLt, hHSzDom] using hTipDeg
  have hRegOk : (match W.b.dom.regime with
      | .all => true | .bh => !word.contains 0 | .z => word.contains 0) = true := by
    have hZDom : match W.b.dom.regime with
        | .all => True | .bh => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount W.D' = 0
        | .z => 0 < DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount W.D' := by
      rw [W.hZ']
      have hR := hS.2.2.2.2.2
      have hz := hp.2.2.2.2.2.2.2.2.2.2.2
      cases hr : W.b.dom.regime with
      | all => trivial
      | bh =>
        have hNoZ : box.regime.hasZ = false := by simp [hr] at hR; exact hR
        exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.regime_match_of_regimeSet (rk := .bh) hz hNoZ
      | z =>
        have hNoBH : box.regime.hasBH = false := by simp [hr] at hR; exact hR
        exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.regime_match_of_regimeSet (rk := .z) hz hNoBH
    have hZiff : word.contains 0 = true ↔ 0 < DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.zeroFanCount W.D' := by
      rw [List.contains_iff_mem]
      constructor
      · intro h0
        obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem h0
        have hiK : i < W.sk.K := by omega
        have hFD0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree W.D' (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨i, hiK⟩) = 0 := by
          rw [hWordAt ⟨i, hiK⟩]; simpa [List.getD, hi] using hEq
        exact Finset.card_pos.mpr ⟨cRing W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨i, hiK⟩,
          Finset.mem_filter.mpr ⟨cRing_shell W.D' W.hT' W.ha0' W.hSkK W.shSk ⟨i, hiK⟩, hFD0⟩⟩
      · intro hPos
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hPos
        obtain ⟨hsS, hs0⟩ := Finset.mem_filter.mp hs
        have hBij : ∃ t : Fin W.sk.K, cRing W.D' W.hT' W.ha0' W.hSkK W.shSk t = s := by
          have hSub : Finset.univ.image (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk) ⊆ ShellSites W.D' := by
            intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
            exact cRing_shell W.D' W.hT' W.ha0' W.hSkK W.shSk t
          have hEq : Finset.univ.image (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk) = ShellSites W.D' :=
            Finset.eq_of_subset_of_card_le hSub (by
              rw [Finset.card_image_of_injective _ (cRing_inj W.D' W.hT' W.ha0' W.hSkK W.shSk),
                Finset.card_univ, Fintype.card_fin]; exact le_of_eq W.hSkK)
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hEq.symm ▸ hsS); exact ⟨t, ht⟩
        obtain ⟨t, rfl⟩ := hBij
        have hLt : t.val < word.length := by omega
        have hE : word[t.val]'hLt = 0 := by
          have := hWordAt t; rw [hs0] at this; simpa [List.getD, hLt] using this.symm
        exact hE ▸ List.getElem_mem hLt
    cases hr : W.b.dom.regime with
    | all => rfl
    | bh => rw [hr] at hZDom; simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq]; rw [hZiff]; omega
    | z => rw [hr] at hZDom; exact hZiff.mpr hZDom
  have hBase : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain W.b.dom W.skCat W.sid word = true := by
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain
    have hSidEq := (findSkelBySid_mem W.hSkCatFind).2
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨W.hSidDom, hSidEq⟩, hHSzDom⟩, hWLenDom⟩, hWSumB⟩,
      fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        have := hWLe i (by omega); simpa [List.getD, hi] using this⟩,
      (fun fm hfm => by simpa using List.all_eq_true.mp hEarTipsPos fm hfm)⟩, hRegOk⟩
  have hPureIfCSS0 (h0 : W.sk.cSS = 0) : pureShellSites W.D' = ∅ := by
    apply W.hPure'
    have hP0 : singlePocketCount D = 0 ∧ doublePocketCount D = 0 := by
      have hC1P := hp.2.2.2.2.2.2.2.1; have hC2P := hp.2.2.2.2.2.2.2.2.1
      have hCChk := List.all_eq_true.mp (by native_decide : (actualKernelSubBoxes .k3Tree).all (fun (_, bx) =>
        (bx.gTip.lo == 0 && bx.gTip.hi == 0) == (bx.c1.lo == 0 && bx.c1.hi == 0) &&
        (bx.gTip.lo != 0 || (bx.c2.lo == 0 && bx.c2.hi == 0))) = true) (spec, box) hMem
      have hTChk := List.all_eq_true.mp (by native_decide : k3TreeSubBoxTable.all (fun e' =>
        e'.ptreeIdxs.all fun pi =>
          match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | some b' => !(b'.dom.cSS == 0) || (e'.gTipLo == 0 && e'.gTipHi == 0)
          | none => false) = true) e he
      have hTP := List.all_eq_true.mp hTChk W.ptIdx W.hPtMem
      rw [Array.getElem?_eq_getElem hPtSz] at hTP; dsimp only [Option.bind] at hTP; rw [W.hPtDec] at hTP
      have hCSSD : W.b.dom.cSS = 0 := by rw [← hSK.2.2.1, h0]
      simp only [hCSSD, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hTP
      unfold treeEntryMatchesBox at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, g1⟩, g2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
      have hGTZ : box.gTip.lo = 0 ∧ box.gTip.hi = 0 := ⟨by omega, by omega⟩
      have hMIn := (DomainBox.mem_iff _ _).mp hInBox
      have hC1M : box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi := by
        have h := hMIn.2.2.2.2.2.2.2.1; simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at h
        exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
      have hC2M : box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi := by
        have h := hMIn.2.2.2.2.2.2.2.2.1; simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at h
        exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
      simp only [hGTZ.1, hGTZ.2, beq_self_eq_true, Bool.and_self, Bool.true_beq,
        bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hCChk
      exact ⟨by omega, by omega⟩
    have := pureShellSites_optReflect_empty_of_pockets_zero D hT hm30D hP0.1 hP0.2 false
    simpa [optReflectCover] using this
  have hRoute := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.routePartitionTree_complete_unique hVal
    (by rwa [(findSkelBySid_mem W.hSkCatFind).2])
  set ob := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.routePartitionTree W.b.dom W.skCat word W.b.tree
  have hobMem : ob ∈ obs := hRoute.1
  have hwin : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation W.b.dom W.skCat W.sid word ob = true := by
    have hSidEq := (findSkelBySid_mem W.hSkCatFind).2; rw [← hSidEq]; exact hRoute.2.1
  cases hkind : ob.kind with
  | empty =>
    have hEC := List.all_eq_true.mp hEmptyOk ob hobMem
    rw [hkind] at hEC; dsimp only at hEC
    exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptyObligation_sound hEC hSkMetaS.1
      (findSkelBySid_mem W.hSkCatFind).1 hwin
  | active lid =>
    by_cases hPhysOwn : (W.ptIdx, lid) ∈ physPart00OwnerPairs
    · have hC0Phys : W.sk.cSS = 0 := by
        have hAt := List.all_eq_true.mp physPart00_cSS0_ok (W.ptIdx, lid) hPhysOwn
        dsimp only at hAt
        rw [Array.getElem?_eq_getElem hPtSz] at hAt; dsimp only [Option.bind] at hAt; rw [W.hPtDec] at hAt
        exact hSK.2.2.1.trans (beq_iff_eq.mp hAt)
      have hPure := hPureIfCSS0 hC0Phys
      have he1D' : singleEarCount W.D' = 0 := W.he1'.trans (by have := hp.2.2.2.2.1.2; omega)
      have hq0D' : quadCapCount W.D' = 0 := W.hq0'.trans (by have := hp.2.2.2.2.2.1.2; omega)
      exact physPart00_all7_excluded_unconditional hK2 W.D' W.hT' W.ha0' he1D' hq0D'
        (fun mir => by cases mir <;> [exact hPure; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites W.D').trans hPure])
        W.hPtLt hPhysOwn W.hPtDec W.hm30' (by rw [W.hB']; have := hS.2.1; omega) hVal hobMem hkind
        (by rw [(findSkelBySid_mem W.hSkCatFind).2]; exact hwin)
        (findSkelBySid_mem W.hSkCatFind).1
        (fun j hj7 cert tri hCert hTriMem hTriSid hTriW => by
          have hTriB : tri.B = W.b.dom.B := by
            have hT := List.all_eq_true.mp physPart00_tri_B_match_ok j (List.mem_range.mpr hj7)
            have hSzP : j < PhysPart00.payloads.size := by rw [k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
            rw [Array.getElem?_eq_getElem hSzP] at hT; dsimp only [Option.bind] at hT; rw [hCert] at hT
            have hW := List.all_eq_true.mp (List.all_eq_true.mp hT tri hTriMem) (W.ptIdx, lid) hPhysOwn
            rw [Array.getElem?_eq_getElem hPtSz] at hW; dsimp only [Option.bind] at hW; rw [W.hPtDec] at hW
            have hSidIn : tri.sid ∈ W.b.dom.sids := by
              rw [hTriSid, (findSkelBySid_mem W.hSkCatFind).2]; exact W.hSidDom
            have hLenEq : tri.word.length = W.b.dom.K := by rw [hTriW, hWLenDom]
            simpa [hSidIn, hLenEq] using hW
          have hHSTri : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K (triFacesOfPhys tri) =
              W.sk.hShell.toList := by
            have hT := physPart00_tri_hShell_ok; unfold checkPhysPart00TriHShell at hT
            rw [W.hSd, Option.bind_some, W.hSb] at hT; dsimp only at hT
            have hTJ := List.all_eq_true.mp hT j (List.mem_range.mpr hj7)
            have hSzP : j < PhysPart00.payloads.size := by rw [k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
            rw [Array.getElem?_eq_getElem hSzP] at hTJ; dsimp only [Option.bind] at hTJ; rw [hCert] at hTJ
            have hW := List.all_eq_true.mp hTJ tri hTriMem
            have hSidEq : tri.sid = W.sk.sid := hTriSid.trans ((findSkelBySid_mem W.hSkCatFind).2.trans hSK.2.2.2.symm)
            have hKTr : tri.word.length = W.sk.K := by rw [hTriW, hWLen]
            have hDTr : 30 - tri.B - W.sk.K = W.sk.d := by
              rw [← hKTr, hTriB, hTriW, hWLenDom]; have hSD := site_decomposition W.D'
              rw [W.hm30', W.hB', hKDom, W.hD'] at hSD
              have := hS.2.1; have := hS.2.2.2.1; have := hSK.2.1; omega
            rw [hKTr, hDTr, hSidEq] at hW
            rw [show W.sb.find? #[Int.ofNat W.sk.K, Int.ofNat W.sk.d, 0, Int.ofNat W.sk.sid] = some W.sk by
              have hF0 := W.hSkFind
              rwa [← hSK.1, ← hSK.2.1, ← hSK.2.2.1, hC0Phys, ← hSK.2.2.2] at hF0] at hW
            rw [← hTriB, ← hSK.1]; exact beq_iff_eq.mp hW
          refine ⟨false, W.shSk, hKDom,
            by change (canonicalDihedralHShell W.D' W.hT' W.ha0' hKDom W.shSk false).toList = _
               rw [canonicalDihedralHShell_cast W.D' W.hT' W.ha0' hKDom W.hSkK hSK.1.symm W.shSk,
                   hHShell, ← hHSTri],
            by change canonicalDihedralWord W.D' W.hT' W.ha0' hKDom W.shSk false = tri.word
               rw [canonicalDihedralWord_cast W.D' W.hT' W.ha0' hKDom W.hSkK hSK.1.symm W.shSk]
               exact hTriW.symm, ?_, ?_⟩
          · intro hD4 p0 p1 p2 p3 hp
            rw [hHSTri] at hp
            have hCh := other3_families_coreChord_ok; unfold checkOther3FamiliesCoreChord at hCh
            rw [W.hSd, Option.bind_some, W.hSb] at hCh; dsimp only at hCh
            simp only [Bool.and_eq_true] at hCh
            have hP := List.all_eq_true.mp hCh.1.1 (W.ptIdx, lid) hPhysOwn
            rw [Array.getElem?_eq_getElem hPtSz] at hP; dsimp only [Option.bind] at hP; rw [W.hPtDec] at hP
            dsimp only at hP
            rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hP
            dsimp only at hP
            have hO := List.all_eq_true.mp hP ob hobMem
            rw [hkind] at hO; simp only [bne_self_eq_false, Bool.false_or] at hO
            have hSCh := List.all_eq_true.mp hO W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
            have hD4Dom : W.b.dom.d = 4 := by rw [W.hD'] at hD4; have := hS.2.2.2.1; omega
            rw [W.hSkFind, hD4Dom] at hSCh; dsimp only at hSCh
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hSCh
            have hF := hSCh.2; rw [hp] at hF
            exact d4EdgeChord_css0_of_coreAlign W.hSkK W.shSk hC0Phys hSK.1 W.core hp hF
          · intro hD3
            have hCh := other3_families_coreChord_ok; unfold checkOther3FamiliesCoreChord at hCh
            rw [W.hSd, Option.bind_some, W.hSb] at hCh; dsimp only at hCh
            simp only [Bool.and_eq_true] at hCh
            have hP := List.all_eq_true.mp hCh.1.1 (W.ptIdx, lid) hPhysOwn
            rw [Array.getElem?_eq_getElem hPtSz] at hP; dsimp only [Option.bind] at hP; rw [W.hPtDec] at hP
            dsimp only at hP
            rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hP
            dsimp only at hP
            have hO := List.all_eq_true.mp hP ob hobMem
            rw [hkind] at hO; simp only [bne_self_eq_false, Bool.false_or] at hO
            have hSCh := List.all_eq_true.mp hO W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
            have hD3Dom : W.b.dom.d = 3 := by rw [W.hD'] at hD3; have := hS.2.2.2.1; omega
            rw [W.hSkFind, hD3Dom] at hSCh; dsimp only at hSCh
            simp only [show ((3 : Nat) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, beq_iff_eq] at hSCh
            exact (dddFaces_card_of_coreAlign W.hm30' W.core).trans hSCh.2)
    · -- `1,039` Schema-3 `DPPart00..07` active leaves (Engine-0 unconditional, Engine-3 via `hDPFixed`)
      obtain ⟨sd', dp, pt, sb', piBun, nChk, mIn, mOut, hSd', hSb', hPtM, hmIn, hChk, hOwn⟩ :=
        dpPart_all64_verified_with_owner hK2 W.hPtLt W.hPtDec hVal hobMem hkind
      have hSdEq : sd' = W.sd := Option.some.inj (hSd'.symm.trans W.hSd); subst hSdEq
      have hSbEq : sb' = W.sb := Option.some.inj (hSb'.symm.trans W.hSb); subst hSbEq
      have hLfEx := hOwn.resolve_left hPhysOwn
      -- Decode `ptb`, `obsNK`, `obNK`
      have hPtbEx : ∃ (ptb : NativeKernel.VoronoiK3.PartitionTreeBundle)
          (obsNK : List NativeKernel.VoronoiK3.LeafObligation) (obNK : NativeKernel.VoronoiK3.LeafObligation),
          NativeKernel.VoronoiK3.decodePartitionTreeBundle pt = some ptb ∧
          NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obsNK ∧
          ofNKPartitionTreeBundle ptb = W.b ∧
          obNK ∈ obsNK ∧ obNK.kind = .active lid ∧ W.sid ∈ obNK.sids ∧
          ofNKLeafObligation obNK = ob := by
        cases hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle pt with
        | none =>
          exfalso; unfold checkK3Schema3BundleWithMemo at hChk; simp [hPtb] at hChk
        | some ptb =>
          have hDec := nk_decodePartitionTreeBundle_eq pt
          rw [hPtb, Option.map_some] at hDec
          have hB : ofNKPartitionTreeBundle ptb = W.b := by
            have hPtArr : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundle pt = some W.b := by
              have hDecW := W.hPtDec
              unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundleFromPayload at hDecW
              rw [Array.getElem?_eq_getElem hPtSz] at hPtM; dsimp only [Option.bind] at hPtM
              rw [hPtM] at hDecW; exact hDecW
            exact Option.some.inj (hDec.trans hPtArr)
          have hVEq := DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_validatePartitionTree_eq ptb.dom ptb.nLeaves ptb.tree
          have hValF : validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs := by
            rwa [validatePartitionTreeFast_eq]
          have hNEq : ptb.nLeaves = W.b.nLeaves := by rw [← hB]; rfl
          have hDEq : ofNKDomainSpec ptb.dom = W.b.dom := by rw [← hB]; rfl
          have hTEq : DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKPartitionTree ptb.tree = W.b.tree := by rw [← hB]; rfl
          have hVEq' : (NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree).map
              (List.map ofNKLeafObligation) = some obs := by
            rw [hVEq, hDEq, hNEq, hTEq, hValF]
          obtain ⟨obsNK, hVNK, hMapEq⟩ := Option.map_eq_some_iff.mp hVEq'
          obtain ⟨obNK, hObNK, hEqOb⟩ := List.mem_map.mp (hMapEq.symm ▸ hobMem)
          refine ⟨ptb, obsNK, obNK, rfl, hVNK, hB, hObNK, ?_, ?_, hEqOb⟩
          · rw [← hEqOb] at hkind
            cases hk : obNK.kind with
            | active id' =>
              simp only [ofNKLeafObligation, hk, DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKLeafKind] at hkind
              have : id' = lid := by injection hkind
              rw [this]
            | _ => simp [ofNKLeafObligation, hk, DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKLeafKind] at hkind
          · rw [← hEqOb] at hwin
            have := (wordInObligation_props hwin).2.2.2.2.2.2.1
            simpa [ofNKLeafObligation] using this
      obtain ⟨ptb, obsNK, obNK, hPtb, hValNK, hBEq, hObNK, hKindNK, hSidNK, hEqOb⟩ := hPtbEx
      have hDomE : ofNKDomainSpec ptb.dom = W.b.dom := by rw [← hBEq]; rfl
      have hExclLen := ptree_exclWords_len_ok W.hPtLt W.hPtDec hVal hobMem hDomE hEqOb (sk := W.sk) (sid := W.sid)
      have hSkFindNK : W.sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
          Int.ofNat ptb.dom.cSS, Int.ofNat W.sid] = some W.sk := by
        have hF0 := W.hSkFind
        rwa [← show ptb.dom.K = W.b.dom.K from congrArg (·.K) hDomE,
             ← show ptb.dom.d = W.b.dom.d from congrArg (·.d) hDomE,
             ← show ptb.dom.cSS = W.b.dom.cSS from congrArg (·.cSS) hDomE] at hF0
      have hK3 : 3 ≤ ptb.dom.K := by
        have h1 := (skelS3WFProps_of_check W.hWF).hK3
        have h2 : ptb.dom.K = W.b.dom.K := congrArg (·.K) hDomE
        have h3 := hSK.1; omega
      have hSkK_ptb : W.sk.K = ptb.dom.K := hSK.1.trans (congrArg (·.K) hDomE).symm
      have hEarM : W.sk.cSS = 1 → ∀ fm, W.sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ W.skCat.earTips :=
        fun h1 fm hf => hSkAlign.2 h1 fm hf
      have hWinNK : wordInObligation (ofNKDomainSpec ptb.dom) W.skCat W.sid word (ofNKLeafObligation obNK) = true := by
        rwa [hDomE, hEqOb]
      by_cases hC0 : W.sk.cSS = 0
      · have hNotAll : ptb.dom.regime ≠ .all := by
          have hOk : (List.range 64).all (fun pi =>
              match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
              | some b' => !(b'.dom.cSS == 0) || (b'.dom.regime != .all) | none => false) = true := by
            native_decide
          have hAt := List.all_eq_true.mp hOk W.ptIdx (List.mem_range.mpr W.hPtLt)
          rw [Array.getElem?_eq_getElem hPtSz] at hAt; dsimp only [Option.bind] at hAt; rw [W.hPtDec] at hAt
          have hCss0 : W.b.dom.cSS = 0 := by rw [← hSK.2.2.1, hC0]
          simp only [hCss0, beq_self_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne] at hAt
          intro hR; apply hAt
          have hRg : (ofNKDomainSpec ptb.dom).regime = .all := by
            dsimp only [ofNKDomainSpec]; rw [hR]; rfl
          exact hDomE.symm ▸ hRg
        have hGMaxB : ptb.dom.gMax < 2 ^ 16 := by
          have hOk : (List.range 64).all (fun pi =>
              match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
              | some b' => b'.dom.gMax < 2 ^ 16 | none => false) = true := by native_decide
          have hAt := List.all_eq_true.mp hOk W.ptIdx (List.mem_range.mpr W.hPtLt)
          rw [Array.getElem?_eq_getElem hPtSz] at hAt; dsimp only [Option.bind] at hAt; rw [W.hPtDec] at hAt
          have hGM : ptb.dom.gMax = W.b.dom.gMax := congrArg (·.gMax) hDomE
          rw [hGM]; exact of_decide_eq_true hAt
        cases hBun : decodeDPBundleS3 dp with
        | none => exfalso; unfold checkK3Schema3BundleWithMemo at hChk; simp [hBun] at hChk
        | some bun =>
          obtain ⟨lf, hLf⟩ := hLfEx bun hBun
          -- Extract `(hAllModes, hMode01)` from `dpPart_all64_staticMeta_ok` via `hChk`
          have hBij := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAll64Bijection_ok
          unfold DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPPartAll64Bijection at hBij
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hBij
          obtain ⟨jp, hJpM, hJpS⟩ := List.mem_map.mp (hBij.2 W.ptIdx (List.mem_range.mpr W.hPtLt))
          have hPair : (jp.1, W.ptIdx) ∈ DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAllPairs := by rw [← hJpS]; exact hJpM
          unfold DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAllPairs at hPair; simp only [List.mem_append] at hPair
          have hModePair : ∃ (dpP : Array Payload) (ps : List (Nat × Nat)) (dp0 : Array Int) (bun0 : DPBundleS3),
              ((dpP = DPPart00.payloads ∧ ps = DPCheckHelper.dpPart00Pairs) ∨
               (dpP = DPPart01.payloads ∧ ps = DPCheckHelper.dpPart01Pairs) ∨
               (dpP = DPPart02.payloads ∧ ps = DPCheckHelper.dpPart02Pairs) ∨
               (dpP = DPPart03.payloads ∧ ps = DPCheckHelper.dpPart03Pairs) ∨
               (dpP = DPPart04.payloads ∧ ps = DPCheckHelper.dpPart04Pairs) ∨
               (dpP = DPPart05.payloads ∧ ps = DPCheckHelper.dpPart05Pairs) ∨
               (dpP = DPPart06.payloads ∧ ps = DPCheckHelper.dpPart06Pairs) ∨
               (dpP = DPPart07.payloads ∧ ps = DPCheckHelper.dpPart07Pairs)) ∧
              (jp.1, W.ptIdx) ∈ ps ∧ dpP[jp.1]?.bind (·.decode) = some dp0 ∧
              decodeDPBundleS3 dp0 = some bun0 ∧
              (∀ lf0, (bun0.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (K2Map.empty (max 32 (bun0.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf0 →
                (∀ r1 r2 : DPTableRefS3, r1 ∈ lf0.refs.toList → r2 ∈ lf0.refs.toList →
                  (bun0.baseTables.getD r1.bid default).modeId = (bun0.baseTables.getD r2.bid default).modeId) ∧
                (∀ r ∈ lf0.refs.toList,
                  (bun0.baseTables.getD r.bid default).modeId = 0 ∨
                  (bun0.baseTables.getD r.bid default).modeId = 1)) := by
            have hGet {dpP : Array Payload} {ps : List (Nat × Nat)}
                (hSh : (dpP = DPPart00.payloads ∧ ps = DPCheckHelper.dpPart00Pairs) ∨
                  (dpP = DPPart01.payloads ∧ ps = DPCheckHelper.dpPart01Pairs) ∨
                  (dpP = DPPart02.payloads ∧ ps = DPCheckHelper.dpPart02Pairs) ∨
                  (dpP = DPPart03.payloads ∧ ps = DPCheckHelper.dpPart03Pairs) ∨
                  (dpP = DPPart04.payloads ∧ ps = DPCheckHelper.dpPart04Pairs) ∨
                  (dpP = DPPart05.payloads ∧ ps = DPCheckHelper.dpPart05Pairs) ∨
                  (dpP = DPPart06.payloads ∧ ps = DPCheckHelper.dpPart06Pairs) ∨
                  (dpP = DPPart07.payloads ∧ ps = DPCheckHelper.dpPart07Pairs))
                (hOkS : DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded dpP ps = true)
                (hM : (jp.1, W.ptIdx) ∈ ps) :
                ∃ (dpP' : Array Payload) (ps' : List (Nat × Nat)) (dp0 : Array Int) (bun0 : DPBundleS3),
                  ((dpP' = DPPart00.payloads ∧ ps' = DPCheckHelper.dpPart00Pairs) ∨
                   (dpP' = DPPart01.payloads ∧ ps' = DPCheckHelper.dpPart01Pairs) ∨
                   (dpP' = DPPart02.payloads ∧ ps' = DPCheckHelper.dpPart02Pairs) ∨
                   (dpP' = DPPart03.payloads ∧ ps' = DPCheckHelper.dpPart03Pairs) ∨
                   (dpP' = DPPart04.payloads ∧ ps' = DPCheckHelper.dpPart04Pairs) ∨
                   (dpP' = DPPart05.payloads ∧ ps' = DPCheckHelper.dpPart05Pairs) ∨
                   (dpP' = DPPart06.payloads ∧ ps' = DPCheckHelper.dpPart06Pairs) ∨
                   (dpP' = DPPart07.payloads ∧ ps' = DPCheckHelper.dpPart07Pairs)) ∧
                  (jp.1, W.ptIdx) ∈ ps' ∧ dpP'[jp.1]?.bind (·.decode) = some dp0 ∧
                  decodeDPBundleS3 dp0 = some bun0 ∧
                  (∀ lf0, (bun0.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                    m.insert #[Int.ofNat lf'.leafId] lf')
                    (K2Map.empty (max 32 (bun0.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf0 →
                    (∀ r1 r2 : DPTableRefS3, r1 ∈ lf0.refs.toList → r2 ∈ lf0.refs.toList →
                      (bun0.baseTables.getD r1.bid default).modeId = (bun0.baseTables.getD r2.bid default).modeId) ∧
                    (∀ r ∈ lf0.refs.toList,
                      (bun0.baseTables.getD r.bid default).modeId = 0 ∨
                      (bun0.baseTables.getD r.bid default).modeId = 1)) := by
              obtain ⟨sd0, dp0, pt0, sb0, _, _, _, _, hsd0, hsb0, hdp0, hpt0, _, hchk0⟩ :=
                DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded_sound hK2 hOkS hM
              have hptE : pt0 = pt := Option.some.inj (hpt0.symm.trans hPtM); subst hptE
              cases hb0 : decodeDPBundleS3 dp0 with
              | none => exfalso; unfold checkK3Schema3BundleWithMemo at hchk0; simp [hb0] at hchk0
              | some bun0 =>
                refine ⟨dpP, ps, dp0, bun0, hSh, hM, hdp0, hb0, fun lf0 hlf0 => ?_⟩
                have hSM := (dpPart_staticMeta_of_pair hSh W.hSd W.hSb hM hdp0 hPtM hb0 hPtb hValNK).2
                  obNK hObNK lid hKindNK lf0 hlf0
                have hC0P : ptb.dom.cSS = 0 := by
                  have := congrArg (·.cSS) hDomE; rw [← hSK.2.2.1, hC0] at this; exact this
                exact ⟨hSM.2.1, fun r hr => by simpa [hC0P] using hSM.2.2.1 r hr⟩
            rcases hPair with ((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7
            · exact hGet (Or.inl ⟨rfl, rfl⟩) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart00_checked h0
            · exact hGet (Or.inr (Or.inl ⟨rfl, rfl⟩)) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart01_checked h1
            · exact hGet (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart02_checked h2
            · exact hGet (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart03_checked h3
            · exact hGet (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart04_checked h4
            · exact hGet (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart05_checked h5
            · exact hGet (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart06_checked h6
            · exact hGet (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))) DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart07_checked h7
          -- Run the exact `checkK3Schema3Bundle_engine0_excluded_of_mode` on the `dp0` belonging to `W.ptIdx`.
          obtain ⟨dpP, ps, dp0, bun0, hSh, hM, hdp0, hb0, hModes0⟩ := hModePair
          have hRun {arr : Array Payload} {prs : List (Nat × Nat)}
              (hOkS : DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded arr prs = true)
              (hOwnS : DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.checkDPShardActiveOwners arr prs = true)
              (hm : (jp.1, W.ptIdx) ∈ prs)
              (hShE : arr = dpP ∧ prs = ps) : False := by
            rcases hShE with ⟨rfl, rfl⟩
            obtain ⟨sd0, dp1, pt1, sb0, _, _, _, _, hsd0, hsb0, hdp1, hpt1, hm1, hchk1⟩ :=
              DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded_sound hK2 hOkS hm
            have : sd0 = W.sd := Option.some.inj (hsd0.symm.trans W.hSd); subst this
            have : sb0 = W.sb := Option.some.inj (hsb0.symm.trans W.hSb); subst this
            have : dp1 = dp0 := Option.some.inj (hdp1.symm.trans hdp0); subst this
            have : pt1 = pt := Option.some.inj (hpt1.symm.trans hPtM); subst this
            have hPtOpt : PartitionTree.ptreePayloads[W.ptIdx]?.bind decodePartitionTreeBundleFromPayload = some W.b := by
              rw [Array.getElem?_eq_getElem hPtSz]; dsimp only [Option.bind]; exact W.hPtDec
            have hOwnPair := List.all_eq_true.mp hOwnS (jp.1, W.ptIdx) hm
            have hBindDp : arr[jp.1]?.bind (fun p => p.decode >>= decodeDPBundleS3) = some bun0 := by
              cases hA : arr[jp.1]? with
              | none => simp [hA] at hdp1
              | some p =>
                simp only [hA, Option.bind_some] at hdp1 ⊢
                rw [hdp1]; exact hb0
            rw [hBindDp, hPtOpt] at hOwnPair; dsimp only at hOwnPair
            rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hOwnPair
            have hObO := List.all_eq_true.mp hOwnPair ob hobMem
            rw [hkind] at hObO; dsimp only at hObO
            have hSomeLf : ((bun0.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (K2Map.empty (max 32 (bun0.leaves.size * 2)))).find? #[Int.ofNat lid]).isSome = true :=
              (Bool.or_eq_true _ _ |>.mp hObO).resolve_left (by simp [List.contains_eq_mem, hPhysOwn])
            obtain ⟨lf0, hlf0⟩ := Option.isSome_iff_exists.mp hSomeLf
            have ⟨hAllM0, hM010⟩ := hModes0 lf0 hlf0
            exact checkK3Schema3Bundle_engine0_excluded_of_mode W.D' W.hT' W.ha0' hK2 hm1 hchk1
              hb0 hPtb hValNK hK3 hGMaxB hNotAll hObNK hKindNK hlf0 hSidNK hSkFindNK
              (by omega) hSkK_ptb hSkAlign.1 hEarM hExclLen hAllM0 hM010 hWSumPos hWinNK false
              (fun modeId hM01 isZMode path hPM hPF hPN =>
                skelS3CoverAlign_of_coreAlign W.D' W.hT' W.ha0' W.sk modeId ptb.dom.gMax isZMode word path
                  W.hWF hC0 hM01 W.hClean' W.hSkK W.shSk W.core hWLen hWSumPos
                  (fun i hi => by rw [show ptb.dom.gMax = W.b.dom.gMax from congrArg (·.gMax) hDomE]; exact hWLe i hi)
                  hWordAt hPM hPF hPN)
          rcases hSh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart00_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart00_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart01_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart01_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart02_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart02_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart03_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart03_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart04_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart04_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart05_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart05_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart06_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart06_active_owners_ok hM ⟨rfl, rfl⟩
          · exact hRun DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart07_checked DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.dpPart07_active_owners_ok hM ⟨rfl, rfl⟩
      · have hC1 : W.sk.cSS = 1 := by have := (skelS3WFProps_of_check W.hWF).hCSS1; omega
        have hPtEng := cSS1_mem_eng3_ptIdx W.hPtLt W.hPtDec (by rw [← hSK.2.2.1]; exact hC1)
        obtain ⟨pls, li, hEngMem, hEngSh⟩ : ∃ pls li, (pls, li, W.ptIdx) ∈ eng3Pairs ∧
            ∃ ps, ((pls = DPPart00.payloads ∧ ps = DPCheckHelper.dpPart00Pairs) ∨
              (pls = DPPart01.payloads ∧ ps = DPCheckHelper.dpPart01Pairs) ∨
              (pls = DPPart02.payloads ∧ ps = DPCheckHelper.dpPart02Pairs) ∨
              (pls = DPPart03.payloads ∧ ps = DPCheckHelper.dpPart03Pairs) ∨
              (pls = DPPart04.payloads ∧ ps = DPCheckHelper.dpPart04Pairs) ∨
              (pls = DPPart05.payloads ∧ ps = DPCheckHelper.dpPart05Pairs) ∨
              (pls = DPPart06.payloads ∧ ps = DPCheckHelper.dpPart06Pairs) ∨
              (pls = DPPart07.payloads ∧ ps = DPCheckHelper.dpPart07Pairs)) ∧ (li, W.ptIdx) ∈ ps := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hPtEng
          rcases hPtEng with h|h|h|h|h|h|h <;> rw [h]
          · exact ⟨DPPart03.payloads, 8, by simp [eng3Pairs], DPCheckHelper.dpPart03Pairs, by simp, by decide⟩
          · exact ⟨DPPart04.payloads, 6, by simp [eng3Pairs], DPCheckHelper.dpPart04Pairs, by simp, by decide⟩
          · exact ⟨DPPart05.payloads, 8, by simp [eng3Pairs], DPCheckHelper.dpPart05Pairs, by simp, by decide⟩
          · exact ⟨DPPart04.payloads, 7, by simp [eng3Pairs], DPCheckHelper.dpPart04Pairs, by simp, by decide⟩
          · exact ⟨DPPart07.payloads, 9, by simp [eng3Pairs], DPCheckHelper.dpPart07Pairs, by simp, by decide⟩
          · exact ⟨DPPart01.payloads, 6, by simp [eng3Pairs], DPCheckHelper.dpPart01Pairs, by simp, by decide⟩
          · exact ⟨DPPart04.payloads, 8, by simp [eng3Pairs], DPCheckHelper.dpPart04Pairs, by simp, by decide⟩
        obtain ⟨dpF, ptF, mInF, mOutF, piBunF, nChkF, hDpF, hPtF, hmInF, hChkF⟩ :=
          eng3_fixed_extract hDPFixed hK2 W.hSd W.hSb hEngMem
        have hPtFEq : ptF = pt := Option.some.inj (hPtF.symm.trans hPtM); subst hPtFEq
        cases hBunF : decodeDPBundleS3 dpF with
        | none => exfalso; unfold checkK3Schema3BundleFixedWithMemo at hChkF; simp [hBunF] at hChkF
        | some bunF =>
          obtain ⟨lfF, hLfF⟩ := eng3_active_owner_extract hEngMem hDpF hPtM hBunF W.hPtLt W.hPtDec hVal hobMem hkind hPhysOwn
          obtain ⟨ps, hShF, hMemF⟩ := hEngSh
          have hStatF := dpPart_staticMeta_of_pair hShF W.hSd W.hSb hMemF hDpF hPtM hBunF hPtb hValNK
          have hC1P : ptb.dom.cSS = 1 := by
            have := congrArg (·.cSS) hDomE; rw [← hSK.2.2.1, hC1] at this; exact this
          have hSMF := hStatF.2 obNK hObNK lid hKindNK lfF hLfF
          have hGMaxBF : ptb.dom.gMax < 2 ^ 16 := hStatF.1.2.2.2.2.2.2.2.1
          have hEarSpec (modeId : Nat) (hM : modeId = 4 ∨ modeId = 5) :=
            dssAtFull_ear_spec (modeId := modeId) W.hWF hC1 hM
          have hFmHShell : ∀ modeId (hM : modeId = 4 ∨ modeId = 5),
              interiorNeighborCount W.D' (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk
                ⟨(mkSkelMetaS3 W.sk modeId).fm, (hEarSpec modeId hM).2.2.2.2.2.2.2.2.2.2⟩) = 2 := by
            intro modeId hM
            have hFmLt := (hEarSpec modeId hM).2.2.2.2.2.2.2.2.2.2
            have hG := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD W.D' W.hT' W.ha0' W.hSkK W.shSk false hFmLt
            have hHSz : (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).size = W.sk.K := by
              simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
            rw [show interiorNeighborCount W.D' (cRing W.D' W.hT' W.ha0' W.hSkK W.shSk
                  ⟨(mkSkelMetaS3 W.sk modeId).fm, hFmLt⟩) =
                (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD
                  (mkSkelMetaS3 W.sk modeId).fm 0 from hG.symm,
              show (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD
                    (mkSkelMetaS3 W.sk modeId).fm 0 =
                W.sk.hShell.toList.getD (mkSkelMetaS3 W.sk modeId).fm 0 by
                have hEq := congrArg (fun l => l.getD (mkSkelMetaS3 W.sk modeId).fm 0) hHShell
                have hArr : (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).getD
                    (mkSkelMetaS3 W.sk modeId).fm 0 =
                    (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).toList.getD
                    (mkSkelMetaS3 W.sk modeId).fm 0 := by
                  by_cases hLt : (mkSkelMetaS3 W.sk modeId).fm <
                      (canonicalDihedralHShell W.D' W.hT' W.ha0' W.hSkK W.shSk false).size <;>
                    simp [Array.getD, List.getD, hLt]
                exact hArr.trans hEq]
            have hP := skelS3WFProps_of_check W.hWF
            obtain ⟨rep, fm, hEL, _, _, _, _, _, hFmDeg2⟩ := hP.hCSS1_ear hC1
            have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hM with rfl | rfl <;> rfl
            have hFmEq : (mkSkelMetaS3 W.sk modeId).fm = fm := by
              unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
              have h0 : W.sk.ears[0]? = some (rep, fm) := by
                have : W.sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
                simpa [Array.getElem?_toList] using this
              simp [h0]
            rw [hFmEq]
            have hEqG : W.sk.hShell.toList.getD fm 0 = W.sk.hShell.getD fm 0 := by
              by_cases hLt : fm < W.sk.hShell.size <;> simp [Array.getD, List.getD, hLt]
            exact hEqG.trans hFmDeg2
          exact checkK3Schema3BundleFixed_engine3_excluded_of_mode W.D' W.hT' W.ha0' hK2 hmInF hChkF
            hBunF hPtb hValNK hK3 hGMaxBF hObNK hKindNK hLfF hSidNK hSkFindNK
            hC1 hSkK_ptb W.hWF hSkAlign.1 hEarM hExclLen hSMF.2.1
            (fun r hr => by simpa [hC1P] using hSMF.2.2.1 r hr) hWSumPos
            (fun mode0 hM => by
              have h1Lt : 1 < W.sk.K := by have := (skelS3WFProps_of_check W.hWF).hK3; omega
              rw [rotateWordLeft_getD _ _ (by omega : 1 < word.length), hWLen]
              have hFm := (hEarSpec mode0 hM).2.2.2.2.2.1.symm
              rw [← hWordAt ⟨((mkSkelMetaS3 W.sk mode0).fu + 1) % W.sk.K, Nat.mod_lt _ (by omega)⟩]
              rw [show (⟨((mkSkelMetaS3 W.sk mode0).fu + 1) % W.sk.K, Nat.mod_lt _ (by omega)⟩ : Fin W.sk.K) =
                  ⟨(mkSkelMetaS3 W.sk mode0).fm, (hEarSpec mode0 hM).2.2.2.2.2.2.2.2.2.2⟩ from Fin.ext hFm]
              exact earFm_fanDeg_pos_of_hShell2 W.D' W.hT' W.ha0' W.hClean' W.hSkK W.shSk _ (hFmHShell mode0 hM))
            hWinNK false
            (fun modeId hM45 path hPM hPF hPN =>
              skelS3CoverAlignE3_of_coreAlign W.D' W.hT' W.ha0' W.sk modeId ptb.dom.gMax
                (rotateWordLeft (mkSkelMetaS3 W.sk modeId).fu word) path W.hWF hC1 hM45
                W.hClean' W.hSkK W.shSk W.core
                (by rw [rotateWordLeft_length, hWLen])
                (by rw [rotateWordLeft_sum_eq]; exact hWSumPos)
                (fun i hi => by
                  rw [rotateWordLeft_getD _ _ (by omega : i < word.length), hWLen,
                      show ptb.dom.gMax = W.b.dom.gMax from congrArg (·.gMax) hDomE]
                  exact hWLe _ (Nat.mod_lt _ (by omega)))
                (fun t => by
                  have hR := DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter.cRing_shift_eq W.D' W.hT' W.ha0' W.hSkK W.shSk
                    (mkSkelMetaS3 W.sk modeId).fu t.val
                  simp only [Nat.mod_eq_of_lt t.isLt] at hR
                  rw [rotateWordLeft_getD _ _ (by omega : t.val < word.length), hWLen, hR]
                  exact hWordAt _)
                (hFmHShell modeId hM45) hPM hPF hPN)
  | cand =>
    have hWsPair := hRoute.2.2.2.2 (Or.inl hkind)
    obtain ⟨ws0, hWs0Mem, hWInWs0⟩ := hWsPair
    by_cases hC11 : W.ptIdx ∈ ptreeCandB16Idxs
    · have hWsEq := ob_pos_word_mem_of_check cand11_pos_uniq_ok W.hPtLt hC11 W.hPtDec hVal hobMem hkind hWs0Mem
      have hWInPos : word ∈ obPosWords ob := hWsEq ▸ hWInWs0
      have hTab := cand11_all21_exact0_ok; unfold checkCand11All21Exact0 at hTab
      rw [W.hSd, Option.bind_some, W.hSb] at hTab; dsimp only at hTab
      have hPi := List.all_eq_true.mp hTab W.ptIdx hC11
      rw [Array.getElem?_eq_getElem hPtSz] at hPi; dsimp only [Option.bind] at hPi; rw [W.hPtDec] at hPi
      dsimp only at hPi
      rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hPi
      dsimp only at hPi
      simp only [Bool.and_eq_true, beq_iff_eq] at hPi
      have hK10 : shellCount W.D' = 10 := hKDom.trans hPi.1.1.2
      have hB16 : W.D'.B = 16 := by rw [W.hB']; have := hS.2.1; omega
      have hOb := List.all_eq_true.mp hPi.2 ob hobMem; rw [hkind] at hOb; simp only [bne_self_eq_false, Bool.false_or] at hOb
      have hS0 := List.all_eq_true.mp hOb W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
      have hFk : W.sb.find? #[10, 4, Int.ofNat W.b.dom.cSS, Int.ofNat W.sid] = some W.sk := by
        have hF0 := W.hSkFind
        rwa [hPi.1.1.2, hPi.1.2] at hF0
      rw [hFk] at hS0; simp only [Bool.and_eq_true] at hS0
      obtain ⟨k, _, hkOk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hS0.2 word hWInPos)
      simp only [Bool.and_eq_true, beq_iff_eq] at hkOk
      have hK10Sk : W.sk.K = 10 := hSK.1.trans hPi.1.1.2
      exact cand11_all21_excluded_unconditional W.D' W.hT' W.ha0'
        (W.he1'.trans (by have := hp.2.2.2.2.1.2; omega))
        (W.hq0'.trans (by have := hp.2.2.2.2.2.1.2; omega)) W.hm30' hB16
        k false W.shSk hK10
        (by change (canonicalDihedralHShell W.D' W.hT' W.ha0' hK10 W.shSk false).toList = _
            rw [canonicalDihedralHShell_cast W.D' W.hT' W.ha0' hK10 W.hSkK hK10Sk.symm W.shSk,
                hHShell, hkOk.1.2])
        (by change canonicalDihedralWord W.D' W.hT' W.ha0' hK10 W.shSk false = _
            rw [canonicalDihedralWord_cast W.D' W.hT' W.ha0' hK10 W.hSkK hK10Sk.symm W.shSk]
            exact hkOk.2.symm)
        (fun h0 =>
          have hC0 : W.sk.cSS = 0 := hSK.2.2.1.trans (hkOk.1.1.symm.trans h0)
          ⟨by simpa [optReflectCover] using hPureIfCSS0 hC0, fun p0 p1 p2 p3 hp => by
            rw [hkOk.1.2] at hp; have hCh := hS0.1
            have hCSS0D : W.b.dom.cSS = 0 := hkOk.1.1.symm.trans h0
            simp only [hCSS0D, ↓reduceIte, hp] at hCh
            exact d4EdgeChord_css0_of_coreAlign W.hSkK W.shSk hC0 hK10Sk W.core hp hCh⟩)
        (fun h1 =>
          have hC1D : W.b.dom.cSS = 1 := hkOk.1.1.symm.trans h1
          have hC1 : W.sk.cSS = 1 := hSK.2.2.1.trans hC1D
          have hPt58 : W.ptIdx = 58 := by
            have hAt := List.all_eq_true.mp cand11_cSS1_gTipPos_ok W.ptIdx hC11
            rw [Array.getElem?_eq_getElem hPtSz] at hAt; dsimp only [Option.bind] at hAt; rw [W.hPtDec] at hAt
            simp only [hC1D, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAt
            exact hAt.1
          have hPck : singlePocketCount W.D' = 1 ∧ doublePocketCount W.D' = 0 := by
            have hAt := List.all_eq_true.mp cand11_cSS1_gTipPos_ok W.ptIdx hC11
            rw [Array.getElem?_eq_getElem hPtSz] at hAt; dsimp only [Option.bind] at hAt; rw [W.hPtDec] at hAt
            simp only [hC1D, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hAt
            have hGT := hAt.2 e he; simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, decide_eq_true_eq] at hGT
            have hGT1 : 1 ≤ e.gTipLo := hGT.resolve_left (fun hn => hn W.hPtMem)
            unfold treeEntryMatchesBox at hMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, g1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
            have hPkt := List.all_eq_true.mp k3Tree_d4_gTipPos_pockets_ok (spec, box) hMem
            have hD4B : box.d.lo = 4 ∧ box.d.hi = 4 := by
              have hS' := hS.2.2.2.1; have hCnt := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.k3Tree_actual_box_counts_ok (spec, box) hMem
              simp only [Bool.and_eq_true, beq_iff_eq] at hCnt; have := hp.2.2.2.1; omega
            simp only [hD4B.1, hD4B.2, show (box.gTip.lo != 0) = true by simp; omega, beq_self_eq_true,
              Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hPkt
            have hC1P := hp.2.2.2.2.2.2.2.1; have hC2P := hp.2.2.2.2.2.2.2.2.1
            rw [W.hc1', W.hc2']; exact ⟨by omega, by omega⟩
          ⟨hPck.1, hPck.2, fun e' q0 q1 q2 q3 ht hq => by
            have hP := skelS3WFProps_of_check W.hWF
            obtain ⟨rep, fm, hEL, _, _, _, _, hI2f, hFm2⟩ := hP.hCSS1_ear hC1
            have hFmEq : e' = fm := by
              have hU := pt58_unique_two_ok; unfold checkPt58UniqueTwo at hU
              rw [W.hSd, Option.bind_some, W.hSb] at hU
              have h58 : PartitionTree.ptreePayloads[58]?.bind decodePartitionTreeBundleFromPayload = some W.b := by
                rw [← hPt58, Array.getElem?_eq_getElem hPtSz]; dsimp only [Option.bind]; exact W.hPtDec
              rw [h58] at hU
              have hSU := List.all_eq_true.mp hU W.sid W.hSidDom
              have hFk10 : W.sb.find? #[10, 4, 1, Int.ofNat W.sid] = some W.sk := by rwa [hC1D] at hFk
              rw [hFk10] at hSU
              have hFmL : fm < 10 := by
                have := (dssAtFull_ear_spec W.hWF hC1 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2
                have hIsE : ((4 : Nat) == 4 || (4 : Nat) == 5) = true := rfl
                have hE0 : W.sk.ears[0]? = some (rep, fm) := by
                  have : W.sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
                  simpa [Array.getElem?_toList] using this
                rw [← hK10Sk]
                simpa [mkSkelMetaS3, hIsE, hE0] using this
              have hE'Mem : e' ∈ (List.range 10).filter (fun i => W.sk.hShell.toList.getD i 0 == 2) := by
                have hM := List.mem_filter.mp (ht ▸ List.mem_cons_self)
                exact List.mem_filter.mpr ⟨hM.1, by rw [← hkOk.1.2]; exact hM.2⟩
              have hFmMem : fm ∈ (List.range 10).filter (fun i => W.sk.hShell.toList.getD i 0 == 2) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hFmL, by
                  have hEqG : W.sk.hShell.toList.getD fm 0 = W.sk.hShell.getD fm 0 := by
                    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList]
                  rw [hEqG, hFm2]; rfl⟩
              cases hL : (List.range 10).filter (fun i => W.sk.hShell.toList.getD i 0 == 2) with
              | nil => rw [hL] at hE'Mem; cases hE'Mem
              | cons a tl =>
                cases tl with
                | cons _ _ => dsimp only at hSU; rw [hL] at hSU; cases hSU
                | nil => rw [hL] at hE'Mem hFmMem; simp only [List.mem_singleton] at hE'Mem hFmMem; exact hE'Mem.trans hFmMem.symm
            have hCh := hS0.1
            simp only [hC1D, hEL] at hCh
            rw [hFmEq] at hq
            obtain ⟨_, fm2, hEL2, hKp1, _, _, _, hI2fL, _⟩ := hP.hCSS1_ear hC1
            have hFm2Eq : fm2 = fm := by rw [hEL] at hEL2; simp at hEL2; exact hEL2.2.symm
            rw [hFm2Eq] at hI2fL
            have hKp9 : W.sk.Kp = 9 := by omega
            have hQ0L : q0 < W.sk.Kp := by rw [hKp9]; have := List.mem_filter.mp (hq ▸ List.mem_cons_self); exact List.mem_range.mp this.1
            have hQ2L : q2 < W.sk.Kp := by
              rw [hKp9]; have := List.mem_filter.mp (hq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              exact List.mem_range.mp this.1
            have hCh' : skelHasChord W.sk (W.sk.dssDeep.getD q0 0) (W.sk.dssDeep.getD q2 0) = true := by
              rw [hkOk.1.2] at hq
              rw [hq] at hCh; exact hCh
            have hC02 := d4EdgeChord_of_coreAlign W.core hQ0L hQ2L hCh'
            have hI2fG (idx : Nat) : W.sk.i2f.getD idx 0 = ((List.range 10).filter (· != fm)).getD idx 0 := by
              have hEq := congrArg (fun l => l.getD idx 0) (hI2fL.trans (by rw [hK10Sk]))
              have hArr : W.sk.i2f.getD idx 0 = W.sk.i2f.toList.getD idx 0 := by
                by_cases hLt : idx < W.sk.i2f.size <;> simp [Array.getD, List.getD, hLt]
              exact hArr.trans hEq
            simp only [hI2fG, hKp9] at hC02
            rw [hFmEq]
            have hGoal : D4EdgeChord W.D' W.hT' W.ha0' W.shSk
                ((List.filter (· != fm) (List.range 10)).getD q0 0)
                ((List.filter (· != fm) (List.range 10)).getD ((q0 + 1) % 9) 0)
                ((List.filter (· != fm) (List.range 10)).getD q2 0)
                ((List.filter (· != fm) (List.range 10)).getD ((q2 + 1) % 9) 0) := hC02
            exact hGoal⟩)
    · by_cases hC17 : W.ptIdx ∈ ptreeCandB17Idxs
      · have hWsEq := ob_pos_word_mem_of_check DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.candB17_pos_uniq_ok
          W.hPtLt hC17 W.hPtDec hVal hobMem hkind hWs0Mem
        have hWInPos : word ∈ obPosWords ob := hWsEq ▸ hWInWs0
        have hPres := candB17_all369_pres_and_self232_ok
        unfold DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.checkCandB17All369PresAndSelf232 at hPres
        have hPi := List.all_eq_true.mp hPres W.ptIdx hC17
        rw [Array.getElem?_eq_getElem hPtSz] at hPi; dsimp only [Option.bind] at hPi; rw [W.hPtDec] at hPi
        dsimp only at hPi
        rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hPi
        dsimp only at hPi
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPi
        have hK9 : shellCount W.D' = 9 := hKDom.trans hPi.1.1.1.2
        have hB17 : W.D'.B = 17 := by rw [W.hB']; have := hS.2.1; omega
        have hC0 : W.sk.cSS = 0 := hSK.2.2.1.trans hPi.1.2
        have hOb := hPi.2 ob hobMem; rw [hkind] at hOb; simp only [bne_self_eq_false, Bool.false_or] at hOb
        have hSO := List.all_eq_true.mp hOb W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
        rw [W.hSkCatFind] at hSO
        simp only [Bool.and_eq_true] at hSO
        have hHit0 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hSO.2 word hWInPos)).1
        rw [← hSkAlign.1] at hHit0 hSO
        -- Strip `sortedDeepDegsOfFaces == dd` from `hHit0`
        have hHit :
            (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.candB17PhysLeafIdxsFixed.filterMap fun j =>
              (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
                (fun (_, c) => c.words.toList.any fun t =>
                  (findDih02Pres 9 W.sk.hShell.toList word
                    (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
            ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
                (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
                  (findDih02Pres 9 W.sk.hShell.toList word
                    (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
            ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
                (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
                  (findDih02Pres 9 W.sk.hShell.toList word
                    (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true := by
          rcases (Bool.or_eq_true _ _).mp hHit0 with hP | hH
          · left; obtain ⟨x, hx, hA⟩ := List.any_eq_true.mp hP
            obtain ⟨t, ht, hT'⟩ := List.any_eq_true.mp hA
            exact List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨t, ht, (Bool.and_eq_true _ _ |>.mp hT').2⟩⟩
          · obtain ⟨c, hc, hC⟩ := List.any_eq_true.mp hH
            simp only [Bool.and_eq_true] at hC
            rcases List.mem_append.mp hc with h14 | h17
            · right; left; exact List.any_eq_true.mpr ⟨c, h14, by simp [hC.1.1.1, hC.1.1.2, hC.2]⟩
            · right; right; exact List.any_eq_true.mpr ⟨c, h17, by simp [hC.1.1.1, hC.1.1.2, hC.2]⟩
        -- Extract `(0, 2)` chord from `other3_families_coreChord_ok` + `d4EdgeChord_of_coreAlign`
        have hChord02 : ∀ p0 p1 p2 p3,
            (List.range 9).filter (fun i => W.sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3] →
            D4EdgeChord W.D' W.hT' W.ha0' W.shSk p0 (p0 + 1) p2 (p2 + 1) := by
          intro p0 p1 p2 p3 hp
          have hCh := other3_families_coreChord_ok; unfold checkOther3FamiliesCoreChord at hCh
          rw [W.hSd, Option.bind_some, W.hSb] at hCh; dsimp only at hCh
          simp only [Bool.and_eq_true] at hCh
          have hBP := List.all_eq_true.mp hCh.1.2 W.ptIdx hC17
          rw [Array.getElem?_eq_getElem hPtSz] at hBP; dsimp only [Option.bind] at hBP; rw [W.hPtDec] at hBP
          dsimp only at hBP
          rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hBP
          have hBO := List.all_eq_true.mp hBP ob hobMem; rw [hkind] at hBO
          simp only [bne_self_eq_false, Bool.false_or] at hBO
          have hBS := List.all_eq_true.mp hBO W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
          have hF9 : W.sb.find? #[9, 4, 0, Int.ofNat W.sid] = some W.sk := by
            have hF0 := W.hSkFind
            rwa [hPi.1.1.1.2, hPi.1.1.2, hPi.1.2] at hF0
          rw [hF9] at hBS; simp only [Bool.and_eq_true] at hBS
          have hF := hBS.2; rw [hp] at hF
          have hK9Sk : W.sk.K = 9 := hSK.1.trans hPi.1.1.1.2
          exact d4EdgeChord_css0_of_coreAlign W.hSkK W.shSk hC0 hK9Sk W.core hp hF
        exact candB17_kill_via_pres hK2 W.D' W.hT' W.ha0'
          (W.he1'.trans (by have := hp.2.2.2.2.1.2; omega))
          (W.hq0'.trans (by have := hp.2.2.2.2.2.1.2; omega)) (hPureIfCSS0 hC0)
          W.hm30' hB17 W.shSk hK9
          (by rw [canonicalDihedralHShell_cast W.D' W.hT' W.ha0' hK9 W.hSkK (hSK.1.trans hPi.1.1.1.2).symm W.shSk]
              exact hHShell)
          (by rw [canonicalDihedralWord_cast W.D' W.hT' W.ha0' hK9 W.hSkK (hSK.1.trans hPi.1.1.1.2).symm W.shSk])
          hSO.1 hChord02 hHit
      · have hNotC : W.ptIdx ∉ ptreeCandBundleIdxs := by
          intro hC; have hP := cand14_partition_ok
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
            Bool.or_eq_true, decide_eq_true_eq] at hP
          exact (hP.1.2 W.ptIdx hC).elim hC11 hC17
        exact ptree_no_cand_of_not_mem W.hPtLt hNotC W.hPtDec hVal hobMem hkind
  | k5 =>
    have hWsPair := hRoute.2.2.2.2 (Or.inr hkind)
    obtain ⟨ws0, hWs0Mem, hWInWs0⟩ := hWsPair
    by_cases hK5 : W.ptIdx ∈ ptreeK5BundleIdxs
    · have hWsEq := ob_pos_word_mem_of_check DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.k5Nine_pos_uniq_ok
        W.hPtLt hK5 W.hPtDec hVal hobMem hkind hWs0Mem
      have hWInPos : word ∈ obPosWords ob := hWsEq ▸ hWInWs0
      have hPres := k5Nine_all335_pres_and_pt6_self_ok
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.checkK5NineAll335PresAndPt6Self at hPres
      have hPi := List.all_eq_true.mp hPres W.ptIdx hK5
      rw [Array.getElem?_eq_getElem hPtSz] at hPi; dsimp only [Option.bind] at hPi; rw [W.hPtDec] at hPi
      dsimp only at hPi
      rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hPi
      dsimp only at hPi
      have hOb := List.all_eq_true.mp hPi ob hobMem; rw [hkind] at hOb
      simp only [bne_self_eq_false, Bool.false_or] at hOb
      have hSO := List.all_eq_true.mp hOb W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
      rw [W.hSkCatFind] at hSO
      simp only [Bool.and_eq_true, beq_iff_eq] at hSO
      have hC0 : W.sk.cSS = 0 := hSK.2.2.1.trans hSO.1.1
      have hPure := hPureIfCSS0 hC0
      have hHit0 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hSO.2 word hWInPos)).1
      rw [← hSkAlign.1] at hHit0 hSO
      obtain ⟨⟨oB, oK, ohS, odd, ow⟩, hOMem, hOOk⟩ := List.any_eq_true.mp hHit0
      simp only [Bool.and_eq_true, beq_iff_eq] at hOOk
      rcases hOOk with ⟨⟨⟨hOB, hOK⟩, _⟩, hMatchD⟩
      have hCF := Bool.and_eq_true _ _ |>.mp DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.k5Nine_all335_coreForm_ok
      have hB_eq : W.D'.B = W.b.dom.B := by rw [W.hB']; have := hS.2.1; omega
      have hD_eq : deepCount W.D' = W.b.dom.d := by rw [W.hD']; have := hS.2.2.2.1; omega
      have hAlignO : ∃ (mir : Bool) (sh' : Nat) (hK' : shellCount (optReflectCover mir W.D') = W.b.dom.K),
          (canonicalDihedralHShell (optReflectCover mir W.D') (optReflectCover_residualTarget mir W.D' W.hT')
            ((optReflectCover_attachedLeafCount mir W.D' W.hT').trans W.ha0') hK' sh' false).toList = ohS ∧
          canonicalDihedralWord (optReflectCover mir W.D') (optReflectCover_residualTarget mir W.D' W.hT')
            ((optReflectCover_attachedLeafCount mir W.D' W.hT').trans W.ha0') hK' sh' false = ow ∧
          (deepCount W.D' = 4 → ∀ p0 p1 p2 p3,
            (List.range W.b.dom.K).filter (fun r => ohS.getD r 0 == 4) = [p0, p1, p2, p3] →
            D4EdgeChord (optReflectCover mir W.D') (optReflectCover_residualTarget mir W.D' W.hT')
              ((optReflectCover_attachedLeafCount mir W.D' W.hT').trans W.ha0') sh' p0 (p0 + 1) p2 (p2 + 1)) := by
        have hChTab := other3_families_coreChord_ok; unfold checkOther3FamiliesCoreChord at hChTab
        rw [W.hSd, Option.bind_some, W.hSb] at hChTab; dsimp only at hChTab
        simp only [Bool.and_eq_true] at hChTab
        have hKP := List.all_eq_true.mp hChTab.2 W.ptIdx hK5
        rw [Array.getElem?_eq_getElem hPtSz] at hKP; dsimp only [Option.bind] at hKP; rw [W.hPtDec] at hKP
        dsimp only at hKP
        rw [show validatePartitionTreeFast W.b.dom W.b.nLeaves W.b.tree = some obs by rwa [validatePartitionTreeFast_eq]] at hKP
        dsimp only at hKP
        have hKO := List.all_eq_true.mp hKP ob hobMem; rw [hkind] at hKO
        simp only [bne_self_eq_false, Bool.false_or] at hKO
        have hKS := List.all_eq_true.mp hKO W.sid (wordInObligation_props hwin).2.2.2.2.2.2.1
        rw [show W.sb.find? #[Int.ofNat W.b.dom.K, Int.ofNat W.b.dom.d, 0, Int.ofNat W.sid] = some W.sk by
          have hF0 := W.hSkFind; rwa [hSO.1.1] at hF0] at hKS
        have hHS_dom : (canonicalDihedralHShell W.D' W.hT' W.ha0' hKDom W.shSk false).toList = W.sk.hShell.toList := by
          rw [canonicalDihedralHShell_cast W.D' W.hT' W.ha0' hKDom W.hSkK hSK.1.symm W.shSk]; exact hHShell
        have hW_dom : canonicalDihedralWord W.D' W.hT' W.ha0' hKDom W.shSk false = word :=
          canonicalDihedralWord_cast W.D' W.hT' W.ha0' hKDom W.hSkK hSK.1.symm W.shSk
        by_cases hD4 : W.b.dom.d = 4
        · simp only [hD4, beq_self_eq_true, ↓reduceIte] at hMatchD hKS
          obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hMatchD
          have hChord02 : ∀ p0 p1 p2 p3,
              (List.range W.b.dom.K).filter (fun i => W.sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3] →
              D4EdgeChord W.D' W.hT' W.ha0' W.shSk p0 (p0 + 1) p2 (p2 + 1) := fun p0 p1 p2 p3 hp => by
            simp only [Bool.and_eq_true] at hKS
            have hF := hKS.2; rw [hp] at hF
            exact d4EdgeChord_css0_of_coreAlign W.hSkK W.shSk hC0 hSK.1 W.core hp hF
          obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 W.D' W.hT' W.ha0' W.hm30'
            hPure W.hClean' (hD_eq.trans hD4) hKDom W.shSk
            hHS_dom hW_dom (Bool.and_eq_true _ _ |>.mp hKS).1 (findDih02Pres_sound hFind) hChord02
          exact ⟨m, sh', hK', hHS', hW', fun _ => hCh'⟩
        · have hD3 : W.b.dom.d = 3 := by
            simp only [beq_false_of_ne hD4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hKS
            exact hKS.1
          simp only [hD3] at hMatchD
          obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hMatchD
          have hLens : ohS.length = W.b.dom.K ∧ ow.length = W.b.dom.K := by
            rcases List.mem_append.mp hOMem with hHM | hSM
            · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hHM
              have hi : i < globalOracleAllHermitianPayloads.size := List.mem_range.mp hiR
              simp only [Array.getElem?_eq_getElem hi] at hInI
              cases hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) with
              | none => rw [hDec] at hInI; simp at hInI
              | some arr =>
                rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
                simp only [Prod.mk.injEq] at hcEq
                rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
                have hRow := List.all_eq_true.mp hCF.1 i (List.mem_range.mpr hi)
                rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
                have hC := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hcMem)
                have hCR := Bool.and_eq_true _ _ |>.mp hC.2
                have hWId : cert.word.toList.length = W.b.dom.K := by
                  have hRL := List.all_eq_true.mp hermitian_word_len_ok i (List.mem_range.mpr hi)
                  rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRL
                  have hSz := beq_iff_eq.mp (List.all_eq_true.mp hRL cert hcMem)
                  rw [← hOK, ← hCK, Array.length_toList]; exact hSz
                exact ⟨by rw [← hCH, hCK, hOK]; simp [DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces],
                  by rw [← hCW]; exact hWId⟩
            · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hSM
              have hi : i < GlobalOracle.schurPayloads.size := List.mem_range.mp hiR
              simp only [Array.getElem?_eq_getElem hi] at hInI
              cases hDec : decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) with
              | none => rw [hDec] at hInI; simp at hInI
              | some arr =>
                rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
                simp only [Prod.mk.injEq] at hcEq
                rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
                exact ⟨by rw [← hCH, hCK, hOK]; simp [DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces],
                  by rw [← hCW, hCK, hOK]; simp [wordOfFaces]⟩
          obtain ⟨sh', hK', hHS', hW'⟩ := checkDihAtEq_transport W.D' W.hT' W.ha0' W.hClean'
            hKDom W.shSk hHS_dom hW_dom hLens.1 hLens.2 (findDihAt_sound hFind)
          exact ⟨m, sh', hK', hHS', hW', fun h4 => absurd (hD_eq.symm.trans h4) hD4⟩
      obtain ⟨mir, sh', hK', hHS', hW', hCh'⟩ := hAlignO
      have he1D' : singleEarCount W.D' = 0 := W.he1'.trans (by have := hp.2.2.2.2.1.2; omega)
      have hq0D' : quadCapCount W.D' = 0 := W.hq0'.trans (by have := hp.2.2.2.2.2.1.2; omega)
      have hDDD3 (fs : Array TriFace)
          (hCoreOk :
            (let d := 30 - W.b.dom.B - W.b.dom.K
             let dddCnt := ((centralFacesOfTri W.b.dom.B fs.toList).toList.filter fun (a, b, c) => a ≥ W.b.dom.K && b ≥ W.b.dom.K && c ≥ W.b.dom.K).length
             if d == 3 && dddCnt == 0 then DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore.checkD3F0CentralForm W.b.dom.K
               (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K fs.toList) (centralFacesOfTri W.b.dom.B fs.toList)
             else if d == 3 && dddCnt == 1 then DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm W.b.dom.K
               (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K fs.toList) (centralFacesOfTri W.b.dom.B fs.toList)
             else if d == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm W.b.dom.K
               (DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K fs.toList) (centralFacesOfTri W.b.dom.B fs.toList)
             else false) = true)
          (hHS_fs : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K fs.toList = ohS)
          (hD3 : deepCount W.D' = 3) :
          (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces (optReflectCover mir W.D')).card =
            ((centralFacesOfTri W.b.dom.B fs.toList).toList.filter fun (a, b, c) => a ≥ W.b.dom.K && b ≥ W.b.dom.K && c ≥ W.b.dom.K).length := by
        have hD3B : 30 - W.b.dom.B - W.b.dom.K = 3 := by
          have hSD := site_decomposition W.D'; rw [W.hm30', hB_eq, hKDom, hD3] at hSD; omega
        obtain ⟨hSum, hLe1⟩ := (k5_coreForm_lens hCoreOk).2 hD3B
        rw [hHS_fs] at hSum
        have hPure' : pureShellSites (optReflectCover mir W.D') = ∅ := by
          cases mir <;> [exact hPure; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites W.D').trans hPure]
        have hCard := (DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring.d3_dddFaces_card_of_hShell (optReflectCover mir W.D')
          (optReflectCover_residualTarget mir W.D' W.hT')
          ((optReflectCover_attachedLeafCount mir W.D' W.hT').trans W.ha0')
          ((optReflectCover_m mir W.D').trans W.hm30') hPure'
          (optReflectCover_oooBoundaryEdges_empty mir W.D' W.hT' he1D' hq0D')
          ((optReflectCover_deepCount mir W.D').trans hD3) hK' sh' hHS').2
        omega
      have hPure' : pureShellSites (optReflectCover mir W.D') = ∅ := by
        cases mir <;> [exact hPure; exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites W.D').trans hPure]
      rcases List.mem_append.mp hOMem with hHM | hSM
      · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hHM
        have hi : i < globalOracleAllHermitianPayloads.size := List.mem_range.mp hiR
        simp only [Array.getElem?_eq_getElem hi] at hInI
        cases hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) with
        | none => rw [hDec] at hInI; simp at hInI
        | some arr =>
          rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
          simp only [Prod.mk.injEq] at hcEq
          rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
          have hRow := List.all_eq_true.mp hCF.1 i (List.mem_range.mpr hi)
          rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
          have hCR0 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hcMem)
          have hCR := Bool.and_eq_true _ _ |>.mp hCR0.2
          have hCB' : cert.B = W.b.dom.B := hCB.trans hOB
          have hCK' : cert.K = W.b.dom.K := hCK.trans hOK
          have hCoreOk' := hCR.1; rw [hCB', hCK'] at hCoreOk'
          have hHS_fs : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K cert.k1Faces.toList = ohS := by
            rw [← hCB', ← hCK', hCH]
          exact k5Nine_all335_excluded_unconditional W.D' W.hT' W.ha0' he1D' hq0D' W.hm30' hB_eq
            (Or.inl ⟨i, hi, arr, cert, hDec, hcMem, hCB', hCK', mir, sh', hK', hPure',
              by rw [hHS']; exact hHS_fs.symm, by rw [hW', ← hCW], hDDD3 cert.k1Faces hCoreOk' hHS_fs,
              fun h4 p0 p1 p2 p3 hp => hCh' h4 p0 p1 p2 p3 (by rwa [← hHS_fs])⟩)
      · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hSM
        have hi : i < GlobalOracle.schurPayloads.size := List.mem_range.mp hiR
        simp only [Array.getElem?_eq_getElem hi] at hInI
        cases hDec : decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) with
        | none => rw [hDec] at hInI; simp at hInI
        | some arr =>
          rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
          simp only [Prod.mk.injEq] at hcEq
          rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
          have hRow := List.all_eq_true.mp hCF.2 i (List.mem_range.mpr hi)
          rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
          have hCR := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hcMem)
          have hCB' : cert.B = W.b.dom.B := hCB.trans hOB
          have hCK' : cert.K = W.b.dom.K := hCK.trans hOK
          have hCoreOk' := hCR.1; rw [hCB', hCK'] at hCoreOk'
          have hHS_fs : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.hShellOfFaces W.b.dom.B W.b.dom.K cert.faces.toList = ohS := by
            rw [← hCB', ← hCK', hCH]
          exact k5Nine_all335_excluded_unconditional W.D' W.hT' W.ha0' he1D' hq0D' W.hm30' hB_eq
            (Or.inr ⟨i, hi, arr, cert, hDec, hcMem, hCB', hCK', mir, sh', hK', hPure',
              by rw [hHS']; exact hHS_fs.symm, by rw [hW', ← hCW, hCB', hCK'], hDDD3 cert.faces hCoreOk' hHS_fs,
              fun h4 p0 p1 p2 p3 hp => hCh' h4 p0 p1 p2 p3 (by rwa [← hHS_fs])⟩)
    · exact ptree_no_k5_of_not_mem W.hPtLt hK5 W.hPtDec hVal hobMem hkind

end

end DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion
