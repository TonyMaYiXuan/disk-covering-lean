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
public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
public import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
meta import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
meta import DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
meta import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances

/-!
Final Field #8 (`CoveragePartition.KernelDispatch.refuteK3Tree`) assembly across
all `10` cells (`md[13, 19, 25, 26, 28, 66, 70, 71, 128, 129]`, `20` sub-boxes,
`64/64` `PartitionTree` bundles, `1,039` DP leaves + `7` phys leaves +
`14/64` `hCandOnly` + `9/64` `hK5Only` + `GlobalOracleShared`).

Design verdicts:
1. **Active-leaf witness type (`PTFinalActiveWitness` vs `PartitionTreeActiveWitness`)**:
   Bypassed completely by invoking `CyclicDP.TreeWiring.partitionTree_cell_final_closed`
   directly (instead of `CyclicDP.Dispatch.refuteK3Tree`), so `Bridges.NativePartitionTreeLeaves`'s
   `PTFinalActiveWitness` plugs in verbatim with zero adapter or existing-file edits.
2. **Guard interface (`K3TreeLeafGuards`)**: mirrors the exact proved theorems of
   `PartitionTree.ShardGuards` with no import cycle on the corresponding guard module
   (matching `CyclicDP.Dispatch.K3ShardGuards` mirroring `CyclicDP.ShardGuards`).
3. **`GlobalOracleShared` (`2/2` shared K5 entries)**: concatenated into
   `globalOracleAllHermitianPayloads:= GlobalOracle.hermitianPayloads ++
   GlobalOracleShared.hermitianPayloads` (`17 + 1 = 18` payloads) and plugged directly
   into `CyclicDP.TreeWiring.partitionTree_cell_final_closed`'s `hGOShard` parameter.
4. **`5/10` + `5/10` = `10/10` catalog alignment**:
   - `md[13, 19, 66, 128, 129]` (`9/20` sub-boxes): unconditional via
     `PartitionTree.SkeletonExtract.k3TreeCatalogAlignment_of_cover`.
   - `md[25, 26, 28, 70, 71]` (`11/20` sub-boxes): from
     `PartitionTree.HigherDEar.k3TreeHigherDCatalog_all5_of_corePeel hCorePeel`.
5. **Exact localized open sub-obligations**:
   - `hCorePeel: K3HigherDEarCorePeelHyp` (`fd[129, 133, 161, 132]` for `md[26, 71]`).
   - `hActiveRest`: `7/7` `PhysPart00` `checkPhysLeafWordComplete` matches OR
     `1,039/1,039` `DPPart00..07` `Schema3SidOutcome → False` graph-to-cover
     realizations (`Bridges.NativePartitionTreeLeaves.Schema3DPLeafRealization`), with `b`
     bound to `PartitionTree.ptreePayloads[ptIdx]` and `sk` in `hSkAlign` scoped
     to `sb.find? #[b.dom.K, b.dom.d, b.dom.cSS, hSk.sk.sid] = some sk`.
   - `hCand11` + `hCandB17`: clean split of the `14/64` candidate-bearing bundles
     (with `50/64` non-cand bundles discharged unconditionally via
     `ptree_no_cand_of_not_mem`):
     - `hCand11` (`ptreeCandB16Idxs = [0,1,3,4,5,6,7,8,9,11,58]` in `md[25, 26]`,
       `D.B = 16`, `21/21` `FAM_07` candidates via `NativeCandDischarge`).
     - `hCandB17` (`ptreeCandB17Idxs = [42,43,46]` in `md[70]`, `D.B = 17`,
       discharged directly to `False`, matching
       `PartitionTree.NonPeelExclusion.candB17_excluded_of_physLeaf_or_oracle`).
   - `hK5Nine`: localized strictly to the `9/64` K5-bearing bundles
     `[6,8,27,28,31,34,35,37,38]` (`md[25, 66]`), with `b` bound to
     `PartitionTree.ptreePayloads[ptIdx]` and `55/64` non-k5 bundles discharged
     unconditionally via `ptree_no_k5_of_not_mem`.
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 DPBundleS3 DPLeafS3 BndTableS3 decodeSkelBankS3 decodeDPBundleS3
   compileConstraintsS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (LeafObligation PhysLeafCert validatePartitionTree wordInObligation)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (attachedLeafCount)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation ofNKPartitionTreeBundle)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound nkK2Memo_empty_sound checkK3Schema3BundleWithMemo_sound
   checkOneLeafSidS3_sound Schema3SidOutcome physLeafTolDefault7 physLeaf7_active_excluded)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   checkPhysLeafWordComplete domainPoint_mem_props NativeCandDischarge)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree GlobalOracleK5ShardWitness)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (PTFinalActiveWitness checkPhysLeafOnlineSumPayload partitionTree_cell_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkPTreeCatalogCoversHShell skelCatalogMatch_of_checkPTreeCoversHShell
   findGlobalOracleHermitianK1 findGlobalOracleHermitianIso findGlobalOracleSchurK1
   globalOracleK5_of_hermitianK1_find globalOracleK5_of_hermitianIso_find
   globalOracleK5_of_schurK1_find)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
  (ptree_shard_native_ok actualKernelSubBoxes k3Tree_subBox_params mem_actualKernelSubBoxes_of_cert)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
  (actualKernelSubBoxesIndexed actualKernelSubBoxesIndexed_map_eq
   K3TreeSubBoxEntry k3TreeSubBoxTable treeEntryMatchesBox
   k3TreeTable_matches_apt_ok k3TreeTable_real_ptree_ok
   checkK3TreeTableMatchesAPT checkK3TreeTableRealPTree
   checkK3TreePTreeReal k3TreePTreeReal_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
  (ptreeCandBundleIdxs ptreeK5BundleIdxs ptree_no_cand_of_not_mem ptree_no_k5_of_not_mem
   nativeCandDischarge_of_findCand21)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (K3TreeCatalogRow k3TreeCatalogAlignment_of_cover)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
  (K3HigherDEarCorePeelHyp k3TreeHigherDCatalog_all5_of_corePeel)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)

@[expose] public section

/-! ## Section 1: Guard Interface Mirroring `PartitionTree.ShardGuards` -/

/-- Combined Hermitian array: `GlobalOracle` (`17`) + `GlobalOracleShared` (`1`, `2` certs). -/
def globalOracleAllHermitianPayloads : Array Payload :=
  GlobalOracle.hermitianPayloads ++ GlobalOracleShared.hermitianPayloads

/-- Guard interface mirroring the proved `native_decide` theorems of
`PartitionTree.ShardGuards` (no import cycle on the corresponding guard module). -/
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

theorem K3TreeLeafGuards.globalOracleAll_shard_native_ok (hG : K3TreeLeafGuards) :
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
  exact ⟨⟨⟨hGO.1.1, hG.globalOracleShared_herm_all_ok⟩, hGO.1.2⟩, hGO.2⟩

/-- Also check `PhysPart00` `checkNativePhysLeafPayload` bridge note: `CyclicDP.TreeWiring`
only consumes `hPTShard.2` for `ofPhysLeafOnlineSum` indirectly via `PartitionTree.checked`,
and `physLeaf7_active_witness` works directly on `PhysPart00.payloads`. -/
private theorem k3Tree_entry_match_for_subBox {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) :
    ∃ (i : Nat) (e : K3TreeSubBoxEntry),
      e ∈ k3TreeSubBoxTable ∧
      treeEntryMatchesBox e i box = true ∧
      (∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size) ∧
      (∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) := by
  have hIdxEx : ∃ i : Nat, (i, spec, box) ∈ actualKernelSubBoxesIndexed .k3Tree := by
    rw [← actualKernelSubBoxesIndexed_map_eq .k3Tree, List.mem_map] at hMem
    obtain ⟨⟨i, spec', box'⟩, hIn, hEq⟩ := hMem
    cases hEq; exact ⟨i, hIn⟩
  obtain ⟨i, hiMem⟩ := hIdxEx
  have hM := k3TreeTable_matches_apt_ok
  have hR := k3TreeTable_real_ptree_ok
  unfold checkK3TreeTableMatchesAPT at hM
  unfold checkK3TreeTableRealPTree at hR
  simp only [Bool.and_eq_true, beq_iff_eq] at hM
  obtain ⟨⟨⟨⟨⟨⟨hLenE, hLenA⟩, hZipM⟩, _⟩, _⟩, _⟩, _⟩ := hM
  have hLen : k3TreeSubBoxTable.length = (actualKernelSubBoxesIndexed .k3Tree).length := by omega
  obtain ⟨j, hjA, hEqA⟩ := List.getElem_of_mem hiMem
  have hjE : j < k3TreeSubBoxTable.length := by omega
  have hPairM : treeEntryMatchesBox (k3TreeSubBoxTable[j]'hjE) i box = true := by
    have hjZ : j < (List.zipWith (fun e (i, _, box) => treeEntryMatchesBox e i box)
        k3TreeSubBoxTable (actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hZipM _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hPairR : (k3TreeSubBoxTable[j]'hjE).ptreeIdxs.all (checkK3TreePTreeReal box) = true := by
    have hjZ : j < (List.zipWith (fun e (_, _, box) =>
        e.ptreeIdxs.all (checkK3TreePTreeReal box))
        k3TreeSubBoxTable (actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hR _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hEM := hPairM
  unfold treeEntryMatchesBox at hPairM
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hPairM
  refine ⟨i, k3TreeSubBoxTable[j]'hjE, List.getElem_mem hjE, hEM, ?_, ?_⟩
  · intro idx hidx
    exact hPairM.1.1.1.1.2 idx hidx
  · intro idx hidx
    exact List.all_eq_true.mp hPairR idx hidx

/-! ## Section 2: `checkK3Schema3BundleWithMemo`-Based `hActive` Helper -/

/-- Direct `False` exclusion for any active `LEAF_MODE_DP` leaf certified via
`checkK3Schema3BundleWithMemo` (matching `PartitionTree.ShardGuards.dpPart_all64_verified`). -/
theorem schema3DP_active_leaf_excluded_of_memo (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int} {skelBank : K2Map (Array Int) SkelS3}
    {mIn mOut : K2Memo} {piBun nChk : Nat}
    (hmIn : NKK2MemoSound 218039432 1000000000 mIn)
    (hChk : checkK3Schema3BundleWithMemo dpData ptreeData skelBank mIn = some (piBun, nChk, mOut))
    {b : PartitionTreeBundle}
    (hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
      | some ptb => ofNKPartitionTreeBundle ptb = b
      | none => False)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {lid : Nat} {ob : LeafObligation}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta} {word : List Nat}
    (hwin : wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hKPos : 0 < b.dom.K)
    (hDpLeaf : ∀ (bun : DPBundleS3), decodeDPBundleS3 dpData = some bun →
      ∃ lf : DPLeafS3,
        (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
          m.insert #[Int.ofNat lf'.leafId] lf')
          (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
            #[Int.ofNat lid] = some lf)
    (hSkAlign : ∀ (sk : SkelS3),
      skelBank.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
        Int.ofNat b.dom.cSS, Int.ofNat skMeta.sid] = some sk →
      sk.hShell = skMeta.hShell ∧
      (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips))
    (hExclLen : ∀ (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
      (obNK : NativeKernel.VoronoiK3.LeafObligation),
      ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
      ∀ w ∈ (compileConstraintsS3 domNK sk skMeta.sid obNK.constraints).exclWords,
        w.length = domNK.K)
    (hReal : ∀ (bun : DPBundleS3) (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
      (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
        NativeKernel.VoronoiK3.MotherPriceTable)),
      Schema3SidOutcome bun domNK sk skMeta.sid word resolved →
      False) :
    False := by
  obtain ⟨bun, ptb, obsNK, hbun, hptb, hvalNK, _, _, _, _, _, _, _, hNum, hDen, _, _, hEach⟩ :=
    checkK3Schema3BundleWithMemo_sound hK2 hmIn hChk
  rw [hptb] at hPtMatch; subst hPtMatch
  have hValFixed :=
    DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_validatePartitionTree_eq ptb.dom ptb.nLeaves ptb.tree
  rw [hvalNK] at hValFixed
  dsimp only [ofNKPartitionTreeBundle] at hVal
  have hValF : validatePartitionTree (ofNKDomainSpec ptb.dom) ptb.nLeaves
      (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKPartitionTree ptb.tree) =
      some (obsNK.map ofNKLeafObligation) := by
    have h1 := DiskCovering.N30.Lower.Residual.Bridges.AuxNative.validatePartitionTreeFast_eq
      (ofNKDomainSpec ptb.dom) ptb.nLeaves
      (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKPartitionTree ptb.tree)
    have h2 : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.validatePartitionTreeFast
        (ofNKDomainSpec ptb.dom) ptb.nLeaves
        (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKPartitionTree ptb.tree) =
        some (obsNK.map ofNKLeafObligation) := by
      simpa using hValFixed.symm
    exact h1.symm.trans h2
  rw [hValF] at hVal; simp only [Option.some.injEq] at hVal
  subst hVal
  obtain ⟨obNK, hobNKMem, rfl⟩ := List.mem_map.mp hobMem
  have hkindNK : obNK.kind = .active lid := by
    cases hk : obNK.kind with
    | active lid' => simp [ofNKLeafObligation,
        DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKLeafKind, hk] at hkind; subst hkind; rfl
    | empty | cand | k5 => simp [ofNKLeafObligation,
        DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKLeafKind, hk] at hkind
  obtain ⟨lf, hlfFind⟩ := hDpLeaf bun hbun
  have hsidMem : skMeta.sid ∈ obNK.sids := by
    unfold wordInObligation at hwin
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hwin
    exact hwin.1.2
  obtain ⟨sk, resolved, mIn', mOut', hSkFind, hResNE, hmIn', _, hChk1⟩ :=
    hEach obNK hobNKMem lid lf hkindNK hlfFind skMeta.sid hsidMem
  have hAlign := hSkAlign sk hSkFind
  have hKPosNK : 0 < ptb.dom.K := by simpa [ofNKPartitionTreeBundle, ofNKDomainSpec] using hKPos
  obtain ⟨_, outcome⟩ := checkOneLeafSidS3_sound hK2 hNum hDen hResNE (by rwa [hNum, hDen]) hChk1 hKPosNK
    hAlign.1 hAlign.2 (hExclLen ptb.dom sk obNK rfl rfl) hwin
  exact hReal bun ptb.dom sk resolved outcome

/-! ## Section 3: GlobalOracleShared K5 & Candidate-14 Helpers -/

/-- Exact K5 witness builder searching `globalOracleAllHermitianPayloads` (`17 + 1` payloads,
covering `GlobalOracle` AND `GlobalOracleShared`'s `2` shared entries). -/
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

/-- Exact `11/14` `B = 16` candidate bundles (`md[25]` `[0,1,3..9,11]` + `md[26]` `[58]`),
accounting for all `16` `.cand` leaves = `21/21` `FAM_07` candidate leaves (`84/84` `V₄`). -/
def ptreeCandB16Idxs : List Nat :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 58]

/-- Exact `3/14` `B = 17` bundles (`md[70]` `[42, 43, 46]`, `5` `.cand` leaves = `369`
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

/-- Exact `11/14` `B = 16` `hCandOnly` obligation (`md[25]` `[0,1,3..9,11]` + `md[26]` `[58]`),
binding `b` to `PartitionTree.ptreePayloads[ptIdx]`. All `50/64` non-cand bundles are
discharged unconditionally by `ptree_no_cand_of_not_mem`. -/
abbrev K3TreeCand11Obligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
      (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
      (_hCand11 : ptIdx ∈ ptreeCandB16Idxs)
      (b : PartitionTreeBundle)
      (_hPtDec : decodePartitionTreeBundleFromPayload
        (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
      (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
      {sid : Nat} {skCat : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
      {shift : Nat} {mirror : Bool}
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

/-- Exact `3/14` `B = 17` candidate-labeled obligation (`md[70]` `[42, 43, 46]`),
discharging directly to `False` (matching `PartitionTree.NonPeelExclusion.candB17_excluded_of_physLeaf_or_oracle`
via `PartitionTree.physLeafPayloads[8..13]` + `GlobalOracle.hermitianPayloads[14]`)
instead of requiring `NativeCandDischarge` (`D.B = 16`). -/
abbrev K3TreeCandB17Obligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (_hCandB17 : ptIdx ∈ ptreeCandB17Idxs)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
    {shift : Nat} {mirror : Bool}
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
        False

/-- Exact `9`-bundle `hK5Only` obligation (`md[25, 66]`: `ptIdx ∈
[6, 8, 27, 28, 31, 34, 35, 37, 38]`) against `globalOracleAllHermitianPayloads`
(`GlobalOracle` `17` + `GlobalOracleShared` `1`/`2` certs) and `GlobalOracle.schurPayloads` (`3`),
binding `b` to `PartitionTree.ptreePayloads[ptIdx]` (matching
`PartitionTree.NonPeelExclusion.K3TreeK5NineBoundObligation` verbatim). All `55/64` non-k5 bundles
are discharged unconditionally by `ptree_no_k5_of_not_mem`. -/
abbrev K3TreeK5NineObligation : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (_hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
    {shift : Nat} {mirror : Bool}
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

/-- Exact remaining active-leaf obligation after `K3TreeLeafGuards` proves `7/7` `PhysPart00`
online-K2 bounds and `64/64` `DPPart00..07` (`1,039/1,039` DP leaves) schema-3 checks:
either a `PhysPart00` word-completeness match (discharged via `physLeaf7_active_excluded`),
or a `Schema3SidOutcome → False` realization (discharged via `schema3DP_active_leaf_excluded_of_memo`).
Matches `PartitionTree.NonPeelExclusion.K3TreeActiveLeafFixedObligation` verbatim: binds `b` to
`PartitionTree.ptreePayloads[ptIdx]` and scopes `sk` in `hSkAlign` to `sb.find?`. -/
abbrev K3TreeActiveLeafObligation (hG : K3TreeLeafGuards) : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta}
    {shift : Nat} {mirror : Bool}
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

/-! ## Section 4: Master `KernelDispatch.refuteK3Tree` Closure (All `10` Cells / `20` Sub-Boxes) -/

/-- Helper building `K3TreeCatalogRow` from `PartitionTree.SkeletonExtract.ptreeCatalogCovers_of_canon_mem`
for the `5` unconditional `d ∈ {2, 3}` `k3Tree` cells (`md[13, 19, 66, 128, 129]`). -/
private noncomputable def mkCatalogRowNon5
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {box : DomainBox} {hInBox : extractDomainPoint D ∈ box}
    {haHi : box.a.hi ≤ 0} {e : K3TreeSubBoxEntry}
    {hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size}
    {hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true}
    {pis : List Nat} {target : List (List Nat)}
    (hSub : ∀ pi ∈ pis, pi ∈ e.ptreeIdxs)
    (hNe47 : ∀ pi ∈ pis, pi ≠ 47)
    (hOk : DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.checkPTreeGroupCoversCanonList pis target = true)
    {K0 : Nat} (hK0 : shellCount D = K0) (hK0Pos : 0 < K0)
    (hMem : DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT
      (attachedLeafCount_zero_of_domainBox hInBox haHi) hK0 0 false) ∈ target) :
    K3TreeCatalogRow D hT box hInBox haHi e hIdxLe hReal := by
  let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hSz : (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK0 0 false).size = K0 := by
    simp [DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hEx := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.ptreeCatalogCovers_of_canon_mem hOk (by rw [hSz]; exact hK0Pos) hMem
  let pi := Classical.choose hEx
  have hSp1 := Classical.choose_spec hEx
  have hSp2 := Classical.choose_spec hSp1
  let b := Classical.choose hSp2
  have ⟨hPiPis, hDec, hCat0⟩ := Classical.choose_spec hSp2
  have hPiMem : pi ∈ e.ptreeIdxs := hSub pi hPiPis
  have hDec' : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(hIdxLe pi hPiMem)) = some b := hDec
  have hS := k3TreePTreeReal_sound (hReal pi hPiMem) (hIdxLe pi hPiMem) rfl hDec'
  have hK : shellCount D = b.dom.K := by
    rcases (domainPoint_mem_props hInBox).2.2.1 with ⟨hpL, hpH⟩
    rcases hS.2.2.1 with ⟨hkL, hkH⟩
    omega
  exact {
    ptIdx := pi
    hPtMem := hPiMem
    b := b
    hPtDec := hDec'
    hGMax47 := fun h47 => absurd h47 (hNe47 pi hPiPis)
    hCat := by
      dsimp only
      have hgen : ∀ (k1 k2 : Nat) (hk1 : shellCount D = k1) (hk2 : shellCount D = k2),
          k1 = k2 →
          DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hk1 0 false =
            DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hk2 0 false := by
        rintro k1 _ hk1 hk2 rfl; rfl
      rw [hgen _ _ hK hK0 (hK.symm.trans hK0)]; exact hCat0 }

/-- Unified `10/10` catalog alignment (`md[13, 19, 66, 128, 129]` unconditional +
`md[25, 26, 28, 70, 71]` from `K3HigherDEarCorePeelHyp`). -/
theorem k3TreeCatalog_all10_of_corePeel
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) :
    Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) := by
  by_cases h5 : e.cellIdx ∈ [25, 26, 28, 70, 71]
  · exact k3TreeHigherDCatalog_all5_of_corePeel hCorePeel D hT hMem hInBox iCell e he hMatch
      hIdxLe hReal h5
  · have haHi := (k3Tree_subBox_params hMem).1
    have ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    have hp := domainPoint_mem_props hInBox
    have hfMem : box.f.lo ≤ (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D : Int) ∧
        (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D : Int) ≤ box.f.hi := by
      have hM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff _ _).mp hInBox
      have hf := hM.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
        Bool.and_eq_true] at hf
      exact ⟨of_decide_eq_true hf.1, of_decide_eq_true hf.2⟩
    have hFCardEq : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card =
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D :=
      DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.dddFaces_card_eq_dddFaceCount D
    have hCntBox := List.all_eq_true.mp DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.k3Tree_actual_box_counts_ok (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hCntBox
    have hm30 : D.m = 30 := by have := hp.1; omega
    have hCaps := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover
      D hT hm30
    have hDegGe4 : ∀ z ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites D,
        4 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D z :=
      fun z hz => DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
    have hBoxMatch := hMatch; unfold treeEntryMatchesBox at hBoxMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBoxMatch
    have hCases : e = ⟨13, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [23], [], [], []⟩ ∨
        e = ⟨19, 0, 3, 0, 0, 0, 1, RegimeSet.bhOnly, [20, 21, 22], [], [], []⟩ ∨
        e = ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.bhOnly, [26, 27, 28, 29, 30, 31], [], [1, 2, 3, 4, 5, 6, 7, 10], [1, 2]⟩ ∨
        e = ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.zOnly, [32, 33, 34, 35, 36, 37, 38], [], [8, 9, 10, 11, 12, 13], [0]⟩ ∨
        e = ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.bhOnly, [48, 49], [], [], []⟩ ∨
        e = ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [54], [], [], []⟩ ∨
        e = ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.bhOnly, [47, 52, 50, 51], [], [], []⟩ ∨
        e = ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.zOnly, [53, 55, 56], [], [], []⟩ ∨
        e = ⟨129, 0, 3, 1, 3, 1, 1, RegimeSet.all, [62, 61], [], [], []⟩ := by
      simp only [k3TreeSubBoxTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | (exfalso; revert h5; decide) | simp
    have hC_clean (hB : box.B.lo = 16 ∧ box.K.lo = 12 ∨ box.B.lo = 16 ∧ box.K.lo = 11 ∨
        box.B.lo = 17 ∧ box.K.lo = 10 ∨ box.B.lo = 18 ∧ box.K.lo = 9 ∧ box.gTip.hi = 0) :
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketCount D = 0 ∧
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketCount D = 0 := by
      have hc := hCntBox.2
      rcases hp.2.2.2.2.2.2.2.1 with ⟨hc1l, hc1h⟩
      rcases hp.2.2.2.2.2.2.2.2.1 with ⟨hc2l, hc2h⟩
      rcases hB with ⟨b1, k1⟩ | ⟨b1, k1⟩ | ⟨b1, k1⟩ | ⟨b1, k1, g1⟩ <;>
        (simp [b1, k1] at hc; try simp [g1] at hc) <;> exact ⟨by omega, by omega⟩
    have hC_ear1 (hB : box.B.lo = 18 ∧ box.K.lo = 9 ∧ box.gTip.hi = 3) :
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketCount D = 1 ∧
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.doublePocketCount D = 0 := by
      have hc := hCntBox.2
      have hc1 := hp.2.2.2.2.2.2.2.1
      have hc2 := hp.2.2.2.2.2.2.2.2.1
      simp [hB.1, hB.2.1, hB.2.2] at hc; exact ⟨by omega, by omega⟩
    have he1_0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarCount D = 0 := by
      have := hp.2.2.2.2.1; omega
    have hq0_0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.quadCapCount D = 0 := by
      have := hp.2.2.2.2.2.1; omega
    have hBLo (pi : Nat) (hPi : pi ∈ e.ptreeIdxs) (Bexp Kexp Dexp : Nat)
        (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp
          | none => false) = true) :
        D.B = Bexp ∧ shellCount D = Kexp ∧
        DiskCovering.N30.Lower.Geometry.GraphTopology.deepCount D = Dexp ∧
        box.B.lo = Bexp ∧ box.K.lo = Kexp := by
      have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
      cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
      | none => rw [hD] at hOk; cases hOk
      | some b =>
        simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
        have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hGTipHi : box.gTip.hi = e.gTipHi := hBoxMatch.1.1.1.1.1.1.1.1.1.2.symm
    have hFLo : box.f.lo = e.fLo := hBoxMatch.1.1.1.1.1.1.1.1.2.symm
    have hFHi : box.f.hi = e.fHi := hBoxMatch.1.1.1.1.1.1.1.2.symm
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 23 (by simp) 16 12 2 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inl ⟨by omega, by omega⟩)
      have hMem2 := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d2_clean_hShell_mem_enumD2 D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK (hCaps.2.1 hB he1_0)
      exact ⟨mkCatalogRowNon5 (pis := [23]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md13_catalog_covers_enumD2_ok hK (by decide) hMem2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 20 (by simp) 16 11 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 12) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkCatalogRowNon5 (pis := [20, 21, 22]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md19_bh_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 26 (by simp) 17 10 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 11) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkCatalogRowNon5 (pis := [26, 27, 28, 29, 30, 31]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md66_bh_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 32 (by simp) 17 10 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 11) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkCatalogRowNon5 (pis := [32, 33, 34, 35, 36, 37, 38]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md66_z_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 48 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hGTipHi⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF0 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 0 := by omega
      exact ⟨mkCatalogRowNon5 (pis := [48, 49]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md128_f0_bh_catalog_covers_enumD3F0_ok hK (by decide)
        (hM.resolve_right (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 54 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hGTipHi⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkCatalogRowNon5 (pis := [54]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md128_f0_z_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 50 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hGTipHi⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkCatalogRowNon5 (pis := [50, 51, 52]) (fun pi hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢
        rcases hp' with rfl | rfl | rfl <;> simp) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md128_f1_bh_catalog_covers_enumD3F1_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 53 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hGTipHi⟩)))
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkCatalogRowNon5 (pis := [53, 55, 56]) (fun _ h => h) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md128_f1_z_catalog_covers_enumD3F1_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 61 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_ear1 ⟨by omega, by omega, hGTipHi⟩
      have hM := DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.d3_ear1_hShell_mem_addOneEar (dMin := 4) (dMax := 9) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkCatalogRowNon5 (pis := [61, 62]) (fun pi hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢
        rcases hp' with rfl | rfl <;> simp) (by decide) DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md129_catalog_covers_enumD3F1Ear_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩

/-- Exact `CoveragePartition.KernelDispatch.refuteK3Tree` closure across all `10` `k3Tree`
cells (`md[13, 19, 25, 26, 28, 66, 70, 71, 128, 129]`, `20/20` sub-boxes):
- `VoronoiK2OnlineUbSound`: discharged **0-prem** from `Oracles.FastInstances.voronoiK2OnlineUbSound`.
- `PartitionTree` shard check: discharged **0-prem** from `PartitionTree.checked`.
- `PTree` catalog validity (`64/64`): discharged **0-prem** from `CyclicDP.ShardGuards.ptree_catalogValid_all_ok`.
- `GlobalOracle` (`17 + 3`) + `GlobalOracleShared` (`1 / 2` certs): from `hG.globalOracleAll_shard_native_ok`.
- `5/10` catalog alignment (`md[13, 19, 66, 128, 129]`): discharged **0-prem** from `PartitionTree.SkeletonExtract`.
- `5/10` catalog alignment (`md[25, 26, 28, 70, 71]`): discharged from `k3TreeHigherDCatalog_all5_of_corePeel hCorePeel`.
- `50/64` non-cand bundles: discharged **0-prem** from `ptree_no_cand_of_not_mem`.
- `55/64` non-k5 bundles: discharged **0-prem** from `ptree_no_k5_of_not_mem`.
- `PTFinalActiveWitness` vs `PartitionTreeActiveWitness`: **bypassed** cleanly by calling
  `CyclicDP.TreeWiring.partitionTree_cell_final_closed` directly. -/
theorem refuteK3Tree_of_corePeel
    (hG : K3TreeLeafGuards)
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (hActiveRest : K3TreeActiveLeafObligation hG)
    (hCand11 : K3TreeCand11Obligation)
    (hCandB17 : K3TreeCandB17Obligation)
    (hK5Nine : K3TreeK5NineObligation) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False := by
  intro D hT hNoCand spec _ box hInBox hEx
  have hMem := mem_actualKernelSubBoxes_of_cert hEx
  have ⟨haHi, he1Hi, he2Hi⟩ := k3Tree_subBox_params hMem
  obtain ⟨iCell, e, he, hMatch, hIdxLe, hReal⟩ := k3Tree_entry_match_for_subBox hMem
  obtain ⟨cat⟩ := k3TreeCatalog_all10_of_corePeel hCorePeel D hT hMem hInBox iCell e he hMatch hIdxLe hReal
  have hPtLt : cat.ptIdx < PartitionTree.ptreePayloads.size := hIdxLe cat.ptIdx cat.hPtMem
  have hPtLt64 : cat.ptIdx < 64 := hPtLt
  have hS := k3TreePTreeReal_sound (hReal cat.ptIdx cat.hPtMem) hPtLt rfl cat.hPtDec
  have hMetaOk : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.checkBundleSkelsMeta cat.b = true := by
    have h1 := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.ptree_catalogValid_all_ok cat.ptIdx hPtLt
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.checkPTreePayloadCatalogValid at h1
    rw [cat.hPtDec] at h1
    exact (DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.checkPTreeCatalogValid_sound h1).1
  have hBoxGMax : (box.gCore.hi ≤ (cat.b.dom.gMax : Int) ∧ box.gTip.hi ≤ (cat.b.dom.gMax : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ cat.b.dom.gMax) :=
    if h47 : cat.ptIdx = 47 then cat.hGMax47 h47 else Or.inl (hS.2.2.2.2.1 h47)
  have hK2 := DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
  have ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hK : shellCount D = cat.b.dom.K := by
    have hp := (domainPoint_mem_props hInBox).2.2.1; omega
  have hCov := cat.hCat
  have hExFind : ∃ (sid : Nat) (sk : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta)
      (sh : Nat) (mir : Bool),
      findPTreeSkelCatalogMatch cat.b (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, sk, sh, mir) := by
    unfold checkPTreeCatalogCoversHShell at hCov
    cases hf : findPTreeSkelCatalogMatch cat.b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) with
    | none => simp [hf] at hCov
    | some quad =>
      rcases quad with ⟨sid, sk, sh, mir⟩
      exact ⟨sid, sk, sh, mir, rfl⟩
  obtain ⟨sid, skCat, sh, mir, hFindSkel⟩ := hExFind
  refine partitionTree_cell_final_closed hK2 D hT hInBox haHi he1Hi he2Hi
    ptree_shard_native_ok hG.globalOracleAll_shard_native_ok
    cat.ptIdx hPtLt rfl cat.hPtDec hMetaOk hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hBoxGMax hS.2.2.2.2.2
    hFindSkel
    (fun obs hVal lid ob hlid hobMem hkind hwin => ?_)
    (fun obs hVal ob ws hobMem hkind hInWs hW => ?_)
    (fun obs hVal ob ws hobMem hkind hInWs hW => ?_)
  · rcases hActiveRest D hT hInBox haHi cat.ptIdx hPtLt64 cat.b cat.hPtDec hS.2.2.1 hFindSkel
        obs hVal lid ob hlid hobMem hkind hwin with
      ⟨j, hj7, cert, hDec, hN, hB, hComp⟩ |
      ⟨dp, pt, sb, piBun, nChk, mIn, mOut, _, hmIn, hChk, hPtM, hLf, hSkAl, hExL, hR⟩
    · have hp := domainPoint_mem_props hInBox
      have he1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarCount D = 0 := by
        have := hp.2.2.2.2.1.2; omega
      have hq0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.quadCapCount D = 0 := by
        have := hp.2.2.2.2.2.1.2; omega
      have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
      exact False.elim (physLeaf7_active_excluded hK2 D hT ha0 hClean
        hG.physPart00_size hG.physPart00_default7_all j hj7 hDec hN hB hComp)
    · have hKPos : 0 < cat.b.dom.K :=
        hK ▸ DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.shellCount_pos_of_residual D hT
      exact False.elim (schema3DP_active_leaf_excluded_of_memo hK2 hmIn hChk hPtM hVal
        hobMem hkind hwin hKPos hLf hSkAl hExL hR)
  · by_cases hC11 : cat.ptIdx ∈ ptreeCandB16Idxs
    · exact hCand11 D hT hNoCand hInBox haHi cat.ptIdx hPtLt64 hC11 cat.b cat.hPtDec hS.2.2.1 hFindSkel
        obs hVal ob ws hobMem hkind hInWs hW
    · by_cases hC17 : cat.ptIdx ∈ ptreeCandB17Idxs
      · exact False.elim (hCandB17 D hT hInBox haHi he1Hi he2Hi cat.ptIdx hPtLt64 hC17 cat.b cat.hPtDec
          hS.2.2.1 hFindSkel obs hVal ob ws hobMem hkind hInWs hW)
      · have hNotC : cat.ptIdx ∉ ptreeCandBundleIdxs := by
          intro hC
          have hP := cand14_partition_ok
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
            Bool.or_eq_true, decide_eq_true_eq] at hP
          rcases hP.1.2 cat.ptIdx hC with h11 | h17
          · exact hC11 h11
          · exact hC17 h17
        exact False.elim (ptree_no_cand_of_not_mem hPtLt64 hNotC cat.hPtDec hVal hobMem hkind)
  · by_cases hK5 : cat.ptIdx ∈ ptreeK5BundleIdxs
    · exact hK5Nine D hT hInBox haHi cat.ptIdx hPtLt64 hK5 cat.b cat.hPtDec hS.2.2.1 hFindSkel
        obs hVal ob ws hobMem hkind hInWs hW
    · exact False.elim (ptree_no_k5_of_not_mem hPtLt64 hK5 cat.hPtDec hVal hobMem hkind)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
