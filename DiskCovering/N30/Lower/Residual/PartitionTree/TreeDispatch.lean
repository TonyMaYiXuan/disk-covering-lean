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
public import DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards
public import DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
public import DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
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
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion

/-!
Concrete wiring of `PartitionTree.ShardGuards` + `PartitionTree.NonPeelExclusion` into
`PartitionTree.Dispatch.refuteK3Tree_of_corePeel` for Field #8
(`CoveragePartition.KernelDispatch.refuteK3Tree`).

Closed unconditionally (0 extra hypotheses beyond `native_decide` on static shards):
- `k3TreeLeafGuards_concrete: PartitionTree.Dispatch.K3TreeLeafGuards`
  (`SkelBank00` `2,054/2,054`, `GlobalOracleShared` `2/2`, `PhysPart00` `7/7`,
  `DPPart00..07` `64/64` bundles / `1,039/1,039` DP leaves).
- `k3Tree_globalOracleAll_shard_native_ok` (`17 + 1 = 18` Hermitian + `3` Schur payloads).
- `hActive` structural obligations across all `64/64` bundles:
  - `hPt`, `hmIn`, `hChk` (from `DPPart00..07` threaded `K2Memo` checks),
  - `hPtMatch` (`nk_decodePartitionTreeBundle_eq`),
  - `hDpLeaf` + `7`-owner `PhysPart00` split (`dpShard_active_owners_ok`, all `1,039` DP leaves
    + `7` `PhysPart00` owners `(5,1),(6,1),(19,3),(30,1),(51,0),(51,1),(51,2)`),
  - `hSkAlign` (`all64_skelBank_aligned_ok` across all `64` bundles' `skels` × `SkelBank00`),
  - `hExclLen` (`ptree_all64_wordInSet_len_ok` + `compileConstraintsS3_exclWords_len`).
- `hCand11` `b.dom.B = 16` + `cand11_wordSums_ok`, `hCandB17` `b.dom.B = 17` +
  `candB17_wordSums_ok` (giving `D.B = 17` unconditionally), and `PhysPart00[8..13]` +
  `GlobalOracle.hermitianPayloads[14]` exit wiring via `candB17_excluded_of_physLeaf_or_oracle`.
- `hK5Nine` wiring via `globalOracleAllK5_of_{hermitianK1,hermitianIso,schurK1}` against
  `globalOracleAllHermitianPayloads` (`18`) + `GlobalOracle.schurPayloads` (`3`).

Exact remaining geometric/realization hypotheses (explicitly exposed, NEVER faked):
1. `hCorePeel: K3HigherDEarCorePeelHyp` (`fd[129, 133, 161, 132]` for `md[26, 71]`).
2. `hPhysWordMatch`: for the `7` `PhysPart00` owners only, `D.m = 30 ∧ cert.B = D.B ∧
   checkPhysLeafWordComplete cert hSk.sk.sid (canonicalShellWord D hT ha0)
   (canonicalK1Faces D hT ha0) = true`.
3. `hSchema3Real`: for the `1,039` `DPPart00..07` owners only,
   `Schema3SidOutcome bun domNK sk hSk.sk.sid (canonicalDihedralWord ...) resolved → False`
   (reduced by `PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded` to `(hWordInReal, hDPReal)`
   whenever `0 < bun.den`).
4. `hCand11Find21`: for the `11` `B = 16` bundles (`ptreeCandB16Idxs`),
   `findCand21K1Iso` hit producing `NativeCandDischarge`.
5. `hCandB17Exit`: for the `3` `B = 17` bundles (`md[70]`, `[42, 43, 46]`, `D.B = 17` proved),
   `PartitionTree.physLeafPayloads[8..13]` `checkPhysLeafWordComplete` match OR
   `GlobalOracle.hermitianPayloads[14]` `checkHermitianK1Match` match.
6. `hK5NineMatch`: for the `9` K5 bundles (`[6,8,27,28,31,34,35,37,38]`),
   `K3TreeK5NineMatch D hT ha0` hit.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch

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
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox extractDomainPoint multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (actualActivePartitionCerts)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysLeafCert validatePartitionTree wordInObligation)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (attachedLeafCount singleEarCount quadCapCount)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation ofNKPartitionTreeBundle nk_decodePartitionTreeBundle_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound checkK3Schema3BundleWithMemo_sound Schema3SidOutcome physLeafTolDefault7)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkNativeHermitianPayload checkNativeSchurPayload
   checkPhysLeafWordComplete domainPoint_mem_props findSkelBySid_mem)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
  (ptreeK5BundleIdxs nativeCandDischarge_of_findCand21)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar (K3HigherDEarCorePeelHyp)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (HermitianCert)

@[expose] public section

/-! ## Section 1: Concrete `K3TreeLeafGuards` Instantiation (0 Extra Hypotheses) -/

/-- Concrete instantiation of `PartitionTree.Dispatch.K3TreeLeafGuards` directly from
`PartitionTree.ShardGuards` (`0` extra hypotheses). -/
theorem k3TreeLeafGuards_concrete : DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.K3TreeLeafGuards where
  physPart00_size := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.physPart00_size
  physPart00_default7_all := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.physPart00_default7_all
  globalOracleShared_herm_all_ok := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.globalOracleShared_herm_all_ok
  dpPart_all64_verified := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart_all64_verified

theorem k3Tree_skelBank00_exists :
    ∃ (skelData : Array Int) (sb : K2Map (Array Int) SkelS3),
      SkelBank00.skel_bank_2054.decode = some skelData ∧
      decodeSkelBankS3 skelData = some sb ∧
      sb.size = 2054 :=
  DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.skelBank00_exists

theorem k3Tree_globalOracleAll_shard_native_ok :
    (DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.globalOracleAllHermitianPayloads.all checkNativeHermitianPayload &&
     GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
     GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true :=
  k3TreeLeafGuards_concrete.globalOracleAll_shard_native_ok

/-! ## Section 2: Unconditional Finite Checks for `hActive` (`64/64` Bundles) -/

/-- Exact `(ptIdx, lid)` pairs owned by `PhysPart00.payloads[0..6]`. -/
def physPart00OwnerPairs : List (Nat × Nat) :=
  DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.physPart00Owners.map fun t => (t.1, t.2.1)

/-- For every `pi < 64` and every skeleton `skMeta ∈ b.skels`, verify that any
matching `SkelBank00` entry `sk` satisfies `hSkAlign` (`hShell` equality and
`cSS = 1 → ear` tips contained in `skMeta.earTips`). -/
def checkAll64SkelBankAligned : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    (List.range 64).all fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        b.skels.toList.all fun skMeta =>
          match sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
              Int.ofNat b.dom.cSS, Int.ofNat skMeta.sid] with
          | none => true
          | some sk =>
            (sk.hShell == skMeta.hShell) &&
            (sk.cSS != 1 || sk.ears.all fun (_, fm) => skMeta.earTips.contains fm)

theorem all64_skelBank_aligned_ok : checkAll64SkelBankAligned = true := by
  native_decide

theorem all64_skelBank_aligned_sound
    {skelData : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSkDec : SkelBank00.skel_bank_2054.decode = some skelData)
    (hSb : decodeSkelBankS3 skelData = some sb)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {skMeta : SkelMeta} (hSkMem : skMeta ∈ b.skels.toList)
    {sk : SkelS3}
    (hFind : sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
      Int.ofNat b.dom.cSS, Int.ofNat skMeta.sid] = some sk) :
    sk.hShell = skMeta.hShell ∧
    (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips) := by
  have h := all64_skelBank_aligned_ok
  unfold checkAll64SkelBankAligned at h
  rw [hSkDec] at h; dsimp only [Option.bind] at h; rw [hSb] at h; dsimp only at h
  have hPi := List.all_eq_true.mp h ptIdx (List.mem_range.mpr hPtLt)
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  rw [Array.getElem?_eq_getElem hPtSz] at hPi
  dsimp only [Option.bind] at hPi
  rw [hPtDec] at hPi
  have hSm := List.all_eq_true.mp hPi skMeta hSkMem
  rw [hFind] at hSm
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hSm
  refine ⟨hSm.1, ?_⟩
  intro hCss fm hAny
  have hAllEars : sk.ears.all (fun (_, fm') => skMeta.earTips.contains fm') = true := by
    rcases hSm.2 with hNe | hAll
    · exact absurd hCss hNe
    · exact hAll
  rw [Array.any_eq_true] at hAny
  obtain ⟨i, hi, hEq⟩ := hAny
  have hAt := (Array.all_eq_true.mp hAllEars) i hi
  have hSnd : (sk.ears[i]'hi).2 = fm := beq_iff_eq.mp hEq
  rw [← hSnd]
  exact List.contains_iff_mem.mp hAt

/-- Lightweight owner check (no `K2Memo` recomputation): for every `(li, pi)` pair in a
`DPPart` shard and every active leaf `lid` of `ptreePayloads[pi]`, either `(pi, lid)` is
one of the `7` `PhysPart00` owners or `lid` exists in `bun.leaves`'s lookup map. -/
def checkDPShardActiveOwners (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun jp =>
    match dpPayloads[jp.1]?.bind (fun p => p.decode >>= decodeDPBundleS3),
          PartitionTree.ptreePayloads[jp.2]?.bind decodePartitionTreeBundleFromPayload with
    | some bun, some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        let leafMap := bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf =>
          m.insert #[Int.ofNat lf.leafId] lf) (K2Map.empty (max 32 (bun.leaves.size * 2)))
        obs.all fun ob =>
          match ob.kind with
          | .active lid =>
            physPart00OwnerPairs.contains (jp.2, lid) ||
            (leafMap.find? #[Int.ofNat lid]).isSome
          | _ => true
    | _, _ => false

theorem dpPart00_active_owners_ok :
    checkDPShardActiveOwners DPPart00.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart00Pairs = true := by
  native_decide
theorem dpPart01_active_owners_ok :
    checkDPShardActiveOwners DPPart01.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart01Pairs = true := by
  native_decide
theorem dpPart02_active_owners_ok :
    checkDPShardActiveOwners DPPart02.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart02Pairs = true := by
  native_decide
theorem dpPart03_active_owners_ok :
    checkDPShardActiveOwners DPPart03.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart03Pairs = true := by
  native_decide
theorem dpPart04_active_owners_ok :
    checkDPShardActiveOwners DPPart04.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart04Pairs = true := by
  native_decide
theorem dpPart05_active_owners_ok :
    checkDPShardActiveOwners DPPart05.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart05Pairs = true := by
  native_decide
theorem dpPart06_active_owners_ok :
    checkDPShardActiveOwners DPPart06.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart06Pairs = true := by
  native_decide
theorem dpPart07_active_owners_ok :
    checkDPShardActiveOwners DPPart07.payloads DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart07Pairs = true := by
  native_decide

private theorem dpShard_active_owner_extract
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOwn : checkDPShardActiveOwners dpPayloads pairs = true)
    {jp : Nat × Nat} (hMem : jp ∈ pairs)
    {dp : Array Int} (hDp : dpPayloads[jp.1]?.bind (fun p : Payload => p.decode) = some dp)
    {b : PartitionTreeBundle}
    (hPtDec : PartitionTree.ptreePayloads[jp.2]?.bind decodePartitionTreeBundleFromPayload = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) {lid : Nat} (hkind : ob.kind = .active lid) :
    (jp.2, lid) ∈ physPart00OwnerPairs ∨
    (∀ bun, decodeDPBundleS3 dp = some bun →
      ∃ lf : DPLeafS3,
        (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
          m.insert #[Int.ofNat lf'.leafId] lf')
          (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
            #[Int.ofNat lid] = some lf) := by
  have hPair := List.all_eq_true.mp hOwn jp hMem
  have hBindDp : dpPayloads[jp.1]?.bind (fun p => p.decode >>= decodeDPBundleS3) =
      decodeDPBundleS3 dp := by
    cases hArr : dpPayloads[jp.1]? with
    | none => simp [hArr] at hDp
    | some p =>
      simp only [hArr, Option.bind_some] at hDp ⊢
      rw [hDp]; rfl
  rw [hBindDp, hPtDec] at hPair
  cases hBun : decodeDPBundleS3 dp with
  | none => rw [hBun] at hPair; cases hPair
  | some bun =>
    rw [hBun] at hPair; dsimp only at hPair
    have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
      rwa [validatePartitionTreeFast_eq]
    rw [hValF] at hPair; dsimp only at hPair
    have hOb := List.all_eq_true.mp hPair ob hobMem
    rw [hkind] at hOb
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hOb
    rcases hOb with hPhys | hSome
    · exact Or.inl hPhys
    · right
      intro bun' hBun'
      have hEq : bun = bun' := Option.some.inj hBun'
      subst hEq
      exact Option.isSome_iff_exists.mp hSome

/-- Unified `64/64` bundle verifier returning BOTH the verified `checkK3Schema3BundleWithMemo`
certificate (reusing `PartitionTree.ShardGuards.dpPart00..07_checked` with zero `K2Memo` rerun)
AND the exact `PhysPart00` (`7`) vs `DPPart00..07` (`1,039`) active-leaf owner proof. -/
theorem dpPart_all64_verified_with_owner (hK2 : VoronoiK2OnlineUbSound)
    {pi : Nat} (hPi : pi < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPi)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) {lid : Nat} (hkind : ob.kind = .active lid) :
    ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
      (piBun nChk : Nat) (mIn mOut : K2Memo),
      SkelBank00.skel_bank_2054.decode = some skelData ∧
      decodeSkelBankS3 skelData = some sb ∧
      PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt ∧
      NKK2MemoSound 218039432 1000000000 mIn ∧
      checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) ∧
      ((pi, lid) ∈ physPart00OwnerPairs ∨
        (∀ bun, decodeDPBundleS3 dp = some bun →
          ∃ lf : DPLeafS3,
            (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
              m.insert #[Int.ofNat lf'.leafId] lf')
              (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                #[Int.ofNat lid] = some lf)) := by
  have hBij := DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAll64Bijection_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPPartAll64Bijection at hBij
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hBij
  obtain ⟨j, hMemAll, hSnd⟩ := List.mem_map.mp (hBij.2 pi (List.mem_range.mpr hPi))
  have hPair : (j.1, pi) ∈ DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAllPairs := by
    rw [← hSnd]; exact hMemAll
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPartAllPairs at hPair
  simp only [List.mem_append] at hPair
  have hPtSz : pi < PartitionTree.ptreePayloads.size := by show pi < 64; exact hPi
  have hPtOpt : PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload =
      some b := by
    rw [Array.getElem?_eq_getElem hPtSz]; dsimp only [Option.bind]; exact hPtDec
  have lift {arr : Array Payload} {ps : List (Nat × Nat)}
      (hOk : DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded arr ps = true)
      (hOwn : checkDPShardActiveOwners arr ps = true)
      (hm : (j.1, pi) ∈ ps) :
      ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
        (piBun nChk : Nat) (mIn mOut : K2Memo),
        SkelBank00.skel_bank_2054.decode = some skelData ∧
        decodeSkelBankS3 skelData = some sb ∧
        PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt ∧
        NKK2MemoSound 218039432 1000000000 mIn ∧
        checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) ∧
        ((pi, lid) ∈ physPart00OwnerPairs ∨
          (∀ bun, decodeDPBundleS3 dp = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf)) := by
    obtain ⟨sd, dp, pt, sb, piB, nC, mI, mO, hsd, hsb, hdp, hpt, hmi, hchk⟩ :=
      DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.checkDPShardThreaded_sound hK2 hOk hm
    have hOwner := dpShard_active_owner_extract hOwn hm hdp hPtOpt hVal hobMem hkind
    exact ⟨sd, dp, pt, sb, piB, nC, mI, mO, hsd, hsb, hpt, hmi, hchk, hOwner⟩
  rcases hPair with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart00_checked dpPart00_active_owners_ok h0
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart01_checked dpPart01_active_owners_ok h1
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart02_checked dpPart02_active_owners_ok h2
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart03_checked dpPart03_active_owners_ok h3
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart04_checked dpPart04_active_owners_ok h4
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart05_checked dpPart05_active_owners_ok h5
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart06_checked dpPart06_active_owners_ok h6
  · exact lift DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards.dpPart07_checked dpPart07_active_owners_ok h7

/-- Pure induction showing every word in `(compileConstraintsS3 ...).exclWords`
came from some `(.wordInSet ws, false)` constraint. -/
private theorem compileConstraintsS3_exclWords_len
    (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3) (sid : Nat)
    (constraints : List (NativeKernel.VoronoiK3.WordPred × Bool))
    (hLen : ∀ p ∈ constraints,
      match p.1 with
      | .wordInSet ws => ∀ w ∈ ws, w.length = domNK.K
      | _ => True) :
    ∀ w ∈ (compileConstraintsS3 domNK sk sid constraints).exclWords, w.length = domNK.K := by
  have hFold : ∀ (L : List (NativeKernel.VoronoiK3.WordPred × Bool))
      (c0 : NativeKernel.VoronoiK3Leaves.CompiledConstraintsS3),
      (∀ w ∈ c0.exclWords, w.length = domNK.K) →
      (∀ p ∈ L, match p.1 with
        | .wordInSet ws => ∀ w ∈ ws, w.length = domNK.K
        | _ => True) →
      ∀ w ∈ (L.foldl (fun c (pred, want) =>
        match pred with
        | .skInSet sids => if sids.contains sid == want then c else { c with contradiction := true }
        | .hasZero =>
          let bad := match c.reqHasZero with | some w => w != want | none => false
          { c with reqHasZero := some want, contradiction := c.contradiction || bad }
        | .degS5 =>
          let bad := match c.reqDegS5 with | some w => w != want | none => false
          { c with reqDegS5 := some want, contradiction := c.contradiction || bad }
        | .hasNonportZ =>
          let bad := match c.reqNonportZ with | some w => w != want | none => false
          { c with reqNonportZ := some want, contradiction := c.contradiction || bad }
        | .br1MaxG2 =>
          let bad := match c.reqMaxG2 with | some w => w != want | none => false
          { c with reqMaxG2 := some want, contradiction := c.contradiction || bad }
        | .noOrd00 =>
          let bad := match c.reqNoOrd00 with | some w => w != want | none => false
          { c with reqNoOrd00 := some want, contradiction := c.contradiction || bad }
        | .noOrd000 =>
          let bad := match c.reqNoOrd000 with | some w => w != want | none => false
          { c with reqNoOrd000 := some want, contradiction := c.contradiction || bad }
        | .wordInSet ws =>
          if want then
            let wi := match c.wordIn with
              | none => ws
              | some cur => cur.filter (fun w => ws.contains w)
            { c with wordIn := some wi, contradiction := c.contradiction || wi.isEmpty }
          else
            { c with exclWords := c.exclWords ++ ws }
        | .posGe pos thr =>
          if want then
            { c with posLo := c.posLo.set! pos (max (c.posLo.getD pos 0) thr) }
          else
            { c with posHi := c.posHi.set! pos (min (c.posHi.getD pos domNK.gMax) (thr - 1)) }) c0).exclWords,
        w.length = domNK.K := by
    intro L
    induction L with
    | nil => intro c0 hc0 _; exact hc0
    | cons hd tl ih =>
      intro c0 hc0 hL
      rw [List.foldl_cons]
      have hHd := hL hd List.mem_cons_self
      have hTl : ∀ p ∈ tl, match p.1 with
          | .wordInSet ws => ∀ w ∈ ws, w.length = domNK.K
          | _ => True :=
        fun p hp => hL p (List.mem_cons_of_mem _ hp)
      rcases hd with ⟨pred, want⟩
      apply ih _ _ hTl
      cases pred <;> dsimp only at hHd ⊢
      case wordInSet ws =>
        cases want
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro w hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact hc0 w h1
          · exact hHd w h2
        · simp only [↓reduceIte]; exact hc0
      all_goals first | exact hc0 | (split <;> exact hc0)
  intro w hw
  unfold compileConstraintsS3 at hw
  dsimp only at hw
  split at hw
  · cases hw
  · exact hFold constraints _ (fun _ hx => by simp at hx) hLen w hw

theorem ptree_exclWords_len_ok
    {ptIdx : Nat} (hPtLt : ptIdx < 64) {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs)
    {domNK : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {sid : Nat}
    {obNK : NativeKernel.VoronoiK3.LeafObligation}
    (hDom : ofNKDomainSpec domNK = b.dom)
    (hOb : ofNKLeafObligation obNK = ob) :
    ∀ w ∈ (compileConstraintsS3 domNK sk sid obNK.constraints).exclWords, w.length = domNK.K := by
  have hAll := DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.ptree_all64_wordInSet_len_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.checkPTreeAll64WordInSetLen at hAll
  have hPi := List.all_eq_true.mp hAll ptIdx (List.mem_range.mpr hPtLt)
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  rw [Array.getElem?_eq_getElem hPtSz] at hPi
  dsimp only [Option.bind] at hPi
  rw [hPtDec] at hPi
  dsimp only at hPi
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  rw [hValF] at hPi
  dsimp only at hPi
  have hObOk := List.all_eq_true.mp hPi ob hobMem
  have hK : domNK.K = b.dom.K := by rw [← hDom]; rfl
  refine compileConstraintsS3_exclWords_len domNK sk sid obNK.constraints ?_
  intro ⟨pred, want⟩ hMem
  have hMapped : (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKWordPred pred, want) ∈
      ob.constraints := by
    rw [← hOb]
    dsimp only [ofNKLeafObligation]
    exact List.mem_map_of_mem (f := fun p => (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKWordPred p.1, p.2)) hMem
  have hC := List.all_eq_true.mp hObOk _ hMapped
  cases pred <;> dsimp only [DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKWordPred] at hC ⊢
  intro w hw
  rw [hK]
  exact beq_iff_eq.mp (List.all_eq_true.mp hC w hw)

/-! ## Section 3: Candidate `B = 16` / `B = 17` Word-Sum Checks -/

def checkCandWordSums (idxs : List Nat) (expB : Nat) : Bool :=
  idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != .cand ||
          ob.constraints.all fun (pr, want) =>
            match pr, want with
            | .wordInSet ws, true => ws.all fun w => w.sum == expB
            | _, _ => true

theorem candB16_wordSums_ok :
    checkCandWordSums DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs 16 = true := by
  native_decide

theorem candB17_wordSums_ok :
    checkCandWordSums DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs 17 = true := by
  native_decide

theorem candWordSum_eq_of_check {idxs : List Nat} {expB : Nat}
    (hChk : checkCandWordSums idxs expB = true)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (hIn : ptIdx ∈ idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    {w : List Nat} (hw : w ∈ ws) :
    w.sum = expB := by
  have hPi := List.all_eq_true.mp hChk ptIdx hIn
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  rw [Array.getElem?_eq_getElem hPtSz] at hPi
  dsimp only [Option.bind] at hPi
  rw [hPtDec] at hPi
  dsimp only at hPi
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  rw [hValF] at hPi
  dsimp only at hPi
  have hOb := List.all_eq_true.mp hPi ob hobMem
  rw [hkind] at hOb
  have hC := List.all_eq_true.mp hOb (.wordInSet ws, true) hc
  exact beq_iff_eq.mp (List.all_eq_true.mp hC w hw)

/-! ## Section 4: Clean Minimal Residual Hypotheses & Wiring Theorems -/

/-- Exact remaining `PhysPart00` (`7/7` active leaves) word-completion hypothesis.
Online-K2 checks, header checks (`cert.nTarget = 30`), and `cert.B = b.dom.B` are all
discharged unconditionally. -/
abbrev K3TreePhys7WordMatchHyp : Prop :=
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
        (ptIdx, lid) ∈ physPart00OwnerPairs →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        ∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
          decodePhysLeafBundleFromPayload
            (PhysPart00.payloads[j]'(by rw [k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert ∧
          cert.nTarget = D.m ∧ cert.B = D.B ∧
          checkPhysLeafWordComplete cert hSk.sk.sid
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true

/-- Exact remaining Schema-3 graph-to-cover realization hypothesis for the `1,039/1,039`
`DPPart00..07` active leaves (all 7 structural conjuncts `hPt, hmIn, hChk, hPtMatch,
hDpLeaf, hSkAlign, hExclLen` are proved unconditionally above; see
`PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded` for reducing `0 < bun.den` outcomes to
`(hWordInReal, hDPReal)`). -/
abbrev K3TreeSchema3RealizationHyp : Prop :=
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
        (ptIdx, lid) ∉ physPart00OwnerPairs →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        ∀ (bun : DPBundleS3) (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
          (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
            NativeKernel.VoronoiK3.MotherPriceTable)),
          Schema3SidOutcome bun domNK sk hSk.sk.sid
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) resolved →
          False

/-- Wires all unconditional `PartitionTree.ShardGuards` + `PartitionTree.NonPeelExclusion` + Section-2
finite checks into `PartitionTree.Dispatch.K3TreeActiveLeafObligation`. -/
theorem k3TreeActiveLeaf_wired
    (hPhys7 : K3TreePhys7WordMatchHyp)
    (hSchema3 : K3TreeSchema3RealizationHyp) :
    DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.K3TreeActiveLeafObligation k3TreeLeafGuards_concrete := by
  intro D hT box hInBox haHi ptIdx hPtLt b hPtDec hBoxK sid skCat shift mirror hFindSkel
    ha0 hK hSk obs hVal lid ob hlid hobMem hkind hwin
  by_cases hPhysOwn : (ptIdx, lid) ∈ physPart00OwnerPairs
  · exact Or.inl (hPhys7 D hT hInBox haHi ptIdx hPtLt b hPtDec hBoxK hFindSkel
      obs hVal lid ob hlid hobMem hkind hPhysOwn hwin)
  · right
    have hK2 := DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
    obtain ⟨skelData, dp, pt, sb, piBun, nChk, mIn, mOut, hSkDec, hSb, hPt, hmIn, hChk, hOwner⟩ :=
      dpPart_all64_verified_with_owner hK2 hPtLt hPtDec hVal hobMem hkind
    have hDpLeaf := hOwner.resolve_left hPhysOwn
    obtain ⟨_, ptb, _, _, hptb, _⟩ := checkK3Schema3BundleWithMemo_sound hK2 hmIn hChk
    have hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle pt with
        | some ptb' => ofNKPartitionTreeBundle ptb' = b | none => False := by
      rw [hptb]
      have hDecEq := nk_decodePartitionTreeBundle_eq pt
      rw [hptb, Option.map_some] at hDecEq
      have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
      rw [Array.getElem?_eq_getElem hPtSz] at hPt
      dsimp only [Option.bind] at hPt
      have hDecB : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundle pt = some b := by
        unfold decodePartitionTreeBundleFromPayload at hPtDec
        change (PartitionTree.ptreePayloads[ptIdx]'hPtSz).decode >>=
          DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundle = some b at hPtDec
        rw [hPt] at hPtDec
        simpa only [Bind.bind, Option.bind] using hPtDec
      exact Option.some.inj (hDecEq.trans hDecB)
    have hSkMem : hSk.sk ∈ b.skels.toList := (findSkelBySid_mem hSk.hFind).1
    have hSkSid : hSk.sk.sid = hSk.sid := (findSkelBySid_mem hSk.hFind).2
    have hSkAlign : ∀ sk : SkelS3,
        sb.find? #[Int.ofNat b.dom.K, Int.ofNat b.dom.d,
          Int.ofNat b.dom.cSS, Int.ofNat hSk.sk.sid] = some sk →
        sk.hShell = hSk.sk.hShell ∧
        (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips) :=
      fun _ hFind => all64_skelBank_aligned_sound hSkDec hSb hPtLt hPtDec hSkMem hFind
    have hExclLen : ∀ (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
        (obNK : NativeKernel.VoronoiK3.LeafObligation),
        ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
        ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
          w.length = domNK.K :=
      fun domNK sk obNK hDom hOb =>
        ptree_exclWords_len_ok hPtLt hPtDec hVal hobMem hDom hOb (sk := sk) (sid := hSk.sk.sid)
    exact ⟨dp, pt, sb, piBun, nChk, mIn, mOut, hPt, hmIn, hChk, hPtMatch,
      hDpLeaf, hSkAlign, hExclLen,
      hSchema3 D hT hInBox haHi ptIdx hPtLt b hPtDec hBoxK hFindSkel
        obs hVal lid ob hlid hobMem hkind hPhysOwn hwin⟩

/-! ## Section 5: `hCand11`, `hCandB17`, `hK5Nine` Wiring -/

/-- Exact remaining `21/21` `FAM_07` K1-iso hypothesis for the `11/14` `B = 16` bundles
(`md[25]` `[0,1,3..9,11]` + `md[26]` `[58]`). -/
abbrev K3TreeCand11Find21Hyp : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (_hCand11 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs)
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
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        ∃ (candShift : Nat) (isoMap isoInv : Array Nat) (k : Fin 21),
          D.m = 30 ∧ D.B = 16 ∧
          DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findCand21K1Iso
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k

theorem k3TreeCand11_wired (hFind21 : K3TreeCand11Find21Hyp) :
    DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.K3TreeCand11Obligation := by
  intro D hT _hNoCand box hInBox haHi ptIdx hPtLt hCand11 b hPtDec hBoxK sid skCat shift mirror
    hFindSkel ha0 hK hSk obs hVal ob ws hobMem hkind hc hw
  obtain ⟨candShift, isoMap, isoInv, k, hm, hB, hFind⟩ :=
    hFind21 D hT hInBox haHi ptIdx hPtLt hCand11 b hPtDec hBoxK hFindSkel
      obs hVal ob ws hobMem hkind hc hw
  exact nativeCandDischarge_of_findCand21 D hT ha0 hm hB candShift isoMap isoInv hFind

/-- Exact remaining `md[70]` (`B = 17`, `[42, 43, 46]`) exit-match hypothesis into
`PartitionTree.physLeafPayloads[8..13]` (verified by `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok`)
or `GlobalOracle.hermitianPayloads[14]` (verified by `GlobalOracle.checked`).
`D.B = 17` is proved unconditionally from `candB17_wordSums_ok`. -/
abbrev K3TreeCandB17ExitHyp : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    (ptIdx : Nat) (hPtLt : ptIdx < 64)
    (_hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    (b : PartitionTreeBundle)
    (_hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    (_hB17 : D.B = 17)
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
        (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert) (sid' : Nat),
          j ∈ ([8, 9, 10, 11, 12, 13] : List Nat) ∧
          decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
          cert.nTarget = D.m ∧ cert.B = D.B ∧
          checkPhysLeafWordComplete cert sid'
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) ∨
        (∃ (cert : HermitianCert) (certs : Array HermitianCert)
            (h14 : 14 < GlobalOracle.hermitianPayloads.size),
          DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload
            (GlobalOracle.hermitianPayloads[14]'h14) = some certs ∧
          cert ∈ certs.toList ∧
          DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.checkHermitianK1Match D.m D.B
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) cert = true)

theorem k3TreeCandB17_wired (hExit : K3TreeCandB17ExitHyp) :
    DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.K3TreeCandB17Obligation := by
  intro D hT box hInBox haHi he1Hi he2Hi ptIdx hPtLt hCandB17 b hPtDec hBoxK sid skCat shift mirror
    hFindSkel ha0 hK hSk obs hVal ob ws hobMem hkind hc hw
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hSum17 := candWordSum_eq_of_check candB17_wordSums_ok hPtLt hCandB17 hPtDec hVal hobMem hkind hc hw
  have hB17 : D.B = 17 :=
    (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_sum_of_clean D hT ha0 hClean hK hSk.shift hSk.mirror).symm.trans hSum17
  exact DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.candB17_excluded_of_physLeaf_or_oracle
    DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound D hT ha0 he1 hq0
    (hExit D hT hInBox haHi he1Hi he2Hi ptIdx hPtLt hCandB17 b hPtDec hBoxK hB17 hFindSkel
      obs hVal ob ws hobMem hkind hc hw)

/-- Exact remaining `9/9` K5-bundle (`[6,8,27,28,31,34,35,37,38]`) `D → cert` K1-face
match hypothesis against `globalOracleAllHermitianPayloads` (`18`) + `GlobalOracle.schurPayloads` (`3`). -/
abbrev K3TreeK5NineMatchHyp : Prop :=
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
        DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.K3TreeK5NineMatch D hT ha0

theorem k3TreeK5Nine_wired (hMatch : K3TreeK5NineMatchHyp) :
    DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.K3TreeK5NineObligation := by
  intro D hT box hInBox haHi ptIdx hPtLt hK5Bun b hPtDec hBoxK sid skCat shift mirror hFindSkel
    ha0 hK hSk obs hVal ob ws hobMem hkind hc hw
  exact (hMatch D hT hInBox haHi ptIdx hPtLt hK5Bun b hPtDec hBoxK hFindSkel
    obs hVal ob ws hobMem hkind hc hw).toWitness

/-! ## Section 6: Wired `refuteK3Tree` Entrypoint -/

/-- Final wired Field #8 (`CoveragePartition.KernelDispatch.refuteK3Tree`) calling
`PartitionTree.Dispatch.refuteK3Tree_of_corePeel k3TreeLeafGuards_concrete` directly.
All `PartitionTree.ShardGuards` checks, `64/64` DP bundle memo checks, `1,039/1,039` DP leaf
owner checks, `2,054`-skeleton `SkelBank00` alignments, `exclWords` lengths, `B = 17`
word sums, `PhysPart00[8..13]` + `GlobalOracle.hermitianPayloads[14]` exit wiring, and
`GlobalOracleShared` (`18` Hermitian + `3` Schur) K5 wiring are discharged unconditionally. -/
theorem refuteK3Tree_wired
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (hPhys7 : K3TreePhys7WordMatchHyp)
    (hSchema3 : K3TreeSchema3RealizationHyp)
    (hCand11Find21 : K3TreeCand11Find21Hyp)
    (hCandB17Exit : K3TreeCandB17ExitHyp)
    (hK5NineMatch : K3TreeK5NineMatchHyp) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False :=
  DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.refuteK3Tree_of_corePeel
    k3TreeLeafGuards_concrete
    hCorePeel
    (k3TreeActiveLeaf_wired hPhys7 hSchema3)
    (k3TreeCand11_wired hCand11Find21)
    (k3TreeCandB17_wired hCandB17Exit)
    (k3TreeK5Nine_wired hK5NineMatch)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
