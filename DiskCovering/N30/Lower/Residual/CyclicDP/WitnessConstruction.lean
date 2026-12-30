module

public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
import Mathlib.Tactic

@[expose] public section

/-!
Caller-side witness closure for the `CyclicDP` (`45` `k301` bundles) and
`PartitionTree` (`64` partition trees, `14` physical-price word leaves, `21`
candidate leaves, `20` `K5` Hermitian/Schur-RLT bundles) end-to-end bridges in
`CyclicDP.ExclusionBridge`, wired directly to `Bridges.NativeCyclicDP`,
`Bridges.NativeAuxGlobal`, `OuterShellDecomposition`, `CyclicDP.AutomatonSpec`, and
`ActivePartitionTable`:

1. **Dihedral Ring Algebra, `fu0`-Shift Alignment & Physical Word Extractors**:
   - Exact dihedral rotation composition `dpShift` aligning skeleton-indexed
     `Skel301` coordinates with `buildItem301RawGraph`'s `fu0`-rotated step ring.
   - Exact physical ring words, lengths, sums, ear-tip positivity, and zero-fan
     `noOrd00` immunity for all three `k301` regimes: ordinary clean (`.cleanOrd`),
     single-`C6` cap compression (`.singleCap`, `compressCapWord`), and excised
     single-ear (`excisedEarWord`, `excisedCutPos`, including automatic `B = 16`
     ear isolation via `b16_singleEar_oooBoundaryEdges_eq`).
   - Direct `CoveragePartition.DomainBox` extraction lemmas (`maxFanDegree`,
     `maxCoreFanDegree`, `maxTipFanDegree`, `zeroFanCount`, `attachedLeafCount`).
2. **Automatic `WordMatchesDPFilter` Closure & `g_bounds` Box Dispatch**:
   - Discharges `WordMatchesDPFilter (mkItem301Filter cert sk) word capOpt` for
     all three `k301` modes directly from raw `D`, `K301BundleValid cert`, and
     domain bounds, plus automatic dispatch across all `4` coordinate `g_bounds`
     split groups (`ActivePartitionTable.d3GBoundsGroups`).
3. **Exact `d3EdgeTag` Antisymmetry, Raw `k301` Payload Exposure & Role-Ledger
   Gauge-Shifted Telescoping**:
   - Proves exact edge-flux antisymmetry `BndTable301.eLxLe_antisymm` across all
     interior face-type pairs.
   - Lifts `Bridges.NativeCyclicDP.checkNativePayload payload = true` +
     `VoronoiK2OnlineUbSound` directly to `K301ItemRawWitness`, exposing the
     exact `(tb, buildItem301RawGraph cert sk tb, faceBounds, bndBounds, rawCert)`
     alongside online `K2FaceCert`/`K2BoundaryCert` bounds.
   - Constructs `GlobalDualWeights D` from `tb: BndTable301` and discharges
     `CyclicDPTableTelescoping` for full-complex (`.cleanOrd`, `.singleCap`)
     and excised-ear (`.excisedEar`, `psiMode ∈ {0, 3}`) role ledgers, plus
     arbitrary raw-edge cycle exclusion (`native_cyclicDP_rawCycle_closed`).
4. **Master Native `CyclicDP` Entry Points**:
   - `native_cyclicDP_cell_closed`, `native_cyclicDP_shard_cell_closed`,
     `native_cyclicDP_clean_cell_closed_b15`, and `native_cyclicDP_gBounds_group_closed`,
     all universally parameterized over `CompactStream.Payload` and
     `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`.
5. **Computable `PartitionTree` Compatibility, Skeleton Enumeration & Native
   `Active`/`PhysLeaf`/`Cand`/`K5` Dischargers**:
   - Computable `checkDPFilterCompat` (`DPFilterCompatibleWithObligation`),
     `checkPhysLeafWordComplete` (`PhysLeafWordComplete`), `findSkelBySid`, and
     `ActivePartitionTable.skeletonPartitionTable` 13-cell range dispatch.
   - Native `CompactStream.Payload`-parameterized dischargers
     `NativePTActiveDischarge`, `NativeCandDischarge`, and `NativeK5Discharge`
     (auto-wired to `Bridges.NativeAuxGlobal.{nkIvOps, nkIvOps_sound}` and the exact
     `PartitionTree` and `GlobalOracle` shard predicates).
6. **Master Native `PartitionTree` Entry Points**:
   - `native_partitionTree_cell_closed`, `native_partitionTree_cell_closed_b15`,
     `native_partitionTree_shard_cell_closed`, and
     `native_partitionTree_skelPartition_closed`.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Energy.Schur
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid directedEdges)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites oooBoundaryEdges fanDegree maxFanDegree zeroFanCount
   zeroFanSites attachedLeafCount singleEarCount quadCapCount
   singlePocketSites singlePocketCount doublePocketCount
   isRawOOOEars isSingleEar boundaryPrev boundaryNext_prev boundaryShift
   boundaryShift_zero seven_le_boundary boundaryEdgeFace
   fanDegree_le_maxFanDegree)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerPrev ownerStep GlobalDualWeights dualFaceWeight dualBoundaryWeight)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMode RegimeKind DomainSpec SkelMeta PartitionTree LeafObligation
   WordPred DPFilterSpec DPTransEdge TableTermSpec FixedSkeletonDPCert
   checkDPSchemaMode checkFixedSkeletonDP validatePartitionTree
   wordInObligation tightenPosBounds regimeMinG PhysLeafCert)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (interiorNeighborCount extractedShellWord extractedHShell
   extractedShellWord_length extractedShellWord_getD extractedHShell_getD
   extractedShellWord_sum_eq_B_of_clean extractedShellWord_sum_add_ooo_eq_B
   dualCutBoundaryWeight excisedPsiCoeff oracleBoundVal
   allTableFaceIdxs allTableBndIdxs allTablePiAngleNum)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   shellRing shellRing_shell shellRing_inj shellRing_surj
   dihedralShellIdx dihedralShellRing dihedralShellRing_shell
   dihedralShellRing_inj dihedralShellRing_surj
   earTip_fanDegree_ge_one b15_oooBoundaryEdges_empty
   b16_singleEar_oooBoundaryEdges_eq checkFacesEdgesInCandidateLeafIso)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301LocalAt k301ValidState k301ValidStep
   k301ValidCapStep k301PosAllowed WordMatchesDPFilter
   buildE1StepTrace buildK301CycleSteps buildK301CycleSteps_length
   K301TransitionComplete K301CycleWitness
   DPFilterCompatibleWithObligation checkPhysTriEdgeIncidence
   checkPhysTriMatchesK1Faces PhysLeafWordComplete CandWordSetComplete
   dp_trace_accepts_of_filter stepEarCarryG)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload
   checkPartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   checkPhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (FaceKey BndKeyInt OnlineK2Oracle K2Memo K2MemoSound k2Memo_empty_sound
   faceSpecOfKey bndSpecOfIntKey sortFace3 mkUnshiftedFaceSpec mkUnshiftedBndSpec
   V301 E301 cmpIntList coarsenV301 d3EdgeTag
   Skel301 SkelMeta301 mkSkelMeta301 BndTable301 TermBuilder301
   K301FullMother K301FullItem K301FullCert decodeK301FullCert
   skel301WellFormed buildItem301RawGraph rawEdgeToDPTransEdge
   mkItem301DPCert mkItem301RawCert mkItem301RawCert_check
   mkItem301RawCert_online_complete buildAndCheckItem301
   checkK301FullLoop1 checkK301FullLoop2 checkK301FullLoop3
   checkK301FullWithMemo checkK301FullFromArray checkK301FullFromPayload
   checkFixedSkeletonDPBucketed checkFixedSkeletonDPBucketed_sound
   evalFaceList_sound evalBndList_sound
   mkItem301Filter selectRawTermSpec K301ItemCertData K301ItemValid
   K301BundleValid K301OnlineTransitionComplete
   stepBndEdgeCount stepBndEdgeCounts_sum_eq_word_sum RawEdge301
   buildE1StepTrace_psiSeqReachable)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (IvOps decodeHermitianPayload checkHermitianPayload
   decodeSchurPayload checkSchurPayload)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert FaceVertexAlignment BoundaryWeightAlignment)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralRing
   canonicalShellWord canonicalDihedralWord canonicalDihedralHShell
   canonicalDihedralWord_cast canonicalCentralTriFaces canonicalK1Faces
   checkSkelsSidUnique checkSkelEarTips checkBundleSkelsMeta
   physTriFaceSpec physTriBndSpec PhysLeafK2Valid
   dualFaceWeight_le_of_shiftedFaceKey dualBoundaryWeight_le_of_shiftedBndKey
   dualCutBoundaryWeight_le_of_shiftedBndKey
   k301_fullComplex_telescoping_of_gaugeShifted
   k301_excisedEar_telescoping_of_gaugeShifted
   CyclicDPTableTelescoping fixed_skeleton_excluded_of_cycleWitness
   CyclicDPCellMode cyclicDP_cell_payload_excluded_of_cover
   K5PayloadLeafDischarge CandLeafPayloadDischarge
   PartitionTreeActivePayloadDischarge
   partitionTree_cell_payload_excluded_of_cover_checkedMeta)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound toOnlineK2Oracle checkNativePayload
   checkNativePayload_eq extract_cyclicDP_shard_payload
   native_checkK301FullFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (nkIvOps nkIvOps_sound nk_checkPartitionTreePayload_eq
   nk_checkPhysLeafPayload_eq nk_hermitian_payload_sound
   nk_schur_payload_sound extract_partitionTree_ptree
   extract_partitionTree_physLeaf extract_globalOracle_hermitian
   extract_globalOracle_schur)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox DomainPoint IntInterval RegimeSet FanRegime
   maxCoreFanDegree maxTipFanDegree extractFanRegime extractDomainPoint
   GBoundConstraint d3ParentGBox checkD3GBoundsCover checkD3GBoundsCover_sound
   satisfiesGBound coordMem)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D3CyclicBundleSpec d3CyclicBundleTable D3GBoundsGroup d3GBoundsGroups
   d3GBounds_all4_groups_ok SkeletonPartitionSpec skeletonPartitionTable
   skeletonPartitions_all13_exact_ok checkExactNatRangePartition_sound)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)

open scoped BigOperators

/-! ## Section 1: Dihedral Ring Algebra, `fu0`-Shift Alignment & Physical Word Extractors -/

/-- Exact dihedral shift aligning `buildItem301RawGraph`'s `fu0`-rotated step index
`pCur = (fu0 + t) % K` with skeleton index `i` under `(skShift, mirror)`. -/
def dpShift (K fu0 skShift : Nat) (mirror : Bool) : Nat :=
  if mirror then (skShift % K + K - fu0 % K) % K else (skShift + fu0) % K

theorem dihedralShellIdx_dpShift {K : Nat} (hKPos : 0 < K)
    (fu0 skShift : Nat) (mirror : Bool) (t : Fin K) :
    dihedralShellIdx hKPos (dpShift K fu0 skShift mirror) mirror t =
      dihedralShellIdx hKPos skShift mirror ⟨(fu0 + t.val) % K, Nat.mod_lt _ hKPos⟩ := by
  apply Fin.ext
  cases mirror
  · simp only [dihedralShellIdx, dpShift, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · simp only [dihedralShellIdx, dpShift, ↓reduceIte]
    have hltF : fu0 % K < K := Nat.mod_lt _ hKPos
    have hltS : skShift % K < K := Nat.mod_lt _ hKPos
    have hltT : t.val < K := t.isLt
    have h1 : (skShift % K + K - fu0 % K) % K % K = (skShift % K + K - fu0 % K) % K :=
      Nat.mod_mod _ _
    rw [h1]
    have hA : ((skShift % K + K - fu0 % K) % K + K - t.val) % K =
        (skShift % K + 2 * K - fu0 % K - t.val) % K := by
      by_cases hge : fu0 % K ≤ skShift % K
      · have hmod : (skShift % K + K - fu0 % K) % K = skShift % K - fu0 % K := by
          rw [show skShift % K + K - fu0 % K = (skShift % K - fu0 % K) + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        rw [show skShift % K + 2 * K - fu0 % K - t.val =
            (skShift % K - fu0 % K + K - t.val) + K by omega, Nat.add_mod_right]
      · have hmod : (skShift % K + K - fu0 % K) % K = skShift % K + K - fu0 % K :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        congr 1; omega
    have hB : (skShift % K + K - (fu0 + t.val) % K) % K =
        (skShift % K + 2 * K - fu0 % K - t.val) % K := by
      have hft : (fu0 + t.val) % K = (fu0 % K + t.val) % K := (Nat.mod_add_mod _ _ _).symm
      rw [hft]
      by_cases hlt : fu0 % K + t.val < K
      · rw [Nat.mod_eq_of_lt hlt]
        rw [show skShift % K + 2 * K - fu0 % K - t.val =
            (skShift % K + K - (fu0 % K + t.val)) + K by omega, Nat.add_mod_right]
      · have hsub : (fu0 % K + t.val) % K = fu0 % K + t.val - K := by
          rw [← Nat.mod_eq_of_lt (show fu0 % K + t.val - K < K by omega),
              ← Nat.add_mod_right (fu0 % K + t.val - K) K,
              show fu0 % K + t.val - K + K = fu0 % K + t.val by omega]
        rw [hsub]
        congr 1; omega
    exact hA.trans hB.symm

theorem canonicalDihedralRing_dpShift
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (fu0 skShift : Nat) (mirror : Bool) (t : Fin K) :
    canonicalDihedralRing D hT ha0 hK (dpShift K fu0 skShift mirror) mirror t =
      canonicalDihedralRing D hT ha0 hK skShift mirror
        ⟨(fu0 + t.val) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ := by
  unfold canonicalDihedralRing dihedralShellRing
  rw [dihedralShellIdx_dpShift]

theorem canonicalDihedralRing_shell
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) (t : Fin K) :
    canonicalDihedralRing D hT ha0 hK shift mirror t ∈ ShellSites D :=
  dihedralShellRing_shell D (hK ▸ shellCount_pos_of_residual D hT) _
    (fun u => shellRing_shell _ (u.cast hK.symm)) shift mirror t

theorem canonicalDihedralRing_inj
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) :
    Function.Injective (canonicalDihedralRing D hT ha0 hK shift mirror) :=
  dihedralShellRing_inj D (hK ▸ shellCount_pos_of_residual D hT) _
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (shellRing_inj _ h))) shift mirror

theorem canonicalDihedralRing_surj
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) :
    Finset.univ.image (canonicalDihedralRing D hT ha0 hK shift mirror) = ShellSites D := by
  apply dihedralShellRing_surj D (hK ▸ shellCount_pos_of_residual D hT)
  rw [← shellRing_surj (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))]
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.cast hK.symm, ht⟩, fun ⟨u, hu⟩ => ⟨u.cast hK, by simpa using hu⟩⟩

theorem canonicalDihedralWord_length
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).length = K :=
  extractedShellWord_length D _

theorem canonicalDihedralWord_getD
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {t : Nat} (ht : t < K) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 =
      fanDegree D (canonicalDihedralRing D hT ha0 hK shift mirror ⟨t, ht⟩) :=
  extractedShellWord_getD D _ ht 0

theorem canonicalDihedralWord_dpShift_getD
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (fu0 skShift : Nat) (mirror : Bool)
    {t : Nat} (ht : t < K) :
    (canonicalDihedralWord D hT ha0 hK (dpShift K fu0 skShift mirror) mirror).getD t 0 =
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD ((fu0 + t) % K) 0 := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hmod : (fu0 + t) % K < K := Nat.mod_lt _ hKPos
  rw [canonicalDihedralWord_getD D hT ha0 hK _ _ ht,
      canonicalDihedralWord_getD D hT ha0 hK _ _ hmod,
      canonicalDihedralRing_dpShift]

theorem canonicalDihedralHShell_getD
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {t : Nat} (ht : t < K) :
    (canonicalDihedralHShell D hT ha0 hK shift mirror).getD t 0 =
      interiorNeighborCount D (canonicalDihedralRing D hT ha0 hK shift mirror ⟨t, ht⟩) :=
  extractedHShell_getD D _ ht 0

theorem canonicalDihedralWord_sum_of_clean
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).sum = D.B :=
  extractedShellWord_sum_eq_B_of_clean D _
    (canonicalDihedralRing_inj D hT ha0 hK shift mirror)
    (canonicalDihedralRing_surj D hT ha0 hK shift mirror) hClean

theorem canonicalDihedralWord_le_maxFanDegree
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {t : Nat} (ht : t < K) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 ≤ maxFanDegree D := by
  rw [canonicalDihedralWord_getD D hT ha0 hK shift mirror ht]
  exact fanDegree_le_maxFanDegree D (canonicalDihedralRing_shell D hT ha0 hK shift mirror ⟨t, ht⟩)

/-- Every shell position with `interiorNeighborCount = 2` (an `SSS` ear tip) on a
clean boundary unconditionally has fan degree `≥ 1`. -/
theorem canonicalDihedralWord_earTip_ge_one
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {t : Nat} (ht : t < K)
    (hDeg2 : (canonicalDihedralHShell D hT ha0 hK shift mirror).getD t 0 = 2) :
    1 ≤ (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 := by
  rw [canonicalDihedralWord_getD D hT ha0 hK shift mirror ht]
  rw [canonicalDihedralHShell_getD D hT ha0 hK shift mirror ht] at hDeg2
  let hCore := canonicalCoreCover D hT ha0
  let P := extractCentralPatchData D hT hCore
  let iP : Fin P.size :=
    ((dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) shift mirror ⟨t, ht⟩).cast hK.symm).cast
      (centralPatch_size_eq_shellCount P).symm
  exact earTip_fanDegree_ge_one D hT hCore P hClean iP hDeg2

/-- Whenever `zeroFanCount D ≤ 1`, no two cyclic-adjacent positions of
`canonicalDihedralWord` can both have fan degree `0` (discharging `noOrd00`). -/
theorem canonicalDihedralWord_no_adj_zero_of_zeroFan_le_one
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    (hz1 : zeroFanCount D ≤ 1) :
    ¬ ∃ i < K,
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD i 0 = 0 ∧
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD ((i + 1) % K) 0 = 0 := by
  have hK7 : 7 ≤ K := hK ▸ DiskCovering.N30.Lower.Geometry.GraphTopology.shell_ge_seven D hT.1
  rintro ⟨i, hi, h0, h1⟩
  have hmod : (i + 1) % K < K := Nat.mod_lt _ (by omega)
  rw [canonicalDihedralWord_getD D hT ha0 hK shift mirror hi] at h0
  rw [canonicalDihedralWord_getD D hT ha0 hK shift mirror hmod] at h1
  let r := canonicalDihedralRing D hT ha0 hK shift mirror
  have hneIdx : (⟨i, hi⟩ : Fin K) ≠ ⟨(i + 1) % K, hmod⟩ := by
    intro heq
    have hv : i = (i + 1) % K := congrArg Fin.val heq
    by_cases hlt : i + 1 < K
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i + 1 = K := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hneSite : r ⟨i, hi⟩ ≠ r ⟨(i + 1) % K, hmod⟩ :=
    fun h => hneIdx (canonicalDihedralRing_inj D hT ha0 hK shift mirror h)
  have hm0 : r ⟨i, hi⟩ ∈ zeroFanSites D := by
    classical
    exact Finset.mem_filter.mpr ⟨canonicalDihedralRing_shell D hT ha0 hK shift mirror ⟨i, hi⟩, h0⟩
  have hm1 : r ⟨(i + 1) % K, hmod⟩ ∈ zeroFanSites D := by
    classical
    exact Finset.mem_filter.mpr ⟨canonicalDihedralRing_shell D hT ha0 hK shift mirror ⟨(i + 1) % K, hmod⟩, h1⟩
  have hsub : ({r ⟨i, hi⟩, r ⟨(i + 1) % K, hmod⟩} : Finset (Fin D.m)) ⊆ zeroFanSites D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hneSite] at hcard
  change (zeroFanSites D).card ≤ 1 at hz1
  omega

/-! ### Single-`C6` Cap Compressed Word (`c2 = 1`) -/

/-- Compressed `K`-length shell word obtained by excising the two consecutive
`C6`-cap tip positions `(capIdx + 1, capIdx + 2)` from a `(K + 2)`-length word. -/
def compressCapWord (K capIdx : Nat) (fullWord : List Nat) : List Nat :=
  (List.range K).map fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0

theorem compressCapWord_length (K capIdx : Nat) (fullWord : List Nat) :
    (compressCapWord K capIdx fullWord).length = K := by
  simp [compressCapWord]

theorem compressCapWord_getD {K capIdx : Nat} (fullWord : List Nat) {t : Nat} (ht : t < K) :
    (compressCapWord K capIdx fullWord).getD t 0 =
      fullWord.getD (if t ≤ capIdx then t else t + 2) 0 := by
  simp [compressCapWord, List.getD, ht]

private theorem list_sum_range_map_getD (L : List Nat) :
    ((List.range L.length).map fun i => L.getD i 0).sum = L.sum := by
  have h : (List.range L.length).map (fun i => L.getD i 0) = L := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [List.getD, hi2]
  rw [h]

theorem compressCapWord_sum_add_tips {K capIdx : Nat} {fullWord : List Nat}
    (hLen : fullWord.length = K + 2) (hCap : capIdx < K) :
    (compressCapWord K capIdx fullWord).sum +
      (fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0) = fullWord.sum := by
  have hKsplit : K = (capIdx + 1) + (K - (capIdx + 1)) := by omega
  have hRangeK : List.range K =
      List.range (capIdx + 1) ++
        (List.range (K - (capIdx + 1))).map (fun j => (capIdx + 1) + j) := by
    conv_lhs => rw [hKsplit, List.range_add]
  have hLeft : (List.range (capIdx + 1)).map
      (fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0) =
      (List.range (capIdx + 1)).map (fun t => fullWord.getD t 0) := by
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    simp [show t ≤ capIdx by omega]
  have hRight : ((List.range (K - (capIdx + 1))).map (fun j => (capIdx + 1) + j)).map
      (fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0) =
      (List.range (K - (capIdx + 1))).map (fun j => fullWord.getD ((capIdx + 3) + j) 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_apply]
    have hnot : ¬ (capIdx + 1 + j ≤ capIdx) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1; omega
  have hFullSplit : fullWord.length = (capIdx + 1) + (2 + (K - (capIdx + 1))) := by omega
  have hRangeFull : List.range fullWord.length =
      List.range (capIdx + 1) ++
      ([capIdx + 1, capIdx + 2] ++
        (List.range (K - (capIdx + 1))).map (fun j => (capIdx + 3) + j)) := by
    rw [hFullSplit, List.range_add]
    congr 1
    rw [List.range_add]
    have h2 : List.range 2 = [0, 1] := rfl
    rw [h2]
    simp only [List.map_cons, List.map_map, List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) ?_)
    apply List.map_congr_left
    intro j _; dsimp only [Function.comp_apply]; omega
  rw [← list_sum_range_map_getD fullWord, hRangeFull]
  unfold compressCapWord
  rw [hRangeK, List.map_append, hLeft, hRight, List.sum_append]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, List.map_map]
  have hTail :
      ((List.range (K - (capIdx + 1))).map
        ((fun t => fullWord.getD t 0) ∘ (fun j => capIdx + 3 + j))) =
      ((List.range (K - (capIdx + 1))).map fun j => fullWord.getD (capIdx + 3 + j) 0) := rfl
  rw [hTail]
  omega

theorem canonicalCapWord_sum_pos
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {KFull : Nat} (hKFull : shellCount D = KFull) (shift : Nat) (mirror : Bool) :
    0 < (canonicalDihedralWord D hT ha0 hKFull shift mirror).sum := by
  rw [canonicalDihedralWord_sum_of_clean D hT ha0 hClean hKFull shift mirror]
  have h7 := seven_le_boundary D
  omega

/-! ### Excised Single-Ear Word & Cut-Position (`e1 = 1`) -/

/-- Shell fan word after excising a single raw `OOO` ear whose cut chord
attaches to shell position `tCut` (`+1` added to `tCut`). -/
def excisedEarWord (rawWord : List Nat) (tCut : Nat) : List Nat :=
  (List.range rawWord.length).map fun t => rawWord.getD t 0 + if t == tCut then 1 else 0

theorem excisedEarWord_length (rawWord : List Nat) (tCut : Nat) :
    (excisedEarWord rawWord tCut).length = rawWord.length := by
  simp [excisedEarWord]

theorem excisedEarWord_getD {rawWord : List Nat} {tCut t : Nat} (ht : t < rawWord.length) :
    (excisedEarWord rawWord tCut).getD t 0 =
      rawWord.getD t 0 + if t == tCut then 1 else 0 := by
  simp [excisedEarWord, List.getD, ht]

theorem excisedEarWord_sum {rawWord : List Nat} {tCut : Nat} (ht : tCut < rawWord.length) :
    (excisedEarWord rawWord tCut).sum = rawWord.sum + 1 := by
  unfold excisedEarWord
  have hsplit : ∀ (n : Nat) (f g : Nat → Nat),
      ((List.range n).map fun i => f i + g i).sum =
      ((List.range n).map f).sum + ((List.range n).map g).sum := by
    intro n f g
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      omega
  rw [hsplit, list_sum_range_map_getD]
  congr 1
  have hdelta : ∀ (n : Nat),
      ((List.range n).map fun t => if t == tCut then 1 else 0).sum =
        if tCut < n then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih]
      by_cases hlt : tCut < m
      · have hne : (m == tCut) = false := beq_false_of_ne (by omega)
        simp [hlt, show tCut < m + 1 by omega, hne]
      · by_cases heq : m = tCut
        · subst heq; simp
        · have hne : (m == tCut) = false := beq_false_of_ne heq
          simp [hlt, show ¬ tCut < m + 1 by omega, hne]
  rw [hdelta, ite_eq_left ht]

/-- On an `e1 = 1` single-ear cover (`oooBoundaryEdges D = {prev kEar, kEar}`),
`excisedEarWord` sums identically to `B0 = D.B - 1`. -/
theorem excisedEarWord_sum_eq_B0
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {kEar : Fin D.B}
    (hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar})
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {tCut : Nat} (htCut : tCut < K) :
    (excisedEarWord (canonicalDihedralWord D hT ha0 hK shift mirror) tCut).sum = D.B - 1 := by
  have hLen : (canonicalDihedralWord D hT ha0 hK shift mirror).length = K :=
    canonicalDihedralWord_length D hT ha0 hK shift mirror
  rw [excisedEarWord_sum (by omega)]
  have hsum := extractedShellWord_sum_add_ooo_eq_B D
    (canonicalDihedralRing D hT ha0 hK shift mirror)
    (canonicalDihedralRing_inj D hT ha0 hK shift mirror)
    (canonicalDihedralRing_surj D hT ha0 hK shift mirror)
  have h7 := seven_le_boundary D
  have hne : boundaryPrev D kEar ≠ kEar := by
    intro h
    have h1 : D.boundary.next kEar = kEar := by
      conv_lhs => rw [← h]; exact boundaryNext_prev D kEar
    have hsh : boundaryShift D kEar 1 = boundaryShift D kEar 0 := by
      rw [boundaryShift_zero]; exact h1
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff
      D kEar (by omega) (by omega)).mp hsh
    omega
  rw [hOOO, Finset.card_pair hne] at hsum
  change (canonicalDihedralWord D hT ha0 hK shift mirror).sum + 2 = D.B at hsum
  omega

/-- Automatic `B = 16, e1 = 1` specialization via `b16_singleEar_oooBoundaryEdges_eq`. -/
theorem b16_singleEar_excisedWord_sum
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB16 : D.B = 16) (he1 : singleEarCount D = 1)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {tCut : Nat} (htCut : tCut < K) :
    (excisedEarWord (canonicalDihedralWord D hT ha0 hK shift mirror) tCut).sum = 15 := by
  obtain ⟨kEar, _, hOOO⟩ := b16_singleEar_oooBoundaryEdges_eq D hT hB16 he1
  have h := excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK shift mirror htCut
  omega

/-- Deterministic cut-chord position `< word.sum` given cut shell index `tCut`
and local fan offset `rCut < word[tCut]`. -/
def excisedCutPos (word : List Nat) (tCut rCut : Nat) : Nat :=
  (word.take tCut).sum + rCut

theorem excisedCutPos_lt_sum {word : List Nat} {tCut rCut : Nat}
    (ht : tCut < word.length) (hr : rCut < word.getD tCut 0) :
    excisedCutPos word tCut rCut < word.sum := by
  unfold excisedCutPos
  have hdrop : word.drop tCut = word[tCut]'ht :: word.drop (tCut + 1) :=
    List.drop_eq_getElem_cons ht
  have hcat : word = word.take tCut ++ word.drop tCut := (List.take_append_drop tCut word).symm
  have hsum : word.sum = (word.take tCut).sum + word[tCut]'ht + (word.drop (tCut + 1)).sum := by
    conv_lhs => rw [hcat, hdrop]
    rw [List.sum_append, List.sum_cons, ← Nat.add_assoc]
  have hget : word.getD tCut 0 = word[tCut]'ht := by
    simp [List.getD, ht]
  omega

/-! ### `CoveragePartition.DomainBox` Extraction Helpers -/

theorem maxFanDegree_le_max_core_tip {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    maxFanDegree D ≤ max (maxCoreFanDegree D) (maxTipFanDegree D) := by
  classical
  unfold maxFanDegree maxCoreFanDegree maxTipFanDegree
  apply Finset.sup_le
  intro s hs
  by_cases htip : s ∈ singlePocketSites D
  · exact le_trans (Finset.le_sup (f := fanDegree D) htip) (le_max_right _ _)
  · exact le_trans (Finset.le_sup (f := fanDegree D) (Finset.mem_sdiff.mpr ⟨hs, htip⟩))
      (le_max_left _ _)

theorem domainPoint_mem_props {D : RadialStrictVoronoiCover 30 radius} {box : DomainBox}
    (hMem : extractDomainPoint D ∈ box) :
    (box.m.lo ≤ (D.m : Int) ∧ (D.m : Int) ≤ box.m.hi) ∧
    (box.B.lo ≤ (D.B : Int) ∧ (D.B : Int) ≤ box.B.hi) ∧
    (box.K.lo ≤ (shellCount D : Int) ∧ (shellCount D : Int) ≤ box.K.hi) ∧
    (box.d.lo ≤ (deepCount D : Int) ∧ (deepCount D : Int) ≤ box.d.hi) ∧
    (box.e1.lo ≤ (singleEarCount D : Int) ∧ (singleEarCount D : Int) ≤ box.e1.hi) ∧
    (box.e2.lo ≤ (quadCapCount D : Int) ∧ (quadCapCount D : Int) ≤ box.e2.hi) ∧
    (box.a.lo ≤ (attachedLeafCount D : Int) ∧ (attachedLeafCount D : Int) ≤ box.a.hi) ∧
    (box.c1.lo ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ box.c1.hi) ∧
    (box.c2.lo ≤ (doublePocketCount D : Int) ∧ (doublePocketCount D : Int) ≤ box.c2.hi) ∧
    (box.gCore.lo ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ box.gCore.hi) ∧
    (box.gTip.lo ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ box.gTip.hi) ∧
    (box.regime.mem (extractFanRegime D) = true) := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
  simp only [extractDomainPoint, IntInterval.mem_iff] at hMem
  exact ⟨hMem.1, hMem.2.1, hMem.2.2.1, hMem.2.2.2.1, hMem.2.2.2.2.1,
    hMem.2.2.2.2.2.1, hMem.2.2.2.2.2.2.1, hMem.2.2.2.2.2.2.2.1, hMem.2.2.2.2.2.2.2.2.1,
    hMem.2.2.2.2.2.2.2.2.2.1, hMem.2.2.2.2.2.2.2.2.2.2.1, hMem.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem regime_match_of_regimeSet {D : RadialStrictVoronoiCover 30 radius}
    {rs : RegimeSet} {rk : RegimeKind}
    (hMem : rs.mem (extractFanRegime D) = true)
    (hCompat : match rk with
      | .all => True
      | .bh => rs.hasZ = false
      | .z => rs.hasBH = false) :
    match rk with
    | .all => True
    | .bh => zeroFanCount D = 0
    | .z => 0 < zeroFanCount D := by
  cases rk with
  | all => trivial
  | bh =>
    unfold extractFanRegime at hMem
    by_cases hz : zeroFanCount D = 0
    · exact hz
    · simp only [hz, ↓reduceIte, RegimeSet.mem, hCompat] at hMem
      exact Bool.noConfusion hMem
  | z =>
    unfold extractFanRegime at hMem
    by_cases hz : zeroFanCount D = 0
    · simp only [hz, ↓reduceIte, RegimeSet.mem, hCompat] at hMem
      exact Bool.noConfusion hMem
    · omega

/-! ## Section 2: Automatic `WordMatchesDPFilter` Closure & `g_bounds` Box Dispatch -/

/-- Computable guard verifying that every ear-tip index in `(mkSkelMeta301 sk modeId).earFm`
lies in `[0, sk.K)` and has `sk.hShell[fm] = 2`. -/
def checkSkel301EarTips (sk : Skel301) (modeId : Nat) : Bool :=
  (mkSkelMeta301 sk modeId).earFm.all fun fm =>
    decide (fm < sk.K) && (sk.hShell.getD fm 0 == 2)

theorem checkSkel301EarTips_sound {sk : Skel301} {modeId : Nat}
    (h : checkSkel301EarTips sk modeId = true) :
    ∀ fm ∈ (mkSkelMeta301 sk modeId).earFm, fm < sk.K ∧ sk.hShell.getD fm 0 = 2 := by
  unfold checkSkel301EarTips at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

private theorem k301_gLo_eq_zero_of_mode {cert : K301FullCert}
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) :
    (if cert.modeId == 2 then 1 else 0) = 0 := by
  rcases hm with h | h <;> simp [h]

private theorem array_ofFn_getD {α : Type} {n : Nat} (f : Fin n → α)
    (t : Nat) (ht : t < n) (d : α) :
    (Array.ofFn f).getD t d = f ⟨t, ht⟩ := by
  simp [Array.getD, ht]

private theorem mkItem301Filter_pos_ok
    {cert : K301FullCert} {sk : Skel301}
    (hMode : cert.modeId = 1 ∨ cert.modeId = 3)
    {word : List Nat} (_ : word.length = sk.K)
    (hCoreLe : ∀ t < sk.K, word.getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < sk.K,
      let meta_ := mkSkelMeta301 sk cert.modeId
      let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
      let i := (fu0 + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < sk.K,
      let meta_ := mkSkelMeta301 sk cert.modeId
      let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
      let i := (fu0 + t) % sk.K
      ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi) :
    ∀ t < (mkItem301Filter cert sk).K,
      k301PosAllowed (mkItem301Filter cert sk) t (word.getD t 0) = true := by
  intro t ht
  have htK : t < sk.K := ht
  set meta_ := mkSkelMeta301 sk cert.modeId
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set i := (fu0 + t) % sk.K
  have hgLo0 : (if cert.modeId == 2 then 1 else 0) = 0 := k301_gLo_eq_zero_of_mode hMode
  have hposLo :
      (mkItem301Filter cert sk).posLo.getD t (mkItem301Filter cert sk).gLo ≤ word.getD t 0 := by
    have hLoDef : (mkItem301Filter cert sk).posLo.getD t (mkItem301Filter cert sk).gLo =
        match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
        | some (_, lo, _) => lo
        | none => if meta_.earFm.contains i then max 1 0 else 0 := by
      unfold mkItem301Filter
      simp only [array_ofFn_getD _ t htK _, hgLo0]
      rfl
    rw [hLoDef]
    cases hf : cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | none =>
      by_cases hear : meta_.earFm.contains i = true
      · simp only [hear, ↓reduceIte]
        have := (hTipBounds t htK hear).1
        omega
      · simp only [Bool.eq_false_iff.mpr hear, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
    | some triple =>
      rcases triple with ⟨idx, lo, hi⟩
      have hSome := List.find?_some hf
      have hidx : idx = i := beq_iff_eq.mp hSome
      subst hidx
      exact (hGBounds t htK lo hi hf).1
  have hposHi :
      word.getD t 0 ≤ (mkItem301Filter cert sk).posHi.getD t (mkItem301Filter cert sk).gHi := by
    have hHiDef : (mkItem301Filter cert sk).posHi.getD t (mkItem301Filter cert sk).gHi =
        match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
        | some (_, _, hi) => hi
        | none => if meta_.earFm.contains i then cert.gmt else cert.gmc := by
      unfold mkItem301Filter
      simp only [array_ofFn_getD _ t htK _]
      rfl
    rw [hHiDef]
    cases hf : cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | none =>
      by_cases hear : meta_.earFm.contains i = true
      · simp only [hear, ↓reduceIte]
        exact (hTipBounds t htK hear).2
      · simp only [Bool.eq_false_iff.mpr hear, Bool.false_eq_true, ↓reduceIte]
        exact hCoreLe t htK
    | some triple =>
      rcases triple with ⟨idx, lo, hi⟩
      have hSome := List.find?_some hf
      have hidx : idx = i := beq_iff_eq.mp hSome
      subst hidx
      exact (hGBounds t htK lo hi hf).2
  have hgLoLe : (mkItem301Filter cert sk).gLo ≤ word.getD t 0 := by
    have h1 : (mkItem301Filter cert sk).gLo = 0 := hgLo0
    rw [h1]
    exact Nat.zero_le _
  have hgHiLe : word.getD t 0 ≤ (mkItem301Filter cert sk).gHi := hCoreLe t htK
  have hNpz : (mkItem301Filter cert sk).reqNonportZ = none := rfl
  unfold k301PosAllowed
  simp only [hNpz, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨hgLoLe, hgHiLe⟩, hposLo⟩, hposHi⟩, Or.inl (Or.inr (by decide))⟩

/-- **Automatic `WordMatchesDPFilter` Closure — Mode 1 (`.cleanOrd`, `e1 = 0, c2 = 0`)**:
constructs `WordMatchesDPFilter (mkItem301Filter cert sk)` directly on the `fu0`-aligned
dihedral shell word `canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror`. -/
theorem wordMatchesDPFilter_k301_cleanOrd
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {cert : K301FullCert} (hValid : K301BundleValid cert)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
    {sk : Skel301}
    (hB : D.B = cert.B) (hK : shellCount D = sk.K)
    (skShift : Nat) (mirror : Bool)
    (hHShell : sk.hShell = canonicalDihedralHShell D hT ha0 hK skShift mirror)
    (hEarTips : ∀ fm ∈ (mkSkelMeta301 sk cert.modeId).earFm,
      fm < sk.K ∧ sk.hShell.getD fm 0 = 2)
    (hMaxCore : maxFanDegree D ≤ cert.gmc)
    (hTipLe : ∀ fm ∈ (mkSkelMeta301 sk cert.modeId).earFm,
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt)
    (hGBounds : ∀ (idx lo hi : Nat), (idx, lo, hi) ∈ cert.gBounds →
      lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ∧
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      ¬ ∃ i < sk.K,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
        sk.hShell.getD i 0 = 3 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD ((i + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((i + 1) % sk.K) 0 = 3) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    WordMatchesDPFilter (mkItem301Filter cert sk)
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) none := by
  intro meta_ fu0
  have hKPos : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  let wordDP := canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror
  have hLen : wordDP.length = sk.K := canonicalDihedralWord_length D hT ha0 hK _ _
  have hSum : wordDP.sum = cert.B :=
    (canonicalDihedralWord_sum_of_clean D hT ha0 hClean hK _ _).trans hB
  refine
    { hLen := hLen
      hPos := mkItem301Filter_pos_ok hValid.hMode hLen
        (fun t ht => canonicalDihedralWord_le_maxFanDegree D hT ha0 hK _ _ ht |>.trans hMaxCore)
        (fun t ht hear => by
          have hmem : (fu0 + t) % sk.K ∈ meta_.earFm := List.contains_iff_mem.mp hear
          obtain ⟨hlt, h2⟩ := hEarTips _ hmem
          rw [canonicalDihedralWord_dpShift_getD D hT ha0 hK fu0 skShift mirror ht]
          refine ⟨canonicalDihedralWord_earTip_ge_one D hT ha0 hClean hK skShift mirror hlt
            (by rw [← hHShell]; exact h2), hTipLe _ hmem⟩)
        (fun t ht lo hi hf => by
          rw [canonicalDihedralWord_dpShift_getD D hT ha0 hK fu0 skShift mirror ht]
          exact hGBounds _ lo hi (List.mem_of_find?_eq_some hf))
      hCapAndSum := ⟨by simp [mkItem301Filter, hC2Zero],
        by simpa [mkItem301Filter, hE1Zero] using hSum⟩
      hReqHasZero := fun _ h => by simp [mkItem301Filter] at h
      hReqDegS5 := fun _ h => by simp [mkItem301Filter] at h
      hReqNonportZ := fun _ h => by simp [mkItem301Filter] at h
      hReqMaxG2 := fun _ h => by simp [mkItem301Filter] at h
      hReqNoOrd00 := fun want hreq => by
        unfold mkItem301Filter at hreq
        dsimp only at hreq
        by_cases hnz : cert.noOrd00 = 0
        · simp [hnz] at hreq
        · have hb : (cert.noOrd00 != 0) = true := bne_iff_ne.mpr hnz
          simp only [hb, ↓reduceIte, Option.some.injEq] at hreq
          subst hreq
          simp only [iff_true]
          rintro ⟨t, ht, hz0, ho0, hz1, ho1⟩
          have htK : t < sk.K := ht
          have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
          have hidx0 : (fu0 + t) % sk.K < sk.K := Nat.mod_lt _ hKPos
          have hidx1 : ((fu0 + t) % sk.K + 1) % sk.K = (fu0 + (t + 1) % sk.K) % sk.K := by
            rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
          change (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror).getD
            ((t + 1) % sk.K) 0 = 0 at hz1
          rw [canonicalDihedralWord_dpShift_getD D hT ha0 hK fu0 skShift mirror htK] at hz0
          rw [canonicalDihedralWord_dpShift_getD D hT ha0 hK fu0 skShift mirror htn] at hz1
          have hisOrd : ∀ (u : Nat) (hu : u < sk.K),
              (mkItem301Filter cert sk).isOrd.getD u false = (sk.hShell.getD ((fu0 + u) % sk.K) 0 == 3) := by
            intro u hu
            unfold mkItem301Filter
            simp only [array_ofFn_getD _ u hu _]
            rfl
          have ho0' : sk.hShell.getD ((fu0 + t) % sk.K) 0 = 3 := by
            rw [hisOrd t htK, beq_iff_eq] at ho0; exact ho0
          have ho1' : sk.hShell.getD ((fu0 + (t + 1) % sk.K) % sk.K) 0 = 3 := by
            change (mkItem301Filter cert sk).isOrd.getD ((t + 1) % sk.K) false = true at ho1
            rw [hisOrd ((t + 1) % sk.K) htn, beq_iff_eq] at ho1; exact ho1
          rw [← hidx1] at hz1 ho1'
          exact hNoOrd00 hnz ⟨(fu0 + t) % sk.K, hidx0, hz0, ho0', hz1, ho1'⟩
      hReqNoOrd000 := fun _ h => by simp [mkItem301Filter] at h
      hExcl := fun _ hw => by simp [mkItem301Filter] at hw }

/-- **Automatic `WordMatchesDPFilter` Closure — Mode 2 (`.singleCap`, `c2 = 1, e1 = 0`)**:
discharges `WordMatchesDPFilter` on the compressed `K`-word `compressCapWord sk.K capIdx fullWord`
directly from raw `D`, `K301BundleValid cert`, and fan bounds. -/
theorem wordMatchesDPFilter_k301_singleCap
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {cert : K301FullCert} (hValid : K301BundleValid cert)
    (hC2Ne : cert.c2Flag ≠ 0)
    {sk : Skel301} (hNoEars : sk.ears = #[])
    (hB : D.B = cert.B) (hKFull : shellCount D = sk.K + 2)
    (shift : Nat) (mirror : Bool)
    (capIdx : Nat) (hCapLt : capIdx < sk.K)
    (hCoreLe : ∀ t < sk.K,
      (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD
        (if t ≤ capIdx then t else t + 2) 0 ≤ cert.gmc)
    (hTipALe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0 ≤ cert.gmt)
    (hTipBLe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0 ≤ cert.gmt) :
    let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
    WordMatchesDPFilter (mkItem301Filter cert sk)
      (compressCapWord sk.K capIdx fullWord)
      (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)) := by
  intro fullWord
  obtain ⟨_, hE1Zero, hGBEmpty⟩ := hValid.hC2Compat hC2Ne
  have hNoOrd0 : cert.noOrd00 = 0 := by
    by_contra hne
    exact hC2Ne (hValid.hNoOrdCompat hne).2
  have hEarEmpty : (mkSkelMeta301 sk cert.modeId).earFm = [] := by
    simp [mkSkelMeta301, hNoEars]
  have hFullLen : fullWord.length = sk.K + 2 := canonicalDihedralWord_length D hT ha0 hKFull _ _
  have hFullSum : fullWord.sum = cert.B :=
    (canonicalDihedralWord_sum_of_clean D hT ha0 hClean hKFull _ _).trans hB
  refine
    { hLen := compressCapWord_length sk.K capIdx fullWord
      hPos := mkItem301Filter_pos_ok hValid.hMode (compressCapWord_length sk.K capIdx fullWord)
        (fun t ht => by
          rw [compressCapWord_getD fullWord ht]
          exact hCoreLe t ht)
        (fun _ _ hear => by simp [hEarEmpty] at hear)
        (fun _ _ _ _ hf => by simp [hGBEmpty] at hf)
      hCapAndSum := ⟨by simp [mkItem301Filter, bne_iff_ne.mpr hC2Ne], hCapLt,
        by simp only [mkItem301Filter]; dsimp only [fullWord]; omega,
        by simp only [mkItem301Filter, hE1Zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             Nat.sub_zero]
           exact (compressCapWord_sum_add_tips hFullLen hCapLt).trans hFullSum⟩
      hReqHasZero := fun _ h => by simp [mkItem301Filter] at h
      hReqDegS5 := fun _ h => by simp [mkItem301Filter] at h
      hReqNonportZ := fun _ h => by simp [mkItem301Filter] at h
      hReqMaxG2 := fun _ h => by simp [mkItem301Filter] at h
      hReqNoOrd00 := fun _ h => by simp [mkItem301Filter, hNoOrd0] at h
      hReqNoOrd000 := fun _ h => by simp [mkItem301Filter] at h
      hExcl := fun _ hw => by simp [mkItem301Filter] at hw }

/-- **Automatic `WordMatchesDPFilter` Closure — Mode 3 (`.excisedEar`, `e1 = 1, c2 = 0`)**:
discharges `WordMatchesDPFilter` on the excised-ear `K`-word (`sum = cert.B - 1`) directly
from `K301BundleValid cert` and excised fan bounds. -/
theorem wordMatchesDPFilter_k301_excisedEar
    {cert : K301FullCert} (hValid : K301BundleValid cert)
    (hE1Ne : cert.e1Flag ≠ 0)
    {sk : Skel301}
    {word : List Nat} (hWordLen : word.length = sk.K) (hWordSum : word.sum = cert.B - 1)
    (hCoreLe : ∀ t < sk.K, word.getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < sk.K,
      let meta_ := mkSkelMeta301 sk cert.modeId
      let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
      let i := (fu0 + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < sk.K,
      let meta_ := mkSkelMeta301 sk cert.modeId
      let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
      let i := (fu0 + t) % sk.K
      ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      ¬ ∃ t < sk.K,
        let meta_ := mkSkelMeta301 sk cert.modeId
        let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
        word.getD t 0 = 0 ∧ sk.hShell.getD ((fu0 + t) % sk.K) 0 = 3 ∧
        word.getD ((t + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((fu0 + (t + 1) % sk.K) % sk.K) 0 = 3) :
    WordMatchesDPFilter (mkItem301Filter cert sk) word none := by
  have hC2Zero : cert.c2Flag = 0 := by
    by_contra hne
    exact hE1Ne (hValid.hC2Compat hne).2.1
  refine
    { hLen := hWordLen
      hPos := mkItem301Filter_pos_ok hValid.hMode hWordLen hCoreLe hTipBounds hGBounds
      hCapAndSum := ⟨by simp [mkItem301Filter, hC2Zero],
        by simpa [mkItem301Filter, bne_iff_ne.mpr hE1Ne] using hWordSum⟩
      hReqHasZero := fun _ h => by simp [mkItem301Filter] at h
      hReqDegS5 := fun _ h => by simp [mkItem301Filter] at h
      hReqNonportZ := fun _ h => by simp [mkItem301Filter] at h
      hReqMaxG2 := fun _ h => by simp [mkItem301Filter] at h
      hReqNoOrd00 := fun want hreq => by
        unfold mkItem301Filter at hreq
        dsimp only at hreq
        by_cases hnz : cert.noOrd00 = 0
        · simp [hnz] at hreq
        · have hb : (cert.noOrd00 != 0) = true := bne_iff_ne.mpr hnz
          simp only [hb, ↓reduceIte, Option.some.injEq] at hreq
          subst hreq
          simp only [iff_true]
          rintro ⟨t, ht, hz0, ho0, hz1, ho1⟩
          have htK : t < sk.K := ht
          have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ (by omega)
          set fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
            | some (_, fu, _, _) => fu | none => 0
          have hisOrd : ∀ (u : Nat) (hu : u < sk.K),
              (mkItem301Filter cert sk).isOrd.getD u false =
                (sk.hShell.getD ((fu0 + u) % sk.K) 0 == 3) := by
            intro u hu
            unfold mkItem301Filter
            simp only [array_ofFn_getD _ u hu _]
            rfl
          have ho0' : sk.hShell.getD ((fu0 + t) % sk.K) 0 = 3 := by
            rw [hisOrd t htK, beq_iff_eq] at ho0; exact ho0
          have ho1' : sk.hShell.getD ((fu0 + (t + 1) % sk.K) % sk.K) 0 = 3 := by
            change (mkItem301Filter cert sk).isOrd.getD ((t + 1) % sk.K) false = true at ho1
            rw [hisOrd ((t + 1) % sk.K) htn, beq_iff_eq] at ho1; exact ho1
          exact hNoOrd00 hnz ⟨t, htK, hz0, ho0', hz1, ho1'⟩
      hReqNoOrd000 := fun _ h => by simp [mkItem301Filter] at h
      hExcl := fun _ hw => by simp [mkItem301Filter] at hw }

/-! ### Coordinate `g_bounds` Box Partition Closure (`ActivePartitionTable.d3GBoundsGroups`) -/

private theorem coordMem_d3ParentGBox :
    ∀ (isTip : List Bool) (gMax : Nat) (word : List Nat),
      word.length = isTip.length →
      (∀ i < isTip.length, word.getD i 0 ≤ gMax) →
      (∀ i < isTip.length, isTip.getD i false = true → 1 ≤ word.getD i 0) →
      coordMem (d3ParentGBox isTip (gMax : Int)) (word.map Int.ofNat) = true
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, h, _, _ => by simp at h
  | _ :: _, _, [], h, _, _ => by simp at h
  | t :: ts, gMax, w :: ws, hLen, hLe, hTip => by
      have hLen' : ws.length = ts.length := by simpa using hLen
      have hwLe : w ≤ gMax := by simpa using hLe 0 (Nat.zero_lt_succ _)
      have hLo : (if t then (1 : Int) else 0) ≤ (w : Int) := by
        cases t
        · exact Int.natCast_nonneg w
        · have h1 : 1 ≤ w := by simpa using hTip 0 (Nat.zero_lt_succ _) rfl
          exact_mod_cast h1
      have hRec := coordMem_d3ParentGBox ts gMax ws hLen'
        (fun i hi => by simpa using hLe (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ht => by simpa using hTip (i + 1) (Nat.succ_lt_succ hi) (by simpa using ht))
      simp only [d3ParentGBox, List.map_cons, coordMem, Bool.and_eq_true, IntInterval.mem_iff]
      exact ⟨⟨hLo, Int.ofNat_le.mpr hwLe⟩, hRec⟩

/-- **Automatic `g_bounds` Coordinate-Box Split Dispatch (`4` groups / `17` bundles)**:
for ANY `grp ∈ ActivePartitionTable.d3GBoundsGroups` and ANY legal shell fan word `word`,
there exists a concrete bundle index `bIdx ∈ grp.bundleIdxs` whose `gBounds` constraints
are all satisfied by `word`. -/
theorem d3GBounds_word_covered
    {grp : D3GBoundsGroup} (hGrp : grp ∈ d3GBoundsGroups)
    {gMax : Nat} (hGMax : (gMax : Int) = grp.gMaxReq)
    {word : List Nat} (hLen : word.length = grp.isTip.length)
    (hLe : ∀ i < grp.isTip.length, word.getD i 0 ≤ gMax)
    (hTip : ∀ i < grp.isTip.length, grp.isTip.getD i false = true → 1 ≤ word.getD i 0) :
    ∃ bIdx ∈ grp.bundleIdxs, ∃ spec : D3CyclicBundleSpec,
      d3CyclicBundleTable[bIdx]? = some spec ∧
      ∀ c ∈ spec.gBounds, c.pos < word.length →
        c.lo ≤ (word.getD c.pos 0 : Int) ∧ (word.getD c.pos 0 : Int) ≤ c.hi := by
  have hOk := List.all_eq_true.mp d3GBounds_all4_groups_ok.2.2.2 grp hGrp
  have hMem : coordMem (d3ParentGBox grp.isTip grp.gMaxReq) (word.map Int.ofNat) = true := by
    rw [← hGMax]
    exact coordMem_d3ParentGBox grp.isTip gMax word hLen hLe hTip
  obtain ⟨bs, hbsMem, hSat⟩ := checkD3GBoundsCover_sound hOk (word.map Int.ofNat) hMem
  rw [List.mem_map] at hbsMem
  obtain ⟨bIdx, hbIdxMem, hbsEq⟩ := hbsMem
  cases hSpec : d3CyclicBundleTable[bIdx]? with
  | none =>
    exfalso
    have hTblLen : d3CyclicBundleTable.length = 45 := d3GBounds_all4_groups_ok.1
    have hLt : bIdx < 45 := by
      have hall : d3GBoundsGroups.all (fun g => g.bundleIdxs.all (fun idx => decide (idx < 45))) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall grp hGrp) bIdx hbIdxMem)
    rw [List.getElem?_eq_getElem (by omega)] at hSpec
    cases hSpec
  | some spec =>
    refine ⟨bIdx, hbIdxMem, spec, hSpec, fun c hc hpos => ?_⟩
    have hcBs : c ∈ bs := by rw [← hbsEq, hSpec]; exact hc
    have hElem : (word.map Int.ofNat)[c.pos]? = some (word.getD c.pos 0 : Int) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hpos]
      simp [List.getD, hpos]
    exact hSat c hcBs _ hElem

/-! ## Section 3: Exact `d3EdgeTag` Antisymmetry, Raw `k301` Payload Exposure & Role-Ledger Telescoping -/

private theorem compare_int_swap (a b : Int) : compare a b = (compare b a).swap := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) =
    (if b < a then Ordering.lt else if b = a then Ordering.eq else Ordering.gt).swap
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : ¬ b = a := by omega
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

private theorem compare_nat_swap (a b : Nat) : compare a b = (compare b a).swap := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) =
    (if b < a then Ordering.lt else if b = a then Ordering.eq else Ordering.gt).swap
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : ¬ b = a := by omega
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

private theorem cmpIntList_swap : ∀ (a b : List Int), cmpIntList a b = (cmpIntList b a).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      unfold cmpIntList
      rw [compare_int_swap x y]
      cases h : compare y x
      · simp
      · simp only [Ordering.swap_eq]; exact cmpIntList_swap xs ys
      · simp

private theorem cmpIntList_eq_iff : ∀ (a b : List Int), cmpIntList a b = .eq ↔ a = b
  | [], [] => by simp [cmpIntList]
  | [], _ :: _ => by simp [cmpIntList]
  | _ :: _, [] => by simp [cmpIntList]
  | x :: xs, y :: ys => by
      unfold cmpIntList
      cases h : compare x y with
      | lt =>
        have hlt : x < y := compare_lt_iff_lt.mp h
        simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
        intro hx; omega
      | gt =>
        have hgt : y < x := compare_gt_iff_gt.mp h
        simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
        intro hx; omega
      | eq =>
        have heq : x = y := compare_eq_iff_eq.mp h
        simp [heq, cmpIntList_eq_iff xs ys]

theorem V301.cmp_swap (u v : V301) : V301.cmp u v = (V301.cmp v u).swap := by
  unfold V301.cmp
  rw [compare_nat_swap u.tag v.tag]
  cases compare v.tag u.tag
  · rfl
  · exact cmpIntList_swap u.a v.a
  · rfl

theorem V301.cmp_eq_iff (u v : V301) : V301.cmp u v = .eq ↔ u = v := by
  rcases u with ⟨tu, au⟩; rcases v with ⟨tv, av⟩
  unfold V301.cmp
  dsimp only
  cases h : compare tu tv with
  | lt =>
    have hlt : tu < tv := compare_lt_iff_lt.mp h
    simp only [reduceCtorEq, false_iff, V301.mk.injEq, not_and]; intro ht; omega
  | gt =>
    have hgt : tv < tu := compare_gt_iff_gt.mp h
    simp only [reduceCtorEq, false_iff, V301.mk.injEq, not_and]; intro ht; omega
  | eq =>
    have heq : tu = tv := compare_eq_iff_eq.mp h
    simp [heq, cmpIntList_eq_iff]

theorem coarsenV301_symm (modeId ftS ftO : Nat) (v : V301) :
    coarsenV301 modeId ftO ftS v = coarsenV301 modeId ftS ftO v := by
  unfold coarsenV301
  have h1 : (ftO == 0 || ftS == 0) = (ftS == 0 || ftO == 0) := Bool.or_comm _ _
  have h2 : ((ftO == 2 || ftO == 3 || ftO == 6) && (ftS == 2 || ftS == 3 || ftS == 6)) =
            ((ftS == 2 || ftS == 3 || ftS == 6) && (ftO == 2 || ftO == 3 || ftO == 6)) :=
    Bool.and_comm _ _
  rw [h1, h2]

/-- **Exact Interior Edge-Tag Antisymmetry Theorem (`d3EdgeTag`)**:
swapping an interior directed edge `(vu, vv)` together with its incident face types
`(ftS, ftO)` and signed `DSS` offset `od ↦ -od` produces the IDENTICAL canonical
key `Option E301` with the Exact negated sign `-sb`. -/
theorem d3EdgeTag_antisymm (modeId psiMode ftS ftO : Nat)
    (hS : ftS ≠ 0) (hO : ftO ≠ 0) (vu vv : V301) (od : Int) :
    let r1 := d3EdgeTag modeId psiMode ftS ftO vu vv od false 0 0
    let r2 := d3EdgeTag modeId psiMode ftO ftS vv vu (-od) false 0 0
    r2.1 = r1.1 ∧ r2.2 = -r1.2 := by
  unfold d3EdgeTag
  have hbS : (ftS == 0) = false := beq_false_of_ne hS
  have hbO : (ftO == 0) = false := beq_false_of_ne hO
  simp only [hbS, hbO, Bool.false_eq_true, ↓reduceIte, coarsenV301_symm]
  set eu := coarsenV301 modeId ftS ftO vu
  set ev := coarsenV301 modeId ftS ftO vv
  have hpair :
      (if V301.cmp ev eu != .gt then (ev, eu) else (eu, ev)) =
      (if V301.cmp eu ev != .gt then (eu, ev) else (ev, eu)) := by
    rw [V301.cmp_swap ev eu]
    cases hc : V301.cmp eu ev with
    | lt => rfl
    | gt => rfl
    | eq =>
      have heq := (V301.cmp_eq_iff eu ev).mp hc
      simp [heq]
  rw [hpair]
  by_cases hft : ftS = ftO
  · subst hft
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2od : ftS = 2 ∧ od ≠ 0
    · rcases h2od with ⟨rfl, hod⟩
      have hneg : (-od != 0) = true := bne_iff_ne.mpr (by omega)
      have hpos : (od != 0) = true := bne_iff_ne.mpr hod
      simp [hneg, hpos]
    · have hc1 : (ftS == 2 && od != 0) = false := by
        cases h2 : (ftS == 2) <;> cases ho : (od != 0) <;> simp at h2 ho ⊢
        exact False.elim (h2od ⟨h2, ho⟩)
      have hc2 : (ftS == 2 && (-od != 0)) = false := by
        cases h2 : (ftS == 2) <;> cases ho : (-od != 0) <;> simp at h2 ho ⊢
        exact False.elim (h2od ⟨h2, by omega⟩)
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : eu = ev
      · simp [heq]
      · have hne1 : (eu == ev) = false := beq_false_of_ne heq
        have hne2 : (ev == eu) = false := beq_false_of_ne (Ne.symm heq)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        rw [V301.cmp_swap ev eu]
        cases hc : V301.cmp eu ev with
        | lt => simp
        | gt => simp
        | eq => exact False.elim (heq ((V301.cmp_eq_iff eu ev).mp hc))
  · have hb1 : (ftS != ftO) = true := bne_iff_ne.mpr hft
    have hb2 : (ftO != ftS) = true := bne_iff_ne.mpr (Ne.symm hft)
    simp only [hb1, hb2, ↓reduceIte]
    by_cases hlt : ftS < ftO
    · have hnot : ¬ ftO < ftS := by omega
      simp [hlt, hnot]
    · have hlt2 : ftO < ftS := by omega
      simp [hlt, hlt2]

/-- Exact antisymmetry of `BndTable301.eLxLe` across any interior edge (`ftS ≠ 0, ftO ≠ 0`). -/
theorem BndTable301.eLxLe_antisymm (tb : BndTable301)
    (ftS ftO : Nat) (hS : ftS ≠ 0) (hO : ftO ≠ 0) (vu vv : V301) (od : Int) :
    let p1 := tb.eLxLe ftS ftO vu vv od false 0 0
    let p2 := tb.eLxLe ftO ftS vv vu (-od) false 0 0
    p2.1 = -p1.1 ∧ p2.2 = -p1.2 := by
  unfold BndTable301.eLxLe
  have h := d3EdgeTag_antisymm tb.modeId tb.psiMode ftS ftO hS hO vu vv od
  rcases h1 : d3EdgeTag tb.modeId tb.psiMode ftS ftO vu vv od false 0 0 with ⟨ok1, sb1⟩
  rcases h2 : d3EdgeTag tb.modeId tb.psiMode ftO ftS vv vu (-od) false 0 0 with ⟨ok2, sb2⟩
  rw [h1, h2] at h
  dsimp only at h
  rcases h with ⟨rfl, rfl⟩
  cases ok2 with
  | none => simp
  | some ek => simp

/-! ### Direct Raw `k301` Payload Soundness Exposing `buildItem301RawGraph` -/

/-- Rich materialized witness for one verified `k301` item, directly exposing
`(tb, faceBounds, bndBounds, rawCert)` alongside the exact definitional link to
`buildItem301RawGraph cert sk tb` and online-K2 `K2FaceCert`/`K2BoundaryCert` bounds. -/
structure K301ItemRawWitness (cert : K301FullCert) (sk : Skel301)
    (mt : K301FullMother) (it : K301FullItem) : Type where
  tb : BndTable301
  faceBounds : Array Int
  bndBounds : Array Int
  hFaceSz : faceBounds.size = (buildItem301RawGraph cert sk tb).2.2.fList.size
  hBndSz : bndBounds.size = (buildItem301RawGraph cert sk tb).2.2.bList.size
  hFaceK2 : ∀ idx < faceBounds.size,
    K2FaceCert
      (faceSpecOfKey ((buildItem301RawGraph cert sk tb).2.2.fList.getD idx default))
      (faceBounds.getD idx 0)
  hBndK2 : ∀ idx < bndBounds.size,
    K2BoundaryCert
      (bndSpecOfIntKey cert.uNum cert.uDen
        ((buildItem301RawGraph cert sk tb).2.2.bList.getD idx default))
      (bndBounds.getD idx 0)
  hCheckBucketed :
    let res := buildItem301RawGraph cert sk tb
    checkFixedSkeletonDPBucketed
      (mkItem301DPCert cert sk mt it res.1 res.2.1 faceBounds bndBounds) = true
  hCheckRaw : skel301WellFormed cert sk = true →
    let res := buildItem301RawGraph cert sk tb
    checkFixedSkeletonDP
      (mkItem301RawCert cert sk mt it res.1 res.2.1 faceBounds bndBounds) = true
  hOnlineComplete : skel301WellFormed cert sk = true →
    let res := buildItem301RawGraph cert sk tb
    let raw := mkItem301RawCert cert sk mt it res.1 res.2.1 faceBounds bndBounds
    K301OnlineTransitionComplete raw k301LocalCode (selectRawTermSpec raw)
  hCoreComplete : cert.e1Flag = 0 → skel301WellFormed cert sk = true →
    let res := buildItem301RawGraph cert sk tb
    let raw := mkItem301RawCert cert sk mt it res.1 res.2.1 faceBounds bndBounds
    K301TransitionComplete raw k301LocalCode (selectRawTermSpec raw)

private theorem buildAndCheckItem301_raw_sound {oracle : OnlineK2Oracle}
    {cert : K301FullCert} {sk : Skel301} {tb : BndTable301}
    {mt : K301FullMother} {it : K301FullItem}
    {memo memo' : K2Memo} {tolOrd tolCut : Int}
    (hNum : cert.uNum = 218039432) (hDen : cert.uDen = 1000000000)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1)
    (hmemo : K2MemoSound cert.uNum cert.uDen memo)
    (hrun : buildAndCheckItem301 oracle cert sk tb mt it memo tolOrd tolCut = some (true, memo')) :
    K2MemoSound cert.uNum cert.uDen memo' ∧ Nonempty (K301ItemRawWitness cert sk mt it) := by
  unfold buildAndCheckItem301 at hrun
  set res := buildItem301RawGraph cert sk tb
  dsimp only at hrun
  simp only [Bind.bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨⟨faceBounds, memo1⟩, hF, ⟨bndBounds, memo2⟩, hB, hrun⟩ := hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  rcases hrun with ⟨hChkBkt, rfl⟩
  obtain ⟨hFSz, hFCerts, hmemo1⟩ := evalFaceList_sound hmemo hF
  obtain ⟨hBSz, hBCerts, hmemo2⟩ := evalBndList_sound hNum hDen hmemo1 hB
  have hSch : checkDPSchemaMode
      (mkItem301DPCert cert sk mt it res.1 res.2.1 faceBounds bndBounds) = true := by
    have hCopy := hChkBkt
    unfold checkFixedSkeletonDPBucketed at hCopy
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCopy).1).1
  refine ⟨hmemo2,
    Nonempty.intro
      { tb := tb
        faceBounds := faceBounds
        bndBounds := bndBounds
        hFaceSz := hFSz
        hBndSz := hBSz
        hFaceK2 := hFCerts
        hBndK2 := hBCerts
        hCheckBucketed := hChkBkt
        hCheckRaw := fun hwfSk =>
          mkItem301RawCert_check cert sk tb mt it faceBounds bndBounds hm hwfSk hFSz hBSz hChkBkt
        hOnlineComplete := fun hwfSk =>
          mkItem301RawCert_online_complete cert sk tb mt it faceBounds bndBounds
            hm hPsi hE1 hwfSk hSch
        hCoreComplete := fun he0 hwfSk =>
          (mkItem301RawCert_online_complete cert sk tb mt it faceBounds bndBounds
            hm hPsi hE1 hwfSk hSch).toK301TransitionComplete
            (by simp [mkItem301RawCert, mkItem301DPCert, he0]) }⟩

private theorem option_forIn_list_raw {α β : Type} (P : List α → β → Prop)
    (body : α → β → Option (ForInStep β))
    (hStep : ∀ seen a s s', P seen s → body a s = some (.yield s') → P (seen ++ [a]) s')
    (hDone : ∀ seen a s s', P seen s → body a s = some (.done s') → False)
    (L seen : List α) (init res : β)
    (hInit : P seen init) (hRun : forIn L init body = some res) :
    P (seen ++ L) res := by
  induction L generalizing seen init with
  | nil =>
    rw [List.forIn_nil] at hRun
    simp only [pure, Option.some.injEq] at hRun
    subst hRun; simpa using hInit
  | cons a rest ih =>
    rw [List.forIn_cons] at hRun
    simp only [Bind.bind, Option.bind_eq_some_iff] at hRun
    obtain ⟨step, hbody, hcont⟩ := hRun
    cases step with
    | done s' => exact absurd hbody (hDone seen a init s' hInit)
    | yield s' =>
      simpa [List.append_assoc] using ih (seen ++ [a]) s' (hStep seen a init s' hInit hbody) hcont

/-- **Direct Native `k301` Payload Raw Soundness**:
from `Bridges.NativeCyclicDP.checkNativePayload payload = true` + `VoronoiK2OnlineUbSound`,
extracts `K301BundleValid cert` AND for EVERY skeleton `skIdx < cert.skels.size`, a
concrete `K301ItemRawWitness` exposing `buildItem301RawGraph cert sk tb`. -/
theorem native_checkK301FullFromPayload_raw_sound
    (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hOk : checkNativePayload payload = true) :
    ∃ (data : Array Int) (cert : K301FullCert),
      payload.decode = some data ∧
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert ∧
      ∀ {skIdx : Nat}, skIdx < cert.skels.size →
        ∃ (i : Fin cert.items.size),
          cert.items[i].skIdx = skIdx ∧
          cert.items[i].mid < cert.mothers.size ∧
          Nonempty (K301ItemRawWitness cert (cert.skels.getD skIdx default)
            (cert.mothers.getD cert.items[i].mid default) cert.items[i]) := by
  obtain ⟨data, cert, hDec, hCert, hValid⟩ := native_checkK301FullFromPayload_sound hSound hOk
  have hPay : checkK301FullFromPayload (toOnlineK2Oracle hSound) payload = true := by
    rwa [← checkNativePayload_eq hSound]
  unfold checkK301FullFromPayload checkK301FullFromArray at hPay
  rw [hDec] at hPay
  cases hMemo : checkK301FullWithMemo (toOnlineK2Oracle hSound) data (K2Memo.empty 4096 2048) with
  | none => simp [hMemo] at hPay
  | some res =>
    unfold checkK301FullWithMemo at hMemo
    rw [hCert] at hMemo
    simp only [Bind.bind, Option.bind_eq_some_iff] at hMemo
    obtain ⟨cert1, hEq1, hBody1⟩ := hMemo
    cases hEq1
    have hLoop3Ex : ∃ motherUniv memoFin,
        checkK301FullLoop3 (toOnlineK2Oracle hSound) cert motherUniv
          (K2Memo.empty 4096 2048) (S / 50000) (S / 1000) = some memoFin := by
      have peel : ∀ {α : Type _} {c : Bool} {e : Option α} {x : α},
          (if c = true then none else e) = some x → e = some x := fun {α c e x} h => by
        cases c with
        | true => simp at h
        | false => simpa using h
      have hB1 := peel (peel (peel (peel (peel (peel (peel (peel (peel (peel (peel hBody1))))))))))
      simp only [Option.bind_eq_some_iff] at hB1
      obtain ⟨p1, _, mu, _, mf, h3, _⟩ := hB1
      exact ⟨mu, mf, h3⟩
    obtain ⟨motherUniv, memoFin, hL3⟩ := hLoop3Ex
    unfold checkK301FullLoop3 at hL3
    simp only [Bind.bind, Option.bind_eq_some_iff] at hL3
    obtain ⟨mEnd, hFor, _⟩ := hL3
    rw [← Array.forIn_toList] at hFor
    let P : List K301FullItem → K2Memo → Prop := fun seen m =>
      K2MemoSound cert.uNum cert.uDen m ∧
      ∀ it ∈ seen, Nonempty (K301ItemRawWitness cert (cert.skels.getD it.skIdx default)
        (cert.mothers.getD it.mid default) it)
    have hAll : P ([] ++ cert.items.toList) mEnd := by
      refine option_forIn_list_raw P _ ?_ ?_ cert.items.toList [] _ mEnd
        ⟨k2Memo_empty_sound _ _ _ _, fun _ h => by cases h⟩ hFor
      · intro seen it memo memo' ⟨hmemo, hPrev⟩ hbody
        simp only [Option.bind_eq_some_iff] at hbody
        obtain ⟨p', _, lx', _, le', _, p1', _, p2', _, psi', _, ⟨ok, memo''⟩, hItem, hY⟩ := hbody
        cases ok with
        | false => simp at hY
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
            ForInStep.yield.injEq] at hY
          subst hY
          obtain ⟨hmemo', hw⟩ := buildAndCheckItem301_raw_sound
            hValid.hUNum hValid.hUDen hValid.hMode hValid.hPsi hValid.hE1 hmemo hItem
          refine ⟨hmemo', fun it' hit' => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hit'
          rcases hit' with h1 | rfl
          · exact hPrev it' h1
          · exact hw
      · intro _ it memo _ _ hbody
        simp only [Option.bind_eq_some_iff] at hbody
        obtain ⟨p', _, lx', _, le', _, p1', _, p2', _, psi', _, ⟨ok, _⟩, _, hY⟩ := hbody
        cases ok <;> simp at hY
    refine ⟨data, cert, hDec, hCert, hValid, fun {skIdx} hSkLt => ?_⟩
    obtain ⟨i, hiSk, _⟩ := hValid.hSkelBijection skIdx hSkLt
    have hMem : cert.items[i] ∈ cert.items.toList :=
      Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt)
    have hMid := (hValid.hItemBounds cert.items[i] hMem).2
    have hW := hAll.2 cert.items[i] (List.mem_append_right [] hMem)
    rw [hiSk] at hW
    exact ⟨i, hiSk, hMid, hW⟩

/-! ### Global Dual Weights & Role-Ledger Gauge-Shifted Telescoping -/

/-- Construct `GlobalDualWeights D` directly from a `BndTable301` price table,
a vertex role assignment `vRole: Fin D.m → V301`, an antisymmetric integer
edge-flux assignment `(lxInt, leInt)`, and boundary footprint weights `(wLInt, wRInt)`. -/
noncomputable def buildGlobalDualWeights301
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e : Fin D.m × Fin D.m, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e : Fin D.m × Fin D.m, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int) : GlobalDualWeights D where
  L := (tb.L : ℝ) / (tb.den : ℝ)
  p v := (tb.pv (vRole v) : ℝ) / (tb.den : ℝ)
  lx e := (lxInt e : ℝ) / (tb.den : ℝ)
  lx_antisymm e := by rw [hlxAnti e]; push_cast; ring
  le e := (leInt e : ℝ) / (tb.den : ℝ)
  le_antisymm e := by rw [hleAnti e]; push_cast; ring
  phi1 v := ((tb.p1Map.find? (vRole v)).getD 0 : ℝ) / (tb.den : ℝ)
  phi2 v := ((tb.p2Map.find? (vRole v)).getD 0 : ℝ) / (tb.den : ℝ)
  wL k := (wLInt k : ℝ) / (tb.den : ℝ)
  wR k := (wRInt k : ℝ) / (tb.den : ℝ)

/-- Transfer a certified `FaceKey` in `fKeys[slot]` directly onto `dualFaceWeight W f`
for `W:= buildGlobalDualWeights301 ...`, with gauge shift `c = min p0 (min p1 p2)`. -/
theorem faceKey_bound_of_role301
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    (tb : BndTable301) (hden : 0 < tb.den)
    (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int)
    (f : D.Face) (v0 v1 v2 : Fin D.m)
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val)
    {e0 e1 e2 : Int × Int}
    (he0 : e0 = if (v1, v2) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v1, v2), leInt (v1, v2)) else (lxInt (v2, v1), leInt (v2, v1)))
    (he1 : e1 = if (v2, v0) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v2, v0), leInt (v2, v0)) else (lxInt (v0, v2), leInt (v0, v2)))
    (he2 : e2 = if (v0, v1) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v0, v1), leInt (v0, v1)) else (lxInt (v1, v0), leInt (v1, v0)))
    {faceBounds : Array Int} {fKeys : Array FaceKey} {slot : Nat}
    (hSlotLt : slot < faceBounds.size)
    (hFK2 : ∀ idx < faceBounds.size,
      K2FaceCert (faceSpecOfKey (fKeys.getD idx default)) (faceBounds.getD idx 0))
    (hKeyEq :
      let p0 := tb.pv (vRole v0); let p1 := tb.pv (vRole v1); let p2 := tb.pv (vRole v2)
      let c := min p0 (min p1 p2)
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
      fKeys.getD slot default = ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) :
    let W := buildGlobalDualWeights301 D tb vRole lxInt leInt hlxAnti hleAnti wLInt wRInt
    let c := min (tb.pv (vRole v0)) (min (tb.pv (vRole v1)) (tb.pv (vRole v2)))
    dualFaceWeight W f ≤ oracleBoundVal faceBounds slot + ((c : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    rw [hd]
  let A : FaceVertexAlignment D W f
      (mkUnshiftedFaceSpec tb.den (tb.pv (vRole v0)) e0.1 e0.2
        (tb.pv (vRole v1)) e1.1 e1.2 (tb.pv (vRole v2)) e2.1 e2.2) :=
    { v0 := v0, v1 := v1, v2 := v2, h01 := h01, h12 := h12, h02 := h02
      hv0 := hv0, hv1 := hv1, hv2 := hv2
      hp0 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301, hRat]
      hp1 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301, hRat]
      hp2 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301, hRat]
      hl0 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he0]
        split_ifs <;> rfl
      hl1 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he1]
        split_ifs <;> rfl
      hl2 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he2]
        split_ifs <;> rfl
      hm0 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he0]
        split_ifs <;> rfl
      hm1 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he1]
        split_ifs <;> rfl
      hm2 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301, he2]
        split_ifs <;> rfl }
  have hCert := hFK2 slot hSlotLt
  dsimp only at hKeyEq
  rw [hKeyEq] at hCert
  exact dualFaceWeight_le_of_shiftedFaceKey D hU W f hden A hCert

/-- Transfer a certified ordinary `BndKeyInt` in `bKeys[slot]` directly onto
`dualBoundaryWeight W k` with gauge shift `-c = -(min pi pj)`. -/
theorem bndKey_bound_of_role301
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    (tb : BndTable301) (hden : 0 < tb.den)
    (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int)
    (k : Fin D.B)
    {bndBounds : Array Int} {bKeys : Array BndKeyInt} {slot : Nat}
    (hSlotLt : slot < bndBounds.size)
    (hBK2 : ∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (bndBounds.getD idx 0))
    (hKeyEq :
      let ui := D.boundary.owner k
      let uj := D.boundary.owner (D.boundary.next k)
      let oa := vRole ui; let ob := vRole uj
      let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
      bKeys.getD slot default =
        ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
         (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
         wLInt k, wRInt k, false⟩) :
    let W := buildGlobalDualWeights301 D tb vRole lxInt leInt hlxAnti hleAnti wLInt wRInt
    let c := min (tb.pv (vRole (D.boundary.owner k)))
                 (tb.pv (vRole (D.boundary.owner (D.boundary.next k))))
    dualBoundaryWeight W k ≤
      oracleBoundVal bndBounds slot + (((-c : Int) : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    rw [hd]
  let ui := D.boundary.owner k
  let uj := D.boundary.owner (D.boundary.next k)
  let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
      (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
        (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
        ((tb.p1Map.find? (vRole ui)).getD 0) ((tb.p1Map.find? (vRole uj)).getD 0)
        ((tb.p2Map.find? (vRole ui)).getD 0) ((tb.p2Map.find? (vRole uj)).getD 0)
        (wLInt k) (wRInt k) false) :=
    { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat]
      hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj, ownerStep]
      hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui, uj, ownerStep]
      hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui, uj, ownerStep]
      hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj, ownerStep]
      hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj, ownerStep]
      hwi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat]
      hwj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat] }
  have hCert := hBK2 slot hSlotLt
  dsimp only at hKeyEq
  rw [hKeyEq] at hCert
  exact dualBoundaryWeight_le_of_shiftedBndKey D hU W k hden A hCert

/-- Transfer a certified cut-chord `BndKeyInt` (`isCut = true`) in `bKeys[slot]`
directly onto `dualCutBoundaryWeight W (ownerPrev D kEar)` with gauge shift `-c`. -/
theorem cutKey_bound_of_role301
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (tb : BndTable301) (hden : 0 < tb.den)
    (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int) (wCutLInt wCutRInt : Int)
    {bndBounds : Array Int} {bKeys : Array BndKeyInt} {slot : Nat}
    (hSlotLt : slot < bndBounds.size)
    (hBK2 : ∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (bndBounds.getD idx 0))
    (hKeyEq :
      let ui := D.boundary.owner (ownerPrev D kEar)
      let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
      let oa := vRole ui; let ob := vRole uj
      let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
      bKeys.getD slot default =
        ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
         (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
         wCutLInt, wCutRInt, true⟩) :
    let W := buildGlobalDualWeights301 D tb vRole lxInt leInt hlxAnti hleAnti wLInt wRInt
    let c := min (tb.pv (vRole (D.boundary.owner (ownerPrev D kEar))))
                 (tb.pv (vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))
    dualCutBoundaryWeight W (ownerPrev D kEar)
        ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ)) ≤
      oracleBoundVal bndBounds slot + (((-c : Int) : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    rw [hd]
  let ui := D.boundary.owner (ownerPrev D kEar)
  let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
  let A : BoundaryWeightAlignment D W (ownerPrev D kEar) 2
      ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ))
      (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
        (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
        ((tb.p1Map.find? (vRole ui)).getD 0) ((tb.p1Map.find? (vRole uj)).getD 0)
        ((tb.p2Map.find? (vRole ui)).getD 0) ((tb.p2Map.find? (vRole uj)).getD 0)
        wCutLInt wCutRInt true) :=
    { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat]
      hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj]
      hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui, uj]
      hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui, uj]
      hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj]
      hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, ui]
      hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301, hRat, uj]
      hwi := by simp [mkUnshiftedBndSpec, hRat]
      hwj := by simp [mkUnshiftedBndSpec, hRat] }
  have hCert := hBK2 slot hSlotLt
  dsimp only at hKeyEq
  rw [hKeyEq] at hCert
  exact dualCutBoundaryWeight_le_of_shiftedBndKey D hU hEar W _ _ hden A hCert

/-- Exact pointwise footprint cancellation (`excisedPsiCoeff ≤ 0`) for BOTH
`psiMode = 0` (`w = 0`) and `psiMode = 3` (`cutEp` opposite-sign endpoints). -/
theorem k301_excisedPsi_nonpos_of_endpoints
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (kEar : Fin D.B)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hLeft : W.wR (ownerPrev D (ownerPrev D kEar)) + wCutL ≤ 0)
    (hRight : W.wL (D.boundary.next kEar) + wCutR ≤ 0)
    (hOther : ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
      W.wL k + W.wR (ownerPrev D k) ≤ 0) :
    ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0 := by
  intro k hk
  unfold excisedPsiCoeff
  by_cases h1 : k = ownerPrev D kEar
  · rw [ite_eq_left h1, h1]; linarith
  · by_cases h2 : k = D.boundary.next kEar
    · rw [ite_eq_right h1, ite_eq_left h2, h2]; linarith
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact hOther k hk h1 h2

/-- **Full-Complex Role-Ledger Telescoping Witness (`e1 = 0`, covers BOTH `.cleanOrd` & `.singleCap`)**:
reduces `CyclicDPTableTelescoping` purely to a `BndTable301` role assignment whose
`FaceKey`/`BndKeyInt` slots permute `allTableFaceIdxs`/`allTableBndIdxs` with matching
integer `piAngleNum` balance. -/
structure K301FullRoleLedger
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (tb : BndTable301) (fKeys : Array FaceKey) (bKeys : Array BndKeyInt) : Type where
  hDenEq : cert.den = tb.den
  hDenPos : 0 < tb.den
  vRole : Fin D.m → V301
  lxInt : Fin D.m × Fin D.m → Int
  leInt : Fin D.m × Fin D.m → Int
  hlxAnti : ∀ e, lxInt e.swap = -lxInt e
  hleAnti : ∀ e, leInt e.swap = -leInt e
  faceSlot : D.Face → Nat
  bndSlot : Fin D.B → Nat
  faceGauge : D.Face → Int
  hFaceAlign : ∀ f : D.Face,
    faceSlot f < cert.faceBounds.size ∧
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      faceGauge f = min (tb.pv (vRole v0)) (min (tb.pv (vRole v1)) (tb.pv (vRole v2))) ∧
      let e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v1, v2), leInt (v1, v2)) else (lxInt (v2, v1), leInt (v2, v1))
      let e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v2, v0), leInt (v2, v0)) else (lxInt (v0, v2), leInt (v0, v2))
      let e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v0, v1), leInt (v0, v1)) else (lxInt (v1, v0), leInt (v1, v0))
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (tb.pv (vRole v0) - faceGauge f, e0.1, e0.2)
                  (tb.pv (vRole v1) - faceGauge f, e1.1, e1.2)
                  (tb.pv (vRole v2) - faceGauge f, e2.1, e2.2)
      fKeys.getD (faceSlot f) default = ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
  hBndAlign : ∀ k : Fin D.B,
    bndSlot k < cert.bndBounds.size ∧
    let ui := D.boundary.owner k
    let uj := D.boundary.owner (D.boundary.next k)
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    bKeys.getD (bndSlot k) default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0, 0, 0, false⟩
  hFacePerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
    (allTableFaceIdxs cert cycleSteps 0)
  hBndPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
    (allTableBndIdxs cert cycleSteps 0)
  hPiInt :
    -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (vRole v))) +
      (∑ f : D.Face, faceGauge f) +
      (∑ k : Fin D.B, -(min (tb.pv (vRole (D.boundary.owner k)))
                            (tb.pv (vRole (D.boundary.owner (D.boundary.next k)))))) ≤
    allTablePiAngleNum cert cycleSteps 0

/-- **Full-Complex Role-Ledger → `CyclicDPTableTelescoping` Theorem**! -/
theorem cyclicDP_telescoping_of_roleLedger_full
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge}
    {tb : BndTable301} {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    (hFK2 : ∀ idx < cert.faceBounds.size,
      K2FaceCert (faceSpecOfKey (fKeys.getD idx default)) (cert.faceBounds.getD idx 0))
    (hBK2 : ∀ idx < cert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (cert.bndBounds.getD idx 0))
    (L : K301FullRoleLedger D cert cycleSteps tb fKeys bKeys) :
    CyclicDPTableTelescoping cert cycleSteps 0 := by
  let W := buildGlobalDualWeights301 D tb L.vRole L.lxInt L.leInt L.hlxAnti L.hleAnti
    (fun _ => 0) (fun _ => 0)
  let faceShift : D.Face → ℝ := fun f => (L.faceGauge f : ℝ) / (tb.den : ℝ)
  let bndShift : Fin D.B → ℝ := fun k =>
    ((-(min (tb.pv (L.vRole (D.boundary.owner k)))
            (tb.pv (L.vRole (D.boundary.owner (D.boundary.next k))))) : Int) : ℝ) / (tb.den : ℝ)
  refine k301_fullComplex_telescoping_of_gaugeShifted D hT W
    (fun k => by simp [W, buildGlobalDualWeights301])
    L.faceSlot L.bndSlot faceShift bndShift ?_ ?_ L.hFacePerm L.hBndPerm ?_
  · intro f
    obtain ⟨hLt, v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hGauge, hKey⟩ := L.hFaceAlign f
    have hb := faceKey_bound_of_role301 D hT.1 tb L.hDenPos L.vRole L.lxInt L.leInt
      L.hlxAnti L.hleAnti (fun _ => 0) (fun _ => 0) f v0 v1 v2 h01 h12 h02 hv0 hv1 hv2
      rfl rfl rfl hLt hFK2 (by simpa [← hGauge] using hKey)
    simpa [W, faceShift, hGauge] using hb
  · intro k
    obtain ⟨hLt, hKey⟩ := L.hBndAlign k
    exact bndKey_bound_of_role301 D hT.1 tb L.hDenPos L.vRole L.lxInt L.leInt
      L.hlxAnti L.hleAnti (fun _ => 0) (fun _ => 0) k hLt hBK2 hKey
  · have hDenPosR : (0 : ℝ) < (tb.den : ℝ) := by exact_mod_cast L.hDenPos
    rw [L.hDenEq]
    have hLhs :
        -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
          (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) =
        ((-(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (L.vRole v))) +
          (∑ f : D.Face, L.faceGauge f) +
          (∑ k : Fin D.B, -(min (tb.pv (L.vRole (D.boundary.owner k)))
                                (tb.pv (L.vRole (D.boundary.owner (D.boundary.next k)))))) : Int) : ℝ) /
          (tb.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights301, faceShift, bndShift]
      simp only [← Finset.sum_div, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_sum]
      ring
    rw [hLhs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast L.hPiInt) hDenPosR.le

/-- **Excised-Ear (`e1 = 1`) Role-Ledger Telescoping Witness**:
handles BOTH `psiMode = 0` and `psiMode = 3` (`cutEp`) with automatic footprint
cancellation via `k301_excisedPsi_nonpos_of_endpoints`. -/
structure K301ExcisedRoleLedger
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (tb : BndTable301) (fKeys : Array FaceKey) (bKeys : Array BndKeyInt) : Type where
  hDenEq : cert.den = tb.den
  hDenPos : 0 < tb.den
  vRole : Fin D.m → V301
  lxInt : Fin D.m × Fin D.m → Int
  leInt : Fin D.m × Fin D.m → Int
  hlxAnti : ∀ e, lxInt e.swap = -lxInt e
  hleAnti : ∀ e, leInt e.swap = -leInt e
  wLInt : Fin D.B → Int
  wRInt : Fin D.B → Int
  wCutLInt : Int
  wCutRInt : Int
  hPsiLeft : wRInt (ownerPrev D (ownerPrev D kEar)) + wCutLInt ≤ 0
  hPsiRight : wLInt (D.boundary.next kEar) + wCutRInt ≤ 0
  hPsiOther : ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
    wLInt k + wRInt (ownerPrev D k) ≤ 0
  faceSlot : D.Face → Nat
  bndSlot : Fin D.B → Nat
  cutSlot : Nat
  faceGauge : D.Face → Int
  hFaceAlign : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
    faceSlot f < cert.faceBounds.size ∧
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      faceGauge f = min (tb.pv (vRole v0)) (min (tb.pv (vRole v1)) (tb.pv (vRole v2))) ∧
      let e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v1, v2), leInt (v1, v2)) else (lxInt (v2, v1), leInt (v2, v1))
      let e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v2, v0), leInt (v2, v0)) else (lxInt (v0, v2), leInt (v0, v2))
      let e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f)
                then (lxInt (v0, v1), leInt (v0, v1)) else (lxInt (v1, v0), leInt (v1, v0))
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (tb.pv (vRole v0) - faceGauge f, e0.1, e0.2)
                  (tb.pv (vRole v1) - faceGauge f, e1.1, e1.2)
                  (tb.pv (vRole v2) - faceGauge f, e2.1, e2.2)
      fKeys.getD (faceSlot f) default = ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
  hBndAlign : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
    bndSlot k < cert.bndBounds.size ∧
    let ui := D.boundary.owner k
    let uj := D.boundary.owner (D.boundary.next k)
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    bKeys.getD (bndSlot k) default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
       wLInt k, wRInt k, false⟩
  hCutAlign :
    cutSlot < cert.bndBounds.size ∧
    let ui := D.boundary.owner (ownerPrev D kEar)
    let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    bKeys.getD cutSlot default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
       wCutLInt, wCutRInt, true⟩
  hFacePerm :
    (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps 0)
  hBndPerm :
    (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps 0)
  hPiInt :
    -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (vRole v))) +
      (∑ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar), faceGauge f) +
      (∑ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
        -(min (tb.pv (vRole (D.boundary.owner k)))
              (tb.pv (vRole (D.boundary.owner (D.boundary.next k)))))) +
      -(min (tb.pv (vRole (D.boundary.owner (ownerPrev D kEar))))
            (tb.pv (vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) ≤
    allTablePiAngleNum cert cycleSteps 0

/-- **Excised-Ear Role-Ledger → `CyclicDPTableTelescoping` Theorem**! -/
theorem cyclicDP_telescoping_of_roleLedger_e1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge}
    {kEar : Fin D.B} {hEar : isRawOOOEars D kEar}
    {tb : BndTable301} {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    (hFK2 : ∀ idx < cert.faceBounds.size,
      K2FaceCert (faceSpecOfKey (fKeys.getD idx default)) (cert.faceBounds.getD idx 0))
    (hBK2 : ∀ idx < cert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (cert.bndBounds.getD idx 0))
    (L : K301ExcisedRoleLedger D cert cycleSteps kEar hEar tb fKeys bKeys) :
    CyclicDPTableTelescoping cert cycleSteps 0 := by
  let W := buildGlobalDualWeights301 D tb L.vRole L.lxInt L.leInt L.hlxAnti L.hleAnti
    L.wLInt L.wRInt
  have hDenPosR : (0 : ℝ) < (tb.den : ℝ) := by exact_mod_cast L.hDenPos
  let faceShift : D.Face → ℝ := fun f => (L.faceGauge f : ℝ) / (tb.den : ℝ)
  let bndShift : Fin D.B → ℝ := fun k =>
    ((-(min (tb.pv (L.vRole (D.boundary.owner k)))
            (tb.pv (L.vRole (D.boundary.owner (D.boundary.next k))))) : Int) : ℝ) / (tb.den : ℝ)
  let cutShift : ℝ :=
    ((-(min (tb.pv (L.vRole (D.boundary.owner (ownerPrev D kEar))))
            (tb.pv (L.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) : Int) : ℝ) /
      (tb.den : ℝ)
  refine k301_excisedEar_telescoping_of_gaugeShifted D hT kEar hEar W
    ((L.wCutLInt : ℝ) / (tb.den : ℝ)) ((L.wCutRInt : ℝ) / (tb.den : ℝ))
    (k301_excisedPsi_nonpos_of_endpoints D kEar W _ _
      (by
        dsimp only [W, buildGlobalDualWeights301]
        rw [← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast L.hPsiLeft) hDenPosR.le)
      (by
        dsimp only [W, buildGlobalDualWeights301]
        rw [← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast L.hPsiRight) hDenPosR.le)
      (fun k hk1 hk2 hk3 => by
        dsimp only [W, buildGlobalDualWeights301]
        rw [← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast L.hPsiOther k hk1 hk2 hk3) hDenPosR.le))
    L.faceSlot L.bndSlot L.cutSlot faceShift bndShift cutShift ?_ ?_ ?_ L.hFacePerm L.hBndPerm ?_
  · intro f hf
    obtain ⟨hLt, v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hGauge, hKey⟩ := L.hFaceAlign f hf
    have hb := faceKey_bound_of_role301 D hT.1 tb L.hDenPos L.vRole L.lxInt L.leInt
      L.hlxAnti L.hleAnti L.wLInt L.wRInt f v0 v1 v2 h01 h12 h02 hv0 hv1 hv2
      rfl rfl rfl hLt hFK2 (by simpa [← hGauge] using hKey)
    simpa [W, faceShift, hGauge] using hb
  · intro k hk
    obtain ⟨hLt, hKey⟩ := L.hBndAlign k hk
    exact bndKey_bound_of_role301 D hT.1 tb L.hDenPos L.vRole L.lxInt L.leInt
      L.hlxAnti L.hleAnti L.wLInt L.wRInt k hLt hBK2 hKey
  · obtain ⟨hLt, hKey⟩ := L.hCutAlign
    exact cutKey_bound_of_role301 D hT.1 hEar tb L.hDenPos L.vRole L.lxInt L.leInt
      L.hlxAnti L.hleAnti L.wLInt L.wRInt L.wCutLInt L.wCutRInt hLt hBK2 hKey
  · rw [L.hDenEq]
    have hLhs :
        -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
          (∑ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar), faceShift f) +
          (∑ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar), bndShift k) +
          cutShift =
        ((-(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (L.vRole v))) +
          (∑ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar), L.faceGauge f) +
          (∑ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
            -(min (tb.pv (L.vRole (D.boundary.owner k)))
                  (tb.pv (L.vRole (D.boundary.owner (D.boundary.next k)))))) +
          -(min (tb.pv (L.vRole (D.boundary.owner (ownerPrev D kEar))))
                (tb.pv (L.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) : Int) : ℝ) /
          (tb.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights301, faceShift, bndShift, cutShift]
      simp only [← Finset.sum_div, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_sum]
      ring
    rw [hLhs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast L.hPiInt) hDenPosR.le

/-! ## Section 4: Master Native `CyclicDP` (`45` `k301` Bundles) Cell Closure -/

/-- **Unified Native `CyclicDP` (`k301`) Cell Witness on Raw `D`**:
discharges `WordMatchesDPFilter` automatically for all 3 modes (`.cleanOrd`,
`.singleCap`, `.excisedEar`) and accepts either a direct `CyclicDPTableTelescoping`
proof OR a `K301FullRoleLedger` / `K301ExcisedRoleLedger`. -/
inductive NativeCyclicDPCellWitness
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (cert : K301FullCert) (skIdx : Nat) : Prop where
  | cleanOrd
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hClean : oooBoundaryEdges D = ∅)
      (hB : D.B = cert.B)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (hHShell : (cert.skels.getD skIdx default).hShell =
        canonicalDihedralHShell D hT ha0 hK skShift mirror)
      (hEarTips : checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true)
      (hMaxCore : maxFanDegree D ≤ cert.gmc)
      (hTipLe : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt)
      (hGBounds : ∀ (idx lo hi : Nat), (idx, lo, hi) ∈ cert.gBounds →
        lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        ¬ ∃ i < (cert.skels.getD skIdx default).K,
          (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
          (canonicalDihedralWord D hT ha0 hK skShift mirror).getD
            ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD
            ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 3)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
        (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
        it.skIdx = skIdx →
        let sk := cert.skels.getD skIdx default
        let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
          | some (_, fu, _, _) => fu | none => 0
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt
              (canonicalDihedralWord D hT ha0 (hK.trans hv.hK.symm)
                (dpShift sk.K fu0 skShift mirror) mirror) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0)
  | singleCap
      (hC2Ne : cert.c2Flag ≠ 0)
      (hClean : oooBoundaryEdges D = ∅)
      (hNoEars : (cert.skels.getD skIdx default).ears = #[])
      (hB : D.B = cert.B)
      (hKFull : shellCount D = (cert.skels.getD skIdx default).K + 2)
      (shift : Nat) (mirror : Bool)
      (capIdx : Nat) (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD
          (if t ≤ capIdx then t else t + 2) 0 ≤ cert.gmc)
      (hTipALe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0 ≤ cert.gmt)
      (hTipBLe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0 ≤ cert.gmt)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
        K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
        it.skIdx = skIdx →
        let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
            ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
            (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) 0)
  | excisedEar
      (hE1Ne : cert.e1Flag ≠ 0)
      (kEar : Fin D.B) (hEar : isSingleEar D kEar)
      (hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar})
      (hB : D.B = cert.B)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
      (rCut : Nat)
      (hrCut : rCut < (excisedEarWord
        (canonicalDihedralWord D hT ha0 hK
          (dpShift (cert.skels.getD skIdx default).K
            (match (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).ears[0]? with
             | some (_, fu, _, _) => fu | none => 0)
            skShift mirror)
          mirror) tCut).getD tCut 0)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (excisedEarWord
          (canonicalDihedralWord D hT ha0 hK
            (dpShift (cert.skels.getD skIdx default).K
              (match (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).ears[0]? with
               | some (_, fu, _, _) => fu | none => 0)
              skShift mirror)
            mirror) tCut).getD t 0 ≤ cert.gmc)
      (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let meta_ := mkSkelMeta301 sk cert.modeId
        let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
        let i := (fu0 + t) % sk.K
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) tCut
        meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
      (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let meta_ := mkSkelMeta301 sk cert.modeId
        let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
        let i := (fu0 + t) % sk.K
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) tCut
        ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
          lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let sk := cert.skels.getD skIdx default
        let meta_ := mkSkelMeta301 sk cert.modeId
        let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) tCut
        ¬ ∃ t < sk.K,
          w.getD t 0 = 0 ∧ sk.hShell.getD ((fu0 + t) % sk.K) 0 = 3 ∧
          w.getD ((t + 1) % sk.K) 0 = 0 ∧
          sk.hShell.getD ((fu0 + (t + 1) % sk.K) % sk.K) 0 = 3)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
        K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
        it.skIdx = skIdx →
        let sk := cert.skels.getD skIdx default
        let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
          | some (_, fu, _, _) => fu | none => 0
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) tCut
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (k301LocalAt w)
            (buildE1StepTrace true dat.rawCert.filter.psiMode (cert.B - 1)
              (excisedCutPos w tCut rCut)
              ((List.range dat.rawCert.K).map fun t =>
                stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % dat.rawCert.K) 0))) none) 0)

/-- **Master Native `CyclicDP` (`k301`) Cell Closure (`native_cyclicDP_cell_closed`)**:
closes ANY `k301` bundle (`e1 = 0/1`, `c2 = 0/1`, arbitrary `(skShift, mirror)`)
directly from `Bridges.NativeCyclicDP.checkNativePayload payload = true` and
`Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`. -/
theorem native_cyclicDP_cell_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (payload : Payload) (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (w : NativeCyclicDPCellWitness D hT ha0 cert skIdx) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ :=
    native_checkK301FullFromPayload_sound hSound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hPayOnline : checkK301FullFromPayload (toOnlineK2Oracle hSound) payload = true := by
    rwa [← checkNativePayload_eq hSound]
  set sk := cert.skels.getD skIdx default
  cases w with
  | cleanOrd hE1Zero hC2Zero hClean hB hK skShift mirror hHShell hEarTips hMaxCore
      hTipLe hGBounds hNoOrd00 hTel =>
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      have hFilt := wordMatchesDPFilter_k301_cleanOrd D hT ha0 hClean hValid hE1Zero hC2Zero
        hB hK skShift mirror hHShell (checkSkel301EarTips_sound hEarTips)
        hMaxCore hTipLe hGBounds hNoOrd00
      exact cyclicDP_cell_payload_excluded_of_cover D hT ha0 (toOnlineK2Oracle hSound)
        payload hPayOnline hDec hCert hSkLt hWfSk
        (.cleanOrd hE1Zero hClean hK (dpShift sk.K fu0 skShift mirror) mirror hFilt hTel)
  | singleCap hC2Ne hClean hNoEars hB hKFull shift mirror capIdx hCapLt hCoreLe
      hTipALe hTipBLe hTel =>
      let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
      have hFilt := wordMatchesDPFilter_k301_singleCap D hT ha0 hClean hValid hC2Ne hNoEars
        hB hKFull shift mirror capIdx hCapLt hCoreLe hTipALe hTipBLe
      have hGLo0 : (mkItem301Filter cert sk).gLo = 0 := k301_gLo_eq_zero_of_mode hValid.hMode
      exact cyclicDP_cell_payload_excluded_of_cover D hT ha0 (toOnlineK2Oracle hSound)
        payload hPayOnline hDec hCert hSkLt hWfSk
        (.singleCap hC2Ne shift mirror fullWord
          (canonicalDihedralWord_length D hT ha0 hKFull shift mirror)
          (canonicalCapWord_sum_pos D hT ha0 hClean hKFull shift mirror)
          capIdx hCapLt ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipALe⟩
          ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipBLe⟩ hFilt hTel)
  | excisedEar hE1Ne kEar _ hOOO hB hK skShift mirror tCut htCut rCut hrCut
      hCoreLe hTipBounds hGBounds hNoOrd00 hTel =>
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      let sh := dpShift sk.K fu0 skShift mirror
      let w := excisedEarWord (canonicalDihedralWord D hT ha0 hK sh mirror) tCut
      have hWLen : w.length = sk.K :=
        (excisedEarWord_length _ _).trans (canonicalDihedralWord_length D hT ha0 hK sh mirror)
      have hWSum : w.sum = cert.B - 1 := by
        rw [← hB]
        exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK sh mirror htCut
      have h7 := seven_le_boundary D
      have hB03 : 3 ≤ cert.B - 1 := by omega
      have hCutLt : excisedCutPos w tCut rCut < cert.B - 1 := by
        rw [← hWSum]
        have htCut' : tCut < w.length := by rw [hWLen]; exact htCut
        exact excisedCutPos_lt_sum htCut' hrCut
      have hFilt := wordMatchesDPFilter_k301_excisedEar hValid hE1Ne hWLen hWSum
        hCoreLe hTipBounds hGBounds hNoOrd00
      exact cyclicDP_cell_payload_excluded_of_cover D hT ha0 (toOnlineK2Oracle hSound)
        payload hPayOnline hDec hCert hSkLt hWfSk
        (.excisedEar hE1Ne sh mirror w hWLen (cert.B - 1) (excisedCutPos w tCut rCut)
          hB03 hCutLt hWSum hFilt hTel)

/-- **non-unfolding Shard Wrapper for `CyclicDP/Part00..03`**:
extracts `checkNativePayload p = true` in O(1) without unfolding `p` and invokes
`native_cyclicDP_cell_closed`. -/
theorem native_cyclicDP_shard_cell_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {payloads : Array Payload}
    (hShard : payloads.all checkNativePayload = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (w : NativeCyclicDPCellWitness D hT ha0 cert skIdx) :
    False :=
  native_cyclicDP_cell_closed hSound D hT ha0 p
    (extract_cyclicDP_shard_payload hShard i hi heq) hDec hCert hSkLt hWfSk w

/-- **`B = 15` Clean Specialization** auto-discharging `oooBoundaryEdges D = ∅` via
`b15_oooBoundaryEdges_empty`. -/
theorem native_cyclicDP_clean_cell_closed_b15
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB15 : D.B = 15)
    (payload : Payload) (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0) (hCertB : cert.B = 15)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (skShift : Nat) (mirror : Bool)
    (hHShell : (cert.skels.getD skIdx default).hShell =
      canonicalDihedralHShell D hT ha0 hK skShift mirror)
    (hEarTips : checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true)
    (hMaxCore : maxFanDegree D ≤ cert.gmc)
    (hTipLe : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt)
    (hGBounds : ∀ (idx lo hi : Nat), (idx, lo, hi) ∈ cert.gBounds →
      lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ∧
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      ¬ ∃ i < (cert.skels.getD skIdx default).K,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 3)
    (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      let sk := cert.skels.getD skIdx default
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      CyclicDPTableTelescoping dat.rawCert
        (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
          (fun t => k301LocalAt
            (canonicalDihedralWord D hT ha0 (hK.trans hv.hK.symm)
              (dpShift sk.K fu0 skShift mirror) mirror) t)
          (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0) :
    False :=
  native_cyclicDP_cell_closed hSound D hT ha0 payload hPayload hDec hCert hSkLt hWfSk
    (.cleanOrd hE1Zero hC2Zero (b15_oooBoundaryEdges_empty D hT hB15)
      (hB15.trans hCertB.symm) hK skShift mirror hHShell hEarTips hMaxCore
      hTipLe hGBounds hNoOrd00 hTel)

/-- **Arbitrary Raw-Edge Cycle Closure (`native_cyclicDP_rawCycle_closed`)**:
handles ANY concrete emitted raw-edge cycle `e_phys[t] ∈ (buildItem301RawGraph cert sk tb).2.1[t]`
(including non-first `c2` diagonals `diag ∈ {0, 1}` / `(sA, sB)` pairs and non-first `e1`
sub-step cut positions) directly via `K301ItemRawWitness` + `fixed_skeleton_excluded_of_cycleWitness`. -/
theorem native_cyclicDP_rawCycle_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (payload : Payload) (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (hRun : ∀ (i : Fin cert.items.size)
      (rw : K301ItemRawWitness cert (cert.skels.getD skIdx default)
        (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
      cert.items[i].skIdx = skIdx →
      let sk := cert.skels.getD skIdx default
      let mt := cert.mothers.getD cert.items[i].mid default
      let res := buildItem301RawGraph cert sk rw.tb
      let rawCert := mkItem301RawCert cert sk mt cert.items[i] res.1 res.2.1 rw.faceBounds rw.bndBounds
      ∃ (w : K301CycleWitness D rawCert), CyclicDPTableTelescoping rawCert w.cycleSteps 0) :
    False := by
  obtain ⟨data', cert', hDec', hCert', _, hRaw⟩ :=
    native_checkK301FullFromPayload_raw_sound hSound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, hiSk, _, ⟨rw⟩⟩ := hRaw hSkLt
  obtain ⟨w, hTel⟩ := hRun i rw hiSk
  refine fixed_skeleton_excluded_of_cycleWitness (rw.hCheckRaw hWfSk) w fun j hj => ?_
  have hj0 : j = 0 := by
    have hk1 : (mkItem301RawCert cert (cert.skels.getD skIdx default)
      (cert.mothers.getD cert.items[i].mid default) cert.items[i]
      (buildItem301RawGraph cert (cert.skels.getD skIdx default) rw.tb).1
      (buildItem301RawGraph cert (cert.skels.getD skIdx default) rw.tb).2.1
      rw.faceBounds rw.bndBounds).kTables = 1 := rfl
    omega
  subst hj0
  exact hTel

/-- **Coordinate `g_bounds` Group Closure (`4` groups / `17` `k301` bundles)**:
dispatches any legal shell fan word across `ActivePartitionTable.d3GBoundsGroups`
to the covering bundle `bIdx ∈ grp.bundleIdxs` with its `gBounds` constraints satisfied. -/
theorem native_cyclicDP_gBounds_group_closed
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
    False := by
  obtain ⟨bIdx, hbMem, spec, hSpec, hSat⟩ := d3GBounds_word_covered hGrp hGMax hLen hLe hTip
  exact hClose bIdx hbMem spec hSpec hSat

/-! ## Section 5: Computable `PartitionTree` Compatibility, Skeleton Enumeration & Native Dischargers -/

/-! ### 5.1 Computable `DPFilterCompatibleWithObligation` & `PhysLeafWordComplete` Checkers -/

def checkReqOpt (wantOpt : Option Bool) (pred : WordPred)
    (cs : List (WordPred × Bool)) : Bool :=
  match wantOpt with
  | none => true
  | some want => cs.contains (pred, want)

def checkReqHasZeroCompat (dom : DomainSpec) (wantOpt : Option Bool)
    (cs : List (WordPred × Bool)) : Bool :=
  match wantOpt with
  | none => true
  | some want =>
      cs.contains (.hasZero, want) ||
      (!want && dom.regime == .bh) ||
      (want && dom.regime == .z)

/-- Computable verifier certifying `CyclicDP.AutomatonSpec.DPFilterCompatibleWithObligation dom sk ob spec`. -/
def checkDPFilterCompat (dom : DomainSpec) (sk : SkelMeta)
    (ob : LeafObligation) (spec : DPFilterSpec) : Bool :=
  let (loB, hiB) := tightenPosBounds dom sk ob.constraints
  (spec.K == dom.K) &&
  (spec.B0 == dom.B) &&
  (!spec.c2Flag) &&
  decide (spec.gLo ≤ regimeMinG dom.regime) &&
  decide (dom.gMax ≤ spec.gHi) &&
  (List.range dom.K).all (fun i =>
    spec.isOrd.getD i false == (sk.hShell.getD i 0 == 3) &&
    decide (spec.posLo.getD i spec.gLo ≤ loB.getD i 0) &&
    decide (hiB.getD i 0 ≤ spec.posHi.getD i spec.gHi)) &&
  checkReqHasZeroCompat dom spec.reqHasZero ob.constraints &&
  checkReqOpt spec.reqDegS5 .degS5 ob.constraints &&
  checkReqOpt spec.reqNonportZ .hasNonportZ ob.constraints &&
  checkReqOpt spec.reqMaxG2 .br1MaxG2 ob.constraints &&
  checkReqOpt spec.reqNoOrd00 .noOrd00 ob.constraints &&
  checkReqOpt spec.reqNoOrd000 .noOrd000 ob.constraints &&
  spec.exclWords.all (fun w =>
    (w.length == dom.K) &&
    ob.constraints.any fun c =>
      match c with
      | (.wordInSet ws, false) => ws.contains w
      | _ => false)

theorem checkDPFilterCompat_sound {dom : DomainSpec} {sk : SkelMeta}
    {ob : LeafObligation} {spec : DPFilterSpec}
    (h : checkDPFilterCompat dom sk ob spec = true) :
    DPFilterCompatibleWithObligation dom sk ob spec := by
  unfold checkDPFilterCompat at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hB0⟩, hC2⟩, hGLo⟩, hGHi⟩, hPosAll⟩, hHZ⟩, hD5⟩, hNPZ⟩, hMG2⟩, h00⟩, h000⟩, hExcl⟩
  have hReqAux : ∀ (o : Option Bool) (p : WordPred),
      checkReqOpt o p ob.constraints = true →
      ∀ want, o = some want → (p, want) ∈ ob.constraints := by
    intro o p hc want hw
    rw [hw] at hc
    exact List.contains_iff_mem.mp hc
  refine
    { hK := hK
      hB0 := hB0
      hC2False := hC2
      hGLo := hGLo
      hGHi := hGHi
      hIsOrd := fun i hi => (hPosAll i hi).1.1
      hPosLo := fun i hi => (hPosAll i hi).1.2
      hPosHi := fun i hi => (hPosAll i hi).2
      hReqHasZero := fun want hw => by
        rw [hw] at hHZ
        unfold checkReqHasZeroCompat at hHZ
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          List.contains_iff_mem] at hHZ
        rcases hHZ with (hm | ⟨hf, hbh⟩) | ⟨ht, hz⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl ⟨hf, hbh⟩)
        · exact Or.inr (Or.inr ⟨ht, hz⟩)
      hReqDegS5 := hReqAux _ _ hD5
      hReqNonportZ := hReqAux _ _ hNPZ
      hReqMaxG2 := hReqAux _ _ hMG2
      hReqNoOrd00 := hReqAux _ _ h00
      hReqNoOrd000 := hReqAux _ _ h000
      hExcl := fun w hw => by
        have h1 := hExcl w hw
        refine ⟨h1.1, ?_⟩
        obtain ⟨c, hcMem, hcOk⟩ := List.any_eq_true.mp h1.2
        cases c with
        | mk pr b =>
          cases pr with
          | wordInSet ws =>
            cases b
            · exact ⟨ws, hcMem, List.contains_iff_mem.mp hcOk⟩
            · simp at hcOk
          | _ => simp at hcOk }

/-- Computable verifier certifying `CyclicDP.AutomatonSpec.PhysLeafWordComplete cert sid word k1Faces`. -/
def checkPhysLeafWordComplete (cert : PhysLeafCert)
    (sid : Nat) (word : List Nat) (k1Faces : Array TriFace) : Bool :=
  (List.range cert.words.size).any fun wi =>
    let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    (tri.sid == sid) &&
    (tri.word == word) &&
    checkPhysTriEdgeIncidence tri &&
    checkPhysTriMatchesK1Faces tri k1Faces

theorem checkPhysLeafWordComplete_sound {cert : PhysLeafCert}
    {sid : Nat} {word : List Nat} {k1Faces : Array TriFace}
    (h : checkPhysLeafWordComplete cert sid word k1Faces = true) :
    PhysLeafWordComplete cert sid word k1Faces := by
  unfold checkPhysLeafWordComplete at h
  obtain ⟨wi, hwi, hOk⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hwi
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  exact ⟨wi, hwi, hOk.1.1.1, hOk.1.1.2, hOk.1.2, hOk.2⟩

/-- Instantiate `PhysLeafK2Valid cert` directly from `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`
and concrete online K2 evaluations of `physTriFaceSpec` / `physTriBndSpec`. -/
theorem physLeafK2Valid_of_nativeOnlineK2 (hSound : VoronoiK2OnlineUbSound)
    {cert : PhysLeafCert} (tolFace tolBnd : Int)
    (hEval : ∀ (pvecs : Array (Array Int)), DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs cert = some pvecs →
      ∀ (wi : Nat), wi < cert.words.size →
        let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD wi #[]
        (∀ fi < tri.faces.size,
          ∃ (v : Int) (fb : Bool),
            NativeKernel.VoronoiK2.evalFaceUpperOnline
              (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.toNKFaceSpec
                (physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[]))) tolFace =
              some (v, fb) ∧
            v ≤ cert.faceBounds.getD (tri.faceBoundIdxs.getD fi 0) 0) ∧
        (∀ j < tri.B,
          ∃ (v : Int) (fb : Bool),
            NativeKernel.VoronoiK2.evalBoundaryUpperOnline
              (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.toNKBoundarySpec
                (physTriBndSpec cert.den tri pvec j)) tolBnd =
              some (v, fb) ∧
            v ≤ cert.bndBounds.getD (tri.bndBoundIdxs.getD j 0) 0)) :
    PhysLeafK2Valid cert := by
  intro pvecs hpv wi hwi
  obtain ⟨hF, hB⟩ := hEval pvecs hpv wi hwi
  refine ⟨fun fi hfi => ?_, fun j hj => ?_⟩
  · obtain ⟨v, fb, hev, hle⟩ := hF fi hfi
    refine ⟨Or.inl rfl, fun hdom => (hSound.face_sound _ _ _ _ hev hdom).trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le
  · obtain ⟨v, fb, hev, hle⟩ := hB j hj
    let spB := physTriBndSpec cert.den
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) (pvecs.getD wi #[]) j
    have hQ : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 spB :=
      DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.physTriBndSpec_atScaleU30 cert.den
        (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) (pvecs.getD wi #[]) j
    refine ⟨hQ, fun hdom => (hSound.bnd_sound (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.toNKBoundarySpec spB)
        tolBnd v fb hQ hev hdom).trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le

/-! ### 5.2 Skeleton Catalog Lookup & `ActivePartitionTable.skeletonPartitionTable` Dispatch -/

/-- Lookup a skeleton metadata entry by `sid` in a decoded `PartitionTreeBundle`. -/
def findSkelBySid (skels : Array SkelMeta) (sid : Nat) : Option SkelMeta :=
  skels.toList.find? (fun sk => sk.sid == sid)

theorem findSkelBySid_mem {skels : Array SkelMeta} {sid : Nat} {sk : SkelMeta}
    (h : findSkelBySid skels sid = some sk) :
    sk ∈ skels.toList ∧ sk.sid = sid := by
  have hs := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hs⟩

/-- Computable dihedral alignment check comparing `sk.hShell` against `hPhys` at `(shift, mirror)`. -/
def checkHShellDihedralEq (hSk hPhys : Array Nat) (shift : Nat) (mirror : Bool) : Bool :=
  let K := hPhys.size
  (hSk.size == K) &&
  (0 < K) &&
  (List.range K).all fun t =>
    let idx := if mirror then (shift % K + K - t) % K else (shift + t) % K
    hSk.getD t 0 == hPhys.getD idx 0

theorem checkHShellDihedralEq_sound
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) {hSk : Array Nat} {shift : Nat} {mirror : Bool}
    (h : checkHShellDihedralEq hSk
      (canonicalDihedralHShell D hT ha0 hK 0 false) shift mirror = true) :
    hSk = canonicalDihedralHShell D hT ha0 hK shift mirror := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hSz0 : (canonicalDihedralHShell D hT ha0 hK 0 false).size = K := by
    simp [canonicalDihedralHShell, extractedHShell]
  have hSz1 : (canonicalDihedralHShell D hT ha0 hK shift mirror).size = K := by
    simp [canonicalDihedralHShell, extractedHShell]
  unfold checkHShellDihedralEq at h
  rw [hSz0] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  apply Array.ext (h.1.1.trans hSz1.symm)
  intro t ht1 ht2
  have htK : t < K := by omega
  have heq := h.2 t htK
  have hgetSk : hSk.getD t 0 = hSk[t]'ht1 := by simp [Array.getD, ht1]
  have hidxLt : (if mirror then (shift % K + K - t) % K else (shift + t) % K) < K := by
    cases mirror <;> exact Nat.mod_lt _ hKPos
  rw [hgetSk] at heq
  rw [heq, canonicalDihedralHShell_getD D hT ha0 hK 0 false hidxLt]
  have hgetTarget : (canonicalDihedralHShell D hT ha0 hK shift mirror)[t]'ht2 =
      (canonicalDihedralHShell D hT ha0 hK shift mirror).getD t 0 := by
    simp [Array.getD, ht2]
  rw [hgetTarget, canonicalDihedralHShell_getD D hT ha0 hK shift mirror htK]
  congr 1
  unfold canonicalDihedralRing dihedralShellRing dihedralShellIdx
  congr 1
  apply Fin.ext
  cases mirror <;> simp

/-- Structured skeleton-catalog match for a `PartitionTreeBundle`, automatically
supplying `(shift, mirror, sk, hskMem, hSidInDom, hHShell, hEarSpec)` from `findSkelBySid`
and `checkBundleSkelsMeta b = true`. -/
structure SkelCatalogMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (b : PartitionTreeBundle) (hK : shellCount D = b.dom.K) : Type where
  sid : Nat
  sk : SkelMeta
  hFind : findSkelBySid b.skels sid = some sk
  hSidInDom : sid ∈ b.dom.sids
  shift : Nat
  mirror : Bool
  hHShell : sk.hShell = canonicalDihedralHShell D hT ha0 hK shift mirror

def SkelCatalogMatch.ofCheckDihedral
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {b : PartitionTreeBundle} {hK : shellCount D = b.dom.K}
    (sid : Nat) (sk : SkelMeta) (hFind : findSkelBySid b.skels sid = some sk)
    (hSidInDom : sid ∈ b.dom.sids) (shift : Nat) (mirror : Bool)
    (hChk : checkHShellDihedralEq sk.hShell
      (canonicalDihedralHShell D hT ha0 hK 0 false) shift mirror = true) :
    SkelCatalogMatch D hT ha0 b hK :=
  ⟨sid, sk, hFind, hSidInDom, shift, mirror,
    checkHShellDihedralEq_sound D hT ha0 hK hChk⟩

/-- **Automatic `13`-Cell Skeleton-Range Dispatch (`ActivePartitionTable.skeletonPartitionTable`)**:
for ANY of the `13` skeleton-partitioned `d = 3..5` cells (`50`, `320`, `1273`, `38`,
`187`, `7`, `28` skeletons) and ANY skeleton index `sid < sp.totalSkels`, locates the
exact owning bundle `(bundleIdx, ranges)` covering `sid`. -/
theorem activePartition_skelRange_dispatch
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels) :
    ∃ part ∈ sp.parts, ∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2 := by
  have hOk := List.all_eq_true.mp skeletonPartitions_all13_exact_ok.2 sp hSp
  obtain ⟨rs, hrsMem, r, hrMem, h1, h2⟩ := checkExactNatRangePartition_sound hOk sid hSid
  rw [List.mem_map] at hrsMem
  obtain ⟨part, hPartMem, rfl⟩ := hrsMem
  exact ⟨part, hPartMem, r, hrMem, h1, h2⟩

/-! ### 5.3 Native `PartitionTree` Leaf Dischargers (`Active`, `PhysLeaf`, `Cand`, `K5`) -/

/-- Exact native `PartitionTree` payload checker predicate matching `Certificates/PartitionTree`. -/
def checkNativePTreePayload (p : Payload) : Bool :=
  match p.decode with
  | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
  | none => false

/-- Exact native `PhysLeaf` payload checker predicate matching `Certificates/PartitionTree`. -/
def checkNativePhysLeafPayload (p : Payload) : Bool :=
  match p.decode with
  | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
  | none => false

/-- Exact native `Hermitian` payload checker predicate matching `Certificates/GlobalOracle`. -/
def checkNativeHermitianPayload (p : Payload) : Bool :=
  match p.decode with
  | some arr =>
    (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
  | none => false

/-- Exact native `Schur-RLT` payload checker predicate matching `Certificates/GlobalOracle`. -/
def checkNativeSchurPayload (p : Payload) : Bool :=
  match p.decode with
  | some arr =>
    (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable arr).isSome
  | none => false

/-- **Native `PartitionTree` Active-Leaf Discharge**:
accepts a native `k301` payload (`checkNativePayload` + `VoronoiK2OnlineUbSound` +
computable `checkDPFilterCompat`), a native `PhysLeaf` payload (`checkNativePhysLeafPayload` +
computable `checkPhysLeafWordComplete` + `PhysLeafK2Valid`), or a multi-table `FixedSkeletonDPCert`. -/
inductive NativePTActiveDischarge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool) : Prop where
  | ofNativeK301Payload
      (hSound : VoronoiK2OnlineUbSound)
      (payload : Payload) (hPayload : checkNativePayload payload = true)
      (data : Array Int) (hDec : payload.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hE1Zero : cert.e1Flag = 0)
      (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
      (hSkK : (cert.skels.getD skIdx default).K = dom.K)
      (hCompat : checkDPFilterCompat dom sk ob
        (mkItem301Filter cert (cert.skels.getD skIdx default)) = true)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
        (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
        it.skIdx = skIdx →
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt
              (canonicalDihedralWord D hT ha0 ((hK.trans hSkK.symm).trans hv.hK.symm) shift mirror) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0)
  | ofNativePhysLeafPayload
      (payload : Payload) (hChk : checkNativePhysLeafPayload payload = true)
      (cert : PhysLeafCert) (hDec : decodePhysLeafBundleFromPayload payload = some cert)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (hComplete : checkPhysLeafWordComplete cert sk.sid
        (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true)
      (hK2Valid : PhysLeafK2Valid cert)
  | ofFixedSkeletonDPCert
      (cert : FixedSkeletonDPCert) (hchk : checkFixedSkeletonDP cert = true)
      (hCertK : cert.K = dom.K) (hE1False : cert.filter.e1Flag = false)
      (localCode : K301LocalState → Nat)
      (termSpec : Nat → K301LocalState → K301LocalState →
        Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
      (hComplete : K301TransitionComplete cert localCode termSpec)
      (hCompat : checkDPFilterCompat dom sk ob cert.filter = true)
      (hTel : ∀ j < cert.kTables,
        CyclicDPTableTelescoping cert
          (buildK301CycleSteps cert localCode termSpec
            (fun t => k301LocalAt
              (canonicalDihedralWord D hT ha0 (hK.trans hCertK.symm) shift mirror) t)
            (buildE1StepTrace false cert.filter.psiMode 0 0 []) none) j)

theorem NativePTActiveDischarge.toPayloadDischarge
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    {dom : DomainSpec} {sk : SkelMeta} {ob : LeafObligation}
    {hK : shellCount D = dom.K} {shift : Nat} {mirror : Bool}
    (h : NativePTActiveDischarge D hT ha0 hClean dom sk ob hK shift mirror) :
    PartitionTreeActivePayloadDischarge D hT ha0 hClean dom sk ob hK shift mirror := by
  cases h with
  | ofNativeK301Payload hSound payload hPayload data hDec cert hCert skIdx hSkLt
      hE1Zero hWfSk hSkK hCompat hTel =>
      exact .ofK301Payload (toOnlineK2Oracle hSound) payload
        (by rwa [← checkNativePayload_eq hSound]) data hDec cert hCert skIdx hSkLt
        hE1Zero hWfSk hSkK (checkDPFilterCompat_sound hCompat) hTel
  | ofNativePhysLeafPayload payload hChk cert hDec hN hB hComplete hK2Valid =>
      have hAux : checkPhysLeafBundleFromPayload payload = true := by
        change DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload payload = true
        rwa [← nk_checkPhysLeafPayload_eq payload]
      exact .ofPhysLeafPayload payload hAux cert hDec hN hB
        (checkPhysLeafWordComplete_sound hComplete) hK2Valid
  | ofFixedSkeletonDPCert cert hchk hCertK hE1False localCode termSpec hComplete hCompat hTel =>
      exact .ofFixedSkeletonDPCert cert hchk hCertK hE1False localCode termSpec
        hComplete (checkDPFilterCompat_sound hCompat) hTel

/-- **Native `CAND`-Leaf Discharge**:
supports direct `Frontend.CandidateExit` embedding (`checkFacesEdgesInCandidateLeafIso`),
word-set completeness (`CandWordSetComplete`), or direct `MatchesCandidateLeaf D hB k`. -/
inductive NativeCandDischarge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : Prop where
  | ofK1Iso
      (hm : D.m = 30) (hB : D.B = 16)
      (k : Fin 21) (candShift : Nat) (isoMap isoInv : Array Nat)
      (hIso : checkFacesEdgesInCandidateLeafIso k
        (canonicalK1Faces D hT ha0) candShift isoMap isoInv = true)
  | ofWordSetComplete
      {ws : List (List Nat)} (hm : D.m = 30) (hB : D.B = 16)
      (hMem : canonicalShellWord D hT ha0 ∈ ws)
      (hComp : CandWordSetComplete D.B (shellCount D) (canonicalCentralTriFaces D hT ha0) ws)
  | ofMatchesCandidateLeaf
      (hB : D.B = 16) (k : Fin 21) (hMatch : MatchesCandidateLeaf D hB k)

theorem NativeCandDischarge.excluded
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hClean : oooBoundaryEdges D = ∅)
    (h : NativeCandDischarge D hT ha0) : False := by
  cases h with
  | ofK1Iso hm hB k candShift isoMap isoInv hIso =>
      exact CandLeafPayloadDischarge.excluded hClean
        ⟨hm, hB, k, candShift, isoMap, isoInv, hIso⟩
  | ofWordSetComplete hm hB hMem hComp =>
      exact CandLeafPayloadDischarge.excluded hClean
        (CandLeafPayloadDischarge.ofWordSetComplete hm hB hMem hComp)
  | ofMatchesCandidateLeaf hB k hMatch =>
      exact candidate_leaf_excluded k D hB hMatch

/-- **Native `K5` (`Hermitian` / `Schur-RLT`) Leaf Discharge**:
directly consumes `GlobalOracle`'s native Hermitian/Schur payload checks
(`checkNativeHermitianPayload`, `checkNativeSchurPayload`) with `Bridges.NativeAuxGlobal.nkIvOps`
and `nkIvOps_sound` wired automatically. -/
inductive NativeK5Discharge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) : Prop where
  | ofNativeHermitianK1
      (payload : Payload) (hNative : checkNativeHermitianPayload payload = true)
      (certs : Array HermitianCert) (hDec : decodeHermitianPayload payload = some certs)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : upperRadius ≤ (cert.U : ℝ))
      (hFaces : cert.k1Faces = canonicalK1Faces D hT ha0)
  | ofNativeHermitianIso
      (payload : Payload) (hNative : checkNativeHermitianPayload payload = true)
      (certs : Array HermitianCert) (hDec : decodeHermitianPayload payload = some certs)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : upperRadius ≤ (cert.U : ℝ))
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hIso : checkK1FaceIso cert.n cert.B
        (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true)
  | ofNativeSchurK1
      (payload : Payload) (hNative : checkNativeSchurPayload payload = true)
      (certs : Array SchurRLTCert) (hDec : decodeSchurPayload payload = some certs)
      (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : upperRadius ≤ (cert.U : ℝ))
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hIso : checkK1FaceIso cert.n cert.B
        (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true)

theorem NativeK5Discharge.toPayloadDischarge
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    (h : NativeK5Discharge D hT ha0 hClean) :
    K5PayloadLeafDischarge nkIvOps D hT ha0 hClean := by
  cases h with
  | ofNativeHermitianK1 payload hNative certs hDec cert hMem hN hB hU hFaces =>
      obtain ⟨certs', cnt, hDec', hChk, _, _, _⟩ := nk_hermitian_payload_sound payload hNative
      rw [hDec] at hDec'; cases hDec'
      exact K5PayloadLeafDischarge.ofHermitianK1Payload_of_upperRadius
        payload certs cnt hDec hChk cert hMem hN hB hU hFaces
  | ofNativeHermitianIso payload hNative certs hDec cert hMem hN hB hU
      isoShift isoMirror isoMap isoInv hIso =>
      obtain ⟨certs', cnt, hDec', hChk, _, _, _⟩ := nk_hermitian_payload_sound payload hNative
      rw [hDec] at hDec'; cases hDec'
      exact K5PayloadLeafDischarge.ofHermitianIsoPayload_of_upperRadius
        payload certs cnt hDec hChk cert hMem hN hB hU isoShift isoMirror isoMap isoInv hIso
  | ofNativeSchurK1 payload hNative certs hDec cert hMem hN hB hU
      isoShift isoMirror isoMap isoInv hIso =>
      obtain ⟨certs', cnt, hDec', hChk, _, _, _⟩ := nk_schur_payload_sound payload hNative
      rw [hDec] at hDec'; cases hDec'
      exact K5PayloadLeafDischarge.ofSchurK1Payload_of_upperRadius
        payload certs cnt hDec hChk cert hMem hN hB hU isoShift isoMirror isoMap isoInv hIso

/-- non-unfolding constructor pulling a verified Hermitian bundle directly from
`GlobalOracle`'s shard theorem into `NativeK5Discharge`. -/
theorem NativeK5Discharge.ofGlobalOracleHermitianK1
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    {hermArr schurArr cacheArr : Array Payload}
    {chkS chkC : Payload → Bool}
    (hShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p)
    (certs : Array HermitianCert) (hDec : decodeHermitianPayload p = some certs)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (hFaces : cert.k1Faces = canonicalK1Faces D hT ha0) :
    NativeK5Discharge D hT ha0 hClean := by
  have hp : checkNativeHermitianPayload p = true := by
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hShard).1).1
    simpa [heq] using Array.all_eq_true.mp h1 i hi
  exact .ofNativeHermitianK1 p hp certs hDec cert hMem hN hB hU hFaces

/-- non-unfolding constructor pulling a verified Hermitian iso bundle directly from
`GlobalOracle`'s shard theorem into `NativeK5Discharge`. -/
theorem NativeK5Discharge.ofGlobalOracleHermitianIso
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    {hermArr schurArr cacheArr : Array Payload}
    {chkS chkC : Payload → Bool}
    (hShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p)
    (certs : Array HermitianCert) (hDec : decodeHermitianPayload p = some certs)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : checkK1FaceIso cert.n cert.B
      (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true) :
    NativeK5Discharge D hT ha0 hClean := by
  have hp : checkNativeHermitianPayload p = true := by
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hShard).1).1
    simpa [heq] using Array.all_eq_true.mp h1 i hi
  exact .ofNativeHermitianIso p hp certs hDec cert hMem hN hB hU
    isoShift isoMirror isoMap isoInv hIso

/-- non-unfolding constructor pulling a verified Schur-RLT bundle directly from
`GlobalOracle`'s shard theorem into `NativeK5Discharge`. -/
theorem NativeK5Discharge.ofGlobalOracleSchurK1
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkC : Payload → Bool}
    (hShard : (hermArr.all chkH &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < schurArr.size) {p : Payload} (heq : schurArr[i] = p)
    (certs : Array SchurRLTCert) (hDec : decodeSchurPayload p = some certs)
    (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : checkK1FaceIso cert.n cert.B
      (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true) :
    NativeK5Discharge D hT ha0 hClean := by
  have hp : checkNativeSchurPayload p = true := by
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hShard).1).2
    simpa [heq] using Array.all_eq_true.mp h1 i hi
  exact .ofNativeSchurK1 p hp certs hDec cert hMem hN hB hU
    isoShift isoMirror isoMap isoInv hIso

/-! ## Section 6: Master Native `PartitionTree` (`64` PT + `14` PhysLeaf + `21` Cand + `20` K5) Closure -/

/-- **Master Native `PartitionTree` Cell Closure (`native_partitionTree_cell_closed`)**:
closes ANY `PartitionTree` bundle directly from raw `(D, hT, ha0, hClean)`, the exact
`PartitionTree` native checker predicate `checkNativePTreePayload`, computable
`checkBundleSkelsMeta b = true`, `SkelCatalogMatch`, and native leaf dischargers
(`NativePTActiveDischarge`, `NativeCandDischarge`, `NativeK5Discharge`) — with
`nkIvOps`/`nkIvOps_sound`, `.empty` leaf refutation, `hSkUniq`, and `hEarSpec` all
discharged automatically. -/
theorem native_partitionTree_cell_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (ptPayload : Payload) (hPtNative : checkNativePTreePayload ptPayload = true)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hMetaOk : checkBundleSkelsMeta b = true)
    (hN : D.m = b.dom.nTarget) (hB : D.B = b.dom.B)
    (hK : shellCount D = b.dom.K) (hD : deepCount D = b.dom.d)
    (hGMax : maxFanDegree D ≤ b.dom.gMax)
    (hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (hSkel : SkelCatalogMatch D hT ha0 b hK)
    (hActive : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSkel.sk hSkel.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror) ob = true →
        NativePTActiveDischarge D hT ha0 hClean b.dom hSkel.sk ob hK hSkel.shift hSkel.mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeCandDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeK5Discharge D hT ha0 hClean) :
    False := by
  have hPtAux : checkPartitionTreeBundleFromPayload ptPayload = true := by
    rwa [← nk_checkPartitionTreePayload_eq ptPayload]
  obtain ⟨hskMem, hSidEq⟩ := findSkelBySid_mem hSkel.hFind
  have hSidInDom : hSkel.sk.sid ∈ b.dom.sids := hSidEq.symm ▸ hSkel.hSidInDom
  exact partitionTree_cell_payload_excluded_of_cover_checkedMeta D hT ha0 hClean
    nkIvOps nkIvOps_sound ptPayload hPtAux hPtDec hMetaOk hN hB hK hD hGMax hRegime
    hSkel.shift hSkel.mirror hSkel.sk hskMem hSidInDom hSkel.hHShell
    (fun obs hVal lid ob hlid hobMem hkind hwin =>
      (hActive obs hVal lid ob hlid hobMem hkind hwin).toPayloadDischarge)
    (fun obs hVal ob ws hobMem hkind hcons hmem =>
      False.elim ((hCand obs hVal ob ws hobMem hkind hcons hmem).excluded hClean))
    (fun obs hVal ob ws hobMem hkind hcons hmem =>
      (hK5 obs hVal ob ws hobMem hkind hcons hmem).toPayloadDischarge)

/-- **`B = 15` Clean Specialization** of `native_partitionTree_cell_closed` auto-discharging
`oooBoundaryEdges D = ∅` via `b15_oooBoundaryEdges_empty`. -/
theorem native_partitionTree_cell_closed_b15
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB15 : D.B = 15)
    (ptPayload : Payload) (hPtNative : checkNativePTreePayload ptPayload = true)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hMetaOk : checkBundleSkelsMeta b = true)
    (hN : D.m = b.dom.nTarget) (hDomB : b.dom.B = 15)
    (hK : shellCount D = b.dom.K) (hD : deepCount D = b.dom.d)
    (hGMax : maxFanDegree D ≤ b.dom.gMax)
    (hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (hSkel : SkelCatalogMatch D hT ha0 b hK)
    (hActive : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSkel.sk hSkel.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror) ob = true →
        NativePTActiveDischarge D hT ha0 (b15_oooBoundaryEdges_empty D hT hB15)
          b.dom hSkel.sk ob hK hSkel.shift hSkel.mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeCandDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeK5Discharge D hT ha0 (b15_oooBoundaryEdges_empty D hT hB15)) :
    False :=
  native_partitionTree_cell_closed D hT ha0 (b15_oooBoundaryEdges_empty D hT hB15)
    ptPayload hPtNative hPtDec hMetaOk hN (hB15.trans hDomB.symm) hK hD hGMax hRegime
    hSkel hActive hCand hK5

/-- **non-unfolding Shard Wrapper for `Certificates/PartitionTree`**:
consumes the `PartitionTree` shard theorem `(ptreePayloads.all checkNativePTreePayload &&
physLeafPayloads.all checkNativePhysLeafPayload) = true` directly in O(1), extracts
both the target `PartitionTree` bundle `i` and passes the `PhysLeaf` array check
directly to `hActive`. -/
theorem native_partitionTree_shard_cell_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {ptreePayloads physLeafPayloads : Array Payload}
    (hShard : (ptreePayloads.all checkNativePTreePayload &&
      physLeafPayloads.all checkNativePhysLeafPayload) = true)
    (i : Nat) (hi : i < ptreePayloads.size) {ptPayload : Payload}
    (heq : ptreePayloads[i] = ptPayload)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hMetaOk : checkBundleSkelsMeta b = true)
    (hN : D.m = b.dom.nTarget) (hB : D.B = b.dom.B)
    (hK : shellCount D = b.dom.K) (hD : deepCount D = b.dom.d)
    (hGMax : maxFanDegree D ≤ b.dom.gMax)
    (hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (hSkel : SkelCatalogMatch D hT ha0 b hK)
    (hActive : (∀ (j : Nat) (hj : j < physLeafPayloads.size),
        checkNativePhysLeafPayload physLeafPayloads[j] = true) →
      ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSkel.sk hSkel.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror) ob = true →
        NativePTActiveDischarge D hT ha0 hClean b.dom hSkel.sk ob hK hSkel.shift hSkel.mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeCandDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK hSkel.shift hSkel.mirror ∈ ws →
        NativeK5Discharge D hT ha0 hClean) :
    False := by
  have hAnd := (Bool.and_eq_true _ _).mp hShard
  have hPtNative : checkNativePTreePayload ptPayload = true := by
    simpa [heq] using Array.all_eq_true.mp hAnd.1 i hi
  have hPhysAll : ∀ (j : Nat) (hj : j < physLeafPayloads.size),
      checkNativePhysLeafPayload physLeafPayloads[j] = true :=
    Array.all_eq_true.mp hAnd.2
  exact native_partitionTree_cell_closed D hT ha0 hClean ptPayload hPtNative hPtDec
    hMetaOk hN hB hK hD hGMax hRegime hSkel (hActive hPhysAll) hCand hK5

/-- **13-Cell Skeleton-Partition Closure (`native_partitionTree_skelPartition_closed`)**:
closes an entire skeleton-partitioned cell from `ActivePartitionTable.skeletonPartitionTable`
by routing `sid < sp.totalSkels` directly to its owning bundle `(bundleIdx, range)`. -/
theorem native_partitionTree_skelPartition_closed
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels)
    (hClose : ∀ part ∈ sp.parts,
      (∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2) → False) :
    False := by
  obtain ⟨part, hPart, r, hr, h1, h2⟩ := activePartition_skelRange_dispatch hSp hSid
  exact hClose part hPart ⟨r, hr, h1, h2⟩

end DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
