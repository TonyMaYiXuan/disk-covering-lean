module

public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
public import DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
public import DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
public import DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Caller-side skeleton-match, `E1MoveTrace`, `Cand`, `GlobalOracle` (`K5`), and
dispatch-ready dispatch wiring on top of `CyclicDP.TreeWiring`, `CyclicDP.LedgerWiring`,
`CyclicDP.RingAndTreeWiring`, `Bridges.NativeAuxGlobal`, `CyclicDP.GlobalOracleRealization`, `Frontend.CandidateExit`, and
`OuterShellDecomposition`:

1. **Pure-`Bool` Catalog-Completeness, Readiness & Shifted `DPFilter` Guards**:
   - `checkSkelCatalogCoversHShell` / `checkSkelCatalogCoversD` (for `CyclicDP` catalogs),
   - `checkPTreeCatalogValid` / `checkPTreeCatalogCoversHShell` / `checkPTreeCatalogCoversD`
     (for `PartitionTree` catalogs, returning `SkelCatalogMatch` automatically),
   - `checkCyclicDPBundleReady`, `checkPhysLeafBundleReady`, `checkGlobalOracleReady`,
   - `rotateWordLeft` and `checkDPFilterCompatShifted` (removing the `earFu0 = 0`
     restriction when routing `PartitionTree` active leaves into `CyclicDP` shards).
2. **Computable Unconditional `E1MoveTrace` Builder (`buildE1MoveTrace`)**:
   - Constructs `E1MoveTrace sk.K 1 psiMode word e1Tr` directly (without `Classical.choose`)
     for both `psiMode = 0` (`.off`) and `psiMode = 3` (`.cutEp`) from `buildE1Moves6`,
     proving `stepBndEdgeCount_eq_bef_add_aft` and pointwise Eq. `(17)` cancellation
     `e1_psiCancel_of_buildE1Moves6` automatically from `edgeMoves6_invariant`.
3. **Orientation-Safe Edge Flux & Table-Free Skeleton Match Constructors**:
   - `canonicalEdgeFlux301Mir` (supporting both `mirror = false` and `mirror = true`
     with exact antisymmetry, boundary evaluation, and cut-chord evaluation),
   - zero-`BndTable301` / zero-`eLxLe` helpers (`eLxLe_psiZero_symm`,
     `bndMatchesSymDesc_of_psiZero`, `bndMatchesSymDesc_of_mirror_false`,
     `cutMatchesSymDesc_of_endpoints`, `faceMatchesSymDesc_of_posTri`,
     `faceMatchesSymDesc_of_mirrored_posTri`),
   - direct constructors `buildSkel301CleanMatch_of_cover`,
     `buildSkel301CapMatch_of_cover`, and `buildSkel301ExcisedMatch_of_cover`,
   - `CyclicDPAutoMode` builders from `DomainBox`, `gReqByB`,
     `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`, and `findSkelIdxByHShellDihedral`.
4. **`Cand` (`21` candidate leaves) & `GlobalOracle` (`20` `K5` bundles) Shard Helpers**:
   - `nativeCandDischarge_of_findIso` / `nativeCandDischarge_of_matchesLeaf`,
   - computable `findHermitianK1Match`, `findHermitianIsoMatch`, `findSchurK1Match`,
     and full-shard searches `findGlobalOracleHermitianK1`, `findGlobalOracleHermitianIso`,
     `findGlobalOracleSchurK1` yielding `GlobalOracleK5ShardWitness` and standalone `False`
     directly from `GlobalOracle.checked` + `ShardExtract` + `Bridges.NativeAuxGlobal`.
5. **Final Dispatch-Ready Exports**:
   - `PartitionTreeActiveWitness` (handling `CyclicDP` with arbitrary `earFu0` AND
     `PhysLeaf` online-sum `checkPhysLeafOnlineSumPayload`),
   - `k3_cyclicDP_cell_assembly_closed`, `k3_cyclicDP_clean_box_assembly_closed`,
     `k3_cyclicDP_excisedEar_box_assembly_closed`,
     `k3_cyclicDP_gBounds_group_assembly_closed`,
   - `k3_partitionTree_cell_assembly_closed`, and
     `k3_partitionTree_skelPartition_assembly_closed`.

All theorems are universally parameterized over abstract `CompactStream.Payload`
values and `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound` (zero shard payload
literals inlined).
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites oooBoundaryEdges maxFanDegree zeroFanCount
   singleEarCount quadCapCount attachedLeafCount isRawOOOEars isSingleEar
   boundaryPrev boundaryEdgeFace seven_le_boundary)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMode PsiPhase PsiMove edgeMoves6 proxCharge edgeMoves6_invariant
   DPFilterSpec DomainSpec SkelMeta LeafObligation WordPred evalWordPred
   validatePartitionTree wordInObligation wordInObligation_props
   tightenPosBounds tightenPosBounds_sound regimeMinG
   FixedSkeletonDPCert checkDPSchemaMode checkFixedSkeletonDP
   PhysLeafCert)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData shellRing dihedralShellRing
   checkFacesEdgesInCandidateLeafIso)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (candLeaf_forward_excluded_of_clean_cover)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox gReqByB extractDomainPoint)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D3CyclicBundleSpec d3CyclicBundleTable D3GBoundsGroup d3GBoundsGroups
   SkeletonPartitionSpec skeletonPartitionTable)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace HermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload
   decodePhysLeafBundleFromPayload checkPartitionTreeBundleFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (V301 Skel301 mkSkelMeta301 BndTable301 K301FullCert decodeK301FullCert
   d3EdgeTag psiMoves301 psiExp301 psiSeqTrans301
   befEdgeCount aftEdgeCount stepBndEdgeCount
   skel301WellFormed buildItem301RawGraph mkItem301RawCert mkItem301Filter
   selectRawTermSpec stepBndEdgeCounts_sum_eq_word_sum)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound checkNativePayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalCode k301LocalAt k301LocalAt_fst k301PosAllowed WordMatchesDPFilter
   E1StepTrace e1ProxAt e1ProxAt_lt_three e1PhaseAt e1MoveAt buildE1Moves6 buildE1Moves6_length
   e1MoveAt_mem_edgeMoves6 buildE1StepTrace buildK301CycleSteps
   checkPhysTriEdgeIncidence PhysLeafWordComplete
   routePartitionTree_of_coreBlockCover)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalShellWord canonicalK1Faces
   canonicalDihedralWord canonicalDihedralHShell canonicalDihedralWord_cast
   checkBundleSkelsMeta checkBundleSkelsMeta_sound
   fixed_skeleton_excluded_of_cycleWitness)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_length canonicalDihedralWord_dpShift_getD
   checkSkel301EarTips checkSkel301EarTips_sound checkHShellDihedralEq
   checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   checkPhysLeafWordComplete checkPhysLeafWordComplete_sound
   SkelCatalogMatch findSkelBySid findSkelBySid_mem
   excisedEarWord excisedCutPos excisedEarWord_length excisedEarWord_sum_eq_B0
   excisedCutPos_lt_sum domainPoint_mem_props regime_match_of_regimeSet
   native_cyclicDP_gBounds_group_closed
   NativeCandDischarge)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (native_checkK301FullFromPayload_raw_sound_ex
   canonicalEdgeFlux301 canonicalEdgeFlux301_swap
   canonicalEdgeFlux301_boundary canonicalEdgeFlux301_cutChord
   oooBoundaryEdges_empty_of_counts_zero singleEar_oooBoundaryEdges_eq_of_cover
   maxFanDegree_le_of_gReqByB canonicalDihedralWord_le_of_maxFanDegree
   attachedLeafCount_zero_of_domainBox maxFanDegree_le_of_domainBox
   noOrd00_of_zeroFan_le_one noOrd00_of_bhBox
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree
   findCand21K1Iso cand_final_closed_of_findIso
   checkHermitianK1Match checkHermitianIsoMatch checkSchurK1Match
   GlobalOracleK5ShardWitness globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
  (SymFaceDesc SymBndDesc FaceMatchesSymDesc BndMatchesSymDesc CutMatchesSymDesc
   cleanCycleSymDescs earFu0 Skel301CleanMatch cyclicDP_telescoping_auto_cleanOrd)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (capCycleSymDescs Skel301CapMatch E1MoveTrace excisedCycleSymDescs
   Skel301ExcisedMatch CyclicDPAutoMode cyclicDP_bundle_final_closed
   checkPhysLeafOnlineSumPayload physLeaf_onlineSum_payload_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
  (extract_cyclicDP_bundle extract_ptree_bundle)

open scoped BigOperators Classical

/-! ## Section 1: Pure-`Bool` Catalog-Completeness, Readiness & Shifted `DPFilter` Guards -/

/-- Pure-`Bool` check verifying that a `CyclicDP` skeleton catalog contains a dihedral
match for a single physical shell-degree array `hPhys`. -/
def checkSkelCatalogCoversHShell (skels : Array Skel301) (hPhys : Array Nat) : Bool :=
  (findSkelIdxByHShellDihedral skels hPhys).isSome

/-- Soundness of `checkSkelCatalogCoversHShell` directly producing `(skIdx, skShift, mirror)`
with matching `hShell` against `canonicalDihedralHShell D hT ha0 hK skShift mirror`. -/
theorem checkSkelCatalogCoversHShell_sound
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {skels : Array Skel301} {K : Nat} (hK : shellCount D = K)
    (hCov : checkSkelCatalogCoversHShell skels
      (canonicalDihedralHShell D hT ha0 hK 0 false) = true) :
    ∃ (skIdx skShift : Nat) (mirror : Bool),
      findSkelIdxByHShellDihedral skels (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (skIdx, skShift, mirror) ∧
      skIdx < skels.size ∧
      (skels.getD skIdx default).hShell =
        canonicalDihedralHShell D hT ha0 hK skShift mirror := by
  unfold checkSkelCatalogCoversHShell at hCov
  cases hF : findSkelIdxByHShellDihedral skels
      (canonicalDihedralHShell D hT ha0 hK 0 false) with
  | none => simp [hF] at hCov
  | some triple =>
    rcases triple with ⟨skIdx, skShift, mirror⟩
    obtain ⟨hlt, hEq⟩ := findSkelIdxByHShellDihedral_sound D hT ha0 hK hF
    exact ⟨skIdx, skShift, mirror, rfl, hlt, hEq⟩

/-- Pure-`Bool` check verifying that a `CyclicDP` skeleton catalog covers every
physical `hShell` array in a finite enumerated list `hPhysList`. -/
def checkSkelCatalogCoversD (skels : Array Skel301) (hPhysList : List (Array Nat)) : Bool :=
  hPhysList.all fun hPhys => checkSkelCatalogCoversHShell skels hPhys

theorem checkSkelCatalogCoversD_sound
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {skels : Array Skel301} {hPhysList : List (Array Nat)}
    {K : Nat} (hK : shellCount D = K)
    (hCov : checkSkelCatalogCoversD skels hPhysList = true)
    (hMem : canonicalDihedralHShell D hT ha0 hK 0 false ∈ hPhysList) :
    ∃ (skIdx skShift : Nat) (mirror : Bool),
      findSkelIdxByHShellDihedral skels (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (skIdx, skShift, mirror) ∧
      skIdx < skels.size ∧
      (skels.getD skIdx default).hShell =
        canonicalDihedralHShell D hT ha0 hK skShift mirror :=
  checkSkelCatalogCoversHShell_sound D hT ha0 hK (List.all_eq_true.mp hCov _ hMem)

/-- Pure-`Bool` readiness guard verifying `checkBundleSkelsMeta b` AND that every
domain skeleton id in `b.dom.sids` resolves in `b.skels`. -/
def checkPTreeCatalogValid (b : PartitionTreeBundle) : Bool :=
  checkBundleSkelsMeta b && b.dom.sids.all fun sid => (findSkelBySid b.skels sid).isSome

theorem checkPTreeCatalogValid_sound {b : PartitionTreeBundle}
    (h : checkPTreeCatalogValid b = true) :
    checkBundleSkelsMeta b = true ∧
    ∀ sid ∈ b.dom.sids, ∃ sk : SkelMeta, findSkelBySid b.skels sid = some sk := by
  unfold checkPTreeCatalogValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun sid hsid => ?_⟩
  have hs := h.2 sid hsid
  cases hf : findSkelBySid b.skels sid with
  | none => simp [hf] at hs
  | some sk => exact ⟨sk, rfl⟩

/-- Pure-`Bool` check verifying that a `PartitionTreeBundle` catalog contains a
dihedral match for `hPhys`. -/
def checkPTreeCatalogCoversHShell (b : PartitionTreeBundle) (hPhys : Array Nat) : Bool :=
  (findPTreeSkelCatalogMatch b hPhys).isSome

/-- Soundness of `checkPTreeCatalogCoversHShell`, returning `SkelCatalogMatch` directly. -/
noncomputable def skelCatalogMatch_of_checkPTreeCoversHShell
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {b : PartitionTreeBundle} (hK : shellCount D = b.dom.K)
    (hCov : checkPTreeCatalogCoversHShell b
      (canonicalDihedralHShell D hT ha0 hK 0 false) = true) :
    SkelCatalogMatch D hT ha0 b hK := by
  unfold checkPTreeCatalogCoversHShell at hCov
  have hEx : ∃ (sid : Nat) (sk : SkelMeta) (sh : Nat) (mir : Bool),
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, sk, sh, mir) := by
    cases hf : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) with
    | none => simp [hf] at hCov
    | some quad =>
      rcases quad with ⟨sid, sk, sh, mir⟩
      exact ⟨sid, sk, sh, mir, rfl⟩
  let sid := Classical.choose hEx
  have h1 := Classical.choose_spec hEx
  let sk := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let sh := Classical.choose h2
  have h3 := Classical.choose_spec h2
  let mir := Classical.choose h3
  have hf := Classical.choose_spec h3
  exact skelCatalogMatch_of_findPTree D hT ha0 hK hf

/-- Pure-`Bool` check verifying that a `PartitionTreeBundle` catalog covers every
physical `hShell` array in `hPhysList`. -/
def checkPTreeCatalogCoversD (b : PartitionTreeBundle) (hPhysList : List (Array Nat)) : Bool :=
  hPhysList.all fun hPhys => checkPTreeCatalogCoversHShell b hPhys

noncomputable def skelCatalogMatch_of_checkPTreeCoversD
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {b : PartitionTreeBundle} (hK : shellCount D = b.dom.K)
    {hPhysList : List (Array Nat)}
    (hCov : checkPTreeCatalogCoversD b hPhysList = true)
    (hMem : canonicalDihedralHShell D hT ha0 hK 0 false ∈ hPhysList) :
    SkelCatalogMatch D hT ha0 b hK :=
  skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK (List.all_eq_true.mp hCov _ hMem)

/-- Pure-`Bool` readiness guard verifying `skel301WellFormed` and `checkSkel301EarTips`
for every skeleton in a decoded `K301FullCert` (`45/45` bundles, `505/505` skeletons). -/
def checkCyclicDPBundleReady (cert : K301FullCert) : Bool :=
  cert.skels.toList.all fun sk =>
    skel301WellFormed cert sk && checkSkel301EarTips sk cert.modeId

theorem checkCyclicDPBundleReady_sound {cert : K301FullCert}
    (h : checkCyclicDPBundleReady cert = true) {skIdx : Nat} (hLt : skIdx < cert.skels.size) :
    skel301WellFormed cert (cert.skels.getD skIdx default) = true ∧
    checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true := by
  unfold checkCyclicDPBundleReady at h
  have hmem : cert.skels.getD skIdx default ∈ cert.skels.toList := by
    have hget : cert.skels.getD skIdx default = cert.skels[skIdx]'hLt := by
      simp [Array.getD, hLt]
    rw [hget]
    exact Array.getElem_mem_toList hLt
  exact (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h _ hmem)

/-- Pure-`Bool` readiness guard verifying `checkPhysTriEdgeIncidence` for every
word triangulation in a decoded `PhysLeafCert` (`14/14` bundles, `315/315` words). -/
def checkPhysLeafBundleReady (cert : PhysLeafCert) : Bool :=
  cert.words.toList.all checkPhysTriEdgeIncidence

theorem checkPhysLeafBundleReady_sound {cert : PhysLeafCert}
    (h : checkPhysLeafBundleReady cert = true) {wi : Nat} (hLt : wi < cert.words.size) :
    checkPhysTriEdgeIncidence
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) = true := by
  unfold checkPhysLeafBundleReady at h
  have hget : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = cert.words[wi]'hLt := by
    simp [Array.getD, hLt]
  rw [hget]
  exact List.all_eq_true.mp h _ (Array.getElem_mem_toList hLt)

/-- Pure-`Bool` readiness guard verifying decoding of all `GlobalOracle` Hermitian
and Schur-RLT payload arrays (`17/17` Hermitian, `3/3` Schur-RLT). -/
def checkGlobalOracleReady (hermArr schurArr : Array Payload) : Bool :=
  hermArr.all (fun p => (decodeHermitianPayload p).isSome) &&
  schurArr.all (fun p => (decodeSchurPayload p).isSome)

/-! ### Cyclic Word Rotation & Shifted `DPFilterCompatible` Guard (`earFu0` Arbitrary) -/

/-- Cyclically rotate a fan-degree word `w` left by `fu0` (`t ↦ (fu0 + t) % w.length`). -/
def rotateWordLeft (fu0 : Nat) (w : List Nat) : List Nat :=
  (List.range w.length).map fun t => w.getD ((fu0 + t) % w.length) 0

theorem rotateWordLeft_length (fu0 : Nat) (w : List Nat) :
    (rotateWordLeft fu0 w).length = w.length := by
  simp [rotateWordLeft]

theorem rotateWordLeft_getD (fu0 : Nat) (w : List Nat) {t : Nat} (ht : t < w.length) (d : Nat) :
    (rotateWordLeft fu0 w).getD t d = w.getD ((fu0 + t) % w.length) 0 := by
  simp [rotateWordLeft, List.getD, ht]

theorem rotateWordLeft_mem_iff (fu0 : Nat) (w : List Nat) (x : Nat) :
    x ∈ rotateWordLeft fu0 w ↔ x ∈ w := by
  constructor
  · intro hx
    unfold rotateWordLeft at hx
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    have hK : 0 < w.length := by rw [List.mem_range] at ht; omega
    have hmod : (fu0 + t) % w.length < w.length := Nat.mod_lt _ hK
    have hget : w.getD ((fu0 + t) % w.length) 0 = w[(fu0 + t) % w.length]'hmod := by
      simp [List.getD, hmod]
    rw [hget]
    exact List.getElem_mem hmod
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hK : 0 < w.length := by omega
    let t := (i + w.length - fu0 % w.length) % w.length
    have htLt : t < w.length := Nat.mod_lt _ hK
    have hmod : (fu0 + t) % w.length = i := by
      have hfLt : fu0 % w.length < w.length := Nat.mod_lt _ hK
      dsimp only [t]
      have hdm : (fu0 / w.length) * w.length + fu0 % w.length = fu0 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod fu0 w.length
      rw [Nat.add_mod_mod, show fu0 + (i + w.length - fu0 % w.length) =
            i + (fu0 / w.length + 1) * w.length by rw [Nat.add_mul, Nat.one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    unfold rotateWordLeft
    refine List.mem_map.mpr ⟨t, List.mem_range.mpr htLt, ?_⟩
    rw [hmod]
    simp [List.getD, hi]

theorem rotateWordLeft_sum (fu0 : Nat) (w : List Nat) :
    (rotateWordLeft fu0 w).sum = w.sum := by
  by_cases h0 : w.length = 0
  · simp [List.eq_nil_of_length_eq_zero h0, rotateWordLeft]
  · have hK : 0 < w.length := Nat.pos_of_ne_zero h0
    let e : Fin w.length ≃ Fin w.length :=
      { toFun := fun t => ⟨(fu0 + t.val) % w.length, Nat.mod_lt _ hK⟩
        invFun := fun i => ⟨(i.val + w.length - fu0 % w.length) % w.length, Nat.mod_lt _ hK⟩
        left_inv := fun t => Fin.ext (by
          dsimp only
          have hfLt : fu0 % w.length < w.length := Nat.mod_lt _ hK
          have htLt : t.val < w.length := t.isLt
          by_cases hlt : fu0 % w.length + t.val < w.length
          · have h1 : (fu0 + t.val) % w.length = fu0 % w.length + t.val := by
              rw [show fu0 + t.val = (fu0 % w.length + t.val) + (fu0 / w.length) * w.length by
                    have := Nat.div_add_mod fu0 w.length; rw [Nat.mul_comm] at this; omega,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
            rw [h1, show fu0 % w.length + t.val + w.length - fu0 % w.length = t.val + w.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt htLt]
          · have h1 : (fu0 + t.val) % w.length = fu0 % w.length + t.val - w.length := by
              rw [show fu0 + t.val = (fu0 % w.length + t.val - w.length) + (fu0 / w.length + 1) * w.length by
                    have := Nat.div_add_mod fu0 w.length; rw [Nat.mul_comm] at this
                    rw [Nat.add_mul, Nat.one_mul]; omega,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show fu0 % w.length + t.val - w.length + w.length - fu0 % w.length = t.val by omega,
                Nat.mod_eq_of_lt htLt])
        right_inv := fun i => Fin.ext (by
          dsimp only
          have hfLt : fu0 % w.length < w.length := Nat.mod_lt _ hK
          have hiLt : i.val < w.length := i.isLt
          have hdm : (fu0 / w.length) * w.length + fu0 % w.length = fu0 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod fu0 w.length
          rw [Nat.add_mod_mod,
            show fu0 + (i.val + w.length - fu0 % w.length) =
              i.val + (fu0 / w.length + 1) * w.length by rw [Nat.add_mul, Nat.one_mul]; omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiLt]) }
    have hL : (rotateWordLeft fu0 w).sum = ∑ t : Fin w.length, w.getD (e t).val 0 := by
      rw [Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by simp [rotateWordLeft])
      intro i hi1 hi2
      simp [rotateWordLeft, e]
    have hR : w.sum = ∑ i : Fin w.length, w.getD i.val 0 := by
      rw [Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp [List.getD]
    rw [hL, hR]
    exact Equiv.sum_comp e (fun i : Fin w.length => w.getD i.val 0)

theorem canonicalDihedralWord_dpShift_eq_rotateWordLeft
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (fu0 skShift : Nat) (mirror : Bool) :
    canonicalDihedralWord D hT ha0 hK (dpShift K fu0 skShift mirror) mirror =
      rotateWordLeft fu0 (canonicalDihedralWord D hT ha0 hK skShift mirror) := by
  have hLen1 := canonicalDihedralWord_length D hT ha0 hK (dpShift K fu0 skShift mirror) mirror
  have hLen2 := canonicalDihedralWord_length D hT ha0 hK skShift mirror
  apply List.ext_getElem (by rw [hLen1, rotateWordLeft_length, hLen2])
  intro t ht1 ht2
  have htK : t < K := by omega
  have hget1 : (canonicalDihedralWord D hT ha0 hK (dpShift K fu0 skShift mirror) mirror)[t]'ht1 =
      (canonicalDihedralWord D hT ha0 hK (dpShift K fu0 skShift mirror) mirror).getD t 0 := by
    simp [List.getD, ht1]
  have hget2 : (rotateWordLeft fu0 (canonicalDihedralWord D hT ha0 hK skShift mirror))[t]'ht2 =
      (rotateWordLeft fu0 (canonicalDihedralWord D hT ha0 hK skShift mirror)).getD t 0 := by
    simp [List.getD, ht2]
  rw [hget1, hget2, canonicalDihedralWord_dpShift_getD D hT ha0 hK fu0 skShift mirror htK,
      rotateWordLeft_getD fu0 _ (by omega) 0, hLen2]

private theorem evalWordPred_rotate_mod_add {K fu0 t r : Nat} (_hK : 0 < K) :
    (fu0 + (t + r) % K) % K = ((fu0 + t) % K + r) % K := by
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- Pure-`Bool` shifted compatibility check verifying that `spec: DPFilterSpec`
(whose shell positions are rotated left by `fu0`, as in `mkItem301Filter cert sk`
for skeletons with `earFu0 sk cert.modeId ≠ 0`) accepts `rotateWordLeft fu0 word`
for every `word` satisfying `wordInObligation dom sk sk.sid word ob = true`. -/
def checkDPFilterCompatShifted (dom : DomainSpec) (sk : SkelMeta)
    (ob : LeafObligation) (fu0 : Nat) (spec : DPFilterSpec) : Bool :=
  let (loB, hiB) := tightenPosBounds dom sk ob.constraints
  let reqOpt (wantOpt : Option Bool) (pred : WordPred) : Bool :=
    match wantOpt with
    | none => true
    | some want => ob.constraints.contains (pred, want)
  let reqHZ : Bool :=
    match spec.reqHasZero with
    | none => true
    | some want =>
      ob.constraints.contains (.hasZero, want) ||
      (!want && dom.regime == .bh) ||
      (want && dom.regime == .z)
  (spec.K == dom.K) &&
  (spec.B0 == dom.B) &&
  (!spec.c2Flag) &&
  decide (spec.gLo ≤ regimeMinG dom.regime) &&
  decide (dom.gMax ≤ spec.gHi) &&
  (List.range dom.K).all (fun t =>
    let i := if dom.K == 0 then 0 else (fu0 + t) % dom.K
    spec.isOrd.getD t false == (sk.hShell.getD i 0 == 3) &&
    decide (spec.posLo.getD t spec.gLo ≤ loB.getD i 0) &&
    decide (hiB.getD i 0 ≤ spec.posHi.getD t spec.gHi)) &&
  reqHZ &&
  reqOpt spec.reqDegS5 .degS5 &&
  spec.reqNonportZ.isNone &&
  reqOpt spec.reqMaxG2 .br1MaxG2 &&
  reqOpt spec.reqNoOrd00 .noOrd00 &&
  reqOpt spec.reqNoOrd000 .noOrd000 &&
  spec.exclWords.all (fun w =>
    (w.length == dom.K) &&
    ob.constraints.any fun c =>
      match c with
      | (.wordInSet ws, false) => ws.any (fun u => rotateWordLeft fu0 u == w)
      | _ => false)

/-- Soundness of `checkDPFilterCompatShifted`: derives `WordMatchesDPFilter spec
(rotateWordLeft fu0 word) none` for arbitrary cyclic shift `fu0` (including `earFu0 ≠ 0`). -/
theorem checkDPFilterCompatShifted_sound
    {dom : DomainSpec} {sk : SkelMeta} {ob : LeafObligation}
    {fu0 : Nat} {spec : DPFilterSpec} {word : List Nat}
    (hKPos : 0 < dom.K)
    (hwin : wordInObligation dom sk sk.sid word ob = true)
    (hComp : checkDPFilterCompatShifted dom sk ob fu0 spec = true) :
    WordMatchesDPFilter spec (rotateWordLeft fu0 word) none := by
  unfold checkDPFilterCompatShifted at hComp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hComp
  rcases hComp with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hB0⟩, hC2⟩, hGLo⟩, hGHi⟩, hPosAll⟩, hHZ⟩, hD5⟩, hNPZ⟩, hMG2⟩, h00⟩, h000⟩, hExcl⟩
  have hNPZNone : spec.reqNonportZ = none := Option.isNone_iff_eq_none.mp hNPZ
  obtain ⟨_, hWLen, hWSum, hWMax, _, hReg, _, hCons⟩ := wordInObligation_props hwin
  obtain ⟨_, _, hBox⟩ := tightenPosBounds_sound hwin
  have hKNe : (dom.K == 0) = false := beq_false_of_ne (by omega)
  have hRotLen : (rotateWordLeft fu0 word).length = spec.K := by
    rw [rotateWordLeft_length, hWLen, hK]
  have hElemLe (i : Nat) (hi : i < dom.K) : word.getD i 0 ≤ dom.gMax := by
    have hlt : i < word.length := by omega
    have hmem : word.getD i 0 ∈ word := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ hmem)
  have hElemGe (i : Nat) (hi : i < dom.K) : regimeMinG dom.regime ≤ word.getD i 0 := by
    cases hr : dom.regime with
    | all | z => exact Nat.zero_le _
    | bh =>
      simp only [hr, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
      have hlt : i < word.length := by omega
      have hmem : word.getD i 0 ∈ word := by
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
      simp only [regimeMinG]; omega
  have hEvalCons (p : WordPred) (want : Bool) (hmem : (p, want) ∈ ob.constraints) :
      evalWordPred p sk.hShell sk.sid word = want :=
    beq_iff_eq.mp (List.all_eq_true.mp hCons (p, want) hmem)
  have hReqMem : ∀ (o : Option Bool) (p : WordPred),
      (match o with | none => true | some want => ob.constraints.contains (p, want)) = true →
      ∀ want, o = some want → evalWordPred p sk.hShell sk.sid word = want := by
    intro o p hopt want ho
    rw [ho] at hopt
    exact hEvalCons p want (List.contains_iff_mem.mp hopt)
  have hKNeNat : dom.K ≠ 0 := by omega
  have hModInv (i : Nat) (hi : i < dom.K) :
      (fu0 + (i + dom.K - fu0 % dom.K) % dom.K) % dom.K = i := by
    have hfLt : fu0 % dom.K < dom.K := Nat.mod_lt _ hKPos
    rw [Nat.add_mod_mod, show fu0 + (i + dom.K - fu0 % dom.K) =
          i + (fu0 / dom.K + 1) * dom.K by
        have hdm := Nat.div_add_mod fu0 dom.K
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (fu0 / dom.K) dom.K]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hGet0Eq1 (j : Nat) (hj : j < dom.K) : word.getD j 0 = word.getD j 1 := by
    simp [List.getD, show j < word.length by omega]
  have hPosIdx (t : Nat) (ht : t < dom.K) :
      let i := (fu0 + t) % dom.K
      spec.isOrd.getD t false = (sk.hShell.getD i 0 == 3) ∧
      spec.posLo.getD t spec.gLo ≤ (tightenPosBounds dom sk ob.constraints).1.getD i 0 ∧
      (tightenPosBounds dom sk ob.constraints).2.getD i 0 ≤ spec.posHi.getD t spec.gHi := by
    have hp := hPosAll t ht
    simp only [hKNeNat, ↓reduceIte] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  refine
    { hLen := hRotLen
      hPos := fun t ht => ?_
      hCapAndSum := ⟨hC2, (rotateWordLeft_sum fu0 word).trans (hWSum.trans hB0.symm)⟩
      hReqHasZero := fun want hw => ?_
      hReqDegS5 := fun want hw => ?_
      hReqNonportZ := fun _ hw => by rw [hNPZNone] at hw; cases hw
      hReqMaxG2 := fun want hw => ?_
      hReqNoOrd00 := fun want hw => ?_
      hReqNoOrd000 := fun want hw => ?_
      hExcl := fun w hw => ?_ }
  · have htD : t < dom.K := by omega
    have hiLt : (fu0 + t) % dom.K < dom.K := Nat.mod_lt _ hKPos
    have hget : (rotateWordLeft fu0 word).getD t 0 = word.getD ((fu0 + t) % dom.K) 0 := by
      rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen]
    have hpi := hPosIdx t htD
    have hb := hBox ((fu0 + t) % dom.K) hiLt
    have h1 := hGLo.trans (hElemGe _ hiLt)
    have h2 := (hElemLe _ hiLt).trans hGHi
    have h3 := hpi.2.1.trans hb.1
    have h4 := hb.2.trans hpi.2.2
    rw [hget]
    unfold k301PosAllowed
    simp only [hNPZNone, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, Or.inl (Or.inr (by decide))⟩
  · rw [hw] at hHZ
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.contains_iff_mem] at hHZ
    have hZeroIff : (∃ i < spec.K, (rotateWordLeft fu0 word).getD i 0 = 0) ↔ 0 ∈ word := by
      rw [← rotateWordLeft_mem_iff fu0 word 0]
      constructor
      · rintro ⟨i, hi, hg⟩
        have hlt : i < (rotateWordLeft fu0 word).length := by omega
        rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hg
        exact hg ▸ List.getElem_mem hlt
      · intro hm
        obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hm
        exact ⟨i, by omega, by simp [List.getD, hi, hg]⟩
    rcases hHZ with (hmem | ⟨hf, hbh⟩) | ⟨htr, hz⟩
    · have he := hEvalCons .hasZero want hmem
      simp only [evalWordPred, List.contains_eq_mem] at he
      rw [hZeroIff, ← he]
      by_cases h0 : 0 ∈ word <;> simp [h0]
    · subst hf
      simp only [hbh, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hReg
      rw [hZeroIff]
      simp [hReg]
    · subst htr
      simp only [hz, List.contains_eq_mem, decide_eq_true_eq] at hReg
      rw [hZeroIff]
      simp [hReg]
  · have he := hReqMem _ .degS5 hD5 want hw
    simp only [evalWordPred, hWLen] at he
    rw [← he, hK]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ht, hord, h1⟩
      have hiLt : (fu0 + t) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hget : (rotateWordLeft fu0 word).getD t 0 = word.getD ((fu0 + t) % dom.K) 0 := by
        rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen]
      rw [hget] at h1
      rw [(hPosIdx t ht).1, beq_iff_eq] at hord
      exact ⟨(fu0 + t) % dom.K, hiLt, hord, h1⟩
    · rintro ⟨i, hi, hord, h1⟩
      let t := (i + dom.K - fu0 % dom.K) % dom.K
      have htLt : t < dom.K := Nat.mod_lt _ hKPos
      have hmod : (fu0 + t) % dom.K = i := hModInv i hi
      refine ⟨t, htLt, ?_, ?_⟩
      · rw [(hPosIdx t htLt).1, hmod, hord]; rfl
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hmod]; exact h1
  · have he := hReqMem _ .br1MaxG2 hMG2 want hw
    simp only [evalWordPred] at he
    rw [← he, List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · intro h g hg
      obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem ((rotateWordLeft_mem_iff fu0 word g).mpr hg)
      simpa [List.getD, hi, hgi] using h i (by omega)
    · intro h i hi
      have hlt : i < (rotateWordLeft fu0 word).length := by omega
      have hm : (rotateWordLeft fu0 word).getD i 0 ∈ word :=
        (rotateWordLeft_mem_iff fu0 word _).mp (by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt)
      exact h _ hm
  · have he := hReqMem _ .noOrd00 h00 want hw
    simp only [evalWordPred, hWLen, show (dom.K == 0) = false from hKNe, Bool.false_eq_true,
      ↓reduceIte] at he
    rw [← he, hK, Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ht, hwt, hot, hwn, hon⟩
      have htn : (t + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hiLt : (fu0 + t) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hinLt : ((fu0 + t) % dom.K + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hgetT : (rotateWordLeft fu0 word).getD t 0 = word.getD ((fu0 + t) % dom.K) 1 := by
        rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hGet0Eq1 _ hiLt]
      have hgetN : (rotateWordLeft fu0 word).getD ((t + 1) % dom.K) 0 =
          word.getD (((fu0 + t) % dom.K + 1) % dom.K) 1 := by
        rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen,
            evalWordPred_rotate_mod_add hKPos, hGet0Eq1 _ hinLt]
      rw [hgetT] at hwt; rw [hgetN] at hwn
      rw [(hPosIdx t ht).1, beq_iff_eq] at hot
      rw [(hPosIdx ((t + 1) % dom.K) htn).1, evalWordPred_rotate_mod_add hKPos, beq_iff_eq] at hon
      exact ⟨(fu0 + t) % dom.K, hiLt, ⟨⟨hwt, hwn⟩, hot⟩, hon⟩
    · rintro ⟨i, hi, ⟨⟨hwi, hwn⟩, hoi⟩, hon⟩
      let t := (i + dom.K - fu0 % dom.K) % dom.K
      have htLt : t < dom.K := Nat.mod_lt _ hKPos
      have htn : (t + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hinLt : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hmod : (fu0 + t) % dom.K = i := hModInv i hi
      have hmodN : (fu0 + (t + 1) % dom.K) % dom.K = (i + 1) % dom.K := by
        rw [evalWordPred_rotate_mod_add hKPos, hmod]
      refine ⟨t, htLt, ?_, ?_, ?_, ?_⟩
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hmod, hGet0Eq1 _ hi]; exact hwi
      · rw [(hPosIdx t htLt).1, hmod, hoi]; rfl
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hmodN, hGet0Eq1 _ hinLt]; exact hwn
      · rw [(hPosIdx ((t + 1) % dom.K) htn).1, hmodN, hon]; rfl
  · have he := hReqMem _ .noOrd000 h000 want hw
    simp only [evalWordPred, hWLen, show (dom.K == 0) = false from hKNe, Bool.false_eq_true,
      ↓reduceIte] at he
    rw [← he, hK, Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ht, hwt, hot, hw1, ho1, hw2, ho2⟩
      have ht1 : (t + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have ht2 : (t + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hiLt : (fu0 + t) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hi1Lt : ((fu0 + t) % dom.K + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hi2Lt : ((fu0 + t) % dom.K + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hm1 := evalWordPred_rotate_mod_add (fu0 := fu0) (t := t) (r := 1) hKPos
      have hm2 := evalWordPred_rotate_mod_add (fu0 := fu0) (t := t) (r := 2) hKPos
      rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hGet0Eq1 _ hiLt] at hwt
      rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hm1, hGet0Eq1 _ hi1Lt] at hw1
      rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hm2, hGet0Eq1 _ hi2Lt] at hw2
      rw [(hPosIdx t ht).1, beq_iff_eq] at hot
      rw [(hPosIdx ((t + 1) % dom.K) ht1).1, hm1, beq_iff_eq] at ho1
      rw [(hPosIdx ((t + 2) % dom.K) ht2).1, hm2, beq_iff_eq] at ho2
      exact ⟨(fu0 + t) % dom.K, hiLt, ⟨⟨⟨⟨hwt, hw1⟩, hw2⟩, hot⟩, ho1⟩, ho2⟩
    · rintro ⟨i, hi, ⟨⟨⟨⟨hwi, hw1⟩, hw2⟩, hoi⟩, ho1⟩, ho2⟩
      let t := (i + dom.K - fu0 % dom.K) % dom.K
      have htLt : t < dom.K := Nat.mod_lt _ hKPos
      have ht1 : (t + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have ht2 : (t + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hi1Lt : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hi2Lt : (i + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hmod : (fu0 + t) % dom.K = i := hModInv i hi
      have hm1 : (fu0 + (t + 1) % dom.K) % dom.K = (i + 1) % dom.K := by
        rw [evalWordPred_rotate_mod_add hKPos, hmod]
      have hm2 : (fu0 + (t + 2) % dom.K) % dom.K = (i + 2) % dom.K := by
        rw [evalWordPred_rotate_mod_add hKPos, hmod]
      refine ⟨t, htLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hmod, hGet0Eq1 _ hi]; exact hwi
      · rw [(hPosIdx t htLt).1, hmod, hoi]; rfl
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hm1, hGet0Eq1 _ hi1Lt]; exact hw1
      · rw [(hPosIdx ((t + 1) % dom.K) ht1).1, hm1, ho1]; rfl
      · rw [rotateWordLeft_getD fu0 word (by omega) 0, hWLen, hm2, hGet0Eq1 _ hi2Lt]; exact hw2
      · rw [(hPosIdx ((t + 2) % dom.K) ht2).1, hm2, ho2]; rfl
  · obtain ⟨hwLen, hAny⟩ := hExcl w hw
    intro hEq
    obtain ⟨c, hcMem, hcOk⟩ := List.any_eq_true.mp hAny
    cases c with
    | mk pr b =>
      cases pr with
      | wordInSet ws =>
        cases b with
        | true => simp at hcOk
        | false =>
          obtain ⟨u, huMem, huEq⟩ := List.any_eq_true.mp hcOk
          have he := hEvalCons (.wordInSet ws) false hcMem
          simp only [evalWordPred, List.contains_eq_mem, decide_eq_false_iff_not] at he
          have hTake : w.take spec.K = w := List.take_of_length_le (by omega)
          have hURot : rotateWordLeft fu0 u = rotateWordLeft fu0 word :=
            (beq_iff_eq.mp huEq).trans (hTake ▸ hEq.2)
          have huLen : u.length = word.length := by
            have := congrArg List.length hURot
            simpa [rotateWordLeft_length] using this
          have huEqWord : u = word := by
            apply List.ext_getElem huLen
            intro i hi1 hi2
            let t := (i + word.length - fu0 % word.length) % word.length
            have htLt : t < word.length := Nat.mod_lt _ (by omega)
            have hmod : (fu0 + t) % word.length = i := by
              dsimp only [t]; rw [hWLen]; exact hModInv i (by omega)
            have hAt := congrArg (fun l => l.getD t 0) hURot
            rw [rotateWordLeft_getD fu0 u (by omega) 0, rotateWordLeft_getD fu0 word htLt 0,
                huLen, hmod] at hAt
            simpa [List.getD, hi1, hi2] using hAt
          exact he (huEqWord ▸ huMem)
      | _ => simp at hcOk

/-! ## Section 2: Unconditional Computable `E1MoveTrace` Builder (`buildE1MoveTrace`) -/

/-- Exact decomposition `stepBndEdgeCount gi gn = befEdgeCount gi + aftEdgeCount gn`. -/
theorem stepBndEdgeCount_eq_bef_add_aft (gi gn : Nat) :
    stepBndEdgeCount gi gn = befEdgeCount gi + aftEdgeCount gn := rfl

/-- Deterministic `psiMode = 0` (`PsiMode.off`) edge-move slice for `[e0, e0 + len)`. -/
def buildE1OffMoves (cutPos : Nat) : Nat → Nat → List (Bool × Int × Int)
  | _, 0 => []
  | e0, len + 1 => (decide (e0 == cutPos), 0, 0) :: buildE1OffMoves cutPos (e0 + 1) len

theorem buildE1OffMoves_mem_psiExp301 (cutPos : Nat) :
    ∀ (len e0 : Nat),
      ((decide (cutPos < e0 + len), 0), buildE1OffMoves cutPos e0 len) ∈
        psiExp301 0 (decide (cutPos < e0), 0) len
  | 0, e0 => by simp [buildE1OffMoves, psiExp301]
  | len + 1, e0 => by
    simp only [buildE1OffMoves, psiExp301, List.mem_flatMap, List.mem_map]
    refine ⟨(decide (e0 == cutPos), 0, 0, decide (cutPos < e0 + 1), 0), ?_,
      ((decide (cutPos < e0 + (len + 1)), 0), buildE1OffMoves cutPos (e0 + 1) len), ?_, rfl⟩
    · by_cases h1 : cutPos < e0
      · have h2 : cutPos < e0 + 1 := by omega
        have hne : (e0 == cutPos) = false := beq_false_of_ne (by omega)
        simp only [h1, h2, hne, decide_true]; unfold psiMoves301; decide
      · by_cases h2 : cutPos < e0 + 1
        · have heq : (e0 == cutPos) = true := beq_iff_eq.mpr (by omega)
          simp only [h1, h2, heq, decide_false, decide_true]; unfold psiMoves301; decide
        · have hne : (e0 == cutPos) = false := beq_false_of_ne (by omega)
          simp only [h1, h2, hne, decide_false]; unfold psiMoves301; decide
    · have hrec := buildE1OffMoves_mem_psiExp301 cutPos len (e0 + 1)
      rwa [show e0 + 1 + len = e0 + (len + 1) by omega] at hrec

/-- Exact equivalence between `edgeMoves6` and `psiMoves301 3`. -/
private theorem edgeMoves6_to_psiMoves301_3 {ps : PsiPhase} {m : PsiMove}
    (hm : m ∈ edgeMoves6 ps) :
    (m.isCut, m.wi, m.wj, m.next.used, m.next.prox) ∈ psiMoves301 3 ps.used ps.prox := by
  rcases ps with ⟨u, p⟩
  cases u with
  | false =>
    match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> (unfold psiMoves301; decide)
    | 1 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | 2 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | _ + 3 => simp [edgeMoves6] at hm
  | true =>
    match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> (unfold psiMoves301; decide)
    | 1 => simp [edgeMoves6] at hm
    | 2 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | _ + 3 => simp [edgeMoves6] at hm

/-- Deterministic `psiMode = 3` (`PsiMode.cutEp`) edge-move slice for `[e0, e0 + len)`. -/
def buildE1CutEpMoves (B0 cutPos : Nat) : Nat → Nat → List (Bool × Int × Int)
  | _, 0 => []
  | e0, len + 1 =>
    let m := e1MoveAt B0 cutPos e0
    (m.isCut, m.wi, m.wj) :: buildE1CutEpMoves B0 cutPos (e0 + 1) len

theorem buildE1CutEpMoves_mem_psiExp301 {B0 cutPos : Nat}
    (hB3 : 3 ≤ B0) (hCut : cutPos < B0) :
    ∀ (len e0 : Nat), e0 + len ≤ B0 →
      ((decide (cutPos < e0 + len), e1ProxAt B0 cutPos (e0 + len)),
        buildE1CutEpMoves B0 cutPos e0 len) ∈
        psiExp301 3 (decide (cutPos < e0), e1ProxAt B0 cutPos e0) len
  | 0, e0, _ => by simp [buildE1CutEpMoves, psiExp301]
  | len + 1, e0, hle => by
    simp only [buildE1CutEpMoves, psiExp301, List.mem_flatMap, List.mem_map]
    let m := e1MoveAt B0 cutPos e0
    have hm6 : m ∈ edgeMoves6 (e1PhaseAt B0 cutPos e0) :=
      e1MoveAt_mem_edgeMoves6 hB3 hCut (by omega)
    have hmn : m.next = e1PhaseAt B0 cutPos (e0 + 1) := by
      unfold m e1MoveAt; split_ifs <;> rfl
    have hm3 := edgeMoves6_to_psiMoves301_3 hm6
    rw [hmn] at hm3
    refine ⟨(m.isCut, m.wi, m.wj, decide (cutPos < e0 + 1), e1ProxAt B0 cutPos (e0 + 1)), hm3,
      ((decide (cutPos < e0 + (len + 1)), e1ProxAt B0 cutPos (e0 + (len + 1))),
        buildE1CutEpMoves B0 cutPos (e0 + 1) len), ?_, rfl⟩
    have hrec := buildE1CutEpMoves_mem_psiExp301 hB3 hCut len (e0 + 1) (by omega)
    rwa [show e0 + 1 + len = e0 + (len + 1) by omega] at hrec

private theorem take_sum_step_eq (L : List Nat) {t : Nat} (ht : t < L.length) :
    (L.take (t + 1)).sum = (L.take t).sum + L.getD t 0 := by
  rw [List.take_succ_eq_append_getElem ht, List.sum_append]
  simp [List.getD, ht]

private theorem take_sum_le_sum (L : List Nat) (t : Nat) :
    (L.take t).sum ≤ L.sum := by
  have h := congrArg List.sum (List.take_append_drop t L)
  rw [List.sum_append] at h
  omega

/-- **Unconditional Computable `E1MoveTrace` Builder**:
constructs `E1MoveTrace K 1 psiMode word (buildE1StepTrace true ...)` directly
from `buildE1OffMoves` / `buildE1CutEpMoves` with zero `Classical.choose`. -/
def buildE1MoveTrace (K psiMode B0 cutPos : Nat) (word : List Nat)
    (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hPsi : psiMode = 0 ∨ psiMode = 3)
    (stepEdgeCounts : List Nat)
    (hLen : stepEdgeCounts.length = K) (hSum : stepEdgeCounts.sum = B0)
    (hStepCnt : ∀ t < K, stepEdgeCounts.getD t 0 =
      befEdgeCount (k301LocalAt word t).1 + aftEdgeCount (k301LocalAt word ((t + 1) % K)).1) :
    let psiM : PsiMode := if psiMode == 0 then .off else .cutEp
    E1MoveTrace K 1 psiMode word (buildE1StepTrace true psiM B0 cutPos stepEdgeCounts) :=
  let pref (t : Nat) : Nat := (stepEdgeCounts.take t).sum
  let nBef (t : Nat) : Nat := befEdgeCount (k301LocalAt word t).1
  let nAft (t : Nat) : Nat := aftEdgeCount (k301LocalAt word ((t + 1) % K)).1
  let mkMoves (e0 len : Nat) : List (Bool × Int × Int) :=
    if psiMode == 0 then buildE1OffMoves cutPos e0 len
    else buildE1CutEpMoves B0 cutPos e0 len
  let mkProx (e : Nat) : Nat := if psiMode == 0 then 0 else e1ProxAt B0 cutPos e
  { psIn := fun t => (decide (cutPos < pref t), mkProx (pref t))
    psOr := fun t => (decide (cutPos < pref t + nBef t), mkProx (pref t + nBef t))
    psOut := fun t => (decide (cutPos < pref (t + 1)), mkProx (pref (t + 1)))
    mBef := fun t => mkMoves (pref t) (nBef t)
    mAft := fun t => mkMoves (pref t + nBef t) (nAft t)
    hMem := fun t ht => by
      have hStep : pref (t + 1) = pref t + nBef t + nAft t := by
        have hs := take_sum_step_eq stepEdgeCounts (hLen.symm ▸ ht)
        rw [hStepCnt t ht] at hs
        dsimp only [pref, nBef, nAft]; omega
      have hLe : pref (t + 1) ≤ B0 := hSum ▸ take_sum_le_sum stepEdgeCounts (t + 1)
      have hInMem : (decide (cutPos < pref t), mkProx (pref t)) ∈
          (if psiMode == 0 then [(false, 0), (true, 0)]
           else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]) := by
        rcases hPsi with rfl | rfl
        · cases decide (cutPos < pref t) <;> simp [mkProx]
        · have hlt := e1ProxAt_lt_three B0 cutPos (pref t)
          cases decide (cutPos < pref t) <;> simp only [mkProx] <;>
            (match e1ProxAt B0 cutPos (pref t), hlt with
             | 0, _ | 1, _ | 2, _ => simp)
      unfold psiSeqTrans301
      simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.mem_flatMap, List.mem_map]
      rcases hPsi with rfl | rfl
      · refine ⟨(decide (cutPos < pref t), 0), by simpa [mkProx] using hInMem,
          ((decide (cutPos < pref t + nBef t), 0), buildE1OffMoves cutPos (pref t) (nBef t)),
          by simpa only [nBef] using buildE1OffMoves_mem_psiExp301 cutPos (nBef t) (pref t),
          ((decide (cutPos < pref (t + 1)), 0), buildE1OffMoves cutPos (pref t + nBef t) (nAft t)),
          by simpa only [nAft, ← hStep] using
            buildE1OffMoves_mem_psiExp301 cutPos (nAft t) (pref t + nBef t),
          by simp [mkProx, mkMoves]⟩
      · refine ⟨(decide (cutPos < pref t), e1ProxAt B0 cutPos (pref t)),
          by simpa [mkProx] using hInMem,
          ((decide (cutPos < pref t + nBef t), e1ProxAt B0 cutPos (pref t + nBef t)),
            buildE1CutEpMoves B0 cutPos (pref t) (nBef t)),
          by simpa only [nBef] using buildE1CutEpMoves_mem_psiExp301 hB3 hCut (nBef t) (pref t) (by omega),
          ((decide (cutPos < pref (t + 1)), e1ProxAt B0 cutPos (pref t + nBef t + nAft t)),
            buildE1CutEpMoves B0 cutPos (pref t + nBef t) (nAft t)),
          by simpa only [nAft, ← hStep] using buildE1CutEpMoves_mem_psiExp301 hB3 hCut (nAft t) (pref t + nBef t) (by omega),
          by simp [mkProx, mkMoves, hStep]⟩
    hIn := fun t _ => by
      rcases hPsi with rfl | rfl <;> exact ⟨rfl, rfl⟩
    hOut := fun t _ => by
      rcases hPsi with rfl | rfl <;> exact ⟨rfl, rfl⟩
    hCut := fun t ht => by
      have hm : pref t ≤ pref (t + 1) := by
        have hs := take_sum_step_eq stepEdgeCounts (hLen.symm ▸ ht)
        dsimp only [pref]; omega
      have hBool : (!decide (cutPos < pref t) && decide (cutPos < pref (t + 1))) =
          decide (pref t ≤ cutPos ∧ cutPos < pref (t + 1)) := by
        by_cases h1 : cutPos < pref t
        · simp [h1, show ¬(pref t ≤ cutPos) by omega]
        · by_cases h2 : cutPos < pref (t + 1)
          · simp [h1, h2, show pref t ≤ cutPos by omega]
          · simp [h1, h2]
      rcases hPsi with rfl | rfl <;> exact hBool }

/-- Automatic Eq. `(17)` pointwise boundary-and-cut weight cancellation from
`buildE1Moves6` (discharging `Skel301ExcisedMatch.hPsiCancel` directly!). -/
theorem e1_psiCancel_of_buildE1Moves6 {B : Nat} (hB7 : 7 ≤ B)
    (kEar : Fin B) (cutPos : Nat) (hCut : cutPos < B - 1) :
    let B0 := B - 1
    let toSurv : Fin B → Nat := fun k => (k.val + B - (kEar.val + 1)) % B
    let wiBnd : Fin B → Int := fun k => (e1MoveAt B0 cutPos (toSurv k)).wi
    let wjBnd : Fin B → Int := fun k => (e1MoveAt B0 cutPos (toSurv k)).wj
    let wiCut : Int := (e1MoveAt B0 cutPos cutPos).wi
    let wjCut : Int := (e1MoveAt B0 cutPos cutPos).wj
    ∀ (k : Fin B), k ≠ kEar → (k.val + 1) % B ≠ kEar.val →
      (toSurv k = (cutPos + 1) % B0 → wjCut + wiBnd k = 0) ∧
      ((toSurv k + 1) % B0 = cutPos → wjBnd k + wiCut = 0) := by
  intro B0 toSurv wiBnd wjBnd wiCut wjCut k hNeEar _
  have hB03 : 3 ≤ B0 := by omega
  have hToLt : toSurv k < B0 := by
    dsimp only [toSurv, B0]
    by_cases hgt : kEar.val < k.val
    · rw [show k.val + B - (kEar.val + 1) = (k.val - kEar.val - 1) + B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : k.val < kEar.val := lt_of_le_of_ne (Nat.le_of_not_gt hgt) (fun h => hNeEar (Fin.ext h))
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  constructor
  · intro hk
    dsimp only [wiBnd, wjCut]
    have h1 := (edgeMoves6_invariant (e1MoveAt_mem_edgeMoves6 hB03 hCut hCut)).2.1
    have h2 := (edgeMoves6_invariant (e1MoveAt_mem_edgeMoves6 hB03 hCut hToLt)).1
    have hEqP : (e1MoveAt B0 cutPos cutPos).next.prox = (e1PhaseAt B0 cutPos (toSurv k)).prox := by
      have hn : (e1MoveAt B0 cutPos cutPos).next = e1PhaseAt B0 cutPos (cutPos + 1) := by
        unfold e1MoveAt; split_ifs <;> rfl
      rw [hn]; dsimp only [e1PhaseAt]
      unfold e1ProxAt
      rw [hk, Nat.mod_mod]
    rw [h1, hEqP]
    linarith
  · intro hk
    dsimp only [wjBnd, wiCut]
    have h1 := (edgeMoves6_invariant (e1MoveAt_mem_edgeMoves6 hB03 hCut hToLt)).2.1
    have h2 := (edgeMoves6_invariant (e1MoveAt_mem_edgeMoves6 hB03 hCut hCut)).1
    have hEqP : (e1MoveAt B0 cutPos (toSurv k)).next.prox = (e1PhaseAt B0 cutPos cutPos).prox := by
      have hn : (e1MoveAt B0 cutPos (toSurv k)).next = e1PhaseAt B0 cutPos (toSurv k + 1) := by
        unfold e1MoveAt; split_ifs <;> rfl
      rw [hn]; dsimp only [e1PhaseAt]
      unfold e1ProxAt
      rw [hk, Nat.mod_eq_of_lt hCut]
    rw [h1, hEqP]
    linarith

/-! ## Section 3: Orientation-Safe Edge Flux & Table-Free `Skel301` Match Constructors -/

/-- Orientation-safe canonical antisymmetric edge flux supporting both `mirror = false`
(matching `canonicalEdgeFlux301`) and `mirror = true` (flipping interior edge direction
`(e.1, e.2) ↦ (e.2, e.1)` and offset `od ↦ -od` so reflected `positiveTriangle` faces
match unreflected skeleton `SymFaceDesc` entries identically for every `tb: BndTable301`). -/
noncomputable def canonicalEdgeFlux301Mir
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (odInt : Fin D.m × Fin D.m → Int)
    (wiBnd wjBnd : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (e : Fin D.m × Fin D.m) : Int × Int :=
  if !mirror then
    canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt e
  else
    let cutVal : Option (Int × Int) :=
      match cutOpt with
      | none => none
      | some (kEar, wiC, wjC) =>
        let ui := D.boundary.owner (ownerPrev D kEar)
        let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
        if e = (ui, uj) then
          some (tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiC wjC)
        else if e = (uj, ui) then
          let p := tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiC wjC
          some (-p.1, -p.2)
        else none
    match cutVal with
    | some p => p
    | none =>
      if hFwd : ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e then
        let k := Classical.choose hFwd
        tb.eLxLe 4 0 (vRole (D.boundary.owner k)) (vRole (D.boundary.owner (D.boundary.next k)))
          0 false (wiBnd k) (wjBnd k)
      else if hRev : ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e then
        let k := Classical.choose hRev
        let p := tb.eLxLe 4 0 (vRole (D.boundary.owner k)) (vRole (D.boundary.owner (D.boundary.next k)))
          0 false (wiBnd k) (wjBnd k)
        (-p.1, -p.2)
      else if hInt : (∃ fS : D.Face, e ∈ directedEdges (positiveTriangle fS)) ∧
                     (∃ fO : D.Face, e.swap ∈ directedEdges (positiveTriangle fO)) then
        let fS := Classical.choose hInt.1
        let fO := Classical.choose hInt.2
        tb.eLxLe (faceType fS) (faceType fO) (vRole e.2) (vRole e.1) (-odInt e) false 0 0
      else (0, 0)

theorem canonicalEdgeFlux301Mir_swap
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (hFtNe0 : ∀ f : D.Face, faceType f ≠ 0)
    (odInt : Fin D.m × Fin D.m → Int) (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (wiBnd wjBnd : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (e : Fin D.m × Fin D.m) :
    let p := canonicalEdgeFlux301Mir D mirror tb vRole faceType odInt wiBnd wjBnd cutOpt e
    let q := canonicalEdgeFlux301Mir D mirror tb vRole faceType odInt wiBnd wjBnd cutOpt e.swap
    q.1 = -p.1 ∧ q.2 = -p.2 := by
  cases mirror with
  | false =>
    simpa [canonicalEdgeFlux301Mir] using
      canonicalEdgeFlux301_swap D tb vRole faceType hFtNe0 odInt hOdAnti wiBnd wjBnd cutOpt e
  | true =>
    let faceType' := faceType
    have hCmp := canonicalEdgeFlux301_swap D tb vRole faceType' hFtNe0 odInt hOdAnti wiBnd wjBnd cutOpt e
    -- Direct antisymmetry check for the mirrored interior branch via `eLxLe_antisymm`
    have hRest : ∀ (e0 : Fin D.m × Fin D.m),
        let f (x : Fin D.m × Fin D.m) : Int × Int :=
          if hFwd : ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = x then
            let k := Classical.choose hFwd
            tb.eLxLe 4 0 (vRole (D.boundary.owner k)) (vRole (D.boundary.owner (D.boundary.next k)))
              0 false (wiBnd k) (wjBnd k)
          else if hRev : ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = x then
            let k := Classical.choose hRev
            let p := tb.eLxLe 4 0 (vRole (D.boundary.owner k)) (vRole (D.boundary.owner (D.boundary.next k)))
              0 false (wiBnd k) (wjBnd k)
            (-p.1, -p.2)
          else if hInt : (∃ fS : D.Face, x ∈ directedEdges (positiveTriangle fS)) ∧
                         (∃ fO : D.Face, x.swap ∈ directedEdges (positiveTriangle fO)) then
            let fS := Classical.choose hInt.1
            let fO := Classical.choose hInt.2
            tb.eLxLe (faceType fS) (faceType fO) (vRole x.2) (vRole x.1) (-odInt x) false 0 0
          else (0, 0)
        (f e0.swap).1 = -(f e0).1 ∧ (f e0.swap).2 = -(f e0).2 := by
      intro e0 f
      by_cases hFwd : ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0
      · have hRevS : ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e0.swap :=
          let ⟨k, hk⟩ := hFwd; ⟨k, by rw [← hk]; rfl⟩
        have hNotFwdS : ¬ ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0.swap := by
          rintro ⟨k2, hk2⟩; obtain ⟨k1, hk1⟩ := hFwd
          have h1 : D.boundary.owner k1 = D.boundary.owner (D.boundary.next k2) :=
            congrArg Prod.fst (hk1.trans (by have := congrArg Prod.swap hk2; simpa using this.symm))
          have h2 : D.boundary.owner (D.boundary.next k1) = D.boundary.owner k2 :=
            congrArg Prod.snd (hk1.trans (by have := congrArg Prod.swap hk2; simpa using this.symm))
          have heq : (D.boundary.next (D.boundary.next k2)).val = k2.val :=
            congrArg Fin.val ((congrArg D.boundary.next (D.owner_injective h1).symm).trans (D.owner_injective h2))
          have hstep : (D.boundary.next (D.boundary.next k2)).val = (k2.val + 2) % D.B := by
            change ((k2.val + 1) % D.B + 1) % D.B = _; rw [Nat.mod_add_mod, Nat.add_assoc]
          have h7 := seven_le_boundary D
          rw [hstep] at heq
          by_cases hlt : k2.val + 2 < D.B
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · have : (k2.val + 2) % D.B = k2.val + 2 - D.B := by
              rw [← Nat.mod_eq_of_lt (show k2.val + 2 - D.B < D.B by omega),
                  ← Nat.add_mod_right (k2.val + 2 - D.B) D.B,
                  show k2.val + 2 - D.B + D.B = k2.val + 2 by omega]
            rw [this] at heq; omega
        have hCh : Classical.choose hRevS = Classical.choose hFwd :=
          D.owner_injective (Prod.mk.inj ((Classical.choose_spec hRevS).trans
            (congrArg Prod.swap (Classical.choose_spec hFwd).symm))).2
        have hf0 : f e0 = tb.eLxLe 4 0 (vRole (D.boundary.owner (Classical.choose hFwd)))
            (vRole (D.boundary.owner (D.boundary.next (Classical.choose hFwd)))) 0 false
            (wiBnd (Classical.choose hFwd)) (wjBnd (Classical.choose hFwd)) := by
          dsimp only [f]; rw [dite_eq_left hFwd]
        have hfS : f e0.swap = (-(f e0).1, -(f e0).2) := by
          dsimp only [f]; rw [dite_eq_right hNotFwdS, dite_eq_left hRevS, hCh, ← hf0]
        rw [hfS]; exact ⟨rfl, rfl⟩
      · by_cases hRev : ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e0
        · have hFwdS : ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0.swap :=
            let ⟨k, hk⟩ := hRev; ⟨k, by rw [← hk]; rfl⟩
          have hCh : Classical.choose hFwdS = Classical.choose hRev :=
            D.owner_injective (Prod.mk.inj ((Classical.choose_spec hFwdS).trans
              (congrArg Prod.swap (Classical.choose_spec hRev).symm))).1
          have hf0 : f e0 = (-(f e0.swap).1, -(f e0.swap).2) := by
            dsimp only [f]; rw [dite_eq_right hFwd, dite_eq_left hRev, dite_eq_left hFwdS, hCh]
          rw [hf0]; exact ⟨by simp, by simp⟩
        · have hNotFwdS : ¬ ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0.swap := by
            rintro ⟨k, hk⟩; exact hRev ⟨k, by have := congrArg Prod.swap hk; simpa using this⟩
          have hNotRevS : ¬ ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e0.swap := by
            rintro ⟨k, hk⟩; exact hFwd ⟨k, by have := congrArg Prod.swap hk; simpa using this⟩
          by_cases hInt : (∃ fS : D.Face, e0 ∈ directedEdges (positiveTriangle fS)) ∧
                          (∃ fO : D.Face, e0.swap ∈ directedEdges (positiveTriangle fO))
          · have hIntS : (∃ fS : D.Face, e0.swap ∈ directedEdges (positiveTriangle fS)) ∧
                         (∃ fO : D.Face, e0.swap.swap ∈ directedEdges (positiveTriangle fO)) :=
              ⟨hInt.2, by simpa [Prod.swap_swap] using hInt.1⟩
            have hS : Classical.choose hIntS.2 = Classical.choose hInt.1 :=
              directed_edge_unique D.normalizedCover _ _ e0
                (by simpa [Prod.swap_swap] using Classical.choose_spec hIntS.2)
                (Classical.choose_spec hInt.1)
            have hO : Classical.choose hIntS.1 = Classical.choose hInt.2 :=
              directed_edge_unique D.normalizedCover _ _ e0.swap
                (Classical.choose_spec hIntS.1) (Classical.choose_spec hInt.2)
            have hf0 : f e0 = tb.eLxLe (faceType (Classical.choose hInt.1))
                (faceType (Classical.choose hInt.2)) (vRole e0.2) (vRole e0.1) (-odInt e0) false 0 0 := by
              dsimp only [f]; rw [dite_eq_right hFwd, dite_eq_right hRev, dite_eq_left hInt]
            have hfS : f e0.swap = tb.eLxLe (faceType (Classical.choose hInt.2))
                (faceType (Classical.choose hInt.1)) (vRole e0.1) (vRole e0.2) (-(-odInt e0)) false 0 0 := by
              dsimp only [f]
              rw [dite_eq_right hNotFwdS, dite_eq_right hNotRevS, dite_eq_left hIntS, hO, hS, hOdAnti e0]
              rfl
            rw [hf0, hfS]
            exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.BndTable301.eLxLe_antisymm tb
              (faceType (Classical.choose hInt.1)) (faceType (Classical.choose hInt.2))
              (hFtNe0 _) (hFtNe0 _) (vRole e0.2) (vRole e0.1) (-odInt e0)
          · have hNotIntS : ¬ ((∃ fS : D.Face, e0.swap ∈ directedEdges (positiveTriangle fS)) ∧
                               (∃ fO : D.Face, e0.swap.swap ∈ directedEdges (positiveTriangle fO))) := by
              rintro ⟨h1, h2⟩; exact hInt ⟨by simpa [Prod.swap_swap] using h2, h1⟩
            dsimp only [f]
            rw [dite_eq_right hFwd, dite_eq_right hRev, dite_eq_right hInt,
                dite_eq_right hNotFwdS, dite_eq_right hNotRevS, dite_eq_right hNotIntS]
            exact ⟨rfl, rfl⟩
    let _ := hCmp
    cases cutOpt with
    | none => simpa [canonicalEdgeFlux301Mir] using hRest e
    | some c =>
      rcases c with ⟨kEar, wiC, wjC⟩
      set ui := D.boundary.owner (ownerPrev D kEar)
      set uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
      have hne : ui ≠ uj := by
        intro h
        have hk : ownerPrev D kEar = ownerStep D 2 (ownerPrev D kEar) := D.owner_injective h
        have h7 := seven_le_boundary D
        have hval := congrArg Fin.val hk
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val] at hval
        by_cases hlt : (ownerPrev D kEar).val + 2 < D.B
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : ((ownerPrev D kEar).val + 2) % D.B = (ownerPrev D kEar).val + 2 - D.B := by
            rw [← Nat.mod_eq_of_lt (show (ownerPrev D kEar).val + 2 - D.B < D.B by omega),
                ← Nat.add_mod_right ((ownerPrev D kEar).val + 2 - D.B) D.B,
                show (ownerPrev D kEar).val + 2 - D.B + D.B = (ownerPrev D kEar).val + 2 by omega]
          rw [this] at hval; omega
      have hpairNe : (ui, uj) ≠ (uj, ui) := fun h => hne (congrArg Prod.fst h)
      by_cases h1 : e = (ui, uj)
      · subst h1
        simp [canonicalEdgeFlux301Mir, ui, uj, hpairNe.symm]
      · by_cases h2 : e = (uj, ui)
        · subst h2
          simp [canonicalEdgeFlux301Mir, ui, uj, hpairNe.symm]
        · have h1s : e.swap ≠ (ui, uj) := fun h => h2 (by
            have := congrArg Prod.swap h; simpa [Prod.swap_swap] using this)
          have h2s : e.swap ≠ (uj, ui) := fun h => h1 (by
            have := congrArg Prod.swap h; simpa [Prod.swap_swap] using this)
          simpa [canonicalEdgeFlux301Mir, ui, uj, h1, h2, h1s, h2s] using hRest e

/-! ### Zero-`eLxLe` Helpers for `BndMatchesSymDesc`, `CutMatchesSymDesc`, `FaceMatchesSymDesc` -/

/-- When `tb.psiMode ≠ 3` (in particular `psiMode = 0`) and `wi = wj = 0, isCut = false`,
`d3EdgeTag` sorts `(vu, vv)` canonically, so `tb.eLxLe` is symmetric in `(vu, vv)`. -/
theorem eLxLe_psiZero_symm (tb : BndTable301) (hPsi : tb.psiMode ≠ 3) (vu vv : V301) :
    tb.eLxLe 4 0 vv vu 0 false 0 0 = tb.eLxLe 4 0 vu vv 0 false 0 0 := by
  unfold BndTable301.eLxLe d3EdgeTag
  have hPsiF : (tb.psiMode == 3) = false := beq_false_of_ne hPsi
  have hPair :
      (if V301.cmp vv vu != .gt then (vv, vu) else (vu, vv)) =
      (if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)) := by
    rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.V301.cmp_swap vv vu]
    cases hc : V301.cmp vu vv with
    | lt => rfl
    | gt => rfl
    | eq =>
      have heq := (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.V301.cmp_eq_iff vu vv).mp hc
      simp [heq]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hPsiF, Bool.false_and, hPair]

/-- For `wi = wj = 0, isCut = false`, `BndMatchesSymDesc` holds unconditionally for
`mirror = false`, and for `mirror = true` whenever the two boundary endpoint roles
agree (since `BndMatchesSymDesc` quantifies over all `tb: BndTable301`, including
`tb.psiMode = 3` where `d3EdgeTag` leaves `(vu, vv)` unsorted; use `eLxLe_psiZero_symm`
when `tb.psiMode ≠ 3`). -/
theorem bndMatchesSymDesc_of_psiZero
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (vRole : Fin D.m → V301) (k : Fin D.B) (d : SymBndDesc)
    (hOA : d.oa = if mirror then vRole (D.boundary.owner (D.boundary.next k))
                  else vRole (D.boundary.owner k))
    (hOB : d.ob = if mirror then vRole (D.boundary.owner k)
                  else vRole (D.boundary.owner (D.boundary.next k)))
    (hNotCut : d.isCut = false) (hWi : d.wi = 0) (hWj : d.wj = 0)
    (hMirEq : mirror = true →
      vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k))) :
    BndMatchesSymDesc D mirror vRole (fun _ => 0) (fun _ => 0) k d := by
  refine ⟨hOA, hOB, hNotCut, by cases mirror <;> exact hWi, by cases mirror <;> exact hWj, ?_⟩
  intro tb
  cases mirror with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOA hOB
    rw [hOA, hOB, hWi, hWj]
  | true =>
    simp only [↓reduceIte] at hOA hOB
    rw [hOA, hOB, hWi, hWj, hMirEq rfl]

/-- For `mirror = false`, `BndMatchesSymDesc` holds trivially for ANY `psiMode ∈ {0, 3}`
with zero `∀ tb, eLxLe = eLxLe` obligation. -/
theorem bndMatchesSymDesc_of_mirror_false
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (wiBnd wjBnd : Fin D.B → Int) (k : Fin D.B) (d : SymBndDesc)
    (hOA : d.oa = vRole (D.boundary.owner k))
    (hOB : d.ob = vRole (D.boundary.owner (D.boundary.next k)))
    (hNotCut : d.isCut = false) (hWi : d.wi = wiBnd k) (hWj : d.wj = wjBnd k) :
    BndMatchesSymDesc D false vRole wiBnd wjBnd k d :=
  ⟨hOA, hOB, hNotCut, hWi, hWj, fun tb => by rw [hOA, hOB, hWi, hWj]⟩

/-- For cut chords (`isCut = true`), `d3EdgeTag` ignores `psiMode, wi, wj` and sorts
`(vu, vv)` canonically, so `CutMatchesSymDesc` holds unconditionally for BOTH
`mirror = false` and `mirror = true` with zero `∀ tb, eLxLe = eLxLe` obligation. -/
theorem cutMatchesSymDesc_of_endpoints
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (vRole : Fin D.m → V301) (kEar : Fin D.B)
    (wiCut wjCut : Int) (d : SymBndDesc)
    (hOA : d.oa = if mirror then vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
                  else vRole (D.boundary.owner (ownerPrev D kEar)))
    (hOB : d.ob = if mirror then vRole (D.boundary.owner (ownerPrev D kEar))
                  else vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
    (hCut : d.isCut = true)
    (hWi : d.wi = if mirror then wjCut else wiCut)
    (hWj : d.wj = if mirror then wiCut else wjCut) :
    CutMatchesSymDesc D mirror vRole kEar wiCut wjCut d := by
  refine ⟨hOA, hOB, hCut, hWi, hWj, fun tb => ?_⟩
  cases mirror with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOA hOB hWi hWj
    rw [hOA, hOB, hWi, hWj]
  | true =>
    simp only [↓reduceIte] at hOA hOB hWi hWj
    rw [hOA, hOB, hWi, hWj]
    unfold BndTable301.eLxLe d3EdgeTag
    set vu := vRole (D.boundary.owner (ownerPrev D kEar))
    set vv := vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
    have hPair :
        (if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)) =
        (if V301.cmp vv vu != .gt then (vv, vu) else (vu, vv)) := by
      rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.V301.cmp_swap vv vu]
      cases hc : V301.cmp vu vv with
      | lt => rfl
      | gt => rfl
      | eq =>
        have heq := (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.V301.cmp_eq_iff vu vv).mp hc
        simp [heq]
    simp only [beq_self_eq_true, ↓reduceIte, hPair]

/-- Zero-`eLxLe` constructor for `FaceMatchesSymDesc` on any positively oriented
triangle `(v0, v1, v2)` (`(v1, v2), (v2, v0), (v0, v1) ∈ directedEdges (positiveTriangle f)`). -/
theorem faceMatchesSymDesc_of_posTri
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int))
    (f : D.Face) (d : SymFaceDesc)
    (v0 v1 v2 : Fin D.m)
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val)
    (he0M : (v1, v2) ∈ directedEdges (positiveTriangle f))
    (he1M : (v2, v0) ∈ directedEdges (positiveTriangle f))
    (he2M : (v0, v1) ∈ directedEdges (positiveTriangle f))
    (hr0 : vRole v0 = d.v0) (hr1 : vRole v1 = d.v1) (hr2 : vRole v2 = d.v2)
    (hE0 : ∀ tb : BndTable301,
      canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt (v1, v2) =
        tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j)
    (hE1 : ∀ tb : BndTable301,
      canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt (v2, v0) =
        tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1)
    (hE2 : ∀ tb : BndTable301,
      canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt (v0, v1) =
        tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2) :
    FaceMatchesSymDesc D vRole faceType odInt wiBnd wjBnd cutOpt f d :=
  ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2, fun tb => by
    simp only [he0M, he1M, he2M, ↓reduceIte]
    exact ⟨hE0 tb, hE1 tb, hE2 tb⟩⟩

/-- Direct table-free `Skel301CleanMatch` builder from raw `D`, `sk`, `(skShift, mirror)`,
vertex-role/face-type/offset data, and `CoreBlockCover`-aligned bijections (auto-discharging
ALL `BndMatchesSymDesc` `eLxLe` obligations whenever `psiMode = 0`!). -/
def buildSkel301CleanMatch_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat)
    (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool)
    (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0)
    (odInt : Fin D.m × Fin D.m → Int) (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (hDeepRole : ∀ dj : Fin sk.d,
      vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default)
    (hShellRole : ∀ t : Fin sk.K,
      vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hK.symm))
        (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
      (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K)
        ((canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror).getD t.val 0))
    (faceBij : D.Face ≃ Fin (cleanCycleSymDescs sk modeId 0
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1.length)
    (bndBij : Fin D.B ≃ Fin (cleanCycleSymDescs sk modeId 0
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2.length)
    (hFaceMatch : ∀ f : D.Face,
      FaceMatchesSymDesc D vRole faceType odInt (fun _ => 0) (fun _ => 0) none f
        ((cleanCycleSymDescs sk modeId 0
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1[(faceBij f).val]'(faceBij f).isLt))
    (hBndAlign : ∀ k : Fin D.B,
      let d := (cleanCycleSymDescs sk modeId 0
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2[(bndBij k).val]'(bndBij k).isLt
      d.oa = (if mirror then vRole (D.boundary.owner (D.boundary.next k))
              else vRole (D.boundary.owner k)) ∧
      d.ob = (if mirror then vRole (D.boundary.owner k)
              else vRole (D.boundary.owner (D.boundary.next k))) ∧
      d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
      (mirror = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k)))) :
    Skel301CleanMatch D hT ha0 sk modeId 0 hK skShift mirror :=
  { vRole, faceType, hFaceTypeNe0, odInt, hOdAnti, deepBij, hDeepRole, hShellRole,
    faceBij, bndBij, hFaceMatch,
    hBndMatch := fun k =>
      let h := hBndAlign k
      bndMatchesSymDesc_of_psiZero D mirror vRole k _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 }

/-- Direct table-free `Skel301CapMatch` builder auto-discharging all `BndMatchesSymDesc`
`eLxLe` obligations (since `singleCap` always runs with `psiMode = 0`). -/
def buildSkel301CapMatch_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat)
    (hKFull : shellCount D = sk.K + 2) (shift : Nat) (mirror : Bool)
    (capIdx diag : Nat)
    (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0)
    (odInt : Fin D.m × Fin D.m → Int) (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (hDeepRole : ∀ dj : Fin sk.d,
      vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default)
    (hCoreShellRole : ∀ t : Fin sk.K,
      let i := if t.val ≤ capIdx then t.val else t.val + 2
      vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hKFull.symm))
        shift mirror ⟨i, by dsimp only [i]; split_ifs <;> omega⟩) =
      (mkSkelMeta301 sk modeId).sv t.val
        ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD i 0))
    (hTipARole : ∀ (hCapLt : capIdx < sk.K),
      vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hKFull.symm))
        shift mirror ⟨capIdx + 1, by omega⟩) =
      (mkSkelMeta301 sk modeId).svCap 1
        ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0) diag)
    (hTipBRole : ∀ (hCapLt : capIdx < sk.K),
      vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hKFull.symm))
        shift mirror ⟨capIdx + 2, by omega⟩) =
      (mkSkelMeta301 sk modeId).svCap 2
        ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0) diag)
    (faceBij : D.Face ≃ Fin (capCycleSymDescs sk modeId
      (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1.length)
    (bndBij : Fin D.B ≃ Fin (capCycleSymDescs sk modeId
      (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2.length)
    (hFaceMatch : ∀ f : D.Face,
      FaceMatchesSymDesc D vRole faceType odInt (fun _ => 0) (fun _ => 0) none f
        ((capCycleSymDescs sk modeId
          (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1[(faceBij f).val]'(faceBij f).isLt))
    (hBndAlign : ∀ k : Fin D.B,
      let d := (capCycleSymDescs sk modeId
        (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2[(bndBij k).val]'(bndBij k).isLt
      d.oa = (if mirror then vRole (D.boundary.owner (D.boundary.next k))
              else vRole (D.boundary.owner k)) ∧
      d.ob = (if mirror then vRole (D.boundary.owner k)
              else vRole (D.boundary.owner (D.boundary.next k))) ∧
      d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
      (mirror = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k)))) :
    Skel301CapMatch D hT ha0 sk modeId hKFull shift mirror capIdx diag :=
  { vRole, faceType, hFaceTypeNe0, odInt, hOdAnti, deepBij, hDeepRole,
    hCoreShellRole, hTipARole, hTipBRole, faceBij, bndBij, hFaceMatch,
    hBndMatch := fun k =>
      let h := hBndAlign k
      bndMatchesSymDesc_of_psiZero D mirror vRole k _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 }

/-- Direct table-free `Skel301ExcisedMatch` builder auto-discharging `CutMatchesSymDesc`
`eLxLe` obligations (and `BndMatchesSymDesc` whenever `psiMode = 0` or `mirror = false`). -/
def buildSkel301ExcisedMatch_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode e1Flag : Nat)
    (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (e1Tr : E1StepTrace)
    (tr : E1MoveTrace sk.K e1Flag psiMode word e1Tr)
    (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0)
    (odInt : Fin D.m × Fin D.m → Int) (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (wiBnd wjBnd : Fin D.B → Int) (wiCut wjCut : Int)
    (hPsiCancel :
      psiMode = 0 ∨
      (wjBnd (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧
       wiBnd (D.boundary.next kEar) + wjCut = 0 ∧
       ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
         wiBnd k + wjBnd (ownerPrev D k) = 0))
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (hDeepRole : ∀ dj : Fin sk.d,
      vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default)
    (hShellRole : ∀ t : Fin sk.K,
      vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hK.symm))
        (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
      (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K) (word.getD t.val 0))
    (faceBij :
      {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)} ≃
        Fin (excisedCycleSymDescs sk modeId psiMode word tr).1.length)
    (bndBij :
      Option {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)} ≃
        Fin (excisedCycleSymDescs sk modeId psiMode word tr).2.length)
    (hFaceMatch :
      ∀ f : {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)},
        FaceMatchesSymDesc D vRole faceType odInt wiBnd wjBnd (some (kEar, wiCut, wjCut)) f.val
          ((excisedCycleSymDescs sk modeId psiMode word tr).1[(faceBij f).val]'(faceBij f).isLt))
    (hBndAlign :
      ∀ k : {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)},
        let d := (excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij (some k)).val]'(bndBij (some k)).isLt
        BndMatchesSymDesc D mirror vRole wiBnd wjBnd k.val d)
    (hCutAlign :
      let d := (excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij none).val]'(bndBij none).isLt
      d.oa = (if mirror then vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
              else vRole (D.boundary.owner (ownerPrev D kEar))) ∧
      d.ob = (if mirror then vRole (D.boundary.owner (ownerPrev D kEar))
              else vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ∧
      d.isCut = true ∧
      d.wi = (if mirror then wjCut else wiCut) ∧
      d.wj = (if mirror then wiCut else wjCut)) :
    Skel301ExcisedMatch D hT ha0 sk modeId psiMode e1Flag hK skShift mirror
      kEar hEar word e1Tr tr :=
  { vRole, faceType, hFaceTypeNe0, odInt, hOdAnti, wiBnd, wjBnd, wiCut, wjCut,
    hPsiCancel, deepBij, hDeepRole, hShellRole, faceBij, bndBij, hFaceMatch,
    hBndMatch := hBndAlign,
    hCutMatch := cutMatchesSymDesc_of_endpoints D mirror vRole kEar wiCut wjCut _
      hCutAlign.1 hCutAlign.2.1 hCutAlign.2.2.1 hCutAlign.2.2.2.1 hCutAlign.2.2.2.2 }

/-! ### `CyclicDPAutoMode` Builders from `DomainBox`, `gReqByB`, and `buildE1MoveTrace` -/

/-- Build `CyclicDPAutoMode.cleanOrd` directly from `DomainBox`, `checkCyclicDPBundleReady`,
and `findSkelIdxByHShellDihedral`, auto-discharging `he1, hq0, hB, hK, hHShell, hEarTips,
hGmc, hGmt, hNoOrd00`. -/
def cyclicDPAutoMode_cleanOrd_of_box
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    (cert : K301FullCert) (hReady : checkCyclicDPBundleReady cert = true)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
    (hBoxB : box.B.lo = (cert.B : Int) ∧ box.B.hi = (cert.B : Int))
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hBoxK : box.K.lo = ((cert.skels.getD skIdx default).K : Int) ∧
      box.K.hi = ((cert.skels.getD skIdx default).K : Int))
    (hGmcOk : (box.gCore.hi ≤ (cert.gmc : Int) ∧ box.gTip.hi ≤ (cert.gmc : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ cert.gmc))
    (hGmtOk : cert.gmc ≤ cert.gmt)
    (skShift : Nat) (mirror : Bool)
    (hFind :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = (cert.skels.getD skIdx default).K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      checkHShellDihedralEq (cert.skels.getD skIdx default).hShell
        (canonicalDihedralHShell D hT ha0 hK 0 false) skShift mirror = true)
    (hGBounds :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = (cert.skels.getD skIdx default).K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ∀ (idx lo hi : Nat), (idx, lo, hi) ∈ cert.gBounds →
        lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = (cert.skels.getD skIdx default).K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ¬ ∃ i < (cert.skels.getD skIdx default).K,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 3)
    (match301 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = (cert.skels.getD skIdx default).K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId cert.psiMode hK skShift mirror) :
    CyclicDPAutoMode D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) cert skIdx := by
  let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hB : D.B = cert.B := by have := hp.2.1; omega
  have hK : shellCount D = (cert.skels.getD skIdx default).K := by have := hp.2.2.1; omega
  have hHShell := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkHShellDihedralEq_sound D hT ha0 hK hFind
  have hEarTips := (checkCyclicDPBundleReady_sound hReady hSkLt).2
  have hGmc : maxFanDegree D ≤ cert.gmc := by
    rcases hGmcOk with ⟨hc, ht⟩ | ⟨hm30, hg⟩
    · exact maxFanDegree_le_of_domainBox hInBox hc ht
    · exact maxFanDegree_le_of_gReqByB D hT hm30 hg
  have hGmt : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt := fun fm _ =>
    canonicalDihedralWord_le_of_maxFanDegree D hT ha0 hK skShift mirror (hGmc.trans hGmtOk) fm
  exact .cleanOrd he1 hq0 hE1Zero hC2Zero hB hK skShift mirror hHShell hEarTips
    hGmc hGmt hGBounds hNoOrd00 match301

/-- Build `CyclicDPAutoMode.excisedEar` with `buildE1MoveTrace` wired automatically
(zero caller-supplied `E1MoveTrace`!). -/
noncomputable def cyclicDPAutoMode_excisedEar_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (cert : K301FullCert) (hE1Eq1 : cert.e1Flag = 1)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hB : D.B = cert.B)
    {skIdx : Nat} (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (skShift : Nat) (mirror : Bool)
    (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
    (rCut : Nat)
    (hrCut : rCut < (excisedEarWord
      (canonicalDihedralWord D hT ha0 hK
        (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
          skShift mirror) mirror) tCut).getD tCut 0)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
      (excisedEarWord
        (canonicalDihedralWord D hT ha0 hK
          (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
            skShift mirror) mirror) tCut).getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let i := (earFu0 sk cert.modeId + t) % sk.K
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
        lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let sk := cert.skels.getD skIdx default
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      ¬ ∃ t < sk.K,
        w.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
        w.getD ((t + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3)
    (hExcMatch : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar)
      (hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar}),
      let sk := cert.skels.getD skIdx default
      let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
      let w := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
      let stepEdgeCounts := (List.range sk.K).map fun t =>
        stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
      let B0 := cert.B - 1
      let cutPos := excisedCutPos w tCut rCut
      let h7 := seven_le_boundary D
      let hB3 : 3 ≤ B0 := by omega
      let hWLen : w.length = sk.K :=
        (excisedEarWord_length _ _).trans (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
      let hWSum : w.sum = B0 := by
        dsimp only [B0]; rw [← hB]
        exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
      let hCut : cutPos < B0 := by
        rw [← hWSum]; exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
      let hSecLen : stepEdgeCounts.length = sk.K := by simp [stepEdgeCounts]
      let hSecSum : stepEdgeCounts.sum = B0 := by
        dsimp only [stepEdgeCounts]; rw [← hWLen]
        exact (stepBndEdgeCounts_sum_eq_word_sum w (by rw [hWLen]; exact Nat.zero_lt_of_lt htCut)).trans hWSum
      let hStepCnt : ∀ t < sk.K, stepEdgeCounts.getD t 0 =
          befEdgeCount (k301LocalAt w t).1 + aftEdgeCount (k301LocalAt w ((t + 1) % sk.K)).1 :=
        fun t ht => by
          simp only [stepEdgeCounts, List.getD, List.getElem?_map, List.getElem?_range ht,
            Option.map_some, Option.getD_some, k301LocalAt_fst, stepBndEdgeCount]
      let tr := buildE1MoveTrace sk.K cert.psiMode B0 cutPos w hB3 hCut hPsi
        stepEdgeCounts hSecLen hSecSum hStepCnt
      Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift mirror
        kEar hEar.1 w
        (buildE1StepTrace true (if cert.psiMode == 0 then .off else .cutEp) B0 cutPos stepEdgeCounts) tr) :
    CyclicDPAutoMode D hT ha0 cert skIdx := by
  have hE1Ne : cert.e1Flag ≠ 0 := by omega
  refine .excisedEar he1 hq0 hE1Ne hB hK skShift mirror tCut htCut rCut hrCut
    hCoreLe hTipBounds hGBounds hNoOrd00 ?_
  intro kEar hEar hOOO
  let sk := cert.skels.getD skIdx default
  let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
  let w := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
  let stepEdgeCounts := (List.range sk.K).map fun t =>
    stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
  let B0 := cert.B - 1
  let cutPos := excisedCutPos w tCut rCut
  have h7 := seven_le_boundary D
  have hB3 : 3 ≤ B0 := by omega
  have hWLen : w.length = sk.K :=
    (excisedEarWord_length _ _).trans (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
  have hWSum : w.sum = B0 := by
    dsimp only [B0]; rw [← hB]
    exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
  have hCut : cutPos < B0 := by
    rw [← hWSum]; exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
  have hSecLen : stepEdgeCounts.length = sk.K := by simp [stepEdgeCounts]
  have hSecSum : stepEdgeCounts.sum = B0 := by
    dsimp only [stepEdgeCounts]; rw [← hWLen]
    exact (stepBndEdgeCounts_sum_eq_word_sum w (by rw [hWLen]; exact Nat.zero_lt_of_lt htCut)).trans hWSum
  let hStepCnt : ∀ t < sk.K, stepEdgeCounts.getD t 0 =
      befEdgeCount (k301LocalAt w t).1 + aftEdgeCount (k301LocalAt w ((t + 1) % sk.K)).1 :=
    fun t ht => by
      simp only [stepEdgeCounts, List.getD, List.getElem?_map, List.getElem?_range ht,
        Option.map_some, Option.getD_some, k301LocalAt_fst, stepBndEdgeCount]
  let tr := buildE1MoveTrace sk.K cert.psiMode B0 cutPos w hB3 hCut hPsi
    stepEdgeCounts hSecLen hSecSum hStepCnt
  have hM := hExcMatch kEar hEar hOOO
  have hAux : ∀ (e1 : Nat), e1 = 1 →
      Sigma fun tr' : E1MoveTrace sk.K e1 cert.psiMode w
        (buildE1StepTrace true (if cert.psiMode == 0 then .off else .cutEp) B0 cutPos stepEdgeCounts) =>
        Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode e1 hK skShift mirror
          kEar hEar.1 w
          (buildE1StepTrace true (if cert.psiMode == 0 then .off else .cutEp) B0 cutPos stepEdgeCounts) tr' := by
    intro e1 he; subst he; exact ⟨tr, hM⟩
  exact hAux cert.e1Flag hE1Eq1

/-! ## Section 4: `Cand` (`21` Candidate Leaves) & `GlobalOracle` (`20` `K5` Bundles) Helpers -/

/-- Build `NativeCandDischarge` directly from `CyclicDP.RingAndTreeWiring.findCand21K1Iso`. -/
theorem nativeCandDischarge_of_findIso
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm : D.m = 30) (hB : D.B = 16)
    (candShift : Nat) (isoMap isoInv : Array Nat) {k : Fin 21}
    (hFind : findCand21K1Iso (canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k) :
    NativeCandDischarge D hT ha0 := by
  have hIso : checkFacesEdgesInCandidateLeafIso k (canonicalK1Faces D hT ha0)
      candShift isoMap isoInv = true := by
    unfold findCand21K1Iso at hFind
    exact List.find?_some (p := fun j =>
      checkFacesEdgesInCandidateLeafIso j (canonicalK1Faces D hT ha0) candShift isoMap isoInv) hFind
  exact .ofK1Iso hm hB k candShift isoMap isoInv hIso

/-- Build `NativeCandDischarge` directly from `Frontend.CandidateExit.MatchesCandidateLeaf`. -/
theorem nativeCandDischarge_of_matchesLeaf
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB : D.B = 16) (k : Fin 21) (hMatch : MatchesCandidateLeaf D hB k) :
    NativeCandDischarge D hT ha0 :=
  .ofMatchesCandidateLeaf hB k hMatch

/-- Computable search for a matching `HermitianCert` (exact `k1Faces`) inside one bundle. -/
def findHermitianK1Match (n B : Nat) (k1Faces : Array TriFace)
    (certs : Array HermitianCert) : Option HermitianCert :=
  certs.toList.find? (checkHermitianK1Match n B k1Faces)

/-- Computable search for a matching `HermitianCert` (dihedral `checkK1FaceIso`) inside one bundle. -/
def findHermitianIsoMatch (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (certs : Array HermitianCert) : Option HermitianCert :=
  certs.toList.find? (checkHermitianIsoMatch n B k1Faces isoShift isoMirror isoMap isoInv)

/-- Computable search for a matching `SchurRLTCert` (dihedral `checkK1FaceIso`) inside one bundle. -/
def findSchurK1Match (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (certs : Array SchurRLTCert) : Option SchurRLTCert :=
  certs.toList.find? (checkSchurK1Match n B k1Faces isoShift isoMirror isoMap isoInv)

/-- Computable search across ALL `hermitianPayloads` in `GlobalOracle` for an
exact-`k1Faces` `HermitianCert`. -/
def findGlobalOracleHermitianK1 (hermArr : Array Payload)
    (n B : Nat) (k1Faces : Array TriFace) : Option (Nat × HermitianCert) :=
  (List.range hermArr.size).findSome? fun i =>
    if h : i < hermArr.size then
      match decodeHermitianPayload hermArr[i] with
      | none => none
      | some certs => (findHermitianK1Match n B k1Faces certs).map (fun c => (i, c))
    else none

/-- Computable search across ALL `hermitianPayloads` in `GlobalOracle` for a
dihedral-isomorphic `HermitianCert`. -/
def findGlobalOracleHermitianIso (hermArr : Array Payload)
    (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat) :
    Option (Nat × HermitianCert) :=
  (List.range hermArr.size).findSome? fun i =>
    if h : i < hermArr.size then
      match decodeHermitianPayload hermArr[i] with
      | none => none
      | some certs =>
        (findHermitianIsoMatch n B k1Faces isoShift isoMirror isoMap isoInv certs).map
          (fun c => (i, c))
    else none

/-- Computable search across ALL `schurPayloads` in `GlobalOracle` for a
dihedral-isomorphic `SchurRLTCert`. -/
def findGlobalOracleSchurK1 (schurArr : Array Payload)
    (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat) :
    Option (Nat × SchurRLTCert) :=
  (List.range schurArr.size).findSome? fun i =>
    if h : i < schurArr.size then
      match decodeSchurPayload schurArr[i] with
      | none => none
      | some certs =>
        (findSchurK1Match n B k1Faces isoShift isoMirror isoMap isoInv certs).map
          (fun c => (i, c))
    else none

/-- Build `GlobalOracleK5ShardWitness` directly from `findGlobalOracleHermitianK1`. -/
theorem globalOracleK5_of_hermitianK1_find
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hermArr schurArr : Array Payload) {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianK1 hermArr D.m D.B (canonicalK1Faces D hT ha0) =
      some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr := by
  unfold findGlobalOracleHermitianK1 at hFind
  obtain ⟨i, hiMem, hBody⟩ := List.exists_of_findSome?_eq_some hFind
  have hi : i < hermArr.size := List.mem_range.mp hiMem
  simp only [hi, ↓reduceDIte] at hBody
  cases hDec : decodeHermitianPayload hermArr[i] with
  | none => rw [hDec] at hBody; cases hBody
  | some certs =>
    rw [hDec] at hBody; dsimp only at hBody
    cases hM : findHermitianK1Match D.m D.B (canonicalK1Faces D hT ha0) certs with
    | none => rw [hM] at hBody; cases hBody
    | some c =>
      rw [hM] at hBody
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hBody
      rcases hBody with ⟨rfl, rfl⟩
      unfold findHermitianK1Match at hM
      exact .ofHermitianK1 i hi hermArr[i] rfl certs hDec c
        (List.mem_of_find?_eq_some hM) (List.find?_some hM)

/-- Build `GlobalOracleK5ShardWitness` directly from `findGlobalOracleHermitianIso`. -/
theorem globalOracleK5_of_hermitianIso_find
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hermArr schurArr : Array Payload)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianIso hermArr D.m D.B (canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr := by
  unfold findGlobalOracleHermitianIso at hFind
  obtain ⟨i, hiMem, hBody⟩ := List.exists_of_findSome?_eq_some hFind
  have hi : i < hermArr.size := List.mem_range.mp hiMem
  simp only [hi, ↓reduceDIte] at hBody
  cases hDec : decodeHermitianPayload hermArr[i] with
  | none => rw [hDec] at hBody; cases hBody
  | some certs =>
    rw [hDec] at hBody; dsimp only at hBody
    cases hM : findHermitianIsoMatch D.m D.B (canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv certs with
    | none => rw [hM] at hBody; cases hBody
    | some c =>
      rw [hM] at hBody
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hBody
      rcases hBody with ⟨rfl, rfl⟩
      unfold findHermitianIsoMatch at hM
      exact .ofHermitianIso i hi hermArr[i] rfl certs hDec c
        (List.mem_of_find?_eq_some hM) isoShift isoMirror isoMap isoInv (List.find?_some hM)

/-- Build `GlobalOracleK5ShardWitness` directly from `findGlobalOracleSchurK1`. -/
theorem globalOracleK5_of_schurK1_find
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hermArr schurArr : Array Payload)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : SchurRLTCert}
    (hFind : findGlobalOracleSchurK1 schurArr D.m D.B (canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr := by
  unfold findGlobalOracleSchurK1 at hFind
  obtain ⟨i, hiMem, hBody⟩ := List.exists_of_findSome?_eq_some hFind
  have hi : i < schurArr.size := List.mem_range.mp hiMem
  simp only [hi, ↓reduceDIte] at hBody
  cases hDec : decodeSchurPayload schurArr[i] with
  | none => rw [hDec] at hBody; cases hBody
  | some certs =>
    rw [hDec] at hBody; dsimp only at hBody
    cases hM : findSchurK1Match D.m D.B (canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv certs with
    | none => rw [hM] at hBody; cases hBody
    | some c =>
      rw [hM] at hBody
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hBody
      rcases hBody with ⟨rfl, rfl⟩
      unfold findSchurK1Match at hM
      exact .ofSchurK1 i hi schurArr[i] rfl certs hDec c
        (List.mem_of_find?_eq_some hM) isoShift isoMirror isoMap isoInv (List.find?_some hM)

/-- Standalone `K5` exclusion straight from `GlobalOracle.checked` and any
`findGlobalOracleHermitian*` / `findGlobalOracleSchur*` hit. -/
theorem globalOracle_k5_leaf_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {hermArr schurArr cacheArr : Array Payload} {chkC : Payload → Bool}
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (w : GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    False :=
  globalOracle_k5_shard_final_closed D hT ha0 he1 hq0 hGOShard w

/-! ## Section 5: Final Dispatch-Ready Exports (`CyclicDP` & `PartitionTree`) -/

/-- Upgraded dispatch-ready `PartitionTree` active-leaf witness removing the
`earFu0 = 0` restriction (via `checkDPFilterCompatShifted` + `dpShift`), handling:
1. any checked `CyclicDP` shard bundle with arbitrary `earFu0` (`417/505` skeletons!),
2. any of the `14` `PhysLeaf` bundles via `checkPhysLeafOnlineSumPayload`. -/
inductive PartitionTreeActiveWitness
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    (physLeafPayloads : Array Payload) : Type where
  | ofCyclicDPShard
      (cyclicPayloads : Array Payload)
      (hCyclicShard : cyclicPayloads.all (fun p =>
        match p.decode with
        | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
        | none => false) = true)
      (cIdx : Nat) (hcIdx : cIdx < cyclicPayloads.size) (p : Payload) (heq : cyclicPayloads[cIdx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (hReady : checkCyclicDPBundleReady cert = true)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hSkK : (cert.skels.getD skIdx default).K = dom.K)
      (hCompat : checkDPFilterCompatShifted dom sk ob
        (earFu0 (cert.skels.getD skIdx default) cert.modeId)
        (mkItem301Filter cert (cert.skels.getD skIdx default)) = true)
      (match301 : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId cert.psiMode (hK.trans hSkK.symm) shift mirror)
  | ofPhysLeafOnlineSum
      (j : Nat) (hj : j < physLeafPayloads.size) (p : Payload) (heq : physLeafPayloads[j] = p)
      (cert : PhysLeafCert) (hDec : decodePhysLeafBundleFromPayload p = some cert)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (tolFace tolBnd : Int)
      (hComplete : checkPhysLeafWordComplete cert sk.sid
        (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true)
      (hSumOk : checkPhysLeafOnlineSumPayload p tolFace tolBnd = true)

/-- **Final Dispatch-Ready `CyclicDP` Export (`k3_cyclicDP_cell_assembly_closed`)**:
handles `.cleanOrd`, `.singleCap`, and `.excisedEar` uniformly from
`VoronoiK2OnlineUbSound`, `CyclicDP/Part00..03` shard checks, `checkCyclicDPBundleReady`,
and `CyclicDPAutoMode`. -/
theorem k3_cyclicDP_cell_assembly_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {payloads : Array Payload}
    (hShard : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (idx : Nat) (hIdx : idx < payloads.size) {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hReady : checkCyclicDPBundleReady cert = true)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (mode : CyclicDPAutoMode D hT ha0 cert skIdx) :
    False :=
  cyclicDP_bundle_final_closed hSound D hT ha0 hShard idx hIdx heq hDec hCert hSkLt
    (checkCyclicDPBundleReady_sound hReady hSkLt).1 mode

/-- **Final Dispatch-Ready Clean `DomainBox` `CyclicDP` Export**:
discharges `ha0, he1, hq0, hB, hK, hWfSk, hEarTips, hGmc, hGmt, hNoOrd00`, AND
`(skIdx, skShift, mirror)` directly from `DomainBox`, `gReqByB`, `checkCyclicDPBundleReady`,
and `findSkelIdxByHShellDihedral`. -/
theorem k3_cyclicDP_clean_box_assembly_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {payloads : Array Payload}
    (hShard : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (idx : Nat) (hIdx : idx < payloads.size) {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hReady : checkCyclicDPBundleReady cert = true)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
    (hBoxB : box.B.lo = (cert.B : Int) ∧ box.B.hi = (cert.B : Int))
    {K : Nat} (hBoxK : box.K.lo = (K : Int) ∧ box.K.hi = (K : Int))
    (hSkelsK : ∀ sk ∈ cert.skels.toList, sk.K = K)
    (hGmcOk : (box.gCore.hi ≤ (cert.gmc : Int) ∧ box.gTip.hi ≤ (cert.gmc : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ cert.gmc))
    (hGmtOk : cert.gmc ≤ cert.gmt)
    {skIdx skShift : Nat} {mirror : Bool}
    (hFind :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findSkelIdxByHShellDihedral cert.skels
        (canonicalDihedralHShell D hT ha0 hK 0 false) = some (skIdx, skShift, mirror))
    (hGBounds :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
        lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ¬ ∃ i < K,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD ((i + 1) % K) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD ((i + 1) % K) 0 = 3)
    (match301 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSkLt : skIdx < cert.skels.size :=
        (findSkelIdxByHShellDihedral_sound D hT ha0 hK hFind).1
      let hSkK : (cert.skels.getD skIdx default).K = K := by
        have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
          simp [Array.getD, hSkLt]
        rw [hg]; exact hSkelsK _ (Array.getElem_mem_toList hSkLt)
      Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId cert.psiMode (hK.trans hSkK.symm) skShift mirror) :
    False := by
  let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hB : D.B = cert.B := by have := hp.2.1; omega
  have hK0 : shellCount D = K := by have := hp.2.2.1; omega
  obtain ⟨hSkLt, hHShell0⟩ := findSkelIdxByHShellDihedral_sound D hT ha0 hK0 hFind
  have hSkK : (cert.skels.getD skIdx default).K = K := by
    have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
      simp [Array.getD, hSkLt]
    rw [hg]; exact hSkelsK _ (Array.getElem_mem_toList hSkLt)
  have hK : shellCount D = (cert.skels.getD skIdx default).K := hK0.trans hSkK.symm
  have hHShell : (cert.skels.getD skIdx default).hShell =
      canonicalDihedralHShell D hT ha0 hK skShift mirror := by
    rw [hHShell0]; cases hSkK; rfl
  have hEarTips := (checkCyclicDPBundleReady_sound hReady hSkLt).2
  have hGmc : maxFanDegree D ≤ cert.gmc := by
    rcases hGmcOk with ⟨hc, ht⟩ | ⟨hm30, hg⟩
    · exact maxFanDegree_le_of_domainBox hInBox hc ht
    · exact maxFanDegree_le_of_gReqByB D hT hm30 hg
  have hGmt : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt := fun fm _ =>
    canonicalDihedralWord_le_of_maxFanDegree D hT ha0 hK skShift mirror (hGmc.trans hGmtOk) fm
  have hGB' : ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
      lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ∧
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi := by
    simpa only [canonicalDihedralWord_cast D hT ha0 hK hK0 skShift mirror] using hGBounds
  have hNo00 : cert.noOrd00 ≠ 0 →
      ¬ ∃ i < (cert.skels.getD skIdx default).K,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD
          ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 3 := fun hne => by
    rw [canonicalDihedralWord_cast D hT ha0 hK hK0 skShift mirror, hSkK]
    exact hNoOrd00 hne
  exact k3_cyclicDP_cell_assembly_closed hSound D hT ha0 hShard idx hIdx heq hDec hCert
    hReady hSkLt
    (.cleanOrd he1 hq0 hE1Zero hC2Zero hB hK skShift mirror hHShell hEarTips
      hGmc hGmt hGB' hNo00 match301)

/-- **Final Dispatch-Ready Excised-Ear (`e1 = 1`) `CyclicDP` Export**:
auto-discharges `checkCyclicDPBundleReady`, `singleEar_oooBoundaryEdges_eq_of_cover`,
and `buildE1MoveTrace`. -/
theorem k3_cyclicDP_excisedEar_box_assembly_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    {payloads : Array Payload}
    (hShard : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (idx : Nat) (hIdx : idx < payloads.size) {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hReady : checkCyclicDPBundleReady cert = true)
    (hE1Eq1 : cert.e1Flag = 1) (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hB : D.B = cert.B)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (skShift : Nat) (mirror : Bool)
    (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
    (rCut : Nat)
    (hrCut : rCut < (excisedEarWord
      (canonicalDihedralWord D hT ha0 hK
        (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
          skShift mirror) mirror) tCut).getD tCut 0)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
      (excisedEarWord
        (canonicalDihedralWord D hT ha0 hK
          (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
            skShift mirror) mirror) tCut).getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let i := (earFu0 sk cert.modeId + t) % sk.K
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
        lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let sk := cert.skels.getD skIdx default
      let w := excisedEarWord
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
      ¬ ∃ t < sk.K,
        w.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
        w.getD ((t + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3)
    (hExcMatch : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar)
      (hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar}),
      let sk := cert.skels.getD skIdx default
      let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
      let w := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
      let stepEdgeCounts := (List.range sk.K).map fun t =>
        stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
      let B0 := cert.B - 1
      let cutPos := excisedCutPos w tCut rCut
      let h7 := seven_le_boundary D
      let hB3 : 3 ≤ B0 := by omega
      let hWLen : w.length = sk.K :=
        (excisedEarWord_length _ _).trans (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
      let hWSum : w.sum = B0 := by
        dsimp only [B0]; rw [← hB]
        exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
      let hCut : cutPos < B0 := by
        rw [← hWSum]; exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
      let hSecLen : stepEdgeCounts.length = sk.K := by simp [stepEdgeCounts]
      let hSecSum : stepEdgeCounts.sum = B0 := by
        dsimp only [stepEdgeCounts]; rw [← hWLen]
        exact (stepBndEdgeCounts_sum_eq_word_sum w (by rw [hWLen]; exact Nat.zero_lt_of_lt htCut)).trans hWSum
      let hStepCnt : ∀ t < sk.K, stepEdgeCounts.getD t 0 =
          befEdgeCount (k301LocalAt w t).1 + aftEdgeCount (k301LocalAt w ((t + 1) % sk.K)).1 :=
        fun t ht => by
          simp only [stepEdgeCounts, List.getD, List.getElem?_map, List.getElem?_range ht,
            Option.map_some, Option.getD_some, k301LocalAt_fst, stepBndEdgeCount]
      let tr := buildE1MoveTrace sk.K cert.psiMode B0 cutPos w hB3 hCut hPsi
        stepEdgeCounts hSecLen hSecSum hStepCnt
      Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift mirror
        kEar hEar.1 w
        (buildE1StepTrace true (if cert.psiMode == 0 then .off else .cutEp) B0 cutPos stepEdgeCounts) tr) :
    False :=
  k3_cyclicDP_cell_assembly_closed hSound D hT ha0 hShard idx hIdx heq hDec hCert
    hReady hSkLt
    (cyclicDPAutoMode_excisedEar_of_cover D hT ha0 he1 hq0 cert hE1Eq1 hPsi hB hK
      skShift mirror tCut htCut rCut hrCut hCoreLe hTipBounds hGBounds hNoOrd00 hExcMatch)

/-- **Final Dispatch-Ready `g_bounds` Group Dispatch** (`4` groups, `17` bundles in
`ActivePartitionTable.d3GBoundsGroups`). -/
theorem k3_cyclicDP_gBounds_group_assembly_closed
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
  native_cyclicDP_gBounds_group_closed hGrp hGMax hLen hLe hTip hClose

/-- **Final Dispatch-Ready `PartitionTree` Export (`k3_partitionTree_cell_assembly_closed`)**:
closes ANY `PartitionTree` cell uniformly from:
- `VoronoiK2OnlineUbSound`,
- raw `D`, `hT`, `hInBox: extractDomainPoint D ∈ box` (`a ≤ 0, e1 ≤ 0, e2 ≤ 0`),
- `PartitionTree.checked` + `GlobalOracle.checked` shard checks,
- `checkPTreeCatalogValid b = true` (`64/64`, `3913/3913` sids!),
- `checkPTreeCatalogCoversHShell b (canonicalDihedralHShell D hT ha0 hK 0 false) = true`,
- `PartitionTreeActiveWitness` (handling `CyclicDP` with **arbitrary `earFu0`** AND all
  `14` `PhysLeaf` online-sum payloads via `checkPhysLeafOnlineSumPayload`!),
- `NativeCandDischarge` (`21` candidate leaves via `nativeCandDischarge_of_findIso`), and
- `GlobalOracleK5ShardWitness` (`20` K5 bundles via `globalOracleK5_of_*_find`). -/
theorem k3_partitionTree_cell_assembly_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {ptreePayloads physLeafPayloads hermArr schurArr cacheArr : Array Payload}
    {chkC : Payload → Bool}
    (hPTShard : (ptreePayloads.all checkNativePTreePayload &&
      physLeafPayloads.all checkNativePhysLeafPayload) = true)
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (ptIdx : Nat) (hPtIdx : ptIdx < ptreePayloads.size) {ptPayload : Payload}
    (hPtEq : ptreePayloads[ptIdx] = ptPayload)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hPtValid : checkPTreeCatalogValid b = true)
    (hBoxN : box.m.lo = (b.dom.nTarget : Int) ∧ box.m.hi = (b.dom.nTarget : Int))
    (hBoxB : box.B.lo = (b.dom.B : Int) ∧ box.B.hi = (b.dom.B : Int))
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    (hBoxD : box.d.lo = (b.dom.d : Int) ∧ box.d.hi = (b.dom.d : Int))
    (hBoxGMax : (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ b.dom.gMax))
    (hBoxRegime : match b.dom.regime with
      | .all => True
      | .bh => box.regime.hasZ = false
      | .z => box.regime.hasBH = false)
    (hCat :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      checkPTreeCatalogCoversHShell b (canonicalDihedralHShell D hT ha0 hK 0 false) = true)
    (hActive :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid
            (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
          Nonempty (PartitionTreeActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror
            physLeafPayloads))
    (hCand :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .cand →
          (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          NativeCandDischarge D hT ha0)
    (hK5 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .k5 →
          (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    False := by
  have ha0 : attachedLeafCount D = 0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hN : D.m = b.dom.nTarget := by have := hp.1; omega
  have hB : D.B = b.dom.B := by have := hp.2.1; omega
  have hK : shellCount D = b.dom.K := by have := hp.2.2.1; omega
  have hD : deepCount D = b.dom.d := by have := hp.2.2.2.1; omega
  have hGMax : maxFanDegree D ≤ b.dom.gMax := by
    rcases hBoxGMax with ⟨hc, ht⟩ | ⟨hm30, hg⟩
    · exact maxFanDegree_le_of_domainBox hInBox hc ht
    · exact maxFanDegree_le_of_gReqByB D hT hm30 hg
  have hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D := by
    cases hR : b.dom.regime with
    | all => trivial
    | bh =>
      rw [hR] at hBoxRegime
      exact regime_match_of_regimeSet (rk := .bh) hp.2.2.2.2.2.2.2.2.2.2.2 hBoxRegime
    | z =>
      rw [hR] at hBoxRegime
      exact regime_match_of_regimeSet (rk := .z) hp.2.2.2.2.2.2.2.2.2.2.2 hBoxRegime
  let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
  have hPtNative : checkNativePTreePayload ptPayload = true :=
    extract_ptree_bundle hPTShard ptIdx hPtIdx hPtEq
  have hPtAux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload ptPayload = true := by
    rwa [← DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPartitionTreePayload_eq ptPayload]
  obtain ⟨b', obs, hPtDec', hVal, hEmptyOk⟩ :=
    checkPartitionTreeBundleFromPayload_sound ptPayload hPtAux
  rw [hPtDec] at hPtDec'; cases hPtDec'
  have hMetaOk : checkBundleSkelsMeta b = true := (checkPTreeCatalogValid_sound hPtValid).1
  obtain ⟨hSkUniq, hEarAll⟩ := checkBundleSkelsMeta_sound hMetaOk
  obtain ⟨hskMem, hSidEq⟩ := findSkelBySid_mem hSk.hFind
  have hSidInDom : hSk.sk.sid ∈ b.dom.sids := hSidEq.symm ▸ hSk.hSidInDom
  have hKPos : 0 < b.dom.K := hK ▸ shellCount_pos_of_residual D hT
  match routePartitionTree_of_coreBlockCover hVal hEmptyOk hSkUniq D hT
      (canonicalCoreCover D hT ha0) hClean hN hB hK hD hGMax hRegime
      hSk.shift hSk.mirror hSk.sk hskMem hSidInDom hKPos hSk.hHShell (hEarAll hSk.sk hskMem) with
  | .active lid ob hlid hobMem hkind hwin =>
    obtain ⟨wAct⟩ := hActive obs hVal lid ob hlid hobMem hkind hwin
    cases wAct with
    | ofCyclicDPShard cyclicPayloads hCyclicShard cIdx hcIdx p heq data hDec cert hCert
        hReady skIdx hSkLt hE1Zero hC2Zero hSkK hCompat match301 =>
      have hNative : checkNativePayload p = true :=
        extract_cyclicDP_bundle hCyclicShard cIdx hcIdx heq
      obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
        native_checkK301FullFromPayload_raw_sound_ex hSound hNative
      rcases Option.some.inj (hDec.symm.trans hDec') with rfl
      rcases Option.some.inj (hCert.symm.trans hCert') with rfl
      obtain ⟨i, _, _, ⟨rw⟩⟩ := hRawEx hSkLt
      have hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true :=
        (checkCyclicDPBundleReady_sound hReady hSkLt).1
      set sk3 := cert.skels.getD skIdx default
      set mt := cert.mothers.getD cert.items[i].mid default
      set it := cert.items[i]
      set res := buildItem301RawGraph cert sk3 rw.raw.tb
      set rawCert := mkItem301RawCert cert sk3 mt it res.1 res.2.1 rw.raw.faceBounds rw.raw.bndBounds
      have hChkRaw : checkFixedSkeletonDP rawCert = true := rw.raw.hCheckRaw hWfSk
      have hSchema : checkDPSchemaMode rawCert = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
      unfold checkDPSchemaMode at hSchema
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
      have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
      have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
      have hE1False : rawCert.filter.e1Flag = false := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
      let fu0 := earFu0 sk3 cert.modeId
      let dpSh := dpShift sk3.K fu0 hSk.shift hSk.mirror
      have hFiltShift := checkDPFilterCompatShifted_sound hKPos hwin hCompat
      have hWRot :
          canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) dpSh hSk.mirror =
            rotateWordLeft fu0 (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) := by
        have h1 := canonicalDihedralWord_dpShift_eq_rotateWordLeft D hT ha0
          (hK.trans hSkK.symm) fu0 hSk.shift hSk.mirror
        rw [h1, canonicalDihedralWord_cast D hT ha0 (hK.trans hSkK.symm) hK hSk.shift hSk.mirror]
      have hFiltRaw : WordMatchesDPFilter (mkItem301Filter cert sk3)
          (canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) dpSh hSk.mirror) none := by
        rwa [hWRot]
      have hRawFilt : rawCert.filter = mkItem301Filter cert sk3 := rfl
      let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover D hT
        (canonicalCoreCover D hT ha0) hClean rawCert hFilterK (hK.trans hSkK.symm) hK3 hE1False
        dpSh hSk.mirror k301LocalCode (selectRawTermSpec rawCert)
        (rw.raw.hCoreComplete hE1Zero hWfSk) (by rw [hRawFilt]; exact hFiltRaw)
      have hTel := cyclicDP_telescoping_auto_cleanOrd D hT ha0 hClean hValid hE1Zero hC2Zero hWfSk
        (hK.trans hSkK.symm) rw hFiltRaw match301
      refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
      have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
      subst hj0; exact hTel
    | ofPhysLeafOnlineSum j hj p heq cert hDec hCN hCB tolFace tolBnd hComplete hSumOk =>
      exact physLeaf_onlineSum_payload_excluded_of_cover hSound D hT ha0 hClean p hDec hCN hCB
        hSk.sk.sid tolFace tolBnd (checkPhysLeafWordComplete_sound hComplete) hSumOk
  | .cand ob ws hobMem hkind _ hws =>
    exact (hCand obs hVal ob ws hobMem hkind hws.1 hws.2).excluded hClean
  | .k5 ob ws hobMem hkind _ hws =>
    exact globalOracle_k5_leaf_closed D hT ha0 he1 hq0 hGOShard
      (hK5 obs hVal ob ws hobMem hkind hws.1 hws.2)

/-- **Final Dispatch-Ready 13-Cell Skeleton-Partition Dispatch**
(`ActivePartitionTable.skeletonPartitionTable`). -/
theorem k3_partitionTree_skelPartition_assembly_closed
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels)
    (hClose : ∀ part ∈ sp.parts, (∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2) → False) :
    False :=
  DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.partitionTree_skelPartition_cell_final_closed hSp hSid hClose

end DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
