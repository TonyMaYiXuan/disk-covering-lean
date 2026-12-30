module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Complete `d = 2` online-K2 oracle alignment and final dispatch-ready residual
lower-bound exclusion theorems, building directly on `TwoDeep.OracleAlignment`:

1. **Exact Automaton Atom Alignment (`getC2`, `getC4`, `getC6`, `emitCand`,
   `buildOneSector302Exact`, `joinInnerStep302`, `buildOneBucket302`)**:
   - Extends `buildSooCost302_exact_atoms` through the full two-sector DAG builder
     and endpoint-fan join, matching every emitted transition, face, ordinary/cut
     boundary, internal-edge key, paid vertex, and `π`-angle numerator directly to
     `TwoDeep.AutomatonSpec.buildD2StepSpec` and `TwoDeep.AutomatonSpec.buildD2PortFanSpec`.
2. **Strong-Bundle Oracle Materialization & Physical `D2OracleMatchesPhysical` Closure**:
   - Materializes `K302VerifiedBundle cert` directly from `K302StrongBundle cert`
     retaining exact `evalFaceSpec302` / `evalBndSpecAndConstM302` oracle equations.
   - Discharges `D2OracleMatchesPhysical` uniformly for BOTH `gam = 0` (also yielding
     `K302PhysicalOracleAlignment` directly via `d2_k2Oracle302_of_cover`) and `gam > 0`
     (exact `constM = (f1jShift - f1iShift) * M0` radial-floor cancellation plus
     `d2_physical_eq78_cut_nonneg` via `checkD2Eq8BandCovers_sound`).
3. **Final Dispatch-Ready `D2` Exclusion Theorems**:
   - `d2_bundle_final_closed` (single `k302` bundle),
   - `d2_mirror_pair_final_closed` (`d2Mirror12` mirror-only bundle via `reflectCover`),
   - `d2_split_pair_final_closed` (`d2Split33` single split pair),
   - `d2_split33_all_pairs_final_closed` (`d2Split33` all 13 pairs / 33 bundles),
   - `d2_full_dichotomy_final_closed` (`nonAdjacentTwoDeep_excluded_of_cover` +
     `d2OuterBoundaryRegime_of_quadCap_zero` + `checkD2Eq8BandCovers_sound`).
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment

open DiskCovering (Point sqDist)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid directedEdges
   directed_or_swap_iff directed_edge_owners directed_edge_unique face_vertices_of_three)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget rho_pos upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount site_decomposition adjacent_of_face
   mem_interiorSites_iff interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds face_deficit_nonneg)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (alpha30Iv alpha30Iv_contains)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledNormRadius scaledPolarGap lemma_B3_scaled lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (GlobalDualWeights dualFaceWeight dualBoundaryWeight
   ownerPrev ownerStep alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   voronoiAdjacent_sqDist_le)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   oooBoundaryEdges shellBoundaryEdges fanDegree zeroFanCount maxFanDegree
   singleEarCount quadCapCount attachedLeafCount pureShellSites deepShellSites
   singlePocketCount doublePocketCount RegimeD2 totalAreaDeficit)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (checkNo00Immune zeroFanCount_le_one_of_budget maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D2SplitPairPartition d2Split33Table d2Split33_1551_exact_ok
   checkD2SplitPairExact checkD2SplitPairExact_sound selectOwned)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout innerFaces innerAreaDeficit
   unconditional_e0_innerAreaDeficit_le unconditional_b15_ooo_empty
   unconditional_b15_totalAreaDeficit_le)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover d2_deepSites_adjacent_of_cover
   pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData supIdx owner_supIdx)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2BucketDP D2BundleCert D2BlockKind D2Eq8Row D2GamEntry D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2NodeFlux applySparseDelta
   checkD2Eq8Row checkD2GamEntry checkD2BucketDP checkD2Bundle checkD2BundlePartition
   validD2Flags hasSecTag hasXySplit hasTieC6Ie hasKeepO3Gb IsSubseq)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (TwoDeepBridge D2PhysicalOracleCert checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (NonAdjacentTwoDeep TwoDeepDecomposition twoDeepDecomposition_of_cover
   TwoDeepSectorData enumerateD2Buckets D2CutRegion PhysicalD2SectorLayout
   evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2StepGeometry extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces
   D2OuterBoundaryRegime SingleEarCutData extractSingleEarCutData
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2PhysicalSectorTrace D2GeneratedTransitionsContain D2OracleMatchesPhysical
   d2_adjacent_excluded_of_generated_complement_bundles
   d2_physical_eq78_cut_nonneg)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2OuterLabel D2VertLabel D2SoTag D2SdTag D2EdgeLabel D2IeLabel D2SiteSig
   D2SymCorner D2SymFace D2SymBnd FaceSpecPermEquiv BndSpecWeightsEq
   D2OutOpt mkOutOpt D2StepState D2EndState
   D2DagNode D2StepChoice D2SymFanSpec D2SymStepSpec D2DualTable
   D2BundleGeneratorComplete D2OracleMatchesGenerator
   d2XyOn M0Q M0Q_cast
   svOf oBetween o3Label soKey portFanOL portFanOR c2IeKey c4IeKey c6IeKey
   buildD2SooFan buildD2PortFanSpec buildD2BaseSddFaces buildD2BasePiAngleNum
   buildD2StepSpec d2StepAdmissible walkNode walkStepSpec walkPrefixL walkPrefixE
   stepHasH3 stepFirstOut stepLastOut stepRimCoreEntry stepRimEntries
   stepRimEntries_length stepRimEntries_get0 stepIeLabel
   physicalEffFan physGNxt0 physCh0 physGNxt1 physCh1
   extractStepRimData0 extractStepRimData1 physSingleEarCutPos physSingleEarCutPos_spec
   buildD2SooFan_spec buildD2SooFan_getElem buildD2SooFan_cutOpt_at buildD2PortFanSpec_cutOpt_at
   walkNode_invariants_and_admissible walkNode_prevO_eq
   d2_rim_cycle_partition d2_rim_outer_labels_exist d2_balanced_dual_weights_exist
   d2_physical_telescoping_partition_of_data
   normSq normSq_symm physicalTriangleWeight_sub_dualFaceWeight
   boundaryEdgeWeight_sub_dualBoundaryWeight boundaryEdgeWeight_eq_of_weightsEq
   evalD2StepReal_none_eq evalD2StepReal_some_eq evalD2EndpointFanReal_some_eq
   attachCutAt_map_sum_none attachCutAt_map_sum_some)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert d2_gamEntry_midpoint_cut_nonneg
   FaceVertexAlignment BoundaryWeightAlignment D2CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Map K2MapFullWF k2Map_empty_fullWF k2Map_find?_eq_some_iff k2Map_insert_fullWF
   array_getD_eq_getElem allArray allArray_iff allArray_eq_toList_all
   OnlineK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (K302FullHdr K302FullCert decodeK302FullCert K302FullTE
   D2SectorChoiceKind D2SectorStepInput D2SectorChoiceValid
   sectorStepsEars sectorStepsHasH3
   V302 E302 IE302 Sig302 Corner302 FSpecKey302 BSpecKey302
   RoleIdxMaps302 ResolvedTid302 GamMeta302
   D2BuilderState D2BuilderStateWF D2BuilderStateExt d2BuilderStateExt_refl d2BuilderStateExt_trans
   D2NdKey2 D2RawTrans D2RawFan D2BuiltBkt TidChecked302 K2Memo302 K2Memo302Sound
   k2Memo302_empty_sound
   svOf302 oBetween302 o3Label302 soKey302 sdKey302 sortCorners3 sortRatPairs ratDiv
   buildSooCost302 buildSooCost302Step getC2_302 getC4_302 getC6_302_ies getC6_302_diag getC6_302
   internV302 internN302 SectorBuildAcc emitCand302
   sectorStepC2_302 sectorStepC4Body_302 sectorStepC4_302
   sectorStepC6Dg_302 sectorStepC6B_302 sectorStepC6_302
   sectorStepSNxt_302 sectorStepSrc_302 sectorLayer302 cmpD2Nd2
   pruneSector302 buildOneSector302Exact JoinAcc302 joinInnerStep302 buildOneBucket302
   buildAllBucketsByBi302 buildAllBucketsByBi302_spec auditBucketCons302
   checkD2GamEntryArr checkD2BundleArr_eq checkD2BucketDPArr checkD2BucketDPArr_eq
   evalFaceSpec302 evalBndSpecAndConstM302 evalCorner302
   BndRatBoundSound ceilRatS64 ceilRatS64_ge
   mkDeadBucketDP checkD2BucketDP_mkDeadBucketDP
   mkCheckedBucketDP302 shiftBucketDP shiftSectorTrans shiftEndpointFan shiftCutOption
   checkD2BucketDP_shift
   BuiltBktWF RawTransWF RawAtomListsWF
   bucketKey302 bucketKey302_injective D2CertifiedK2Oracle302 D2PhysicalEarCut302
   d2_k2Oracle302_of_cover d2_k2Oracle302_of_cover_spec
   K302VerifiedBundle defaultBucketDP
   checkK302OnlineFromPayload checkK302FullFromArray checkK302FullWithMemo
   enumerateD2BucketsArr enumerateD2BucketsArr_eq
   checkK302TidLoop_spec buildOneBucket302_wf_eq)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (NoAdjZeroCoreEdge regimeD2_of_m30_d2 hgMaxCore_of_bound hMinMaxSite_of_core_or_tip
   optReflectCover optReflectCover_residualTarget optReflectCover_regimeD2
   optReflectCover_m optReflectCover_B optReflectCover_deepCount
   optReflectCover_attachedLeafCount optReflectCover_singlePocketCount
   optReflectCover_doublePocketCount optReflectCover_pureShellSites_card
   optReflectCover_pockets optReflectCover_d2OuterBoundaryRegime
   optReflectCover_maxCoreFanDegree optReflectCover_maxTipFanDegree
   reflectCover_fanDegree reflectCover_pureShellSites
   exists_reflected_canonical_gX_le_gY
   toCovBucket ofCovBucket ofCovBucket_toCovBucket
   mem_activePartition_enumerateD2Buckets_iff
   K302PhysicalOracleAlignment)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
  (nonAdjacentTwoDeep_excluded_of_cover twoDeepBridge_of_cover
   d2OuterBoundaryRegime_of_quadCap_zero
   noAdjZeroCoreEdge_of_fc200_budget noAdjZeroCoreEdge_of_noPockets_B_ne_16
   checkD2Eq8BandCovers checkD2Eq8BandCovers_sound
   checkK302AuxGuards checkK302PayloadFull
   GamMetaSpec302 buildGamMetaLoop302_spec
   StrongTidSpec302 K302StrongBundle checkK302OnlineFromPayload_strong
   outerToV302 vertToV302 edgeToE302 ieToIE302 sigToSig302
   svOf302_eq_vertToV302 oBetween302_eq_outerToV302 o3Label302_eq_outerToV302
   soKey302_eq_edgeToE302 sdKey302_eq_edgeToE302 dualTableOf302
   mkVirtualBundleGeneratorComplete D2BuilderStateFullWF)
open scoped BigOperators Classical

/-! ## Section 1: Private Atom-Matching Foundation (from `TwoDeep.OracleAlignment`) -/

theorem array_getD_push_lt {α : Type _} (a : Array α) (x d : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  rw [array_getD_eq_getElem _ (by simp; omega), array_getD_eq_getElem _ hi,
      Array.getElem_push_lt hi]

theorem array_getD_push_eq {α : Type _} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  rw [array_getD_eq_getElem _ (by simp), Array.getElem_push_eq]

lemma mkRat_eq_div_int (a : Int) {den : Int} (hDen : 0 < den) :
    mkRat a den.toNat = (a : ℚ) / (den : ℚ) := by
  have h1 : (den.toNat : Int) = den := Int.toNat_of_nonneg (le_of_lt hDen)
  rw [Rat.mkRat_eq_div]
  simp only [show ((den.toNat : ℕ) : ℚ) = (den : ℚ) by exact_mod_cast h1]

lemma ratDiv_eq_div_q (a b : ℚ) (hb : b ≠ 0) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv a b = a / b := by
  apply Rat.cast_injective (α := ℝ)
  rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv_cast_real a b hb, Rat.cast_div]

lemma M0Q_eq_mFrac :
    M0Q = mkRat (1000000000 - 218039432) (218039432 : Int).toNat := by
  unfold M0Q
  rw [Rat.mkRat_eq_div]
  norm_num

lemma initBuilderState_fullWF (secTag xySplitReq tieC6Ie keepO3Gb hasH3 e1Flag forbidC200 : Bool)
    (mFrac : Rat) :
    D2BuilderStateFullWF
      { ieMap := K2Map.empty 512, ieList := #[]
        fMap := K2Map.empty 4096, fList := #[]
        bMap := K2Map.empty 2048, bList := #[]
        secTag, xySplitReq, tieC6Ie, keepO3Gb, hasH3, e1Flag, forbidC200, mFrac } where
  wf := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.initBuilderState_wf secTag xySplitReq tieC6Ie keepO3Gb hasH3 e1Flag forbidC200 mFrac
  ieMap_rev i hi := by simp at hi

lemma getIE_fullWF {st : D2BuilderState} (h : D2BuilderStateFullWF st) (k : IE302) :
    let res := st.getIE k
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.ieList.size ∧ res.2.ieList.getD res.1 default = k := by
  have hs := D2BuilderState.getIE_spec h.wf k
  refine ⟨⟨hs.1, ?_⟩, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  unfold D2BuilderState.getIE
  cases hf : st.ieMap.find? k with
  | some id =>
    dsimp only; exact h.ieMap_rev
  | none =>
    dsimp only
    intro i hi
    have hSz : (st.ieList.push k).size = st.ieList.size + 1 := by simp
    rw [hSz] at hi
    by_cases heq : i = st.ieList.size
    · subst heq
      rw [array_getD_push_eq st.ieList k default]
      exact (k2Map_insert_fullWF h.wf.ieMap_wf k st.ieList.size).2.1
    · have hlt : i < st.ieList.size := by omega
      rw [array_getD_push_lt st.ieList k default hlt]
      have hne : st.ieList.getD i default ≠ k := by
        intro hEq
        have hr := h.ieMap_rev i hlt
        rw [hEq, hf] at hr; cases hr
      rw [(k2Map_insert_fullWF h.wf.ieMap_wf k st.ieList.size).2.2 _ hne]
      exact h.ieMap_rev i hlt

lemma regFace_fullWF_and_eval
    {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ft : Nat) (c0 c1 c2 : Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    let res := st.regFace ft c0 c1 c2 gl0
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.fList.size ∧
    ∀ (gamMeta : Array GamMeta302) {den : Int}, 0 < den →
      let sc := sortCorners3 c0 c1 c2
      let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)
      let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
      let key := res.2.fList.getD res.1 default
      key.c0 = sc.1 ∧ key.c1 = sc.2.1 ∧ key.c2 = sc.2.2.1 ∧
      key.gl.foldl stepF (0, 0, 0) =
        (gl0.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0) := by
  have hs := D2BuilderState.regFace_spec h.wf ft c0 c1 c2 gl0
  have hKeyEq :
      (st.regFace ft c0 c1 c2 gl0).2.ieMap = st.ieMap ∧
      (st.regFace ft c0 c1 c2 gl0).2.ieList = st.ieList ∧
      ∃ (gl : Array (Nat × Nat × Rat)),
        gl = (if gl0.isEmpty then #[]
              else
                let sc := sortCorners3 c0 c1 c2
                let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
                let mapped := gl0.filterMap fun (oi, gi, cf) =>
                  if cf.num == 0 then none else some (remap oi, gi, cf)
                (mapped.foldl (fun acc x =>
                  D2BuilderState.regFace.go x
                    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) acc) []).toArray) ∧
        (st.regFace ft c0 c1 c2 gl0).2.fList.getD (st.regFace ft c0 c1 c2 gl0).1 default =
          ⟨ft, (sortCorners3 c0 c1 c2).1, (sortCorners3 c0 c1 c2).2.1, (sortCorners3 c0 c1 c2).2.2.1, gl⟩ := by
    unfold D2BuilderState.regFace
    dsimp only
    set gl : Array (Nat × Nat × Rat) :=
      if gl0.isEmpty then #[]
      else
        let sc := sortCorners3 c0 c1 c2
        let remap (oi : Nat) : Nat := if oi == sc.2.2.2.1 then 0 else if oi == sc.2.2.2.2.1 then 1 else 2
        let mapped := gl0.filterMap fun (oi, gi, cf) =>
          if cf.num == 0 then none else some (remap oi, gi, cf)
        (mapped.foldl (fun acc x =>
          D2BuilderState.regFace.go x
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) acc) []).toArray
    set key : FSpecKey302 := ⟨ft, (sortCorners3 c0 c1 c2).1, (sortCorners3 c0 c1 c2).2.1, (sortCorners3 c0 c1 c2).2.2.1, gl⟩
    cases hf : st.fMap.find? key with
    | some id =>
      exact ⟨rfl, rfl, gl, rfl, (h.wf.fMap_val key id hf).2⟩
    | none =>
      exact ⟨rfl, rfl, gl, rfl, array_getD_push_eq st.fList key default⟩
  refine ⟨⟨hs.1, fun i hi => by
      rw [hKeyEq.1, hKeyEq.2.1]; exact h.ieMap_rev i (by rw [← hKeyEq.2.1]; exact hi)⟩,
    hs.2.1, hs.2.2, ?_⟩
  intro gamMeta den _hDen
  obtain ⟨gl, hglDef, hkey⟩ := hKeyEq.2.2
  rw [hkey]
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs
    induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]
      dsimp only [stepF, add3]
      split_ifs <;> ext <;> ring
  have hGo : ∀ (x : Nat × Nat × Rat) (le : (Nat × Nat × Rat) → (Nat × Nat × Rat) → Bool)
      (acc : List (Nat × Nat × Rat)),
      (D2BuilderState.regFace.go x le acc).foldl stepF (0, 0, 0) =
      add3 (stepF (0, 0, 0) x) (acc.foldl stepF (0, 0, 0)) := by
    intro x le acc
    induction acc with
    | nil => simp [D2BuilderState.regFace.go, add3]
    | cons y ys ih =>
      unfold D2BuilderState.regFace.go
      split_ifs
      · simp only [List.foldl_cons]
        rw [hStepAdd ys (stepF (stepF (0, 0, 0) x) y), hStepAdd ys (stepF (0, 0, 0) y)]
        dsimp only [stepF, add3]
        split_ifs <;> ext <;> ring
      · simp only [List.foldl_cons]
        rw [hStepAdd (D2BuilderState.regFace.go x le ys) (stepF (0, 0, 0) y), ih,
            hStepAdd ys (stepF (0, 0, 0) y)]
        dsimp only [add3]; ext <;> ring
  have hFoldGo : ∀ (le : (Nat × Nat × Rat) → (Nat × Nat × Rat) → Bool)
      (ys acc : List (Nat × Nat × Rat)),
      (ys.foldl (fun a x => D2BuilderState.regFace.go x le a) acc).foldl stepF (0, 0, 0) =
      add3 (acc.foldl stepF (0, 0, 0)) (ys.foldl stepF (0, 0, 0)) := by
    intro le ys
    induction ys with
    | nil => intro acc; simp [add3]
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (D2BuilderState.regFace.go y le acc), hGo y le acc, hStepAdd rest (stepF (0, 0, 0) y)]
      dsimp only [add3]; ext <;> ring
  have hFilterMap : ∀ (remap : Nat → Nat) (xs : List (Nat × Nat × Rat)),
      (xs.filterMap fun (oi, gi, cf) => if cf.num == 0 then none else some (remap oi, gi, cf)).foldl stepF (0, 0, 0) =
      (xs.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0) := by
    intro remap xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨oi, gi, cf⟩
      simp only [List.filterMap_cons, List.map_cons]
      by_cases h0 : cf.num == 0
      · have hcf0 : cf = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp h0)
        simp only [h0, ↓reduceIte, List.foldl_cons]
        rw [ih, hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf))]
        dsimp only [stepF, add3]
        rw [hcf0]; simp
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        rw [hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf)), ih,
            hStepAdd _ (stepF (0, 0, 0) (remap oi, gi, cf))]
  rw [hglDef]
  cases gl0 with
  | nil => simp
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have h1 := hFoldGo (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1))
      ((x :: rest).filterMap fun (oi, gi, cf) =>
        if cf.num == 0 then none
        else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
          else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf)) []
    have h2 : List.foldl stepF (0, 0, 0)
        (List.foldl (fun a x_1 => D2BuilderState.regFace.go x_1
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) a) []
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf))) =
        List.foldl stepF (0, 0, 0)
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf)) := by
      simpa [add3] using h1
    change List.foldl stepF (0, 0, 0)
        (List.foldl (fun a x_1 => D2BuilderState.regFace.go x_1
            (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) a) []
          ((x :: rest).filterMap fun (oi, gi, cf) =>
            if cf.num == 0 then none
            else some ((if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
              else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2), gi, cf))) = _
    exact h2.trans (hFilterMap (fun oi => if oi == (sortCorners3 c0 c1 c2).2.2.2.1 then 0
      else if oi == (sortCorners3 c0 c1 c2).2.2.2.2.1 then 1 else 2) (x :: rest))

lemma regBnd_exact_key {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    let res := st.regBnd ou ov ekOO gL gf1i gf1j isCut
    D2BuilderStateFullWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.bList.size ∧
    res.2.bList.getD res.1 default = ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩ := by
  have hs := D2BuilderState.regBnd_spec h.wf ou ov ekOO gL gf1i gf1j isCut
  dsimp only
  set key : BSpecKey302 := ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩
  have hStep : (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.ieMap = st.ieMap ∧
      (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.ieList = st.ieList ∧
      (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.bList.getD (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 default = key := by
    unfold D2BuilderState.regBnd
    dsimp only
    cases hf : st.bMap.find? key with
    | some id => exact ⟨rfl, rfl, (h.wf.bMap_val key id hf).2⟩
    | none => exact ⟨rfl, rfl, array_getD_push_eq st.bList key default⟩
  refine ⟨⟨hs.1, fun i hi => by rw [hStep.1, hStep.2.1]; exact h.ieMap_rev i (by rw [← hStep.2.1]; exact hi)⟩,
    hs.2.1, hs.2.2.1, hStep.2.2⟩

/-- Generic insertion-sort preservation of any commutative-associative fold over `ℚ`. -/
lemma foldl_add_list_eq_sum {α : Type} (xs : List α) (f : α → ℚ) (init : ℚ) :
    xs.foldl (fun a x => a + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma sortRatPairs_sumG (gamMeta : Array GamMeta302) (denN : Nat) (xs : List (Nat × Rat)) :
    (sortRatPairs xs).foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt denN) (mkRat 0 1) =
    xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt denN) (mkRat 0 1) := by
  let val (p : Nat × Rat) : ℚ := p.2 * mkRat (gamMeta.getD p.1 default).gInt denN
  have hGo : ∀ (x : Nat × Rat) (acc : List (Nat × Rat)),
      ((sortRatPairs.go x acc).map val).sum = val x + (acc.map val).sum := by
    intro x acc
    induction acc with
    | nil => simp [sortRatPairs.go]
    | cons y ys ih =>
      unfold sortRatPairs.go
      split_ifs
      · simp [List.map_cons, List.sum_cons]
      · simp only [List.map_cons, List.sum_cons, ih]; ring
  have hFold : ∀ (ys acc : List (Nat × Rat)),
      ((ys.foldl (fun a x => sortRatPairs.go x a) acc).map val).sum = (acc.map val).sum + (ys.map val).sum := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (sortRatPairs.go y acc), hGo y acc]; ring
  unfold sortRatPairs
  rw [← Array.foldl_toList]
  change (xs.foldl (fun a x => sortRatPairs.go x a) []).foldl (fun a p => a + val p) (mkRat 0 1) =
    xs.foldl (fun a p => a + val p) (mkRat 0 1)
  rw [foldl_add_list_eq_sum _ val (mkRat 0 1), foldl_add_list_eq_sum _ val (mkRat 0 1)]
  congr 1
  have h0 := hFold xs []
  simpa using h0

/-- Exact corner evaluation correspondence: `evalCorner302` matches `D2SymCorner.evalCoeffs`
(up to the `gamLx` term, which is folded separately in `evalFaceSpec302`). -/
lemma evalCorner302_eq_symCorner
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (hFull : D2BuilderStateFullWF stFin)
    {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (c : D2SymCorner) (cn : Corner302)
    (hv : cn.v = vertToV302 c.vert)
    (hek : cn.ek = c.ek.map edgeToE302)
    (hsgn : cn.sgn = c.ekSgn)
    (hie : match c.ie, cn.ie with
      | none, none => True
      | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl
      | _, _ => False)
    (hies : cn.ies = c.ieSgn) :
    let T := dualTableOf302 maps rtb stFin hIlam
    let (p, lx, le) := evalCorner302 maps rtb den.toNat cn
    let (p', lx', le') := c.evalCoeffs den T
    p = p' ∧ lx + c.gamLx = lx' ∧ le = le' := by
  intro T
  unfold evalCorner302 D2SymCorner.evalCoeffs
  have hP0 : mkRat (rtb.pA.getD ((maps.vIdxMap.find? cn.v).getD 0) 0) den.toNat =
      (T.pInt c.vert : ℚ) / (den : ℚ) := by
    rw [hv, mkRat_eq_div_int _ hDen]; rfl
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  dsimp only
  rw [hP0, hek, hsgn]
  cases hc : c.ie <;> cases hn : cn.ie
  · cases hk : c.ek with
    | none =>
      simp only [Option.map_none, hZero, zero_add, and_self]
    | some k =>
      simp only [Option.map_some]
      by_cases h0 : c.ekSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hZero, Int.cast_zero,
          zero_mul, zero_div, zero_add, and_self]
      · have hne : (c.ekSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, mkRat_eq_div_int _ hDen, Int.cast_mul, add_zero]
        exact ⟨trivial, rfl, rfl⟩
  · simp [hc, hn] at hie
  · simp [hc, hn] at hie
  · rename_i lbl ei
    simp only [hc, hn] at hie
    have hFind : stFin.ieMap.find? (ieToIE302 lbl) = some ei := by
      have hr := hFull.ieMap_rev ei hie.1
      rw [hie.2] at hr; exact hr
    have hIdxEq : (stFin.ieMap.find? (ieToIE302 lbl)).getD 0 = ei := by rw [hFind]; rfl
    have hIlamEq : mkRat (rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (T.ilamInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]
    have hIlxEq : mkRat (c.ieSgn * rtb.ilxA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (c.ieSgn * T.ilxInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]; push_cast; rfl
    have hIleEq : mkRat (c.ieSgn * rtb.ileA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) den.toNat =
        (c.ieSgn * T.ileInt lbl : ℚ) / (den : ℚ) := by
      rw [mkRat_eq_div_int _ hDen]; dsimp only [T, dualTableOf302]; rw [hIdxEq]; push_cast; rfl
    dsimp only
    rw [hIlamEq, hies]
    cases hk : c.ek with
    | none =>
      simp only [Option.map_none, hZero]
      by_cases h0 : c.ieSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
          zero_mul, zero_div, add_zero, and_self]
      · have hne : (c.ieSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, hIlxEq, hIleEq, and_self]
    | some k =>
      simp only [Option.map_some]
      by_cases h0 : c.ekSgn = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hZero, Int.cast_zero,
          zero_mul, zero_div]
        by_cases hi0 : c.ieSgn = 0
        · simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
            zero_mul, zero_div, add_zero, and_self]
        · have hne : (c.ieSgn != 0) = true := bne_iff_ne.mpr hi0
          simp only [hne, ↓reduceIte, hIlxEq, hIleEq, and_self]
      · have hne : (c.ekSgn != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, mkRat_eq_div_int _ hDen, Int.cast_mul]
        by_cases hi0 : c.ieSgn = 0
        · simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
            zero_mul, zero_div, add_zero]
          exact ⟨trivial, rfl, rfl⟩
        · have hne2 : (c.ieSgn != 0) = true := bne_iff_ne.mpr hi0
          simp only [hne2, ↓reduceIte]
          have hIlxEq' : (c.ieSgn : ℚ) * (rtb.ilxA.getD ((maps.ieIdxMap.find? ei).getD 0) 0 : ℚ) / (den : ℚ) =
              (c.ieSgn * T.ilxInt lbl : ℚ) / (den : ℚ) := by
            dsimp only [T, dualTableOf302]; rw [hIdxEq]
          have hIleEq' : (c.ieSgn : ℚ) * (rtb.ileA.getD ((maps.ieIdxMap.find? ei).getD 0) 0 : ℚ) / (den : ℚ) =
              (c.ieSgn * T.ileInt lbl : ℚ) / (den : ℚ) := by
            dsimp only [T, dualTableOf302]; rw [hIdxEq]
          rw [hIlxEq', hIleEq']
          exact ⟨trivial, rfl, rfl⟩

/-- Exact `FaceSpecPermEquiv` soundness of `evalFaceSpec302` on a `regFace`-generated key:
sorting the 3 corners via `sortCorners3` + insertion-sorting `gl0` preserves the multiset
of 3 evaluated corners `(p, lx, le)`. -/
lemma evalFaceSpec302_regFace_permEquiv
    {st : D2BuilderState} (hSt : D2BuilderStateFullWF st)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (ft : Nat) (cn0 cn1 cn2 : Corner302) (gl0 : List (Nat × Nat × Rat))
    (hExt : D2BuilderStateExt (st.regFace ft cn0 cn1 cn2 gl0).2 stFin)
    (gamMeta : Array GamMeta302) {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sf : D2SymFace)
    (hc0 : evalCorner302 maps rtb den.toNat cn0 =
      ((sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c0.gamLx,
       (sf.c0.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hc1 : evalCorner302 maps rtb den.toNat cn1 =
      ((sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c1.gamLx,
       (sf.c1.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hc2 : evalCorner302 maps rtb den.toNat cn2 =
      ((sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
       (sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - sf.c2.gamLx,
       (sf.c2.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2))
    (hGlLt : ∀ x ∈ gl0, x.1 < 3)
    (hGl0 : gl0.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
      (sf.c0.gamLx, sf.c1.gamLx, sf.c2.gamLx)) :
    let fi := (st.regFace ft cn0 cn1 cn2 gl0).1
    FaceSpecPermEquiv
      (evalFaceSpec302 maps rtb gamMeta den.toNat (stFin.fList.getD fi default))
      (sf.toFaceSpec den (dualTableOf302 maps rtb stFin hIlam)) := by
  let T := dualTableOf302 maps rtb stFin hIlam
  let res := st.regFace ft cn0 cn1 cn2 gl0
  have hReg := regFace_fullWF_and_eval hSt ft cn0 cn1 cn2 gl0
  have hKeyFin : stFin.fList.getD res.1 default = res.2.fList.getD res.1 default :=
    hExt.f_eq res.1 hReg.2.2.1
  have hKeySpec := hReg.2.2.2 gamMeta hDen
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs
    induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]
      dsimp only [stepF, add3]
      split_ifs <;> ext <;> ring
  have hPermRemap : ∀ (i0 i1 : Nat) (xs : List (Nat × Nat × Rat)),
      (∀ x ∈ xs, x.1 < 3) →
      let r := xs.foldl stepF (0, 0, 0)
      let remap (oi : Nat) : Nat := if oi == i0 then 0 else if oi == i1 then 1 else 2
      let m := (xs.map fun (oi, gi, cf) => (remap oi, gi, cf)).foldl stepF (0, 0, 0)
      (i0 = 0 ∧ i1 = 1 → m = (r.1, r.2.1, r.2.2)) ∧
      (i0 = 0 ∧ i1 = 2 → m = (r.1, r.2.2, r.2.1)) ∧
      (i0 = 1 ∧ i1 = 0 → m = (r.2.1, r.1, r.2.2)) ∧
      (i0 = 1 ∧ i1 = 2 → m = (r.2.1, r.2.2, r.1)) ∧
      (i0 = 2 ∧ i1 = 0 → m = (r.2.2, r.1, r.2.1)) ∧
      (i0 = 2 ∧ i1 = 1 → m = (r.2.2, r.2.1, r.1)) := by
    intro i0 i1 xs hLt
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rcases x with ⟨oi, gi, cf⟩
      have hoiLt : oi < 3 := hLt (oi, gi, cf) (List.mem_cons_self ..)
      have ih' := ih (fun y hy => hLt y (List.mem_cons_of_mem _ hy))
      dsimp only at ih' ⊢
      simp only [List.map_cons, List.foldl_cons]
      rw [hStepAdd _ (stepF (0, 0, 0) _), hStepAdd rest (stepF (0, 0, 0) _)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rintro ⟨rfl, rfl⟩
        try rw [ih'.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.2.1 ⟨rfl, rfl⟩]
        try rw [ih'.2.2.2.2.2 ⟨rfl, rfl⟩]
        dsimp only [stepF, add3]
        have h3 : oi = 0 ∨ oi = 1 ∨ oi = 2 := by omega
        rcases h3 with rfl | rfl | rfl <;>
          simp only [beq_self_eq_true, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
  have hSortCases :
      let sc := sortCorners3 cn0 cn1 cn2
      (sc = (cn0, cn1, cn2, 0, 1, 2)) ∨
      (sc = (cn0, cn2, cn1, 0, 2, 1)) ∨
      (sc = (cn1, cn0, cn2, 1, 0, 2)) ∨
      (sc = (cn1, cn2, cn0, 1, 2, 0)) ∨
      (sc = (cn2, cn0, cn1, 2, 0, 1)) ∨
      (sc = (cn2, cn1, cn0, 2, 1, 0)) := by
    unfold sortCorners3
    by_cases h1 : (cn0.cmp cn1 != Ordering.gt) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (cn1.cmp cn2 != Ordering.gt) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (cn0.cmp cn1 != Ordering.gt) = true <;> simp [h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cn0.cmp cn2 != Ordering.gt) = true <;> simp [h3]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (cn0.cmp cn2 != Ordering.gt) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (cn1.cmp cn0 != Ordering.gt) = true <;> simp [h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (cn1.cmp cn2 != Ordering.gt) = true <;> simp [h3]
  have hB0 : evalCorner302 maps rtb den.toNat cn0 =
      ((sf.c0.evalCoeffs den T).1, (sf.c0.evalCoeffs den T).2.1 - sf.c0.gamLx, (sf.c0.evalCoeffs den T).2.2) := hc0
  have hB1 : evalCorner302 maps rtb den.toNat cn1 =
      ((sf.c1.evalCoeffs den T).1, (sf.c1.evalCoeffs den T).2.1 - sf.c1.gamLx, (sf.c1.evalCoeffs den T).2.2) := hc1
  have hB2 : evalCorner302 maps rtb den.toNat cn2 =
      ((sf.c2.evalCoeffs den T).1, (sf.c2.evalCoeffs den T).2.1 - sf.c2.gamLx, (sf.c2.evalCoeffs den T).2.2) := hc2
  dsimp only
  rw [hKeyFin]
  dsimp only [evalFaceSpec302, D2SymFace.toFaceSpec, FaceSpecPermEquiv]
  rcases hKeySpec with ⟨hC0, hC1, hC2, hGlEq⟩
  dsimp only at hSortCases hC0 hC1 hC2 hGlEq
  generalize sortCorners3 cn0 cn1 cn2 = sc at hSortCases hC0 hC1 hC2 hGlEq
  rw [hC0, hC1, hC2]
  have hGlFold : ∀ (glArr : Array (Nat × Nat × Rat)),
      glArr.foldl stepF (0, 0, 0) =
        (gl0.map fun (oi, gi, cf) =>
          ((if oi == sc.2.2.2.1 then 0
            else if oi == sc.2.2.2.2.1 then 1 else 2), gi, cf)).foldl stepF (0, 0, 0) →
      ∀ u : ℚ × ℚ × ℚ,
        glArr.foldl (fun (a, b, c) (sl, gi, cf) =>
          let gq := mkRat (gamMeta.getD gi default).gInt den.toNat
          let d := cf * gq
          if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) u =
        add3 u ((gl0.map fun (oi, gi, cf) =>
          ((if oi == sc.2.2.2.1 then 0
            else if oi == sc.2.2.2.2.1 then 1 else 2), gi, cf)).foldl stepF (0, 0, 0)) := by
    intro glArr hEq0 u
    change glArr.foldl stepF u = _
    rw [← Array.foldl_toList, hStepAdd glArr.toList u, Array.foldl_toList, hEq0]
  have hGlF := hGlFold (res.2.fList.getD res.1 default).gl hGlEq
  rw [hGlF]
  rcases hSortCases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hB0, hB1, hB2]; dsimp only
    rw [(hPermRemap 0 1 gl0 hGlLt).1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩
  · rw [hB0, hB2, hB1]; dsimp only
    rw [(hPermRemap 0 2 gl0 hGlLt).2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩)
  · rw [hB1, hB0, hB2]; dsimp only
    rw [(hPermRemap 1 0 gl0 hGlLt).2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))
  · rw [hB1, hB2, hB0]; dsimp only
    rw [(hPermRemap 1 2 gl0 hGlLt).2.2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩)))
  · rw [hB2, hB0, hB1]; dsimp only
    rw [(hPermRemap 2 0 gl0 hGlLt).2.2.2.2.1 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))))
  · rw [hB2, hB1, hB0]; dsimp only
    rw [(hPermRemap 2 1 gl0 hGlLt).2.2.2.2.2 ⟨rfl, rfl⟩, hGl0]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl),
      Prod.ext rfl (Prod.ext (by dsimp [add3]; ring) rfl)⟩))))

/-- Exact `BndSpecWeightsEq` + `constM = (sb.f1jShift - sb.f1iShift) * M0Q` soundness of
`evalBndSpecAndConstM302` on a `regBnd`-generated key. -/
lemma evalBndSpecAndConstM302_regBnd_eq
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (stFin : D2BuilderState)
    (gamMeta : Array GamMeta302) {den : Int} (hDen : 0 < den)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sb : D2SymBnd) (gL gf1i gf1j : List (Nat × Rat))
    (hGL : gL.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.lShift)
    (hGi : gf1i.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1iShift)
    (hGj : gf1j.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1jShift) :
    let key : BSpecKey302 :=
      ⟨outerToV302 sb.ou, outerToV302 sb.ov, edgeToE302 sb.ek,
       sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, sb.isCut⟩
    let res := evalBndSpecAndConstM302 maps rtb gamMeta 218039432 1000000000 den.toNat M0Q key
    BndSpecWeightsEq res.1 (sb.toBndSpec den (dualTableOf302 maps rtb stFin hIlam)) ∧
    res.2 = (sb.f1jShift - sb.f1iShift) * M0Q := by
  intro key res
  dsimp only [res, evalBndSpecAndConstM302, key]
  rw [sortRatPairs_sumG gamMeta den.toNat gL, hGL,
      sortRatPairs_sumG gamMeta den.toNat gf1i, hGi,
      sortRatPairs_sumG gamMeta den.toNat gf1j, hGj]
  refine ⟨?_, rfl⟩
  simp [BndSpecWeightsEq, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bndSpecOfRatKey, D2SymBnd.toBndSpec, dualTableOf302,
    mkRat_eq_div_int _ hDen, outerToV302, vertToV302]

/-- Construct a `D2BundleCert` carrying `cert.eq8Rows` and `cert.gamEntries` (with dead dummy
bucket DPs) whose `checkD2Bundle = true` holds directly from `K302StrongBundle`, unlocking
`Oracles.OracleAdapter.d2_gamEntry_midpoint_cut_nonneg` cleanly. -/
noncomputable def mkGamCert302 (cert : K302FullCert) (sb : K302StrongBundle cert) :
    { gc : D2BundleCert //
      checkD2Bundle gc = true ∧
      gc.den = cert.hd.den ∧ gc.eqDen = cert.hd.eqDen ∧
      gc.eq8Rows = cert.eq8Rows ∧ gc.gamEntries = cert.gamEntries ∧
      ∃ hSz : gc.bucketDPs.size = cert.activeBkts.size,
      (∀ (i : Nat) (hi : i < cert.activeBkts.size),
        (gc.bucketDPs[i]'(hSz ▸ hi)).bucket = cert.activeBkts[i]'hi) } := by
  let gc : D2BundleCert := {
    nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K
    den := cert.hd.den, eqDen := cert.hd.eqDen
    gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
    allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6
    e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
    exclBkts := []
    motherTables := #[#[]]
    tableEntries := #[⟨0, []⟩]
    faceBounds := #[], bndOrdBounds := #[], bndCutBounds := #[]
    eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
    bucketDPs := cert.activeBkts.map (fun b => DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP b 0 false)
  }
  have hCheck : checkD2Bundle gc = true := by
    rw [← DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BundleArr_eq]
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BundleArr
    have hB0 : gc.B - (if gc.e1Flag then 1 else 0) = cert.hd.B - cert.hd.e1f := by
      dsimp only [gc]
      have hle := sb.hd_e1_le
      have hcases : cert.hd.e1f = 0 ∨ cert.hd.e1f = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    have hEq8 : allArray gc.eq8Rows (checkD2Eq8Row (gc.B - if gc.e1Flag then 1 else 0) gc.eqDen) = true := by
      rw [hB0]; exact sb.eq8_valid
    have hGam : allArray gc.gamEntries (checkD2GamEntryArr (gc.bucketDPs.map D2BucketDP.bucket) gc.eq8Rows) = true := by
      have hMap : gc.bucketDPs.map D2BucketDP.bucket = cert.activeBkts := by
        dsimp only [gc]; apply Array.ext; · simp
        · intro i hi1 hi2; simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP]
      rw [hMap]; exact sb.gam_valid
    have hTEs : allArray gc.tableEntries (fun te => (DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.materializeD2Table gc.motherTables te).isSome) = true := by
      rw [allArray_iff]; intro i hi
      have hi0 : i = 0 := by simp [gc] at hi; omega
      subst hi0
      rfl
    have hBkts : allArray gc.bucketDPs (checkD2BucketDPArr gc) = true := by
      rw [allArray_iff]; intro i hi
      have hlt : i < cert.activeBkts.size := by simpa [gc] using hi
      have hget : gc.bucketDPs[i]'hi = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP (cert.activeBkts[i]'hlt) 0 false := by
        simp [gc]
      rw [hget, checkD2BucketDPArr_eq]
      exact DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BucketDP_mkDeadBucketDP gc (by simp [gc]) (cert.activeBkts[i]'hlt) 0 false
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨sb.hd_den_pos, sb.hd_eqDen_pos⟩, sb.hd_sum⟩, sb.hd_flags_valid⟩, ⟨⟨⟨hEq8, hGam⟩, hTEs⟩, hBkts⟩⟩
  exact ⟨gc, hCheck, rfl, rfl, rfl, rfl, by simp [gc], fun i hi => by simp [gc, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkDeadBucketDP]⟩

/-- Permutation equivalence between `bktGams.getD bi []` and `activeGamEntries gc bi`
for any additive `ℚ`-valued function of `D2GamEntry`. -/
lemma foldl_bktGams_eq_activeGamEntries
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hGamEq : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (f : D2GamEntry → ℚ) :
    let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    (sb.bktGams.getD bi []).foldl (fun acc gi => acc + f (cert.gamEntries.getD gi defGam)) 0 =
    (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun acc g => acc + f g) 0 := by
  intro defGam
  rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]
  congr 1
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries
  rw [hGamEq]
  let idxs : List Nat := (List.range cert.gamEntries.size).filter (fun j => (cert.gamEntries.getD j defGam).bktIdx == bi)
  have hPerm : (sb.bktGams.getD bi []).Perm idxs := by
    refine (List.perm_ext_iff_of_nodup (sb.gamMeta_spec.bktGams_nodup bi hbi)
      (List.Nodup.filter _ List.nodup_range)).mpr (fun j => ?_)
    rw [sb.gamMeta_spec.bktGams_mem_iff bi hbi j]
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hj, hEq⟩
      exact ⟨hj, by rw [array_getD_eq_getElem _ hj defGam]; exact hEq⟩
    · rintro ⟨hj, hEq⟩
      exact ⟨hj, by rw [array_getD_eq_getElem _ hj defGam] at hEq; exact hEq⟩
  have hMapPerm : ((sb.bktGams.getD bi []).map (fun gi => f (cert.gamEntries.getD gi defGam))).Perm
      (idxs.map (fun gi => f (cert.gamEntries.getD gi defGam))) := hPerm.map _
  have hIdxsMap : idxs.map (fun gi => f (cert.gamEntries.getD gi defGam)) =
      (cert.gamEntries.toList.filter (fun g => g.bktIdx == bi)).map f := by
    have hArr : cert.gamEntries.toList = (List.range cert.gamEntries.size).map (fun j => cert.gamEntries.getD j defGam) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hlt : i < cert.gamEntries.size := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        exact (array_getD_eq_getElem cert.gamEntries hlt defGam).symm
    rw [hArr, List.filter_map]
    simp only [idxs, List.map_map, Function.comp_def]
  rw [hMapPerm.sum_eq, hIdxsMap]

/-! ### Section 5B: `D2BuilderStateFullWF` Propagation, 7 `gam` Shift Equalities, & Atomic Builder Exactness -/

lemma getIE_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st) (k : IE302) :
    D2BuilderStateFullWF (st.getIE k).2 := (getIE_fullWF h k).1

lemma regFace_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ft : Nat) (c0 c1 c2 : Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    D2BuilderStateFullWF (st.regFace ft c0 c1 c2 gl0).2 := (regFace_fullWF_and_eval h ft c0 c1 c2 gl0).1

lemma regBnd_fullWF_only {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    D2BuilderStateFullWF (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2 :=
  (regBnd_exact_key h ou ov ekOO gL gf1i gf1j isCut).1

lemma buildSooCost302Step_fullWF {st : D2BuilderState} (h : D2BuilderStateFullWF st)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fA bA : List Nat) (cA : List D2CutOption) (ai : Nat) :
    D2BuilderStateFullWF
      (buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i
        (fA, bA, cA, st) ai).2.2.2 := by
  unfold buildSooCost302Step; dsimp only
  cases hE1 : ((st.regFace 2 _ _ _ _).2.regBnd _ _ _ _ _ _ false).2.e1Flag
  · simp only [Bool.not_false, ↓reduceIte]
    exact regBnd_fullWF_only (regFace_fullWF_only h 2 _ _ _ _) _ _ _ _ _ _ false
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact regBnd_fullWF_only (regFace_fullWF_only
      (regBnd_fullWF_only (regFace_fullWF_only h 2 _ _ _ _) _ _ _ _ _ _ false)
      2 _ _ _ _) _ _ _ _ _ _ true

lemma buildSooCost302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    D2BuilderStateFullWF
      (buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i).2.2.2.2 := by
  unfold buildSooCost302; dsimp only
  cases hg : (sig.g == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFold : ∀ (oSeq : List V302) (xs : List Nat)
        (acc : List Nat × List Nat × List D2CutOption × D2BuilderState),
        D2BuilderStateFullWF acc.2.2.2 →
        D2BuilderStateFullWF (xs.foldl (buildSooCost302Step gamMeta bktGams bkt
          (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
          gLC endRole firstRadGf1i) acc).2.2.2 := by
      intro oSeq xs
      induction xs with
      | nil => intro acc ha; exact ha
      | cons x rest ih =>
        intro acc ha; rcases acc with ⟨fA, bA, cA, st⟩
        exact ih _ (buildSooCost302Step_fullWF ha ..)
    exact hFold _ (List.range sig.g) ([], [], [], st0) h
  · simp only [↓reduceIte]; exact h

lemma getC2_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool) (glSo1 glSo2 : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2).2.2 := by
  unfold getC2_302; dsimp only
  exact regFace_fullWF_only (regFace_fullWF_only (getIE_fullWF_only h _) 0 _ _ _ _) 3 _ _ _ _

lemma getC4_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  unfold getC4_302; dsimp only
  exact buildSooCost302_fullWF
    (regFace_fullWF_only (regFace_fullWF_only (regFace_fullWF_only
      (regFace_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _)
        0 _ _ _ _) 4 _ _ _ _) 3 _ _ _ _) 3 _ _ _ _) ..

lemma getC6_302_ies_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (sjt diag : Nat) (xyOn : Bool) (sv1 sv2 svA svB : V302) :
    D2BuilderStateFullWF (getC6_302_ies st0 sjt diag xyOn sv1 sv2 svA svB).2.2.2.2.2 := by
  unfold getC6_302_ies; dsimp only
  cases st0.tieC6Ie
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _) _) _
  · simp only [↓reduceIte]
    exact getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only (getIE_fullWF_only h _) _) _) _) _

lemma getC6_302_diag_fullWF {st6 : D2BuilderState} (h : D2BuilderStateFullWF st6)
    (diag : Nat) (sv1 sv2 svA svB : V302) (e12 e1A eAB eB2 eDg : Nat) :
    D2BuilderStateFullWF (getC6_302_diag st6 diag sv1 sv2 svA svB e12 e1A eAB eB2 eDg).2.2 := by
  unfold getC6_302_diag; dsimp only
  cases (diag == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact regFace_fullWF_only (regFace_fullWF_only h 4 _ _ _ _) 4 _ _ _ _
  · simp only [↓reduceIte]; exact regFace_fullWF_only (regFace_fullWF_only h 4 _ _ _ _) 4 _ _ _ _

lemma getC6_302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  unfold getC6_302; dsimp only
  exact buildSooCost302_fullWF (buildSooCost302_fullWF
    (regFace_fullWF_only (regFace_fullWF_only (regFace_fullWF_only
      (getC6_302_diag_fullWF (regFace_fullWF_only (getC6_302_ies_fullWF h ..) 0 _ _ _ _) ..)
        3 _ _ _ _) 3 _ _ _ _) 3 _ _ _ _) ..) ..

lemma emitCand302_fullWF {acc : SectorBuildAcc} (h : D2BuilderStateFullWF acc.2.2.2.2.2.2)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (aj t srcId lCur eCur : Nat) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302)
    (xyOn : Bool) (gLC radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool) :
    D2BuilderStateFullWF
      (emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur
        gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  unfold emitCand302; dsimp only at h ⊢
  by_cases ht : t > 0
  · simp only [ht, ↓reduceIte]
    cases (t == aj - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact buildSooCost302_fullWF h ..
    · simp only [↓reduceIte]; exact buildSooCost302_fullWF h ..
  · simp only [ht, ↓reduceIte]
    cases (t == aj - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [↓reduceIte]; exact h

lemma foldl_sectorAcc_fullWF {α : Type _} (f : SectorBuildAcc → α → SectorBuildAcc)
    (hf : ∀ acc x, D2BuilderStateFullWF acc.2.2.2.2.2.2 → D2BuilderStateFullWF (f acc x).2.2.2.2.2.2)
    (xs : List α) (acc : SectorBuildAcc) (h : D2BuilderStateFullWF acc.2.2.2.2.2.2) :
    D2BuilderStateFullWF (xs.foldl f acc).2.2.2.2.2.2 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x rest ih => exact ih (f acc x) (hf acc x h)

lemma ite_sectorAcc_fullWF {c : Prop} [Decidable c] {a b : SectorBuildAcc}
    (ha : D2BuilderStateFullWF a.2.2.2.2.2.2) (hb : D2BuilderStateFullWF b.2.2.2.2.2.2) :
    D2BuilderStateFullWF (if c then a else b).2.2.2.2.2.2 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

lemma sectorStepC2_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accB : SectorBuildAcc} (h : D2BuilderStateFullWF accB.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB).2.2.2.2.2.2 := by
  unfold sectorStepC2_302
  refine ite_sectorAcc_fullWF h ?_
  dsimp only
  exact ite_sectorAcc_fullWF h (by apply emitCand302_fullWF; dsimp only; apply getC2_302_fullWF; exact h)

lemma sectorStepC4_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accC : SectorBuildAcc} (h : D2BuilderStateFullWF accC.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accC).2.2.2.2.2.2 := by
  unfold sectorStepC4_302
  refine ite_sectorAcc_fullWF h ?_
  refine foldl_sectorAcc_fullWF _ (fun accX gT0 haX => ?_) _ _ h
  unfold sectorStepC4Body_302; dsimp only
  refine ite_sectorAcc_fullWF haX ?_
  have h4 := getC4_302_fullWF haX gamMeta bktGams bkt sCur sNxt (gT0 + 1)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
    tau sj xyOn gLC glSo1 glSo2 radBlk
  generalize hG4 : getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt (gT0 + 1)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
    (oBetween302 accX.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
    tau sj xyOn gLC glSo1 glSo2 radBlk = r4
  rw [hG4] at h4
  apply emitCand302_fullWF; exact h4

lemma sectorStepC6_302_fullWF (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    {accD : SectorBuildAcc} (h : D2BuilderStateFullWF accD.2.2.2.2.2.2) :
    D2BuilderStateFullWF (sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
      remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accD).2.2.2.2.2.2 := by
  unfold sectorStepC6_302
  refine ite_sectorAcc_fullWF h ?_
  refine foldl_sectorAcc_fullWF _ (fun accA' gA haA' => ?_) _ _ h
  refine foldl_sectorAcc_fullWF _ (fun accX gB haX => ?_) _ _ haA'
  unfold sectorStepC6B_302; dsimp only
  refine ite_sectorAcc_fullWF haX ?_
  refine foldl_sectorAcc_fullWF _ (fun accY dg haY => ?_) _ _ haX
  unfold sectorStepC6Dg_302; dsimp only
  apply emitCand302_fullWF; dsimp only
  apply getC6_302_fullWF; exact haY

lemma buildOneSector302Exact_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302)
    (sStart sEnd : Sig302) (xyOn : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    D2BuilderStateFullWF
      (buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY).2.2.2 := by
  unfold buildOneSector302Exact; dsimp only
  refine foldl_sectorAcc_fullWF _ (fun acc t ha => ?_) (List.range aj) _ h
  rcases acc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
  unfold sectorLayer302; dsimp only at ha ⊢
  rw [← Array.foldl_toList]
  refine foldl_sectorAcc_fullWF _ (fun accA srcId haA => ?_) _ _ ha
  unfold sectorStepSrc_302; dsimp only
  refine foldl_sectorAcc_fullWF _ (fun accB sNxt haB => ?_) _ _ haA
  unfold sectorStepSNxt_302; dsimp only
  apply sectorStepC6_302_fullWF
  apply sectorStepC4_302_fullWF
  apply sectorStepC2_302_fullWF
  exact haB

lemma joinInnerStep302_fullWF {acc : JoinAcc302} (h : D2BuilderStateFullWF acc.2.2.2.2.2)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
    (s0N s1N : Array D2NdKey2) (e0Id e1Id : Nat) :
    D2BuilderStateFullWF
      (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id).2.2.2.2.2 := by
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  unfold joinInnerStep302; dsimp only at h ⊢
  cases (!((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases fxM.find? _
    · cases fyM.find? _
      · exact buildSooCost302_fullWF (buildSooCost302_fullWF h ..) ..
      · exact buildSooCost302_fullWF h ..
    · cases fyM.find? _
      · exact buildSooCost302_fullWF h ..
      · exact h
  · simp only [↓reduceIte]; exact h

lemma buildOneBucket302_fullWF {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket) :
    D2BuilderStateFullWF (buildOneBucket302 st0 cert gamMeta bktGams bi bkt).2 := by
  unfold buildOneBucket302; dsimp only
  have hFold1 : ∀ (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
      (s0N s1N : Array D2NdKey2) (xs : List Nat) (acc : JoinAcc302) (e0Id : Nat),
      D2BuilderStateFullWF acc.2.2.2.2.2 →
      D2BuilderStateFullWF
        (xs.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc).2.2.2.2.2 := by
    intro eTot portGe3 xyOn sX sY s0N s1N xs; induction xs with
    | nil => intro acc _ ha; exact ha
    | cons _ _ ih => intro acc e0Id ha; exact ih _ e0Id (joinInnerStep302_fullWF ha ..)
  have hFold0 : ∀ (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
      (s0N s1N : Array D2NdKey2) (s0E s1E : Array Nat) (acc : JoinAcc302),
      D2BuilderStateFullWF acc.2.2.2.2.2 →
      D2BuilderStateFullWF (s0E.foldl (fun a e0Id =>
        s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a) acc).2.2.2.2.2 := by
    intro eTot portGe3 xyOn sX sY s0N s1N s0E s1E acc ha
    rw [← Array.foldl_toList]
    revert acc
    induction s0E.toList with
    | nil => intro acc ha; exact ha
    | cons x _ ih =>
      intro acc ha; refine ih _ ?_; dsimp only; rw [← Array.foldl_toList]; exact hFold1 _ _ _ _ _ _ _ s1E.toList acc x ha
  refine hFold0 _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only
  exact buildOneSector302Exact_fullWF (buildOneSector302Exact_fullWF
    (regFace_fullWF_only (regFace_fullWF_only h 1 _ _ _ _) 1 _ _ _ _) ..) ..

lemma buildAllBucketsByBi302_fullWF
    {cert : K302FullCert} {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    {builtAll : Array D2BuiltBkt} {stFin : D2BuilderState} {bktRangeRev : Array (List Nat)}
    {bi0 : Nat} {ba0 : Array D2BuiltBkt} {st0 : D2BuilderState} {br0 : Array (List Nat)}
    (h0 : D2BuilderStateFullWF st0) (hSz : ba0.size = bi0)
    (hRun : buildAllBucketsByBi302 cert gamMeta bktGams bi0 ba0 st0 br0 =
      some (builtAll, stFin, bktRangeRev)) :
    D2BuilderStateFullWF stFin ∧
    ∀ bi, bi0 ≤ bi → bi < cert.activeBkts.size →
      ∃ stPre, D2BuilderStateFullWF stPre ∧
        D2BuilderStateExt st0 stPre ∧
        D2BuilderStateExt stPre stFin ∧
        D2BuilderStateExt (buildOneBucket302 stPre cert gamMeta (bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).2 stFin ∧
        (buildOneBucket302 stPre cert gamMeta (bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = builtAll.getD bi default := by
  induction hrem : cert.activeBkts.size - bi0 generalizing bi0 ba0 st0 br0 with
  | zero =>
    have hge : ¬ bi0 < cert.activeBkts.size := by omega
    unfold buildAllBucketsByBi302 at hRun
    simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl, rfl⟩
    exact ⟨h0, fun bi h1 h2 => by omega⟩
  | succ rem ih =>
    have hlt : bi0 < cert.activeBkts.size := by omega
    unfold buildAllBucketsByBi302 at hRun
    simp only [hlt, ↓reduceIte] at hRun
    generalize hB : buildOneBucket302 st0 cert gamMeta (bktGams.getD bi0 []) bi0
      (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩) = pr at hRun
    rcases pr with ⟨bb, sx'⟩
    dsimp only at hRun
    cases hAud : auditBucketCons302 sx' gamMeta (bktGams.getD bi0 []) bb with
    | false => rw [hAud] at hRun; simp at hRun
    | true =>
      rw [hAud] at hRun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
      have hFull' : D2BuilderStateFullWF sx' := by
        have := buildOneBucket302_fullWF h0 cert gamMeta (bktGams.getD bi0 []) bi0
          (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩)
        rwa [hB] at this
      have hExt1 : D2BuilderStateExt st0 sx' :=
        (buildOneBucket302_wf_eq h0.wf cert gamMeta (bktGams.getD bi0 []) bi0
          (cert.activeBkts.getD bi0 ⟨0, 0, 0, 0, 0, 0⟩) hB).2.1
      have hRec := ih hFull' (by simp [hSz]) hRun (by omega)
      have hExtTail : D2BuilderStateExt sx' stFin := by
        by_cases hNext : bi0 + 1 < cert.activeBkts.size
        · obtain ⟨sp, _, he1, he2, _⟩ := hRec.2 (bi0 + 1) le_rfl hNext
          exact d2BuilderStateExt_trans he1 he2
        · have hge2 : ¬ bi0 + 1 < cert.activeBkts.size := hNext
          unfold buildAllBucketsByBi302 at hRun
          simp only [hge2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
          rcases hRun with ⟨_, rfl, _⟩
          exact d2BuilderStateExt_refl sx'
      have hBaAt : builtAll.getD bi0 default = bb := by
        have hPush : ∀ (k : Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState) (br : Array (List Nat)),
            bi0 < ba.size → ba.getD bi0 default = bb →
            buildAllBucketsByBi302 cert gamMeta bktGams k ba sx br = some (builtAll, stFin, bktRangeRev) →
            builtAll.getD bi0 default = bb := by
          intro k
          induction hr2 : cert.activeBkts.size - k generalizing k with
          | zero =>
            intro ba sx br _ hEq hC
            unfold buildAllBucketsByBi302 at hC
            simp only [show ¬ k < cert.activeBkts.size by omega, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hC
            rcases hC with ⟨rfl, _, _⟩; exact hEq
          | succ r2 ih2 =>
            intro ba sx br hltBa hEq hC
            unfold buildAllBucketsByBi302 at hC
            simp only [show k < cert.activeBkts.size by omega, ↓reduceIte] at hC
            generalize hBk : buildOneBucket302 sx cert gamMeta (bktGams.getD k []) k
              (cert.activeBkts.getD k ⟨0, 0, 0, 0, 0, 0⟩) = prk at hC
            rcases prk with ⟨bbk, sxk⟩; dsimp only at hC
            split_ifs at hC
            exact ih2 (k + 1) (by omega) (ba.push bbk) sxk _ (by simp; omega)
              (by rw [array_getD_push_lt _ _ _ hltBa, hEq]) hC
        exact hPush (bi0 + 1) (ba0.push bb) sx' _ (by simp [hSz])
          (by rw [← hSz, array_getD_push_eq]) hRun
      refine ⟨hRec.1, fun bi hge hltB => ?_⟩
      by_cases hEq : bi = bi0
      · subst hEq
        exact ⟨st0, h0, d2BuilderStateExt_refl st0, d2BuilderStateExt_trans hExt1 hExtTail,
          by rw [hB]; exact hExtTail, by rw [hB, hBaAt]⟩
      · obtain ⟨stPre, hPF, hE1, hE2, hEEnd, hEqB⟩ := hRec.2 bi (by omega) hltB
        exact ⟨stPre, hPF, d2BuilderStateExt_trans hExt1 hE1, hE2, hEEnd, hEqB⟩

lemma strongBundle_stFin_and_stPre_fullWF {cert : K302FullCert} (sb : K302StrongBundle cert) :
    D2BuilderStateFullWF sb.stFin ∧
    ∀ bi < cert.activeBkts.size,
      ∃ stPre, D2BuilderStateFullWF stPre ∧
        stPre.secTag = hasSecTag cert.hd.flags ∧
        stPre.xySplitReq = hasXySplit cert.hd.flags ∧
        stPre.tieC6Ie = hasTieC6Ie cert.hd.flags ∧
        stPre.keepO3Gb = hasKeepO3Gb cert.hd.flags ∧
        stPre.hasH3 = decide (3 ≤ cert.hd.gmm) ∧
        stPre.e1Flag = (cert.hd.e1f != 0) ∧
        stPre.forbidC200 = cert.hd.fc200 ∧
        stPre.mFrac = M0Q ∧
        D2BuilderStateExt stPre sb.stFin ∧
        D2BuilderStateExt (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).2 sb.stFin ∧
        (buildOneBucket302 stPre cert sb.gamMeta (sb.bktGams.getD bi []) bi
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = sb.builtAll.getD bi default := by
  obtain ⟨brRev, hAllB⟩ := sb.buildAll_eq
  have hInit := initBuilderState_fullWF (hasSecTag cert.hd.flags) (hasXySplit cert.hd.flags)
    (hasTieC6Ie cert.hd.flags) (hasKeepO3Gb cert.hd.flags) (3 ≤ cert.hd.gmm)
    (cert.hd.e1f != 0) cert.hd.fc200 (mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat)
  have hF := buildAllBucketsByBi302_fullWF hInit (by simp) hAllB
  refine ⟨hF.1, fun bi hbi => ?_⟩
  obtain ⟨stPre, hPF, hE0, hEFin, hEEnd, hEq⟩ := hF.2 bi (Nat.zero_le _) hbi
  refine ⟨stPre, hPF, hE0.secTag_eq, hE0.xySplitReq_eq, hE0.tieC6Ie_eq, hE0.keepO3Gb_eq,
    hE0.hasH3_eq, hE0.e1Flag_eq, hE0.forbidC200_eq, ?_, hEFin, hEEnd, hEq⟩
  rw [hE0.mFrac_eq, sb.hd_uNum, sb.hd_uDen, M0Q_eq_mFrac]

/-! #### Exact 7 `gam` Shift Equalities (`Bridges.SectorDPOnline` ↔ `TwoDeep.AutomatonSpec`) -/

lemma gamMeta_matches_entry {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (_hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) {gi : Nat} (hgiM : gi ∈ sb.bktGams.getD bi []) :
    let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let gm := sb.gamMeta.getD gi default
    let g := cert.gamEntries.getD gi defGam
    gm.uX = g.uX ∧ gm.uY = g.uY ∧ gm.side = g.side ∧ gm.k = g.k ∧ gm.gInt = g.gInt ∧
    (gm.Ak, gm.B0k, gm.ck) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g ∧
    gm.wa = (g.wa100 : ℚ) / 100 ∧ gm.wb = (g.wb100 : ℚ) / 100 ∧
    gm.wc = (g.wc100 : ℚ) / 100 ∧ gm.wd = (g.wd100 : ℚ) / 100 ∧
    mkRat gm.gInt cert.hd.den.toNat = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g := by
  intro defGam gm g
  obtain ⟨hgiLt, _⟩ := (sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp hgiM
  have hgEq : g = cert.gamEntries[gi]'hgiLt := array_getD_eq_getElem cert.gamEntries hgiLt defGam
  obtain ⟨row, _, _, hFindArr, hGmEq⟩ := sb.gamMeta_spec.gamMeta_at gi hgiLt
  have hFindList : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.lookupEq8Row gc g.k = some row := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.lookupEq8Row
    rw [hEq8, hgEq]
    simpa [Array.find?_toList] using hFindArr
  have hCoeffs : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g =
      ((row.aNum : ℚ) / (cert.hd.eqDen : ℚ), (row.b0Num : ℚ) / (cert.hd.eqDen : ℚ),
       (row.cNum : ℚ) / (cert.hd.eqDen : ℚ)) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ
    rw [hFindList, hEqDen]
  have h100 : (0 : Int) < 100 := by omega
  have hmk100 : ∀ n : Nat, mkRat (Int.ofNat n) 100 = (n : ℚ) / 100 := fun n => by
    rw [show (100 : Nat) = (100 : Int).toNat from rfl, mkRat_eq_div_int _ h100]; simp
  dsimp only [gm]
  refine ⟨by rw [hGmEq, hgEq], by rw [hGmEq, hgEq], by rw [hGmEq, hgEq], by rw [hGmEq, hgEq],
    by rw [hGmEq, hgEq], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGmEq, hCoeffs, mkRat_eq_div_int _ sb.hd_eqDen_pos, mkRat_eq_div_int _ sb.hd_eqDen_pos,
        mkRat_eq_div_int _ sb.hd_eqDen_pos]
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq]; exact hmk100 _
  · rw [hGmEq, hgEq, mkRat_eq_div_int _ sb.hd_den_pos]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ; rw [hDen]

lemma gamMeta_weights_ne_zero {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) {gi : Nat} (hgiM : gi ∈ sb.bktGams.getD bi []) :
    let gm := sb.gamMeta.getD gi default
    gm.wa ≠ 0 ∧ gm.wb ≠ 0 ∧ gm.wc ≠ 0 ∧ gm.wd ≠ 0 := by
  have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgiM
  obtain ⟨hgiLt, _⟩ := (sb.gamMeta_spec.bktGams_mem_iff bi hbi gi).mp hgiM
  have hgV := (allArray_iff cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows)).mp sb.gam_valid gi hgiLt
  unfold checkD2GamEntryArr at hgV
  have hPos : 0 < (cert.gamEntries[gi]'hgiLt).wa100 ∧ 0 < (cert.gamEntries[gi]'hgiLt).wb100 ∧
      0 < (cert.gamEntries[gi]'hgiLt).wc100 ∧ 0 < (cert.gamEntries[gi]'hgiLt).wd100 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgV
    exact ⟨hgV.1.1.1.1.1.2, hgV.1.1.1.1.2, hgV.1.1.1.2, hgV.1.1.2⟩
  have hgEq : cert.gamEntries.getD gi ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = cert.gamEntries[gi]'hgiLt :=
    array_getD_eq_getElem cert.gamEntries hgiLt _
  dsimp only
  rw [hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hgEq]
  exact ⟨by have := hPos.1; positivity, by have := hPos.2.1; positivity,
    by have := hPos.2.2.1; positivity, by have := hPos.2.2.2; positivity⟩

lemma gamSdd_fold_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    let (glX, glY) := (sb.bktGams.getD bi []).foldl (fun (gx, gy) gi =>
      let gm := sb.gamMeta.getD gi default
      let m1wb := ratDiv (mkRat (-1) 1) gm.wb
      let p2wb := ratDiv (mkRat 2 1) gm.wb
      let m1wc := ratDiv (mkRat (-1) 1) gm.wc
      let p2wc := ratDiv (mkRat 2 1) gm.wc
      ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
       (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], [])
    let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
      let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
      if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
      else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
      else (acc.1, acc.2.1, acc.2.2 + d)
    (∀ x ∈ glX, x.1 < 3) ∧ (∀ x ∈ glY, x.1 < 3) ∧
    glX.foldl stepF (0, 0, 0) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ gc bi false ∧
    glY.foldl stepF (0, 0, 0) = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ gc bi true := by
  dsimp only
  let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
    let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
    if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
    else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + d)
  let defGam : D2GamEntry := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs; induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u; simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]; dsimp only [stepF, add3]; split_ifs <;> ext <;> ring
  have hGen : ∀ (xs : List Nat) (gx0 gy0 : List (Nat × Nat × Rat)),
      (∀ gi ∈ xs, gi ∈ sb.bktGams.getD bi []) →
      (∀ x ∈ gx0, x.1 < 3) → (∀ x ∈ gy0, x.1 < 3) →
      let r := xs.foldl (fun (gx, gy) gi =>
        let gm := sb.gamMeta.getD gi default
        let m1wb := ratDiv (mkRat (-1) 1) gm.wb
        let p2wb := ratDiv (mkRat 2 1) gm.wb
        let m1wc := ratDiv (mkRat (-1) 1) gm.wc
        let p2wc := ratDiv (mkRat 2 1) gm.wc
        ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
         (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) (gx0, gy0)
      (∀ x ∈ r.1, x.1 < 3) ∧ (∀ x ∈ r.2, x.1 < 3) ∧
      r.1.foldl stepF (0, 0, 0) = add3 (gx0.foldl stepF (0, 0, 0))
        (xs.foldl (fun a gi =>
          let gm := sb.gamMeta.getD gi default
          let gq := mkRat gm.gInt cert.hd.den.toNat
          (a.1 + (-1 / gm.wb) * gq, a.2.1 + (2 / gm.wb) * gq, a.2.2 + (2 / gm.wb) * gq)) (0, 0, 0)) ∧
      r.2.foldl stepF (0, 0, 0) = add3 (gy0.foldl stepF (0, 0, 0))
        (xs.foldl (fun a gi =>
          let gm := sb.gamMeta.getD gi default
          let gq := mkRat gm.gInt cert.hd.den.toNat
          (a.1 + (-1 / gm.wc) * gq, a.2.1 + (2 / gm.wc) * gq, a.2.2 + (2 / gm.wc) * gq)) (0, 0, 0)) := by
    intro xs
    have hF3 : ∀ (f : Nat → ℚ × ℚ × ℚ) (ys : List Nat) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun a y => add3 a (f y)) u = add3 u (ys.foldl (fun a y => add3 a (f y)) (0, 0, 0)) := by
      intro f ys; induction ys with
      | nil => intro u; simp [add3]
      | cons y rest ih =>
        intro u; simp only [List.foldl_cons]
        rw [ih (add3 u (f y)), ih (add3 (0, 0, 0) (f y))]; dsimp only [add3]; ext <;> ring
    induction xs with
    | nil => intro gx0 gy0 _ hx hy; exact ⟨hx, hy, by simp [add3], by simp [add3]⟩
    | cons gi rest ih =>
      intro gx0 gy0 hxs hx hy
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi (hxs gi List.mem_cons_self)
      simp only [List.foldl_cons]
      have hx' : ∀ x ∈ (0, gi, ratDiv (mkRat (-1) 1) (sb.gamMeta.getD gi default).wb) ::
          (1, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wb) ::
          (2, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wb) :: gx0, x.1 < 3 := by
        intro x hxM; rcases List.mem_cons.mp hxM with rfl | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · omega
          · rcases List.mem_cons.mp h2 with rfl | h3
            · omega
            · exact hx x h3
      have hy' : ∀ x ∈ (0, gi, ratDiv (mkRat (-1) 1) (sb.gamMeta.getD gi default).wc) ::
          (1, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wc) ::
          (2, gi, ratDiv (mkRat 2 1) (sb.gamMeta.getD gi default).wc) :: gy0, x.1 < 3 := by
        intro x hyM; rcases List.mem_cons.mp hyM with rfl | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · omega
          · rcases List.mem_cons.mp h2 with rfl | h3
            · omega
            · exact hy x h3
      have hRec := ih _ _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hx' hy'
      refine ⟨hRec.1, hRec.2.1, ?_, ?_⟩
      · rw [hRec.2.2.1]
        simp only [List.foldl_cons]
        rw [hStepAdd gx0 _]
        conv_rhs =>
          rw [hF3 (fun j => let gm := sb.gamMeta.getD j default; let gq := mkRat gm.gInt cert.hd.den.toNat; ((-1 / gm.wb) * gq, (2 / gm.wb) * gq, (2 / gm.wb) * gq)) rest _]
        dsimp only [stepF, add3]
        simp only [ratDiv_eq_div_q _ _ hW.2.1, show mkRat (-1) 1 = (-1 : ℚ) by simp [Rat.mkRat_eq_div],
          show mkRat 2 1 = (2 : ℚ) by simp [Rat.mkRat_eq_div], beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          Bool.false_eq_true]
        ext <;> ring
      · rw [hRec.2.2.2]
        simp only [List.foldl_cons]
        rw [hStepAdd gy0 _]
        conv_rhs =>
          rw [hF3 (fun j => let gm := sb.gamMeta.getD j default; let gq := mkRat gm.gInt cert.hd.den.toNat; ((-1 / gm.wc) * gq, (2 / gm.wc) * gq, (2 / gm.wc) * gq)) rest _]
        dsimp only [stepF, add3]
        simp only [ratDiv_eq_div_q _ _ hW.2.2.1, show mkRat (-1) 1 = (-1 : ℚ) by simp [Rat.mkRat_eq_div],
          show mkRat 2 1 = (2 : ℚ) by simp [Rat.mkRat_eq_div], beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          Bool.false_eq_true]
        ext <;> ring
  have hG := hGen (sb.bktGams.getD bi []) [] [] (fun _ h => h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hFold3 : ∀ (f1 f2 f3 : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) (0, 0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0, xs.foldl (fun a g => a + f3 g) 0) := by
    intro f1 f2 f3 xs
    have hA : ∀ (ys : List D2GamEntry) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2.1, ys.foldl (fun a g => a + f3 g) u.2.2) := by
      intro ys; induction ys with
      | nil => intro u; rfl
      | cons y rest ih => intro u; exact ih _
    exact hA xs (0, 0, 0)
  have hFold3Nat : ∀ (f1 f2 f3 : Nat → ℚ) (xs : List Nat),
      xs.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) (0, 0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0, xs.foldl (fun a g => a + f3 g) 0) := by
    intro f1 f2 f3 xs
    have hA : ∀ (ys : List Nat) (u : ℚ × ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ × ℚ) g => (a.1 + f1 g, a.2.1 + f2 g, a.2.2 + f3 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2.1, ys.foldl (fun a g => a + f3 g) u.2.2) := by
      intro ys; induction ys with
      | nil => intro u; rfl
      | cons y rest ih => intro u; exact ih _
    exact hA xs (0, 0, 0)
  have hCong : ∀ (f : Nat → ℚ) (h : D2GamEntry → ℚ),
      (∀ gi ∈ sb.bktGams.getD bi [], f gi = h (cert.gamEntries.getD gi defGam)) →
      (sb.bktGams.getD bi []).foldl (fun a gi => a + f gi) 0 =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + h g) 0 := by
    intro f h hEq
    rw [foldl_add_list_eq_sum, List.map_congr_left hEq, ← foldl_add_list_eq_sum]
    exact foldl_bktGams_eq_activeGamEntries hGam hbi h
  refine ⟨hG.1, hG.2.1, ?_, ?_⟩
  · rw [hG.2.2.1]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    rw [hFold3Nat]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFold3]
    congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
    · congr 1
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · rw [hG.2.2.2]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    rw [hFold3Nat]; unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSddShiftsQ
    simp only [↓reduceIte]
    rw [hFold3]
    congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
    · congr 1
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
      · exact hCong _ _ fun gi hgi => by
          have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
          rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]

/-- Helper for additive `List (Nat × Rat)` shift foldl matching `activeGamEntries`. -/
lemma foldl_ratPair_sum_eq_activeGam
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (xs : List (Nat × Rat)) (fNat : Nat → ℚ) (fEnt : D2GamEntry → ℚ)
    (hXs : xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      (sb.bktGams.getD bi []).foldl (fun a gi => a + fNat gi) 0)
    (hCong : ∀ gi ∈ sb.bktGams.getD bi [], fNat gi = fEnt (cert.gamEntries.getD gi ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) :
    xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + fEnt g) 0 := by
  rw [hXs, foldl_add_list_eq_sum, List.map_congr_left hCong, ← foldl_add_list_eq_sum]
  exact foldl_bktGams_eq_activeGamEntries hGam hbi fEnt

lemma gam_sector_shifts_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let bg := sb.bktGams.getD bi []
    let sumP (xs : List (Nat × Rat)) : ℚ :=
      xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1)
    let m2 := M0Q * M0Q
    let gL0 := bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
    let gL1 := bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
    let gx0Gl := if bkt.gX == 0 then bg.map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wa) else []
    let gy0Gl := if bkt.gY == 0 then bg.map fun gi => (gi, ratDiv (mkRat 4 1) (sb.gamMeta.getD gi default).wd) else []
    let radX := if bkt.gX == 0 && bkt.L0 ≥ 1 then
      bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []
    let radY := if bkt.gY == 0 && bkt.L1 ≥ 1 then
      bg.filterMap fun gi => let gm := sb.gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * M0Q * gm.ck) else none else []
    sumP gL0 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi false ∧
    sumP gL1 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi true ∧
    sumP gx0Gl = (if bkt.gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0) ∧
    sumP gy0Gl = (if bkt.gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0) ∧
    sumP radX = (if bkt.gX == 0 && decide (1 ≤ bkt.L0) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0) ∧
    sumP radY = (if bkt.gY == 0 && decide (1 ≤ bkt.L1) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0) := by
  intro bkt bg sumP m2 gL0 gL1 gx0Gl gy0Gl radX radY
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hP4 : mkRat 4 1 = (4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hFM : ∀ (pred : Nat → Bool) (cf : Nat → Rat) (xs : List Nat),
      (∀ gi, pred gi = false → cf gi = 0 → True) →
      sumP (xs.filterMap fun gi => if pred gi then some (gi, cf gi) else none) =
      xs.foldl (fun a gi => a + if pred gi then cf gi * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat else 0) 0 := by
    intro pred cf xs _
    dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum, zero_add, zero_add]
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hp : pred x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
  have hMap : ∀ (cf : Nat → Rat) (xs : List Nat),
      sumP (xs.map fun gi => (gi, cf gi)) =
      xs.foldl (fun a gi => a + cf gi * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat) 0 := by
    intro cf xs
    dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum, List.map_map]
    rfl
  have hFoldIte : ∀ (p : D2GamEntry → Bool) (f : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun a g => if p g then a + f g else a) 0 =
      xs.foldl (fun a g => a + if p g then f g else 0) 0 := by
    intro p f xs
    have hGen : ∀ (ys : List D2GamEntry) (u : ℚ),
        ys.foldl (fun a g => if p g then a + f g else a) u =
        ys.foldl (fun a g => a + if p g then f g else 0) u := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons y rest ih =>
        intro u; simp only [List.foldl_cons]
        cases p y <;> simp [ih]
    exact hGen xs 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFoldIte]
    refine foldl_ratPair_sum_eq_activeGam hGam hbi gL0 _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
    rw [hm.2.2.1, hM4, hm.2.2.2.2.2.2.2.2.2.2, hAk]
    cases hS : ((cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩).side == 0)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).1
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [Bool.true_and, bne, hNe, Bool.not_false, ↓reduceIte, m2]; ring
  · unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ
    simp only [↓reduceIte]
    rw [hFoldIte]
    refine foldl_ratPair_sum_eq_activeGam hGam hbi gL1 _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
    rw [hm.2.2.1, hM4, hm.2.2.2.2.2.2.2.2.2.2, hAk]
    cases hS : ((cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩).side == 1)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).1
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [Bool.true_and, bne, hNe, Bool.not_false, ↓reduceIte, m2]; ring
  · dsimp only [gx0Gl]
    cases hg0 : (bkt.gX == 0)
    · simp [sumP, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ; simp only [Bool.false_eq_true, ↓reduceIte]
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hMap _ bg) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi hgi
      rw [ratDiv_eq_div_q _ _ hW.1, hP4, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · dsimp only [gy0Gl]
    cases hg0 : (bkt.gY == 0)
    · simp [sumP, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ; simp only [↓reduceIte]
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hMap _ bg) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi hgi
      rw [ratDiv_eq_div_q _ _ hW.2.2.2, hP4, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
  · dsimp only [radX]
    cases hc : (bkt.gX == 0 && decide (1 ≤ bkt.L0))
    · simp only [Bool.false_eq_true, ↓reduceIte, sumP, List.foldl_nil, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hM4, hm.2.2.2.2.2.2.2.2.2.2, hCk]
      set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.2
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [bne, hNe, Bool.not_false, ↓reduceIte]
  · dsimp only [radY]
    cases hc : (bkt.gY == 0 && decide (1 ≤ bkt.L1))
    · simp only [Bool.false_eq_true, ↓reduceIte, sumP, List.foldl_nil, hZero]
    · simp only [↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ
      refine foldl_ratPair_sum_eq_activeGam hGam hbi _ _ _ (hFM _ _ bg (fun _ _ _ => trivial)) (fun gi hgi => ?_)
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hM4, hm.2.2.2.2.2.2.2.2.2.2, hCk]
      set c := (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.2
      by_cases h0 : c = 0
      · simp [h0]
      · have hNe : (c.num == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq, Rat.num_eq_zero]; exact h0
        simp only [bne, hNe, Bool.not_false, ↓reduceIte]

lemma gam_port_soo_shifts_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) (isY : Bool) (g ai : Nat) (hgPos : 0 < g) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let bg := sb.bktGams.getD bi []
    let role : Nat := if isY then 1 else 0
    let m2 := M0Q * M0Q
    let glL : List (Nat × Nat × Rat) := bg.foldl (fun acc gi =>
      let gm := sb.gamMeta.getD gi default
      let uHere := if role == 0 then gm.uX else gm.uY
      let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
      if uHere < g && ai == uHere then (2, gi, cw) :: acc
      else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
      else acc) []
    let bndP := bg.foldl (fun (glA, giA, gjA) gi =>
      let gm := sb.gamMeta.getD gi default
      let uHere := if role == 0 then gm.uX else gm.uY
      let inArc :=
        if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
        else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
      let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
      if gm.ck.num == 0 then (glA', giA, gjA)
      else
        let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
        let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * M0Q * gm.ck) :: gjA else gjA
        let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
        let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
        (glA', giA3, gjA1)) ([], [], [])
    let stepF (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) : ℚ × ℚ × ℚ :=
      let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
      if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
      else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
      else (acc.1, acc.2.1, acc.2.2 + d)
    let sumP (xs : List (Nat × Rat)) : ℚ :=
      xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1)
    (∀ x ∈ glL, x.1 < 3) ∧
    glL.foldl stepF (0, 0, 0) =
      (0, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai).1,
          (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai).2) ∧
    sumP bndP.1 = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai ∧
    sumP bndP.2.1 = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai).1 ∧
    sumP bndP.2.2 = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai).2 := by
  intro bkt bg role m2 glL bndP stepF sumP
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hP4 : mkRat 4 1 = (4 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hAiEq : (ai == g - 1) = (ai + 1 == g) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  let add3 (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  have hStepAdd : ∀ (xs : List (Nat × Nat × Rat)) (u : ℚ × ℚ × ℚ),
      xs.foldl stepF u = add3 u (xs.foldl stepF (0, 0, 0)) := by
    intro xs; induction xs with
    | nil => intro u; simp [add3]
    | cons x rest ih =>
      intro u; simp only [List.foldl_cons]
      rw [ih (stepF u x), ih (stepF (0, 0, 0) x)]; dsimp only [stepF, add3]; split_ifs <;> ext <;> ring
  have hSumCons : ∀ (gi : Nat) (cf : Rat) (xs : List (Nat × Rat)),
      sumP ((gi, cf) :: xs) = cf * mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat + sumP xs := by
    intro gi cf xs; dsimp only [sumP]; rw [hZero, foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp
  have hGlRec : ∀ (xs : List Nat) (acc0 : List (Nat × Nat × Rat)),
      (∀ gi ∈ xs, gi ∈ bg) →
      (∀ x ∈ acc0, x.1 < 3) →
      let out := xs.foldl (fun acc gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
        if uHere < g && ai == uHere then (2, gi, cw) :: acc
        else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
        else acc) acc0
      (∀ x ∈ out, x.1 < 3) ∧
      out.foldl stepF (0, 0, 0) = add3 (acc0.foldl stepF (0, 0, 0))
        (0,
         xs.foldl (fun a gi =>
           let gm := sb.gamMeta.getD gi default
           let uHere := if role == 0 then gm.uX else gm.uY
           let cw := (4 : ℚ) / (if role == 0 then gm.wa else gm.wd)
           let gq := mkRat gm.gInt cert.hd.den.toNat
           a + if !(uHere < g && ai == uHere) && (uHere == g && ai + 1 == g) then cw * gq else 0) 0,
         xs.foldl (fun a gi =>
           let gm := sb.gamMeta.getD gi default
           let uHere := if role == 0 then gm.uX else gm.uY
           let cw := (4 : ℚ) / (if role == 0 then gm.wa else gm.wd)
           let gq := mkRat gm.gInt cert.hd.den.toNat
           a + if uHere < g && ai == uHere then cw * gq else 0) 0) := by
    intro xs; induction xs with
    | nil => intro acc0 _ hA; exact ⟨hA, by simp [add3]⟩
    | cons gi rest ih =>
      intro acc0 hxs hA
      have hW := gamMeta_weights_ne_zero hDen hEqDen hEq8 hGam hbi (hxs gi List.mem_cons_self)
      have hWRole : (if role == 0 then (sb.gamMeta.getD gi default).wa else (sb.gamMeta.getD gi default).wd) ≠ 0 := by
        cases isY <;> dsimp [role] <;> [exact hW.1; exact hW.2.2.2]
      simp only [List.foldl_cons]
      have hAdd1 : ∀ (f : Nat → ℚ) (u : ℚ), rest.foldl (fun a j => a + f j) u = u + rest.foldl (fun a j => a + f j) 0 := by
        intro f u; rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp only [zero_add]
      set gm := sb.gamMeta.getD gi default
      set uHere := if role == 0 then gm.uX else gm.uY
      cases h1 : (decide (uHere < g) && (ai == uHere))
      · cases h2 : ((uHere == g) && (ai == g - 1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hR := ih acc0 (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA
          refine ⟨hR.1, ?_⟩
          rw [hR.2, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
          have h2' : ((uHere == g) && (ai + 1 == g)) = false := by simpa [hAiEq] using h2
          dsimp only [add3]
          simp only [h2', Bool.false_eq_true, Bool.and_false, ↓reduceIte]
          ext <;> ring
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hA' : ∀ x ∈ (1, gi, ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)) :: acc0, x.1 < 3 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hr
            · dsimp only; omega
            · exact hA x hr
          have hR := ih _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA'
          refine ⟨hR.1, ?_⟩
          rw [hR.2]; simp only [List.foldl_cons]
          rw [hStepAdd acc0 _, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
          dsimp only [stepF, add3]
          have h2' : ((uHere == g) && (ai + 1 == g)) = true := by simpa [hAiEq] using h2
          simp only [h2', Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            show (1 == 0) = false from rfl, beq_self_eq_true, ratDiv_eq_div_q _ _ hWRole, hP4]
          ext <;> ring
      · simp only [↓reduceIte]
        have hA' : ∀ x ∈ (2, gi, ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)) :: acc0, x.1 < 3 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · dsimp only; omega
          · exact hA x hr
        have hR := ih _ (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hA'
        refine ⟨hR.1, ?_⟩
        rw [hR.2]; simp only [List.foldl_cons]
        rw [hStepAdd acc0 _, hAdd1 _ (0 + _), hAdd1 _ (0 + _)]
        dsimp only [stepF, add3]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          ratDiv_eq_div_q _ _ hWRole, hP4]
        ext <;> ring
  have hBndRec : ∀ (xs : List Nat) (aL aI aJ : List (Nat × Rat)),
      let out := xs.foldl (fun (glA, giA, gjA) gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let inArc :=
          if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
          else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
        let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
        if gm.ck.num == 0 then (glA', giA, gjA)
        else
          let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
          let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * M0Q * gm.ck) :: gjA else gjA
          let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
            (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
          let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
            (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
          (glA', giA3, gjA1)) (aL, aI, aJ)
      sumP out.1 = sumP aL + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                     else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
        let gq := mkRat gm.gInt cert.hd.den.toNat
        a + if inArc then (-4 * M0Q ^ 2 * gm.Ak) * gq else 0) 0 ∧
      sumP out.2.1 = sumP aI + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let t := 4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat
        a + ((if uHere < g && ai == uHere then -t else 0) +
             (if bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0 then -t else 0) +
             (if bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0 then -t else 0))) 0 ∧
      sumP out.2.2 = sumP aJ + xs.foldl (fun a gi =>
        let gm := sb.gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let t := 4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat
        a + if !(uHere < g && ai == uHere) && (uHere == g && ai + 1 == g) then t else 0) 0 := by
    intro xs; induction xs with
    | nil => intro aL aI aJ; exact ⟨by simp, by simp, by simp⟩
    | cons gi rest ih =>
      intro aL aI aJ
      rw [List.foldl_cons]
      set gm := sb.gamMeta.getD gi default
      set uHere := if role == 0 then gm.uX else gm.uY
      set inArc := if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                   else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))
      have hHead :
          (match (aL, aI, aJ) with
          | (glA, giA, gjA) =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let inArc :=
              if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
              else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
            let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
            if gm.ck.num == 0 then (glA', giA, gjA)
            else
              let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA else giA
              let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: gjA else gjA
              let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
                (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
              let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
                (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
              (glA', giA3, gjA1)) =
          (let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL
           if gm.ck.num == 0 then (glA', aI, aJ)
           else
             let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: aI else aI
             let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: aJ else aJ
             let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
               (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
             let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
               (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
             (glA', giA3, gjA1)) := by
        dsimp only
        have hDec : decide (if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                            else (if gm.side == 0 then ai < uHere else ai ≥ uHere)) = inArc := by
          change decide _ = if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                            else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))
          cases (role == 0) <;> cases (gm.side == 0) <;> simp
        simp only [show sb.gamMeta.getD gi default = gm from rfl,
          show (if (role == 0) = true then gm.uX else gm.uY) = uHere from rfl, hDec]
      rw [hHead]
      have hAdd1 : ∀ (f : Nat → ℚ) (u : ℚ), rest.foldl (fun a j => a + f j) u = u + rest.foldl (fun a j => a + f j) 0 := by
        intro f u; rw [foldl_add_list_eq_sum, foldl_add_list_eq_sum]; simp only [zero_add]
      have hRec := ih
      have hR1 : (role == 1) = isY := by cases isY <;> rfl
      have hR0 : (role == 0) = !isY := by cases isY <;> rfl
      have hSub : ∀ (uHere : Nat), (uHere < g && ai == uHere) = true → (uHere == g && ai + 1 == g) = false := by
        intro u h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        simp [Nat.ne_of_lt h.1]
      have hLStep : sumP (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) =
          sumP aL + (if inArc then (-4 * M0Q ^ 2 * gm.Ak) * mkRat gm.gInt cert.hd.den.toNat else 0) := by
        cases hIA : inArc
        · simp
        · by_cases hN : gm.Ak.num == 0
          · have h0 : gm.Ak = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hN)
            simp only [h0, Rat.num_zero, beq_self_eq_true, bne, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
          · have hne : (gm.Ak.num != 0) = true := by
              simp only [bne, Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr hN
            simp only [hne, Bool.and_self, ↓reduceIte, hSumCons, hM4, m2]; ring
      have hr0 := ih (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) aI aJ
      by_cases hCk0 : (gm.ck.num == 0) = true
      · have h0 : gm.ck = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hCk0)
        rw [ite_eq_left hCk0]
        refine ⟨?_, ?_, ?_⟩
        · rw [hr0.1, hLStep]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hIAEq : (inArc = true) ↔
              (if (role == 0) = true then if (gm.side == 0) = true then ai ≥ uHere else ai < uHere
               else if (gm.side == 0) = true then ai < uHere else ai ≥ uHere) := by
            change (if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                    else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))) = true ↔ _
            cases (role == 0) <;> cases (gm.side == 0) <;> simp
          simp only [hIAEq]; ring
        · rw [hr0.2.1]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          rw [show (sb.gamMeta.getD gi default).ck = gm.ck from rfl, h0]; simp
        · rw [hr0.2.2]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          rw [show (sb.gamMeta.getD gi default).ck = gm.ck from rfl, h0]; simp
      · rw [ite_eq_right hCk0]
        set giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: aI else aI
        set gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * M0Q * gm.ck) :: aJ else aJ
        set giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA1 else giA1
        set giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
          (gi, (mkRat (-4) 1) * M0Q * gm.ck) :: giA2 else giA2
        have hr := ih (if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: aL else aL) giA3 gjA1
        refine ⟨?_, ?_, ?_⟩
        · rw [hr.1, hLStep]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hIAEq : (inArc = true) ↔
              (if (role == 0) = true then if (gm.side == 0) = true then ai ≥ uHere else ai < uHere
               else if (gm.side == 0) = true then ai < uHere else ai ≥ uHere) := by
            change (if role == 0 then (if gm.side == 0 then decide (ai ≥ uHere) else decide (ai < uHere))
                    else (if gm.side == 0 then decide (ai < uHere) else decide (ai ≥ uHere))) = true ↔ _
            cases (role == 0) <;> cases (gm.side == 0) <;> simp
          simp only [hIAEq]; ring
        · rw [hr.2.1]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          have hSumIte : ∀ (c : Bool) (cf : Rat) (l : List (Nat × Rat)),
              sumP (if c then (gi, cf) :: l else l) =
              sumP l + if c then cf * mkRat gm.gInt cert.hd.den.toNat else 0 := by
            intro c cf l; cases c
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            · simp only [↓reduceIte, hSumCons]
              rw [show sb.gamMeta.getD gi default = gm from rfl]; ring
          dsimp only [giA3, giA2, giA1]
          rw [hSumIte, hSumIte, hSumIte, hM4]
          have hR1' : (role == 1) = isY := hR1
          have hR0' : (role == 0) = !isY := hR0
          have hSwap : ∀ (c : Bool),
              (if c = true then (-4 : ℚ) * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat else 0) =
              (if c = true then -(4 * M0Q * gm.ck * mkRat gm.gInt cert.hd.den.toNat) else 0) := by
            intro c; cases c
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]; ring
          simp only [hSwap]
          have hG1 : ((bkt.gX == 0 && bkt.L0 == 0 && (role == 1) && ai == 0)) =
              (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) := by rw [hR1']
          have hG2 : ((bkt.gY == 0 && bkt.L1 == 0 && (role == 0) && ai == 0)) =
              (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) := by rw [hR0']
          rw [hG1, hG2]
          have hU : (if (role == 0) = true then (sb.gamMeta.getD gi default).uX
                     else (sb.gamMeta.getD gi default).uY) = uHere := rfl
          have hC : (sb.gamMeta.getD gi default).ck = gm.ck := rfl
          have hG : (sb.gamMeta.getD gi default).gInt = gm.gInt := rfl
          simp only [hU, hC, hG]
          by_cases c1 : (decide (uHere < g) && (ai == uHere)) = true <;>
          by_cases c2 : (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) = true <;>
          by_cases c3 : (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) = true <;>
          simp only [c1, c2, c3, ↓reduceIte] <;> ring
        · rw [hr.2.2]
          conv_rhs => rw [List.foldl_cons]
          rw [hAdd1 _ (0 + _)]
          dsimp only [gjA1]
          have hLhsGm : (if (role == 0) = true then (sb.gamMeta.getD gi default).uX
                         else (sb.gamMeta.getD gi default).uY) = uHere := rfl
          by_cases h1 : (decide (uHere < g) && (ai == uHere)) = true
          · have h2F := hSub uHere h1
            have h2F' : ((uHere == g) && (ai == g - 1)) = false := by simpa [hAiEq] using h2F
            rw [ite_eq_right (by rw [h2F']; simp only [Bool.false_eq_true, not_false_eq_true])]
            rw [ite_eq_right (by rw [hLhsGm, h1]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, not_false_eq_true])]
            simp only [zero_add, add_zero]
          · have h1F : (decide (uHere < g) && (ai == uHere)) = false := Bool.eq_false_iff.mpr h1
            by_cases h2 : ((uHere == g) && (ai == g - 1)) = true
            · have h2' : ((uHere == g) && (ai + 1 == g)) = true := by simpa [hAiEq] using h2
              rw [ite_eq_left h2, ite_eq_left (by rw [hLhsGm, h1F, h2']; rfl)]
              rw [hSumCons, show sb.gamMeta.getD gi default = gm from rfl, hP4]; ring
            · have h2F : ((uHere == g) && (ai == g - 1)) = false := Bool.eq_false_iff.mpr h2
              have h2' : ((uHere == g) && (ai + 1 == g)) = false := by simpa [hAiEq] using h2F
              rw [ite_eq_right (by rw [h2F]; simp only [Bool.false_eq_true, not_false_eq_true])]
              rw [ite_eq_right (by rw [hLhsGm, h1F, h2']; simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, not_false_eq_true])]
              simp only [zero_add, add_zero]
  have hGl := hGlRec bg [] (fun _ h => h) (fun _ h => by cases h)
  have hBnd := hBndRec bg [] [] []
  have hCong : ∀ (f : Nat → ℚ) (h : D2GamEntry → ℚ),
      (∀ gi ∈ bg, f gi = h (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)) →
      bg.foldl (fun a gi => a + f gi) 0 =
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g => a + h g) 0 := by
    intro f h hEq
    rw [foldl_add_list_eq_sum, List.map_congr_left hEq, ← foldl_add_list_eq_sum]
    exact foldl_bktGams_eq_activeGamEntries hGam hbi h
  have hRole0 : (role == 0) = !isY := by cases isY <;> rfl
  have hFold2 : ∀ (f1 f2 : D2GamEntry → ℚ) (xs : List D2GamEntry),
      xs.foldl (fun (a : ℚ × ℚ) g => (a.1 + f1 g, a.2 + f2 g)) (0, 0) =
      (xs.foldl (fun a g => a + f1 g) 0, xs.foldl (fun a g => a + f2 g) 0) := by
    intro f1 f2 xs
    have hA : ∀ (ys : List D2GamEntry) (u : ℚ × ℚ),
        ys.foldl (fun (a : ℚ × ℚ) g => (a.1 + f1 g, a.2 + f2 g)) u =
        (ys.foldl (fun a g => a + f1 g) u.1, ys.foldl (fun a g => a + f2 g) u.2) := by
      intro ys; induction ys with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
    exact hA xs (0, 0)
  have hSoPortSplit : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY g ai =
      ((DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let uH := if isY then gr.uY else gr.uX
          let w : ℚ := if isY then (gr.wd100 : ℚ) / 100 else (gr.wa100 : ℚ) / 100
          a + if !(uH < g && ai == uH) && (uH == g && ai + 1 == g) then (4 / w) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr else 0) 0,
       (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let uH := if isY then gr.uY else gr.uX
          let w : ℚ := if isY then (gr.wd100 : ℚ) / 100 else (gr.wa100 : ℚ) / 100
          a + if uH < g && ai == uH then (4 / w) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr else 0) 0) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ
    rw [← hFold2]
    congr 1; funext acc gr; dsimp only
    by_cases h1 : ((if isY then gr.uY else gr.uX) < g && (ai == if isY then gr.uY else gr.uX)) = true
    · simp [h1]
    · by_cases h2 : ((if isY then gr.uY else gr.uX) == g && (ai + 1 == g)) = true <;> simp [h1, h2]
  have hRadSplit : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY g ai =
      ((DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let t := 4 * M0Q * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc gr).2.2 * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr
          let uH := if isY then gr.uY else gr.uX
          a + ((if uH < g && ai == uH then -t else 0) +
               (if bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0 then -t else 0) +
               (if bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0 then -t else 0))) 0,
       (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a gr =>
          let t := 4 * M0Q * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc gr).2.2 * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc gr
          let uH := if isY then gr.uY else gr.uX
          a + if !(uH < g && ai == uH) && (uH == g && ai + 1 == g) then t else 0) 0) := by
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ
    rw [← hFold2]
    congr 1; funext acc gr; dsimp only
    by_cases h1 : ((if isY then gr.uY else gr.uX) < g && (ai == if isY then gr.uY else gr.uX)) = true <;>
    by_cases h2 : ((if isY then gr.uY else gr.uX) == g && (ai + 1 == g)) = true <;>
    by_cases h3 : (bkt.gX == 0 && bkt.L0 == 0 && isY && ai == 0) = true <;>
    by_cases h4 : (bkt.gY == 0 && bkt.L1 == 0 && !isY && ai == 0) = true <;>
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] <;> exact Prod.ext (by ring) (by ring)
  refine ⟨hGl.1, ?_, ?_, ?_, ?_⟩
  · rw [hGl.2, hSoPortSplit]; dsimp only [add3]; simp only [List.foldl_nil, zero_add]
    congr 1; congr 1
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.1, hm.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
        cases isY <;> simp [role]
    · exact hCong _ _ fun gi hgi => by
        have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
        rw [hm.1, hm.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
        cases isY <;> simp [role]
  · rw [hBnd.1]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ
    have hFI : ∀ (p : D2GamEntry → Bool) (f : D2GamEntry → ℚ) (xs : List D2GamEntry),
        xs.foldl (fun a g => if p g then a + f g else a) 0 =
        xs.foldl (fun a g => a + if p g then f g else 0) 0 := by
      intro p f xs
      have hG : ∀ (ys : List D2GamEntry) (u : ℚ),
          ys.foldl (fun a g => if p g then a + f g else a) u =
          ys.foldl (fun a g => a + if p g then f g else 0) u := by
        intro ys; induction ys with | nil => intro _; rfl | cons y _ ih => intro _; simp only [List.foldl_cons]; cases p y <;> simp [ih]
      exact hG xs 0
    rw [hFI]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hAk : (sb.gamMeta.getD gi default).Ak = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).1 := congrArg Prod.fst hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hm.2.2.1, hAk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role, ge_iff_le]
  · rw [hBnd.2.1, hRadSplit]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hCk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role]
  · rw [hBnd.2.2, hRadSplit]; simp only [sumP, List.foldl_nil, hZero, zero_add]
    exact hCong _ _ fun gi hgi => by
      have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
      have hCk : (sb.gamMeta.getD gi default).ck = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.2 :=
        congrArg (fun t => t.2.2) hm.2.2.2.2.2.1
      rw [hm.1, hm.2.1, hCk, hm.2.2.2.2.2.2.2.2.2.2]
      cases isY <;> simp [role]

lemma gam_b0Sum_eq {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    {bi : Nat} (hbi : bi < cert.activeBkts.size) :
    (sb.bktGams.getD bi []).foldl (fun a gi =>
      let gm := sb.gamMeta.getD gi default
      a + (mkRat (-4) 1) * (M0Q * M0Q) * gm.B0k * mkRat gm.gInt cert.hd.den.toNat) (mkRat 0 1) =
    (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.activeGamEntries gc bi).foldl (fun a g =>
      a + (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g).2.1) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g) 0 := by
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hM4 : mkRat (-4) 1 = (-4 : ℚ) := by simp [Rat.mkRat_eq_div]
  rw [hZero, foldl_add_list_eq_sum]
  rw [List.map_congr_left (fun gi hgi => show
      (mkRat (-4) 1) * (M0Q * M0Q) * (sb.gamMeta.getD gi default).B0k *
        mkRat (sb.gamMeta.getD gi default).gInt cert.hd.den.toNat =
      (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩)).2.1) *
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc (cert.gamEntries.getD gi ⟨0,0,0,0,0,0,0,0,0,0⟩) by
    have hm := gamMeta_matches_entry hDen hEqDen hEq8 hGam hbi hgi
    have hB0 : (sb.gamMeta.getD gi default).B0k = (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc _).2.1 :=
      congrArg (fun t => t.2.1) hm.2.2.2.2.2.1
    rw [hM4, hB0, hm.2.2.2.2.2.2.2.2.2.2]; ring)]
  rw [← foldl_add_list_eq_sum]
  exact foldl_bktGams_eq_activeGamEntries (sb := sb) hGam hbi
    (fun g => (-4 * M0Q ^ 2 * (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamEq8CoeffsQ gc g).2.1) * DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFracQ gc g)

/-! #### Exact Atom-Matching Predicates at `stFin` & Atomic Builder Soundness (`SOO`, `C2`, `C4`, `C6`) -/

def FaceIdxMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (fi : Nat) (sf : D2SymFace) : Prop :=
  fi < stFin.fList.size ∧
  FaceSpecPermEquiv
    (evalFaceSpec302 maps rtb gamMeta den.toNat (stFin.fList.getD fi default))
    (sf.toFaceSpec den (dualTableOf302 maps rtb stFin hIlam))

def BndIdxMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (bi' : Nat) (sb : D2SymBnd) : Prop :=
  bi' < stFin.bList.size ∧
  (stFin.bList.getD bi' default).isCut = sb.isCut ∧
  let res := evalBndSpecAndConstM302 maps rtb gamMeta 218039432 1000000000 den.toNat M0Q (stFin.bList.getD bi' default)
  BndSpecWeightsEq res.1 (sb.toBndSpec den (dualTableOf302 maps rtb stFin hIlam)) ∧
  res.2 = (sb.f1jShift - sb.f1iShift) * M0Q

def CutOptMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (co : D2CutOption) (sc : D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) : Prop :=
  FaceIdxMatches stFin maps rtb gamMeta den hIlam co.ordFaceIdx sc.1 ∧
  BndIdxMatches stFin maps rtb gamMeta den hIlam co.ordBndIdx sc.2.1 ∧
  FaceIdxMatches stFin maps rtb gamMeta den hIlam co.cutFaceIdx sc.2.2.1 ∧
  BndIdxMatches stFin maps rtb gamMeta den hIlam co.cutBndIdx sc.2.2.2

def FanMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (fs bs : List Nat) (cs : List D2CutOption) (sp : D2SymFanSpec) : Prop :=
  List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) fs sp.faces ∧
  List.Forall₂ (BndIdxMatches stFin maps rtb gamMeta den hIlam) bs sp.bnds ∧
  List.Forall₂ (CutOptMatches stFin maps rtb gamMeta den hIlam) cs sp.cutOpts

def TransMatches (stFin : D2BuilderState) (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (den : Int) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (tr : D2RawTrans) (sp : D2SymStepSpec) : Prop :=
  tr.bk = sp.blockKind ∧
  List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) tr.fs.toList sp.faces ∧
  List.Forall₂ (BndIdxMatches stFin maps rtb gamMeta den hIlam) tr.bs.toList sp.bnds ∧
  List.Forall₂ (CutOptMatches stFin maps rtb gamMeta den hIlam) tr.cs.toList sp.cutOpts ∧
  tr.ies.foldl (fun a ei => a + rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) 0 +
    tr.svsP.foldl (fun a sv => a - 2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0) 0 =
    sp.piAngleNum (dualTableOf302 maps rtb stFin hIlam)

lemma regFace_matches_symFace
    {st stFin : D2BuilderState} (hSt : D2BuilderStateFullWF st) (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (gamMeta : Array GamMeta302)
    {den : Int} (hDen : 0 < den) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (ft : Nat) (cn0 cn1 cn2 : Corner302) (gl0 : List (Nat × Nat × Rat))
    (hExt : D2BuilderStateExt (st.regFace ft cn0 cn1 cn2 gl0).2 stFin)
    (sf : D2SymFace)
    (hv0 : cn0.v = vertToV302 sf.c0.vert) (hek0 : cn0.ek = sf.c0.ek.map edgeToE302) (hsgn0 : cn0.sgn = sf.c0.ekSgn)
    (hie0 : match sf.c0.ie, cn0.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies0 : cn0.ies = sf.c0.ieSgn)
    (hv1 : cn1.v = vertToV302 sf.c1.vert) (hek1 : cn1.ek = sf.c1.ek.map edgeToE302) (hsgn1 : cn1.sgn = sf.c1.ekSgn)
    (hie1 : match sf.c1.ie, cn1.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies1 : cn1.ies = sf.c1.ieSgn)
    (hv2 : cn2.v = vertToV302 sf.c2.vert) (hek2 : cn2.ek = sf.c2.ek.map edgeToE302) (hsgn2 : cn2.sgn = sf.c2.ekSgn)
    (hie2 : match sf.c2.ie, cn2.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False)
    (hies2 : cn2.ies = sf.c2.ieSgn)
    (hGlLt : ∀ x ∈ gl0, x.1 < 3)
    (hGl0 : gl0.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
      (sf.c0.gamLx, sf.c1.gamLx, sf.c2.gamLx)) :
    FaceIdxMatches stFin maps rtb gamMeta den hIlam (st.regFace ft cn0 cn1 cn2 gl0).1 sf := by
  have hR := regFace_fullWF_and_eval hSt ft cn0 cn1 cn2 gl0
  have hMk : ∀ (c : D2SymCorner) (cn : Corner302),
      cn.v = vertToV302 c.vert → cn.ek = c.ek.map edgeToE302 → cn.sgn = c.ekSgn →
      (match c.ie, cn.ie with | none, none => True | some lbl, some ei => ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl | _, _ => False) →
      cn.ies = c.ieSgn →
      evalCorner302 maps rtb den.toNat cn =
        ((c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).1,
         (c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.1 - c.gamLx,
         (c.evalCoeffs den (dualTableOf302 maps rtb stFin hIlam)).2.2) := by
    intro c cn h1 h2 h3 h4 h5
    have hE := evalCorner302_eq_symCorner maps rtb stFin hFin hDen hIlam c cn h1 h2 h3 h4 h5
    rcases hEC : evalCorner302 maps rtb den.toNat cn with ⟨p, lx, le⟩
    rw [hEC] at hE; dsimp only at hE
    exact Prod.ext hE.1 (Prod.ext (by linarith [hE.2.1]) hE.2.2)
  exact ⟨lt_of_lt_of_le hR.2.2.1 hExt.f_le,
    evalFaceSpec302_regFace_permEquiv hSt maps rtb stFin ft cn0 cn1 cn2 gl0 hExt gamMeta hDen hIlam sf
      (hMk sf.c0 cn0 hv0 hek0 hsgn0 hie0 hies0)
      (hMk sf.c1 cn1 hv1 hek1 hsgn1 hie1 hies1)
      (hMk sf.c2 cn2 hv2 hek2 hsgn2 hie2 hies2) hGlLt hGl0⟩

lemma regBnd_matches_symBnd
    {st stFin : D2BuilderState} (hSt : D2BuilderStateFullWF st)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (gamMeta : Array GamMeta302)
    {den : Int} (hDen : 0 < den) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool)
    (hExt : D2BuilderStateExt (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2 stFin)
    (sb : D2SymBnd)
    (hou : ou = outerToV302 sb.ou) (hov : ov = outerToV302 sb.ov)
    (hek : ekOO = edgeToE302 sb.ek) (hcut : isCut = sb.isCut)
    (hGL : gL.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.lShift)
    (hGi : gf1i.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1iShift)
    (hGj : gf1j.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = sb.f1jShift) :
    BndIdxMatches stFin maps rtb gamMeta den hIlam (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 sb := by
  have hR := regBnd_exact_key hSt ou ov ekOO gL gf1i gf1j isCut
  have hKey : stFin.bList.getD (st.regBnd ou ov ekOO gL gf1i gf1j isCut).1 default =
      ⟨outerToV302 sb.ou, outerToV302 sb.ov, edgeToE302 sb.ek,
       sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, sb.isCut⟩ := by
    rw [hExt.b_eq _ hR.2.2.1, hR.2.2.2, hou, hov, hek, hcut]
  refine ⟨lt_of_lt_of_le hR.2.2.1 hExt.b_le, by rw [hKey], ?_⟩
  rw [hKey]
  exact evalBndSpecAndConstM302_regBnd_eq maps rtb stFin gamMeta hDen hIlam sb gL gf1i gf1j hGL hGi hGj

lemma regFace_wf {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    D2BuilderStateWF (s.regFace ft c0 c1 c2 gl0).2 :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).1

lemma regFace_ext {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    D2BuilderStateExt s (s.regFace ft c0 c1 c2 gl0).2 :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).2.1

lemma regBnd_wf {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    D2BuilderStateWF (s.regBnd ou ov ek gL gf1i gf1j isCut).2 :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).1

lemma regBnd_ext {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    D2BuilderStateExt s (s.regBnd ou ov ek gL gf1i gf1j isCut).2 :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).2.1

lemma regFace_e1Flag_eq {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ft : Nat} {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} :
    (s.regFace ft c0 c1 c2 gl0).2.e1Flag = s.e1Flag :=
  (D2BuilderState.regFace_spec hWF ft c0 c1 c2 gl0).2.1.e1Flag_eq

lemma regBnd_e1Flag_eq {s : D2BuilderState} (hWF : D2BuilderStateWF s)
    {ou ov : V302} {ek : E302} {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} :
    (s.regBnd ou ov ek gL gf1i gf1j isCut).2.e1Flag = s.e1Flag :=
  (D2BuilderState.regBnd_spec hWF ou ov ek gL gf1i gf1j isCut).2.1.e1Flag_eq

lemma ite_e1_false {α : Type _} {b : Bool} {x y : α} (hb : b = false) :
    (if !b then x else y) = x := by rw [hb]; rfl

lemma ite_e1_true {α : Type _} {b : Bool} {x y : α} (hb : b = true) :
    (if !b then x else y) = y := by rw [hb]; rfl

lemma buildSooCost302Step_eq_false
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fAcc bAcc : List Nat) (cAcc : List D2CutOption) (s : D2BuilderState) (ai : Nat)
    (hWF : D2BuilderStateWF s) (hE1 : s.e1Flag = false) :
    let oa := oSeq.getD ai default
    let ob := oSeq.getD (ai + 1) default
    let ekOO : E302 := ⟨0, 0, oa, ob⟩
    let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
    let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
    let glL : List (Nat × Nat × Rat) := match endRole with
      | none => []
      | some role => bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if uHere < g && ai == uHere then (2, gi, cw) :: acc
          else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc else acc) []
    let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole with
      | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
      | some role => bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                       else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
          let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], [])
    let r1 := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r2 := r1.2.regBnd oa ob ekOO pBnd.1 pBnd.2.1 pBnd.2.2 false
    buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i (fAcc, bAcc, cAcc, s) ai =
      (fAcc ++ [r1.1], bAcc ++ [r2.1], cAcc, r2.2) := by
  unfold buildSooCost302Step; dsimp only
  refine ite_e1_false ?_
  rw [regBnd_e1Flag_eq (regFace_wf hWF), regFace_e1Flag_eq hWF, hE1]

lemma buildSooCost302Step_eq_true
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (fAcc bAcc : List Nat) (cAcc : List D2CutOption) (s : D2BuilderState) (ai : Nat)
    (hWF : D2BuilderStateWF s) (hE1 : s.e1Flag = true) :
    let oa := oSeq.getD ai default
    let ob := oSeq.getD (ai + 1) default
    let ekOO : E302 := ⟨0, 0, oa, ob⟩
    let ekCut : E302 := ⟨1, 0, oa, ob⟩
    let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
    let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
    let glL : List (Nat × Nat × Rat) := match endRole with
      | none => []
      | some role => bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if uHere < g && ai == uHere then (2, gi, cw) :: acc
          else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc else acc) []
    let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole with
      | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
      | some role => bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                       else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
          let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4) 1 * mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], [])
    let r1 := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r2 := r1.2.regBnd oa ob ekOO pBnd.1 pBnd.2.1 pBnd.2.2 false
    let r3 := r2.2.regFace 2 ⟨sv, some ekCut, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let r4 := r3.2.regBnd oa ob ekCut pBnd.1 pBnd.2.1 pBnd.2.2 true
    buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i (fAcc, bAcc, cAcc, s) ai =
      (fAcc ++ [r1.1], bAcc ++ [r2.1], cAcc ++ [⟨r1.1, r2.1, r3.1, r4.1⟩], r4.2) := by
  unfold buildSooCost302Step; dsimp only
  refine ite_e1_true ?_
  rw [regBnd_e1Flag_eq (regFace_wf hWF), regFace_e1Flag_eq hWF, hE1]

lemma cutOptMatches_mk
    {stFin : D2BuilderState} {maps : RoleIdxMaps302} {rtb : ResolvedTid302}
    {gamMeta : Array GamMeta302} {den : Int} {hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0}
    {fi bi' fiC biC : Nat} {f fC : D2SymFace} {b bC : D2SymBnd}
    (hf : FaceIdxMatches stFin maps rtb gamMeta den hIlam fi f)
    (hb : BndIdxMatches stFin maps rtb gamMeta den hIlam bi' b)
    (hfC : FaceIdxMatches stFin maps rtb gamMeta den hIlam fiC fC)
    (hbC : BndIdxMatches stFin maps rtb gamMeta den hIlam biC bC) :
    CutOptMatches stFin maps rtb gamMeta den hIlam ⟨fi, bi', fiC, biC⟩ (f, b, fC, bC) :=
  ⟨hf, hb, hfC, hbC⟩

lemma forall₂_append_of {α β : Type _} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

lemma buildSooCost302_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sig : D2SiteSig) (hPt : sig.isTip = false → sig.pt = 0) (oL oR : D2OuterLabel) (gbp gbn : Nat)
    (gLC firstRad : List (Nat × Rat)) (gLcQ : ℚ)
    (endRole : Option Bool) (firstRadB : Bool)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = gLcQ)
    (hRad : firstRad.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hExt : D2BuilderStateExt
      (buildSooCost302 st0 sb.gamMeta (sb.bktGams.getD bi []) (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
        (sigToSig302 sig) (outerToV302 oL) (outerToV302 oR) gbp gbn
        (d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
        gLC (endRole.map fun isY => if isY then 1 else 0) firstRad).2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let xyOn := d2XyOn cert.hd.flags bkt
    let res := buildSooCost302 st0 sb.gamMeta (sb.bktGams.getD bi []) bkt
      (sigToSig302 sig) (outerToV302 oL) (outerToV302 oR) gbp gbn xyOn
      gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
    res.1 = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn sig) ∧
    FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam res.2.1 res.2.2.1 res.2.2.2.1
      (buildD2SooFan gc bi bkt sig oL oR gbp gbn gLcQ endRole firstRadB) := by
  intro bkt xyOn res
  have hSv : svOf302 st0.secTag xyOn (sigToSig302 sig) = vertToV302 (svOf (hasSecTag cert.hd.flags) xyOn sig) := by
    rw [hSec]; exact svOf302_eq_vertToV302 _ xyOn sig hPt
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  dsimp only [res]; unfold buildSooCost302 buildD2SooFan
  unfold buildSooCost302 at hExt
  rw [hFlags, hE1]; dsimp only
  by_cases hg0 : sig.g = 0
  · rw [hSv]; simp [hg0, sigToSig302, FanMatches]
  · have hgPos : 0 < sig.g := Nat.pos_of_ne_zero hg0
    have hgB : (sig.g == 0) = false := beq_false_of_ne hg0
    have hgB' : ((sigToSig302 sig).g == 0) = false := hgB
    simp only [hgB', Bool.false_eq_true, ↓reduceIte] at hExt ⊢
    rw [hSv] at hExt ⊢
    unfold sigToSig302 at hExt ⊢; dsimp only at hExt ⊢
    refine ⟨rfl, ?_⟩
    let sv := svOf (hasSecTag cert.hd.flags) xyOn sig
    let oSeq := (outerToV302 oL :: (List.range (sig.g - 1)).map
      (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)) ++ [outerToV302 oR]
    have hOSeqAt : ∀ k ≤ sig.g,
        oSeq.getD k default = outerToV302
          (if k == 0 then oL else if k == sig.g then oR
           else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (k - 1) sig.isTip gbp gbn sig.sjt sig.pt) := by
      intro k hk
      dsimp only [oSeq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkg : k = sig.g
        · subst hkg
          have hLen1 : (outerToV302 oL :: (List.range (sig.g - 1)).map
              (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)).length = sig.g := by
            simp; omega
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, hLen1, List.length_singleton]; omega), List.getElem_append_right (by omega)]
          simp [hLen1, hg0]
        · have hkLt : k - 1 < sig.g - 1 := by omega
          have hLen1 : k < (outerToV302 oL :: (List.range (sig.g - 1)).map
              (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p (if sig.isTip then 1 else 0) gbp gbn sig.sjt sig.pt)).length := by
            simp; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hLen1]
          cases k with
          | zero => exact absurd rfl hk0
          | succ m =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
              Nat.add_sub_cancel, beq_false_of_ne hk0, beq_false_of_ne hkg, Bool.false_eq_true, ↓reduceIte]
            rw [hSec, hK3]
            exact o3Label302_eq_outerToV302 _ _ sig.g m sig.isTip gbp gbn sig.sjt sig.pt
    let mkSym (ai : Nat) : D2SymFace × D2SymBnd × Option (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) :=
      let oa := if ai == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (ai - 1) sig.isTip gbp gbn sig.sjt sig.pt
      let ob := if ai + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g ai sig.isTip gbp gbn sig.sjt sig.pt
      let eka := soKey sv oa (if ai == 0 then .soL else .soIn) sig.g
      let ekb := soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g
      let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
      let ordF : D2SymFace := ⟨⟨sv, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩
      let (gLb, gf1i, gf1j) := match endRole with
        | none => (gLcQ, if ai == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
        | some isY => let (ri, rj) := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai; (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai, ri, rj)
      let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, gLb, gf1i, gf1j, false⟩
      let optCut := if cert.hd.e1f != 0 then
        some (ordF, ordB,
          ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩,
          ⟨oa, ob, .ooCut oa ob, gLb, gf1i, gf1j, true⟩) else none
      (ordF, ordB, optCut)
    have hStep : ∀ (ai : Nat) (hai : ai < sig.g)
        (fA bA : List Nat) (cA : List D2CutOption) (s : D2BuilderState)
        (sfA : List D2SymFace) (sbA : List D2SymBnd) (scA : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)),
        D2BuilderStateFullWF s → D2BuilderStateExt st0 s →
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam fA bA cA ⟨sfA, sbA, scA⟩ →
        D2BuilderStateExt
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 stFin →
        D2BuilderStateFullWF
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 ∧
        D2BuilderStateExt st0
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.2 ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).1
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.1
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad (fA, bA, cA, s) ai).2.2.1
          ⟨sfA ++ [(mkSym ai).1], sbA ++ [(mkSym ai).2.1],
           scA ++ match (mkSym ai).2.2 with | none => [] | some x => [x]⟩ := by
      intro ai hai fA bA cA s sfA sbA scA hSF hExt0 hFM hExtR
      set oa := if ai == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (ai - 1) sig.isTip gbp gbn sig.sjt sig.pt
      set ob := if ai + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g ai sig.isTip gbp gbn sig.sjt sig.pt
      have hoa : oSeq.getD ai default = outerToV302 oa := by
        rw [hOSeqAt ai (by omega)]
        simp only [show (ai == sig.g) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte]; rfl
      have hob : oSeq.getD (ai + 1) default = outerToV302 ob := by
        rw [hOSeqAt (ai + 1) (by omega)]
        simp only [show (ai + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rfl
      have heka : soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g =
          edgeToE302 (soKey sv oa (if ai == 0 then .soL else .soIn) sig.g) := by
        rw [hoa]; by_cases h0 : ai = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv oa .soL sig.g
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv oa .soIn sig.g
      have hekb : soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g =
          edgeToE302 (soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g) := by
        rw [hob, show (ai == sig.g - 1) = (ai + 1 == sig.g) by apply Bool.eq_iff_iff.mpr; simp; omega]
        cases (ai + 1 == sig.g)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact soKey302_eq_edgeToE302 sv ob .soIn sig.g
        · simp only [↓reduceIte]; exact soKey302_eq_edgeToE302 sv ob .soR sig.g
      have hGlSpec :
          let glList := match endRole.map fun isY => if isY then 1 else 0 with
            | none => []
            | some role => (sb.bktGams.getD bi []).foldl (fun acc gi =>
                let gm := sb.gamMeta.getD gi default
                let uHere := if role == 0 then gm.uX else gm.uY
                let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
                if uHere < sig.g && ai == uHere then (2, gi, cw) :: acc
                else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc else acc) []
          let qPair : ℚ × ℚ := match endRole with
            | none => (0, 0)
            | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
          (∀ x ∈ glList, x.1 < 3) ∧
          glList.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
              let d := x.2.2 * mkRat (sb.gamMeta.getD x.2.1 default).gInt cert.hd.den.toNat
              if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
              else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
              else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
          (0, qPair.1, qPair.2) := by
        cases endRole with
        | none => exact ⟨fun _ h => (by cases h), rfl⟩
        | some isY =>
          have hp := gam_port_soo_shifts_eq (sb := sb) hDen hEqDen hEq8 hGam hbi isY sig.g ai hgPos
          exact ⟨hp.1, hp.2.1⟩
      have hBndSpec :
          let p : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) := match endRole.map fun isY => if isY then 1 else 0 with
            | none => (gLC, if ai == 0 then firstRad else [], [])
            | some role => (sb.bktGams.getD bi []).foldl (fun (glA, giA, gjA) gi =>
                let gm := sb.gamMeta.getD gi default
                let uHere := if role == 0 then gm.uX else gm.uY
                let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                             else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
                let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
                if gm.ck.num == 0 then (glA', giA, gjA)
                else
                  let giA1 := if uHere < sig.g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
                  let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
                  let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
                  let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
                  (glA', giA3, gjA1)) ([], [], [])
          let q : ℚ × ℚ × ℚ := match endRole with
            | none => (gLcQ, if ai == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
            | some isY =>
              (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY ai,
               (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai).1,
               (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g ai).2)
          p.1.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.1 ∧
          p.2.1.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.2.1 ∧
          p.2.2.foldl (fun a (x : Nat × Rat) => a + x.2 * mkRat (sb.gamMeta.getD x.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q.2.2 := by
        cases endRole with
        | none =>
          refine ⟨hGLC, ?_, hZero⟩
          by_cases ha0 : (ai == 0) = true
          · simp only [ha0, Bool.true_and, ↓reduceIte]; exact hRad
          · simp [ha0, hZero]
        | some isY =>
          have hp := gam_port_soo_shifts_eq (sb := sb) hDen hEqDen hEq8 hGam hbi isY sig.g ai hgPos
          simpa only [hMF] using ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      let glL : List (Nat × Nat × Rat) := match endRole.map fun isY => if isY then 1 else 0 with
        | none => []
        | some role => (sb.bktGams.getD bi []).foldl (fun acc gi =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
            if uHere < sig.g && ai == uHere then (2, gi, cw) :: acc
            else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc else acc) []
      have hR1 := regFace_fullWF_and_eval hSF 2
        ⟨vertToV302 sv, some ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
        ⟨oSeq.getD ai default, some (soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g), -1, none, 0⟩
        ⟨oSeq.getD (ai + 1) default, some (soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g), 1, none, 0⟩
        glL
      let pBnd : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) :=
        match endRole.map fun isY => if isY then 1 else 0 with
        | none => (gLC, if ai == 0 then firstRad else [], [])
        | some role => (sb.bktGams.getD bi []).foldl (fun (glA, giA, gjA) gi =>
            let gm := sb.gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let inArc := if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
                         else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
            let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
            if gm.ck.num == 0 then (glA', giA, gjA)
            else
              let giA1 := if uHere < sig.g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
              let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4) 1 * st0.mFrac * gm.ck) :: gjA else gjA
              let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
              let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
              (glA', giA3, gjA1)) ([], [], [])
      have hR2 := regBnd_exact_key hR1.1 (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
        ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
      let cn0 : Corner302 := ⟨vertToV302 sv, some ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
      let cn1 : Corner302 := ⟨oSeq.getD ai default, some (soKey302 (if ai == sig.g - 1 then 1 else 2) (vertToV302 sv) (oSeq.getD (ai + 1) default) sig.g), -1, none, 0⟩
      let cn2 : Corner302 := ⟨oSeq.getD (ai + 1) default, some (soKey302 (if ai == 0 then 0 else 2) (vertToV302 sv) (oSeq.getD ai default) sig.g), 1, none, 0⟩
      let cn0C : Corner302 := ⟨vertToV302 sv, some ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩, 1, none, 0⟩
      cases hE1C : (cert.hd.e1f != 0) with
      | false =>
        have hEqS := buildSooCost302Step_eq_false sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
          st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
          fA bA cA s ai hSF.wf (hExt0.e1Flag_eq.trans (hE1S.trans hE1C))
        rw [hEqS] at hExtR ⊢
        dsimp only at hExtR ⊢
        have hR2Ext : D2BuilderStateExt (s.regFace 2 cn0 cn1 cn2 glL).2 stFin :=
          d2BuilderStateExt_trans hR2.2.1 hExtR
        have hF1 : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (s.regFace 2 cn0 cn1 cn2 glL).1 (mkSym ai).1 :=
          regFace_matches_symFace hSF hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0 cn1 cn2 glL
            hR2Ext (mkSym ai).1
            rfl (by dsimp only [cn0, mkSym]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1, mkSym]; rw [hoa]; rfl) (by dsimp only [cn1, mkSym]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2, mkSym]; rw [hob]; rfl) (by dsimp only [cn2, mkSym]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hB1 : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).1 (mkSym ai).2.1 :=
          regBnd_matches_symBnd hR1.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
            hExtR (mkSym ai).2.1 hoa hob (by dsimp only [mkSym]; rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        refine ⟨hR2.1, d2BuilderStateExt_trans (d2BuilderStateExt_trans hExt0 hR1.2.1) hR2.2.1,
          forall₂_append_of hFM.1 (List.Forall₂.cons hF1 List.Forall₂.nil),
          forall₂_append_of hFM.2.1 (List.Forall₂.cons hB1 List.Forall₂.nil), ?_⟩
        simpa [mkSym, hE1C] using hFM.2.2
      | true =>
        have hEqS := buildSooCost302Step_eq_true sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
          st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
          fA bA cA s ai hSF.wf (hExt0.e1Flag_eq.trans (hE1S.trans hE1C))
        rw [hEqS] at hExtR ⊢
        dsimp only at hExtR ⊢
        have hR3 := regFace_fullWF_and_eval hR2.1 2 cn0C cn1 cn2 glL
        have hR4 := regBnd_exact_key hR3.1 (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
          ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true
        have hE2Fin := d2BuilderStateExt_trans (d2BuilderStateExt_trans hR3.2.1 hR4.2.1) hExtR
        have hF1 : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (s.regFace 2 cn0 cn1 cn2 glL).1 (mkSym ai).1 :=
          regFace_matches_symFace hSF hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0 cn1 cn2 glL
            (d2BuilderStateExt_trans hR2.2.1 hE2Fin) (mkSym ai).1
            rfl (by dsimp only [cn0, mkSym]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1, mkSym]; rw [hoa]; rfl) (by dsimp only [cn1, mkSym]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2, mkSym]; rw [hob]; rfl) (by dsimp only [cn2, mkSym]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hB1 : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).1 (mkSym ai).2.1 :=
          regBnd_matches_symBnd hR1.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false
            hE2Fin (mkSym ai).2.1 hoa hob (by dsimp only [mkSym]; rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        let glQ : ℚ × ℚ := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g ai
        let fcSym : D2SymFace :=
          ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩,
           ⟨.outer oa, some (soKey sv ob (if ai + 1 == sig.g then .soR else .soIn) sig.g), -1, none, 0, glQ.1⟩,
           ⟨.outer ob, some (soKey sv oa (if ai == 0 then .soL else .soIn) sig.g), 1, none, 0, glQ.2⟩⟩
        let bcSym : D2SymBnd :=
          ⟨oa, ob, .ooCut oa ob, (mkSym ai).2.1.lShift, (mkSym ai).2.1.f1iShift, (mkSym ai).2.1.f1jShift, true⟩
        have hFC : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            (((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).2.regFace 2 cn0C cn1 cn2 glL).1
            fcSym :=
          regFace_matches_symFace hR2.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 2 cn0C cn1 cn2 glL
            (d2BuilderStateExt_trans hR4.2.1 hExtR) fcSym
            rfl (by dsimp only [cn0C]; rw [hoa, hob]; rfl) rfl trivial rfl
            (by dsimp only [cn1]; rw [hoa]; rfl) (by dsimp only [cn1]; exact congrArg some hekb) rfl trivial rfl
            (by dsimp only [cn2]; rw [hob]; rfl) (by dsimp only [cn2]; exact congrArg some heka) rfl trivial rfl hGlSpec.1 hGlSpec.2
        have hBC : BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
            ((((s.regFace 2 cn0 cn1 cn2 glL).2.regBnd (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨0, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 false).2.regFace 2 cn0C cn1 cn2 glL).2.regBnd
              (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
              ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true).1
            bcSym :=
          regBnd_matches_symBnd hR3.1 maps rtb sb.gamMeta sb.hd_den_pos hIlam
            (oSeq.getD ai default) (oSeq.getD (ai + 1) default)
            ⟨1, 0, oSeq.getD ai default, oSeq.getD (ai + 1) default⟩ pBnd.1 pBnd.2.1 pBnd.2.2 true
            hExtR bcSym hoa hob (by rw [hoa, hob]; rfl) rfl
            hBndSpec.1 hBndSpec.2.1 hBndSpec.2.2
        refine ⟨hR4.1, d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans hExt0 hR1.2.1) hR2.2.1) hR3.2.1) hR4.2.1,
          forall₂_append_of hFM.1 (List.Forall₂.cons hF1 List.Forall₂.nil),
          forall₂_append_of hFM.2.1 (List.Forall₂.cons hB1 List.Forall₂.nil), ?_⟩
        rw [show (match (mkSym ai).2.2 with | none => [] | some x => [x]) =
            [((mkSym ai).1, (mkSym ai).2.1, fcSym, bcSym)] by
          dsimp only [mkSym, fcSym, bcSym, glQ]; rw [ite_eq_left hE1C]]
        exact forall₂_append_of hFM.2.2 (List.Forall₂.cons (cutOptMatches_mk hF1 hB1 hFC hBC) List.Forall₂.nil)
    have hLoop : ∀ (k : Nat) (hk : k ≤ sig.g),
        D2BuilderStateExt ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 stFin →
        D2BuilderStateFullWF ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 ∧
        D2BuilderStateExt st0 ((List.range k).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)).2.2.2 ∧
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).1
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).2.1
          ((List.range k).foldl
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
            ([], [], [], st0)).2.2.1
          ⟨((List.range k).map mkSym).map (·.1), ((List.range k).map mkSym).map (·.2.1),
           ((List.range k).map mkSym).filterMap (·.2.2)⟩ := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨hSt0, d2BuilderStateExt_refl st0, List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil⟩
      | succ m ih =>
        intro hm hExtM
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hExtM ⊢
        set prev := (List.range m).foldl
          (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
            st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad)
          ([], [], [], st0)
        have hPrevStepExt : D2BuilderStateExt prev.2.2.2
            (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad prev m).2.2.2 := by
          have hPWF : D2BuilderStateWF prev.2.2.2 := by
            have hF : ∀ (ys : List Nat) (a : List Nat × List Nat × List D2CutOption × D2BuilderState),
                D2BuilderStateFullWF a.2.2.2 → D2BuilderStateFullWF (ys.foldl (buildSooCost302Step sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad) a).2.2.2 := by
              intro ys; induction ys with
              | nil => intro a ha; exact ha
              | cons _ _ ih2 => intro a ha; rcases a with ⟨_, _, _, _⟩; exact ih2 _ (buildSooCost302Step_fullWF ha ..)
            exact (hF (List.range m) ([], [], [], st0) hSt0).wf
          cases hEP : prev.2.2.2.e1Flag with
          | false =>
            have hEq := buildSooCost302Step_eq_false sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
              prev.1 prev.2.1 prev.2.2.1 prev.2.2.2 m hPWF hEP
            rw [show prev = (prev.1, prev.2.1, prev.2.2.1, prev.2.2.2) from rfl, hEq]
            dsimp only
            exact d2BuilderStateExt_trans
              (D2BuilderState.regFace_spec hPWF 2 _ _ _ _).2.1
              (D2BuilderState.regBnd_spec (regFace_wf hPWF) _ _ _ _ _ _ false).2.1
          | true =>
            have hEq := buildSooCost302Step_eq_true sb.gamMeta (sb.bktGams.getD bi []) bkt (vertToV302 sv) sig.g oSeq
              st0.mFrac (st0.mFrac * st0.mFrac) gLC (endRole.map fun isY => if isY then 1 else 0) firstRad
              prev.1 prev.2.1 prev.2.2.1 prev.2.2.2 m hPWF hEP
            rw [show prev = (prev.1, prev.2.1, prev.2.2.1, prev.2.2.2) from rfl, hEq]
            dsimp only
            exact d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans
              (regFace_ext hPWF) (regBnd_ext (regFace_wf hPWF)))
              (regFace_ext (regBnd_wf (regFace_wf hPWF))))
              (regBnd_ext (regFace_wf (regBnd_wf (regFace_wf hPWF))))
        have hP := ih (by omega) (d2BuilderStateExt_trans hPrevStepExt hExtM)
        rcases prev with ⟨fA, bA, cA, s⟩
        have hS := hStep m (by omega) fA bA cA s _ _ _ hP.1 hP.2.1 hP.2.2 hExtM
        refine ⟨hS.1, hS.2.1, ?_⟩
        have hFmOpt : List.filterMap (fun x => x.2.2) [mkSym m] =
            match (mkSym m).2.2 with | none => [] | some x => [x] := by
          cases hO : (mkSym m).2.2 <;> simp [hO]
        rw [List.map_append, List.map_append, List.map_append, List.filterMap_append,
          List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.map_cons, List.map_nil, hFmOpt]
        exact hS.2.2
    have hMkEq : ∀ a_i, mkSym a_i =
        (let oa := if a_i == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (a_i - 1) sig.isTip gbp gbn sig.sjt sig.pt
         let ob := if a_i + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g a_i sig.isTip gbp gbn sig.sjt sig.pt
         let eka := soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig) oa (if a_i == 0 then .soL else .soIn) sig.g
         let ekb := soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig) ob (if a_i + 1 == sig.g then .soR else .soIn) sig.g
         let gl : ℚ × ℚ := match endRole with | none => (0, 0) | some isY => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoPortShiftsQ gc bi isY sig.g a_i
         let bl : ℚ × ℚ × ℚ := match endRole with
           | none => (gLcQ, if a_i == 0 && firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0, 0)
           | some isY => (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortArcLShiftQ gc bi isY a_i, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g a_i).1, (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamPortRadShiftsQ gc bi bkt isY sig.g a_i).2)
         let ordF : D2SymFace := ⟨⟨svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl.1⟩, ⟨.outer ob, some eka, 1, none, 0, gl.2⟩⟩
         let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, bl.1, bl.2.1, bl.2.2, false⟩
         let optCut := if (cert.hd.e1f != 0) = true then
           some (ordF, ordB,
             ⟨⟨svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sig, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl.1⟩, ⟨.outer ob, some eka, 1, none, 0, gl.2⟩⟩,
             ⟨oa, ob, .ooCut oa ob, bl.1, bl.2.1, bl.2.2, true⟩) else none
         (ordF, ordB, optCut)) := fun a_i => by
      dsimp only [mkSym, sv, xyOn]
    have hL := (hLoop sig.g le_rfl hExt).2.2
    simp only [hgB, Bool.false_eq_true, ↓reduceIte]
    have hMapEq := List.map_congr_left (l := List.range sig.g) (fun a _ => hMkEq a)
    rw [hMapEq] at hL
    exact hL


/-! ## Section 2: Exact Atom-Alignment for `getC2`, `getC4`, `getC6`, `emitCand`,
`buildOneSector302Exact`, `joinInnerStep302`, and `buildOneBucket302` -/

def IeIdxMatches (stFin : D2BuilderState) (ei : Nat) (lbl : D2IeLabel) : Prop :=
  ei < stFin.ieList.size ∧ stFin.ieList.getD ei default = ieToIE302 lbl

lemma getIE_wf {s : D2BuilderState} (hWF : D2BuilderStateWF s) (k : IE302) :
    D2BuilderStateWF (s.getIE k).2 :=
  (D2BuilderState.getIE_spec hWF k).1

lemma getIE_ext {s : D2BuilderState} (hWF : D2BuilderStateWF s) (k : IE302) :
    D2BuilderStateExt s (s.getIE k).2 :=
  (D2BuilderState.getIE_spec hWF k).2.1

lemma ext_getIE {s st' : D2BuilderState} (h : D2BuilderStateFullWF s) (k : IE302)
    (hk : D2BuilderStateFullWF (s.getIE k).2 → D2BuilderStateExt (s.getIE k).2 st') :
    D2BuilderStateExt s st' :=
  d2BuilderStateExt_trans (getIE_ext h.wf k) (hk (getIE_fullWF_only h k))

lemma ext_regFace {s st' : D2BuilderState} (h : D2BuilderStateFullWF s)
    (kind : Nat) (c0 c1 c2 : Corner302) (gl : List (Nat × Nat × Rat))
    (hk : D2BuilderStateFullWF (s.regFace kind c0 c1 c2 gl).2 →
      D2BuilderStateExt (s.regFace kind c0 c1 c2 gl).2 st') :
    D2BuilderStateExt s st' :=
  d2BuilderStateExt_trans (regFace_ext h.wf) (hk (regFace_fullWF_only h kind c0 c1 c2 gl))

lemma ext_regBnd {s st' : D2BuilderState} (h : D2BuilderStateFullWF s)
    (ou ov : V302) (ek : E302) (glA giA gjA : List (Nat × Rat)) (isCut : Bool)
    (hk : D2BuilderStateFullWF (s.regBnd ou ov ek glA giA gjA isCut).2 →
      D2BuilderStateExt (s.regBnd ou ov ek glA giA gjA isCut).2 st') :
    D2BuilderStateExt s st' :=
  d2BuilderStateExt_trans (regBnd_ext h.wf) (hk (regBnd_fullWF_only h ou ov ek glA giA gjA isCut))

lemma buildSooCost302_ext {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    D2BuilderStateFullWF (buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i).2.2.2.2 ∧
    D2BuilderStateExt st0 (buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i).2.2.2.2 := by
  refine ⟨buildSooCost302_fullWF h .., ?_⟩
  unfold buildSooCost302; dsimp only
  cases hg : (sig.g == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFold : ∀ (oSeq : List V302) (xs : List Nat)
        (acc : List Nat × List Nat × List D2CutOption × D2BuilderState),
        D2BuilderStateFullWF acc.2.2.2 →
        D2BuilderStateExt acc.2.2.2 (xs.foldl (buildSooCost302Step gamMeta bktGams bkt
          (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
          gLC endRole firstRadGf1i) acc).2.2.2 := by
      intro oSeq xs; induction xs with
      | nil => intro acc _; exact d2BuilderStateExt_refl _
      | cons x rest ih =>
        intro acc ha; rcases acc with ⟨fA, bA, cA, st⟩
        have hStepE : D2BuilderStateExt st (buildSooCost302Step gamMeta bktGams bkt
            (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
            gLC endRole firstRadGf1i (fA, bA, cA, st) x).2.2.2 := by
          cases hEP : st.e1Flag with
          | false =>
            have hEq := buildSooCost302Step_eq_false gamMeta bktGams bkt
              (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
              gLC endRole firstRadGf1i fA bA cA st x ha.wf hEP
            rw [hEq]; dsimp only
            exact d2BuilderStateExt_trans (regFace_ext ha.wf) (regBnd_ext (regFace_wf ha.wf))
          | true =>
            have hEq := buildSooCost302Step_eq_true gamMeta bktGams bkt
              (svOf302 st0.secTag xyOn sig) sig.g oSeq st0.mFrac (st0.mFrac * st0.mFrac)
              gLC endRole firstRadGf1i fA bA cA st x ha.wf hEP
            rw [hEq]; dsimp only
            exact d2BuilderStateExt_trans (d2BuilderStateExt_trans (d2BuilderStateExt_trans
              (regFace_ext ha.wf) (regBnd_ext (regFace_wf ha.wf)))
              (regFace_ext (regBnd_wf (regFace_wf ha.wf))))
              (regBnd_ext (regFace_wf (regBnd_wf (regFace_wf ha.wf))))
        exact d2BuilderStateExt_trans hStepE (ih _ (buildSooCost302Step_fullWF ha ..))
    exact hFold _ (List.range sig.g) ([], [], [], st0) h
  · simp only [↓reduceIte]; exact d2BuilderStateExt_refl st0

lemma getC2_302_ext {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool) (glSo1 glSo2 : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2).2.2 ∧
    D2BuilderStateExt st0 (getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2).2.2 := by
  refine ⟨getC2_302_fullWF h .., ?_⟩
  unfold getC2_302; dsimp only
  exact ext_getIE h _ fun h1 => ext_regFace h1 _ _ _ _ _ fun h2 => ext_regFace h2 _ _ _ _ _ fun _ => d2BuilderStateExt_refl _

lemma getC4_302_ext {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 ∧
    D2BuilderStateExt st0 (getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  refine ⟨getC4_302_fullWF h .., ?_⟩
  unfold getC4_302; dsimp only
  exact ext_getIE h _ fun h1 => ext_getIE h1 _ fun h2 => ext_getIE h2 _ fun h3 =>
    ext_regFace h3 _ _ _ _ _ fun h4 => ext_regFace h4 _ _ _ _ _ fun h5 =>
      ext_regFace h5 _ _ _ _ _ fun h6 => ext_regFace h6 _ _ _ _ _ fun h7 =>
        (buildSooCost302_ext h7 ..).2

lemma getC6_302_ext {st0 : D2BuilderState} (h : D2BuilderStateFullWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    D2BuilderStateFullWF (getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 ∧
    D2BuilderStateExt st0 (getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 := by
  refine ⟨getC6_302_fullWF h .., ?_⟩
  unfold getC6_302; dsimp only
  let sjt0 := if st0.secTag then sj else 0
  let v1 := svOf302 st0.secTag xyOn s1
  let v2 := svOf302 st0.secTag xyOn s2
  let sA : Sig302 := ⟨0, gA, 1, sjt0, if st0.secTag then 1 else 0⟩
  let sB : Sig302 := ⟨0, gB, 1, sjt0, if st0.secTag then 2 else 0⟩
  let vA := svOf302 st0.secTag xyOn sA
  let vB := svOf302 st0.secTag xyOn sB
  have hIes : D2BuilderStateExt st0 (getC6_302_ies st0 sjt0 diag xyOn v1 v2 vA vB).2.2.2.2.2 := by
    unfold getC6_302_ies; dsimp only
    cases st0.tieC6Ie
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ext_getIE h _ fun h1 => ext_getIE h1 _ fun h2 => ext_getIE h2 _ fun h3 =>
        ext_getIE h3 _ fun h4 => ext_getIE h4 _ fun _ => d2BuilderStateExt_refl _
    · simp only [↓reduceIte]
      exact ext_getIE h _ fun h1 => ext_getIE h1 _ fun h2 => ext_getIE h2 _ fun h3 =>
        ext_getIE h3 _ fun h4 => ext_getIE h4 _ fun _ => d2BuilderStateExt_refl _
  have hDE : ∀ (st : D2BuilderState) (hs : D2BuilderStateFullWF st) (a b c d : V302) (i1 i2 i3 i4 i5 : Nat),
      D2BuilderStateExt st (getC6_302_diag st diag a b c d i1 i2 i3 i4 i5).2.2 := by
    intro st hs a b c d i1 i2 i3 i4 i5; unfold getC6_302_diag; dsimp only
    cases (diag == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ext_regFace hs _ _ _ _ _ fun h1 => ext_regFace h1 _ _ _ _ _ fun _ => d2BuilderStateExt_refl _
    · simp only [↓reduceIte]
      exact ext_regFace hs _ _ _ _ _ fun h1 => ext_regFace h1 _ _ _ _ _ fun _ => d2BuilderStateExt_refl _
  refine d2BuilderStateExt_trans hIes ?_
  have h5 := getC6_302_ies_fullWF h sjt0 diag xyOn v1 v2 vA vB
  generalize hrI : getC6_302_ies st0 sjt0 diag xyOn v1 v2 vA vB = rI at h5 ⊢
  rcases rI with ⟨i12, i1A, iAB, iB2, iDg, st5⟩; dsimp only at h5 ⊢
  generalize hr6 : st5.regFace 0
    ⟨v1, some (sdKey302 (if s2.xb == 0 then 0 else 1) tau), 1, none, 0⟩
    ⟨v2, some (sdKey302 (if s1.xb == 0 then 0 else 2) tau), -1, none, 0⟩
    ⟨tau, none, 0, some i12, 1⟩ [] = r6
  rcases r6 with ⟨fD, st6⟩
  have h6 : D2BuilderStateFullWF st6 := by
    have := regFace_fullWF_only h5 0
      ⟨v1, some (sdKey302 (if s2.xb == 0 then 0 else 1) tau), 1, none, 0⟩
      ⟨v2, some (sdKey302 (if s1.xb == 0 then 0 else 2) tau), -1, none, 0⟩
      ⟨tau, none, 0, some i12, 1⟩ []
    rwa [hr6] at this
  have hE56 : D2BuilderStateExt st5 st6 := by
    have := regFace_ext h5.wf (ft := 0)
      (c0 := ⟨v1, some (sdKey302 (if s2.xb == 0 then 0 else 1) tau), 1, none, 0⟩)
      (c1 := ⟨v2, some (sdKey302 (if s1.xb == 0 then 0 else 2) tau), -1, none, 0⟩)
      (c2 := ⟨tau, none, 0, some i12, 1⟩) (gl0 := [])
    rwa [hr6] at this
  generalize hrD : getC6_302_diag st6 diag v1 v2 vA vB i12 i1A iAB iB2 iDg = rD
  rcases rD with ⟨f1, f2, st8⟩
  have h8 : D2BuilderStateFullWF st8 := by
    have := getC6_302_diag_fullWF h6 diag v1 v2 vA vB i12 i1A iAB iB2 iDg; rwa [hrD] at this
  have hE68 : D2BuilderStateExt st6 st8 := by
    have := hDE st6 h6 v1 v2 vA vB i12 i1A iAB iB2 iDg; rwa [hrD] at this
  generalize hr9 : st8.regFace 3 ⟨v1, some (soKey302 0 vA oL gA), -1, none, 0⟩
    ⟨oL, none, 0, some i1A, -1⟩ ⟨vA, some (soKey302 1 v1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf)) = r9
  rcases r9 with ⟨f4, st9⟩
  have h9 := regFace_fullWF_only h8 3
    ⟨v1, some (soKey302 0 vA oL gA), -1, none, 0⟩
    ⟨oL, none, 0, some i1A, -1⟩
    ⟨vA, some (soKey302 1 v1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf))
  rw [hr9] at h9; dsimp only at h9
  have hE89 : D2BuilderStateExt st8 st9 := by have := regFace_ext h8.wf (ft := 3) (c0 := ⟨v1, some (soKey302 0 vA oL gA), -1, none, 0⟩) (c1 := ⟨oL, none, 0, some i1A, -1⟩) (c2 := ⟨vA, some (soKey302 1 v1 oL s1.g), 1, none, 0⟩) (gl0 := glSo1.map fun (gi, cf) => (2, gi, cf)); rwa [hr9] at this
  generalize hr10 : st9.regFace 3 ⟨vA, some (soKey302 0 vB oM gB), -1, none, 0⟩
    ⟨oM, none, 0, some iAB, -1⟩ ⟨vB, some (soKey302 1 vA oM gA), 1, none, 0⟩ [] = r10
  rcases r10 with ⟨f5, st10⟩
  have h10 := regFace_fullWF_only h9 3
    ⟨vA, some (soKey302 0 vB oM gB), -1, none, 0⟩
    ⟨oM, none, 0, some iAB, -1⟩
    ⟨vB, some (soKey302 1 vA oM gA), 1, none, 0⟩ []
  rw [hr10] at h10; dsimp only at h10
  have hE910 : D2BuilderStateExt st9 st10 := by have := regFace_ext h9.wf (ft := 3) (c0 := ⟨vA, some (soKey302 0 vB oM gB), -1, none, 0⟩) (c1 := ⟨oM, none, 0, some iAB, -1⟩) (c2 := ⟨vB, some (soKey302 1 vA oM gA), 1, none, 0⟩) (gl0 := []); rwa [hr10] at this
  generalize hr11 : st10.regFace 3 ⟨vB, some (soKey302 0 v2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some iB2, -1⟩ ⟨v2, some (soKey302 1 vB oR gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf)) = r11
  rcases r11 with ⟨f6, st11⟩
  have h11 := regFace_fullWF_only h10 3
    ⟨vB, some (soKey302 0 v2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some iB2, -1⟩
    ⟨v2, some (soKey302 1 vB oR gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf))
  rw [hr11] at h11; dsimp only at h11
  have hE1011 : D2BuilderStateExt st10 st11 := by have := regFace_ext h10.wf (ft := 3) (c0 := ⟨vB, some (soKey302 0 v2 oR s2.g), -1, none, 0⟩) (c1 := ⟨oR, none, 0, some iB2, -1⟩) (c2 := ⟨v2, some (soKey302 1 vB oR gB), 1, none, 0⟩) (gl0 := glSo2.map fun (gi, cf) => (0, gi, cf)); rwa [hr11] at this
  dsimp only
  have h12 := buildSooCost302_ext h11 gamMeta bktGams bkt sA oL oM (max 1 (min s1.g 2)) (max 1 (min gB 2)) xyOn gLC none (if gA ≥ 1 then firstRad else [])
  have h13 := buildSooCost302_ext h12.1 gamMeta bktGams bkt sB oM oR (max 1 (min gA 2)) (max 1 (min s2.g 2)) xyOn gLC none (if gA == 0 && gB ≥ 1 then firstRad else [])
  exact d2BuilderStateExt_trans hE56 (d2BuilderStateExt_trans hE68
    (d2BuilderStateExt_trans hE89 (d2BuilderStateExt_trans hE910
      (d2BuilderStateExt_trans hE1011 (d2BuilderStateExt_trans h12.2 h13.2)))))

lemma getIE_matches {st stFin : D2BuilderState} (hSt : D2BuilderStateFullWF st)
    (lbl : D2IeLabel) (hExt : D2BuilderStateExt (st.getIE (ieToIE302 lbl)).2 stFin) :
    IeIdxMatches stFin (st.getIE (ieToIE302 lbl)).1 lbl := by
  have h := getIE_fullWF hSt (ieToIE302 lbl)
  exact ⟨lt_of_lt_of_le h.2.2.1 hExt.ie_le, by rw [hExt.ie_eq _ h.2.2.1, h.2.2.2]⟩

lemma foldl_add_int_list_eq_sum {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun a x => a + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

lemma transMatches_of_parts
    {stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    {maps : RoleIdxMaps302} {rtb : ResolvedTid302}
    {gamMeta : Array GamMeta302} {den : Int} {hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0}
    {tr : D2RawTrans} {sp : D2SymStepSpec}
    (hbk : tr.bk = sp.blockKind)
    (hfs : List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) tr.fs.toList sp.faces)
    (hbs : List.Forall₂ (BndIdxMatches stFin maps rtb gamMeta den hIlam) tr.bs.toList sp.bnds)
    (hcs : List.Forall₂ (CutOptMatches stFin maps rtb gamMeta den hIlam) tr.cs.toList sp.cutOpts)
    (hies : List.Forall₂ (IeIdxMatches stFin) tr.ies.toList sp.ieKeys)
    (hsvs : tr.svsP.toList = sp.paidVerts.map vertToV302) :
    TransMatches stFin maps rtb gamMeta den hIlam tr sp := by
  refine ⟨hbk, hfs, hbs, hcs, ?_⟩
  have hIeSum : tr.ies.foldl (fun a ei => a + rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) 0 =
      (sp.ieKeys.map (dualTableOf302 maps rtb stFin hIlam).ilamInt).sum := by
    rw [← Array.foldl_toList, foldl_add_int_list_eq_sum, zero_add]
    congr 1
    generalize tr.ies.toList = l1 at hies
    generalize sp.ieKeys = l2 at hies
    induction hies with
    | nil => rfl
    | @cons ei lbl _ _ h _ ih =>
      simp only [List.map_cons, ih]
      congr 1
      have hFind : stFin.ieMap.find? (ieToIE302 lbl) = some ei := by
        rw [← h.2]; exact hFin.ieMap_rev ei h.1
      simp [dualTableOf302, hFind]
  have hSvsSum : tr.svsP.foldl (fun a sv => a - 2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0) 0 =
      -(2 * (sp.paidVerts.map (dualTableOf302 maps rtb stFin hIlam).pInt).sum) := by
    have hEq : tr.svsP.foldl (fun a sv => a - 2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0) 0 =
        tr.svsP.toList.foldl (fun a sv => a + -(2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0)) 0 := by
      rw [← Array.foldl_toList]; simp only [Int.sub_eq_add_neg]
    rw [hEq, foldl_add_int_list_eq_sum, zero_add, hsvs, List.map_map]
    have hAux : ∀ (xs : List D2VertLabel),
        (xs.map (fun v => -(2 * rtb.pA.getD ((maps.vIdxMap.find? (vertToV302 v)).getD 0) 0))).sum =
        -(2 * (xs.map (dualTableOf302 maps rtb stFin hIlam).pInt).sum) := by
      intro xs; induction xs with
      | nil => simp
      | cons v rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, dualTableOf302]; omega
    exact hAux sp.paidVerts
  rw [hIeSum, hSvsSum]
  unfold D2SymStepSpec.piAngleNum
  omega

lemma gl_single_match
    {gamMeta : Array GamMeta302} {den : Int}
    (xs : List (Nat × Rat)) (slot : Nat) (hSlot : slot < 3) (qVal : ℚ)
    (hQ : xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = qVal) :
    let gl := xs.map fun (gi, cf) => (slot, gi, cf)
    (∀ x ∈ gl, x.1 < 3) ∧
    gl.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) =
      (if slot = 0 then qVal else 0, if slot = 1 then qVal else 0, if slot = 2 then qVal else 0) := by
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hGen : ∀ (ys : List (Nat × Rat)) (a0 a1 a2 : ℚ),
      (ys.map fun (gi, cf) => (slot, gi, cf)).foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (a0, a1, a2) =
      let s := (ys.map fun p => p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat).sum
      (if slot = 0 then a0 + s else a0, if slot = 1 then a1 + s else a1, if slot = 2 then a2 + s else a2) := by
    intro ys; induction ys with
    | nil => intro a0 a1 a2; simp
    | cons p rest ih =>
      intro a0 a1 a2; rcases p with ⟨gi, cf⟩
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have hC : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
      rcases hC with rfl | rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte, ih, Nat.reduceEqDiff, add_assoc]
      · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ih, Nat.reduceEqDiff, add_assoc]
      · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, ih, Nat.reduceEqDiff, add_assoc]
  refine ⟨fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact hSlot, ?_⟩
  rw [hGen xs 0 0 0]
  have hS : (xs.map fun p => p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat).sum = qVal := by
    rw [← hQ, hZero, foldl_add_list_eq_sum, zero_add]
  rw [hS]; simp

lemma gl_pair_match
    {gamMeta : Array GamMeta302} {den : Int}
    (xs ys : List (Nat × Rat)) (q1 q2 : ℚ)
    (hQ1 : xs.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = q1)
    (hQ2 : ys.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = q2) :
    let gl := xs.map (fun (gi, cf) => (2, gi, cf)) ++ ys.map (fun (gi, cf) => (0, gi, cf))
    (∀ x ∈ gl, x.1 < 3) ∧
    gl.foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (0, 0, 0) = (q2, 0, q1) := by
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have h1 := (gl_single_match xs 2 (by omega) q1 hQ1).2
  have hAux0 : ∀ (zs : List (Nat × Rat)) (a0 a1 a2 : ℚ),
      (zs.map fun (gi, cf) => (0, gi, cf)).foldl (fun (acc : ℚ × ℚ × ℚ) (x : Nat × Nat × Rat) =>
        let d := x.2.2 * mkRat (gamMeta.getD x.2.1 default).gInt den.toNat
        if x.1 == 0 then (acc.1 + d, acc.2.1, acc.2.2)
        else if x.1 == 1 then (acc.1, acc.2.1 + d, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 + d)) (a0, a1, a2) =
      (a0 + (zs.map fun p => p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat).sum, a1, a2) := by
    intro zs; induction zs with
    | nil => intro a0 a1 a2; simp
    | cons p rest ih =>
      intro a0 a1 a2; rcases p with ⟨gi, cf⟩
      simp only [List.map_cons, List.foldl_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, ih, add_assoc]
  refine ⟨fun x hx => by
    rcases List.mem_append.mp hx with h | h <;> rcases List.mem_map.mp h with ⟨⟨_, _⟩, _, rfl⟩ <;> simp, ?_⟩
  rw [List.foldl_append, h1]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  rw [hAux0 ys 0 0 q1]
  have hS2 : (ys.map fun p => p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat).sum = q2 := by
    rw [← hQ2, hZero, foldl_add_list_eq_sum, zero_add]
  rw [hS2, zero_add]

lemma c2IeKey_toIE302 (secTag xyOn : Bool) (sjt : Nat) (sv1 sv2 : D2VertLabel) :
    (if secTag || xyOn then ⟨0, true, if secTag then Int.ofNat sjt else 0, [vertToV302 sv1, vertToV302 sv2], [], 0, 0⟩
     else ⟨0, false, 0, [], [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0], 0, 0⟩) =
    ieToIE302 (c2IeKey secTag xyOn (if secTag then sjt else 0) sv1 sv2) := by
  unfold c2IeKey ieToIE302
  cases secTag <;> cases xyOn <;> rfl

lemma c4IeKey_toIE302 (secTag xyOn : Bool) (role sjt : Nat) (sv1 sv2 svT : D2VertLabel) :
    let tg := match role with | 0 => 3 | 1 => 2 | _ => 1
    (if secTag || xyOn then ⟨tg, true, Int.ofNat (if secTag then sjt else 0),
        [vertToV302 sv1, vertToV302 sv2, vertToV302 svT], [], 0, 0⟩
     else ⟨tg, false, 0, [],
        [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0, (vertToV302 svT).a.getD 1 0], 0, 0⟩) =
    ieToIE302 (c4IeKey secTag xyOn role (if secTag then sjt else 0) sv1 sv2 svT) := by
  unfold c4IeKey ieToIE302
  cases secTag <;> cases xyOn <;> rfl

lemma c6IeKey_untied_toIE302 (secTag xyOn : Bool) (role sjt : Nat)
    (sv1 sv2 svA svB : D2VertLabel) (diag : Bool) :
    let dg : Nat := if diag then 1 else 0
    (if secTag || xyOn then ⟨4, true, Int.ofNat (if secTag then sjt else 0),
        [vertToV302 sv1, vertToV302 sv2, vertToV302 svA, vertToV302 svB], [], Int.ofNat dg, role⟩
     else ⟨4, false, 0, [],
        [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0,
         (vertToV302 svA).a.getD 1 0, (vertToV302 svB).a.getD 1 0], Int.ofNat dg, role⟩) =
    ieToIE302 (c6IeKey secTag xyOn false role (if secTag then sjt else 0) sv1 sv2 svA svB diag) := by
  unfold c6IeKey ieToIE302
  cases secTag <;> cases xyOn <;> cases diag <;> rfl

lemma c6IeKey_tied_toIE302 (secTag xyOn : Bool) (role sjt : Nat)
    (sv1 sv2 svA svB : D2VertLabel) (diag : Bool) :
    let u := match role with | 0 => sv1 | 1 => sv1 | 2 => svA | 3 => svB | _ => if diag then svA else sv1
    let v := match role with | 0 => sv2 | 1 => svA | 2 => svB | 3 => sv2 | _ => if diag then sv2 else svB
    let tg := match role with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | _ => if diag then 10 else 9
    (⟨tg, true, if secTag || xyOn then Int.ofNat (if secTag then sjt else 0) else 0,
        [vertToV302 u, vertToV302 v], [], 0, 0⟩ : IE302) =
    ieToIE302 (c6IeKey secTag xyOn true role (if secTag then sjt else 0) sv1 sv2 svA svB diag) := by
  unfold c6IeKey ieToIE302
  match role with
  | 0 => cases secTag <;> cases xyOn <;> rfl
  | 1 => cases secTag <;> cases xyOn <;> rfl
  | 2 => cases secTag <;> cases xyOn <;> rfl
  | 3 => cases secTag <;> cases xyOn <;> rfl
  | _ + 4 => cases secTag <;> cases xyOn <;> cases diag <;> rfl

lemma sdKey_eq_edge (xb : Nat) (degD : Nat) (isLeft : Bool) :
    sdKey302 (if xb == 0 then 0 else if isLeft then 1 else 2) (vertToV302 (.deep degD)) =
    edgeToE302 (.sd (if xb == 0 then .sd0 else if isLeft then .sdL else .sdR) degD) := by
  cases isLeft <;> by_cases h : xb = 0 <;> simp [h, edgeToE302, vertToV302, sdKey302]

lemma getC2_302_exact_atoms
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (gamMeta : Array GamMeta302)
    {den : Int} (hDen : 0 < den) (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (secTag xyOn : Bool) (hSec : st0.secTag = secTag)
    (s1 s2 : D2SiteSig) (hPt1 : s1.isTip = false → s1.pt = 0) (hPt2 : s2.isTip = false → s2.pt = 0)
    (oR : D2OuterLabel) (degD : Nat) (sj : Bool)
    (glSo1 glSo2 : List (Nat × Rat)) (q1 q2 : ℚ)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = q1)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (gamMeta.getD p.1 default).gInt den.toNat) (mkRat 0 1) = q2)
    (hExt : D2BuilderStateExt
      (getC2_302 st0 (sigToSig302 s1) (sigToSig302 s2) (outerToV302 oR) (vertToV302 (.deep degD))
        (if sj then 1 else 0) xyOn glSo1 glSo2).2.2 stFin) :
    let res := getC2_302 st0 (sigToSig302 s1) (sigToSig302 s2) (outerToV302 oR) (vertToV302 (.deep degD))
      (if sj then 1 else 0) xyOn glSo1 glSo2
    let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sv1 := svOf secTag xyOn s1
    let sv2 := svOf secTag xyOn s2
    let eidLbl := c2IeKey secTag xyOn sjt sv1 sv2
    let fDss : D2SymFace := ⟨⟨sv1, some (.sd (if s2.xb == 0 then .sd0 else .sdL) degD), 1, none, 0, 0⟩,
      ⟨sv2, some (.sd (if s1.xb == 0 then .sd0 else .sdR) degD), -1, none, 0, 0⟩,
      ⟨.deep degD, none, 0, some eidLbl, 1, 0⟩⟩
    let fSso : D2SymFace := ⟨⟨sv1, some (soKey sv2 oR .soL s2.g), -1, none, 0, q2⟩,
      ⟨.outer oR, none, 0, some eidLbl, -1, 0⟩,
      ⟨sv2, some (soKey sv1 oR .soR s1.g), 1, none, 0, q1⟩⟩
    List.Forall₂ (FaceIdxMatches stFin maps rtb gamMeta den hIlam) res.1 [fDss, fSso] ∧
    List.Forall₂ (IeIdxMatches stFin) res.2.1 [eidLbl] := by
  intro res sjt sv1 sv2 eidLbl fDss fSso
  dsimp only [res] at hExt ⊢; unfold getC2_302 at hExt ⊢; dsimp only at hExt ⊢
  rw [hSec, svOf302_eq_vertToV302 secTag xyOn s1 hPt1, svOf302_eq_vertToV302 secTag xyOn s2 hPt2] at hExt ⊢
  have hIeKey : (if (secTag || xyOn) = true then
      (⟨0, true, if secTag = true then Int.ofNat (if sj = true then 1 else 0) else 0, [vertToV302 sv1, vertToV302 sv2], [], 0, 0⟩ : IE302)
      else ⟨0, false, 0, [], [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0], 0, 0⟩) =
      ieToIE302 eidLbl := by
    simpa [sjt, eidLbl] using c2IeKey_toIE302 secTag xyOn (if sj then 1 else 0) sv1 sv2
  change D2BuilderStateExt _ stFin at hExt
  rw [hIeKey] at hExt ⊢
  generalize hr1 : st0.getIE (ieToIE302 eidLbl) = r1 at hExt ⊢
  rcases r1 with ⟨eid, st1⟩
  have hS1 := getIE_fullWF hSt0 (ieToIE302 eidLbl); rw [hr1] at hS1
  dsimp only at hExt ⊢
  generalize hr2 : st1.regFace 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some eid, 1⟩ [] = r2 at hExt ⊢
  rcases r2 with ⟨f1, st2⟩
  have hS2 := regFace_fullWF_and_eval hS1.1 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some eid, 1⟩ []
  rw [hr2] at hS2
  have hGl := gl_pair_match glSo1 glSo2 q1 q2 hQ1 hQ2
  generalize hr3 : st2.regFace 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some eid, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 sv1) (outerToV302 oR) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))) = r3 at hExt ⊢
  rcases r3 with ⟨f2, st3⟩
  have hS3 := regFace_fullWF_and_eval hS2.1 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some eid, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 sv1) (outerToV302 oR) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf)))
  rw [hr3] at hS3
  have hExt2 : D2BuilderStateExt st2 stFin := d2BuilderStateExt_trans hS3.2.1 hExt
  have hIeM : IeIdxMatches stFin eid eidLbl :=
    ⟨lt_of_lt_of_le hS1.2.2.1 (d2BuilderStateExt_trans hS2.2.1 hExt2).ie_le,
     by rw [(d2BuilderStateExt_trans hS2.2.1 hExt2).ie_eq _ hS1.2.2.1, hS1.2.2.2]⟩
  have hF1 := regFace_matches_symFace hS1.1 hFin maps rtb gamMeta hDen hIlam 0 _ _ _ [] (by rw [hr2]; exact hExt2) fDss
    rfl (congrArg some (sdKey_eq_edge s2.xb degD true)) rfl trivial rfl
    rfl (congrArg some (sdKey_eq_edge s1.xb degD false)) rfl trivial rfl
    rfl rfl rfl hIeM rfl (fun _ h => by cases h) rfl
  rw [hr2] at hF1
  have hF2 := regFace_matches_symFace hS2.1 hFin maps rtb gamMeta hDen hIlam 3 _ _ _ _ (by rw [hr3]; exact hExt) fSso
    rfl (congrArg some (soKey302_eq_edgeToE302 sv2 oR .soL s2.g)) rfl trivial rfl
    rfl rfl rfl hIeM rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 sv1 oR .soR s1.g)) rfl trivial rfl hGl.1 hGl.2
  rw [hr3] at hF2
  exact ⟨List.Forall₂.cons hF1 (List.Forall₂.cons hF2 List.Forall₂.nil), List.Forall₂.cons hIeM List.Forall₂.nil⟩

lemma getC4_302_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (xyOn : Bool) (s1 s2 : D2SiteSig) (hPt1 : s1.isTip = false → s1.pt = 0) (hPt2 : s2.isTip = false → s2.pt = 0)
    (gT : Nat) (oL oR : D2OuterLabel) (degD : Nat) (sj : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) (gLcQ q1 q2 : ℚ) (firstRadB : Bool)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = gLcQ)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q1)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q2)
    (hRad : firstRad.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hXyEq : xyOn = d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
    (hExt : D2BuilderStateExt
      (getC4_302 st0 sb.gamMeta (sb.bktGams.getD bi []) (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
        (sigToSig302 s1) (sigToSig302 s2) gT (outerToV302 oL) (outerToV302 oR) (vertToV302 (.deep degD))
        (if sj then 1 else 0) xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let secTag := hasSecTag cert.hd.flags
    let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩
    let sv1 := svOf secTag xyOn s1
    let sv2 := svOf secTag xyOn s2
    let svT := svOf secTag xyOn sT
    let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT
    let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT
    let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT
    let fDss : D2SymFace := ⟨⟨sv1, some (.sd (if s2.xb == 0 then .sd0 else .sdL) degD), 1, none, 0, 0⟩,
      ⟨sv2, some (.sd (if s1.xb == 0 then .sd0 else .sdR) degD), -1, none, 0, 0⟩,
      ⟨.deep degD, none, 0, some eR, 1, 0⟩⟩
    let fSss : D2SymFace := ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩
    let fOL : D2SymFace := ⟨⟨sv1, some (soKey svT oL .soL gT), -1, none, 0, 0⟩,
      ⟨.outer oL, none, 0, some eL, -1, 0⟩, ⟨svT, some (soKey sv1 oL .soR s1.g), 1, none, 0, q1⟩⟩
    let fOR : D2SymFace := ⟨⟨svT, some (soKey sv2 oR .soL s2.g), -1, none, 0, q2⟩,
      ⟨.outer oR, none, 0, some e2, -1, 0⟩, ⟨sv2, some (soKey svT oR .soR gT), 1, none, 0, 0⟩⟩
    let fanT := buildD2SooFan gc bi bkt sT oL oR (max 1 (min s1.g 2)) (max 1 (min s2.g 2)) gLcQ none firstRadB
    let res := getC4_302 st0 sb.gamMeta (sb.bktGams.getD bi []) bkt
      (sigToSig302 s1) (sigToSig302 s2) gT (outerToV302 oL) (outerToV302 oR) (vertToV302 (.deep degD))
      (if sj then 1 else 0) xyOn gLC glSo1 glSo2 firstRad
    List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.1 ([fDss, fSss, fOL, fOR] ++ fanT.faces) ∧
    List.Forall₂ (BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.2.1 fanT.bnds ∧
    List.Forall₂ (CutOptMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.2.2.1 fanT.cutOpts ∧
    List.Forall₂ (IeIdxMatches stFin) res.2.2.2.1 [eR, eL, e2] ∧
    res.2.2.2.2.1 = [vertToV302 svT] := by
  intro bkt secTag sjt sT sv1 sv2 svT eR eL e2 fDss fSss fOL fOR fanT res
  dsimp only [res] at hExt ⊢; unfold getC4_302 at hExt ⊢; dsimp only at hExt ⊢
  have hsTEq : (⟨0, gT, 1, sjt, 0⟩ : Sig302) = sigToSig302 sT := rfl
  rw [hSec, show hasSecTag cert.hd.flags = secTag from rfl, hsTEq,
      svOf302_eq_vertToV302 secTag xyOn s1 hPt1,
      svOf302_eq_vertToV302 secTag xyOn s2 hPt2,
      svOf302_eq_vertToV302 secTag xyOn sT (fun h => by cases h)] at hExt ⊢
  have hIER : (if (secTag || xyOn) = true then ⟨3, true, Int.ofNat sjt, [vertToV302 sv1, vertToV302 sv2, vertToV302 svT], [], 0, 0⟩
      else ⟨3, false, 0, [], [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0, (vertToV302 svT).a.getD 1 0], 0, 0⟩) = ieToIE302 eR := by
    simpa [sjt, eR] using c4IeKey_toIE302 secTag xyOn 0 (if sj then 1 else 0) sv1 sv2 svT
  have hIEL : (if (secTag || xyOn) = true then ⟨2, true, Int.ofNat sjt, [vertToV302 sv1, vertToV302 sv2, vertToV302 svT], [], 0, 0⟩
      else ⟨2, false, 0, [], [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0, (vertToV302 svT).a.getD 1 0], 0, 0⟩) = ieToIE302 eL := by
    simpa [sjt, eL] using c4IeKey_toIE302 secTag xyOn 1 (if sj then 1 else 0) sv1 sv2 svT
  have hIE2 : (if (secTag || xyOn) = true then ⟨1, true, Int.ofNat sjt, [vertToV302 sv1, vertToV302 sv2, vertToV302 svT], [], 0, 0⟩
      else ⟨1, false, 0, [], [(vertToV302 sv1).a.getD 1 0, (vertToV302 sv2).a.getD 1 0, (vertToV302 svT).a.getD 1 0], 0, 0⟩) = ieToIE302 e2 := by
    simpa [sjt, e2] using c4IeKey_toIE302 secTag xyOn 2 (if sj then 1 else 0) sv1 sv2 svT
  change D2BuilderStateExt _ stFin at hExt
  rw [hIER, hIEL, hIE2] at hExt ⊢
  generalize hr1 : st0.getIE (ieToIE302 eR) = r1 at hExt ⊢; rcases r1 with ⟨iR, s1_⟩
  have h1 := getIE_fullWF hSt0 (ieToIE302 eR); rw [hr1] at h1
  generalize hr2 : s1_.getIE (ieToIE302 eL) = r2 at hExt ⊢; rcases r2 with ⟨iL, s2_⟩
  have h2 := getIE_fullWF h1.1 (ieToIE302 eL); rw [hr2] at h2
  generalize hr3 : s2_.getIE (ieToIE302 e2) = r3 at hExt ⊢; rcases r3 with ⟨i2, s3_⟩
  have h3 := getIE_fullWF h2.1 (ieToIE302 e2); rw [hr3] at h3
  generalize hr4 : s3_.regFace 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some iR, 1⟩ [] = r4 at hExt ⊢; rcases r4 with ⟨f1, s4_⟩
  have h4 := regFace_fullWF_and_eval h3.1 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some iR, 1⟩ []; rw [hr4] at h4
  generalize hr5 : s4_.regFace 4
    ⟨vertToV302 sv1, none, 0, some i2, 1⟩ ⟨vertToV302 svT, none, 0, some iR, -1⟩
    ⟨vertToV302 sv2, none, 0, some iL, 1⟩ [] = r5 at hExt ⊢; rcases r5 with ⟨f2, s5_⟩
  have h5 := regFace_fullWF_and_eval h4.1 4
    ⟨vertToV302 sv1, none, 0, some i2, 1⟩ ⟨vertToV302 svT, none, 0, some iR, -1⟩
    ⟨vertToV302 sv2, none, 0, some iL, 1⟩ []; rw [hr5] at h5
  generalize hr6 : s5_.regFace 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 svT) (outerToV302 oL) gT), -1, none, 0⟩
    ⟨outerToV302 oL, none, 0, some iL, -1⟩
    ⟨vertToV302 svT, some (soKey302 1 (vertToV302 sv1) (outerToV302 oL) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf)) = r6 at hExt ⊢; rcases r6 with ⟨f3, s6_⟩
  have h6 := regFace_fullWF_and_eval h5.1 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 svT) (outerToV302 oL) gT), -1, none, 0⟩
    ⟨outerToV302 oL, none, 0, some iL, -1⟩
    ⟨vertToV302 svT, some (soKey302 1 (vertToV302 sv1) (outerToV302 oL) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf)); rw [hr6] at h6
  generalize hr7 : s6_.regFace 3
    ⟨vertToV302 svT, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some i2, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 svT) (outerToV302 oR) gT), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf)) = r7 at hExt ⊢; rcases r7 with ⟨f4, s7_⟩
  have h7 := regFace_fullWF_and_eval h6.1 3
    ⟨vertToV302 svT, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some i2, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 svT) (outerToV302 oR) gT), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf)); rw [hr7] at h7
  dsimp only at hExt ⊢
  have hE07 : D2BuilderStateExt st0 s7_ :=
    d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1 (d2BuilderStateExt_trans h3.2.1
      (d2BuilderStateExt_trans h4.2.1 (d2BuilderStateExt_trans h5.2.1 (d2BuilderStateExt_trans h6.2.1 h7.2.1)))))
  have hSoo := buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
    h7.1 hFin (hE07.secTag_eq.trans hSec) (hE07.keepO3Gb_eq.trans hK3)
    (hE07.e1Flag_eq.trans hE1S) (hE07.mFrac_eq.trans hMF)
    maps rtb hIlam sT (fun h => by cases h) oL oR
    (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min (sigToSig302 s2).g 2))
    gLC firstRad gLcQ none firstRadB hGLC hRad (hXyEq ▸ hExt)
  have hExt7 : D2BuilderStateExt s7_ stFin :=
    d2BuilderStateExt_trans (buildSooCost302_ext h7.1 sb.gamMeta (sb.bktGams.getD bi []) bkt
      (sigToSig302 sT) (outerToV302 oL) (outerToV302 oR) _ _ _ gLC none firstRad).2 (hXyEq ▸ hExt)
  have hExt6 : D2BuilderStateExt s6_ stFin := d2BuilderStateExt_trans h7.2.1 hExt7
  have hExt5 : D2BuilderStateExt s5_ stFin := d2BuilderStateExt_trans h6.2.1 hExt6
  have hExt4 : D2BuilderStateExt s4_ stFin := d2BuilderStateExt_trans h5.2.1 hExt5
  have hExt3 : D2BuilderStateExt s3_ stFin := d2BuilderStateExt_trans h4.2.1 hExt4
  have hIERM : IeIdxMatches stFin iR eR :=
    let hE := d2BuilderStateExt_trans h2.2.1 (d2BuilderStateExt_trans h3.2.1 hExt3)
    ⟨lt_of_lt_of_le h1.2.2.1 hE.ie_le, by rw [hE.ie_eq _ h1.2.2.1, h1.2.2.2]⟩
  have hIELM : IeIdxMatches stFin iL eL :=
    let hE := d2BuilderStateExt_trans h3.2.1 hExt3
    ⟨lt_of_lt_of_le h2.2.2.1 hE.ie_le, by rw [hE.ie_eq _ h2.2.2.1, h2.2.2.2]⟩
  have hIE2M : IeIdxMatches stFin i2 e2 :=
    ⟨lt_of_lt_of_le h3.2.2.1 hExt3.ie_le, by rw [hExt3.ie_eq _ h3.2.2.1, h3.2.2.2]⟩
  have hF1 := regFace_matches_symFace h3.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 0 _ _ _ [] (by rw [hr4]; exact hExt4) fDss
    rfl (congrArg some (sdKey_eq_edge s2.xb degD true)) rfl trivial rfl
    rfl (congrArg some (sdKey_eq_edge s1.xb degD false)) rfl trivial rfl
    rfl rfl rfl hIERM rfl (fun _ h => by cases h) rfl; rw [hr4] at hF1
  have hF2 := regFace_matches_symFace h4.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 4 _ _ _ [] (by rw [hr5]; exact hExt5) fSss
    rfl rfl rfl hIE2M rfl rfl rfl rfl hIERM rfl rfl rfl rfl hIELM rfl (fun _ h => by cases h) rfl; rw [hr5] at hF2
  have hGl1 := gl_single_match glSo1 2 (by omega) q1 hQ1
  have hGl2 := gl_single_match glSo2 0 (by omega) q2 hQ2
  have hF3 := regFace_matches_symFace h5.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 3 _ _ _ _ (by rw [hr6]; exact hExt6) fOL
    rfl (congrArg some (soKey302_eq_edgeToE302 svT oL .soL gT)) rfl trivial rfl
    rfl rfl rfl hIELM rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 sv1 oL .soR s1.g)) rfl trivial rfl
    hGl1.1 (by simpa using hGl1.2); rw [hr6] at hF3
  have hF4 := regFace_matches_symFace h6.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 3 _ _ _ _ (by rw [hr7]; exact hExt7) fOR
    rfl (congrArg some (soKey302_eq_edgeToE302 sv2 oR .soL s2.g)) rfl trivial rfl
    rfl rfl rfl hIE2M rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 svT oR .soR gT)) rfl trivial rfl
    hGl2.1 (by simpa using hGl2.2); rw [hr7] at hF4
  have hFanT : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
      (buildSooCost302 s7_ sb.gamMeta (sb.bktGams.getD bi []) bkt
        (sigToSig302 sT) (outerToV302 oL) (outerToV302 oR)
        (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min (sigToSig302 s2).g 2)) xyOn gLC none firstRad).2.1
      (buildSooCost302 s7_ sb.gamMeta (sb.bktGams.getD bi []) bkt
        (sigToSig302 sT) (outerToV302 oL) (outerToV302 oR)
        (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min (sigToSig302 s2).g 2)) xyOn gLC none firstRad).2.2.1
      (buildSooCost302 s7_ sb.gamMeta (sb.bktGams.getD bi []) bkt
        (sigToSig302 sT) (outerToV302 oL) (outerToV302 oR)
        (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min (sigToSig302 s2).g 2)) xyOn gLC none firstRad).2.2.2.1
      fanT := by
    have hS := hSoo.2; dsimp only at hS
    subst hXyEq; exact hS
  exact ⟨List.Forall₂.cons hF1 (List.Forall₂.cons hF2 (List.Forall₂.cons hF3 (List.Forall₂.cons hF4 hFanT.1))),
    hFanT.2.1, hFanT.2.2,
    List.Forall₂.cons hIERM (List.Forall₂.cons hIELM (List.Forall₂.cons hIE2M List.Forall₂.nil)), rfl⟩

lemma getC6_302_ies_exact_atoms
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0)
    (secTag xyOn tieC6Ie diag : Bool) (hSec : st0.secTag = secTag) (hTie : st0.tieC6Ie = tieC6Ie)
    (sjt : Nat) (hSjt : sjt = if secTag then sjt else 0)
    (sv1 sv2 svA svB : D2VertLabel)
    (hExt : D2BuilderStateExt
      (getC6_302_ies st0 sjt (if diag then 1 else 0) xyOn
        (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB)).2.2.2.2.2 stFin) :
    let res := getC6_302_ies st0 sjt (if diag then 1 else 0) xyOn
      (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB)
    D2BuilderStateFullWF res.2.2.2.2.2 ∧ D2BuilderStateExt st0 res.2.2.2.2.2 ∧
    IeIdxMatches stFin res.1 (c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag) ∧
    IeIdxMatches stFin res.2.1 (c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag) ∧
    IeIdxMatches stFin res.2.2.1 (c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag) ∧
    IeIdxMatches stFin res.2.2.2.1 (c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag) ∧
    IeIdxMatches stFin res.2.2.2.2.1 (c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag) := by
  intro res
  dsimp only [res] at hExt ⊢; unfold getC6_302_ies at hExt ⊢; dsimp only at hExt ⊢
  rw [hSec, hTie] at hExt ⊢
  cases tieC6Ie with
  | true =>
    simp only [↓reduceIte] at hExt ⊢
    have hk0 : (⟨5, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 sv1, vertToV302 sv2], [], 0, 0⟩ : IE302) =
        ieToIE302 (c6IeKey secTag xyOn true 0 sjt sv1 sv2 svA svB diag) := by
      have := c6IeKey_tied_toIE302 secTag xyOn 0 sjt sv1 sv2 svA svB diag; rw [← hSjt] at this; exact this
    have hk1 : (⟨6, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 sv1, vertToV302 svA], [], 0, 0⟩ : IE302) =
        ieToIE302 (c6IeKey secTag xyOn true 1 sjt sv1 sv2 svA svB diag) := by
      have := c6IeKey_tied_toIE302 secTag xyOn 1 sjt sv1 sv2 svA svB diag; rw [← hSjt] at this; exact this
    have hk2 : (⟨7, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 svA, vertToV302 svB], [], 0, 0⟩ : IE302) =
        ieToIE302 (c6IeKey secTag xyOn true 2 sjt sv1 sv2 svA svB diag) := by
      have := c6IeKey_tied_toIE302 secTag xyOn 2 sjt sv1 sv2 svA svB diag; rw [← hSjt] at this; exact this
    have hk3 : (⟨8, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 svB, vertToV302 sv2], [], 0, 0⟩ : IE302) =
        ieToIE302 (c6IeKey secTag xyOn true 3 sjt sv1 sv2 svA svB diag) := by
      have := c6IeKey_tied_toIE302 secTag xyOn 3 sjt sv1 sv2 svA svB diag; rw [← hSjt] at this; exact this
    have h4Eq : (if ((if diag then 1 else 0) == 0) = true then
        (⟨9, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 sv1, vertToV302 svB], [], 0, 0⟩ : IE302)
        else ⟨10, true, if (secTag || xyOn) = true then Int.ofNat sjt else 0, [vertToV302 svA, vertToV302 sv2], [], 0, 0⟩) =
        ieToIE302 (c6IeKey secTag xyOn true 4 sjt sv1 sv2 svA svB diag) := by
      have := c6IeKey_tied_toIE302 secTag xyOn 4 sjt sv1 sv2 svA svB diag; rw [← hSjt] at this
      cases diag <;> simpa using this
    rw [hk0, hk1, hk2, hk3, h4Eq] at hExt ⊢
    generalize hr1 : st0.getIE (ieToIE302 (c6IeKey secTag xyOn true 0 sjt sv1 sv2 svA svB diag)) = r1 at hExt ⊢; rcases r1 with ⟨a, s1⟩
    have h1 := getIE_fullWF hSt0 (ieToIE302 (c6IeKey secTag xyOn true 0 sjt sv1 sv2 svA svB diag)); rw [hr1] at h1
    generalize hr2 : s1.getIE (ieToIE302 (c6IeKey secTag xyOn true 1 sjt sv1 sv2 svA svB diag)) = r2 at hExt ⊢; rcases r2 with ⟨b, s2⟩
    have h2 := getIE_fullWF h1.1 (ieToIE302 (c6IeKey secTag xyOn true 1 sjt sv1 sv2 svA svB diag)); rw [hr2] at h2
    generalize hr3 : s2.getIE (ieToIE302 (c6IeKey secTag xyOn true 2 sjt sv1 sv2 svA svB diag)) = r3 at hExt ⊢; rcases r3 with ⟨c, s3⟩
    have h3 := getIE_fullWF h2.1 (ieToIE302 (c6IeKey secTag xyOn true 2 sjt sv1 sv2 svA svB diag)); rw [hr3] at h3
    generalize hr4 : s3.getIE (ieToIE302 (c6IeKey secTag xyOn true 3 sjt sv1 sv2 svA svB diag)) = r4 at hExt ⊢; rcases r4 with ⟨d, s4⟩
    have h4 := getIE_fullWF h3.1 (ieToIE302 (c6IeKey secTag xyOn true 3 sjt sv1 sv2 svA svB diag)); rw [hr4] at h4
    generalize hr5 : s4.getIE (ieToIE302 (c6IeKey secTag xyOn true 4 sjt sv1 sv2 svA svB diag)) = r5 at hExt ⊢; rcases r5 with ⟨e, s5⟩
    have h5 := getIE_fullWF h4.1 (ieToIE302 (c6IeKey secTag xyOn true 4 sjt sv1 sv2 svA svB diag)); rw [hr5] at h5
    dsimp only at hExt ⊢
    have he4 : D2BuilderStateExt s4 stFin := d2BuilderStateExt_trans h5.2.1 hExt
    have he3 : D2BuilderStateExt s3 stFin := d2BuilderStateExt_trans h4.2.1 he4
    have he2 : D2BuilderStateExt s2 stFin := d2BuilderStateExt_trans h3.2.1 he3
    have he1 : D2BuilderStateExt s1 stFin := d2BuilderStateExt_trans h2.2.1 he2
    exact ⟨h5.1, d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1
        (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 h5.2.1))),
      ⟨lt_of_lt_of_le h1.2.2.1 he1.ie_le, by rw [he1.ie_eq _ h1.2.2.1, h1.2.2.2]⟩,
      ⟨lt_of_lt_of_le h2.2.2.1 he2.ie_le, by rw [he2.ie_eq _ h2.2.2.1, h2.2.2.2]⟩,
      ⟨lt_of_lt_of_le h3.2.2.1 he3.ie_le, by rw [he3.ie_eq _ h3.2.2.1, h3.2.2.2]⟩,
      ⟨lt_of_lt_of_le h4.2.2.1 he4.ie_le, by rw [he4.ie_eq _ h4.2.2.1, h4.2.2.2]⟩,
      ⟨lt_of_lt_of_le h5.2.2.1 hExt.ie_le, by rw [hExt.ie_eq _ h5.2.2.1, h5.2.2.2]⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hExt ⊢
    have hk0 := c6IeKey_untied_toIE302 secTag xyOn 0 sjt sv1 sv2 svA svB diag
    have hk1 := c6IeKey_untied_toIE302 secTag xyOn 1 sjt sv1 sv2 svA svB diag
    have hk2 := c6IeKey_untied_toIE302 secTag xyOn 2 sjt sv1 sv2 svA svB diag
    have hk3 := c6IeKey_untied_toIE302 secTag xyOn 3 sjt sv1 sv2 svA svB diag
    have hk4 := c6IeKey_untied_toIE302 secTag xyOn 4 sjt sv1 sv2 svA svB diag
    rw [← hSjt] at hk0 hk1 hk2 hk3 hk4
    dsimp only at hExt hk0 hk1 hk2 hk3 hk4 ⊢
    rw [hk0, hk1, hk2, hk3, hk4] at hExt ⊢
    generalize hr1 : st0.getIE (ieToIE302 (c6IeKey secTag xyOn false 0 sjt sv1 sv2 svA svB diag)) = r1 at hExt ⊢; rcases r1 with ⟨a, s1⟩
    have h1 := getIE_fullWF hSt0 (ieToIE302 (c6IeKey secTag xyOn false 0 sjt sv1 sv2 svA svB diag)); rw [hr1] at h1
    generalize hr2 : s1.getIE (ieToIE302 (c6IeKey secTag xyOn false 1 sjt sv1 sv2 svA svB diag)) = r2 at hExt ⊢; rcases r2 with ⟨b, s2⟩
    have h2 := getIE_fullWF h1.1 (ieToIE302 (c6IeKey secTag xyOn false 1 sjt sv1 sv2 svA svB diag)); rw [hr2] at h2
    generalize hr3 : s2.getIE (ieToIE302 (c6IeKey secTag xyOn false 2 sjt sv1 sv2 svA svB diag)) = r3 at hExt ⊢; rcases r3 with ⟨c, s3⟩
    have h3 := getIE_fullWF h2.1 (ieToIE302 (c6IeKey secTag xyOn false 2 sjt sv1 sv2 svA svB diag)); rw [hr3] at h3
    generalize hr4 : s3.getIE (ieToIE302 (c6IeKey secTag xyOn false 3 sjt sv1 sv2 svA svB diag)) = r4 at hExt ⊢; rcases r4 with ⟨d, s4⟩
    have h4 := getIE_fullWF h3.1 (ieToIE302 (c6IeKey secTag xyOn false 3 sjt sv1 sv2 svA svB diag)); rw [hr4] at h4
    generalize hr5 : s4.getIE (ieToIE302 (c6IeKey secTag xyOn false 4 sjt sv1 sv2 svA svB diag)) = r5 at hExt ⊢; rcases r5 with ⟨e, s5⟩
    have h5 := getIE_fullWF h4.1 (ieToIE302 (c6IeKey secTag xyOn false 4 sjt sv1 sv2 svA svB diag)); rw [hr5] at h5
    dsimp only at hExt ⊢
    have he4 : D2BuilderStateExt s4 stFin := d2BuilderStateExt_trans h5.2.1 hExt
    have he3 : D2BuilderStateExt s3 stFin := d2BuilderStateExt_trans h4.2.1 he4
    have he2 : D2BuilderStateExt s2 stFin := d2BuilderStateExt_trans h3.2.1 he3
    have he1 : D2BuilderStateExt s1 stFin := d2BuilderStateExt_trans h2.2.1 he2
    exact ⟨h5.1, d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1
        (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 h5.2.1))),
      ⟨lt_of_lt_of_le h1.2.2.1 he1.ie_le, by rw [he1.ie_eq _ h1.2.2.1, h1.2.2.2]⟩,
      ⟨lt_of_lt_of_le h2.2.2.1 he2.ie_le, by rw [he2.ie_eq _ h2.2.2.1, h2.2.2.2]⟩,
      ⟨lt_of_lt_of_le h3.2.2.1 he3.ie_le, by rw [he3.ie_eq _ h3.2.2.1, h3.2.2.2]⟩,
      ⟨lt_of_lt_of_le h4.2.2.1 he4.ie_le, by rw [he4.ie_eq _ h4.2.2.1, h4.2.2.2]⟩,
      ⟨lt_of_lt_of_le h5.2.2.1 hExt.ie_le, by rw [hExt.ie_eq _ h5.2.2.1, h5.2.2.2]⟩⟩

lemma getC6_302_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hTie : st0.tieC6Ie = hasTieC6Ie cert.hd.flags)
    (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (xyOn : Bool) (s1 s2 : D2SiteSig) (hPt1 : s1.isTip = false → s1.pt = 0) (hPt2 : s2.isTip = false → s2.pt = 0)
    (gA gB : Nat) (diag : Bool) (oL oM oR : D2OuterLabel) (degD : Nat) (sj : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) (gLcQ q1 q2 : ℚ) (firstRadB : Bool)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = gLcQ)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q1)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) = q2)
    (hRad : firstRad.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hXyEq : xyOn = d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
    (hExt : D2BuilderStateExt
      (getC6_302 st0 sb.gamMeta (sb.bktGams.getD bi []) (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
        (sigToSig302 s1) (sigToSig302 s2) gA gB (if diag then 1 else 0)
        (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) (vertToV302 (.deep degD))
        (if sj then 1 else 0) xyOn gLC glSo1 glSo2 firstRad).2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let secTag := hasSecTag cert.hd.flags
    let tieC6Ie := hasTieC6Ie cert.hd.flags
    let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let ptA : Nat := if secTag then 1 else 0
    let ptB : Nat := if secTag then 2 else 0
    let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩
    let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩
    let sv1 := svOf secTag xyOn s1
    let sv2 := svOf secTag xyOn s2
    let svA := svOf secTag xyOn sA
    let svB := svOf secTag xyOn sB
    let e12 := c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag
    let e1A := c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag
    let eAB := c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag
    let eB2 := c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag
    let eDg := c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag
    let fDss : D2SymFace := ⟨⟨sv1, some (.sd (if s2.xb == 0 then .sd0 else .sdL) degD), 1, none, 0, 0⟩,
      ⟨sv2, some (.sd (if s1.xb == 0 then .sd0 else .sdR) degD), -1, none, 0, 0⟩,
      ⟨.deep degD, none, 0, some e12, 1, 0⟩⟩
    let fS1 : D2SymFace := if !diag then
        ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩
      else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩
    let fS2 : D2SymFace := if !diag then
        ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩
      else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩
    let fOL : D2SymFace := ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩,
      ⟨.outer oL, none, 0, some e1A, -1, 0⟩, ⟨svA, some (soKey sv1 oL .soR s1.g), 1, none, 0, q1⟩⟩
    let fOM : D2SymFace := ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩,
      ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩
    let fOR : D2SymFace := ⟨⟨svB, some (soKey sv2 oR .soL s2.g), -1, none, 0, q2⟩,
      ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩
    let fanA := buildD2SooFan gc bi bkt sA oL oM (max 1 (min s1.g 2)) (max 1 (min gB 2)) gLcQ none (firstRadB && decide (1 ≤ gA))
    let fanB := buildD2SooFan gc bi bkt sB oM oR (max 1 (min gA 2)) (max 1 (min s2.g 2)) gLcQ none (firstRadB && gA == 0 && decide (1 ≤ gB))
    let res := getC6_302 st0 sb.gamMeta (sb.bktGams.getD bi []) bkt
      (sigToSig302 s1) (sigToSig302 s2) gA gB (if diag then 1 else 0)
      (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) (vertToV302 (.deep degD))
      (if sj then 1 else 0) xyOn gLC glSo1 glSo2 firstRad
    List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.1
      ([fDss, fS1, fS2, fOL, fOM, fOR] ++ fanA.faces ++ fanB.faces) ∧
    List.Forall₂ (BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.2.1 (fanA.bnds ++ fanB.bnds) ∧
    List.Forall₂ (CutOptMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) res.2.2.1 (fanA.cutOpts ++ fanB.cutOpts) ∧
    List.Forall₂ (IeIdxMatches stFin) res.2.2.2.1 [e12, e1A, eAB, eB2, eDg] ∧
    res.2.2.2.2.1 = [vertToV302 svA, vertToV302 svB] := by
  intro bkt secTag tieC6Ie sjt ptA ptB sA sB sv1 sv2 svA svB e12 e1A eAB eB2 eDg fDss fS1 fS2 fOL fOM fOR fanA fanB res
  dsimp only [res] at hExt ⊢; unfold getC6_302 at hExt ⊢; dsimp only at hExt ⊢
  have hsAEq : (⟨0, gA, 1, sjt, ptA⟩ : Sig302) = sigToSig302 sA := rfl
  have hsBEq : (⟨0, gB, 1, sjt, ptB⟩ : Sig302) = sigToSig302 sB := rfl
  rw [hSec, show hasSecTag cert.hd.flags = secTag from rfl, hsAEq, hsBEq,
      svOf302_eq_vertToV302 secTag xyOn s1 hPt1,
      svOf302_eq_vertToV302 secTag xyOn s2 hPt2,
      svOf302_eq_vertToV302 secTag xyOn sA (fun h => by cases h),
      svOf302_eq_vertToV302 secTag xyOn sB (fun h => by cases h)] at hExt ⊢
  have hSjt : sjt = if secTag then sjt else 0 := by dsimp [sjt]; cases secTag <;> rfl
  generalize hrI : getC6_302_ies st0 sjt (if diag then 1 else 0) xyOn
    (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB) = rI at hExt ⊢
  rcases rI with ⟨i12, i1A, iAB, iB2, iDg, st5⟩
  have hSt5F : D2BuilderStateFullWF st5 := by
    have := getC6_302_ies_fullWF hSt0 sjt (if diag then 1 else 0) xyOn
      (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB)
    rwa [hrI] at this
  generalize hr6 : st5.regFace 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some i12, 1⟩ [] = r6 at hExt ⊢; rcases r6 with ⟨fD, st6⟩
  have h6 := regFace_fullWF_and_eval hSt5F 0
    ⟨vertToV302 sv1, some (sdKey302 (if (sigToSig302 s2).xb == 0 then 0 else 1) (vertToV302 (.deep degD))), 1, none, 0⟩
    ⟨vertToV302 sv2, some (sdKey302 (if (sigToSig302 s1).xb == 0 then 0 else 2) (vertToV302 (.deep degD))), -1, none, 0⟩
    ⟨vertToV302 (.deep degD), none, 0, some i12, 1⟩ []; rw [hr6] at h6
  dsimp only at hExt ⊢
  generalize hrD : getC6_302_diag st6 (if diag then 1 else 0)
    (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB) i12 i1A iAB iB2 iDg = rD at hExt ⊢
  rcases rD with ⟨f1, f2, st8⟩
  have hSt8F : D2BuilderStateFullWF st8 := by
    have := getC6_302_diag_fullWF h6.1 (if diag then 1 else 0)
      (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB) i12 i1A iAB iB2 iDg
    rwa [hrD] at this
  generalize hr9 : st8.regFace 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 svA) (outerToV302 oL) gA), -1, none, 0⟩
    ⟨outerToV302 oL, none, 0, some i1A, -1⟩
    ⟨vertToV302 svA, some (soKey302 1 (vertToV302 sv1) (outerToV302 oL) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf)) = r9 at hExt ⊢; rcases r9 with ⟨f4, st9⟩
  have h9 := regFace_fullWF_and_eval hSt8F 3
    ⟨vertToV302 sv1, some (soKey302 0 (vertToV302 svA) (outerToV302 oL) gA), -1, none, 0⟩
    ⟨outerToV302 oL, none, 0, some i1A, -1⟩
    ⟨vertToV302 svA, some (soKey302 1 (vertToV302 sv1) (outerToV302 oL) (sigToSig302 s1).g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf)); rw [hr9] at h9
  generalize hr10 : st9.regFace 3
    ⟨vertToV302 svA, some (soKey302 0 (vertToV302 svB) (outerToV302 oM) gB), -1, none, 0⟩
    ⟨outerToV302 oM, none, 0, some iAB, -1⟩
    ⟨vertToV302 svB, some (soKey302 1 (vertToV302 svA) (outerToV302 oM) gA), 1, none, 0⟩ [] = r10 at hExt ⊢; rcases r10 with ⟨f5, st10⟩
  have h10 := regFace_fullWF_and_eval h9.1 3
    ⟨vertToV302 svA, some (soKey302 0 (vertToV302 svB) (outerToV302 oM) gB), -1, none, 0⟩
    ⟨outerToV302 oM, none, 0, some iAB, -1⟩
    ⟨vertToV302 svB, some (soKey302 1 (vertToV302 svA) (outerToV302 oM) gA), 1, none, 0⟩ []; rw [hr10] at h10
  generalize hr11 : st10.regFace 3
    ⟨vertToV302 svB, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some iB2, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 svB) (outerToV302 oR) gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf)) = r11 at hExt ⊢; rcases r11 with ⟨f6, st11⟩
  have h11 := regFace_fullWF_and_eval h10.1 3
    ⟨vertToV302 svB, some (soKey302 0 (vertToV302 sv2) (outerToV302 oR) (sigToSig302 s2).g), -1, none, 0⟩
    ⟨outerToV302 oR, none, 0, some iB2, -1⟩
    ⟨vertToV302 sv2, some (soKey302 1 (vertToV302 svB) (outerToV302 oR) gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf)); rw [hr11] at h11
  dsimp only at hExt ⊢
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  let radA := if gA ≥ 1 then firstRad else []
  let radB := if gA == 0 && gB ≥ 1 then firstRad else []
  have hRadA : radA.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB && decide (1 ≤ gA) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0 := by
    dsimp only [radA]
    by_cases hA : 1 ≤ gA
    · rw [ite_eq_left (by omega), hRad]; cases firstRadB <;> simp [hA]
    · rw [ite_eq_right (by omega)]; simp only [List.foldl_nil, hZero]; cases firstRadB <;> simp [hA]
  have hRadB : radB.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if firstRadB && gA == 0 && decide (1 ≤ gB) then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0 := by
    dsimp only [radB]
    by_cases h0 : gA = 0 <;> by_cases h1 : 1 ≤ gB
    · rw [ite_eq_left (by simp [h0, h1]), hRad]; simp [h0, h1]
    · simp [h0, h1, hZero]
    · simp [h0, hZero]
    · simp [h0, hZero]
  generalize hrA : buildSooCost302 st11 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sA) (outerToV302 oL) (outerToV302 oM) (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2)) xyOn gLC none radA = rA at hExt ⊢
  rcases rA with ⟨sA_, fA, bA, cA, st12⟩
  have hSt12F := buildSooCost302_ext h11.1 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sA) (outerToV302 oL) (outerToV302 oM) (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2)) xyOn gLC none radA
  rw [hrA] at hSt12F
  have hSt13E := (buildSooCost302_ext hSt12F.1 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sB) (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2)) xyOn gLC none radB).2
  have hDiagE : D2BuilderStateExt st6 st8 := by
    unfold getC6_302_diag at hrD
    cases diag with
    | false =>
      have : (if ((if false then 1 else 0) == 0) = true then _ else _) = (f1, f2, st8) := hrD
      dsimp only at this
      rcases Prod.mk.inj this with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, hS8⟩
      rw [← hS8]; exact ext_regFace h6.1 _ _ _ _ _ fun hA => ext_regFace hA _ _ _ _ _ fun _ => d2BuilderStateExt_refl _
    | true =>
      have : (if ((if true then 1 else 0) == 0) = true then _ else _) = (f1, f2, st8) := hrD
      simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at this; rcases Prod.mk.inj this with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, hS8⟩
      rw [← hS8]; exact ext_regFace h6.1 _ _ _ _ _ fun hA => ext_regFace hA _ _ _ _ _ fun _ => d2BuilderStateExt_refl _
  have hIesE : D2BuilderStateExt st0 st5 := by
    have : D2BuilderStateExt st0 (getC6_302_ies st0 sjt (if diag then 1 else 0) xyOn (vertToV302 sv1) (vertToV302 sv2) (vertToV302 svA) (vertToV302 svB)).2.2.2.2.2 := by
      unfold getC6_302_ies; dsimp only; cases st0.tieC6Ie
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ext_getIE hSt0 _ fun h1 => ext_getIE h1 _ fun h2 => ext_getIE h2 _ fun h3 =>
          ext_getIE h3 _ fun h4 => ext_getIE h4 _ fun _ => d2BuilderStateExt_refl _
      · simp only [↓reduceIte]
        exact ext_getIE hSt0 _ fun h1 => ext_getIE h1 _ fun h2 => ext_getIE h2 _ fun h3 =>
          ext_getIE h3 _ fun h4 => ext_getIE h4 _ fun _ => d2BuilderStateExt_refl _
    rwa [hrI] at this
  have hExt12 : D2BuilderStateExt st12 stFin := d2BuilderStateExt_trans hSt13E hExt
  have hExt11 : D2BuilderStateExt st11 stFin := d2BuilderStateExt_trans hSt12F.2 hExt12
  have hExt10 : D2BuilderStateExt st10 stFin := d2BuilderStateExt_trans h11.2.1 hExt11
  have hExt9 : D2BuilderStateExt st9 stFin := d2BuilderStateExt_trans h10.2.1 hExt10
  have hExt8 : D2BuilderStateExt st8 stFin := d2BuilderStateExt_trans h9.2.1 hExt9
  have hExt6 : D2BuilderStateExt st6 stFin := d2BuilderStateExt_trans hDiagE hExt8
  have hExt5 : D2BuilderStateExt st5 stFin := d2BuilderStateExt_trans h6.2.1 hExt6
  have hE0_11 : D2BuilderStateExt st0 st11 :=
    d2BuilderStateExt_trans hIesE (d2BuilderStateExt_trans h6.2.1
      (d2BuilderStateExt_trans hDiagE (d2BuilderStateExt_trans h9.2.1
        (d2BuilderStateExt_trans h10.2.1 h11.2.1))))
  have hE0_12 : D2BuilderStateExt st0 st12 := d2BuilderStateExt_trans hE0_11 hSt12F.2
  have hIesM := getC6_302_ies_exact_atoms hSt0 secTag xyOn tieC6Ie diag hSec hTie sjt hSjt sv1 sv2 svA svB (by rwa [hrI])
  rw [hrI] at hIesM
  obtain ⟨_, _, hM12, hM1A, hMAB, hMB2, hMDg⟩ := hIesM
  have hSooA := buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
    h11.1 hFin (hE0_11.secTag_eq.trans hSec) (hE0_11.keepO3Gb_eq.trans hK3)
    (hE0_11.e1Flag_eq.trans hE1S) (hE0_11.mFrac_eq.trans hMF)
    maps rtb hIlam sA (fun h => by cases h) oL oM
    (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2))
    gLC radA gLcQ none (firstRadB && decide (1 ≤ gA)) hGLC hRadA
    (by dsimp only [Option.map]; rw [← hXyEq, hrA]; exact hExt12)
  have hSooB := buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
    hSt12F.1 hFin (hE0_12.secTag_eq.trans hSec) (hE0_12.keepO3Gb_eq.trans hK3)
    (hE0_12.e1Flag_eq.trans hE1S) (hE0_12.mFrac_eq.trans hMF)
    maps rtb hIlam sB (fun h => by cases h) oM oR
    (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
    gLC radB gLcQ none (firstRadB && gA == 0 && decide (1 ≤ gB)) hGLC hRadB
    (by dsimp only [Option.map]; rw [← hXyEq]; exact hExt)
  have hF1 := regFace_matches_symFace hSt5F hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 0 _ _ _ [] (by rw [hr6]; exact hExt6) fDss
    rfl (congrArg some (sdKey_eq_edge s2.xb degD true)) rfl trivial rfl
    rfl (congrArg some (sdKey_eq_edge s1.xb degD false)) rfl trivial rfl
    rfl rfl rfl hM12 rfl (fun _ h => by cases h) rfl; rw [hr6] at hF1
  have hFS12 : FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam f1 fS1 ∧
      FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam f2 fS2 := by
    unfold getC6_302_diag at hrD
    have hSt6F : D2BuilderStateFullWF st6 := h6.1
    cases diag with
    | false =>
      dsimp only at hrD
      generalize hAeq : st6.regFace 4
        ⟨vertToV302 sv1, none, 0, some iB2, 1⟩ ⟨vertToV302 svB, none, 0, some i12, -1⟩
        ⟨vertToV302 sv2, none, 0, some iDg, 1⟩ [] = rA0 at hrD
      rcases rA0 with ⟨fA0, sA0⟩
      have hA := regFace_fullWF_and_eval hSt6F 4
        ⟨vertToV302 sv1, none, 0, some iB2, 1⟩ ⟨vertToV302 svB, none, 0, some i12, -1⟩
        ⟨vertToV302 sv2, none, 0, some iDg, 1⟩ []; rw [hAeq] at hA
      generalize hBeq : sA0.regFace 4
        ⟨vertToV302 sv1, none, 0, some iAB, 1⟩ ⟨vertToV302 svA, none, 0, some iDg, -1⟩
        ⟨vertToV302 svB, none, 0, some i1A, 1⟩ [] = rB0 at hrD
      rcases rB0 with ⟨fB0, sB0⟩
      have hB := regFace_fullWF_and_eval hA.1 4
        ⟨vertToV302 sv1, none, 0, some iAB, 1⟩ ⟨vertToV302 svA, none, 0, some iDg, -1⟩
        ⟨vertToV302 svB, none, 0, some i1A, 1⟩ []; rw [hBeq] at hB
      rcases Prod.mk.inj hrD with ⟨rfl, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have m1 := regFace_matches_symFace hSt6F hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 4 _ _ _ []
          (by rw [hAeq]; exact d2BuilderStateExt_trans hB.2.1 hExt8) fS1
          rfl rfl rfl hMB2 rfl rfl rfl rfl hM12 rfl rfl rfl rfl hMDg rfl (fun _ h => by cases h) rfl
      have m2 := regFace_matches_symFace hA.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 4 _ _ _ []
          (by rw [hBeq]; exact hExt8) fS2
          rfl rfl rfl hMAB rfl rfl rfl rfl hMDg rfl rfl rfl rfl hM1A rfl (fun _ h => by cases h) rfl
      rw [hAeq] at m1; rw [hBeq] at m2; exact ⟨m1, m2⟩
    | true =>
      dsimp only at hrD; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrD
      generalize hAeq : st6.regFace 4
        ⟨vertToV302 sv1, none, 0, some iDg, 1⟩ ⟨vertToV302 svA, none, 0, some i12, -1⟩
        ⟨vertToV302 sv2, none, 0, some i1A, 1⟩ [] = rA0 at hrD
      rcases rA0 with ⟨fA0, sA0⟩
      have hA := regFace_fullWF_and_eval hSt6F 4
        ⟨vertToV302 sv1, none, 0, some iDg, 1⟩ ⟨vertToV302 svA, none, 0, some i12, -1⟩
        ⟨vertToV302 sv2, none, 0, some i1A, 1⟩ []; rw [hAeq] at hA
      generalize hBeq : sA0.regFace 4
        ⟨vertToV302 svA, none, 0, some iB2, 1⟩ ⟨vertToV302 svB, none, 0, some iDg, -1⟩
        ⟨vertToV302 sv2, none, 0, some iAB, 1⟩ [] = rB0 at hrD
      rcases rB0 with ⟨fB0, sB0⟩
      have hB := regFace_fullWF_and_eval hA.1 4
        ⟨vertToV302 svA, none, 0, some iB2, 1⟩ ⟨vertToV302 svB, none, 0, some iDg, -1⟩
        ⟨vertToV302 sv2, none, 0, some iAB, 1⟩ []; rw [hBeq] at hB
      rcases Prod.mk.inj hrD with ⟨rfl, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have m1 := regFace_matches_symFace hSt6F hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 4 _ _ _ []
          (by rw [hAeq]; exact d2BuilderStateExt_trans hB.2.1 hExt8) fS1
          rfl rfl rfl hMDg rfl rfl rfl rfl hM12 rfl rfl rfl rfl hM1A rfl (fun _ h => by cases h) rfl
      have m2 := regFace_matches_symFace hA.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 4 _ _ _ []
          (by rw [hBeq]; exact hExt8) fS2
          rfl rfl rfl hMB2 rfl rfl rfl rfl hMDg rfl rfl rfl rfl hMAB rfl (fun _ h => by cases h) rfl
      rw [hAeq] at m1; rw [hBeq] at m2; exact ⟨m1, m2⟩
  have hGl1 := gl_single_match glSo1 2 (by omega) q1 hQ1
  have hGl2 := gl_single_match glSo2 0 (by omega) q2 hQ2
  have hF4 := regFace_matches_symFace hSt8F hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 3 _ _ _ _ (by rw [hr9]; exact hExt9) fOL
    rfl (congrArg some (soKey302_eq_edgeToE302 svA oL .soL gA)) rfl trivial rfl
    rfl rfl rfl hM1A rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 sv1 oL .soR s1.g)) rfl trivial rfl
    hGl1.1 (by simpa using hGl1.2); rw [hr9] at hF4
  have hF5 := regFace_matches_symFace h9.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 3 _ _ _ [] (by rw [hr10]; exact hExt10) fOM
    rfl (congrArg some (soKey302_eq_edgeToE302 svB oM .soL gB)) rfl trivial rfl
    rfl rfl rfl hMAB rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 svA oM .soR gA)) rfl trivial rfl
    (fun _ h => by cases h) rfl; rw [hr10] at hF5
  have hF6 := regFace_matches_symFace h10.1 hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam 3 _ _ _ _ (by rw [hr11]; exact hExt11) fOR
    rfl (congrArg some (soKey302_eq_edgeToE302 sv2 oR .soL s2.g)) rfl trivial rfl
    rfl rfl rfl hMB2 rfl
    rfl (congrArg some (soKey302_eq_edgeToE302 svB oR .soR gB)) rfl trivial rfl
    hGl2.1 (by simpa using hGl2.2); rw [hr11] at hF6
  have hFA : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam fA bA cA fanA := by
    dsimp only [Option.map] at hSooA
    have hA' : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (buildSooCost302 st11 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sA)
          (outerToV302 oL) (outerToV302 oM) (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2))
          xyOn gLC none radA).2.1
        (buildSooCost302 st11 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sA)
          (outerToV302 oL) (outerToV302 oM) (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2))
          xyOn gLC none radA).2.2.1
        (buildSooCost302 st11 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sA)
          (outerToV302 oL) (outerToV302 oM) (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2))
          xyOn gLC none radA).2.2.2.1
        (buildD2SooFan gc bi bkt sA oL oM (max 1 (min (sigToSig302 s1).g 2)) (max 1 (min gB 2))
          gLcQ none (firstRadB && decide (1 ≤ gA))) := by
      rw [hXyEq]; exact hSooA.2
    rw [hrA] at hA'; simpa [fanA, sigToSig302] using hA'
  have hFB : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
      (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
        (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
        xyOn gLC none radB).2.1
      (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
        (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
        xyOn gLC none radB).2.2.1
      (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
        (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
        xyOn gLC none radB).2.2.2.1 fanB := by
    dsimp only [Option.map] at hSooB
    have hB' : FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam
        (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
          (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
          xyOn gLC none radB).2.1
        (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
          (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
          xyOn gLC none radB).2.2.1
        (buildSooCost302 st12 sb.gamMeta (sb.bktGams.getD bi []) bkt (sigToSig302 sB)
          (outerToV302 oM) (outerToV302 oR) (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
          xyOn gLC none radB).2.2.2.1
        (buildD2SooFan gc bi bkt sB oM oR (max 1 (min gA 2)) (max 1 (min (sigToSig302 s2).g 2))
          gLcQ none (firstRadB && gA == 0 && decide (1 ≤ gB))) := by
      rw [hXyEq]; exact hSooB.2
    exact hB'
  refine ⟨List.Forall₂.cons hF1 (List.Forall₂.cons hFS12.1 (List.Forall₂.cons hFS12.2
      (List.Forall₂.cons hF4 (List.Forall₂.cons hF5 (List.Forall₂.cons hF6
        (forall₂_append_of hFA.1 hFB.1)))))),
    forall₂_append_of hFA.2.1 hFB.2.1,
    forall₂_append_of hFA.2.2 hFB.2.2,
    List.Forall₂.cons hM12 (List.Forall₂.cons hM1A (List.Forall₂.cons hMAB
      (List.Forall₂.cons hMB2 (List.Forall₂.cons hMDg List.Forall₂.nil)))), rfl⟩


/-! ### Section 2b: Sector DAG, Pruning, Join, and Bucket Exact Atom Alignment -/

lemma isSubseq_nil_l {α : Type} (xs : List α) : IsSubseq [] xs := by
  induction xs with
  | nil => exact .nil _
  | cons _ _ ih => exact .skip ih

lemma isSubseq_append_right_l {α : Type} (xs ys : List α) : IsSubseq xs (xs ++ ys) := by
  induction xs with
  | nil => exact isSubseq_nil_l ys
  | cons _ _ ih => exact .cons ih

lemma isSubseq_trans_l {α : Type} {xs ys zs : List α}
    (h1 : IsSubseq xs ys) (h2 : IsSubseq ys zs) : IsSubseq xs zs := by
  induction h2 generalizing xs with
  | nil =>
    cases h1 with
    | nil => exact .nil _
  | skip _ ih => exact .skip (ih h1)
  | cons _ ih =>
    cases h1 with
    | nil => exact .nil _
    | skip h1' => exact .skip (ih h1')
    | cons h1' => exact .cons (ih h1')

lemma isSubseq_mem_l {α : Type} {xs ys : List α} (h : IsSubseq xs ys) {x : α} (hx : x ∈ xs) :
    x ∈ ys := by
  induction h with
  | nil => cases hx
  | skip _ ih => exact List.mem_cons_of_mem _ (ih hx)
  | cons _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hx')

lemma isSubseq_append_cons_l {α : Type} {xs ys : List α} {x : α}
    (h : IsSubseq xs ys) (zs : List α) : IsSubseq (xs ++ [x]) (ys ++ x :: zs) := by
  induction h with
  | nil ys' =>
    simp only [List.nil_append]
    induction ys' with
    | nil => exact .cons (isSubseq_nil_l zs)
    | cons _ _ ih => exact .skip ih
  | skip _ ih => exact .skip ih
  | cons _ ih => exact .cons ih

lemma isSubseq_append_singleton_l {α : Type} {xs ys : List α} {x : α}
    (h : IsSubseq xs ys) : IsSubseq (xs ++ [x]) (ys ++ [x]) :=
  isSubseq_append_cons_l h []

lemma mem_mergeSort_iff_l {α : Type} (xs : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ (xs.mergeSort lt).toList ↔ x ∈ xs.toList := by
  constructor <;> intro hx
  · exact Array.mem_toList_iff.mpr ((Array.mem_mergeSort (xs := xs) (le := lt)).mp (Array.mem_toList_iff.mp hx))
  · exact Array.mem_toList_iff.mpr ((Array.mem_mergeSort (xs := xs) (le := lt)).mpr (Array.mem_toList_iff.mp hx))

lemma foldl_add_rat_sum {α : Type} (xs : List α) (f : α → Rat) (init : Rat) :
    xs.foldl (fun a x => a + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; exact add_assoc _ _ _

lemma array_getD_push_le {α : Type} [Inhabited α] (a : Array α) (x : α) (i : Nat)
    (hi : i < a.size) : (a.push x).getD i default = a.getD i default :=
  array_getD_push_lt a x default hi

structure SectorAccWF (curT : Nat) (acc : SectorBuildAcc) : Prop where
  nds_pos : 0 < acc.1.size
  nds_le : ∀ i < acc.1.size, (acc.1.getD i default).stepT ≤ curT
  nds_cur : ∀ i < acc.1.size, (acc.1.getD i default).stepT = curT → i ∈ acc.2.2.2.2.2.1.toList
  mp_wf : K2MapFullWF acc.2.2.1
  mp_fwd : ∀ k id, acc.2.2.1.find? k = some id → id < acc.1.size ∧ acc.1.getD id default = k
  vmp_wf : K2MapFullWF acc.2.2.2.1
  vmp_fwd : ∀ v id, acc.2.2.2.1.find? v = some id → id < acc.2.2.2.2.1.size ∧ acc.2.2.2.2.1.getD id default = v
  trs_lt : ∀ tr ∈ acc.2.1.toList, tr.src < acc.1.size ∧ tr.dst < acc.1.size
  nx_lt : ∀ i ∈ acc.2.2.2.2.2.1.toList, i < acc.1.size
  st_wf : D2BuilderStateFullWF acc.2.2.2.2.2.2

structure SectorAccExt (a1 a2 : SectorBuildAcc) : Prop where
  nds_le : a1.1.size ≤ a2.1.size
  nds_eq : ∀ i < a1.1.size, a2.1.getD i default = a1.1.getD i default
  trs_ext : ∃ tl, a2.2.1.toList = a1.2.1.toList ++ tl
  vl_le : a1.2.2.2.2.1.size ≤ a2.2.2.2.2.1.size
  vl_eq : ∀ i < a1.2.2.2.2.1.size, a2.2.2.2.2.1.getD i default = a1.2.2.2.2.1.getD i default
  nx_sub : ∀ i ∈ a1.2.2.2.2.2.1.toList, i ∈ a2.2.2.2.2.2.1.toList
  st_ext : D2BuilderStateExt a1.2.2.2.2.2.2 a2.2.2.2.2.2.2

lemma sectorAccExt_refl (a : SectorBuildAcc) : SectorAccExt a a :=
  ⟨le_rfl, fun _ _ => rfl, ⟨[], by simp⟩, le_rfl, fun _ _ => rfl, fun _ h => h, d2BuilderStateExt_refl _⟩

lemma sectorAccExt_trans {a1 a2 a3 : SectorBuildAcc}
    (h12 : SectorAccExt a1 a2) (h23 : SectorAccExt a2 a3) : SectorAccExt a1 a3 where
  nds_le := h12.nds_le.trans h23.nds_le
  nds_eq i hi := (h23.nds_eq i (lt_of_lt_of_le hi h12.nds_le)).trans (h12.nds_eq i hi)
  trs_ext := by
    obtain ⟨t1, e1⟩ := h12.trs_ext; obtain ⟨t2, e2⟩ := h23.trs_ext
    exact ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩
  vl_le := h12.vl_le.trans h23.vl_le
  vl_eq i hi := (h23.vl_eq i (lt_of_lt_of_le hi h12.vl_le)).trans (h12.vl_eq i hi)
  nx_sub i hi := h23.nx_sub i (h12.nx_sub i hi)
  st_ext := d2BuilderStateExt_trans h12.st_ext h23.st_ext

lemma internV302_fullWF {vm : K2Map V302 Nat} {vl : Array V302}
    (hWF : K2MapFullWF vm)
    (hFwd : ∀ v id, vm.find? v = some id → id < vl.size ∧ vl.getD id default = v)
    (v : V302) :
    let r := internV302 vm vl v
    K2MapFullWF r.2.1 ∧
    (∀ v' id', r.2.1.find? v' = some id' → id' < r.2.2.size ∧ r.2.2.getD id' default = v') ∧
    vl.size ≤ r.2.2.size ∧
    (∀ i < vl.size, r.2.2.getD i default = vl.getD i default) ∧
    r.1 < r.2.2.size ∧ r.2.2.getD r.1 default = v := by
  unfold internV302
  cases hF : vm.find? v with
  | some id =>
    obtain ⟨hLt, hEq⟩ := hFwd v id hF
    exact ⟨hWF, hFwd, le_rfl, fun _ _ => rfl, hLt, hEq⟩
  | none =>
    have hIns := k2Map_insert_fullWF hWF v vl.size
    refine ⟨hIns.1, ?_, by simp, fun i hi => array_getD_push_le vl v i hi,
      by simp, by rw [array_getD_push_eq]⟩
    intro v' id' hF'
    by_cases hEq : v' = v
    · subst hEq; rw [hIns.2.1] at hF'; cases hF'
      exact ⟨by simp, by rw [array_getD_push_eq]⟩
    · rw [hIns.2.2 v' hEq] at hF'
      obtain ⟨hLt, hG⟩ := hFwd v' id' hF'
      exact ⟨by simp; omega, by rw [array_getD_push_le vl v id' hLt, hG]⟩

lemma internN302_fullWF {mp : K2Map D2NdKey2 Nat} {nds : Array D2NdKey2}
    (hWF : K2MapFullWF mp)
    (hFwd : ∀ k id, mp.find? k = some id → id < nds.size ∧ nds.getD id default = k)
    (k : D2NdKey2) :
    let r := internN302 mp nds k
    K2MapFullWF r.2.2.1 ∧
    (∀ k' id', r.2.2.1.find? k' = some id' → id' < r.2.2.2.size ∧ r.2.2.2.getD id' default = k') ∧
    nds.size ≤ r.2.2.2.size ∧
    (∀ i < nds.size, r.2.2.2.getD i default = nds.getD i default) ∧
    r.1 < r.2.2.2.size ∧ r.2.2.2.getD r.1 default = k ∧
    (r.2.1 = false → mp.find? k = some r.1 ∧ r.2.2.2 = nds) ∧
    (r.2.1 = true → r.1 = nds.size ∧ r.2.2.2 = nds.push k) := by
  unfold internN302
  cases hF : mp.find? k with
  | some id =>
    dsimp only
    obtain ⟨hLt, hEq⟩ := hFwd k id hF
    exact ⟨hWF, hFwd, le_rfl, (fun _ _ => rfl), hLt, hEq, (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
  | none =>
    dsimp only
    have hIns := k2Map_insert_fullWF hWF k nds.size
    refine ⟨hIns.1, ?_, by simp, fun i hi => array_getD_push_le nds k i hi,
      by simp, by rw [array_getD_push_eq], (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩
    intro k' id' hF'
    by_cases hEq : k' = k
    · subst hEq; rw [hIns.2.1] at hF'
      have hid : id' = nds.size := Option.some.inj hF'.symm
      subst hid; exact ⟨by simp, by rw [array_getD_push_eq]⟩
    · rw [hIns.2.2 k' hEq] at hF'
      obtain ⟨hLt, hG⟩ := hFwd k' id' hF'
      exact ⟨by simp; omega, by rw [array_getD_push_le nds k id' hLt, hG]⟩

lemma emitCand302_wf_ext {gamMeta : Array GamMeta302} {bktGams : List Nat}
    {bkt : D2Bucket} {aj t srcId lCur eCur : Nat} (ht : t < aj)
    {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size)
    (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool) :
    let acc' := emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn
      gLC radScur gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold emitCand302
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  dsimp only at hWF hSrc ⊢
  have hStY : D2BuilderStateFullWF (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.2 else stX) ∧
      D2BuilderStateExt stX (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.2 else stX) := by
    by_cases htg : t > 0
    · simp only [htg, ↓reduceIte]; exact buildSooCost302_ext hWF.st_wf ..
    · simp only [htg, ↓reduceIte]; exact ⟨hWF.st_wf, d2BuilderStateExt_refl stX⟩
  have hP5 : (if t > 0 then
        (svb ++ [svOf302 stX.secTag xyOn sCur],
         fb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.1,
         bb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.1,
         cb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.1,
         (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.2)
       else (svb, fb, bb, cb, stX)).2.2.2.2 =
      (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.2 else stX) := by
    by_cases htg : t > 0 <;> simp [htg]
  by_cases hLast : (t == aj - 1) = true
  · have hAjEq : aj = t + 1 := by have := beq_iff_eq.mp hLast; omega
    simp only [hLast, ↓reduceIte]
    set endK : D2NdKey2 := ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
      if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, oLG, oLT, stX.hasH3 && (nd.h3 || h3V || h3B)⟩
    have hN := internN302_fullWF hWF.mp_wf hWF.mp_fwd endK
    generalize hrN : internN302 mX nX endK = rN at hN ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩
    dsimp only at hN ⊢
    refine ⟨⟨lt_of_lt_of_le hWF.nds_pos hN.2.2.1, ?_, ?_, hN.1, hN.2.1, hWF.vmp_wf, hWF.vmp_fwd, ?_, ?_, by rw [hP5]; exact hStY.1⟩,
      ⟨hN.2.2.1, hN.2.2.2.1, ⟨_, by rw [Array.toList_push]⟩, le_rfl, fun _ _ => rfl, ?_, by rw [hP5]; exact hStY.2⟩⟩
    · intro i hi; cases isNew with
      | false => rw [(hN.2.2.2.2.2.2.1 rfl).2] at hi ⊢; exact hWF.nds_le i hi
      | true =>
        rw [(hN.2.2.2.2.2.2.2 rfl).2] at hi ⊢
        by_cases hLt : i < nX.size
        · rw [array_getD_push_le _ _ _ hLt]; exact hWF.nds_le i hLt
        · have : i = nX.size := by simp at hi; omega
          subst this; rw [array_getD_push_eq]; exact hAjEq.le
    · intro i hi hTi; cases isNew with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hN.2.2.2.2.2.2.1 rfl).2] at hi hTi; exact hWF.nds_cur i hi hTi
      | true =>
        simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        rw [(hN.2.2.2.2.2.2.2 rfl).2] at hi hTi
        by_cases hLt : i < nX.size
        · rw [array_getD_push_le _ _ _ hLt] at hTi; exact Or.inl (hWF.nds_cur i hLt hTi)
        · have : i = nX.size := by simp at hi; omega
          right; rw [this, (hN.2.2.2.2.2.2.2 rfl).1]
    · intro tr htr; rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
      rcases htr with hOld | rfl
      · exact ⟨lt_of_lt_of_le (hWF.trs_lt tr hOld).1 hN.2.2.1, lt_of_lt_of_le (hWF.trs_lt tr hOld).2 hN.2.2.1⟩
      · exact ⟨lt_of_lt_of_le hSrc hN.2.2.1, hN.2.2.2.2.1⟩
    · intro i hi; cases isNew with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact lt_of_lt_of_le (hWF.nx_lt i hi) hN.2.2.1
      | true =>
        simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hi
        rcases hi with hOld | rfl
        · exact lt_of_lt_of_le (hWF.nx_lt i hOld) hN.2.2.1
        · exact hN.2.2.2.2.1
    · intro i hi; cases isNew with | false => simpa using hi | true => simp [Array.toList_push, hi]
  · simp only [hLast, Bool.false_eq_true, ↓reduceIte]
    have hV := internV302_fullWF hWF.vmp_wf hWF.vmp_fwd oBlkR
    generalize hrV : internV302 vmX vlX oBlkR = rV at hV ⊢
    rcases rV with ⟨oid, vmY, vlY⟩; dsimp only at hV ⊢
    set midK : D2NdKey2 := ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, oid, oLG,
      if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, 0, 0, nd.h3 || h3V || h3B⟩
    have hN := internN302_fullWF hWF.mp_wf hWF.mp_fwd midK
    generalize hrN : internN302 mX nX midK = rN at hN ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩; dsimp only at hN ⊢
    refine ⟨⟨lt_of_lt_of_le hWF.nds_pos hN.2.2.1, ?_, ?_, hN.1, hN.2.1, hV.1, hV.2.1, ?_, ?_, by rw [hP5]; exact hStY.1⟩,
      ⟨hN.2.2.1, hN.2.2.2.1, ⟨_, by rw [Array.toList_push]⟩, hV.2.2.1, hV.2.2.2.1, ?_, by rw [hP5]; exact hStY.2⟩⟩
    · intro i hi; cases isNew with
      | false => rw [(hN.2.2.2.2.2.2.1 rfl).2] at hi ⊢; exact hWF.nds_le i hi
      | true =>
        rw [(hN.2.2.2.2.2.2.2 rfl).2] at hi ⊢
        by_cases hLt : i < nX.size
        · rw [array_getD_push_le _ _ _ hLt]; exact hWF.nds_le i hLt
        · have : i = nX.size := by simp at hi; omega
          subst this; rw [array_getD_push_eq]
    · intro i hi hTi; cases isNew with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hN.2.2.2.2.2.2.1 rfl).2] at hi hTi; exact hWF.nds_cur i hi hTi
      | true =>
        simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        rw [(hN.2.2.2.2.2.2.2 rfl).2] at hi hTi
        by_cases hLt : i < nX.size
        · rw [array_getD_push_le _ _ _ hLt] at hTi; exact Or.inl (hWF.nds_cur i hLt hTi)
        · have : i = nX.size := by simp at hi; omega
          right; rw [this, (hN.2.2.2.2.2.2.2 rfl).1]
    · intro tr htr; rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr
      rcases htr with hOld | rfl
      · exact ⟨lt_of_lt_of_le (hWF.trs_lt tr hOld).1 hN.2.2.1, lt_of_lt_of_le (hWF.trs_lt tr hOld).2 hN.2.2.1⟩
      · exact ⟨lt_of_lt_of_le hSrc hN.2.2.1, hN.2.2.2.2.1⟩
    · intro i hi; cases isNew with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact lt_of_lt_of_le (hWF.nx_lt i hi) hN.2.2.1
      | true =>
        simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hi
        rcases hi with hOld | rfl
        · exact lt_of_lt_of_le (hWF.nx_lt i hOld) hN.2.2.1
        · exact hN.2.2.2.2.1
    · intro i hi; cases isNew with | false => simpa using hi | true => simp [Array.toList_push, hi]

lemma sectorAccWF_of_st {curT : Nat} {acc : SectorBuildAcc} {st' : D2BuilderState}
    (hWF : SectorAccWF curT acc) (hSt : D2BuilderStateFullWF st') :
    SectorAccWF curT (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1, st') :=
  ⟨hWF.nds_pos, hWF.nds_le, hWF.nds_cur, hWF.mp_wf, hWF.mp_fwd, hWF.vmp_wf, hWF.vmp_fwd,
   hWF.trs_lt, hWF.nx_lt, hSt⟩

lemma sectorAccExt_of_st {acc : SectorBuildAcc} {st' : D2BuilderState}
    (hExt : D2BuilderStateExt acc.2.2.2.2.2.2 st') :
    SectorAccExt acc (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1, st') :=
  ⟨le_rfl, fun _ _ => rfl, ⟨[], by simp⟩, le_rfl, fun _ _ => rfl, fun _ h => h, hExt⟩

lemma foldl_wf_ext_src {α : Type} {curT srcId : Nat} (xs : List α)
    (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorAccWF curT acc → srcId < acc.1.size →
      SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0) (hSrc : srcId < acc0.1.size) :
    SectorAccWF curT (xs.foldl f acc0) ∧ SectorAccExt acc0 (xs.foldl f acc0) := by
  induction xs generalizing acc0 with
  | nil => exact ⟨hWF, sectorAccExt_refl _⟩
  | cons x rest ih =>
    have h1 := hStep acc0 x hWF hSrc
    have h2 := ih (f acc0 x) h1.1 (lt_of_lt_of_le hSrc h1.2.nds_le)
    exact ⟨h2.1, sectorAccExt_trans h1.2 h2.2⟩

lemma foldl_find_hit_src {α : Type} {curT srcId : Nat} (xs : List α)
    (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorAccWF curT acc → srcId < acc.1.size →
      SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    {x0 : α} (hx0 : x0 ∈ xs) (P : SectorBuildAcc → Prop)
    (hMono : ∀ a1 a2, SectorAccExt a1 a2 → P a1 → P a2)
    (hHit : ∀ acc, SectorAccWF curT acc → srcId < acc.1.size → P (f acc x0))
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0) (hSrc : srcId < acc0.1.size) :
    P (xs.foldl f acc0) := by
  induction xs generalizing acc0 with
  | nil => cases hx0
  | cons x rest ih =>
    have h1 := hStep acc0 x hWF hSrc
    rcases List.mem_cons.mp hx0 with hEq | hR
    · subst hEq
      exact hMono _ _ (foldl_wf_ext_src rest f hStep (f acc0 x0) h1.1 (lt_of_lt_of_le hSrc h1.2.nds_le)).2
        (hHit acc0 hWF hSrc)
    · exact ih hR (f acc0 x) h1.1 (lt_of_lt_of_le hSrc h1.2.nds_le)

lemma foldl_wf_ext_all_lt {α : Type} {curT : Nat} (xs : List α)
    (f : SectorBuildAcc → α → SectorBuildAcc) (P : α → SectorBuildAcc → Prop)
    (hMonoP : ∀ x a1 a2, SectorAccExt a1 a2 → P x a1 → P x a2)
    (hStep : ∀ acc x, SectorAccWF curT acc → P x acc → SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0) (hAll : ∀ x ∈ xs, P x acc0) :
    SectorAccWF curT (xs.foldl f acc0) ∧ SectorAccExt acc0 (xs.foldl f acc0) := by
  induction xs generalizing acc0 with
  | nil => exact ⟨hWF, sectorAccExt_refl _⟩
  | cons x rest ih =>
    have h1 := hStep acc0 x hWF (hAll x List.mem_cons_self)
    have h2 := ih (f acc0 x) h1.1 (fun y hy => hMonoP y _ _ h1.2 (hAll y (List.mem_cons_of_mem x hy)))
    exact ⟨h2.1, sectorAccExt_trans h1.2 h2.2⟩

lemma foldl_find_hit_all_lt {α : Type} {curT : Nat} (xs : List α)
    (f : SectorBuildAcc → α → SectorBuildAcc) (P : α → SectorBuildAcc → Prop)
    (hMonoP : ∀ x a1 a2, SectorAccExt a1 a2 → P x a1 → P x a2)
    (hStep : ∀ acc x, SectorAccWF curT acc → P x acc → SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    {x0 : α} (hx0 : x0 ∈ xs) (Q : SectorBuildAcc → Prop)
    (hMonoQ : ∀ a1 a2, SectorAccExt a1 a2 → Q a1 → Q a2)
    (hHit : ∀ acc, SectorAccWF curT acc → P x0 acc → Q (f acc x0))
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0) (hAll : ∀ x ∈ xs, P x acc0) :
    Q (xs.foldl f acc0) := by
  induction xs generalizing acc0 with
  | nil => cases hx0
  | cons x rest ih =>
    have h1 := hStep acc0 x hWF (hAll x List.mem_cons_self)
    rcases List.mem_cons.mp hx0 with hEq | hR
    · subst hEq
      exact hMonoQ _ _ (foldl_wf_ext_all_lt rest f P hMonoP hStep (f acc0 x0) h1.1
          (fun y hy => hMonoP y _ _ h1.2 (hAll y (List.mem_cons_of_mem x0 hy)))).2
        (hHit acc0 hWF (hAll x0 List.mem_cons_self))
    · exact ih hR (f acc0 x) h1.1 (fun y hy => hMonoP y _ _ h1.2 (hAll y (List.mem_cons_of_mem x hy)))

lemma sectorStepC2_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) :
    let acc' := sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V acc
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC2_302; dsimp only
  by_cases hF : (acc.2.2.2.2.2.2.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0) = true
  · rw [ite_eq_left hF]; exact ⟨hWF, sectorAccExt_refl _⟩
  · rw [ite_eq_right hF]
    by_cases hOk : (!(if t < aj - 1 then lCur + gAddV ≤ Lj && Lj - (lCur + gAddV) ≤ remVerts * cert.hd.gmc + min (eTot - eCur) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV == Lj)) = true
    · rw [ite_eq_left hOk]; exact ⟨hWF, sectorAccExt_refl _⟩
    · rw [ite_eq_right hOk]
      have hC := getC2_302_ext hWF.st_wf sCur sNxt
        (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY) tau sj xyOn glSo1 glSo2
      generalize hrC : getC2_302 acc.2.2.2.2.2.2 sCur sNxt
        (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY) tau sj xyOn glSo1 glSo2 = rC at hC ⊢
      rcases rC with ⟨f2, ie2, s2⟩; dsimp only at hC ⊢
      have hE := emitCand302_wf_ext (gamMeta := gamMeta) (bktGams := bktGams) (bkt := bkt)
        (aj := aj) (t := t) (srcId := srcId) (lCur := lCur) (eCur := eCur) (nd := nd)
        (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV) (xyOn := xyOn)
        (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
        ht (sectorAccWF_of_st hWF hC.1) hSrc .c2 0 0
        (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY)
        (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY)
        (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false
      exact ⟨hE.1, sectorAccExt_trans (sectorAccExt_of_st hC.2) hE.2⟩

lemma sectorStepC4Body_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) (gT0 : Nat) :
    let acc' := sectorStepC4Body_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V acc gT0
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC4Body_302; dsimp only
  by_cases hOk : (!(if t < aj - 1 then lCur + gAddV + (gT0 + 1) ≤ Lj && Lj - (lCur + gAddV + (gT0 + 1)) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 1)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + (gT0 + 1) == Lj)) = true
  · rw [ite_eq_left hOk]; exact ⟨hWF, sectorAccExt_refl _⟩
  · rw [ite_eq_right hOk]
    have hC := getC4_302_ext hWF.st_wf gamMeta bktGams bkt sCur sNxt (gT0 + 1)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
      tau sj xyOn gLC glSo1 glSo2 radBlk
    generalize hrC : getC4_302 acc.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt (gT0 + 1)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
      tau sj xyOn gLC glSo1 glSo2 radBlk = rC at hC ⊢
    rcases rC with ⟨f4, b4, c4, ie4, sv4, sx'⟩; dsimp only at hC ⊢
    have hE := emitCand302_wf_ext (gamMeta := gamMeta) (bktGams := bktGams) (bkt := bkt)
      (aj := aj) (t := t) (srcId := srcId) (lCur := lCur) (eCur := eCur) (nd := nd)
      (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV) (xyOn := xyOn)
      (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
      ht (sectorAccWF_of_st hWF hC.1) hSrc .c4 1 (gT0 + 1)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn sCur ⟨0, gT0 + 1, 1, sjt, 0⟩ sj lCur Lj bkt.gX bkt.gY)
      (oBetween302 acc.2.2.2.2.2.2.secTag xyOn ⟨0, gT0 + 1, 1, sjt, 0⟩ sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY)
      (min (gT0 + 1) 2) 1 (min (gT0 + 1) 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && decide (gT0 + 1 ≥ cert.hd.gmm))
    exact ⟨hE.1, sectorAccExt_trans (sectorAccExt_of_st hC.2) hE.2⟩

lemma sectorStepC4_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) :
    let acc' := sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V acc
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC4_302; split_ifs
  · exact ⟨hWF, sectorAccExt_refl _⟩
  · exact foldl_wf_ext_src _ _ (fun _ _ hw hs => sectorStepC4Body_302_wf_ext ht hw hs _) acc hWF hSrc

lemma sectorStepC6Dg_302_wf_ext {gamMeta : Array GamMeta302} {bktGams : List Nat}
    {bkt : D2Bucket} {sj aj t srcId lCur eCur : Nat} (ht : t < aj)
    {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {gA gB : Nat} {oL oM oR : V302} {h3C6 : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) (dg : Nat) :
    let acc' := sectorStepC6Dg_302 gamMeta bktGams bkt sj aj t srcId lCur eCur tau nd sCur sNxt prevOV
      xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA gB oL oM oR h3C6 acc dg
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC6Dg_302; dsimp only
  have hC := getC6_302_ext hWF.st_wf gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
  generalize hrC : getC6_302 acc.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk = rC at hC ⊢
  rcases rC with ⟨f6, b6, c6, ie6, sv6, s6⟩; dsimp only at hC ⊢
  have hE := emitCand302_wf_ext (gamMeta := gamMeta) (bktGams := bktGams) (bkt := bkt)
    (aj := aj) (t := t) (srcId := srcId) (lCur := lCur) (eCur := eCur) (nd := nd)
    (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV) (xyOn := xyOn)
    (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
    ht (sectorAccWF_of_st hWF hC.1) hSrc (.c6 (dg != 0)) 2 (gA + gB) oL oR
    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1)
    f6 b6 c6 ie6 sv6 h3C6
  exact ⟨hE.1, sectorAccExt_trans (sectorAccExt_of_st hC.2) hE.2⟩

lemma sectorStepC6B_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {gA : Nat} {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) (gB : Nat) :
    let acc' := sectorStepC6B_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA acc gB
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC6B_302; dsimp only
  split_ifs <;> first
    | exact ⟨hWF, sectorAccExt_refl _⟩
    | exact foldl_wf_ext_src _ _ (fun _ _ hw hs => sectorStepC6Dg_302_wf_ext ht hw hs _) acc hWF hSrc

lemma sectorStepC6_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) :
    let acc' := sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V acc
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepC6_302; split_ifs
  · exact ⟨hWF, sectorAccExt_refl _⟩
  · exact foldl_wf_ext_src _ _ (fun _ _ hw hs =>
      foldl_wf_ext_src _ _ (fun _ _ hw' hs' => sectorStepC6B_302_wf_ext ht hw' hs' _) _ hw hs) acc hWF hSrc

lemma sectorStepSNxt_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    (ht : t < aj) {tau : V302} {nd : D2NdKey2} {sCur : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size) (sNxt : Sig302) :
    let acc' := sectorStepSNxt_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur prevOV xyOn gLC glSo1 glSo2 radScur radBlk acc sNxt
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepSNxt_302; dsimp only
  have h1 := sectorStepC2_302_wf_ext (cert := cert) (gamMeta := gamMeta) (bktGams := bktGams)
    (bkt := bkt) (eTot := eTot) (sj := sj) (aj := aj) (Lj := Lj) (sMaxEff := sMaxEff)
    (t := t) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur)
    (eCur := eCur) (tau := tau) (nd := nd) (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV)
    (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur)
    (gAddV := if t < aj - 1 then sNxt.g else 0)
    (h3V := acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) ht hWF hSrc
  have h2 := sectorStepC4_302_wf_ext (cert := cert) (gamMeta := gamMeta) (bktGams := bktGams)
    (bkt := bkt) (eTot := eTot) (sj := sj) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
    (t := t) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur)
    (eCur := eCur) (tau := tau) (nd := nd) (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV)
    (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
    (gAddV := if t < aj - 1 then sNxt.g else 0)
    (h3V := acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) ht h1.1 (lt_of_lt_of_le hSrc h1.2.nds_le)
  have h3 := sectorStepC6_302_wf_ext (cert := cert) (gamMeta := gamMeta) (bktGams := bktGams)
    (bkt := bkt) (eTot := eTot) (sj := sj) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
    (t := t) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur)
    (eCur := eCur) (tau := tau) (nd := nd) (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV)
    (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
    (gAddV := if t < aj - 1 then sNxt.g else 0)
    (h3V := acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) ht h2.1 (lt_of_lt_of_le hSrc (h1.2.nds_le.trans h2.2.nds_le))
  exact ⟨h3.1, sectorAccExt_trans h1.2 (sectorAccExt_trans h2.2 h3.2)⟩

lemma sectorStepSrc_302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges : Nat}
    (ht : t < aj) {tau : V302} {sStart : Sig302} {xyOn : Bool}
    {gLC glSo1 glSo2 radX radY : List (Nat × Rat)} {nxtOpts : List Sig302}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) {srcId : Nat} (hSrc : srcId < acc.1.size) :
    let acc' := sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      tau sStart xyOn gLC glSo1 glSo2 radX radY nxtOpts acc srcId
    SectorAccWF (t + 1) acc' ∧ SectorAccExt acc acc' := by
  unfold sectorStepSrc_302; dsimp only
  exact foldl_wf_ext_src _ _ (fun _ _ hw hs => sectorStepSNxt_302_wf_ext ht hw hs _) acc hWF hSrc

lemma sectorLayer302_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff : Nat}
    {tau : V302} {sStart sEnd : Sig302} {xyOn : Bool}
    {gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)}
    {acc : SectorBuildAcc} {t : Nat} (ht : t < aj)
    (hWF : SectorAccWF t acc) :
    let acc' := sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
      tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY acc t
    SectorAccWF (t + 1) acc' ∧
    acc.1.size ≤ acc'.1.size ∧
    (∀ i < acc.1.size, acc'.1.getD i default = acc.1.getD i default) ∧
    (∃ tl, acc'.2.1.toList = acc.2.1.toList ++ tl) ∧
    acc.2.2.2.2.1.size ≤ acc'.2.2.2.2.1.size ∧
    (∀ i < acc.2.2.2.2.1.size, acc'.2.2.2.2.1.getD i default = acc.2.2.2.2.1.getD i default) ∧
    D2BuilderStateExt acc.2.2.2.2.2.2 acc'.2.2.2.2.2.2 := by
  unfold sectorLayer302
  rcases acc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
  dsimp only at hWF ⊢
  have hInitWF : SectorAccWF (t + 1) (nds, trs, mp, vmp, vlist, #[], s) :=
    ⟨hWF.nds_pos, fun i hi => by dsimp only at hi ⊢; exact Nat.le_succ_of_le (hWF.nds_le i hi),
     fun i hi hEq => by dsimp only at hi hEq; exact absurd hEq (Nat.ne_of_lt (Nat.lt_succ_of_le (hWF.nds_le i hi))),
     hWF.mp_wf, hWF.mp_fwd, hWF.vmp_wf, hWF.vmp_fwd, hWF.trs_lt, (fun _ h => by cases h), hWF.st_wf⟩
  have hSortLt : ∀ x ∈ (if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)).toList,
      x < nds.size := by
    intro x hx; split_ifs at hx
    · exact hWF.nx_lt x hx
    · exact hWF.nx_lt x ((mem_mergeSort_iff_l curIds _ x).mp hx)
  rw [← Array.foldl_toList]
  let remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
  let remEdges := aj - 1 - t
  let glSo1 := if sj == 0 && t == 0 then gx0Gl else []
  let glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
  let nxtOpts : List Sig302 :=
    if t == aj - 1 then [sEnd]
    else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
  have hStep := foldl_wf_ext_all_lt
    (if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)).toList
    (sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      tau sStart xyOn gLC glSo1 glSo2 radX radY nxtOpts)
    (fun srcId a => srcId < a.1.size)
    (fun _ _ _ hE h => lt_of_lt_of_le h hE.nds_le)
    (fun _ _ hw hs => sectorStepSrc_302_wf_ext ht hw hs)
    (nds, trs, mp, vmp, vlist, #[], s) hInitWF hSortLt
  exact ⟨hStep.1, hStep.2.nds_le, hStep.2.nds_eq, hStep.2.trs_ext, hStep.2.vl_le, hStep.2.vl_eq, hStep.2.st_ext⟩

lemma sectorRange_wf_ext {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff : Nat}
    {tau : V302} {sStart sEnd : Sig302} {xyOn : Bool}
    {gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)}
    {k : Nat} (hk : k ≤ aj) {acc0 : SectorBuildAcc} (hWF0 : SectorAccWF 0 acc0) :
    let acc := (List.range k).foldl
      (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
        tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) acc0
    SectorAccWF k acc ∧
    acc0.1.size ≤ acc.1.size ∧
    (∀ i < acc0.1.size, acc.1.getD i default = acc0.1.getD i default) ∧
    (∃ tl, acc.2.1.toList = acc0.2.1.toList ++ tl) ∧
    acc0.2.2.2.2.1.size ≤ acc.2.2.2.2.1.size ∧
    (∀ i < acc0.2.2.2.2.1.size, acc.2.2.2.2.1.getD i default = acc0.2.2.2.2.1.getD i default) ∧
    D2BuilderStateExt acc0.2.2.2.2.2.2 acc.2.2.2.2.2.2 := by
  induction k with
  | zero => exact ⟨hWF0, le_rfl, fun _ _ => rfl, ⟨[], by simp⟩, le_rfl, fun _ _ => rfl, d2BuilderStateExt_refl _⟩
  | succ m ih =>
    have hP := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hS := sectorLayer302_wf_ext (cert := cert) (gamMeta := gamMeta) (bktGams := bktGams)
      (bkt := bkt) (eTot := eTot) (sj := sj) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
      (tau := tau) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
      (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY)
      (t := m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk) hP.1
    refine ⟨hS.1, hP.2.1.trans hS.2.1,
      fun i hi => (hS.2.2.1 i (lt_of_lt_of_le hi hP.2.1)).trans (hP.2.2.1 i hi), ?_,
      hP.2.2.2.2.1.trans hS.2.2.2.2.1,
      fun i hi => (hS.2.2.2.2.2.1 i (lt_of_lt_of_le hi hP.2.2.2.2.1)).trans (hP.2.2.2.2.2.1 i hi),
      d2BuilderStateExt_trans hP.2.2.2.2.2.2 hS.2.2.2.2.2.2⟩
    obtain ⟨t1, e1⟩ := hP.2.2.2.1; obtain ⟨t2, e2⟩ := hS.2.2.2.1
    exact ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩

def NodeKeyMatches (secTag _xyOn : Bool) (_bkt : D2Bucket) (sj : Bool) (aj : Nat)
    (vlist : Array V302) (nk : D2NdKey2) (dn : D2DagNode) : Prop :=
  let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  match dn with
  | .root => nk = ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  | .mid st =>
    nk.stepT = st.t ∧ nk.kind = 1 ∧ nk.lCur = st.lCur ∧ nk.eCur = st.eCur ∧
    nk.sig = ⟨0, st.gCur, 0, sjt, 0⟩ ∧
    nk.prevOId < vlist.size ∧ vlist.getD nk.prevOId default = outerToV302 st.prevO ∧
    nk.prevG = st.prevG ∧ nk.foG = st.firstOut.gCap ∧
    nk.foT = (if st.firstOut.isTip then 1 else 0) ∧ nk.oLeftG = 0 ∧ nk.oLeftT = 0 ∧
    nk.h3 = st.h3Cur ∧ st.firstOut.gCap ≤ 2 ∧ st.prevG ≤ 2
  | .endNode st =>
    nk.stepT = aj ∧ nk.kind = 2 ∧ nk.lCur = 0 ∧ nk.eCur = st.eCur ∧
    nk.sig = ⟨0, 0, 0, 0, 0⟩ ∧ nk.prevOId = 0 ∧ nk.prevG = 0 ∧
    nk.foG = st.firstOut.gCap ∧ nk.foT = (if st.firstOut.isTip then 1 else 0) ∧
    nk.oLeftG = st.lastOut.gCap ∧ nk.oLeftT = (if st.lastOut.isTip then 1 else 0) ∧
    nk.h3 = st.h3Cur ∧ st.firstOut.gCap ≤ 2 ∧ st.lastOut.gCap ≤ 2

lemma nodeKeyMatches_mono {secTag xyOn : Bool} {bkt : D2Bucket} {sj : Bool} {aj : Nat}
    {vl1 vl2 : Array V302} (hLe : vl1.size ≤ vl2.size)
    (hEq : ∀ i < vl1.size, vl2.getD i default = vl1.getD i default)
    {nk : D2NdKey2} {dn : D2DagNode} (h : NodeKeyMatches secTag xyOn bkt sj aj vl1 nk dn) :
    NodeKeyMatches secTag xyOn bkt sj aj vl2 nk dn := by
  cases dn with
  | root => exact h
  | endNode _ => exact h
  | mid _ =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, lt_of_lt_of_le h6 hLe, by rw [hEq _ h6, h7], h8, h9, h10, h11, h12, h13, h14, h15⟩

lemma mkOutOpt_gCap_le_two (g : Nat) (tp : Bool) : (mkOutOpt g tp).gCap ≤ 2 := by
  unfold mkOutOpt; dsimp only; omega

lemma mkOutOpt_isTip (g : Nat) (tp : Bool) :
    (mkOutOpt g tp).isTip = (if g == 0 then false else tp) := by
  unfold mkOutOpt; cases g <;> simp

lemma transMatches_of_same_atoms
    {stFin : D2BuilderState} {maps : RoleIdxMaps302} {rtb : ResolvedTid302}
    {gamMeta : Array GamMeta302} {den : Int} {hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0}
    {tr : D2RawTrans} {sp : D2SymStepSpec} (h : TransMatches stFin maps rtb gamMeta den hIlam tr sp)
    (src' dst' : Nat) :
    TransMatches stFin maps rtb gamMeta den hIlam { tr with src := src', dst := dst' } sp := h

lemma emitCand302_post {gamMeta : Array GamMeta302} {bktGams : List Nat}
    {bkt : D2Bucket} {aj t srcId lCur eCur : Nat} (ht : t < aj)
    {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size)
    (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool) :
    let acc' := emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn
      gLC radScur gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
    let stC := if t > 0 then buildSooCost302 acc.2.2.2.2.2.2 gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
      else (default, [], [], [], acc.2.2.2.2.2.2)
    ∃ dstId, dstId < acc'.1.size ∧ dstId ∈ acc'.2.2.2.2.2.1.toList ∧
      acc'.2.1.toList = acc.2.1.toList ++
        [⟨srcId, dstId, bk, (fb ++ stC.2.1).toArray, (bb ++ stC.2.2.1).toArray,
          (cb ++ stC.2.2.2.1).toArray, ieb.toArray,
          (if t > 0 then svb ++ [svOf302 acc.2.2.2.2.2.2.secTag xyOn sCur] else svb).toArray, de⟩] ∧
      (if t == aj - 1 then
        acc'.1.getD dstId default =
          ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
            if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
            oLG, oLT, acc.2.2.2.2.2.2.hasH3 && (nd.h3 || h3V || h3B)⟩
       else
        ∃ oid < acc'.2.2.2.2.1.size,
          acc'.2.2.2.2.1.getD oid default = oBlkR ∧
          acc'.1.getD dstId default =
            ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, oid, oLG,
              if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
              0, 0, nd.h3 || h3V || h3B⟩) := by
  unfold emitCand302
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  dsimp only at hWF hSrc ⊢
  have hSvs : (if t > 0 then svb ++ [svOf302 stX.secTag xyOn sCur] else svb) =
      (if t > 0 then svb ++ [svOf302 stX.secTag xyOn sCur] else svb) := rfl
  have hFs : (if t > 0 then fb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.1 else fb) =
      fb ++ (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.1 else []) := by
    by_cases htg : t > 0 <;> simp [htg]
  have hBs : (if t > 0 then bb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.1 else bb) =
      bb ++ (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.1 else []) := by
    by_cases htg : t > 0 <;> simp [htg]
  have hCs : (if t > 0 then cb ++ (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.1 else cb) =
      cb ++ (if t > 0 then (buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur).2.2.2.1 else []) := by
    by_cases htg : t > 0 <;> simp [htg]
  by_cases hLast : t == aj - 1
  · have hAjEq : aj = t + 1 := by have := beq_iff_eq.mp hLast; omega
    simp only [hLast, ↓reduceIte]
    set endK : D2NdKey2 := ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
      if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, oLG, oLT, stX.hasH3 && (nd.h3 || h3V || h3B)⟩
    have hN := internN302_fullWF hWF.mp_wf hWF.mp_fwd endK
    generalize hrN : internN302 mX nX endK = rN at hN ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩; dsimp only at hN ⊢
    refine ⟨dstId, hN.2.2.2.2.1, ?_, ?_, hN.2.2.2.2.2.1⟩
    · cases isNew with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨_, hEqN⟩ := hN.2.2.2.2.2.2.1 rfl
        have hLt0 : dstId < nX.size := by rw [← hEqN]; exact hN.2.2.2.2.1
        have hT0 : (nX.getD dstId default).stepT = t + 1 := by
          have := hN.2.2.2.2.2.1; rw [hEqN] at this; rw [this]; exact hAjEq
        exact hWF.nds_cur dstId hLt0 hT0
      | true => simp [Array.toList_push]
    · by_cases htg : t > 0 <;> simp [htg, Array.toList_push]
  · simp only [hLast, Bool.false_eq_true, ↓reduceIte]
    have hV := internV302_fullWF hWF.vmp_wf hWF.vmp_fwd oBlkR
    generalize hrV : internV302 vmX vlX oBlkR = rV at hV ⊢
    rcases rV with ⟨oid, vmY, vlY⟩; dsimp only at hV ⊢
    set midK : D2NdKey2 := ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, oid, oLG,
      if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, 0, 0, nd.h3 || h3V || h3B⟩
    have hN := internN302_fullWF hWF.mp_wf hWF.mp_fwd midK
    generalize hrN : internN302 mX nX midK = rN at hN ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩; dsimp only at hN ⊢
    refine ⟨dstId, hN.2.2.2.2.1, ?_, ?_, oid, hV.2.2.2.2.1, hV.2.2.2.2.2, hN.2.2.2.2.2.1⟩
    · cases isNew with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨_, hEqN⟩ := hN.2.2.2.2.2.2.1 rfl
        have hLt0 : dstId < nX.size := by rw [← hEqN]; exact hN.2.2.2.2.1
        have hT0 : (nX.getD dstId default).stepT = t + 1 := by
          have := hN.2.2.2.2.2.1; rw [hEqN] at this; rw [this]
        exact hWF.nds_cur dstId hLt0 hT0
      | true => simp [Array.toList_push]
    · by_cases htg : t > 0 <;> simp [htg, Array.toList_push]

def dagNodeH3 : D2DagNode → Bool
  | .root => false
  | .mid st => st.h3Cur
  | .endNode st => st.h3Cur

def stepLeftOut (sCur : D2SiteSig) : D2StepChoice → D2OutOpt
  | .c2 => mkOutOpt sCur.g sCur.isTip
  | .c4 gT => ⟨min gT 2, true⟩
  | .c6 _ _ gB => mkOutOpt gB true

def stepFirstOut (src : D2DagNode) (sNxt : D2SiteSig) (ch : D2StepChoice) : D2OutOpt :=
  match src with
  | .root => mkOutOpt (match ch with | .c2 => sNxt.g | .c4 gT => gT | .c6 _ gA _ => gA)
      (match ch with | .c2 => sNxt.isTip | .c4 _ => true | .c6 _ _ _ => true)
  | .mid st => st.firstOut
  | .endNode st => st.firstOut

def dagNodeT : D2DagNode → Nat
  | .root => 0
  | .mid st => st.t
  | .endNode _ => 0

def dagNodeH3Prop (gmm : Nat) : D2DagNode → Prop
  | .root => True
  | .mid st => st.h3Cur = true → 3 ≤ gmm
  | .endNode _ => False

def dagNodeLCur : D2DagNode → Nat
  | .root => 0
  | .mid st => st.lCur
  | .endNode _ => 0

def dagNodeECur : D2DagNode → Nat
  | .root => 0
  | .mid st => st.eCur
  | .endNode _ => 0

def dagNodePrevOV : D2DagNode → V302
  | .root => default
  | .mid st => outerToV302 st.prevO
  | .endNode _ => default

def dagNodeSCur (secTag xyOn sj : Bool) (bkt : D2Bucket) : D2DagNode → D2SiteSig
  | .root => if sj then ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩ else ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩
  | .mid st => ⟨0, st.gCur, false, if secTag then (if sj then 1 else 0) else 0, 0⟩
  | .endNode _ => ⟨0, 0, false, 0, 0⟩

lemma dagNodeSCur_pt_zero (secTag xyOn sj : Bool) (bkt : D2Bucket) (dn : D2DagNode) :
    (dagNodeSCur secTag xyOn sj bkt dn).pt = 0 := by
  cases dn with
  | root => dsimp [dagNodeSCur]; split_ifs <;> rfl
  | mid _ => rfl
  | endNode _ => rfl

def stepFanC (gc : D2BundleCert) (bi : Nat) (bkt : D2Bucket) (sj : Bool)
    (sCur : D2SiteSig) (oBlkL : D2OuterLabel) (oRG : Nat) (radSB : Bool) : D2DagNode → D2SymFanSpec
  | .root => ⟨[], [], []⟩
  | .mid st => buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 oRG)
      (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB
  | .endNode _ => ⟨[], [], []⟩

def stepPaidVerts (secTag xyOn : Bool) (sCur : D2SiteSig) (extra : List D2VertLabel) :
    D2DagNode → List D2VertLabel
  | .root => extra
  | .mid _ => extra ++ [svOf secTag xyOn sCur]
  | .endNode _ => []

def stepH3B (gmm : Nat) : D2StepChoice → Bool
  | .c2 => false
  | .c4 gT => decide (3 ≤ gmm) && decide (gmm ≤ gT)
  | .c6 _ gA gB => decide (3 ≤ gmm) && (decide (gmm ≤ gA) || decide (gmm ≤ gB))

def stepBlkProp {cert : K302FullCert} (sb : K302StrongBundle cert)
    (gc : D2BundleCert) (bi : Nat) (stFin : D2BuilderState)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sj : Bool) (t : Nat) (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice)
    (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302)
    (radSB : Bool) (oBlkL oBlkR : D2OuterLabel) (oRG oRT oLG oLT : Nat) : Prop :=
  let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
  let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags bkt
  let sjt := if secTag then (if sj then 1 else 0) else 0
  let aj := if sj then bkt.a1 else bkt.a0
  let sCur : D2SiteSig := dagNodeSCur secTag xyOn sj bkt src
  let sNxt : D2SiteSig := if t + 1 == aj then (if sj then ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩) else ⟨0, gNxt, false, sjt, 0⟩
  let lCur := dagNodeLCur src
  let sp := buildD2StepSpec gc bi bkt sj src gNxt ch
  match ch with
  | .c2 =>
    oBlkL = oBetween secTag xyOn bkt sj sCur sNxt lCur ∧
    oBlkR = oBlkL ∧ oRG = (mkOutOpt sNxt.g sNxt.isTip).gCap ∧ oRT = 0 ∧
    oLG = (mkOutOpt sCur.g sCur.isTip).gCap ∧ oLT = 0 ∧
    (let fanC := stepFanC gc bi bkt sj sCur oBlkL (mkOutOpt sNxt.g sNxt.isTip).gCap radSB src
     ∃ fb0 ieb0, List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) fb fb0 ∧
       bb = [] ∧ cb = [] ∧ List.Forall₂ (IeIdxMatches stFin) ieb ieb0 ∧ svb = [] ∧
       sp.faces = fb0 ++ fanC.faces ∧ sp.bnds = fanC.bnds ∧ sp.cutOpts = fanC.cutOpts ∧
       sp.ieKeys = ieb0 ∧ sp.paidVerts = stepPaidVerts secTag xyOn sCur [] src)
  | .c4 gT =>
    let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩
    let fanT := buildD2SooFan gc bi bkt sT oBlkL oBlkR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none
      ((( !sj && (lCur - (if 0 < t then sCur.g else 0)) == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) ||
        ( sj && (lCur - (if 0 < t then sCur.g else 0)) == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))) && !decide (0 < t ∧ 0 < sCur.g))
    oBlkL = oBetween secTag xyOn bkt sj sCur sT lCur ∧
    oBlkR = oBetween secTag xyOn bkt sj sT sNxt (lCur + gT) ∧
    oRG = min gT 2 ∧ oRT = 1 ∧ oLG = min gT 2 ∧ oLT = 1 ∧
    (let fanC := stepFanC gc bi bkt sj sCur oBlkL (min gT 2) radSB src
     ∃ fb0 ieb0, List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) fb (fb0 ++ fanT.faces) ∧
       List.Forall₂ (BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) bb fanT.bnds ∧
       List.Forall₂ (CutOptMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) cb fanT.cutOpts ∧
       List.Forall₂ (IeIdxMatches stFin) ieb ieb0 ∧ svb = [vertToV302 (svOf secTag xyOn sT)] ∧
       sp.faces = (fb0 ++ fanT.faces) ++ fanC.faces ∧ sp.bnds = fanT.bnds ++ fanC.bnds ∧ sp.cutOpts = fanT.cutOpts ++ fanC.cutOpts ∧
       sp.ieKeys = ieb0 ∧ sp.paidVerts = stepPaidVerts secTag xyOn sCur [svOf secTag xyOn sT] src)
  | .c6 _ gA gB =>
    let sA : D2SiteSig := ⟨0, gA, true, sjt, if secTag then 1 else 0⟩
    let sB : D2SiteSig := ⟨0, gB, true, sjt, if secTag then 2 else 0⟩
    let oM := oBetween secTag xyOn bkt sj sA sB (lCur + gA)
    let radBlk := (( !sj && (lCur - (if 0 < t then sCur.g else 0)) == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) ||
        ( sj && (lCur - (if 0 < t then sCur.g else 0)) == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))) && !decide (0 < t ∧ 0 < sCur.g)
    let fanA := buildD2SooFan gc bi bkt sA oBlkL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none (radBlk && decide (1 ≤ gA))
    let fanB := buildD2SooFan gc bi bkt sB oM oBlkR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none (radBlk && gA == 0 && decide (1 ≤ gB))
    oBlkL = oBetween secTag xyOn bkt sj sCur sA lCur ∧
    oBlkR = oBetween secTag xyOn bkt sj sB sNxt (lCur + gA + gB) ∧
    oRG = min gA 2 ∧ oRT = (if gA == 0 then 0 else 1) ∧ oLG = min gB 2 ∧ oLT = (if gB == 0 then 0 else 1) ∧
    (let fanC := stepFanC gc bi bkt sj sCur oBlkL (mkOutOpt gA true).gCap radSB src
     ∃ fb0 ieb0, List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) fb (fb0 ++ fanA.faces ++ fanB.faces) ∧
       List.Forall₂ (BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) bb (fanA.bnds ++ fanB.bnds) ∧
       List.Forall₂ (CutOptMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) cb (fanA.cutOpts ++ fanB.cutOpts) ∧
       List.Forall₂ (IeIdxMatches stFin) ieb ieb0 ∧ svb = [vertToV302 (svOf secTag xyOn sA), vertToV302 (svOf secTag xyOn sB)] ∧
       sp.faces = (fb0 ++ fanA.faces ++ fanB.faces) ++ fanC.faces ∧ sp.bnds = (fanA.bnds ++ fanB.bnds) ++ fanC.bnds ∧ sp.cutOpts = (fanA.cutOpts ++ fanB.cutOpts) ++ fanC.cutOpts ∧
       sp.ieKeys = ieb0 ∧ sp.paidVerts = stepPaidVerts secTag xyOn sCur [svOf secTag xyOn sA, svOf secTag xyOn sB] src)

lemma buildD2StepSpec_dst_eq
    (gc : D2BundleCert) (bi : Nat) (bkt : D2Bucket) (sj : Bool)
    (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice)
    (t : Nat) (hSrcT : dagNodeT src = t) (hNotEnd : ∀ e, src ≠ .endNode e)
    (hMidPos : ∀ st, src = .mid st → 0 < st.t) (hRootAj : src = .root → 0 < (if sj then bkt.a1 else bkt.a0) - 1 ∨ 1 = (if sj then bkt.a1 else bkt.a0))
    (hMidLt : ∀ st, src = .mid st → st.t + 1 ≠ (if sj then bkt.a1 else bkt.a0) → st.t < (if sj then bkt.a1 else bkt.a0) - 1)
    (hC4Pos : ∀ gT, ch = .c4 gT → 1 ≤ gT)
    (oBlkR : D2OuterLabel) (oLG oLT : Nat)
    (hBlkR : oBlkR = match ch with
      | .c2 => oBetween (hasSecTag gc.flags) (d2XyOn gc.flags bkt) bkt sj
          (dagNodeSCur (hasSecTag gc.flags) (d2XyOn gc.flags bkt) sj bkt src)
          (if t + 1 == (if sj then bkt.a1 else bkt.a0) then
            (if sj then ⟨if d2XyOn gc.flags bkt then 11 else 1, bkt.gX, false, 0, 0⟩
             else ⟨if d2XyOn gc.flags bkt then 12 else 1, bkt.gY, false, 0, 0⟩)
           else ⟨0, gNxt, false, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, 0⟩)
          (dagNodeLCur src)
      | .c4 gT => oBetween (hasSecTag gc.flags) (d2XyOn gc.flags bkt) bkt sj
          ⟨0, gT, true, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, 0⟩
          (if t + 1 == (if sj then bkt.a1 else bkt.a0) then
            (if sj then ⟨if d2XyOn gc.flags bkt then 11 else 1, bkt.gX, false, 0, 0⟩
             else ⟨if d2XyOn gc.flags bkt then 12 else 1, bkt.gY, false, 0, 0⟩)
           else ⟨0, gNxt, false, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, 0⟩)
          (dagNodeLCur src + gT)
      | .c6 _ gA gB => oBetween (hasSecTag gc.flags) (d2XyOn gc.flags bkt) bkt sj
          ⟨0, gB, true, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, if hasSecTag gc.flags then 2 else 0⟩
          (if t + 1 == (if sj then bkt.a1 else bkt.a0) then
            (if sj then ⟨if d2XyOn gc.flags bkt then 11 else 1, bkt.gX, false, 0, 0⟩
             else ⟨if d2XyOn gc.flags bkt then 12 else 1, bkt.gY, false, 0, 0⟩)
           else ⟨0, gNxt, false, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, 0⟩)
          (dagNodeLCur src + gA + gB))
    (hOL : (oLG, oLT) = match ch with
      | .c2 => ((mkOutOpt (dagNodeSCur (hasSecTag gc.flags) (d2XyOn gc.flags bkt) sj bkt src).g
                  (dagNodeSCur (hasSecTag gc.flags) (d2XyOn gc.flags bkt) sj bkt src).isTip).gCap, 0)
      | .c4 gT => (min gT 2, 1)
      | .c6 _ _ gB => (min gB 2, if gB == 0 then 0 else 1))
    (hOLG : oLG = (stepLeftOut (dagNodeSCur (hasSecTag gc.flags) (d2XyOn gc.flags bkt) sj bkt src) ch).gCap) :
    let aj := if sj then bkt.a1 else bkt.a0
    let sCur := dagNodeSCur (hasSecTag gc.flags) (d2XyOn gc.flags bkt) sj bkt src
    let sNxt : D2SiteSig := if t + 1 == aj then
        (if sj then ⟨if d2XyOn gc.flags bkt then 11 else 1, bkt.gX, false, 0, 0⟩
         else ⟨if d2XyOn gc.flags bkt then 12 else 1, bkt.gY, false, 0, 0⟩)
      else ⟨0, gNxt, false, if hasSecTag gc.flags then (if sj then 1 else 0) else 0, 0⟩
    let gAddV := if t < aj - 1 then gNxt else 0
    let h3V := decide (3 ≤ gc.gMinMax) && decide (t < aj - 1) && decide (gc.gMinMax ≤ gNxt)
    let h3B := stepH3B gc.gMinMax ch
    (buildD2StepSpec gc bi bkt sj src gNxt ch).dst =
      if decide (t + 1 == aj) then
        .endNode ⟨stepLeftOut sCur ch, stepFirstOut src sNxt ch, dagNodeECur src + ch.earDelta, dagNodeH3 src || h3V || h3B⟩
      else
        .mid ⟨t + 1, dagNodeLCur src + gAddV + ch.tipFanSum, dagNodeECur src + ch.earDelta, gNxt, oBlkR,
          (stepLeftOut sCur ch).gCap, stepFirstOut src sNxt ch, dagNodeH3 src || h3V || h3B⟩ := by
  intro aj sCur sNxt gAddV h3V h3B
  have hL_eq : ∀ (a : Nat), (a + 1 == if sj then bkt.a1 else bkt.a0) = true →
      ¬(a < (if sj then bkt.a1 else bkt.a0) - 1) := fun a h => by
    have := beq_iff_eq.mp h; omega
  have hL_ne : ∀ (a : Nat), (a + 1 == if sj then bkt.a1 else bkt.a0) = false →
      a + 1 ≠ if sj then bkt.a1 else bkt.a0 := fun a h he => by
    simp [he] at h
  cases src with
  | endNode e => exact (hNotEnd e rfl).elim
  | root =>
    have ht0 : t = 0 := hSrcT.symm; subst ht0
    have hRa := hRootAj rfl
    cases ch with
    | c2 =>
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (0 + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Bool.or_false,
          beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_and,
          decide_eq_false (hL_eq 0 hL)]
      · have hLf : (0 + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos : 0 < (if sj then bkt.a1 else bkt.a0) - 1 := hRa.resolve_right (hL_ne 0 hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add,
          Bool.false_or, Bool.or_false, beq_self_eq_true, Bool.not_false, Bool.and_true, hPos]
    | c4 gT =>
      have hg1 := hC4Pos gT rfl
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (0 + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.and_false,
          Bool.false_and, mkOutOpt, beq_false_of_ne (show gT ≠ 0 by omega), Bool.false_eq_true,
          decide_eq_false (hL_eq 0 hL)]
      · have hLf : (0 + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos : 0 < (if sj then bkt.a1 else bkt.a0) - 1 := hRa.resolve_right (hL_ne 0 hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_self_eq_true,
          Bool.not_false, Bool.and_true, hPos, mkOutOpt, beq_false_of_ne (show gT ≠ 0 by omega)]
    | c6 diag gA gB =>
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (0 + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.and_false,
          Bool.false_and, mkOutOpt, Bool.decide_or, decide_eq_false (hL_eq 0 hL)]
      · have hLf : (0 + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos : 0 < (if sj then bkt.a1 else bkt.a0) - 1 := hRa.resolve_right (hL_ne 0 hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_self_eq_true,
          Bool.not_false, Bool.and_true, hPos, mkOutOpt, Bool.decide_or]
  | mid st =>
    have htPos : 0 < st.t := hMidPos st rfl
    have htEq : st.t = t := hSrcT; subst htEq
    have hNe0 : (st.t == 0) = false := beq_false_of_ne (by omega)
    cases ch with
    | c2 =>
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, Nat.add_zero, Bool.or_false, hNe0,
          Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_and,
          decide_eq_false (hL_eq st.t hL)]
      · have hLf : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos := hMidLt st rfl (hL_ne st.t hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.or_false,
          hNe0, Bool.not_false, Bool.and_true, hPos]
    | c4 gT =>
      have hg1 := hC4Pos gT rfl
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, hNe0, Bool.false_eq_true, Bool.not_true,
          Bool.and_false, Bool.false_and, decide_eq_false (hL_eq st.t hL)]
      · have hLf : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos := hMidLt st rfl (hL_ne st.t hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hNe0,
          Bool.not_false, Bool.and_true, hPos]
    | c6 diag gA gB =>
      subst hBlkR
      dsimp only [buildD2StepSpec, stepLeftOut, stepFirstOut, dagNodeH3, dagNodeSCur, dagNodeLCur, dagNodeECur,
        D2StepChoice.earDelta, D2StepChoice.tipFanSum, sCur, sNxt, gAddV, h3V, h3B, stepH3B, aj]
      by_cases hL : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = true
      · simp only [hL, decide_true, ↓reduceIte, hNe0, Bool.false_eq_true, Bool.not_true,
          Bool.and_false, Bool.false_and, mkOutOpt, Bool.decide_or, decide_eq_false (hL_eq st.t hL)]
      · have hLf : (st.t + 1 == if sj then bkt.a1 else bkt.a0) = false := Bool.eq_false_iff.mpr hL
        have hPos := hMidLt st rfl (hL_ne st.t hLf)
        simp only [hLf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hNe0,
          Bool.not_false, Bool.and_true, hPos, mkOutOpt, Bool.decide_or]

set_option maxHeartbeats 350000 in
lemma emitCand302_buildSoo_and_match
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    {sj : Bool} {t srcId : Nat}
    {src : D2DagNode} {gNxt : Nat} {ch : D2StepChoice}
    {acc : SectorBuildAcc} (hWF : SectorAccWF (t + 1) acc) (hSrc : srcId < acc.1.size)
    (hSec : acc.2.2.2.2.2.2.secTag = hasSecTag cert.hd.flags)
    (hK3 : acc.2.2.2.2.2.2.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : acc.2.2.2.2.2.2.e1Flag = (cert.hd.e1f != 0))
    (hH3S : acc.2.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm))
    (hMF : acc.2.2.2.2.2.2.mFrac = M0Q)
    (hSt0H3 : dagNodeH3Prop cert.hd.gmm src)
    (hGmmEq : gc.gMinMax = cert.hd.gmm)
    (hAdm : d2StepAdmissible gc (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) sj src gNxt ch)
    (hSrcT : dagNodeT src = t)
    (hNdM : NodeKeyMatches (hasSecTag cert.hd.flags)
      (d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) sj
      (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)
      acc.2.2.2.2.1 (acc.1.getD srcId default) src)
    (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302)
    (gLC radScur : List (Nat × Rat)) (radSB : Bool)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj)
    (hRadS : radScur.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if radSB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hRadSEq : radSB =
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let sCur : D2SiteSig := dagNodeSCur (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags bkt) sj bkt src
      let lCur := dagNodeLCur src
      let lBefore := lCur - (if 0 < t then sCur.g else 0)
      ((!sj && lBefore == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) ||
       (sj && lBefore == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))) && decide (0 < t ∧ 0 < sCur.g))
    (oBlkL oBlkR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
    (hBlk : stepBlkProp sb gc bi stFin maps rtb hIlam sj t src gNxt ch fb bb cb ieb svb radSB oBlkL oBlkR oRG oRT oLG oLT)
    (hExt :
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags bkt
      let sjt := if secTag then (if sj then 1 else 0) else 0
      let aj := if sj then bkt.a1 else bkt.a0
      let sCur : D2SiteSig := dagNodeSCur secTag xyOn sj bkt src
      let sNxt : D2SiteSig := if t + 1 == aj then (if sj then ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩) else ⟨0, gNxt, false, sjt, 0⟩
      let lCur := dagNodeLCur src
      let eCur := dagNodeECur src
      let prevOV := dagNodePrevOV src
      let gAddV := if t < aj - 1 then gNxt else 0
      let h3V := decide (3 ≤ cert.hd.gmm) && decide (t < aj - 1) && decide (cert.hd.gmm ≤ gNxt)
      let h3B := stepH3B cert.hd.gmm ch
      D2BuilderStateExt
        (emitCand302 sb.gamMeta (sb.bktGams.getD bi []) bkt aj t srcId lCur eCur
          (acc.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
          acc ch.toBlockKind ch.earDelta ch.tipFanSum (outerToV302 oBlkL) (outerToV302 oBlkR)
          oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags bkt
    let sjt := if secTag then (if sj then 1 else 0) else 0
    let aj := if sj then bkt.a1 else bkt.a0
    let sCur : D2SiteSig := dagNodeSCur secTag xyOn sj bkt src
    let sNxt : D2SiteSig := if t + 1 == aj then (if sj then ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩) else ⟨0, gNxt, false, sjt, 0⟩
    let lCur := dagNodeLCur src
    let eCur := dagNodeECur src
    let prevOV := dagNodePrevOV src
    let gAddV := if t < aj - 1 then gNxt else 0
    let h3V := decide (3 ≤ cert.hd.gmm) && decide (t < aj - 1) && decide (cert.hd.gmm ≤ gNxt)
    let h3B := stepH3B cert.hd.gmm ch
    let sp := buildD2StepSpec gc bi bkt sj src gNxt ch
    let acc' := emitCand302 sb.gamMeta (sb.bktGams.getD bi []) bkt aj t srcId lCur eCur
      (acc.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
      acc ch.toBlockKind ch.earDelta ch.tipFanSum (outerToV302 oBlkL) (outerToV302 oBlkR)
      oRG oRT oLG oLT fb bb cb ieb svb h3B
    ∃ dstId tr, dstId < acc'.1.size ∧ dstId ∈ acc'.2.2.2.2.2.1.toList ∧
      acc'.2.1.toList = acc.2.1.toList ++ [tr] ∧
      tr.src = srcId ∧ tr.dst = dstId ∧
      NodeKeyMatches secTag xyOn bkt sj aj acc'.2.2.2.2.1 (acc'.1.getD dstId default) sp.dst ∧
      TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam tr sp := by
  intro bkt secTag xyOn sjt aj sCur sNxt lCur eCur prevOV gAddV h3V h3B sp acc'
  have htAj : t < aj := by
    cases src with
    | root =>
      have ht0 : t = 0 := hSrcT.symm
      dsimp only [aj, bkt]; rw [ht0]; exact hAdm.1
    | mid st => dsimp only [aj, bkt]; rw [← hSrcT]; exact hAdm.2.1
    | endNode _ => exact hAdm.elim
  have hPost := emitCand302_post (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (aj := aj) (t := t) (srcId := srcId) (lCur := lCur) (eCur := eCur)
    (nd := acc.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
    (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
    htAj hWF hSrc ch.toBlockKind ch.earDelta ch.tipFanSum (outerToV302 oBlkL) (outerToV302 oBlkR)
    oRG oRT oLG oLT fb bb cb ieb svb h3B
  obtain ⟨dstId, hDstLt, hDstMem, hTrsEq, hDstKey⟩ := hPost
  have hExtSoo : D2BuilderStateExt
      (if t > 0 then (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
        (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
        xyOn gLC none radScur).2.2.2.2 else acc.2.2.2.2.2.2) stFin := by
    have hE' := hExt
    unfold emitCand302 at hE'
    dsimp only at hE'
    have hP5 : (if t > 0 then
        (svb ++ [svOf302 acc.2.2.2.2.2.2.secTag xyOn (sigToSig302 sCur)],
         fb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
           (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
           xyOn gLC none radScur).2.1,
         bb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
           (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
           xyOn gLC none radScur).2.2.1,
         cb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
           (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
           xyOn gLC none radScur).2.2.2.1,
         (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
           (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
           xyOn gLC none radScur).2.2.2.2)
       else (svb, fb, bb, cb, acc.2.2.2.2.2.2)).2.2.2.2 =
      (if t > 0 then (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
        (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
        xyOn gLC none radScur).2.2.2.2 else acc.2.2.2.2.2.2) := by
      by_cases htg : t > 0 <;> simp [htg]
    by_cases hL : (t == aj - 1) = true
    · rw [ite_eq_left hL] at hE'; dsimp only at hE'
      by_cases htg : t > 0
      · simp only [htg, ↓reduceIte] at hE' ⊢; exact hE'
      · simp only [htg, ↓reduceIte] at hE' ⊢; exact hE'
    · rw [ite_eq_right hL] at hE'; dsimp only at hE'
      by_cases htg : t > 0
      · simp only [htg, ↓reduceIte] at hE' ⊢; exact hE'
      · simp only [htg, ↓reduceIte] at hE' ⊢; exact hE'
  have hFanC : match src with
      | .root => (if t > 0 then buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
            (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
            xyOn gLC none radScur else (default, [], [], [], acc.2.2.2.2.2.2)) = (default, [], [], [], acc.2.2.2.2.2.2)
      | .mid st =>
        let rC := buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
          (sigToSig302 sCur) (outerToV302 st.prevO) (outerToV302 oBlkL) (max 1 st.prevG) (max 1 oRG)
          xyOn gLC none radScur
        FanMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam rC.2.1 rC.2.2.1 rC.2.2.2.1
          (buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 oRG)
            (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB)
      | .endNode _ => False := by
    cases src with
    | root =>
      have ht0 : t = 0 := hSrcT.symm
      simp only [ht0, Nat.lt_irrefl, ↓reduceIte]
    | endNode _ => exact hAdm.elim
    | mid st =>
      have htPos : t > 0 := by rw [← hSrcT]; exact hAdm.1
      have hPrevG : (acc.1.getD srcId default).prevG = st.prevG := hNdM.2.2.2.2.2.2.2.1
      have hTmp := hExtSoo
      rw [ite_eq_left htPos, hPrevG] at hTmp
      have hExtMid : D2BuilderStateExt
          (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
            (sigToSig302 sCur) (outerToV302 st.prevO) (outerToV302 oBlkL) (max 1 st.prevG) (max 1 oRG)
            xyOn gLC none radScur).2.2.2.2 stFin := hTmp
      have hSoo := buildSooCost302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
        hWF.st_wf hFin hSec hK3 hE1S hMF maps rtb hIlam sCur (fun _ => rfl)
        st.prevO oBlkL (max 1 st.prevG) (max 1 oRG) gLC radScur
        (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB hGLC hRadS hExtMid
      exact hSoo.2
  let sooRes := buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sCur) prevOV (outerToV302 oBlkL) (max 1 (acc.1.getD srcId default).prevG) (max 1 oRG)
    xyOn gLC none radScur
  let p5 := if t > 0 then (svb ++ [svOf302 acc.2.2.2.2.2.2.secTag xyOn (sigToSig302 sCur)], fb ++ sooRes.2.1, bb ++ sooRes.2.2.1, cb ++ sooRes.2.2.2.1, sooRes.2.2.2.2) else (svb, fb, bb, cb, acc.2.2.2.2.2.2)
  let tr0 : D2RawTrans := ⟨srcId, dstId, ch.toBlockKind, p5.2.1.toArray, p5.2.2.1.toArray, p5.2.2.2.1.toArray, ieb.toArray, p5.1.toArray, ch.earDelta⟩
  have hTrM : TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam tr0 sp := by
    have hCore : ∀ (fbX : List D2SymFace) (bbX : List D2SymBnd) (cbX : List _) (iebX : List D2IeLabel) (svbX : List D2VertLabel)
        (fanC : D2SymFanSpec),
        (match src with | .root => fanC = ⟨[], [], []⟩ | .mid st => fanC = buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 oRG) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB | .endNode _ => False) →
        List.Forall₂ (FaceIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) fb fbX →
        List.Forall₂ (BndIdxMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) bb bbX →
        List.Forall₂ (CutOptMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam) cb cbX →
        List.Forall₂ (IeIdxMatches stFin) ieb iebX →
        svb = svbX.map vertToV302 →
        sp.faces = fbX ++ fanC.faces → sp.bnds = bbX ++ fanC.bnds → sp.cutOpts = cbX ++ fanC.cutOpts →
        sp.ieKeys = iebX →
        sp.paidVerts = (match src with | .root => svbX | .mid _ => svbX ++ [svOf secTag xyOn sCur] | .endNode _ => []) →
        TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam tr0 sp := by
      intro fbX bbX cbX iebX svbX fanC hFanCEq hFX hBX hCX hIX hSX hSpF hSpB hSpC hSpI hSpP
      cases src with
      | endNode _ => exact hAdm.elim
      | root =>
        have ht0 : t = 0 := hSrcT.symm
        subst hFanCEq
        have hF0 : tr0.fs.toList = fb := by dsimp only [tr0, p5]; rw [ht0]; simp
        have hB0 : tr0.bs.toList = bb := by dsimp only [tr0, p5]; rw [ht0]; simp
        have hC0 : tr0.cs.toList = cb := by dsimp only [tr0, p5]; rw [ht0]; simp
        have hI0 : tr0.ies.toList = ieb := by dsimp only [tr0]
        have hS0 : tr0.svsP.toList = svb := by dsimp only [tr0, p5]; rw [ht0]; simp
        exact transMatches_of_parts hFin rfl
          (by rw [hF0, hSpF]; simpa using hFX)
          (by rw [hB0, hSpB]; simpa using hBX)
          (by rw [hC0, hSpC]; simpa using hCX)
          (by rw [hI0, hSpI]; exact hIX)
          (by rw [hS0, hSpP]; exact hSX)
      | mid st =>
        have htPos : t > 0 := by rw [← hSrcT]; exact hAdm.1
        have hPrevG : (acc.1.getD srcId default).prevG = st.prevG := hNdM.2.2.2.2.2.2.2.1
        subst hFanCEq
        have hF1 : tr0.fs.toList = fb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
            (sigToSig302 sCur) (outerToV302 st.prevO) (outerToV302 oBlkL) (max 1 st.prevG) (max 1 oRG)
            xyOn gLC none radScur).2.1 := by dsimp only [tr0, p5, sooRes, prevOV, dagNodePrevOV]; rw [ite_eq_left htPos, hPrevG]
        have hB1 : tr0.bs.toList = bb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
            (sigToSig302 sCur) (outerToV302 st.prevO) (outerToV302 oBlkL) (max 1 st.prevG) (max 1 oRG)
            xyOn gLC none radScur).2.2.1 := by dsimp only [tr0, p5, sooRes, prevOV, dagNodePrevOV]; rw [ite_eq_left htPos, hPrevG]
        have hC1 : tr0.cs.toList = cb ++ (buildSooCost302 acc.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
            (sigToSig302 sCur) (outerToV302 st.prevO) (outerToV302 oBlkL) (max 1 st.prevG) (max 1 oRG)
            xyOn gLC none radScur).2.2.2.1 := by dsimp only [tr0, p5, sooRes, prevOV, dagNodePrevOV]; rw [ite_eq_left htPos, hPrevG]
        have hI1 : tr0.ies.toList = ieb := by dsimp only [tr0]
        have hS1 : tr0.svsP.toList = svb ++ [svOf302 acc.2.2.2.2.2.2.secTag xyOn (sigToSig302 sCur)] := by
          dsimp only [tr0, p5, sooRes]; rw [ite_eq_left htPos, hPrevG]
        refine transMatches_of_parts hFin rfl ?_ ?_ ?_ ?_ ?_
        · rw [hF1, hSpF]; exact forall₂_append_of hFX hFanC.1
        · rw [hB1, hSpB]; exact forall₂_append_of hBX hFanC.2.1
        · rw [hC1, hSpC]; exact forall₂_append_of hCX hFanC.2.2
        · rw [hI1, hSpI]; exact hIX
        · rw [hS1, hSpP, List.map_append, List.map_singleton, hSX, hSec]
          rw [svOf302_eq_vertToV302 secTag xyOn sCur (fun _ => rfl)]
    cases ch with
    | c2 =>
      obtain ⟨_, _, hRG, _, _, _, fb0, ieb0, hFM, hBE, hCE, hIM, hSM, hSF, hSB, hSC, hSI, hSP⟩ := hBlk
      subst hBE hCE hSM
      refine hCore fb0 [] [] ieb0 [] _ ?_ hFM List.Forall₂.nil List.Forall₂.nil hIM rfl hSF
        (by rw [hSB]; simp) (by rw [hSC]; simp) hSI (by cases src <;> exact hSP)
      cases src with
      | root => rfl
      | mid st => exact (congrArg (fun g => buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 g) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB) hRG).symm
      | endNode _ => exact hAdm.elim
    | c4 gT =>
      obtain ⟨_, _, hRG, _, _, _, fb0, ieb0, hFM, hBM, hCM, hIM, hSM, hSF, hSB, hSC, hSI, hSP⟩ := hBlk
      subst hSM
      refine hCore _ _ _ ieb0 [svOf secTag xyOn ⟨0, gT, true, sjt, 0⟩] _ ?_ hFM hBM hCM hIM rfl hSF hSB hSC hSI
        (by cases src <;> exact hSP)
      cases src with
      | root => rfl
      | mid st => exact (congrArg (fun g => buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 g) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB) hRG).symm
      | endNode _ => exact hAdm.elim
    | c6 diag gA gB =>
      obtain ⟨_, _, hRG, _, _, _, fb0, ieb0, hFM, hBM, hCM, hIM, hSM, hSF, hSB, hSC, hSI, hSP⟩ := hBlk
      subst hSM
      refine hCore _ _ _ ieb0 [svOf secTag xyOn ⟨0, gA, true, sjt, if secTag then 1 else 0⟩, svOf secTag xyOn ⟨0, gB, true, sjt, if secTag then 2 else 0⟩] _ ?_ hFM hBM hCM hIM rfl hSF hSB hSC hSI
        (by cases src <;> exact hSP)
      cases src with
      | root => rfl
      | mid st => exact (congrArg (fun g => buildD2SooFan gc bi bkt sCur st.prevO oBlkL (max 1 st.prevG) (max 1 g) (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj) none radSB) hRG).symm
      | endNode _ => exact hAdm.elim
  have hDstM : NodeKeyMatches secTag xyOn bkt sj aj acc'.2.2.2.2.1 (acc'.1.getD dstId default) sp.dst := by
    have hLastEq : (t == aj - 1) = decide (t + 1 == aj) := by
      by_cases h : t + 1 = aj
      · rw [beq_iff_eq.mpr (by omega), decide_eq_true (beq_iff_eq.mpr h)]
      · rw [beq_false_of_ne (by omega), decide_eq_false (fun hb => h (beq_iff_eq.mp hb))]
    have hEndH3Eq : (acc.2.2.2.2.2.2.hasH3 && ((acc.1.getD srcId default).h3 || h3V || h3B)) =
        ((acc.1.getD srcId default).h3 || h3V || h3B) := by
      rw [hH3S]
      by_cases hH : 3 ≤ cert.hd.gmm
      · simp [hH]
      · have hV0 : h3V = false := by simp [h3V, hH]
        have hB0 : h3B = false := by cases ch <;> simp [h3B, stepH3B, hH]
        have hC0 : (acc.1.getD srcId default).h3 = false := by
          cases src with
          | root => exact congrArg D2NdKey2.h3 hNdM
          | endNode _ => exact hAdm.elim
          | mid st =>
            have hH3m : (acc.1.getD srcId default).h3 = st.h3Cur := hNdM.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [hH3m]
            cases hs : st.h3Cur with
            | false => rfl
            | true => exact (hH (hSt0H3 hs)).elim
        rw [decide_eq_false hH, hV0, hB0, hC0]; rfl
    have hSrcH3 : (acc.1.getD srcId default).h3 = dagNodeH3 src := by
      cases src with
      | root => exact congrArg D2NdKey2.h3 hNdM
      | mid st => exact hNdM.2.2.2.2.2.2.2.2.2.2.2.2.1
      | endNode _ => exact hAdm.elim
    have hFoEq : (if t == 0 then oRG else (acc.1.getD srcId default).foG) = (stepFirstOut src sNxt ch).gCap ∧
        (if t == 0 then oRT else (acc.1.getD srcId default).foT) = (if (stepFirstOut src sNxt ch).isTip then 1 else 0) := by
      cases src with
      | endNode _ => exact hAdm.elim
      | root =>
        have ht0 : t = 0 := hSrcT.symm
        subst ht0
        simp only [stepFirstOut, beq_self_eq_true, ↓reduceIte]
        cases ch with
        | c2 =>
          have hSnTp : sNxt.isTip = false := by dsimp [sNxt]; split_ifs <;> rfl
          exact ⟨hBlk.2.2.1, by simp only [hBlk.2.2.2.1, mkOutOpt_isTip, hSnTp]; cases sNxt.g == 0 <;> rfl⟩
        | c4 gT =>
          have hg1 : 1 ≤ gT := hAdm.2.2.1.2.1
          exact ⟨by simp only [hBlk.2.2.1]; simp [mkOutOpt, show gT ≠ 0 by omega],
                 by simp only [hBlk.2.2.2.1, mkOutOpt_isTip]; simp [show gT ≠ 0 by omega]⟩
        | c6 _ gA _ =>
          exact ⟨by simp only [hBlk.2.2.1]; simp [mkOutOpt],
                 by simp only [hBlk.2.2.2.1, mkOutOpt_isTip]; cases gA <;> simp⟩
      | mid st =>
        have htPos : 0 < t := by rw [← hSrcT]; exact hAdm.1
        have ht0 : (t == 0) = false := beq_false_of_ne (Nat.ne_of_gt htPos)
        dsimp only [stepFirstOut]; rw [ite_eq_right (by simp [ht0]), ite_eq_right (by simp [ht0])]
        exact ⟨hNdM.2.2.2.2.2.2.2.2.1, hNdM.2.2.2.2.2.2.2.2.2.1⟩
    have hLGLe : oLG ≤ 2 ∧ oRG ≤ 2 := by
      cases ch with
      | c2 => exact ⟨hBlk.2.2.2.2.1 ▸ mkOutOpt_gCap_le_two _ _, hBlk.2.2.1 ▸ mkOutOpt_gCap_le_two _ _⟩
      | c4 gT => exact ⟨by rw [hBlk.2.2.2.2.1]; omega, by rw [hBlk.2.2.1]; omega⟩
      | c6 _ gA gB => exact ⟨by rw [hBlk.2.2.2.2.1]; omega, by rw [hBlk.2.2.1]; omega⟩
    have hFoLe : (stepFirstOut src sNxt ch).gCap ≤ 2 := by
      cases src with
      | root => exact mkOutOpt_gCap_le_two _ _
      | mid st => exact hNdM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | endNode _ => exact hAdm.elim
    have hLeftEq : oLG = (stepLeftOut sCur ch).gCap ∧ oLT = (if (stepLeftOut sCur ch).isTip then 1 else 0) := by
      cases ch with
      | c2 =>
        have hScTp : sCur.isTip = false := by
          dsimp only [sCur]; cases src with
          | root => cases sj <;> rfl
          | mid _ => rfl
          | endNode _ => exact hAdm.elim
        exact ⟨hBlk.2.2.2.2.1, by dsimp only [stepLeftOut]; simp only [hBlk.2.2.2.2.2.1, mkOutOpt_isTip, hScTp]; cases sCur.g == 0 <;> rfl⟩
      | c4 gT => exact ⟨hBlk.2.2.2.2.1, by dsimp only [stepLeftOut]; rw [hBlk.2.2.2.2.2.1]; simp⟩
      | c6 _ _ gB => exact ⟨hBlk.2.2.2.2.1, by simp only [stepLeftOut, hBlk.2.2.2.2.2.1, mkOutOpt_isTip]; cases gB <;> simp⟩
    have hDST : sp.dst = if decide (t + 1 == aj) then
        .endNode ⟨stepLeftOut sCur ch, stepFirstOut src sNxt ch, eCur + ch.earDelta, dagNodeH3 src || h3V || h3B⟩
      else
        .mid ⟨t + 1, lCur + gAddV + ch.tipFanSum, eCur + ch.earDelta, gNxt, oBlkR,
          (stepLeftOut sCur ch).gCap, stepFirstOut src sNxt ch, dagNodeH3 src || h3V || h3B⟩ := by
      have h := buildD2StepSpec_dst_eq gc bi bkt sj src gNxt ch t hSrcT
        (fun e he => by rw [he] at hAdm; exact hAdm.elim)
        (fun st hs => by rw [hs] at hAdm; exact hAdm.1)
        (fun hr => by
          rw [hr] at hAdm; have h := hAdm.1
          by_cases h1 : (if sj then bkt.a1 else bkt.a0) = 1
          · exact Or.inr h1.symm
          · exact Or.inl (Nat.lt_sub_of_add_lt (by omega)))
        (fun st hs hne => by
          rw [hs] at hAdm; have h := hAdm.2.1
          exact Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h) hne))
        (fun gT hc => by
          subst hc; cases hw : src with
          | endNode _ => rw [hw] at hAdm; exact hAdm.elim
          | root => rw [hw] at hAdm; exact hAdm.2.2.1.2.1
          | mid _ => rw [hw] at hAdm; exact hAdm.2.2.2.2.1.2.1)
        oBlkR oLG oLT
        (by
          cases ch with
          | c2 => simpa only [hFlags] using hBlk.2.1.trans hBlk.1
          | c4 _ => simpa only [hFlags] using hBlk.2.1
          | c6 _ _ _ => simpa only [hFlags] using hBlk.2.1)
        (by
          cases ch with
          | c2 => simpa only [hFlags] using Prod.ext hBlk.2.2.2.2.1 hBlk.2.2.2.2.2.1
          | c4 _ => simpa only [hFlags] using Prod.ext hBlk.2.2.2.2.1 hBlk.2.2.2.2.2.1
          | c6 _ _ _ => simpa only [hFlags] using Prod.ext hBlk.2.2.2.2.1 hBlk.2.2.2.2.2.1)
        (by simpa only [hFlags] using hLeftEq.1)
      simpa only [sp, sCur, sNxt, lCur, eCur, gAddV, h3V, h3B, aj, xyOn, secTag, sjt, hFlags, hGmmEq] using h
    rw [hDST]
    by_cases hL : t == aj - 1
    · have hL' : decide (t + 1 == aj) = true := hLastEq ▸ hL
      simp only [hL, hL', ↓reduceIte] at hDstKey ⊢
      rw [hDstKey, hEndH3Eq, hSrcH3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFoEq.1, hFoEq.2, hLeftEq.1, hLeftEq.2, rfl, hFoLe, hLeftEq.1 ▸ hLGLe.1⟩
    · have hL' : decide (t + 1 == aj) = false := by rw [← hLastEq]; exact Bool.eq_false_iff.mpr hL
      simp only [hL, hL', Bool.false_eq_true, ↓reduceIte] at hDstKey ⊢
      obtain ⟨oid, hOidLt, hOidEq, hKeyEq⟩ := hDstKey
      have hSnEq : sigToSig302 sNxt = ⟨0, gNxt, 0, sjt, 0⟩ := by
        have hNe : (t + 1 == aj) = false := by
          cases hB : (t + 1 == aj) with | false => rfl | true => simp [hB] at hL'
        dsimp only [sNxt, sigToSig302]; rw [hNe]; rfl
      rw [hKeyEq, hSrcH3]
      exact ⟨rfl, rfl, rfl, rfl, hSnEq, hOidLt, hOidEq, hLeftEq.1, hFoEq.1, hFoEq.2, rfl, rfl, rfl, hFoLe, hLeftEq.1 ▸ hLGLe.1⟩
  have hTrsEq' : acc'.2.1.toList = acc.2.1.toList ++ [tr0] := by
    by_cases ht : t > 0
    · simp only [ht, ↓reduceIte, tr0, p5, sooRes] at hTrsEq ⊢; exact hTrsEq
    · simp only [ht, ↓reduceIte, tr0, p5] at hTrsEq ⊢; simpa only [List.append_nil] using hTrsEq
  exact ⟨dstId, tr0, hDstLt, hDstMem, hTrsEq', rfl, rfl, hDstM, hTrM⟩

lemma pruneSector302_exact_path
    {ndsRaw : Array D2NdKey2} {trsRaw : Array D2RawTrans} {endIdsRaw : Array Nat}
    {pathRaw : List D2RawTrans} {endIdRaw : Nat}
    (hNdsPos : 0 < ndsRaw.size)
    (hTrsLt : ∀ tr ∈ trsRaw.toList, tr.src < ndsRaw.size ∧ tr.dst < ndsRaw.size)
    (hEndLt : ∀ eid ∈ endIdsRaw.toList, eid < ndsRaw.size)
    (hSub : IsSubseq pathRaw trsRaw.toList)
    (hEndMem : endIdRaw ∈ endIdsRaw.toList)
    (hWalk : pathRaw.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endIdRaw) :
    let (keepNds, keepTrs, keepEnds) := pruneSector302 ndsRaw trsRaw endIdsRaw
    ∃ (path : List D2RawTrans) (endId : Nat),
      IsSubseq path keepTrs.toList ∧
      path.length = pathRaw.length ∧
      endId ∈ keepEnds.toList ∧
      endId < keepNds.size ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId ∧
      keepNds.getD endId default = ndsRaw.getD endIdRaw default ∧
      (∀ r (_hr : r < pathRaw.length),
        let tr := path.getD r default
        let trR := pathRaw.getD r default
        tr.bk = trR.bk ∧ tr.fs = trR.fs ∧ tr.bs = trR.bs ∧ tr.cs = trR.cs ∧
        tr.ies = trR.ies ∧ tr.svsP = trR.svsP ∧ tr.de = trR.de) := by
  unfold pruneSector302; dsimp only
  set canEnd0 := endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false)
  set canEnd := trsRaw.toList.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) canEnd0
  have hSetMono : ∀ (ce : Array Bool) (i j : Nat), ce.getD i false = true → (ce.set! j true).getD i false = true := by
    intro ce i j hi
    by_cases hLt : i < ce.size
    · by_cases hEq : i = j
      · subst hEq; simp [Array.set!_eq_setIfInBounds, Array.getD, hLt]
      · simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hLt, ↓reduceDIte] at hi ⊢
        change (ce.setIfInBounds j true)[i]'(by simp [hLt]) = true
        rw [Array.getElem_setIfInBounds_ne hLt (Ne.symm hEq)]; exact hi
    · rw [Array.getD, dite_eq_right hLt] at hi; cases hi
  have hCe0 : canEnd0.size = ndsRaw.size ∧ ∀ eid ∈ endIdsRaw.toList, canEnd0.getD eid false = true := by
    have hF : ∀ (xs : List Nat) (ce : Array Bool), ce.size = ndsRaw.size →
        (∀ y ∈ xs, y < ndsRaw.size) →
        let ce' := xs.foldl (fun ce eid => ce.set! eid true) ce
        ce'.size = ndsRaw.size ∧ (∀ i, ce.getD i false = true → ce'.getD i false = true) ∧
        (∀ y ∈ xs, ce'.getD y false = true) := by
      intro xs; induction xs with
      | nil => intro ce hsz _; exact ⟨hsz, fun _ h => h, fun _ h => by cases h⟩
      | cons x rest ih =>
        intro ce hsz hlt
        have h1 := ih (ce.set! x true) (by simp [hsz]) (fun y hy => hlt y (List.mem_cons_of_mem x hy))
        refine ⟨h1.1, fun i hi => h1.2.1 i (hSetMono ce i x hi), fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hR
        · exact h1.2.1 y (by
            have hxLt : y < ce.size := by rw [hsz]; exact hlt y List.mem_cons_self
            simp [Array.set!_eq_setIfInBounds, Array.getD, hxLt])
        · exact h1.2.2 y hR
    have h := hF endIdsRaw.toList (Array.replicate ndsRaw.size false) (by simp) hEndLt
    dsimp only [canEnd0]; rw [← Array.foldl_toList]; exact ⟨h.1, h.2.2⟩
  have hCeProp : ∀ (trs : List D2RawTrans) (ce : Array Bool), ce.size = ndsRaw.size →
      (∀ tr ∈ trs, tr.src < ndsRaw.size) →
      let ce' := trs.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce
      ce'.size = ndsRaw.size ∧ (∀ i, ce.getD i false = true → ce'.getD i false = true) ∧
      (∀ (p : List D2RawTrans) (s e : Nat), IsSubseq p trs →
        p.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some s) = some e →
        ce.getD e false = true →
        ce'.getD s false = true ∧ (∀ tr ∈ p, ce'.getD tr.src false = true ∧ ce'.getD tr.dst false = true)) := by
    intro trs; induction trs with
    | nil =>
      intro ce hsz _
      refine ⟨hsz, fun _ h => h, fun p s e hp hW he => ?_⟩
      cases hp; simp at hW; subst hW; exact ⟨he, fun _ h => by cases h⟩
    | cons tr rest ih =>
      intro ce hsz hlt
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hR := ih ce hsz (fun x hx => hlt x (List.mem_cons_of_mem tr hx))
      set ce1 := rest.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce
      have hStepM : ∀ i, ce1.getD i false = true → (if ce1.getD tr.dst false then ce1.set! tr.src true else ce1).getD i false = true := by
        intro i hi; split_ifs; exact hSetMono ce1 i tr.src hi; exact hi
      refine ⟨by split_ifs <;> simp [hR.1], fun i hi => hStepM i (hR.2.1 i hi), fun p s e hp hW he => ?_⟩
      cases hp with
      | nil =>
        cases hW; exact ⟨hStepM s (hR.2.1 s he), fun _ h => by cases h⟩
      | skip hp' =>
        have h1 := hR.2.2 p s e hp' hW he
        exact ⟨hStepM s h1.1, fun x hx => ⟨hStepM x.src (h1.2 x hx).1, hStepM x.dst (h1.2 x hx).2⟩⟩
      | cons hp' =>
        simp only [List.foldl_cons] at hW
        by_cases hEq : s = tr.src
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte] at hW
          have h1 := hR.2.2 _ tr.dst e hp' hW he
          have hDst : ce1.getD tr.dst false = true := h1.1
          have hSrc' : (if ce1.getD tr.dst false then ce1.set! tr.src true else ce1).getD tr.src false = true := by
            simp only [hDst, ↓reduceIte]
            have hSLt : tr.src < ce1.size := by rw [hR.1]; exact hlt tr List.mem_cons_self
            simp [Array.set!_eq_setIfInBounds, Array.getD, hSLt]
          exact ⟨hSrc', fun x hx => by
            rcases List.mem_cons.mp hx with hXEq | hX
            · rw [hXEq]; exact ⟨hSrc', hStepM tr.dst hDst⟩
            · exact ⟨hStepM x.src (h1.2 x hX).1, hStepM x.dst (h1.2 x hX).2⟩⟩
        · have hB : (some s == some tr.src) = false := by simp [hEq]
          rw [hB] at hW; simp only [Bool.false_eq_true, ↓reduceIte] at hW
          have hNone : ∀ (xs : List D2RawTrans), xs.foldl (fun cur t => if cur == some t.src then some t.dst else none) none = none := by
            intro xs; induction xs with | nil => rfl | cons _ _ ih' => simpa using ih'
          rw [hNone] at hW; cases hW
  have hCe := hCeProp trsRaw.toList canEnd0 hCe0.1 (fun tr htr => (hTrsLt tr htr).1)
  have hEndCe : canEnd.getD endIdRaw false = true := hCe.2.1 endIdRaw (hCe0.2 endIdRaw hEndMem)
  obtain ⟨hZeroCe, hPathCe⟩ := hCe.2.2 pathRaw 0 endIdRaw hSub hWalk (hCe0.2 endIdRaw hEndMem)
  have hMapLoop : ∀ (k : Nat), k ≤ ndsRaw.size →
      let p := (List.range k).foldl (fun (mp, kn) i =>
        if canEnd.getD i false then (mp.set! i kn.size, kn.push (ndsRaw.getD i default)) else (mp, kn))
        (Array.replicate ndsRaw.size 0, #[])
      p.1.size = ndsRaw.size ∧
      (∀ i < k, canEnd.getD i false = true →
        p.1.getD i 0 < p.2.size ∧ p.2.getD (p.1.getD i 0) default = ndsRaw.getD i default) ∧
      (0 < k → canEnd.getD 0 false = true → p.1.getD 0 0 = 0) := by
    intro k; induction k with
    | zero => intro _; exact ⟨by simp, fun _ h => by omega, fun h => by omega⟩
    | succ m ih =>
      intro hm; have hR := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hP : (List.range m).foldl _ _ = p at hR ⊢
      rcases p with ⟨mp, kn⟩; dsimp only at hR ⊢
      cases hcm : canEnd.getD m false with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hR.1, fun i hi hci => hR.2.1 i (by by_cases he : i = m; subst he; rw [hcm] at hci; cases hci; omega) hci,
          fun _ h0 => by cases m with | zero => simp [h0] at hcm | succ m' => exact hR.2.2 (by omega) h0⟩
      | true =>
        simp only [↓reduceIte]
        refine ⟨by simp [hR.1], ?_, ?_⟩
        · intro i hi hci
          by_cases him : i = m
          · subst him
            have hGet : (mp.set! i kn.size).getD i 0 = kn.size := by
              simp [Array.set!_eq_setIfInBounds, Array.getD, hR.1, show i < ndsRaw.size by omega]
            rw [hGet]; exact ⟨by simp, by rw [array_getD_push_eq]⟩
          · have hLt : i < m := by omega
            have hGet : (mp.set! m kn.size).getD i 0 = mp.getD i 0 := by
              have hILt : i < mp.size := by rw [hR.1]; omega
              simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hILt, ↓reduceDIte]
              exact Array.getElem_setIfInBounds_ne hILt (Ne.symm him)
            rw [hGet]
            have hO := hR.2.1 i hLt hci
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hO.1, by rw [array_getD_push_le _ _ _ hO.1, hO.2]⟩
        · intro _ h0
          cases m with
          | zero =>
            simp only [List.range_zero, List.foldl_nil, Prod.mk.injEq] at hP
            rcases hP with ⟨rfl, rfl⟩
            simp [Array.set!_eq_setIfInBounds, Array.getD, show 0 < ndsRaw.size by omega]
          | succ m' =>
            have hGet : (mp.set! (m' + 1) kn.size).getD 0 0 = mp.getD 0 0 := by
              have h0Lt : 0 < mp.size := by rw [hR.1]; omega
              simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, h0Lt, ↓reduceDIte]
              exact Array.getElem_setIfInBounds_ne h0Lt (by omega)
            rw [hGet]; exact hR.2.2 (by omega) h0
  have hM := hMapLoop ndsRaw.size le_rfl
  set mapPair := (List.range ndsRaw.size).foldl (fun (mp, kn) i =>
    if canEnd.getD i false then (mp.set! i kn.size, kn.push (ndsRaw.getD i default)) else (mp, kn))
    (Array.replicate ndsRaw.size 0, #[])
  set oldToNew := mapPair.1; set keepNds := mapPair.2
  have hMap0 : oldToNew.getD 0 0 = 0 := hM.2.2 hNdsPos hZeroCe
  have hKeptEnd : oldToNew.getD endIdRaw 0 ∈ (endIdsRaw.foldl (fun acc eid =>
      if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]).toList := by
    have hF : ∀ (xs : List Nat) (acc : Array Nat),
        let acc' := xs.foldl (fun acc eid => if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) acc
        (∀ x ∈ acc.toList, x ∈ acc'.toList) ∧
        (∀ eid ∈ xs, canEnd.getD eid false = true → oldToNew.getD eid 0 ∈ acc'.toList) := by
      intro xs; induction xs with
      | nil => intro acc; exact ⟨fun _ h => h, fun _ h => by cases h⟩
      | cons x rest ih =>
        intro acc; simp only [List.foldl_cons]
        have h1 := ih (if canEnd.getD x false then acc.push (oldToNew.getD x 0) else acc)
        refine ⟨fun y hy => h1.1 y (by split_ifs; simp [Array.toList_push, hy]; exact hy), fun eid heid hce => ?_⟩
        rcases List.mem_cons.mp heid with rfl | hR
        · exact h1.1 _ (by simp [hce, Array.toList_push])
        · exact h1.2 eid hR hce
    rw [← Array.foldl_toList]; exact (hF endIdsRaw.toList #[]).2 endIdRaw hEndMem hEndCe
  have hKeepTrsSub : ∀ (trs p : List D2RawTrans) (acc : Array D2RawTrans),
      IsSubseq p trs → (∀ tr ∈ p, canEnd.getD tr.src false = true ∧ canEnd.getD tr.dst false = true) →
      IsSubseq (p.map fun tr => { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 })
        (trs.foldl (fun acc tr =>
          if canEnd.getD tr.src false && canEnd.getD tr.dst false then
            acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
          else acc) acc).toList := by
    intro trs; induction trs with
    | nil =>
      intro p acc hp _; cases hp
      exact isSubseq_nil_l _
    | cons tr rest ih =>
      intro p acc hp hce
      simp only [List.foldl_cons]
      cases hp with
      | nil => exact isSubseq_nil_l _
      | skip hp' => exact ih p _ hp' hce
      | cons hp' =>
        have hTrC := hce tr List.mem_cons_self
        have hC : (canEnd.getD tr.src false && canEnd.getD tr.dst false) = true := by simp [hTrC.1, hTrC.2]
        simp only [hC, ↓reduceIte, List.map_cons]
        have hFrom : ∀ (xs p' : List D2RawTrans) (a : Array D2RawTrans),
            IsSubseq p' xs → (∀ x ∈ p', canEnd.getD x.src false = true ∧ canEnd.getD x.dst false = true) →
            IsSubseq (a.toList ++ p'.map fun x => { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 })
              (xs.foldl (fun acc t =>
                if canEnd.getD t.src false && canEnd.getD t.dst false then
                  acc.push { t with src := oldToNew.getD t.src 0, dst := oldToNew.getD t.dst 0 }
                else acc) a).toList := by
          intro xs; induction xs with
          | nil =>
            intro p' a hp' _
            cases hp' with
            | nil =>
              simp only [List.map_nil, List.append_nil, List.foldl_nil]
              induction a.toList with | nil => exact .nil _ | cons _ _ ih' => exact .cons ih'
          | cons x r ih' =>
            intro p' a hp' hce'; simp only [List.foldl_cons]
            cases hp' with
            | nil =>
              simp only [List.map_nil, List.append_nil]
              split_ifs
              · exact isSubseq_trans_l (ys := (a.push { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 }).toList)
                  (by rw [Array.toList_push]; exact isSubseq_append_right_l _ _)
                  (by simpa using ih' [] (a.push { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 }) (.nil _) (fun _ h => by cases h))
              · simpa using ih' [] a (.nil _) (fun _ h => by cases h)
            | skip hp'' =>
              split_ifs
              · have hStep := ih' p' (a.push { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 }) hp'' hce'
                let tailM := p'.map fun t => { t with src := oldToNew.getD t.src 0, dst := oldToNew.getD t.dst 0 }
                have hDrop : IsSubseq (a.toList ++ tailM)
                    ((a.push { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 }).toList ++ tailM) := by
                  rw [Array.toList_push, List.append_assoc]
                  induction a.toList with
                  | nil => exact .skip (by induction tailM with | nil => exact .nil _ | cons _ _ ihz => exact .cons ihz)
                  | cons _ _ ihz => exact .cons ihz
                exact isSubseq_trans_l hDrop hStep
              · exact ih' p' a hp'' hce'
            | cons hp'' =>
              have hXC := hce' x List.mem_cons_self
              simp only [hXC.1, hXC.2, Bool.and_self, ↓reduceIte, List.map_cons]
              have hStep := ih' _ (a.push { x with src := oldToNew.getD x.src 0, dst := oldToNew.getD x.dst 0 }) hp''
                (fun y hy => hce' y (List.mem_cons_of_mem x hy))
              simpa [Array.toList_push, List.append_assoc] using hStep
        have hRes := hFrom rest _ (acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }) hp'
          (fun x hx => hce x (List.mem_cons_of_mem tr hx))
        have hDropA : ∀ (xs ys : List D2RawTrans), IsSubseq ys (xs ++ ys) := by
          intro xs ys; induction xs with
          | nil => induction ys with | nil => exact .nil _ | cons _ _ ihz => exact .cons ihz
          | cons _ _ ihz => exact .skip ihz
        exact isSubseq_trans_l (hDropA acc.toList _) (by simpa [Array.toList_push, List.append_assoc] using hRes)
  have hMapWalk : ∀ (p : List D2RawTrans) (s e : Nat),
      p.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some s) = some e →
      (p.map fun tr => { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }).foldl
        (fun cur tr => if cur == some tr.src then some tr.dst else none) (some (oldToNew.getD s 0)) =
      some (oldToNew.getD e 0) := by
    intro p; induction p with
    | nil => intro s e h; simp at h; subst h; simp
    | cons tr rest ih =>
      intro s e h; simp only [List.foldl_cons, List.map_cons] at h ⊢
      by_cases hEq : s = tr.src
      · subst hEq; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢; exact ih tr.dst e h
      · have hB : (some s == some tr.src) = false := by simp [hEq]
        rw [hB] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hN : ∀ (xs : List D2RawTrans), xs.foldl (fun cur t => if cur == some t.src then some t.dst else none) none = none := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih' => simpa using ih'
        rw [hN] at h; cases h
  have hEndM := hM.2.1 endIdRaw (hEndLt endIdRaw hEndMem) hEndCe
  refine ⟨pathRaw.map fun tr => { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 },
    oldToNew.getD endIdRaw 0, ?_, by simp, hKeptEnd, hEndM.1, ?_, hEndM.2, ?_⟩
  · rw [← Array.foldl_toList]; exact hKeepTrsSub trsRaw.toList pathRaw #[] hSub hPathCe
  · have hW' := hMapWalk pathRaw 0 endIdRaw hWalk; rwa [hMap0] at hW'
  · intro r hr
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getD_eq_getElem _ _ hr]
    simp

lemma foldl_find_hit_ext {α : Type} {curT : Nat} {stFin : D2BuilderState}
    (xs : List α) (f : SectorBuildAcc → α → SectorBuildAcc)
    (P : α → SectorBuildAcc → Prop)
    (hMonoP : ∀ x a1 a2, SectorAccExt a1 a2 → P x a1 → P x a2)
    (hStep : ∀ acc x, SectorAccWF curT acc → P x acc →
      SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    {x0 : α} (hx0 : x0 ∈ xs) (Q : SectorBuildAcc → Prop)
    (hMonoQ : ∀ a1 a2, SectorAccExt a1 a2 → Q a1 → Q a2)
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0)
    (hAll : ∀ x ∈ xs, P x acc0)
    (hFin : D2BuilderStateExt (xs.foldl f acc0).2.2.2.2.2.2 stFin)
    (hHit : ∀ acc, SectorAccWF curT acc → SectorAccExt acc0 acc → P x0 acc →
      D2BuilderStateExt (f acc x0).2.2.2.2.2.2 stFin → Q (f acc x0)) :
    Q (xs.foldl f acc0) := by
  have hGo : ∀ (ys : List α) (a : SectorBuildAcc),
      SectorAccWF curT a → SectorAccExt acc0 a → (∀ x ∈ ys, P x a) → x0 ∈ ys →
      D2BuilderStateExt (ys.foldl f a).2.2.2.2.2.2 stFin → Q (ys.foldl f a) := by
    intro ys; induction ys with
    | nil => intro _ _ _ _ hx; cases hx
    | cons x rest ih =>
      intro a ha hE0 hAllY hxY hFinY
      have h1 := hStep a x ha (hAllY x List.mem_cons_self)
      have hAllR : ∀ y ∈ rest, P y (f a x) :=
        fun y hy => hMonoP y _ _ h1.2 (hAllY y (List.mem_cons_of_mem x hy))
      have hTail := foldl_wf_ext_all_lt rest f P hMonoP hStep (f a x) h1.1 hAllR
      rcases List.mem_cons.mp hxY with hEq | hR
      · subst hEq
        exact hMonoQ _ _ hTail.2 (hHit a ha hE0 (hAllY x0 List.mem_cons_self)
          (d2BuilderStateExt_trans hTail.2.st_ext hFinY))
      · exact ih (f a x) h1.1 (sectorAccExt_trans hE0 h1.2) hAllR hR hFinY
  exact hGo xs acc0 hWF (sectorAccExt_refl acc0) hAll hx0 hFin

lemma foldl_find_hit_src_ext {α : Type} {curT srcId : Nat} {stFin : D2BuilderState}
    (xs : List α) (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorAccWF curT acc → srcId < acc.1.size →
      SectorAccWF curT (f acc x) ∧ SectorAccExt acc (f acc x))
    {x0 : α} (hx0 : x0 ∈ xs) (Q : SectorBuildAcc → Prop)
    (hMonoQ : ∀ a1 a2, SectorAccExt a1 a2 → Q a1 → Q a2)
    (acc0 : SectorBuildAcc) (hWF : SectorAccWF curT acc0) (hSrc : srcId < acc0.1.size)
    (hFin : D2BuilderStateExt (xs.foldl f acc0).2.2.2.2.2.2 stFin)
    (hHit : ∀ acc, SectorAccWF curT acc → SectorAccExt acc0 acc → srcId < acc.1.size →
      D2BuilderStateExt (f acc x0).2.2.2.2.2.2 stFin → Q (f acc x0)) :
    Q (xs.foldl f acc0) :=
  foldl_find_hit_ext xs f (fun _ a => srcId < a.1.size)
    (fun _ _ _ hE h => lt_of_lt_of_le h hE.nds_le)
    hStep hx0 Q hMonoQ acc0 hWF (fun _ _ => hSrc) hFin hHit

lemma sectorStepC6Dg_exact_branch
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hTie : st0.tieC6Ie = hasTieC6Ie cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0))
    (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    {sj xyOn : Bool} {m aj srcId lCur eCur : Nat} (hmLtAj : m < aj)
    (hAjEq : aj = if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1
                      else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)
    (hXyEq : xyOn = d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
    {nd : D2NdKey2} {srcNode : D2DagNode} {gNxt : Nat}
    (hNotEnd : ∀ e, srcNode ≠ .endNode e)
    (hMidPos : ∀ st, srcNode = .mid st → 0 < st.t)
    (hSrcT : dagNodeT srcNode = m)
    {sCur sNxt : D2SiteSig} (hPt1 : sCur.isTip = false → sCur.pt = 0) (hPt2 : sNxt.isTip = false → sNxt.pt = 0)
    (hSCurEq : sCur = dagNodeSCur (hasSecTag cert.hd.flags) xyOn sj
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) srcNode)
    (hSNxtEq : sNxt = if m + 1 == aj then
        (if sj then ⟨if xyOn then 11 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX, false, 0, 0⟩
         else ⟨if xyOn then 12 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY, false, 0, 0⟩)
      else ⟨0, gNxt, false, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩)
    (hLCurEq : lCur = dagNodeLCur srcNode)
    {prevOV : V302} {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {radSB radBlkB : Bool}
    {gAddV : Nat} {h3V : Bool} (hGAddV : gAddV = if m < aj - 1 then (sigToSig302 sNxt).g else 0)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && m == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && decide (m + 1 == aj) && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0)
    (hRadB : radBlk.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if radBlkB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hRadBEq : radBlkB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       !decide (0 < m ∧ 0 < sCur.g)))
    (hRadSEq : radSB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       decide (0 < m ∧ 0 < sCur.g)))
    {diag : Bool} {gA gB : Nat}
    {accB accY : SectorBuildAcc} (hWFY : SectorAccWF (m + 1) accY)
    (hEBY : SectorAccExt accB accY) (hStExtY : D2BuilderStateExt st0 accY.2.2.2.2.2.2)
    (hSrcY : srcId < accY.1.size)
    {h3C6 : Bool} (h3C6Eq : h3C6 = stepH3B cert.hd.gmm (.c6 diag gA gB))
    {Q : SectorBuildAcc → Prop}
    (hEmitQ : ∀ (a : SectorBuildAcc), SectorAccWF (m + 1) a → SectorAccExt accB a →
      ∀ (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
        (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
      stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt (.c6 diag gA gB) fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
      h3B = stepH3B cert.hd.gmm (.c6 diag gA gB) →
      D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
      Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B))
    (hExtY :
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let secTag := hasSecTag cert.hd.flags
      let sjt := if secTag then (if sj then 1 else 0) else 0
      let sA : D2SiteSig := ⟨0, gA, true, sjt, if secTag then 1 else 0⟩
      let sB : D2SiteSig := ⟨0, gB, true, sjt, if secTag then 2 else 0⟩
      let oL := oBetween secTag xyOn bkt sj sCur sA lCur
      let oM := oBetween secTag xyOn bkt sj sA sB (lCur + gA)
      let oR := oBetween secTag xyOn bkt sj sB sNxt (lCur + gA + gB)
      D2BuilderStateExt (sectorStepC6Dg_302 sb.gamMeta (sb.bktGams.getD bi []) bkt (if sj then 1 else 0) aj m srcId lCur eCur
        (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        gAddV h3V gA gB (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) h3C6 accY (if diag then 1 else 0)).2.2.2.2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let secTag := hasSecTag cert.hd.flags
    let sjt := if secTag then (if sj then 1 else 0) else 0
    let sA : D2SiteSig := ⟨0, gA, true, sjt, if secTag then 1 else 0⟩
    let sB : D2SiteSig := ⟨0, gB, true, sjt, if secTag then 2 else 0⟩
    let oL := oBetween secTag xyOn bkt sj sCur sA lCur
    let oM := oBetween secTag xyOn bkt sj sA sB (lCur + gA)
    let oR := oBetween secTag xyOn bkt sj sB sNxt (lCur + gA + gB)
    Q (sectorStepC6Dg_302 sb.gamMeta (sb.bktGams.getD bi []) bkt (if sj then 1 else 0) aj m srcId lCur eCur
      (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
      gAddV h3V gA gB (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) h3C6 accY (if diag then 1 else 0)) := by
  intro bkt secTag sjt sA sB oL oM oR
  unfold sectorStepC6Dg_302 at hExtY ⊢; dsimp only at hExtY ⊢
  have hC6 := getC6_302_ext hWFY.st_wf sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sCur) (sigToSig302 sNxt) gA gB (if diag then 1 else 0)
    (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) (vertToV302 (.deep (aj + 2))) (if sj then 1 else 0) xyOn gLC glSo1 glSo2 radBlk
  generalize hR6 : getC6_302 accY.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sCur) (sigToSig302 sNxt) gA gB (if diag then 1 else 0)
    (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) (vertToV302 (.deep (aj + 2))) (if sj then 1 else 0) xyOn gLC glSo1 glSo2 radBlk = r6 at hC6 hExtY ⊢
  rcases r6 with ⟨f6, b6, c6, ie6, sv6, s6⟩
  dsimp only at hC6 hExtY ⊢
  have hDgBool : ((if diag then 1 else 0) != 0) = diag := by cases diag <;> rfl
  rw [hDgBool] at hExtY ⊢
  have hEmitC6E := (emitCand302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (aj := aj) (t := m) (srcId := srcId) (lCur := lCur) (eCur := eCur)
    (nd := nd) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
    (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (radScur := radScur)
    (gAddV := gAddV) (h3V := h3V) hmLtAj (sectorAccWF_of_st hWFY hC6.1) hSrcY (.c6 diag) 2 (gA + gB)
    (outerToV302 oL) (outerToV302 oR)
    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6).2.st_ext
  have hEC6 : D2BuilderStateExt s6 stFin := d2BuilderStateExt_trans hEmitC6E hExtY
  have hM6 := getC6_302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
    hWFY.st_wf hFin (hStExtY.secTag_eq.trans hSec) (hStExtY.tieC6Ie_eq.trans hTie)
    (hStExtY.keepO3Gb_eq.trans hK3) (hStExtY.e1Flag_eq.trans hE1S) (hStExtY.mFrac_eq.trans hMF)
    maps rtb hIlam xyOn sCur sNxt hPt1 hPt2 gA gB diag oL oM oR (aj + 2) sj gLC glSo1 glSo2 radBlk
    _ _ _ radBlkB hGLC hQ1 hQ2 hRadB hXyEq (by rw [hR6]; exact hEC6)
  have hM6' := hM6; dsimp only at hM6'; rw [hR6] at hM6'
  refine hEmitQ (accY.1, accY.2.1, accY.2.2.1, accY.2.2.2.1, accY.2.2.2.2.1, accY.2.2.2.2.2.1, s6)
    (sectorAccWF_of_st hWFY hC6.1) (sectorAccExt_trans hEBY (sectorAccExt_of_st hC6.2))
    oL oR (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6 ?_ h3C6Eq hExtY
  dsimp only [stepBlkProp]
  subst hXyEq hAjEq hSCurEq hSNxtEq hLCurEq
  rw [hRadBEq] at hM6'
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, hM6'.1, hM6'.2.1, hM6'.2.2.1, hM6'.2.2.2.1, hM6'.2.2.2.2, ?_⟩
  cases srcNode with
  | endNode e => exact (hNotEnd e rfl).elim
  | root =>
    have hm0 : m = 0 := hSrcT.symm
    subst hm0
    simp only [buildD2StepSpec, stepFanC, stepPaidVerts, secTag, sjt, sA, sB, oL, oM, oR, dagNodeSCur, dagNodeLCur,
      hFlags, Bool.decide_eq_true, Nat.zero_add, Nat.lt_irrefl, false_and,
      decide_false, Bool.not_false, Bool.and_true, Nat.sub_zero, ↓reduceIte, List.append_nil]
    cases diag <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  | mid st =>
    have hPos : 0 < st.t := hMidPos st rfl
    have htEq : st.t = m := hSrcT
    subst htEq
    simp only [buildD2StepSpec, stepFanC, stepPaidVerts, secTag, sjt, sA, sB, oL, oM, oR, dagNodeSCur, dagNodeLCur,
      hFlags, hPos, hRadSEq, Bool.decide_eq_true, ↓reduceIte]
    cases diag <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

lemma sectorStepC4Body_exact_branch
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hH3S : st0.hasH3 = decide (3 ≤ cert.hd.gmm))
    (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    {sj xyOn : Bool} {m aj Lj eTot sMaxEff remVerts remEdges srcId lCur eCur : Nat} (hmLtAj : m < aj)
    (hAjEq : aj = if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1
                      else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)
    (hLjEq : Lj = if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1
                      else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)
    (hXyEq : xyOn = d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
    {nd : D2NdKey2} {srcNode : D2DagNode} {gNxt : Nat}
    (hNotEnd : ∀ e, srcNode ≠ .endNode e)
    (hMidPos : ∀ st, srcNode = .mid st → 0 < st.t)
    (hSrcT : dagNodeT srcNode = m)
    {sCur sNxt : D2SiteSig} (hPt1 : sCur.isTip = false → sCur.pt = 0) (hPt2 : sNxt.isTip = false → sNxt.pt = 0)
    (hSCurEq : sCur = dagNodeSCur (hasSecTag cert.hd.flags) xyOn sj
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) srcNode)
    (hSNxtEq : sNxt = if m + 1 == aj then
        (if sj then ⟨if xyOn then 11 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX, false, 0, 0⟩
         else ⟨if xyOn then 12 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY, false, 0, 0⟩)
      else ⟨0, gNxt, false, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩)
    (hLCurEq : lCur = dagNodeLCur srcNode)
    {prevOV : V302} {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {radSB radBlkB : Bool}
    {gAddV : Nat} {h3V : Bool}
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && m == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && decide (m + 1 == aj) && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0)
    (hRadB : radBlk.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if radBlkB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hRadBEq : radBlkB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       !decide (0 < m ∧ 0 < sCur.g)))
    (hRadSEq : radSB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       decide (0 < m ∧ 0 < sCur.g)))
    {gT : Nat} (hgTPos : 1 ≤ gT)
    (hOk4 : (if m < aj - 1 then lCur + gAddV + gT ≤ Lj && Lj - (lCur + gAddV + gT) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 1)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + gT == Lj) = true)
    {accB accX : SectorBuildAcc} (hWFX : SectorAccWF (m + 1) accX)
    (hEBX : SectorAccExt accB accX) (hStExtX : D2BuilderStateExt st0 accX.2.2.2.2.2.2)
    (hSrcX : srcId < accX.1.size)
    {Q : SectorBuildAcc → Prop}
    (hEmitQ : ∀ (a : SectorBuildAcc), SectorAccWF (m + 1) a → SectorAccExt accB a →
      ∀ (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
        (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
      stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt (.c4 gT) fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
      h3B = stepH3B cert.hd.gmm (.c4 gT) →
      D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a .c4 1 gT (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
      Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a .c4 1 gT (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B))
    (hExtX : D2BuilderStateExt (sectorStepC4Body_302 cert sb.gamMeta (sb.bktGams.getD bi [])
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) eTot (if sj then 1 else 0) aj Lj
      (if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0) sMaxEff m remVerts remEdges srcId lCur eCur
      (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
      gAddV h3V accX (gT - 1)).2.2.2.2.2.2 stFin) :
    Q (sectorStepC4Body_302 cert sb.gamMeta (sb.bktGams.getD bi [])
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) eTot (if sj then 1 else 0) aj Lj
      (if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0) sMaxEff m remVerts remEdges srcId lCur eCur
      (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
      gAddV h3V accX (gT - 1)) := by
  let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
  let secTag := hasSecTag cert.hd.flags
  let sjt := if secTag then (if sj then 1 else 0) else 0
  let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩
  have hGtEq : gT - 1 + 1 = gT := by omega
  unfold sectorStepC4Body_302 at hExtX ⊢; dsimp only at hExtX ⊢; rw [hGtEq] at hExtX ⊢
  rw [hOk4] at hExtX ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExtX ⊢
  have hOL4 : oBetween302 accX.2.2.2.2.2.2.secTag xyOn (sigToSig302 sCur)
      { xb := 0, g := gT, tp := 1, sjt := sjt, pt := 0 } (if sj = true then 1 else 0) lCur Lj bkt.gX bkt.gY =
      outerToV302 (oBetween secTag xyOn bkt sj sCur sT lCur) := by
    rw [hStExtX.secTag_eq.trans hSec, hLjEq]; exact oBetween302_eq_outerToV302 secTag xyOn bkt sj sCur sT lCur
  have hOR4 : oBetween302 accX.2.2.2.2.2.2.secTag xyOn
      { xb := 0, g := gT, tp := 1, sjt := sjt, pt := 0 } (sigToSig302 sNxt) (if sj = true then 1 else 0) (lCur + gT) Lj bkt.gX bkt.gY =
      outerToV302 (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT)) := by
    rw [hStExtX.secTag_eq.trans hSec, hLjEq]; exact oBetween302_eq_outerToV302 secTag xyOn bkt sj sT sNxt (lCur + gT)
  rw [hOL4, hOR4] at hExtX ⊢
  have hC4 := getC4_302_ext hWFX.st_wf sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sCur) (sigToSig302 sNxt) gT
    (outerToV302 (oBetween secTag xyOn bkt sj sCur sT lCur))
    (outerToV302 (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT)))
    (vertToV302 (.deep (aj + 2))) (if sj then 1 else 0) xyOn gLC glSo1 glSo2 radBlk
  generalize hR4 : getC4_302 accX.2.2.2.2.2.2 sb.gamMeta (sb.bktGams.getD bi []) bkt
    (sigToSig302 sCur) (sigToSig302 sNxt) gT
    (outerToV302 (oBetween secTag xyOn bkt sj sCur sT lCur))
    (outerToV302 (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT)))
    (vertToV302 (.deep (aj + 2))) (if sj then 1 else 0) xyOn gLC glSo1 glSo2 radBlk = r4 at hC4 hExtX ⊢
  rcases r4 with ⟨f4, b4, c4, ie4, sv4, s4⟩
  dsimp only at hC4 hExtX ⊢
  rw [hC4.2.hasH3_eq] at hExtX ⊢
  have hEmitC4E := (emitCand302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (aj := aj) (t := m) (srcId := srcId) (lCur := lCur) (eCur := eCur)
    (nd := nd) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
    (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
    hmLtAj (sectorAccWF_of_st hWFX hC4.1) hSrcX .c4 1 gT
    (outerToV302 (oBetween secTag xyOn bkt sj sCur sT lCur))
    (outerToV302 (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT)))
    (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4
    (accX.2.2.2.2.2.2.hasH3 && decide (gT ≥ cert.hd.gmm))).2.st_ext
  have hEC4 := d2BuilderStateExt_trans hEmitC4E hExtX
  have hM4 := getC4_302_exact_atoms (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
    hWFX.st_wf hFin (hStExtX.secTag_eq.trans hSec)
    (hStExtX.keepO3Gb_eq.trans hK3) (hStExtX.e1Flag_eq.trans hE1S) (hStExtX.mFrac_eq.trans hMF)
    maps rtb hIlam xyOn sCur sNxt hPt1 hPt2 gT
    (oBetween secTag xyOn bkt sj sCur sT lCur) (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT))
    (aj + 2) sj gLC glSo1 glSo2 radBlk _ _ _ _ hGLC hQ1 hQ2 hRadB hXyEq (by rw [hR4]; exact hEC4)
  have hM4' := hM4; dsimp only at hM4'; rw [hR4] at hM4'
  refine hEmitQ (accX.1, accX.2.1, accX.2.2.1, accX.2.2.2.1, accX.2.2.2.2.1, accX.2.2.2.2.2.1, s4)
    (sectorAccWF_of_st hWFX hC4.1) (sectorAccExt_trans hEBX (sectorAccExt_of_st hC4.2))
    (oBetween secTag xyOn bkt sj sCur sT lCur) (oBetween secTag xyOn bkt sj sT sNxt (lCur + gT))
    (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4
    (accX.2.2.2.2.2.2.hasH3 && decide (gT ≥ cert.hd.gmm)) ?_
    (by rw [hStExtX.hasH3_eq.trans hH3S]; simp [stepH3B]) hExtX
  dsimp only [stepBlkProp]
  subst hXyEq hAjEq hSCurEq hSNxtEq hLCurEq
  rw [hRadBEq] at hM4'
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, hM4'.1, hM4'.2.1, hM4'.2.2.1, hM4'.2.2.2.1, hM4'.2.2.2.2, ?_⟩
  cases srcNode with
  | endNode e => exact (hNotEnd e rfl).elim
  | root =>
    have hm0 : m = 0 := hSrcT.symm
    subst hm0
    simp only [buildD2StepSpec, stepFanC, stepPaidVerts, secTag, sjt, sT, dagNodeSCur, dagNodeLCur,
      hFlags, Bool.decide_eq_true, Nat.zero_add, Nat.lt_irrefl, false_and,
      decide_false, Bool.not_false, Bool.and_true, Nat.sub_zero, ↓reduceIte, List.append_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  | mid st =>
    have hPos : 0 < st.t := hMidPos st rfl
    have htEq : st.t = m := hSrcT
    subst htEq
    simp only [buildD2StepSpec, stepFanC, stepPaidVerts, secTag, sjt, sT, dagNodeSCur, dagNodeLCur,
      hFlags, hPos, hRadSEq, Bool.decide_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

lemma sectorStepC6B_exact_branch
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hTie : st0.tieC6Ie = hasTieC6Ie cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hH3S : st0.hasH3 = decide (3 ≤ cert.hd.gmm))
    (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    {sj xyOn : Bool} {m aj Lj eTot sMaxEff remVerts remEdges srcId lCur eCur : Nat} (hmLtAj : m < aj)
    (hAjEq : aj = if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1
                      else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)
    (hLjEq : Lj = if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1
                      else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)
    (hXyEq : xyOn = d2XyOn cert.hd.flags (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩))
    {nd : D2NdKey2} {srcNode : D2DagNode} {gNxt : Nat}
    (hNotEnd : ∀ e, srcNode ≠ .endNode e)
    (hMidPos : ∀ st, srcNode = .mid st → 0 < st.t)
    (hSrcT : dagNodeT srcNode = m)
    {sCur sNxt : D2SiteSig} (hPt1 : sCur.isTip = false → sCur.pt = 0) (hPt2 : sNxt.isTip = false → sNxt.pt = 0)
    (hSCurEq : sCur = dagNodeSCur (hasSecTag cert.hd.flags) xyOn sj
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) srcNode)
    (hSNxtEq : sNxt = if m + 1 == aj then
        (if sj then ⟨if xyOn then 11 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX, false, 0, 0⟩
         else ⟨if xyOn then 12 else 1, (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY, false, 0, 0⟩)
      else ⟨0, gNxt, false, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩)
    (hLCurEq : lCur = dagNodeLCur srcNode)
    {prevOV : V302} {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)} {radSB radBlkB : Bool}
    {gAddV : Nat} {h3V : Bool} (hGAddV : gAddV = if m < aj - 1 then (sigToSig302 sNxt).g else 0)
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj)
    (hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && m == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0)
    (hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if !sj && decide (m + 1 == aj) && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0)
    (hRadB : radBlk.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      if radBlkB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0)
    (hRadBEq : radBlkB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       !decide (0 < m ∧ 0 < sCur.g)))
    (hRadSEq : radSB =
      (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) ||
        (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1))) &&
       decide (0 < m ∧ 0 < sCur.g)))
    {diag : Bool} {gA gB : Nat}
    (hOk6 : (if m < aj - 1 then lCur + gAddV + gA + gB ≤ Lj && Lj - (lCur + gAddV + gA + gB) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 2)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + gA + gB == Lj) = true)
    {accB accX : SectorBuildAcc} (hWFX : SectorAccWF (m + 1) accX)
    (hEBX : SectorAccExt accB accX) (hStExtX : D2BuilderStateExt st0 accX.2.2.2.2.2.2)
    (hSrcX : srcId < accX.1.size)
    {Q : SectorBuildAcc → Prop} (hMonoQ : ∀ a1 a2, SectorAccExt a1 a2 → Q a1 → Q a2)
    (hEmitQ : ∀ (a : SectorBuildAcc), SectorAccWF (m + 1) a → SectorAccExt accB a →
      ∀ (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
        (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
      stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt (.c6 diag gA gB) fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
      h3B = stepH3B cert.hd.gmm (.c6 diag gA gB) →
      D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
      Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
        nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
        a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
        oRG oRT oLG oLT fb bb cb ieb svb h3B))
    (hExtX : D2BuilderStateExt (sectorStepC6B_302 cert sb.gamMeta (sb.bktGams.getD bi [])
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) eTot (if sj then 1 else 0) aj Lj
      (if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0) sMaxEff m remVerts remEdges srcId lCur eCur
      (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
      gAddV h3V gA accX gB).2.2.2.2.2.2 stFin) :
    Q (sectorStepC6B_302 cert sb.gamMeta (sb.bktGams.getD bi [])
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) eTot (if sj then 1 else 0) aj Lj
      (if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0) sMaxEff m remVerts remEdges srcId lCur eCur
      (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
      gAddV h3V gA accX gB) := by
  let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
  let secTag := hasSecTag cert.hd.flags
  let sjt := if secTag then (if sj then 1 else 0) else 0
  let sA : D2SiteSig := ⟨0, gA, true, sjt, if secTag then 1 else 0⟩
  let sB : D2SiteSig := ⟨0, gB, true, sjt, if secTag then 2 else 0⟩
  let oL := oBetween secTag xyOn bkt sj sCur sA lCur
  let oM := oBetween secTag xyOn bkt sj sA sB (lCur + gA)
  let oR := oBetween secTag xyOn bkt sj sB sNxt (lCur + gA + gB)
  let h3C6 := accX.2.2.2.2.2.2.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
  unfold sectorStepC6B_302 at hExtX ⊢; dsimp only at hExtX ⊢
  rw [hOk6] at hExtX ⊢
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExtX ⊢
  rw [hStExtX.secTag_eq.trans hSec, hLjEq] at hExtX ⊢
  have hOL6 : oBetween302 (hasSecTag cert.hd.flags) xyOn (sigToSig302 sCur)
      { xb := 0, g := gA, tp := 1, sjt := sjt, pt := if hasSecTag cert.hd.flags = true then 1 else 0 }
      (if sj = true then 1 else 0) lCur (if sj = true then bkt.L1 else bkt.L0) bkt.gX bkt.gY = outerToV302 oL :=
    oBetween302_eq_outerToV302 secTag xyOn bkt sj sCur sA lCur
  have hOM6 : oBetween302 (hasSecTag cert.hd.flags) xyOn
      { xb := 0, g := gA, tp := 1, sjt := sjt, pt := if hasSecTag cert.hd.flags = true then 1 else 0 }
      { xb := 0, g := gB, tp := 1, sjt := sjt, pt := if hasSecTag cert.hd.flags = true then 2 else 0 }
      (if sj = true then 1 else 0) (lCur + gA) (if sj = true then bkt.L1 else bkt.L0) bkt.gX bkt.gY = outerToV302 oM :=
    oBetween302_eq_outerToV302 secTag xyOn bkt sj sA sB (lCur + gA)
  have hOR6 : oBetween302 (hasSecTag cert.hd.flags) xyOn
      { xb := 0, g := gB, tp := 1, sjt := sjt, pt := if hasSecTag cert.hd.flags = true then 2 else 0 }
      (sigToSig302 sNxt) (if sj = true then 1 else 0) (lCur + gA + gB) (if sj = true then bkt.L1 else bkt.L0) bkt.gX bkt.gY = outerToV302 oR :=
    oBetween302_eq_outerToV302 secTag xyOn bkt sj sB sNxt (lCur + gA + gB)
  rw [hOL6, hOM6, hOR6] at hExtX ⊢
  simp only [List.foldl_cons, List.foldl_nil] at hExtX ⊢
  have hDg0 := sectorStepC6Dg_302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (sj := if sj then 1 else 0) (aj := aj) (t := m) (srcId := srcId) (lCur := lCur) (eCur := eCur)
    (tau := vertToV302 (.deep (aj + 2))) (nd := nd) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
    (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
    (gAddV := gAddV) (h3V := h3V) (gA := gA) (gB := gB)
    (oL := outerToV302 oL) (oM := outerToV302 oM) (oR := outerToV302 oR) (h3C6 := h3C6) hmLtAj hWFX hSrcX 0
  have hDg1 := sectorStepC6Dg_302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (sj := if sj then 1 else 0) (aj := aj) (t := m) (srcId := srcId) (lCur := lCur) (eCur := eCur)
    (tau := vertToV302 (.deep (aj + 2))) (nd := nd) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
    (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
    (gAddV := gAddV) (h3V := h3V) (gA := gA) (gB := gB)
    (oL := outerToV302 oL) (oM := outerToV302 oM) (oR := outerToV302 oR) (h3C6 := h3C6) hmLtAj hDg0.1
    (lt_of_lt_of_le hSrcX hDg0.2.nds_le) 1
  have h3C6Eq : h3C6 = stepH3B cert.hd.gmm (.c6 diag gA gB) := by
    dsimp only [h3C6]; rw [hStExtX.hasH3_eq.trans hH3S]; simp [stepH3B]
  have hCall : ∀ (accY : SectorBuildAcc), SectorAccWF (m + 1) accY → SectorAccExt accX accY →
      srcId < accY.1.size →
      D2BuilderStateExt (sectorStepC6Dg_302 sb.gamMeta (sb.bktGams.getD bi []) bkt (if sj then 1 else 0) aj m srcId lCur eCur
        (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        gAddV h3V gA gB (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) h3C6 accY (if diag then 1 else 0)).2.2.2.2.2.2 stFin →
      Q (sectorStepC6Dg_302 sb.gamMeta (sb.bktGams.getD bi []) bkt (if sj then 1 else 0) aj m srcId lCur eCur
        (vertToV302 (.deep (aj + 2))) nd (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        gAddV h3V gA gB (outerToV302 oL) (outerToV302 oM) (outerToV302 oR) h3C6 accY (if diag then 1 else 0)) := by
    intro accY hWFY hECY hSrcY hExtY
    have hRes := sectorStepC6Dg_exact_branch (sb := sb) (srcId := srcId) (lCur := lCur) (eCur := eCur)
      (nd := nd) (prevOV := prevOV) (gAddV := gAddV) (h3V := h3V) (radSB := radSB)
      hDen hEqDen hEq8 hGam hFlags hE1 hbi
      hFin hSec hK3 hTie hE1S hMF maps rtb hIlam hmLtAj hAjEq hXyEq
      hNotEnd hMidPos hSrcT hPt1 hPt2 hSCurEq hSNxtEq hLCurEq
      hGAddV hGLC hQ1 hQ2 hRadB hRadBEq hRadSEq hWFY
      (sectorAccExt_trans hEBX hECY) (d2BuilderStateExt_trans hStExtX hECY.st_ext) hSrcY h3C6Eq hEmitQ
    apply hRes
    dsimp (config := { zetaHave := true }) only
    refine (congrArg (fun (x : SectorBuildAcc) => D2BuilderStateExt x.2.2.2.2.2.2 stFin) ?_).mp hExtY
    congr 1
  by_cases hD : diag = true
  · have hD1 : (if diag then (1 : Nat) else 0) = 1 := ite_eq_left hD
    rw [hD1] at hCall
    refine (congrArg Q ?_).mpr (hCall _ hDg0.1 hDg0.2 (lt_of_lt_of_le hSrcX hDg0.2.nds_le)
      ((congrArg (fun (x : SectorBuildAcc) => D2BuilderStateExt x.2.2.2.2.2.2 stFin) ?_).mp hExtX)) <;> congr 1
  · have hDf : diag = false := Bool.eq_false_iff.mpr hD
    have hD0 : (if diag then (1 : Nat) else 0) = 0 := by rw [hDf]; rfl
    rw [hD0] at hCall
    exact hMonoQ _ _
      (by refine (congrArg (fun (x : SectorBuildAcc) => SectorAccExt _ x) ?_).mp hDg1.2; congr 1)
      (hCall accX hWFX (sectorAccExt_refl accX) hSrcX
        (d2BuilderStateExt_trans hDg1.2.st_ext
          ((congrArg (fun (x : SectorBuildAcc) => D2BuilderStateExt x.2.2.2.2.2.2 stFin) (by congr 1)).mp hExtX)))

set_option maxHeartbeats 600000 in
lemma buildOneSector302Exact_complete_exact_atoms
    {cert : K302FullCert} {sb : K302StrongBundle cert}
    {gc : D2BundleCert} (hDen : gc.den = cert.hd.den) (hEqDen : gc.eqDen = cert.hd.eqDen)
    (hEq8 : gc.eq8Rows = cert.eq8Rows) (hGam : gc.gamEntries = cert.gamEntries)
    (hFlags : gc.flags = cert.hd.flags) (hE1 : gc.e1Flag = (cert.hd.e1f != 0))
    (hGmc : gc.gMaxCore = cert.hd.gmc) (hGmt : gc.gMaxTip = cert.hd.gmt)
    (hGmm : gc.gMinMax = cert.hd.gmm) (hAc4 : gc.allowC4 = cert.hd.ac4) (hAc6 : gc.allowC6 = cert.hd.ac6)
    (hK : gc.K = cert.hd.nTarget - cert.hd.B - 2)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    {st0 stFin : D2BuilderState} (hSt0 : D2BuilderStateFullWF st0) (hFin : D2BuilderStateFullWF stFin)
    (hSec : st0.secTag = hasSecTag cert.hd.flags) (hK3 : st0.keepO3Gb = hasKeepO3Gb cert.hd.flags)
    (hTie : st0.tieC6Ie = hasTieC6Ie cert.hd.flags)
    (hE1S : st0.e1Flag = (cert.hd.e1f != 0)) (hH3S : st0.hasH3 = decide (3 ≤ cert.hd.gmm))
    (hFcEq : st0.forbidC200 = cert.hd.fc200) (hMF : st0.mFrac = M0Q)
    (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (hIlam : ∀ i < rtb.ilamA.size, 0 ≤ rtb.ilamA.getD i 0)
    (sj : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat))
    (hGLC : gLC.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
      DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSectorLShiftQ gc bi sj)
    (hGx0 : (!sj && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0) = true →
      gx0Gl.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false)
    (hGx0Zero : (!sj && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0) = false → gx0Gl = [])
    (hGy0 : (!sj && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0) = true →
      gy0Gl.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true)
    (hGy0Zero : (!sj && (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0) = false → gy0Gl = [])
    (hRadX : (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0) →
      radX.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi)
    (hRadXZero : !((cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L0)) → radX = [])
    (hRadY : (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1) →
      radY.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
        DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi)
    (hRadYZero : !((cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY == 0 && decide (1 ≤ (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).L1)) → radY = [])
    (gNxtFn : Fin (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0) → Nat)
    (chFn : Fin (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0) → D2StepChoice)
    (hAjGe2 : 2 ≤ (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0))
    (hWalkAdm : ∀ (k : Nat) (hk : k < (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)),
      d2StepAdmissible gc (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) sj
        (walkNode gc bi (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) sj
          (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)
          gNxtFn chFn k (Nat.le_of_lt hk)) (gNxtFn ⟨k, hk⟩) (chFn ⟨k, hk⟩))
    (hNoC200Step : ∀ (k : Nat) (hk : k < (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0)),
      chFn ⟨k, hk⟩ = .c2 →
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let aj := if sj then bkt.a1 else bkt.a0
      let xyOn := d2XyOn cert.hd.flags bkt
      let sCur : Sig302 := match walkNode gc bi bkt sj aj gNxtFn chFn k (Nat.le_of_lt hk) with
        | .root => if sj then ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩ else ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
        | .mid st => ⟨0, st.gCur, 0, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩
        | .endNode _ => ⟨0, 0, 0, 0, 0⟩
      let sNxt : Sig302 := if k == aj - 1 then (if sj then ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩) else ⟨0, gNxtFn ⟨k, hk⟩, 0, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩
      ¬(cert.hd.fc200 = true ∧ sCur.xb = 0 ∧ sNxt.xb = 0 ∧ sCur.g = 0 ∧ sNxt.g = 0))
    (hExt :
      let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
      let xyOn := d2XyOn cert.hd.flags bkt
      let aj := if sj then bkt.a1 else bkt.a0
      let Lj := if sj then bkt.L1 else bkt.L0
      let eTot := cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1
      let dJ : V302 := ⟨0, [Int.ofNat (aj + 2)]⟩
      let sStart : Sig302 := if sj then ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩ else ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
      let sEnd : Sig302 := if sj then ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
      D2BuilderStateExt (buildOneSector302Exact st0 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot
        (if sj then 1 else 0) aj Lj dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY).2.2.2 stFin) :
    let bkt := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
    let xyOn := d2XyOn cert.hd.flags bkt
    let aj := if sj then bkt.a1 else bkt.a0
    let Lj := if sj then bkt.L1 else bkt.L0
    let eTot := cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1
    let dJ : V302 := ⟨0, [Int.ofNat (aj + 2)]⟩
    let sStart : Sig302 := if sj then ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩ else ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
    let sEnd : Sig302 := if sj then ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
    let (keepNds, keepTrs, keepEnds, stF) :=
      buildOneSector302Exact st0 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot
        (if sj then 1 else 0) aj Lj dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY
    D2BuilderStateFullWF stF ∧ D2BuilderStateExt st0 stF ∧
    ∃ (path : List D2RawTrans) (endId : Nat) (eEnd : D2EndState),
      walkNode gc bi bkt sj aj gNxtFn chFn aj le_rfl = .endNode eEnd ∧
      IsSubseq path keepTrs.toList ∧
      path.length = aj ∧
      endId ∈ keepEnds.toList ∧
      endId < keepNds.size ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId ∧
      (keepNds.getD endId default).eCur = eEnd.eCur ∧
      (keepNds.getD endId default).h3 = eEnd.h3Cur ∧
      (keepNds.getD endId default).foG = eEnd.firstOut.gCap ∧
      (keepNds.getD endId default).foT = (if eEnd.firstOut.isTip then 1 else 0) ∧
      (keepNds.getD endId default).oLeftG = eEnd.lastOut.gCap ∧
      (keepNds.getD endId default).oLeftT = (if eEnd.lastOut.isTip then 1 else 0) ∧
      eEnd.firstOut.gCap ≤ 2 ∧ eEnd.lastOut.gCap ≤ 2 ∧
      (∀ r : Fin aj,
        TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (path.getD r.val default)
          (walkStepSpec gc bi bkt sj aj gNxtFn chFn r)) := by
  intro bkt xyOn aj Lj eTot dJ sStart sEnd
  unfold buildOneSector302Exact; dsimp only
  set secTag := hasSecTag cert.hd.flags
  set sjt := if secTag then (if sj then 1 else 0) else 0
  set sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
  set rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  set initAcc : SectorBuildAcc := (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)
  have hSjtEq : (if st0.secTag then (if sj then 1 else 0) else 0) = sjt := by rw [hSec]
  have hInitWF : SectorAccWF 0 initAcc := by
    have hEmpN : ∀ (k : D2NdKey2) (v : Nat), (K2Map.empty 64).find? k = some v → False := by
      intro k v hf
      rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF (α := D2NdKey2) (β := Nat) 64) k v).mp hf with ⟨_, _, hg⟩
      simp [K2Map.empty] at hg
    have hEmpV : ∀ (k : V302) (v : Nat), (K2Map.empty 32).find? k = some v → False := by
      intro k v hf
      rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF (α := V302) (β := Nat) 32) k v).mp hf with ⟨_, _, hg⟩
      simp [K2Map.empty] at hg
    have hIns := k2Map_insert_fullWF (k2Map_empty_fullWF (α := D2NdKey2) (β := Nat) 64) rootKey 0
    refine ⟨by simp [initAcc],
      (fun i hi => by
        have h0 : i = 0 := by simp [initAcc] at hi; exact hi
        simp [initAcc, h0, rootKey]),
      (fun i hi _ => by
        have h0 : i = 0 := by simp [initAcc] at hi; exact hi
        simp [initAcc, h0]),
      hIns.1, ?_, k2Map_empty_fullWF 32,
      (fun k v h => (hEmpV k v h).elim),
      (fun _ h => by cases h),
      (fun i hi => by simp [initAcc] at hi; simp [initAcc, hi]), hSt0⟩
    intro k id hF
    by_cases hk : k = rootKey
    · subst hk; rw [hIns.2.1] at hF
      have : id = 0 := Option.some.inj hF.symm; subst this
      exact ⟨by simp [initAcc], by simp [initAcc]⟩
    · rw [hIns.2.2 k hk] at hF; exact (hEmpN k id hF).elim
  have hRange := sectorRange_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
    (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
    (tau := dJ) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
    (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY) le_rfl hInitWF
  have hExt' : D2BuilderStateExt
      ((List.range aj).foldl
        (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
          dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc).2.2.2.2.2.2 stFin := by
    have h := hExt; unfold buildOneSector302Exact at h; dsimp only at h
    rw [hSjtEq] at h; exact h
  rw [hSjtEq]
  set accFinal := (List.range aj).foldl
    (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
      dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc
  have hExtAt : ∀ (k : Nat) (hk : k ≤ aj),
      D2BuilderStateExt ((List.range k).foldl
        (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
          dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc).2.2.2.2.2.2 stFin := by
    intro k hk
    have hTail : ∀ (r k0 : Nat), k0 + r ≤ aj → ∀ (a : SectorBuildAcc), SectorAccWF k0 a →
        D2BuilderStateExt a.2.2.2.2.2.2
          (((List.range r).map (k0 + ·)).foldl
            (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
              dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) a).2.2.2.2.2.2 := by
      intro r; induction r with
      | zero => intro _ _ a _; exact d2BuilderStateExt_refl _
      | succ r ih =>
        intro k0 hr a hW
        simp only [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
        have h1 := sectorLayer302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
          (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
          (tau := dJ) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
          (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY)
          (t := k0) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos r)) hr) hW
        have h2 := ih (k0 + 1) (by omega) _ h1.1
        have hEqL : (List.range r).map ((k0 + ·) ∘ Nat.succ) = (List.range r).map (k0 + 1 + ·) := by
          apply List.map_congr_left; intro i _; dsimp only [Function.comp]; omega
        rw [Nat.add_zero, hEqL]
        exact d2BuilderStateExt_trans h1.2.2.2.2.2.2 h2
    have hSplit : List.range aj = List.range k ++ (List.range (aj - k)).map (k + ·) := by
      have := List.range_add (n := k) (m := aj - k)
      have hSum : k + (aj - k) = aj := by omega
      rwa [hSum] at this
    have hP := sectorRange_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
      (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
      (tau := dJ) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
      (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY) hk hInitWF
    have hT := hTail (aj - k) k (by omega) _ hP.1
    have hAF : accFinal = ((List.range (aj - k)).map (k + ·)).foldl
        (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
          dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY)
        ((List.range k).foldl
          (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
            dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc) := by
      dsimp only [accFinal]; rw [hSplit, List.foldl_append]
    exact d2BuilderStateExt_trans (by rwa [← hAF] at hT) hExt'
  have hWalkH3 : ∀ (k : Nat) (hk : k ≤ aj),
      match walkNode gc bi bkt sj aj gNxtFn chFn k hk with
      | .root => k = 0
      | .mid st => st.t = k ∧ (st.h3Cur = true → 3 ≤ cert.hd.gmm)
      | .endNode _ => k = aj := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hPrev := ih (Nat.le_of_succ_le hm)
      have hAdmM := hWalkAdm m hm
      have hStep : walkNode gc bi bkt sj aj gNxtFn chFn (m + 1) hm =
          (buildD2StepSpec gc bi bkt sj (walkNode gc bi bkt sj aj gNxtFn chFn m (Nat.le_of_succ_le hm))
            (gNxtFn ⟨m, hm⟩) (chFn ⟨m, hm⟩)).dst := rfl
      rw [hStep]; unfold buildD2StepSpec; dsimp only
      cases hwM : walkNode gc bi bkt sj aj gNxtFn chFn m (Nat.le_of_succ_le hm) with
      | endNode _ => rw [hwM] at hAdmM; exact hAdmM.elim
      | root =>
        rw [hwM] at hPrev; dsimp only at hPrev; subst hPrev
        by_cases hL : decide ((0 + 1 == if sj then bkt.a1 else bkt.a0) = true) = true
        · simp only [hL, ↓reduceIte]; exact beq_iff_eq.mp (of_decide_eq_true hL)
        · simp only [hL, Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, fun h => ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or] at h
          rcases h with h1 | h2
          · rw [← hGmm]; exact h1.1.1
          · generalize chFn ⟨0, hm⟩ = c0 at h2
            cases c0 with
            | c2 => cases h2
            | c4 gT => simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; rw [← hGmm]; exact h2.1
            | c6 _ gA gB => simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; rw [← hGmm]; exact h2.1
      | mid st =>
        rw [hwM] at hPrev; have htM : st.t = m := hPrev.1
        by_cases hL : decide ((st.t + 1 == if sj then bkt.a1 else bkt.a0) = true) = true
        · simp only [hL, ↓reduceIte]; rw [← htM]; exact beq_iff_eq.mp (of_decide_eq_true hL)
        · simp only [hL, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, fun h => ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with (h1 | h2) | h3
          · exact hPrev.2 h1
          · rw [← hGmm]; exact h2.1.1
          · generalize chFn ⟨m, hm⟩ = c0 at h3
            cases c0 with
            | c2 => cases h3
            | c4 gT => simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [← hGmm]; exact h3.1
            | c6 _ gA gB => simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [← hGmm]; exact h3.1
  have hZero : mkRat 0 1 = (0 : ℚ) := by simp [Rat.mkRat_eq_div]
  have hInv : ∀ (k : Nat) (hk : k ≤ aj),
      let accK := (List.range k).foldl
        (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
          dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc
      ∃ (path : List D2RawTrans) (curId : Nat),
        IsSubseq path accK.2.1.toList ∧
        path.length = k ∧
        curId < accK.1.size ∧
        curId ∈ accK.2.2.2.2.2.1.toList ∧
        path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some curId ∧
        NodeKeyMatches secTag xyOn bkt sj aj accK.2.2.2.2.1 (accK.1.getD curId default)
          (walkNode gc bi bkt sj aj gNxtFn chFn k hk) ∧
        (∀ r (hr : r < k),
          TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam (path.getD r default)
            (walkStepSpec gc bi bkt sj aj gNxtFn chFn ⟨r, lt_of_lt_of_le hr hk⟩)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨[], 0, isSubseq_nil_l _, rfl, by simp [initAcc], by simp [initAcc], rfl, rfl, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨pathM, srcId, hSubM, hLenM, hSrcLt, hSrcMem, hWalkM, hNdM, hTrsM⟩ := ih (by omega)
      set accM := (List.range m).foldl
        (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
          dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc
      have hWFM := (sectorRange_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
        (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
        (tau := dJ) (sStart := sStart) (sEnd := sEnd) (xyOn := xyOn)
        (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl) (radX := radX) (radY := radY) (k := m) (Nat.le_of_succ_le hm) hInitWF).1
      have hExtM1 := hExtAt (m + 1) hm
      have hLayerStep :
          (List.range (m + 1)).foldl
            (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
              dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY) initAcc =
          sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
            dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY accM m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hLayerStep] at hExtM1 ⊢
      have hAdmM := hWalkAdm m hm
      set srcNode := walkNode gc bi bkt sj aj gNxtFn chFn m (Nat.le_of_succ_le hm)
      set gNxt := gNxtFn ⟨m, hm⟩
      set ch := chFn ⟨m, hm⟩
      have hSrcT : dagNodeT srcNode = m :=
        (by
          intro dn hW hA
          cases dn with
          | root => exact hW.symm
          | mid st => exact hW.1
          | endNode _ => exact hA.elim
          : ∀ dn, (match dn with | .root => m = 0 | .mid st => st.t = m ∧ (st.h3Cur = true → 3 ≤ cert.hd.gmm) | .endNode _ => m = aj) →
            d2StepAdmissible gc bkt sj dn gNxt ch → dagNodeT dn = m)
          srcNode (hWalkH3 m (Nat.le_of_succ_le hm)) hAdmM
      have hSt0H3 : dagNodeH3Prop cert.hd.gmm srcNode :=
        (by
          intro dn hW hA
          cases dn with
          | root => trivial
          | mid st => exact hW.2
          | endNode _ => exact hA.elim
          : ∀ dn, (match dn with | .root => m = 0 | .mid st => st.t = m ∧ (st.h3Cur = true → 3 ≤ cert.hd.gmm) | .endNode _ => m = aj) →
            d2StepAdmissible gc bkt sj dn gNxt ch → dagNodeH3Prop cert.hd.gmm dn)
          srcNode (hWalkH3 m (Nat.le_of_succ_le hm)) hAdmM
      set sCur : D2SiteSig := dagNodeSCur secTag xyOn sj bkt srcNode
      set sNxt : D2SiteSig := if m + 1 == aj then
          (if sj then ⟨if xyOn then 11 else 1, bkt.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, bkt.gY, false, 0, 0⟩)
        else ⟨0, gNxt, false, sjt, 0⟩
      have hPt1 : sCur.isTip = false → sCur.pt = 0 := fun _ => dagNodeSCur_pt_zero secTag xyOn sj bkt srcNode
      have hPt2 : sNxt.isTip = false → sNxt.pt = 0 := by intro _; dsimp [sNxt]; split_ifs <;> rfl
      set lCur := dagNodeLCur srcNode
      set eCur := dagNodeECur srcNode
      set prevOV : V302 := dagNodePrevOV srcNode
      set glSo1 := if (if sj then 1 else 0) == 0 && m == 0 then gx0Gl else []
      set glSo2 := if (if sj then 1 else 0) == 0 && m == aj - 1 then gy0Gl else []
      set lBefore := if m > 0 then lCur - sCur.g else 0
      set needRad := if (if sj then 1 else 0) == 0 && lBefore == 0 then radX else if (if sj then 1 else 0) == 1 && lBefore == 0 then radY else []
      set radScur := if m > 0 && sCur.g > 0 then needRad else []
      set radBlk := if m > 0 && sCur.g > 0 then [] else needRad
      set needRadB := (!sj && lBefore == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) || (sj && lBefore == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))
      set radSB := needRadB && decide (0 < m ∧ 0 < sCur.g)
      set radBlkB := needRadB && !decide (0 < m ∧ 0 < sCur.g)
      have hQ1 : glSo1.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
          (if !sj && m == 0 && bkt.gX == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi false else 0) := by
        dsimp only [glSo1]
        cases hsj : sj with
        | true =>
          simp only [↓reduceIte, show (1 == 0) = false from rfl, Bool.false_and]
          exact hZero
        | false =>
          cases hm0 : m with
          | zero =>
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.not_false, Bool.true_and]
            cases hgx : bkt.gX == 0 with
            | true => simp only [↓reduceIte]; exact hGx0 (by rw [hsj, hgx]; rfl)
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hGx0Zero (by rw [hsj, hgx]; rfl)]; exact hZero
          | succ m' =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hZero
      have hLastEq : (m == aj - 1) = decide (m + 1 == aj) := by
        by_cases h : m + 1 = aj
        · rw [beq_iff_eq.mpr (by omega), decide_eq_true (beq_iff_eq.mpr h)]
        · rw [beq_false_of_ne (by omega), decide_eq_false (fun hb => h (beq_iff_eq.mp hb))]
      have hQ2 : glSo2.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
          (if !sj && decide (m + 1 == aj) && bkt.gY == 0 then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamSoZeroPortShiftQ gc bi true else 0) := by
        dsimp only [glSo2]
        cases hsj : sj with
        | true =>
          simp only [↓reduceIte, show (1 == 0) = false from rfl, Bool.false_and]
          exact hZero
        | false =>
          by_cases hmL : m = aj - 1
          · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmL, Bool.and_self, Bool.not_false, Bool.true_and,
              show decide (aj - 1 + 1 == aj) = true from decide_eq_true (beq_iff_eq.mpr (by omega))]
            cases hgy : bkt.gY == 0 with
            | true => simp only [↓reduceIte]; exact hGy0 (by dsimp only [bkt] at hgy; rw [hsj, hgy]; rfl)
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hGy0Zero (by dsimp only [bkt] at hgy; rw [hsj, hgy]; rfl)]; exact hZero
          · have hB1 : (m == aj - 1) = false := beq_false_of_ne hmL
            have hB2 : decide (m + 1 == aj) = false := by rw [← hLastEq]; exact hB1
            simp only [Bool.false_eq_true, ↓reduceIte, hB1, Bool.and_false, hB2, Bool.false_and, List.foldl_nil]
            exact hZero
      have hNeedRad : needRad.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
          if needRadB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0 := by
        dsimp only [needRad, needRadB]
        by_cases hl : lBefore = 0
        · have hlT : (lBefore == 0) = true := beq_iff_eq.mpr hl
          cases sj with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hlT, Bool.and_self, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
            by_cases hX : (bkt.gX == 0 && decide (1 ≤ bkt.L0)) = true
            · rw [ite_eq_left hX]; exact hRadX hX
            · rw [ite_eq_right hX, hRadXZero (Bool.eq_false_iff.mpr hX ▸ rfl)]; exact hZero
          | true =>
            simp only [↓reduceIte, show (1 == 0) = false from rfl, beq_self_eq_true, hlT, Bool.and_self, Bool.false_and, Bool.not_true, Bool.false_or, Bool.true_and]
            by_cases hY : (bkt.gY == 0 && decide (1 ≤ bkt.L1)) = true
            · rw [ite_eq_left hY]; exact hRadY hY
            · rw [ite_eq_right hY, hRadYZero (Bool.eq_false_iff.mpr hY ▸ rfl)]; exact hZero
        · have hlF : (lBefore == 0) = false := beq_false_of_ne hl
          cases sj <;> simp [hlF, hZero]
      have hRadS : radScur.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
          if radSB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0 := by
        by_cases hC : 0 < m ∧ 0 < sCur.g
        · rw [show radScur = needRad by dsimp only [radScur]; simp [hC.1, hC.2],
              show radSB = needRadB by dsimp only [radSB]; simp [hC]]
          exact hNeedRad
        · rw [show radScur = [] by dsimp only [radScur]; by_cases h1 : 0 < m <;> simp_all,
              show radSB = false by dsimp only [radSB]; simp [hC]]
          simpa only [List.foldl_nil, Bool.false_eq_true, ↓reduceIte] using hZero
      have hRadB : radBlk.foldl (fun a (p : Nat × Rat) => a + p.2 * mkRat (sb.gamMeta.getD p.1 default).gInt cert.hd.den.toNat) (mkRat 0 1) =
          if radBlkB then DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.gamFirstSectorRadShiftQ gc bi else 0 := by
        by_cases hC : 0 < m ∧ 0 < sCur.g
        · rw [show radBlk = [] by dsimp only [radBlk]; simp [hC.1, hC.2],
              show radBlkB = false by dsimp only [radBlkB]; simp [hC]]
          simpa only [List.foldl_nil, Bool.false_eq_true, ↓reduceIte] using hZero
        · rw [show radBlk = needRad by dsimp only [radBlk]; by_cases h1 : 0 < m <;> simp_all,
              show radBlkB = needRadB by dsimp only [radBlkB]; simp [hC]]
          exact hNeedRad
      have hLBeforeEq : lBefore = lCur - (if 0 < m then sCur.g else 0) := by
        dsimp only [lBefore]; by_cases hm0 : 0 < m
        · rw [ite_eq_left hm0, ite_eq_left hm0]
        · rw [ite_eq_right hm0, ite_eq_right hm0, Nat.sub_zero]
          exact ((by
            intro dn hW hA
            cases dn with
            | root => rfl
            | mid st => exfalso; have := hA.1; have := hW.1; omega
            | endNode _ => exact hA.elim
            : ∀ dn, (match dn with | .root => m = 0 | .mid st => st.t = m ∧ (st.h3Cur = true → 3 ≤ cert.hd.gmm) | .endNode _ => m = aj) →
              d2StepAdmissible gc bkt sj dn gNxt ch →
              (match dn with | .root => 0 | .mid st => st.lCur | .endNode _ => 0) = 0)
            srcNode (hWalkH3 m (Nat.le_of_succ_le hm)) hAdmM).symm
      have hRadSEq : radSB = (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) ||
          (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))) && decide (0 < m ∧ 0 < sCur.g)) := by
        simp [radSB, needRadB, hLBeforeEq]
      have hRadBEq : radBlkB = (((!sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && bkt.gX == 0 && decide (1 ≤ bkt.L0)) ||
          (sj && (lCur - (if 0 < m then sCur.g else 0)) == 0 && bkt.gY == 0 && decide (1 ≤ bkt.L1))) && !decide (0 < m ∧ 0 < sCur.g)) := by
        simp [radBlkB, needRadB, hLBeforeEq]
      set remVerts := if aj ≥ m + 2 then aj - 2 - m else 0
      set remEdges := aj - 1 - m
      set gAddV := if m < aj - 1 then sNxt.g else 0
      set h3V := decide (3 ≤ cert.hd.gmm) && decide (m < aj - 1) && decide (cert.hd.gmm ≤ gNxt)
      have hGNxtEq : (if m + 1 == aj then 0 else gNxt) = gAddV := by
        dsimp only [gAddV, sNxt]; by_cases hL : m + 1 = aj
        · simp [hL, show ¬ m < aj - 1 by omega]
        · simp [hL, show m < aj - 1 by omega]
      have hGAddV_eq : gAddV = if m < aj - 1 then (sigToSig302 sNxt).g else 0 := rfl
      have hSNxtG : (if m < aj - 1 then (sigToSig302 sNxt).g else 0) = if m < aj - 1 then gNxt else 0 := by
        by_cases hL : m < aj - 1
        · have hNe : (m + 1 == aj) = false := beq_false_of_ne (by omega)
          simp [hL, sNxt, hNe, sigToSig302]
        · simp [hL]
      have hSecQ : (let accL := sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY accM m
          ∃ tr dstId, IsSubseq (pathM ++ [tr]) accL.2.1.toList ∧ dstId < accL.1.size ∧
            dstId ∈ accL.2.2.2.2.2.1.toList ∧ tr.src = srcId ∧ tr.dst = dstId ∧
            NodeKeyMatches secTag xyOn bkt sj aj accL.2.2.2.2.1 (accL.1.getD dstId default)
              (walkNode gc bi bkt sj aj gNxtFn chFn (m + 1) hm) ∧
            TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam tr
              (walkStepSpec gc bi bkt sj aj gNxtFn chFn ⟨m, by omega⟩)) := by
        let Q (a : SectorBuildAcc) : Prop :=
          ∃ tr dstId, IsSubseq (pathM ++ [tr]) a.2.1.toList ∧ dstId < a.1.size ∧
            dstId ∈ a.2.2.2.2.2.1.toList ∧ tr.src = srcId ∧ tr.dst = dstId ∧
            NodeKeyMatches secTag xyOn bkt sj aj a.2.2.2.2.1 (a.1.getD dstId default)
              (walkNode gc bi bkt sj aj gNxtFn chFn (m + 1) hm) ∧
            TransMatches stFin maps rtb sb.gamMeta cert.hd.den hIlam tr
              (walkStepSpec gc bi bkt sj aj gNxtFn chFn ⟨m, by omega⟩)
        have hMonoQ : ∀ a1 a2, SectorAccExt a1 a2 → Q a1 → Q a2 := by
          intro a1 a2 hE hQ1
          rcases hQ1 with ⟨tr, dstId, hSub1, hLt1, hMem1, hS1, hD1, hNd1, hTr1⟩
          obtain ⟨tl, hTl⟩ := hE.trs_ext
          refine ⟨tr, dstId, isSubseq_trans_l hSub1 (by rw [hTl]; exact isSubseq_append_right_l _ _),
            lt_of_lt_of_le hLt1 hE.nds_le, hE.nx_sub dstId hMem1, hS1, hD1, ?_, hTr1⟩
          rw [hE.nds_eq dstId hLt1]; exact nodeKeyMatches_mono hE.vl_le hE.vl_eq hNd1
        have hWFM' : SectorAccWF m accM := hWFM
        have hSrcLt' : srcId < accM.1.size := hSrcLt
        have hSrcMem' : srcId ∈ accM.2.2.2.2.2.1.toList := hSrcMem
        have hNdM' : NodeKeyMatches secTag xyOn bkt sj aj accM.2.2.2.2.1 (accM.1.getD srcId default) srcNode := hNdM
        let initL : SectorBuildAcc := (accM.1, accM.2.1, accM.2.2.1, accM.2.2.2.1, accM.2.2.2.2.1, #[], accM.2.2.2.2.2.2)
        have hInitLWF : SectorAccWF (m + 1) initL :=
          ⟨hWFM'.nds_pos, fun i hi => Nat.le_succ_of_le (hWFM'.nds_le i hi),
           fun i hi hEq => absurd hEq (Nat.ne_of_lt (Nat.lt_succ_of_le (hWFM'.nds_le i hi))),
           hWFM'.mp_wf, hWFM'.mp_fwd, hWFM'.vmp_wf, hWFM'.vmp_fwd, hWFM'.trs_lt, (fun _ h => by cases h), hWFM'.st_wf⟩
        let sortedIds := if m == 0 || accM.2.2.2.2.2.1.size ≤ 1 then accM.2.2.2.2.2.1 else accM.2.2.2.2.2.1.mergeSort (cmpD2Nd2 accM.1 accM.2.2.2.2.1)
        have hSrcIn : srcId ∈ sortedIds.toList := by
          dsimp only [sortedIds]; split_ifs
          · exact hSrcMem'
          · exact (mem_mergeSort_iff_l accM.2.2.2.2.2.1 _ srcId).mpr hSrcMem'
        have hSortLt : ∀ x ∈ sortedIds.toList, x < initL.1.size := by
          intro x hx; dsimp only [sortedIds] at hx; split_ifs at hx
          · exact hWFM'.nx_lt x hx
          · exact hWFM'.nx_lt x ((mem_mergeSort_iff_l accM.2.2.2.2.2.1 _ x).mp hx)
        have hEqLayer : sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
            dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY accM m =
          sortedIds.toList.foldl
            (sectorStepSrc_302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
              m remVerts remEdges dJ sStart xyOn gLC glSo1 glSo2 radX radY
              (if m == aj - 1 then [sEnd] else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)))
            initL := by
          have hStep : ∀ (a : SectorBuildAcc),
              sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
                dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY a m =
              (if m == 0 || a.2.2.2.2.2.1.size ≤ 1 then a.2.2.2.2.2.1 else a.2.2.2.2.2.1.mergeSort (cmpD2Nd2 a.1 a.2.2.2.2.1)).toList.foldl
                (sectorStepSrc_302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
                  m remVerts remEdges dJ sStart xyOn gLC glSo1 glSo2 radX radY
                  (if m == aj - 1 then [sEnd] else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)))
                (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, #[], a.2.2.2.2.2.2) := by
            intro ⟨a1, a2, a3, a4, a5, a6, a7⟩
            unfold sectorLayer302; dsimp only [remVerts, remEdges, glSo1, glSo2]; rw [← Array.foldl_toList]
          exact hStep accM
        change Q (sectorLayer302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot (if sj then 1 else 0) aj Lj sjt sMaxEff
            dJ sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY accM m)
        rw [hEqLayer] at hExtM1 ⊢
        refine foldl_find_hit_ext sortedIds.toList _ (fun id a => id < a.1.size)
          (fun _ _ _ hE h => lt_of_lt_of_le h hE.nds_le)
          (fun _ _ hw hs => sectorStepSrc_302_wf_ext (by omega) hw hs)
          hSrcIn Q hMonoQ initL hInitLWF hSortLt hExtM1 ?_
        intro accA hWFA hEInitA hSrcA hExtA
        unfold sectorStepSrc_302 at hExtA ⊢
        dsimp only at hExtA ⊢
        have hNdEqA : accA.1.getD srcId default = accM.1.getD srcId default := hEInitA.nds_eq srcId hSrcLt
        have hStExtM : D2BuilderStateExt st0 accA.2.2.2.2.2.2 :=
          d2BuilderStateExt_trans (sectorRange_wf_ext (cert := cert) (gamMeta := sb.gamMeta)
            (bktGams := sb.bktGams.getD bi []) (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0)
            (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff) (tau := dJ) (sStart := sStart)
            (sEnd := sEnd) (xyOn := xyOn) (gLC := gLC) (gx0Gl := gx0Gl) (gy0Gl := gy0Gl)
            (radX := radX) (radY := radY) (k := m) (Nat.le_of_succ_le hm) hInitWF).2.2.2.2.2.2 hEInitA.st_ext
        have hSCurA : (if m == 0 then sStart else (accA.1.getD srcId default).sig) = sigToSig302 sCur := by
          rw [hNdEqA]; cases hw : srcNode with
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            rw [hm0]; dsimp only [sStart, sCur]; rw [hw]
            simp only [beq_self_eq_true, ↓reduceIte, dagNodeSCur, sigToSig302]
            cases sj <;> rfl
          | mid st =>
            have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            have hmP : m ≠ 0 := by rw [hw] at hAdmM; have := hAdmM.1; omega
            rw [hw] at hNdM'; dsimp only [sCur]; rw [hw]
            simp only [beq_false_of_ne hmP, Bool.false_eq_true, ↓reduceIte, dagNodeSCur, sigToSig302]
            exact hNdM'.2.2.2.2.1
        have hLCurA : (if m == 0 then 0 else (accA.1.getD srcId default).lCur) = lCur := by
          rw [hNdEqA]; cases hw : srcNode with
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            dsimp only [lCur]; rw [hw]; simp only [hm0, beq_self_eq_true, ↓reduceIte, dagNodeLCur]
          | mid st =>
            have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            have hmP : m ≠ 0 := by rw [hw] at hAdmM; have := hAdmM.1; omega
            rw [hw] at hNdM'; dsimp only [lCur]; rw [hw]
            simp only [beq_false_of_ne hmP, Bool.false_eq_true, ↓reduceIte, dagNodeLCur]
            exact hNdM'.2.2.1
        have hECurA : (if m == 0 then 0 else (accA.1.getD srcId default).eCur) = eCur := by
          rw [hNdEqA]; cases hw : srcNode with
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            dsimp only [eCur]; rw [hw]; simp only [hm0, beq_self_eq_true, ↓reduceIte, dagNodeECur]
          | mid st =>
            have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            have hmP : m ≠ 0 := by rw [hw] at hAdmM; have := hAdmM.1; omega
            rw [hw] at hNdM'; dsimp only [eCur]; rw [hw]
            simp only [beq_false_of_ne hmP, Bool.false_eq_true, ↓reduceIte, dagNodeECur]
            exact hNdM'.2.2.2.1
        have hPrevOVA : (if m == 0 then default else accA.2.2.2.2.1.getD (accA.1.getD srcId default).prevOId default) = prevOV := by
          rw [hNdEqA]; cases hw : srcNode with
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            dsimp only [prevOV]; rw [hw]; simp only [hm0, beq_self_eq_true, ↓reduceIte, dagNodePrevOV]
          | mid st =>
            have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            have hmP : m ≠ 0 := by rw [hw] at hAdmM; have := hAdmM.1; omega
            rw [hw] at hNdM'; dsimp only [prevOV]; rw [hw]
            simp only [beq_false_of_ne hmP, Bool.false_eq_true, ↓reduceIte, dagNodePrevOV]
            rw [hEInitA.vl_eq _ hNdM'.2.2.2.2.2.1]; exact hNdM'.2.2.2.2.2.2.1
        rw [hSCurA, hLCurA, hECurA, hPrevOVA] at hExtA ⊢
        have hSigCurG : (sigToSig302 sCur).g = sCur.g := rfl
        rw [hSigCurG] at hExtA ⊢
        let nxtOpts : List Sig302 := if m == aj - 1 then [sEnd] else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
        have hNxtIn : sigToSig302 sNxt ∈ nxtOpts := by
          dsimp only [nxtOpts, sNxt]; by_cases hL : m = aj - 1
          · have hL' : (m + 1 == aj) = true := beq_iff_eq.mpr (by omega)
            simp only [hL, beq_self_eq_true, ↓reduceIte, List.mem_singleton]
            dsimp only [sNxt, sEnd, sigToSig302]
            rw [show (aj - 1 + 1 == aj) = true from beq_iff_eq.mpr (by omega)]
            cases sj <;> rfl
          · have hB1 : (m == aj - 1) = false := beq_false_of_ne hL
            have hB2 : (m + 1 == aj) = false := beq_false_of_ne (by omega)
            simp only [hB1, hB2, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
            refine ⟨gNxt, ?_, rfl⟩
            cases hw : srcNode with
            | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
            | root =>
              rw [hw] at hAdmM; have h1 : (1 == aj) = false := beq_false_of_ne (by omega)
              have hG : gNxt ≤ gc.gMaxCore := by
                have h2 := hAdmM.2.1
                rw [show ((1 == if sj then bkt.a1 else bkt.a0) = false) from h1] at h2
                simpa only [Bool.false_eq_true, ↓reduceIte] using h2
              rw [hGmc] at hG; omega
            | mid st =>
              have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
              rw [hw] at hAdmM
              have h1 : (st.t + 1 == aj) = false := beq_false_of_ne (by omega)
              have hG : gNxt ≤ gc.gMaxCore := by
                have h2 := hAdmM.2.2.2.1
                rw [show ((st.t + 1 == if sj then bkt.a1 else bkt.a0) = false) from h1] at h2
                simpa only [Bool.false_eq_true, ↓reduceIte] using h2
              rw [hGmc] at hG; omega
        refine foldl_find_hit_src_ext nxtOpts _ (fun _ _ hw hs => sectorStepSNxt_302_wf_ext (by omega) hw hs _)
          hNxtIn Q hMonoQ accA hWFA hSrcA hExtA ?_
        intro accB hWFB hEAB hSrcB hExtB
        have hSubMB : IsSubseq pathM accB.2.1.toList := by
          obtain ⟨tl, hTl⟩ := (sectorAccExt_trans hEInitA hEAB).trs_ext
          have hTl' : accB.2.1.toList = accM.2.1.toList ++ tl := hTl
          exact isSubseq_trans_l hSubM (by rw [hTl']; exact isSubseq_append_right_l _ _)
        have hNdEqB : accB.1.getD srcId default = accM.1.getD srcId default :=
          (sectorAccExt_trans hEInitA hEAB).nds_eq srcId hSrcLt
        have hNdMB : NodeKeyMatches secTag xyOn bkt sj aj accB.2.2.2.2.1 (accB.1.getD srcId default) srcNode := by
          rw [hNdEqB]; exact nodeKeyMatches_mono (sectorAccExt_trans hEInitA hEAB).vl_le
            (sectorAccExt_trans hEInitA hEAB).vl_eq hNdM
        have hStExtB : D2BuilderStateExt st0 accB.2.2.2.2.2.2 :=
          d2BuilderStateExt_trans hStExtM hEAB.st_ext
        have hSecB : accB.2.2.2.2.2.2.secTag = hasSecTag cert.hd.flags := hStExtB.secTag_eq.trans hSec
        have hK3B : accB.2.2.2.2.2.2.keepO3Gb = hasKeepO3Gb cert.hd.flags := hStExtB.keepO3Gb_eq.trans hK3
        have hTieB : accB.2.2.2.2.2.2.tieC6Ie = hasTieC6Ie cert.hd.flags := hStExtB.tieC6Ie_eq.trans hTie
        have hE1B : accB.2.2.2.2.2.2.e1Flag = (cert.hd.e1f != 0) := hStExtB.e1Flag_eq.trans hE1S
        have hH3B : accB.2.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm) := hStExtB.hasH3_eq.trans hH3S
        have hFcB : accB.2.2.2.2.2.2.forbidC200 = cert.hd.fc200 := hStExtB.forbidC200_eq.trans hFcEq
        have hMFB : accB.2.2.2.2.2.2.mFrac = M0Q := hStExtB.mFrac_eq.trans hMF
        have hOkLOf : ∀ (de dl : Nat),
            (if m < aj - 1 then lCur + gAddV + dl ≤ Lj ∧ Lj - (lCur + gAddV + dl) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + de)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + dl = Lj) →
            (if m < aj - 1 then (lCur + gAddV + dl ≤ Lj && Lj - (lCur + gAddV + dl) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + de)) (remEdges * sMaxEff) * cert.hd.gmt) else (lCur + gAddV + dl == Lj)) = true := by
          intro de dl h
          by_cases hL : m < aj - 1
          · rw [ite_eq_left hL] at h ⊢; exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩
          · rw [ite_eq_right hL] at h ⊢; exact beq_iff_eq.mpr h
        have hOkLAdm :
            let lN := lCur + gAddV + ch.tipFanSum
            let eN := eCur + ch.earDelta
            (if m < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + min (eTot - eN) (remEdges * sMaxEff) * cert.hd.gmt else lN == Lj) = true := by
          have hAj2 : 2 ≤ aj := hAjGe2
          apply hOkLOf
          cases hw : srcNode with
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            rw [hw] at hAdmM
            have hAdmL := hAdmM.2.2.2
            have hLt0 : m < aj - 1 := by omega
            have hL1 : ((1 == if sj then bkt.a1 else bkt.a0) = false) := beq_false_of_ne (by dsimp only [aj] at hAj2; omega)
            rw [hL1] at hAdmL
            simp only [hLt0, ↓reduceIte, lCur, eCur, remVerts, remEdges,
              show aj ≥ m + 2 by omega,
              show eTot = gc.K - bkt.a0 - bkt.a1 by dsimp [eTot]; rw [hK],
              show sMaxEff = (if gc.allowC6 then 2 else if gc.allowC4 then 1 else 0) by dsimp [sMaxEff]; rw [hAc4, hAc6],
              ← hGmc, ← hGmt, ← hGNxtEq]
            rw [hw, hm0]
            simp only [dagNodeLCur, dagNodeECur, Nat.zero_add]
            rw [ite_eq_right (by
              intro hEq
              have h1 : 1 = aj := beq_iff_eq.mp hEq
              omega)]
            simpa [bkt, aj, Lj, Array.getD, hbi, Nat.sub_sub] using hAdmL
          | mid st =>
            have hStT : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            rw [hw] at hAdmM
            have hAdmL := hAdmM.2.2.2.2.2
            by_cases hLt : m < aj - 1
            · have hAjGe : m + 2 ≤ aj := by dsimp only [aj] at hLt ⊢; omega
              have hNe : ((st.t + 1 == if sj then bkt.a1 else bkt.a0) = false) := beq_false_of_ne (by dsimp only [aj] at hAjGe; omega)
              rw [hNe] at hAdmL
              simp only [hLt, ↓reduceIte, lCur, eCur, remVerts, remEdges,
                show aj ≥ m + 2 from hAjGe,
                show eTot = gc.K - bkt.a0 - bkt.a1 by dsimp [eTot]; rw [hK],
                show sMaxEff = (if gc.allowC6 then 2 else if gc.allowC4 then 1 else 0) by dsimp [sMaxEff]; rw [hAc4, hAc6],
                ← hGmc, ← hGmt, ← hGNxtEq]
              rw [hw]; dsimp only [dagNodeLCur, dagNodeECur]
              rw [ite_eq_right (by intro hb; have := beq_iff_eq.mp hb; omega)]
              simpa [hStT, bkt, aj, Lj, Array.getD, hbi] using hAdmL
            · have hEq : ((st.t + 1 == if sj then bkt.a1 else bkt.a0) = true) := beq_iff_eq.mpr (by dsimp only [aj] at hLt hm ⊢; omega)
              rw [hEq] at hAdmL
              simp only [hLt, ↓reduceIte, lCur, ← hGNxtEq]
              rw [hw]; dsimp only [dagNodeLCur]
              rw [ite_eq_left (beq_iff_eq.mpr (by omega))]
              simpa [hStT, bkt, aj, Lj, Array.getD, hbi] using hAdmL
        have hEmitQ : ∀ (a : SectorBuildAcc) (hWa : SectorAccWF (m + 1) a)
            (hEa : SectorAccExt accB a) (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
            (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
            stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt ch fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
            h3B = stepH3B cert.hd.gmm ch →
            D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi []) bkt aj m srcId lCur eCur
              (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
              a ch.toBlockKind ch.earDelta ch.tipFanSum (outerToV302 oL) (outerToV302 oR)
              oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
            Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi []) bkt aj m srcId lCur eCur
              (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
              a ch.toBlockKind ch.earDelta ch.tipFanSum (outerToV302 oL) (outerToV302 oR)
              oRG oRT oLG oLT fb bb cb ieb svb h3B) := by
          intro a hWa hEa oL oR oRG oRT oLG oLT fb bb cb ieb svb h3B hBlk h3Eq hExtEm
          have hStExtA : D2BuilderStateExt st0 a.2.2.2.2.2.2 := d2BuilderStateExt_trans hStExtB hEa.st_ext
          have hNdEqBA : accB.1.getD srcId default = accA.1.getD srcId default := hNdEqB.trans hNdEqA.symm
          have hNdEqAB : a.1.getD srcId default = accA.1.getD srcId default := (hEa.nds_eq srcId hSrcB).trans hNdEqBA
          have hNdMA : NodeKeyMatches secTag xyOn bkt sj aj a.2.2.2.2.1 (a.1.getD srcId default) srcNode := by
            rw [hNdEqAB, ← hNdEqBA]; exact nodeKeyMatches_mono hEa.vl_le hEa.vl_eq hNdMB
          have hSubMA : IsSubseq pathM a.2.1.toList := by
            obtain ⟨tl, hTl⟩ := hEa.trs_ext
            exact isSubseq_trans_l hSubMB (by rw [hTl]; exact isSubseq_append_right_l _ _)
          subst h3Eq
          rw [hGAddV_eq.trans hSNxtG]
          have hRes := emitCand302_buildSoo_and_match (sb := sb) hDen hEqDen hEq8 hGam hFlags hE1 hbi
            hFin maps rtb hIlam hWa (lt_of_lt_of_le hSrcB hEa.nds_le)
            (hStExtA.secTag_eq.trans hSec) (hStExtA.keepO3Gb_eq.trans hK3)
            (hStExtA.e1Flag_eq.trans hE1S) (hStExtA.hasH3_eq.trans hH3S) (hStExtA.mFrac_eq.trans hMF)
            hSt0H3 hGmm hAdmM hSrcT hNdMA fb bb cb ieb svb gLC radScur radSB hGLC hRadS hRadSEq
            oL oR oRG oRT oLG oLT
            hBlk
            (by rw [← hNdEqAB] at hExtEm; rw [show gAddV = if m < aj - 1 then gNxt else 0 from hGAddV_eq.trans hSNxtG] at hExtEm; exact hExtEm)
          obtain ⟨dstId, tr, hDstLt, hDstMem, hTrsEq, hTrS, hTrD, hNdDst, hTrM⟩ := hRes
          have hH3VD : (decide (3 ≤ cert.hd.gmm) &&
              decide (m < (if sj then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1
                          else (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0) - 1) &&
              decide (cert.hd.gmm ≤ gNxt)) = h3V := rfl
          rw [hH3VD, hNdEqAB] at hDstLt hDstMem hTrsEq hNdDst
          refine ⟨tr, dstId, by rw [hTrsEq]; exact isSubseq_append_singleton_l hSubMA,
            hDstLt, hDstMem, hTrS, hTrD, hNdDst, hTrM⟩
        unfold sectorStepSNxt_302 at hExtB ⊢
        dsimp only at hExtB ⊢
        rw [show (accB.2.2.2.2.2.2.hasH3 && decide (m < aj - 1) && decide ((sigToSig302 sNxt).g ≥ cert.hd.gmm)) = h3V by
          rw [hH3B]; dsimp only [h3V]
          by_cases hL : m < aj - 1
          · have hNe : (m + 1 == aj) = false := beq_false_of_ne (by omega)
            simp only [hL, decide_true, Bool.and_true, sNxt, hNe, Bool.false_eq_true, ↓reduceIte, sigToSig302, ge_iff_le]
          · simp only [hL, decide_false, Bool.and_false, Bool.false_and]] at hExtB ⊢
        have hmLtAj : m < aj := Nat.lt_of_succ_le hm
        cases hChEq : ch with
        | c2 =>
          have hNo00 := hNoC200Step m hmLtAj hChEq
          have hC2Guard : (accB.2.2.2.2.2.2.forbidC200 && (sigToSig302 sCur).xb == 0 && (sigToSig302 sNxt).xb == 0 &&
              (sigToSig302 sCur).g == 0 && (sigToSig302 sNxt).g == 0) = false := by
            rw [hFcB]
            cases hB : (cert.hd.fc200 && (sigToSig302 sCur).xb == 0 && (sigToSig302 sNxt).xb == 0 &&
              (sigToSig302 sCur).g == 0 && (sigToSig302 sNxt).g == 0) with
            | false => rfl
            | true =>
              exfalso
              simp only [Bool.and_eq_true, beq_iff_eq] at hB
              exact hNo00 ⟨hB.1.1.1.1,
                by have h := hB.1.1.1.2; cases hw : srcNode with
                   | root =>
                     exfalso; dsimp only [sCur, dagNodeSCur, sigToSig302] at h; rw [hw] at h
                     cases sj <;> cases hX : xyOn <;> simp [hX] at h
                   | mid st =>
                     dsimp only [sCur, dagNodeSCur, sigToSig302] at h; rw [hw] at h
                     dsimp only [srcNode] at hw; rw [hw]
                   | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim,
                by have h := hB.1.1.2; dsimp only [sNxt, sigToSig302] at h
                   rw [hLastEq]; cases hD : decide ((m + 1 == aj) = true)
                   · rfl
                   · exfalso; have hm1 : m + 1 = aj := beq_iff_eq.mp (of_decide_eq_true hD)
                     simp only [hm1] at h
                     cases sj <;> cases hX : xyOn <;> simp [hX] at h,
                by have h := hB.1.2; cases hw : srcNode with
                   | root =>
                     dsimp only [sCur, dagNodeSCur, sigToSig302] at h; rw [hw] at h
                     dsimp only [srcNode] at hw; rw [hw]
                     cases sj <;> simpa [bkt, xyOn, array_getD_eq_getElem cert.activeBkts hbi] using h
                   | mid st =>
                     dsimp only [sCur, dagNodeSCur, sigToSig302] at h; rw [hw] at h
                     dsimp only [srcNode] at hw; rw [hw]; exact h
                   | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim,
                by have h := hB.2; dsimp only [sNxt, sigToSig302] at h
                   rw [hLastEq]; cases hD : decide ((m + 1 == aj) = true)
                   · simp only [Bool.false_eq_true, ↓reduceIte]
                     have hne : m + 1 ≠ aj := fun he => by simp [he] at hD
                     rw [ite_eq_right (by intro hb; exact hne (beq_iff_eq.mp hb))] at h
                     exact h
                   · have hm1 : m + 1 = aj := beq_iff_eq.mp (of_decide_eq_true hD)
                     simp only [hm1] at h
                     simp only [↓reduceIte]; cases sj <;> simpa [bkt, xyOn, array_getD_eq_getElem cert.activeBkts hbi] using h⟩
          have hC2E := sectorStepC2_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hWFB hSrcB
          have hC4E := sectorStepC4_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hC2E.1 (lt_of_lt_of_le hSrcB hC2E.2.nds_le)
          have hC6E := sectorStepC6_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hC4E.1
            (lt_of_lt_of_le hSrcB (hC2E.2.nds_le.trans hC4E.2.nds_le))
          refine hMonoQ _ _ (sectorAccExt_trans hC4E.2 hC6E.2) ?_
          have hExtC2 : D2BuilderStateExt (sectorStepC2_302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot
              (if sj then 1 else 0) aj Lj sMaxEff m remVerts remEdges srcId lCur eCur dJ
              (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB).2.2.2.2.2.2 stFin :=
            d2BuilderStateExt_trans (sectorAccExt_trans hC4E.2 hC6E.2).st_ext hExtB
          unfold sectorStepC2_302 at hExtC2 ⊢
          rw [hC2Guard] at hExtC2 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hExtC2 ⊢
          have hOk2 : (if m < aj - 1 then lCur + gAddV ≤ Lj && Lj - (lCur + gAddV) ≤ remVerts * cert.hd.gmc + min (eTot - eCur) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV == Lj) = true := by
            simpa [hChEq, D2StepChoice.tipFanSum, D2StepChoice.earDelta] using hOkLAdm
          rw [hOk2] at hExtC2 ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExtC2 ⊢
          have hOC2 : oBetween302 accB.2.2.2.2.2.2.secTag xyOn (sigToSig302 sCur) (sigToSig302 sNxt) (if sj then 1 else 0) lCur Lj bkt.gX bkt.gY =
              outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur) := by
            rw [hSecB]; exact oBetween302_eq_outerToV302 secTag xyOn bkt sj sCur sNxt lCur
          rw [hOC2] at hExtC2 ⊢
          have hC2 := getC2_302_ext hWFB.st_wf (sigToSig302 sCur) (sigToSig302 sNxt)
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur)) dJ (if sj then 1 else 0) xyOn glSo1 glSo2
          generalize hR2 : getC2_302 accB.2.2.2.2.2.2 (sigToSig302 sCur) (sigToSig302 sNxt)
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur)) dJ (if sj then 1 else 0) xyOn glSo1 glSo2 = r2 at hC2 hExtC2 ⊢
          rcases r2 with ⟨f2, ie2, s2⟩
          dsimp only at hC2 hExtC2 ⊢
          have hEmitC2 := emitCand302_wf_ext (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (aj := aj) (t := m) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V)
            hmLtAj (sectorAccWF_of_st hWFB hC2.1) hSrcB .c2 0 0
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur))
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur))
            (min (sigToSig302 sNxt).g 2) (sigToSig302 sNxt).tp (min (sigToSig302 sCur).g 2) (sigToSig302 sCur).tp
            f2 [] [] ie2 [] false
          have hExtS2 : D2BuilderStateExt s2 stFin := d2BuilderStateExt_trans hEmitC2.2.st_ext hExtC2
          have hR2' : getC2_302 accB.2.2.2.2.2.2 (sigToSig302 sCur) (sigToSig302 sNxt)
              (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur)) (vertToV302 (.deep (aj + 2)))
              (if sj then 1 else 0) xyOn glSo1 glSo2 = (f2, ie2, s2) := hR2
          have hM2 := getC2_302_exact_atoms hWFB.st_wf hFin maps rtb sb.gamMeta sb.hd_den_pos hIlam
            secTag xyOn hSecB sCur sNxt hPt1 hPt2
            (oBetween secTag xyOn bkt sj sCur sNxt lCur) (aj + 2) sj glSo1 glSo2 _ _ hQ1 hQ2
            (by rw [hR2']; exact hExtS2)
          rw [hR2'] at hM2
          have hSnTp : sNxt.isTip = false := by dsimp [sNxt]; split_ifs <;> rfl
          have hScTp : sCur.isTip = false := by
            change (dagNodeSCur secTag xyOn sj bkt srcNode).isTip = false
            cases srcNode with
            | root => dsimp [dagNodeSCur]; split_ifs <;> rfl
            | mid _ => rfl
            | endNode _ => rfl
          have hEmitQ2 := hEmitQ (accB.1, accB.2.1, accB.2.2.1, accB.2.2.2.1, accB.2.2.2.2.1, accB.2.2.2.2.2.1, s2)
            (sectorAccWF_of_st hWFB hC2.1) (sectorAccExt_of_st hC2.2)
            (oBetween secTag xyOn bkt sj sCur sNxt lCur) (oBetween secTag xyOn bkt sj sCur sNxt lCur)
            (min sNxt.g 2) 0 (min sCur.g 2) 0 f2 [] [] ie2 [] false
          rw [hChEq] at hEmitQ2
          dsimp only [D2StepChoice.toBlockKind, D2StepChoice.earDelta, D2StepChoice.tipFanSum] at hEmitQ2
          have hSnTp0 : (sigToSig302 sNxt).tp = 0 := by simp [sigToSig302, hSnTp]
          have hScTp0 : (sigToSig302 sCur).tp = 0 := by simp [sigToSig302, hScTp]
          rw [hSnTp0, hScTp0] at hExtC2 ⊢
          change Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi []) bkt aj m srcId lCur eCur (accA.1.getD srcId default)
            (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
            (accB.1, accB.2.1, accB.2.2.1, accB.2.2.2.1, accB.2.2.2.2.1, accB.2.2.2.2.2.1, s2) .c2 0 0
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur))
            (outerToV302 (oBetween secTag xyOn bkt sj sCur sNxt lCur))
            (min sNxt.g 2) 0 (min sCur.g 2) 0 f2 [] [] ie2 [] false)
          refine hEmitQ2 ?_ rfl hExtC2
          dsimp only [stepBlkProp]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, hM2.1, rfl, rfl, hM2.2, rfl, ?_⟩
          cases hw : srcNode with
          | root =>
            have hm0 : m = 0 := by rw [hw] at hSrcT; exact hSrcT.symm
            subst hm0
            simp only [buildD2StepSpec, stepFanC, stepPaidVerts, sCur, sNxt, lCur, aj, secTag, xyOn, sjt,
              hFlags, hw, dagNodeSCur, dagNodeLCur, Bool.decide_eq_true, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, List.append_nil]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
          | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          | mid st =>
            have hPos : 0 < st.t := by rw [hw] at hAdmM; exact hAdmM.1
            have htEq : st.t = m := by rw [hw] at hSrcT; exact hSrcT
            subst htEq
            simp only [buildD2StepSpec, stepFanC, stepPaidVerts, sCur, sNxt, lCur, aj, secTag, xyOn, sjt,
              hFlags, hw, dagNodeSCur, dagNodeLCur, hPos, hRadSEq, Bool.decide_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
        | c4 gT =>
          have hC4Adm : cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt ∧ eCur + 1 ≤ eTot := by
            rw [← hAc4, ← hGmt, show eTot = gc.K - bkt.a0 - bkt.a1 by dsimp [eTot]; rw [hK]]
            cases hw : srcNode with
            | root =>
              rw [hw] at hAdmM; dsimp only [eCur]; rw [hw]
              have h := hAdmM.2.2.1; simp only [hChEq] at h
              exact ⟨h.1, h.2.1, h.2.2.1, by dsimp only [dagNodeECur]; simpa [bkt, hbi] using h.2.2.2⟩
            | mid st =>
              rw [hw] at hAdmM; dsimp only [eCur]; rw [hw]
              have h := hAdmM.2.2.2.2.1; simp only [hChEq] at h
              exact ⟨h.1, h.2.1, h.2.2.1, by dsimp only [dagNodeECur]; exact Nat.succ_le_of_lt (by simpa [bkt, hbi] using h.2.2.2)⟩
            | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          have hC2E := sectorStepC2_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hWFB hSrcB
          have hC4E1 := sectorStepC4_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hC2E.1 (lt_of_lt_of_le hSrcB hC2E.2.nds_le)
          have hC6E := sectorStepC6_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
            (gAddV := gAddV) (h3V := h3V) hmLtAj hC4E1.1
            (lt_of_lt_of_le hSrcB (hC2E.2.nds_le.trans hC4E1.2.nds_le))
          refine hMonoQ _ _ hC6E.2 ?_
          have hExtC4 : D2BuilderStateExt (sectorStepC4_302 cert sb.gamMeta (sb.bktGams.getD bi []) bkt eTot
              (if sj then 1 else 0) aj Lj sjt sMaxEff m remVerts remEdges srcId lCur eCur dJ
              (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V _).2.2.2.2.2.2 stFin :=
            d2BuilderStateExt_trans hC6E.2.st_ext hExtB
          unfold sectorStepC4_302 at hExtC4 ⊢
          rw [show (!cert.hd.ac4 || decide (eCur + 1 > eTot)) = false by simp [hC4Adm.1]; omega] at hExtC4 ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hExtC4 ⊢
          refine foldl_find_hit_src_ext (List.range cert.hd.gmt) _
            (fun _ _ hw hs => sectorStepC4Body_302_wf_ext (by omega) hw hs _)
            (x0 := gT - 1) (List.mem_range.mpr (by omega)) Q hMonoQ _ hC2E.1
            (lt_of_lt_of_le hSrcB hC2E.2.nds_le) hExtC4 ?_
          intro accX hWFX hECX hSrcX hExtX
          have hStExtX : D2BuilderStateExt st0 accX.2.2.2.2.2.2 := d2BuilderStateExt_trans hStExtB (sectorAccExt_trans hC2E.2 hECX).st_ext
          have hOk4 : (if m < aj - 1 then lCur + gAddV + gT ≤ Lj && Lj - (lCur + gAddV + gT) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 1)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + gT == Lj) = true := by
            simpa [hChEq, D2StepChoice.tipFanSum, D2StepChoice.earDelta] using hOkLAdm
          have hEmitQ4 : ∀ (a : SectorBuildAcc), SectorAccWF (m + 1) a → SectorAccExt accB a →
              ∀ (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
                (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
              stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt (.c4 gT) fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
              h3B = stepH3B cert.hd.gmm (.c4 gT) →
              D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
                (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
                (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
                a .c4 1 gT (outerToV302 oL) (outerToV302 oR)
                oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
              Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
                (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
                (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
                a .c4 1 gT (outerToV302 oL) (outerToV302 oR)
                oRG oRT oLG oLT fb bb cb ieb svb h3B) := by
            intro a hWa hEa oL oR oRG oRT oLG oLT fb bb cb ieb svb h3B hBlk h3Eq hExtEm
            have h := hEmitQ a hWa hEa oL oR oRG oRT oLG oLT fb bb cb ieb svb h3B
            rw [hChEq] at h
            exact h hBlk h3Eq hExtEm
          exact sectorStepC4Body_exact_branch (sb := sb) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (nd := accA.1.getD srcId default) (prevOV := prevOV) (gAddV := gAddV) (h3V := h3V) (radSB := radSB)
            hDen hEqDen hEq8 hGam hFlags hE1 hbi hFin hSec hK3 hE1S hH3S hMF maps rtb hIlam
            hmLtAj rfl rfl rfl
            (fun e he => by rw [he] at hAdmM; exact hAdmM.elim)
            (fun st hs => by rw [hs] at hAdmM; exact hAdmM.1)
            hSrcT hPt1 hPt2 rfl rfl rfl
            hGLC hQ1 hQ2 hRadB hRadBEq hRadSEq hC4Adm.2.1 hOk4 hWFX (sectorAccExt_trans hC2E.2 hECX)
            hStExtX hSrcX hEmitQ4 hExtX
        | c6 diag gA gB =>
          have hC6Adm : cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt ∧ eCur + 2 ≤ eTot := by
            rw [← hAc6, ← hGmt, show eTot = gc.K - bkt.a0 - bkt.a1 by dsimp [eTot]; rw [hK]]
            cases hw : srcNode with
            | root =>
              rw [hw] at hAdmM; dsimp only [eCur]; rw [hw]
              have h := hAdmM.2.2.1; simp only [hChEq] at h
              exact ⟨h.1, h.2.1, h.2.2.1, by dsimp only [dagNodeECur]; simpa [bkt, hbi] using h.2.2.2⟩
            | mid st =>
              rw [hw] at hAdmM; dsimp only [eCur]; rw [hw]
              have h := hAdmM.2.2.2.2.1; simp only [hChEq] at h
              exact ⟨h.1, h.2.1, h.2.2.1, by dsimp only [dagNodeECur]; simpa [bkt, hbi] using h.2.2.2⟩
            | endNode _ => rw [hw] at hAdmM; exact hAdmM.elim
          have hC2E := sectorStepC2_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur)
            (gAddV := gAddV) (h3V := h3V) (by omega) hWFB hSrcB
          have hC4E := sectorStepC4_302_wf_ext (cert := cert) (gamMeta := sb.gamMeta) (bktGams := sb.bktGams.getD bi [])
            (bkt := bkt) (eTot := eTot) (sj := if sj then 1 else 0) (aj := aj) (Lj := Lj) (sjt := sjt) (sMaxEff := sMaxEff)
            (t := m) (remVerts := remVerts) (remEdges := remEdges) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (tau := dJ) (nd := accA.1.getD srcId default) (sCur := sigToSig302 sCur) (sNxt := sigToSig302 sNxt)
            (prevOV := prevOV) (xyOn := xyOn) (gLC := gLC) (glSo1 := glSo1) (glSo2 := glSo2) (radScur := radScur) (radBlk := radBlk)
            (gAddV := gAddV) (h3V := h3V) (by omega) hC2E.1 (lt_of_lt_of_le hSrcB hC2E.2.nds_le)
          have hE24 := sectorAccExt_trans hC2E.2 hC4E.2
          unfold sectorStepC6_302 at hExtB ⊢
          rw [show (!cert.hd.ac6 || decide (eCur + 2 > eTot)) = false by simp [hC6Adm.1]; omega] at hExtB ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hExtB ⊢
          refine foldl_find_hit_src_ext (List.range (cert.hd.gmt + 1)) _
            (fun _ _ hw hs => foldl_wf_ext_src _ _ (fun _ _ hw' hs' => sectorStepC6B_302_wf_ext (by omega) hw' hs' _) _ hw hs)
            (x0 := gA) (List.mem_range.mpr (by omega)) Q hMonoQ _ hC4E.1
            (lt_of_lt_of_le hSrcB hE24.nds_le) hExtB ?_
          intro accA6 hWFA6 hECA6 hSrcA6 hExtA6
          refine foldl_find_hit_src_ext (List.range (cert.hd.gmt + 1)) _
            (fun _ _ hw hs => sectorStepC6B_302_wf_ext (by omega) hw hs _)
            (x0 := gB) (List.mem_range.mpr (by omega)) Q hMonoQ accA6 hWFA6 hSrcA6 hExtA6 ?_
          intro accX hWFX hECX hSrcX hExtX
          have hStExtX : D2BuilderStateExt st0 accX.2.2.2.2.2.2 :=
            d2BuilderStateExt_trans hStExtB (sectorAccExt_trans hE24 (sectorAccExt_trans hECA6 hECX)).st_ext
          have hOk6 : (if m < aj - 1 then lCur + gAddV + gA + gB ≤ Lj && Lj - (lCur + gAddV + gA + gB) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 2)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + gA + gB == Lj) = true := by
            have := hOkLAdm; dsimp only [D2StepChoice.tipFanSum, D2StepChoice.earDelta] at this
            rw [hChEq] at this
            by_cases hL : m < aj - 1
            · simp only [gAddV, hL, ↓reduceIte] at this ⊢
              rw [show lCur + sNxt.g + gA + gB = lCur + sNxt.g + (gA + gB) by omega]; exact this
            · simp only [gAddV, hL, ↓reduceIte, Nat.add_zero] at this ⊢
              rw [show lCur + gA + gB = lCur + (gA + gB) by omega]; exact this
          have hEmitQ6 : ∀ (a : SectorBuildAcc), SectorAccWF (m + 1) a → SectorAccExt accB a →
              ∀ (oL oR : D2OuterLabel) (oRG oRT oLG oLT : Nat)
                (fb bb : List Nat) (cb : List D2CutOption) (ieb : List Nat) (svb : List V302) (h3B : Bool),
              stepBlkProp sb gc bi stFin maps rtb hIlam sj m srcNode gNxt (.c6 diag gA gB) fb bb cb ieb svb radSB oL oR oRG oRT oLG oLT →
              h3B = stepH3B cert.hd.gmm (.c6 diag gA gB) →
              D2BuilderStateExt (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
                (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
                (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
                a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
                oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2 stFin →
              Q (emitCand302 sb.gamMeta (sb.bktGams.getD bi [])
                (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) aj m srcId lCur eCur
                (accA.1.getD srcId default) (sigToSig302 sCur) (sigToSig302 sNxt) prevOV xyOn gLC radScur gAddV h3V
                a (.c6 diag) 2 (gA + gB) (outerToV302 oL) (outerToV302 oR)
                oRG oRT oLG oLT fb bb cb ieb svb h3B) := by
            intro a hWa hEa oL oR oRG oRT oLG oLT fb bb cb ieb svb h3B hBlk h3Eq hExtEm
            have h := hEmitQ a hWa hEa oL oR oRG oRT oLG oLT fb bb cb ieb svb h3B
            rw [hChEq] at h
            exact h hBlk h3Eq hExtEm
          exact sectorStepC6B_exact_branch (sb := sb) (srcId := srcId) (lCur := lCur) (eCur := eCur)
            (nd := accA.1.getD srcId default) (prevOV := prevOV) (gAddV := gAddV) (h3V := h3V) (radSB := radSB)
            hDen hEqDen hEq8 hGam hFlags hE1 hbi hFin hSec hK3 hTie hE1S hH3S hMF maps rtb hIlam
            hmLtAj rfl rfl rfl
            (fun e he => by rw [he] at hAdmM; exact hAdmM.elim)
            (fun st hs => by rw [hs] at hAdmM; exact hAdmM.1)
            hSrcT hPt1 hPt2 rfl rfl rfl
            hGAddV_eq hGLC hQ1 hQ2 hRadB hRadBEq hRadSEq hOk6 hWFX
            (sectorAccExt_trans hE24 (sectorAccExt_trans hECA6 hECX))
            hStExtX hSrcX hMonoQ hEmitQ6 hExtX
      obtain ⟨tr, dstId, hSub1, hDstLt, hDstMem, hTrS, hTrD, hNd1, hTrM1⟩ := hSecQ
      refine ⟨pathM ++ [tr], dstId, hSub1, by simp [hLenM], hDstLt, hDstMem, ?_, hNd1, ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hWalkM]; simp [hTrS, hTrD]
      · intro r hr
        by_cases hLt : r < m
        · rw [List.getD_eq_getElem _ _ (by simp [hLenM]; omega), List.getElem_append_left (by omega)]
          have := hTrsM r hLt; rw [List.getD_eq_getElem _ _ (by omega)] at this; exact this
        · have hEq : r = m := by omega
          subst hEq
          rw [List.getD_eq_getElem _ _ (by simp [hLenM]), List.getElem_append_right (by omega)]
          simp only [hLenM, Nat.sub_self, List.getElem_cons_zero]
          exact hTrM1
  -- Wait: use `P_src` carrying `SectorAccExt initL a` so `nd = accM.1.getD srcId default`, `prevOV`, `secTag`, etc. are immediate.
  obtain ⟨pathRaw, endIdRaw, hSubRaw, hLenRaw, hEndLtRaw, hEndMemRaw, hWalkRaw, hNdRaw, hTrsRaw⟩ := hInv aj le_rfl
  obtain ⟨eEnd, hEndEq⟩ : ∃ eEnd, walkNode gc bi bkt sj aj gNxtFn chFn aj le_rfl = .endNode eEnd := by
    have h := hWalkH3 aj le_rfl; cases hw : walkNode gc bi bkt sj aj gNxtFn chFn aj le_rfl with
    | root =>
      rw [hw] at h; have hAj2 : 2 ≤ aj := hAjGe2; dsimp only at h
      exact absurd h (by dsimp only [aj] at hAj2 ⊢; omega)
    | mid st =>
      exfalso
      have hAj2 : 2 ≤ aj := hAjGe2
      have hAj1 : aj - 1 < aj := by dsimp only [aj] at hAj2 ⊢; omega
      have hAj1Le : aj - 1 ≤ aj := Nat.le_of_lt hAj1
      have hAdmLast := hWalkAdm (aj - 1) hAj1
      have hSucc : walkNode gc bi bkt sj aj gNxtFn chFn (aj - 1 + 1) (by dsimp only [aj] at hAj2 ⊢; omega) = .mid st := by
        convert hw using 2; dsimp only [aj] at hAj2 ⊢; omega
      change (buildD2StepSpec gc bi bkt sj (walkNode gc bi bkt sj aj gNxtFn chFn (aj - 1) hAj1Le)
        (gNxtFn ⟨aj - 1, hAj1⟩) (chFn ⟨aj - 1, hAj1⟩)).dst = .mid st at hSucc
      unfold buildD2StepSpec at hSucc; dsimp only at hSucc
      have htPrev : (match walkNode gc bi bkt sj aj gNxtFn chFn (aj - 1) hAj1Le with | .root => 0 | .mid s => s.t | .endNode _ => 0) = aj - 1 := by
        have hP := hWalkH3 (aj - 1) hAj1Le
        cases hwP : walkNode gc bi bkt sj aj gNxtFn chFn (aj - 1) hAj1Le with
        | root => rw [hwP] at hP; exact hP.symm
        | mid s => rw [hwP] at hP; exact hP.1
        | endNode _ => rw [hwP] at hAdmLast; exact hAdmLast.elim
      cases hwP : walkNode gc bi bkt sj aj gNxtFn chFn (aj - 1) hAj1Le with
      | endNode _ => rw [hwP] at hAdmLast; exact hAdmLast.elim
      | root =>
        rw [hwP] at htPrev hSucc; dsimp only at htPrev hSucc
        have hIf : decide ((0 + 1 == if sj then bkt.a1 else bkt.a0) = true) = true :=
          decide_eq_true (beq_iff_eq.mpr (by dsimp only [aj] at htPrev hAj2; omega))
        rw [ite_eq_left hIf] at hSucc; cases hSucc
      | mid s =>
        rw [hwP] at htPrev hSucc; dsimp only at htPrev hSucc
        have hIf : decide ((s.t + 1 == if sj then bkt.a1 else bkt.a0) = true) = true :=
          decide_eq_true (beq_iff_eq.mpr (by dsimp only [aj] at htPrev hAj2; omega))
        rw [ite_eq_left hIf] at hSucc; cases hSucc
    | endNode e => exact ⟨e, rfl⟩
  rw [hEndEq] at hNdRaw
  have hPr := pruneSector302_exact_path hRange.1.nds_pos hRange.1.trs_lt hRange.1.nx_lt hSubRaw hEndMemRaw hWalkRaw
  obtain ⟨path, endId, hSub, hLen, hEndMem, hEndLt, hWalk, hKeyEq, hAtoms⟩ := hPr
  dsimp only [pruneSector302] at hKeyEq ⊢
  refine ⟨hRange.1.st_wf, hRange.2.2.2.2.2.2, path, endId, eEnd, hEndEq, hSub, hLen.trans hLenRaw,
    hEndMem, hEndLt, hWalk, ?_, ?_, ?_, ?_, ?_, ?_, hNdRaw.2.2.2.2.2.2.2.2.2.2.2.2.1, hNdRaw.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · rw [hKeyEq]; exact hNdRaw.2.2.2.1
  · rw [hKeyEq]; exact hNdRaw.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hKeyEq]; exact hNdRaw.2.2.2.2.2.2.2.1
  · rw [hKeyEq]; exact hNdRaw.2.2.2.2.2.2.2.2.1
  · rw [hKeyEq]; exact hNdRaw.2.2.2.2.2.2.2.2.2.1
  · rw [hKeyEq]; exact hNdRaw.2.2.2.2.2.2.2.2.2.2.1
  · intro r
    have hA := hAtoms r.val (by omega)
    have hM := hTrsRaw r.val r.isLt
    exact ⟨hA.1.symm ▸ hM.1, hA.2.1.symm ▸ hM.2.1, hA.2.2.1.symm ▸ hM.2.2.1,
      hA.2.2.2.1.symm ▸ hM.2.2.2.1, by rw [hA.2.2.2.2.1, hA.2.2.2.2.2.1]; exact hM.2.2.2.2⟩


end DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment
