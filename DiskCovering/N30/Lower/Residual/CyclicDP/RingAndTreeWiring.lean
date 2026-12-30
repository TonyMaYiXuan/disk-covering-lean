module

public import DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
Final caller-side witness closure wiring `OneDeep.ExclusionBridge`, `CyclicDP.WitnessConstruction`,
`Frontend.OverflowBounds`, `OuterShellDecomposition`, `Oracles.OracleAdapter`,
`Bridges.NativeAuxGlobal`, `ActivePartitionTable`, and `ShardExtract` together:

1. **Final Clean `d = 1` Closure (`d1_clean_final_closed`)**:
   - Unconditionally discharges `hNoP3` via `Frontend.OverflowBounds.noP3_pureShell_of_cover`
     and `hB1516` via `Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover`.
   - Constructs `CertifiedK2Oracle` directly via `Oracles.OracleAdapter.CertifiedK2Oracle.ofFastEvaluators`
     from `D1FastK2Sound` (with canonical instantiation from `VoronoiK2OnlineUbSound`).
   - Wires directly to `ShardExtract.extract_ringCoverPart00_d1_40` (`Certificates.RingCover.Part00Online`).
2. **Unconditional Clean / Single-Ear / Fan-Degree / Zero-Fan / Skeleton-Lookup Discharges**:
   - Discharges `oooBoundaryEdges D = ∅` for all `B ∈ {15..19}` when `e1 = 0, q = 0` and
     extracts the unique isolated ear `kEar` with `oooBoundaryEdges D = {boundaryPrev D kEar, kEar}`
     for all `B ∈ {15..19}` when `e1 = 1, q = 0` via `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`.
   - Discharges `maxFanDegree`, `hMaxCore`, `hTipLe`, and `hGMax` directly from
     `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB` and `CoveragePartition.DomainBox`.
   - Discharges `hNoOrd00` from `zeroFanCount D ≤ 1` (including any `BH` domain box).
   - Provides computable dihedral skeleton search (`findSkelIdxByHShellDihedral`,
     `findPTreeSkelCatalogMatch`) constructing `SkelCatalogMatch` automatically.
3. **Enhanced Raw `k301` Witness & Geometric `K301FullRoleLedger` / `K301ExcisedRoleLedger` Builders**:
   - Preserves `tb.den = cert.den`, `0 < tb.den`, `tb.modeId = cert.modeId`,
     `tb.psiMode = cert.psiMode`, and `psiMode = 0 → psiMap = 0` from `checkNativePayload`.
   - Constructs exact antisymmetric `(lxInt, leInt)` edge fluxes (`canonicalEdgeFlux301`)
     on any strict Voronoi cover `D` via `BndTable301.eLxLe_antisymm`, `D.owner_injective`,
     and `directed_edge_unique`.
   - Builds `K301FullRoleLedger` directly from `OuterShellDecomposition.coreBlockCover_of_cover`
     and `CyclicDP.AutomatonSpec.{coreStepFaces_partition, coreStepBnd_partition}`, and
     `K301ExcisedRoleLedger` directly from `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`
     with automatic `psiMode ∈ {0, 3}` endpoint cancellation.
4. **Master Final `CyclicDP` & `PartitionTree` (`PhysLeaf` / `Cand` / `K5`) Entrypoints**:
   - `cyclicDP_final_closed`, `cyclicDP_clean_final_closed`, `cyclicDP_excisedEar_final_closed`,
     and `cyclicDP_gBounds_final_closed` wired directly to `ShardExtract.extract_cyclicDP_bundle`.
   - Computable `checkPhysLeafOnlineK2` (`VoronoiK2OnlineUbSound → PhysLeafK2Valid`),
     `checkCand21K1Iso` (`OuterShellDecomposition.candLeaf_forward_excluded_of_clean_cover` +
     `Frontend.CandidateExit`), and `GlobalOracleK5ShardWitness` (`ShardExtract` + `Bridges.NativeAuxGlobal`).
   - `partitionTree_final_closed` and `partitionTree_skelPartition_final_closed` wired directly
     to `ShardExtract` (`PartitionTree` + `GlobalOracle` + `CyclicDP`) and `ActivePartitionTable`.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Energy.Schur
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique)
open DiskCovering.N30.Lower.Residual.Interface (Q0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree oooBoundaryEdges pureShellSites
   singleEarCount quadCapCount singleEarIndices earOwnedEdges isSingleEar
   isRawOOOEars isQuadCap boundaryPrev boundaryNext_prev boundaryShift
   boundaryShift_zero boundaryShift_eq_iff seven_le_boundary
   boundaryEdgeFace maxFanDegree zeroFanCount attachedLeafCount doublePocketCount)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 IsSymmetricFaceSpec ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (CertifiedK2Oracle K2FaceCert K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier (D1RingLeafCert)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (D1ShiftedK2Wiring d1Clean40RowClasses)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodeD1RingLeavesFromPayload
   decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
  (rowLeavesFromList checkD1LeafBank40RowsFromPayload
   d1_clean_40_rows_core_payload_excluded
   d1_clean_40_rows_payload_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DomainSpec SkelMeta LeafObligation FixedSkeletonDPCert DPTransEdge PhysLeafCert
   validatePartitionTree wordInObligation decodePhysVecs)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (ownerStep_two_ownerPrev allTableFaceIdxs allTableBndIdxs allTablePiAngleNum)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover centralFaces checkFacesEdgesInCandidateLeafIso
   finset_toList_map_perm_of_step_partition)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (coreBlockCover_of_cover candLeaf_forward_excluded_of_clean_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301LocalAt buildE1StepTrace buildK301CycleSteps
   buildK301CycleSteps_length coreStepFaces coreStepBnd
   coreStepFaces_partition coreStepBnd_partition)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (FaceKey BndKeyInt OnlineK2Oracle K2Memo K2MemoSound k2Memo_empty_sound
   faceSpecOfKey bndSpecOfIntKey sortFace3 V301 Skel301 mkSkelMeta301
   BndTable301 K301FullMother K301FullItem K301FullCert decodeK301FullCert
   skel301WellFormed buildItem301RawGraph mkItem301RawCert buildAndCheckItem301
   checkK301FullLoop3 checkK301FullWithMemo checkK301FullFromArray
   checkK301FullFromPayload mkItem301Filter selectRawTermSpec K301ItemCertData
   K301ItemValid K301BundleValid stepBndEdgeCount)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace HermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalShellWord
   canonicalDihedralWord canonicalDihedralHShell canonicalK1Faces
   checkBundleSkelsMeta physTriFaceSpec physTriBndSpec PhysLeafK2Valid
   CyclicDPTableTelescoping)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound toOnlineK2Oracle toNKFaceSpec toNKBoundarySpec
   checkNativePayload checkNativePayload_eq native_checkK301FullFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (nkIvOps nkIvOps_sound nk_hermitian_payload_excluded_of_upperRadius
   nk_schur_payload_k1_excluded)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox gReqByB extractDomainPoint maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D3CyclicBundleSpec d3CyclicBundleTable D3GBoundsGroup d3GBoundsGroups
   SkeletonPartitionSpec skeletonPartitionTable)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (noP3_pureShell_of_cover ob2_one_deep_b15_b16_excluded_of_cover
   cleanSingleEarLayout_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_length canonicalDihedralWord_getD
   canonicalDihedralWord_le_maxFanDegree canonicalDihedralWord_earTip_ge_one
   canonicalDihedralWord_no_adj_zero_of_zeroFan_le_one
   excisedEarWord excisedCutPos maxFanDegree_le_max_core_tip
   domainPoint_mem_props regime_match_of_regimeSet
   checkSkel301EarTips K301ItemRawWitness
   K301FullRoleLedger K301ExcisedRoleLedger
   cyclicDP_telescoping_of_roleLedger_full cyclicDP_telescoping_of_roleLedger_e1
   NativeCyclicDPCellWitness native_cyclicDP_cell_closed
   native_cyclicDP_rawCycle_closed native_cyclicDP_gBounds_group_closed
   checkDPFilterCompat checkPhysLeafWordComplete physLeafK2Valid_of_nativeOnlineK2
   findSkelBySid findSkelBySid_mem checkHShellDihedralEq checkHShellDihedralEq_sound
   SkelCatalogMatch activePartition_skelRange_dispatch
   checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   NativePTActiveDischarge NativeCandDischarge NativeK5Discharge
   native_partitionTree_cell_closed native_partitionTree_skelPartition_closed)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
  (extract_ringCoverPart00_d1_40 extract_cyclicDP_bundle
   extract_ptree_bundle extract_physleaf_bundle
   extract_hermitian_bundle extract_schur_bundle)

open scoped BigOperators Classical

/-! ## Section 1: Final Clean `d = 1` Closure (`d1_clean_final_closed`) -/

/-- Abstract fast K2 face/boundary evaluator soundness contract for `D1` wiring. -/
structure D1FastK2Sound : Type where
  evalFace : FaceSpec → Int → Bool
  face_sound : ∀ (sp : FaceSpec) (b : Int), evalFace sp b = true →
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ)
  evalBnd : BoundarySpec → Int → Bool
  bnd_sound : ∀ (sp : BoundarySpec) (b : Int), AtScaleU30 sp → evalBnd sp b = true →
    ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
      boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ)

/-- Canonical instantiation of `D1FastK2Sound` directly from
`Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound` at tolerances `(tolFace, tolBnd)`. -/
def D1FastK2Sound.ofVoronoiK2Online (hSound : VoronoiK2OnlineUbSound)
    (tolFace tolBnd : Int) : D1FastK2Sound where
  evalFace sp b :=
    match NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec sp) tolFace with
    | some (v, _) => decide (v ≤ b)
    | none => false
  face_sound sp b hOk _ _ _ _ hDom := by
    cases hEv : NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec sp) tolFace with
    | none => simp [hEv] at hOk
    | some p =>
      rcases p with ⟨v, fb⟩
      simp only [hEv, decide_eq_true_eq] at hOk
      exact (hSound.face_sound (toNKFaceSpec sp) tolFace v fb hEv hDom).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hOk) S_pos_real.le)
  evalBnd sp b :=
    match NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolBnd with
    | some (v, _) => decide (v ≤ b)
    | none => false
  bnd_sound sp b hQ hOk _ _ _ _ hDom := by
    cases hEv : NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolBnd with
    | none => simp [hEv] at hOk
    | some p =>
      rcases p with ⟨v, fb⟩
      simp only [hEv, decide_eq_true_eq] at hOk
      exact (hSound.bnd_sound (toNKBoundarySpec sp) tolBnd v fb hQ hEv hDom).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hOk) S_pos_real.le)

/-- Per-leaf fast-K2 witness for `D1RingLeafCert`: supplies the shifted spec table,
computable `evalFace`/`evalBnd` checks, and `D1ShiftedK2Wiring`. -/
structure D1FastLeafWitness (F : D1FastK2Sound) (cert : D1RingLeafCert) : Type where
  faceBounds : Array Int
  bndBounds : Array Int
  faceSpec : Nat → FaceSpec
  bndSpec : Nat → BoundarySpec
  hFaceOrd : ∀ idx < faceBounds.size,
    (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx)
  hFaceEval : ∀ idx < faceBounds.size, F.evalFace (faceSpec idx) (faceBounds.getD idx 0) = true
  hBndScale : ∀ idx < bndBounds.size, AtScaleU30 (bndSpec idx)
  hBndEval : ∀ idx < bndBounds.size, F.evalBnd (bndSpec idx) (bndBounds.getD idx 0) = true
  wiring : D1ShiftedK2Wiring cert faceSpec faceBounds bndSpec bndBounds

/-- Build a `Oracles.OracleAdapter.CertifiedK2Oracle` directly via
`CertifiedK2Oracle.ofFastEvaluators` from any `D1FastLeafWitness`. -/
noncomputable def D1FastLeafWitness.toCertifiedK2Oracle
    {F : D1FastK2Sound} {cert : D1RingLeafCert} (W : D1FastLeafWitness F cert) :
    CertifiedK2Oracle W.faceBounds W.bndBounds #[] :=
  CertifiedK2Oracle.ofFastEvaluators
    F.evalFace F.face_sound
    F.evalBnd F.bnd_sound
    (fun _ _ => false) (fun _ _ h => Bool.false_ne_true h |>.elim)
    W.faceSpec W.hFaceOrd W.hFaceEval
    W.bndSpec W.hBndScale W.hBndEval
    (fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (fun _ hlt => by simp at hlt)

/-- Unconditional `hNoP3` discharge on any clean `d = 1` cover via
`Frontend.OverflowBounds.noP3_pureShell_of_cover`. -/
theorem d1_clean_noP3_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D) :
    ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1 :=
  fun s hs => (noP3_pureShell_of_cover D hT hR.1 s hs).1

/-- Unconditional `hB1516` (`OB2`) discharge on any clean `d = 1` cover via
`Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover`. -/
theorem d1_clean_b15_b16_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D)
    (hB : (D.B = 15 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8) ∨
          (D.B = 16 ∧ ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9)) :
    False :=
  ob2_one_deep_b15_b16_excluded_of_cover D hT hR.1 hR.2.1 (hB.imp And.left And.left)

/-- **Master Final Clean `d = 1` Closure (`d1_clean_final_closed`)**:
closes ALL of `RegimeD1Clean D` across `B ∈ {15..19}` with:
- `hNoP3` **discharged** (`Frontend.OverflowBounds.noP3_pureShell_of_cover`),
- `hB1516` **discharged** (`Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover`),
- `hPay` wired directly to `ShardExtract.extract_ringCoverPart00_d1_40` (`Certificates.RingCover.Part00Online`),
- `hOracle` constructed directly via `CertifiedK2Oracle.ofFastEvaluators` from `F: D1FastK2Sound`. -/
theorem d1_clean_final_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D)
    (hc2 : doublePocketCount D ≤ 1)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (d1Payload : Payload)
    (hShardOk : (match d1Payload.decode with
      | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
      | none => false) = true)
    (hCov40 : (match decodeD1RingLeavesFromPayload d1Payload with
      | some leaves =>
        d1Clean40RowClasses.all fun row => !(rowLeavesFromList leaves row).isEmpty
      | none => false) = true)
    (F : D1FastK2Sound)
    (hLeafWire : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload d1Payload = some leaves →
      ∀ cert ∈ leaves, Nonempty (D1FastLeafWitness F cert)) :
    False := by
  have hPay : checkD1LeafBank40RowsFromPayload d1Payload = true :=
    extract_ringCoverPart00_d1_40 hShardOk hCov40
  refine d1_clean_40_rows_payload_excluded_of_cover D hT hR
    (d1_clean_noP3_of_cover D hT hR) hc2
    (d1_clean_b15_b16_excluded_of_cover D hT hR) hK4Side d1Payload hPay ?_
  intro leaves hDec cert hMem
  obtain ⟨W⟩ := hLeafWire leaves hDec cert hMem
  exact ⟨W.faceBounds, W.bndBounds, #[], W.toCertifiedK2Oracle, ⟨W.wiring⟩⟩

/-- Direct `VoronoiK2OnlineUbSound` specialization of `d1_clean_final_closed`. -/
theorem d1_clean_final_closed_of_onlineK2
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D)
    (hc2 : doublePocketCount D ≤ 1)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (d1Payload : Payload)
    (hShardOk : (match d1Payload.decode with
      | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
      | none => false) = true)
    (hCov40 : (match decodeD1RingLeavesFromPayload d1Payload with
      | some leaves =>
        d1Clean40RowClasses.all fun row => !(rowLeavesFromList leaves row).isEmpty
      | none => false) = true)
    (hSound : VoronoiK2OnlineUbSound) (tolFace tolBnd : Int)
    (hLeafWire : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload d1Payload = some leaves →
      ∀ cert ∈ leaves,
        Nonempty (D1FastLeafWitness (D1FastK2Sound.ofVoronoiK2Online hSound tolFace tolBnd) cert)) :
    False :=
  d1_clean_final_closed D hT hR hc2 hK4Side d1Payload hShardOk hCov40
    (D1FastK2Sound.ofVoronoiK2Online hSound tolFace tolBnd) hLeafWire

/-- Core `B ∈ {17, 18}` specialization of `d1_clean_final_closed` (when `hK4Side` is split out). -/
theorem d1_clean_40_rows_core_final_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Clean D)
    (hc2 : doublePocketCount D ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hNot17k9 : D.B = 17 → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≠ 9)
    (d1Payload : Payload)
    (hShardOk : (match d1Payload.decode with
      | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
      | none => false) = true)
    (hCov40 : (match decodeD1RingLeavesFromPayload d1Payload with
      | some leaves =>
        d1Clean40RowClasses.all fun row => !(rowLeavesFromList leaves row).isEmpty
      | none => false) = true)
    (F : D1FastK2Sound)
    (hLeafWire : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload d1Payload = some leaves →
      ∀ cert ∈ leaves, Nonempty (D1FastLeafWitness F cert)) :
    False := by
  have hPay : checkD1LeafBank40RowsFromPayload d1Payload = true :=
    extract_ringCoverPart00_d1_40 hShardOk hCov40
  refine d1_clean_40_rows_core_payload_excluded D hT hR
    (d1_clean_noP3_of_cover D hT hR) hc2 hB hNot17k9 d1Payload hPay ?_
  intro leaves hDec cert hMem
  obtain ⟨W⟩ := hLeafWire leaves hDec cert hMem
  exact ⟨W.faceBounds, W.bndBounds, #[], W.toCertifiedK2Oracle, ⟨W.wiring⟩⟩

/-! ## Section 2: Unconditional Clean / Single-Ear / Fan-Degree / Zero-Fan & Skeleton-Lookup Discharges -/

/-- **Unconditional Clean-Boundary Closure (`B ∈ {15..19}`, `m ∈ {29, 30}`)**:
whenever `singleEarCount D = 0 ∧ quadCapCount D = 0`, `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`
forces `oooBoundaryEdges D = ∅` across every residual boundary count. -/
theorem oooBoundaryEdges_empty_of_counts_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    oooBoundaryEdges D = ∅ := by
  have hcl := cleanSingleEarLayout_of_cover D hT hq0
  have hse : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he1
  rw [hcl.1, hse, Finset.biUnion_empty]

/-- **Unconditional Single-Ear Localization (`B ∈ {15..19}`)**:
whenever `singleEarCount D = 1 ∧ quadCapCount D = 0`, extracts the unique isolated
single ear `kEar: Fin D.B` with `isSingleEar D kEar` and
`oooBoundaryEdges D = {boundaryPrev D kEar, kEar}` across EVERY `B ∈ {15..19}`. -/
theorem singleEar_oooBoundaryEdges_eq_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) :
    ∃ kEar : Fin D.B, isSingleEar D kEar ∧
      oooBoundaryEdges D = {boundaryPrev D kEar, kEar} := by
  have hcl := cleanSingleEarLayout_of_cover D hT hq0
  obtain ⟨kEar, hEq⟩ := Finset.card_eq_one.mp he1
  have hkMem : kEar ∈ singleEarIndices D := by rw [hEq]; exact Finset.mem_singleton_self kEar
  have hkEar : isSingleEar D kEar := (Finset.mem_filter.mp hkMem).2
  have hNotFwd : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isForwardQuadCap D kEar := fun h => hkEar.2 (Or.inl h)
  have hNotBwd : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isBackwardQuadCap D kEar := fun h => hkEar.2 (Or.inr h)
  have hOwn : earOwnedEdges D kEar = {boundaryPrev D kEar, kEar} := by
    unfold earOwnedEdges
    simp [hNotFwd, hNotBwd]
  refine ⟨kEar, hkEar, ?_⟩
  rw [hcl.1, hEq]
  simpa using hOwn

/-- Unconditional `maxFanDegree` upper bound from `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB`. -/
theorem maxFanDegree_le_of_gReqByB (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {bound : Nat} (hBnd : gReqByB D.B ≤ bound) :
    maxFanDegree D ≤ bound :=
  (unconditional_maxFanDegree_le_gReqByB D hT hm30).1.trans hBnd

/-- Every entry of `canonicalDihedralWord` (hence every ear tip `fm ∈ earFm`) is unconditionally
`≤ bound` whenever `D.m = 30` and `gReqByB D.B ≤ bound`. -/
theorem canonicalDihedralWord_le_of_gReqByB (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {bound : Nat} (hBnd : gReqByB D.B ≤ bound) (t : Nat) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 ≤ bound := by
  by_cases ht : t < K
  · exact (canonicalDihedralWord_le_maxFanDegree D hT ha0 hK shift mirror ht).trans
      (maxFanDegree_le_of_gReqByB D hT hm30 hBnd)
  · have hLen : (canonicalDihedralWord D hT ha0 hK shift mirror).length = K :=
      canonicalDihedralWord_length D hT ha0 hK shift mirror
    have hge : (canonicalDihedralWord D hT ha0 hK shift mirror).length ≤ t := by omega
    have h0 : (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 = 0 := by
      simp [List.getD, show ¬ t < (canonicalDihedralWord D hT ha0 hK shift mirror).length by omega]
    rw [h0]
    exact Nat.zero_le _

/-- Every entry of `canonicalDihedralWord` is `≤ bound` whenever `maxFanDegree D ≤ bound`. -/
theorem canonicalDihedralWord_le_of_maxFanDegree (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    {bound : Nat} (hMax : maxFanDegree D ≤ bound) (t : Nat) :
    (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 ≤ bound := by
  by_cases ht : t < K
  · exact (canonicalDihedralWord_le_maxFanDegree D hT ha0 hK shift mirror ht).trans hMax
  · have hLen : (canonicalDihedralWord D hT ha0 hK shift mirror).length = K :=
      canonicalDihedralWord_length D hT ha0 hK shift mirror
    have h0 : (canonicalDihedralWord D hT ha0 hK shift mirror).getD t 0 = 0 := by
      simp [List.getD, show ¬ t < (canonicalDihedralWord D hT ha0 hK shift mirror).length by omega]
    rw [h0]
    exact Nat.zero_le _

/-- Extract `attachedLeafCount D = 0` from `extractDomainPoint D ∈ box` when `box.a.hi ≤ 0`. -/
theorem attachedLeafCount_zero_of_domainBox {D : RadialStrictVoronoiCover 30 radius}
    {box : DomainBox} (hIn : extractDomainPoint D ∈ box) (haHi : box.a.hi ≤ 0) :
    attachedLeafCount D = 0 := by
  have ha := (domainPoint_mem_props hIn).2.2.2.2.2.2.1.2
  omega

/-- Extract `maxFanDegree D ≤ bound` from `extractDomainPoint D ∈ box` when both
`box.gCore.hi ≤ bound` and `box.gTip.hi ≤ bound`. -/
theorem maxFanDegree_le_of_domainBox {D : RadialStrictVoronoiCover 30 radius}
    {box : DomainBox} (hIn : extractDomainPoint D ∈ box) {bound : Nat}
    (hCore : box.gCore.hi ≤ (bound : Int)) (hTip : box.gTip.hi ≤ (bound : Int)) :
    maxFanDegree D ≤ bound := by
  have hp := domainPoint_mem_props hIn
  have hc : maxCoreFanDegree D ≤ bound := by omega
  have ht : maxTipFanDegree D ≤ bound := by omega
  exact (maxFanDegree_le_max_core_tip D).trans (max_le hc ht)

/-- Automatic `hNoOrd00` discharge whenever `zeroFanCount D ≤ 1`. -/
theorem noOrd00_of_zeroFan_le_one (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool)
    (hz1 : zeroFanCount D ≤ 1) (hShell : Array Nat) :
    ¬ ∃ i < K,
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD i 0 = 0 ∧
      hShell.getD i 0 = 3 ∧
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD ((i + 1) % K) 0 = 0 ∧
      hShell.getD ((i + 1) % K) 0 = 3 := by
  rintro ⟨i, hi, h0, _, h1, _⟩
  exact canonicalDihedralWord_no_adj_zero_of_zeroFan_le_one D hT ha0 hK shift mirror hz1
    ⟨i, hi, h0, h1⟩

/-- Automatic `hNoOrd00` discharge for any `BH`-only `DomainBox` (`box.regime.hasZ = false`). -/
theorem noOrd00_of_bhBox (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {box : DomainBox} (hIn : extractDomainPoint D ∈ box) (hBH : box.regime.hasZ = false)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) (hShell : Array Nat) :
    ¬ ∃ i < K,
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD i 0 = 0 ∧
      hShell.getD i 0 = 3 ∧
      (canonicalDihedralWord D hT ha0 hK shift mirror).getD ((i + 1) % K) 0 = 0 ∧
      hShell.getD ((i + 1) % K) 0 = 3 := by
  have hz0 : zeroFanCount D = 0 :=
    regime_match_of_regimeSet (rk := .bh) (domainPoint_mem_props hIn).2.2.2.2.2.2.2.2.2.2.2 hBH
  exact noOrd00_of_zeroFan_le_one D hT ha0 hK shift mirror (by omega) hShell

/-- Computable dihedral alignment search locating `(shift, mirror)` such that
`checkHShellDihedralEq hSk hPhys shift mirror = true`. -/
def findDihedralAlignment (hSk hPhys : Array Nat) : Option (Nat × Bool) :=
  let K := hPhys.size
  ((List.range K).flatMap fun sh => [(sh, false), (sh, true)]).find? fun (sh, mir) =>
    checkHShellDihedralEq hSk hPhys sh mir

theorem findDihedralAlignment_sound {hSk hPhys : Array Nat} {sh : Nat} {mir : Bool}
    (h : findDihedralAlignment hSk hPhys = some (sh, mir)) :
    checkHShellDihedralEq hSk hPhys sh mir = true := by
  unfold findDihedralAlignment at h
  have hs := List.find?_some h
  simpa using hs

/-- Computable skeleton-catalog search locating `(skIdx, skShift, mirror)` in `cert.skels`
matching `hPhys` up to dihedral symmetry. -/
def findSkelIdxByHShellDihedral (skels : Array Skel301) (hPhys : Array Nat) :
    Option (Nat × Nat × Bool) :=
  (List.range skels.size).findSome? fun idx =>
    match findDihedralAlignment (skels.getD idx default).hShell hPhys with
    | some (sh, mir) => some (idx, sh, mir)
    | none => none

theorem findSkelIdxByHShellDihedral_sound
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {skels : Array Skel301} {K : Nat} (hK : shellCount D = K)
    {skIdx skShift : Nat} {mirror : Bool}
    (h : findSkelIdxByHShellDihedral skels
      (canonicalDihedralHShell D hT ha0 hK 0 false) = some (skIdx, skShift, mirror)) :
    skIdx < skels.size ∧
    (skels.getD skIdx default).hShell =
      canonicalDihedralHShell D hT ha0 hK skShift mirror := by
  unfold findSkelIdxByHShellDihedral at h
  obtain ⟨idx, hMem, hSome⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_range] at hMem
  change (match findDihedralAlignment (skels.getD idx default).hShell
      (canonicalDihedralHShell D hT ha0 hK 0 false) with
    | some (sh, mir) => some (idx, sh, mir)
    | none => none) = some (skIdx, skShift, mirror) at hSome
  cases hAlign : findDihedralAlignment (skels.getD idx default).hShell
      (canonicalDihedralHShell D hT ha0 hK 0 false) with
  | none => rw [hAlign] at hSome; cases hSome
  | some p =>
    rcases p with ⟨sh, mir⟩
    rw [hAlign] at hSome
    simp only [Option.some.injEq, Prod.mk.injEq] at hSome
    rcases hSome with ⟨rfl, rfl, rfl⟩
    exact ⟨hMem, checkHShellDihedralEq_sound D hT ha0 hK (findDihedralAlignment_sound hAlign)⟩

/-- Computable `PartitionTreeBundle` catalog search locating `(sid, shift, mirror)` with
`sid ∈ b.dom.sids`, `findSkelBySid b.skels sid = some sk`, and matching dihedral `hShell`. -/
def findPTreeSkelCatalogMatch (b : PartitionTreeBundle) (hPhys : Array Nat) :
    Option (Nat × SkelMeta × Nat × Bool) :=
  b.dom.sids.findSome? fun sid =>
    match findSkelBySid b.skels sid with
    | none => none
    | some sk =>
      match findDihedralAlignment sk.hShell hPhys with
      | some (sh, mir) => some (sid, sk, sh, mir)
      | none => none

/-- Construct `CyclicDP.WitnessConstruction.SkelCatalogMatch` directly from `findPTreeSkelCatalogMatch`. -/
noncomputable def skelCatalogMatch_of_findPTree
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {b : PartitionTreeBundle} (hK : shellCount D = b.dom.K)
    {sid : Nat} {sk : SkelMeta} {shift : Nat} {mirror : Bool}
    (h : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
      some (sid, sk, shift, mirror)) :
    SkelCatalogMatch D hT ha0 b hK := by
  unfold findPTreeSkelCatalogMatch at h
  have hEx := List.exists_of_findSome?_eq_some h
  let sid' := Classical.choose hEx
  have hSpec := Classical.choose_spec hEx
  have hSidMem : sid' ∈ b.dom.sids := hSpec.1
  have hBody := hSpec.2
  cases hFind : findSkelBySid b.skels sid' with
  | none =>
    rw [hFind] at hBody
    cases hBody
  | some sk' =>
    rw [hFind] at hBody
    dsimp only at hBody
    cases hAlign : findDihedralAlignment sk'.hShell
        (canonicalDihedralHShell D hT ha0 hK 0 false) with
    | none =>
      rw [hAlign] at hBody
      cases hBody
    | some p =>
      rcases p with ⟨sh', mir'⟩
      exact SkelCatalogMatch.ofCheckDihedral sid' sk' hFind hSidMem sh' mir'
        (findDihedralAlignment_sound hAlign)

/-! ## Section 3: Enhanced Raw `k301` Witness & Geometric `K301FullRoleLedger` / `K301ExcisedRoleLedger` Builders -/

/-- Enhanced materialized `k301` item witness extending `K301ItemRawWitness` with the exact
`BndTable301` parameter equalities (`tb.den = cert.den`, `0 < tb.den`, `tb.modeId = cert.modeId`,
`tb.psiMode = cert.psiMode`, and `psiMode = 0 → psiMap = 0`). -/
structure K301ItemRawWitnessEx (cert : K301FullCert) (sk : Skel301)
    (mt : K301FullMother) (it : K301FullItem) : Type where
  raw : K301ItemRawWitness cert sk mt it
  hTbDen : raw.tb.den = cert.den
  hDenPos : 0 < raw.tb.den
  hTbMode : raw.tb.modeId = cert.modeId
  hTbPsi : raw.tb.psiMode = cert.psiMode
  hPsiZero : cert.psiMode = 0 → ∀ v : V301, (raw.tb.psiMap.find? v).getD 0 = 0

private theorem k2Map_findAux_replicate_none {α β : Type} [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α]
    (c : Nat) (k : α) : ∀ (rem idx : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.findAux (Array.replicate c (none : Option (α × β))) k rem idx = none
  | 0, _ => rfl
  | rem + 1, idx => by
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.findAux
    have hnone : (Array.replicate c (none : Option (α × β))).getD idx none = none := by
      by_cases hi : idx < c <;> simp [Array.getD, hi]
    rw [hnone]

private theorem k2Map_find?_empty_none {α β : Type} [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α]
    (cap : Nat) (k : α) :
    (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (α := α) (β := β) cap).find? k = none := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.find? DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty
  dsimp only
  split_ifs <;> first | rfl | exact k2Map_findAux_replicate_none _ k _ _

private theorem option_forIn_list_ex {α β : Type} (P : List α → β → Prop)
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

private theorem buildAndCheckItem301_raw_ex {oracle : OnlineK2Oracle}
    {cert : K301FullCert} {sk : Skel301} {tb : BndTable301}
    {mt : K301FullMother} {it : K301FullItem}
    {memo memo' : K2Memo} {tolOrd tolCut : Int}
    (hNum : cert.uNum = 218039432) (hDen : cert.uDen = 1000000000)
    (hDenPos : 0 < cert.den)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1)
    (hTbDen : tb.den = cert.den) (hTbMode : tb.modeId = cert.modeId)
    (hTbPsi : tb.psiMode = cert.psiMode)
    (hPsiZero : cert.psiMode = 0 → ∀ v : V301, (tb.psiMap.find? v).getD 0 = 0)
    (hmemo : K2MemoSound cert.uNum cert.uDen memo)
    (hrun : buildAndCheckItem301 oracle cert sk tb mt it memo tolOrd tolCut = some (true, memo')) :
    K2MemoSound cert.uNum cert.uDen memo' ∧ Nonempty (K301ItemRawWitnessEx cert sk mt it) := by
  unfold buildAndCheckItem301 at hrun
  set res := buildItem301RawGraph cert sk tb
  dsimp only at hrun
  simp only [Bind.bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨⟨faceBounds, memo1⟩, hF, ⟨bndBounds, memo2⟩, hB, hrun⟩ := hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  rcases hrun with ⟨hChkBkt, rfl⟩
  obtain ⟨hFSz, hFCerts, hmemo1⟩ := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalFaceList_sound hmemo hF
  obtain ⟨hBSz, hBCerts, hmemo2⟩ := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalBndList_sound hNum hDen hmemo1 hB
  have hSch : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode
      (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert cert sk mt it res.1 res.2.1 faceBounds bndBounds) = true := by
    have hCopy := hChkBkt
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed at hCopy
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCopy).1).1
  refine ⟨hmemo2,
    Nonempty.intro
      { raw :=
          { tb := tb
            faceBounds := faceBounds
            bndBounds := bndBounds
            hFaceSz := hFSz
            hBndSz := hBSz
            hFaceK2 := hFCerts
            hBndK2 := hBCerts
            hCheckBucketed := hChkBkt
            hCheckRaw := fun hwfSk =>
              DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301RawCert_check cert sk tb mt it faceBounds bndBounds
                hm hwfSk hFSz hBSz hChkBkt
            hOnlineComplete := fun hwfSk =>
              DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301RawCert_online_complete cert sk tb mt it
                faceBounds bndBounds hm hPsi hE1 hwfSk hSch
            hCoreComplete := fun he0 hwfSk =>
              (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301RawCert_online_complete cert sk tb mt it
                faceBounds bndBounds hm hPsi hE1 hwfSk hSch).toK301TransitionComplete
                (by simp [mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, he0]) }
        hTbDen := hTbDen
        hDenPos := hTbDen.symm ▸ hDenPos
        hTbMode := hTbMode
        hTbPsi := hTbPsi
        hPsiZero := hPsiZero }⟩

/-- **Enhanced Native `k301` Payload Raw Soundness**:
extracts `K301BundleValid cert` AND `K301ItemRawWitnessEx` (preserving `tb.den = cert.den`,
`0 < tb.den`, `tb.modeId`, `tb.psiMode`, and `psiMode = 0 → psiMap = 0`) for every
skeleton `skIdx < cert.skels.size` directly from `checkNativePayload payload = true`
and `VoronoiK2OnlineUbSound`. -/
theorem native_checkK301FullFromPayload_raw_sound_ex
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
          Nonempty (K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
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
      obtain ⟨_, _, mu, _, mf, h3, _⟩ := hB1
      exact ⟨mu, mf, h3⟩
    obtain ⟨motherUniv, memoFin, hL3⟩ := hLoop3Ex
    unfold checkK301FullLoop3 at hL3
    simp only [Bind.bind, Option.bind_eq_some_iff] at hL3
    obtain ⟨mEnd, hFor, _⟩ := hL3
    rw [← Array.forIn_toList] at hFor
    let P : List K301FullItem → K2Memo → Prop := fun seen m =>
      K2MemoSound cert.uNum cert.uDen m ∧
      ∀ it ∈ seen, Nonempty (K301ItemRawWitnessEx cert (cert.skels.getD it.skIdx default)
        (cert.mothers.getD it.mid default) it)
    have hAll : P ([] ++ cert.items.toList) mEnd := by
      refine option_forIn_list_ex P _ ?_ ?_ cert.items.toList [] _ mEnd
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
          have hPsiZ : cert.psiMode = 0 → ∀ v : V301,
              ((if cert.psiMode == 0 then DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16
                else (List.range (motherUniv.getD it.mid (#[], #[], #[])).2.2.size).foldl
                  (fun mp i => mp.insert
                    ((motherUniv.getD it.mid (#[], #[], #[])).2.2.getD i default)
                    (psi'.getD i 0))
                  (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty
                    (max 32 (motherUniv.getD it.mid (#[], #[], #[])).2.2.size))).find? v).getD 0 = 0 := by
            intro hp0 v
            simp only [hp0, beq_self_eq_true, ↓reduceIte]
            rw [k2Map_find?_empty_none]
            rfl
          obtain ⟨hmemo', hw⟩ := buildAndCheckItem301_raw_ex
            hValid.hUNum hValid.hUDen hValid.hDenPos hValid.hMode hValid.hPsi hValid.hE1
            rfl rfl rfl hPsiZ hmemo hItem
          refine ⟨hmemo', fun it' hit' => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hit'
          rcases hit' with h1 | rfl
          · exact hPrev it' h1
          · exact hw
      · intro _ it memo _ _ hbody
        simp only [Option.bind_eq_some_iff] at hbody
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨ok, _⟩, _, hY⟩ := hbody
        cases ok <;> simp at hY
    refine ⟨data, cert, hDec, hCert, hValid, fun {skIdx} hSkLt => ?_⟩
    obtain ⟨i, hiSk, _⟩ := hValid.hSkelBijection skIdx hSkLt
    have hMem : cert.items[i] ∈ cert.items.toList :=
      Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt)
    have hMid := (hValid.hItemBounds cert.items[i] hMem).2
    have hW := hAll.2 cert.items[i] (List.mem_append_right [] hMem)
    rw [hiSk] at hW
    exact ⟨i, hiSk, hMid, hW⟩

/-! ### Canonical Antisymmetric `BndTable301` Edge-Flux Construction on Raw `D` -/

private theorem boundaryNext_eq_boundaryShift_one {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    D.boundary.next k = boundaryShift D k 1 := by
  apply Fin.ext
  rfl

private theorem boundary_next_ne_prev {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    D.boundary.next (D.boundary.next k) ≠ k := by
  have h7 := seven_le_boundary D
  intro h
  have h2 : boundaryShift D k 2 = boundaryShift D k 0 := by
    rw [boundaryShift_zero]
    apply Fin.ext
    have hv : (D.boundary.next (D.boundary.next k)).val = k.val := congrArg Fin.val h
    have hstep : (D.boundary.next (D.boundary.next k)).val = (k.val + 2) % D.B := by
      change ((k.val + 1) % D.B + 1) % D.B = (k.val + 2) % D.B
      rw [Nat.mod_add_mod, Nat.add_assoc]
    change (k.val + 2) % D.B = k.val
    rw [← hstep, hv]
  have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h2
  omega

private theorem boundary_edge_not_reverse {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k1 k2 : Fin D.B) :
    (D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)) ≠
      (D.boundary.owner (D.boundary.next k2), D.boundary.owner k2) := by
  intro h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  have hk1 : k1 = D.boundary.next k2 := D.owner_injective h1
  have hk2 : D.boundary.next k1 = k2 := D.owner_injective h2
  rw [hk1] at hk2
  exact boundary_next_ne_prev D k2 hk2

private theorem boundary_edge_unique_idx {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {k1 k2 : Fin D.B}
    (h : (D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)) =
         (D.boundary.owner k2, D.boundary.owner (D.boundary.next k2))) :
    k1 = k2 :=
  D.owner_injective (Prod.mk.inj h).1

private theorem boundary_two_step_ne_boundary_edge {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (kEar k : Fin D.B) :
    (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ≠
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∧
    (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ≠
      (D.boundary.owner (D.boundary.next k), D.boundary.owner k) := by
  have h7 := seven_le_boundary D
  have hstep2 : ownerStep D 2 (ownerPrev D kEar) = boundaryShift D (ownerPrev D kEar) 2 := by
    apply Fin.ext
    change (((ownerPrev D kEar).val + 1) % D.B + 1) % D.B = ((ownerPrev D kEar).val + 2) % D.B
    rw [Nat.mod_add_mod, Nat.add_assoc]
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hk : ownerPrev D kEar = k := D.owner_injective h1
    have h2' : ownerStep D 2 (ownerPrev D kEar) = D.boundary.next k := D.owner_injective h2
    rw [← hk, hstep2, boundaryNext_eq_boundaryShift_one] at h2'
    have := (boundaryShift_eq_iff D (ownerPrev D kEar) (by omega) (by omega)).mp h2'
    omega
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hk : ownerPrev D kEar = D.boundary.next k := D.owner_injective h1
    have h2' : ownerStep D 2 (ownerPrev D kEar) = k := D.owner_injective h2
    have h3 : boundaryShift D k 3 = boundaryShift D k 0 := by
      rw [boundaryShift_zero]
      apply Fin.ext
      have hv : (ownerStep D 2 (D.boundary.next k)).val = k.val := by
        rw [← hk]; exact congrArg Fin.val h2'
      have hcalc : (ownerStep D 2 (D.boundary.next k)).val = (k.val + 3) % D.B := by
        change ((((k.val + 1) % D.B + 1) % D.B) + 1) % D.B = (k.val + 3) % D.B
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc]
      change (k.val + 3) % D.B = k.val
      rw [← hcalc, hv]
    have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h3
    omega

private theorem cut_chord_ne_reverse {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (kEar : Fin D.B) :
    (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ≠
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)), D.boundary.owner (ownerPrev D kEar)) := by
  have h7 := seven_le_boundary D
  intro h
  have h1 : ownerPrev D kEar = ownerStep D 2 (ownerPrev D kEar) :=
    D.owner_injective (Prod.mk.inj h).1
  have hstep2 : ownerStep D 2 (ownerPrev D kEar) = boundaryShift D (ownerPrev D kEar) 2 := by
    apply Fin.ext
    change (((ownerPrev D kEar).val + 1) % D.B + 1) % D.B = ((ownerPrev D kEar).val + 2) % D.B
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [hstep2] at h1
  have h0 : boundaryShift D (ownerPrev D kEar) 0 = boundaryShift D (ownerPrev D kEar) 2 := by
    rw [boundaryShift_zero]; exact h1
  have := (boundaryShift_eq_iff D (ownerPrev D kEar) (by omega) (by omega)).mp h0
  omega

/-- **Canonical Antisymmetric `BndTable301` Edge-Flux Map on Raw `D`**:
assigns every directed edge `e: Fin D.m × Fin D.m` its exact `(lxInt, leInt)` pair
directly from `tb.eLxLe` across:
1. optional excised-ear cut chord `(ownerPrev kEar, ownerStep 2 (ownerPrev kEar))` (and its reverse),
2. all ordinary directed boundary edges `(owner k, owner (next k))` (and their reverses),
3. all interior directed edges `(u, v)` shared by unique faces `(fS, fO)` with `faceType ≠ 0`. -/
noncomputable def canonicalEdgeFlux301
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int)
    (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int))
    (e : Fin D.m × Fin D.m) : Int × Int :=
  let cutVal : Option (Int × Int) :=
    match cutOpt with
    | none => none
    | some (kEar, wiC, wjC) =>
      let ui := D.boundary.owner (ownerPrev D kEar)
      let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
      if e = (ui, uj) then some (tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiC wjC)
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
      tb.eLxLe (faceType fS) (faceType fO) (vRole e.1) (vRole e.2) (odInt e) false 0 0
    else (0, 0)

/-- **Unconditional Antisymmetry of `canonicalEdgeFlux301`** on EVERY cover `D`,
proved directly from `BndTable301.eLxLe_antisymm`, `D.owner_injective`, and
`directed_edge_unique`. -/
theorem canonicalEdgeFlux301_swap
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (hFtNe0 : ∀ f : D.Face, faceType f ≠ 0)
    (odInt : Fin D.m × Fin D.m → Int) (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int))
    (e : Fin D.m × Fin D.m) :
    let p := canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt e
    let q := canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt e.swap
    q.1 = -p.1 ∧ q.2 = -p.2 := by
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
          tb.eLxLe (faceType fS) (faceType fO) (vRole x.1) (vRole x.2) (odInt x) false 0 0
        else (0, 0)
      (f e0.swap).1 = -(f e0).1 ∧ (f e0.swap).2 = -(f e0).2 := by
    intro e0 f
    by_cases hFwd : ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0
    · obtain ⟨k, hk⟩ := hFwd
      have hFwd' : ∃ k' : Fin D.B, (D.boundary.owner k', D.boundary.owner (D.boundary.next k')) = e0 := ⟨k, hk⟩
      have hNotFwdS : ¬ ∃ k' : Fin D.B, (D.boundary.owner k', D.boundary.owner (D.boundary.next k')) = e0.swap := by
        rintro ⟨k', hk'⟩
        have hEq : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
            (D.boundary.owner (D.boundary.next k'), D.boundary.owner k') := by
          have := congrArg Prod.swap hk'
          simpa [Prod.swap_swap] using hk.trans this.symm
        exact boundary_edge_not_reverse D k k' hEq
      have hRevS : ∃ k' : Fin D.B, (D.boundary.owner (D.boundary.next k'), D.boundary.owner k') = e0.swap :=
        ⟨k, by rw [← hk]; rfl⟩
      have hCh1 : Classical.choose hFwd' = k :=
        boundary_edge_unique_idx D ((Classical.choose_spec hFwd').trans hk.symm)
      have hCh2 : Classical.choose hRevS = k := by
        have hsp := Classical.choose_spec hRevS
        exact D.owner_injective (Prod.mk.inj (hsp.trans (by rw [← hk]; rfl))).2
      have hf0 : f e0 = tb.eLxLe 4 0 (vRole (D.boundary.owner k))
          (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k) := by
        dsimp only [f]
        rw [dite_eq_left hFwd', hCh1]
      have hfS : f e0.swap =
          (-(tb.eLxLe 4 0 (vRole (D.boundary.owner k))
              (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k)).1,
           -(tb.eLxLe 4 0 (vRole (D.boundary.owner k))
              (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k)).2) := by
        dsimp only [f]
        rw [dite_eq_right hNotFwdS, dite_eq_left hRevS, hCh2]
      rw [hf0, hfS]
      exact ⟨rfl, rfl⟩
    · by_cases hRev : ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e0
      · obtain ⟨k, hk⟩ := hRev
        have hRev' : ∃ k' : Fin D.B, (D.boundary.owner (D.boundary.next k'), D.boundary.owner k') = e0 := ⟨k, hk⟩
        have hFwdS : ∃ k' : Fin D.B, (D.boundary.owner k', D.boundary.owner (D.boundary.next k')) = e0.swap :=
          ⟨k, by rw [← hk]; rfl⟩
        have hCh1 : Classical.choose hRev' = k :=
          D.owner_injective (Prod.mk.inj ((Classical.choose_spec hRev').trans hk.symm)).2
        have hCh2 : Classical.choose hFwdS = k :=
          boundary_edge_unique_idx D ((Classical.choose_spec hFwdS).trans (by rw [← hk]; rfl))
        have hf0 : f e0 =
            (-(tb.eLxLe 4 0 (vRole (D.boundary.owner k))
                (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k)).1,
             -(tb.eLxLe 4 0 (vRole (D.boundary.owner k))
                (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k)).2) := by
          dsimp only [f]
          rw [dite_eq_right hFwd, dite_eq_left hRev', hCh1]
        have hfS : f e0.swap = tb.eLxLe 4 0 (vRole (D.boundary.owner k))
            (vRole (D.boundary.owner (D.boundary.next k))) 0 false (wiBnd k) (wjBnd k) := by
          dsimp only [f]
          rw [dite_eq_left hFwdS, hCh2]
        rw [hf0, hfS]
        exact ⟨by simp, by simp⟩
      · have hNotFwdS : ¬ ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = e0.swap := by
          rintro ⟨k, hk⟩
          exact hRev ⟨k, by have := congrArg Prod.swap hk; simpa [Prod.swap_swap] using this⟩
        have hNotRevS : ¬ ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = e0.swap := by
          rintro ⟨k, hk⟩
          exact hFwd ⟨k, by have := congrArg Prod.swap hk; simpa [Prod.swap_swap] using this⟩
        by_cases hInt : (∃ fS : D.Face, e0 ∈ directedEdges (positiveTriangle fS)) ∧
                        (∃ fO : D.Face, e0.swap ∈ directedEdges (positiveTriangle fO))
        · have hIntS : (∃ fS : D.Face, e0.swap ∈ directedEdges (positiveTriangle fS)) ∧
                       (∃ fO : D.Face, e0.swap.swap ∈ directedEdges (positiveTriangle fO)) :=
            ⟨hInt.2, by simpa [Prod.swap_swap] using hInt.1⟩
          have hfS_eq : Classical.choose hIntS.2 = Classical.choose hInt.1 :=
            directed_edge_unique D.normalizedCover _ _ e0
              (by simpa [Prod.swap_swap] using Classical.choose_spec hIntS.2)
              (Classical.choose_spec hInt.1)
          have hfO_eq : Classical.choose hIntS.1 = Classical.choose hInt.2 :=
            directed_edge_unique D.normalizedCover _ _ e0.swap
              (Classical.choose_spec hIntS.1) (Classical.choose_spec hInt.2)
          have hf0 : f e0 = tb.eLxLe (faceType (Classical.choose hInt.1))
              (faceType (Classical.choose hInt.2)) (vRole e0.1) (vRole e0.2) (odInt e0) false 0 0 := by
            dsimp only [f]
            rw [dite_eq_right hFwd, dite_eq_right hRev, dite_eq_left hInt]
          have hfS : f e0.swap = tb.eLxLe (faceType (Classical.choose hInt.2))
              (faceType (Classical.choose hInt.1)) (vRole e0.2) (vRole e0.1) (-odInt e0) false 0 0 := by
            dsimp only [f]
            rw [dite_eq_right hNotFwdS, dite_eq_right hNotRevS, dite_eq_left hIntS, hfO_eq, hfS_eq, hOdAnti e0]
            rfl
          rw [hf0, hfS]
          exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.BndTable301.eLxLe_antisymm tb
            (faceType (Classical.choose hInt.1)) (faceType (Classical.choose hInt.2))
            (hFtNe0 _) (hFtNe0 _) (vRole e0.1) (vRole e0.2) (odInt e0)
        · have hNotIntS : ¬ ((∃ fS : D.Face, e0.swap ∈ directedEdges (positiveTriangle fS)) ∧
                             (∃ fO : D.Face, e0.swap.swap ∈ directedEdges (positiveTriangle fO))) := by
            rintro ⟨h1, h2⟩
            exact hInt ⟨by simpa [Prod.swap_swap] using h2, h1⟩
          have hf0 : f e0 = (0, 0) := by
            dsimp only [f]
            rw [dite_eq_right hFwd, dite_eq_right hRev, dite_eq_right hInt]
          have hfS : f e0.swap = (0, 0) := by
            dsimp only [f]
            rw [dite_eq_right hNotFwdS, dite_eq_right hNotRevS, dite_eq_right hNotIntS]
          rw [hf0, hfS]
          exact ⟨rfl, rfl⟩
  cases cutOpt with
  | none =>
    simpa [canonicalEdgeFlux301] using hRest e
  | some c =>
    rcases c with ⟨kEar, wiC, wjC⟩
    set ui := D.boundary.owner (ownerPrev D kEar)
    set uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
    have hne : (ui, uj) ≠ (uj, ui) := cut_chord_ne_reverse D kEar
    by_cases h1 : e = (ui, uj)
    · subst h1
      have hswap : (ui, uj).swap = (uj, ui) := rfl
      simp [canonicalEdgeFlux301, ui, uj, hne.symm, hswap]
    · by_cases h2 : e = (uj, ui)
      · subst h2
        have hswap : (uj, ui).swap = (ui, uj) := rfl
        simp [canonicalEdgeFlux301, ui, uj, hne.symm, hswap]
      · have h1s : e.swap ≠ (ui, uj) := fun h => h2 (by
          have := congrArg Prod.swap h; simpa [Prod.swap_swap] using this)
        have h2s : e.swap ≠ (uj, ui) := fun h => h1 (by
          have := congrArg Prod.swap h; simpa [Prod.swap_swap] using this)
        simpa [canonicalEdgeFlux301, ui, uj, h1, h2, h1s, h2s] using hRest e

/-- Exact evaluation of `canonicalEdgeFlux301` on any ordinary directed boundary edge `k`. -/
theorem canonicalEdgeFlux301_boundary
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (odInt : Fin D.m × Fin D.m → Int)
    (wiBnd wjBnd : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int)) (k : Fin D.B) :
    canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
      tb.eLxLe 4 0 (vRole (D.boundary.owner k)) (vRole (D.boundary.owner (D.boundary.next k)))
        0 false (wiBnd k) (wjBnd k) := by
  have hFwd : ∃ k' : Fin D.B, (D.boundary.owner k', D.boundary.owner (D.boundary.next k')) =
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := ⟨k, rfl⟩
  have hCh : Classical.choose hFwd = k := boundary_edge_unique_idx D (Classical.choose_spec hFwd)
  cases cutOpt with
  | none =>
    simp only [canonicalEdgeFlux301]
    rw [dite_eq_left hFwd, hCh]
  | some c =>
    rcases c with ⟨kEar, wiC, wjC⟩
    have hne := boundary_two_step_ne_boundary_edge D kEar k
    have h1 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
        (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) :=
      hne.1.symm
    have h2 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
        (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)), D.boundary.owner (ownerPrev D kEar)) := by
      intro hEq
      have hsw := congrArg Prod.swap hEq
      exact hne.2 (by simpa [Prod.swap] using hsw.symm)
    simp only [canonicalEdgeFlux301, h1, h2, ↓reduceIte]
    rw [dite_eq_left hFwd, hCh]

/-- Exact evaluation of `canonicalEdgeFlux301` on the excised-ear cut chord. -/
theorem canonicalEdgeFlux301_cutChord
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (vRole : Fin D.m → V301)
    (faceType : D.Face → Nat) (odInt : Fin D.m × Fin D.m → Int)
    (wiBnd wjBnd : Fin D.B → Int) (kEar : Fin D.B) (wiC wjC : Int) :
    canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd (some (kEar, wiC, wjC))
      (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) =
      tb.eLxLe 4 0 (vRole (D.boundary.owner (ownerPrev D kEar)))
        (vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) 0 true wiC wjC := by
  simp [canonicalEdgeFlux301]

/-! ### Direct Geometric `CoreFullRolePlan301` → `K301FullRoleLedger` Builder -/

theorem list_map_finRange_eq_map {α β : Type*} {K : ℕ}
    (L : List α) (hLen : L.length = K) (f : α → β) :
    (List.finRange K).map (fun t : Fin K => f (L[t.val]'(by omega))) = L.map f := by
  apply List.ext_getElem (by simp [hLen])
  intro i hi1 hi2
  simp

/-- **Geometric Clean-Core Role Plan (`CoreFullRolePlan301`)**:
records ONLY the vertex-role assignment, face-type classification (`1..6`), antisymmetric
`DSS` offset, and step-local slot correspondence on `centralFaces D` + `coreStepFaces` +
`coreStepBnd` (extracted unconditionally via `OuterShellDecomposition.coreBlockCover_of_cover`).
Antisymmetry (`hlxAnti`, `hleAnti`), global `hFacePerm`, and global `hBndPerm` are ALL
constructed automatically without unfolding `buildItem301RawGraph`. -/
structure CoreFullRolePlan301
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (rawCert : FixedSkeletonDPCert) (tb : BndTable301)
    (fKeys : Array FaceKey) (bKeys : Array BndKeyInt)
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) (mirror : Bool)
    (cycleSteps : List DPTransEdge) : Type where
  hDenEq : rawCert.den = tb.den
  hDenPos : 0 < tb.den
  vRole : Fin D.m → V301
  faceType : D.Face → Nat
  hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  faceSlot : D.Face → Nat
  bndSlot : Fin D.B → Nat
  faceGauge : D.Face → Int
  hFaceAlign : ∀ f : D.Face,
    let flux := canonicalEdgeFlux301 D tb vRole faceType odInt (fun _ => 0) (fun _ => 0) none
    faceSlot f < rawCert.faceBounds.size ∧
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      faceGauge f = min (tb.pv (vRole v0)) (min (tb.pv (vRole v1)) (tb.pv (vRole v2))) ∧
      let e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f)
                then ((flux (v1, v2)).1, (flux (v1, v2)).2)
                else ((flux (v2, v1)).1, (flux (v2, v1)).2)
      let e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f)
                then ((flux (v2, v0)).1, (flux (v2, v0)).2)
                else ((flux (v0, v2)).1, (flux (v0, v2)).2)
      let e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f)
                then ((flux (v0, v1)).1, (flux (v0, v1)).2)
                else ((flux (v1, v0)).1, (flux (v1, v0)).2)
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (tb.pv (vRole v0) - faceGauge f, e0.1, e0.2)
                  (tb.pv (vRole v1) - faceGauge f, e1.1, e1.2)
                  (tb.pv (vRole v2) - faceGauge f, e2.1, e2.2)
      fKeys.getD (faceSlot f) default = ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
  hBndAlign : ∀ k : Fin D.B,
    let ui := D.boundary.owner k
    let uj := D.boundary.owner (D.boundary.next k)
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    let el := tb.eLxLe 4 0 oa ob 0 false 0 0
    bndSlot k < rawCert.bndBounds.size ∧
    bKeys.getD (bndSlot k) default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, el.1, el.2,
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0, 0, 0, false⟩
  hLen : cycleSteps.length = K
  hFaceFixPerm :
    ((centralFaces D).toList.map faceSlot).Perm
      (rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList
  hBndFixEmpty :
    (rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList = []
  hStepPerm : ∀ t : Fin K,
    let hCore := coreBlockCover_of_cover D hT ha0
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    let ts := (cycleSteps[t.val]'(by omega)).tableTerms.getD 0 ⟨#[], #[], 0⟩
    ((coreStepFaces D hT hCore hK hKPos dpSh mirror t).toList.map faceSlot).Perm ts.faceIdxs.toList ∧
    ((coreStepBnd D hT hCore hK hKPos dpSh mirror t).toList.map bndSlot).Perm ts.bndIdxs.toList
  hPiInt :
    -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (vRole v))) +
      (∑ f : D.Face, faceGauge f) +
      (∑ k : Fin D.B, -(min (tb.pv (vRole (D.boundary.owner k)))
                            (tb.pv (vRole (D.boundary.owner (D.boundary.next k)))))) ≤
    allTablePiAngleNum rawCert cycleSteps 0

/-- **Construct `K301FullRoleLedger` Directly from Raw `D`, `OuterShellDecomposition.coreBlockCover_of_cover`,
and `CoreFullRolePlan301`** (automatically discharging `hlxAnti`, `hleAnti`, global `hFacePerm`,
and global `hBndPerm`). -/
noncomputable def buildK301FullRoleLedger_of_coreCover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {rawCert : FixedSkeletonDPCert} {tb : BndTable301}
    {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    {K : Nat} {hK : shellCount D = K} {dpSh : Nat} {mirror : Bool}
    {cycleSteps : List DPTransEdge}
    (P : CoreFullRolePlan301 D hT ha0 rawCert tb fKeys bKeys hK dpSh mirror cycleSteps) :
    K301FullRoleLedger D rawCert cycleSteps tb fKeys bKeys := by
  let flux := canonicalEdgeFlux301 D tb P.vRole P.faceType P.odInt (fun _ => 0) (fun _ => 0) none
  let hCore := coreBlockCover_of_cover D hT ha0
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hFP0 := coreStepFaces_partition D hT hCore hClean hK hKPos dpSh mirror
  have hBP0 := coreStepBnd_partition D hT hCore hClean hK hKPos dpSh mirror
  have hFP := finset_toList_map_perm_of_step_partition Finset.univ (centralFaces D)
    (coreStepFaces D hT hCore hK hKPos dpSh mirror) P.faceSlot
    (rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by have := P.hLen; omega)).tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList)
    hFP0.1 hFP0.2.1 hFP0.2.2 P.hFaceFixPerm (fun t => (P.hStepPerm t).1)
  have hBP := finset_toList_map_perm_of_step_partition Finset.univ ∅
    (coreStepBnd D hT hCore hK hKPos dpSh mirror) P.bndSlot
    (rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by have := P.hLen; omega)).tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList)
    hBP0.1 hBP0.2.1 hBP0.2.2 (by rw [P.hBndFixEmpty]; simp) (fun t => (P.hStepPerm t).2)
  rw [list_map_finRange_eq_map cycleSteps P.hLen
    (fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList)] at hFP
  rw [list_map_finRange_eq_map cycleSteps P.hLen
    (fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList)] at hBP
  refine
    { hDenEq := P.hDenEq
      hDenPos := P.hDenPos
      vRole := P.vRole
      lxInt := fun e => (flux e).1
      leInt := fun e => (flux e).2
      hlxAnti := fun e =>
        (canonicalEdgeFlux301_swap D tb P.vRole P.faceType P.hFaceTypeNe0
          P.odInt P.hOdAnti (fun _ => 0) (fun _ => 0) none e).1
      hleAnti := fun e =>
        (canonicalEdgeFlux301_swap D tb P.vRole P.faceType P.hFaceTypeNe0
          P.odInt P.hOdAnti (fun _ => 0) (fun _ => 0) none e).2
      faceSlot := P.faceSlot
      bndSlot := P.bndSlot
      faceGauge := P.faceGauge
      hFaceAlign := fun f => P.hFaceAlign f
      hBndAlign := fun k => by
        obtain ⟨hLt, hKey⟩ := P.hBndAlign k
        have hFluxB := canonicalEdgeFlux301_boundary D tb P.vRole P.faceType P.odInt
          (fun _ => 0) (fun _ => 0) none k
        refine ⟨hLt, ?_⟩
        intro ui uj oa ob pi pj c
        have h1 : (flux (ui, uj)).1 =
            (tb.eLxLe 4 0 oa ob 0 false 0 0).1 := congrArg Prod.fst hFluxB
        have h2 : (flux (ui, uj)).2 =
            (tb.eLxLe 4 0 oa ob 0 false 0 0).2 := congrArg Prod.snd hFluxB
        rw [h1, h2]
        exact hKey
      hFacePerm := hFP
      hBndPerm := hBP
      hPiInt := P.hPiInt }

/-- Direct `CyclicDPTableTelescoping` discharge from `CoreFullRolePlan301` via
`CyclicDP.WitnessConstruction.cyclicDP_telescoping_of_roleLedger_full`. -/
theorem cyclicDP_telescoping_of_coreFullRolePlan
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {rawCert : FixedSkeletonDPCert} {tb : BndTable301}
    {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    {K : Nat} {hK : shellCount D = K} {dpSh : Nat} {mirror : Bool}
    {cycleSteps : List DPTransEdge}
    (hFK2 : ∀ idx < rawCert.faceBounds.size,
      K2FaceCert (faceSpecOfKey (fKeys.getD idx default)) (rawCert.faceBounds.getD idx 0))
    (hBK2 : ∀ idx < rawCert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (rawCert.bndBounds.getD idx 0))
    (P : CoreFullRolePlan301 D hT ha0 rawCert tb fKeys bKeys hK dpSh mirror cycleSteps) :
    CyclicDPTableTelescoping rawCert cycleSteps 0 :=
  cyclicDP_telescoping_of_roleLedger_full D hT hFK2 hBK2
    (buildK301FullRoleLedger_of_coreCover D hT ha0 hClean P)

/-! ### Direct Geometric `CleanExcisedRolePlan301` → `K301ExcisedRoleLedger` Builder -/

/-- **Geometric Excised Single-Ear Role Plan (`CleanExcisedRolePlan301`)**:
uses `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover` (`singleEar_oooBoundaryEdges_eq_of_cover`)
and `canonicalEdgeFlux301` (with automatic antisymmetry AND automatic `psiMode ∈ {0, 3}`
endpoint cancellation!) to build `K301ExcisedRoleLedger`. -/
structure CleanExcisedRolePlan301
    (D : RadialStrictVoronoiCover 30 radius)
    (rawCert : FixedSkeletonDPCert) (tb : BndTable301)
    (fKeys : Array FaceKey) (bKeys : Array BndKeyInt)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (cycleSteps : List DPTransEdge) : Type where
  hDenEq : rawCert.den = tb.den
  hDenPos : 0 < tb.den
  vRole : Fin D.m → V301
  faceType : D.Face → Nat
  hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  wiBnd : Fin D.B → Int
  wjBnd : Fin D.B → Int
  wiCut : Int
  wjCut : Int
  hPsiCancel :
    (∀ v : V301, (tb.psiMap.find? v).getD 0 = 0) ∨
    (wjBnd (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧
     wiBnd (D.boundary.next kEar) + wjCut = 0 ∧
     ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
       wiBnd k + wjBnd (ownerPrev D k) = 0)
  faceSlot : D.Face → Nat
  bndSlot : Fin D.B → Nat
  cutSlot : Nat
  faceGauge : D.Face → Int
  hFaceAlign : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
    let flux := canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd (some (kEar, wiCut, wjCut))
    faceSlot f < rawCert.faceBounds.size ∧
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      faceGauge f = min (tb.pv (vRole v0)) (min (tb.pv (vRole v1)) (tb.pv (vRole v2))) ∧
      let e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f)
                then ((flux (v1, v2)).1, (flux (v1, v2)).2)
                else ((flux (v2, v1)).1, (flux (v2, v1)).2)
      let e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f)
                then ((flux (v2, v0)).1, (flux (v2, v0)).2)
                else ((flux (v0, v2)).1, (flux (v0, v2)).2)
      let e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f)
                then ((flux (v0, v1)).1, (flux (v0, v1)).2)
                else ((flux (v1, v0)).1, (flux (v1, v0)).2)
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (tb.pv (vRole v0) - faceGauge f, e0.1, e0.2)
                  (tb.pv (vRole v1) - faceGauge f, e1.1, e1.2)
                  (tb.pv (vRole v2) - faceGauge f, e2.1, e2.2)
      fKeys.getD (faceSlot f) default = ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
  hBndAlign : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
    let ui := D.boundary.owner k
    let uj := D.boundary.owner (D.boundary.next k)
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    let el := tb.eLxLe 4 0 oa ob 0 false (wiBnd k) (wjBnd k)
    let wpi := wiBnd k * (tb.psiMap.find? oa).getD 0
    let wpj := wjBnd k * (tb.psiMap.find? ob).getD 0
    bndSlot k < rawCert.bndBounds.size ∧
    bKeys.getD (bndSlot k) default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, el.1, el.2,
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
       wpi, wpj, false⟩
  hCutAlign :
    let ui := D.boundary.owner (ownerPrev D kEar)
    let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
    let oa := vRole ui; let ob := vRole uj
    let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
    let el := tb.eLxLe 4 0 oa ob 0 true wiCut wjCut
    let wpi := wiCut * (tb.psiMap.find? oa).getD 0
    let wpj := wjCut * (tb.psiMap.find? ob).getD 0
    cutSlot < rawCert.bndBounds.size ∧
    bKeys.getD cutSlot default =
      ⟨tb.den, tb.L + c, pi - c, pj - c, el.1, el.2,
       (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
       (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
       wpi, wpj, true⟩
  hFacePerm :
    (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
      (allTableFaceIdxs rawCert cycleSteps 0)
  hBndPerm :
    (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
      (allTableBndIdxs rawCert cycleSteps 0)
  hPiInt :
    -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (vRole v))) +
      (∑ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar), faceGauge f) +
      (∑ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
        -(min (tb.pv (vRole (D.boundary.owner k)))
              (tb.pv (vRole (D.boundary.owner (D.boundary.next k)))))) +
      -(min (tb.pv (vRole (D.boundary.owner (ownerPrev D kEar))))
            (tb.pv (vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) ≤
    allTablePiAngleNum rawCert cycleSteps 0

/-- **Construct `K301ExcisedRoleLedger` Directly from `CleanExcisedRolePlan301`**
(automatically discharging `hlxAnti`, `hleAnti`, and all three
`hPsiLeft`/`hPsiRight`/`hPsiOther` inequalities for both `psiMode = 0` and `psiMode = 3`). -/
noncomputable def buildK301ExcisedRoleLedger_of_cleanEar
    (D : RadialStrictVoronoiCover 30 radius)
    {rawCert : FixedSkeletonDPCert} {tb : BndTable301}
    {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    {kEar : Fin D.B} {hEar : isRawOOOEars D kEar}
    {cycleSteps : List DPTransEdge}
    (P : CleanExcisedRolePlan301 D rawCert tb fKeys bKeys kEar hEar cycleSteps) :
    K301ExcisedRoleLedger D rawCert cycleSteps kEar hEar tb fKeys bKeys := by
  let flux := canonicalEdgeFlux301 D tb P.vRole P.faceType P.odInt
    P.wiBnd P.wjBnd (some (kEar, P.wiCut, P.wjCut))
  let psiV : Fin D.m → Int := fun v => (tb.psiMap.find? (P.vRole v)).getD 0
  let wLInt : Fin D.B → Int := fun k => P.wiBnd k * psiV (D.boundary.owner k)
  let wRInt : Fin D.B → Int := fun k => P.wjBnd k * psiV (D.boundary.owner (D.boundary.next k))
  let wCutLInt : Int := P.wiCut * psiV (D.boundary.owner (ownerPrev D kEar))
  let wCutRInt : Int := P.wjCut * psiV (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
  have hNextPrev : ∀ k : Fin D.B, D.boundary.next (ownerPrev D k) = k := fun k =>
    DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D k
  refine
    { hDenEq := P.hDenEq
      hDenPos := P.hDenPos
      vRole := P.vRole
      lxInt := fun e => (flux e).1
      leInt := fun e => (flux e).2
      hlxAnti := fun e =>
        (canonicalEdgeFlux301_swap D tb P.vRole P.faceType P.hFaceTypeNe0
          P.odInt P.hOdAnti P.wiBnd P.wjBnd (some (kEar, P.wiCut, P.wjCut)) e).1
      hleAnti := fun e =>
        (canonicalEdgeFlux301_swap D tb P.vRole P.faceType P.hFaceTypeNe0
          P.odInt P.hOdAnti P.wiBnd P.wjBnd (some (kEar, P.wiCut, P.wjCut)) e).2
      wLInt := wLInt
      wRInt := wRInt
      wCutLInt := wCutLInt
      wCutRInt := wCutRInt
      hPsiLeft := by
        dsimp only [wRInt, wCutLInt, psiV]
        rw [hNextPrev]
        rcases P.hPsiCancel with hp0 | ⟨hL, _, _⟩
        · rw [hp0]; simp
        · have : P.wjBnd (ownerPrev D (ownerPrev D kEar)) *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 +
            P.wiCut *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 =
            (P.wjBnd (ownerPrev D (ownerPrev D kEar)) + P.wiCut) *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 := by ring
          rw [this, hL, zero_mul]
      hPsiRight := by
        dsimp only [wLInt, wCutRInt, psiV]
        rw [ownerStep_two_ownerPrev]
        rcases P.hPsiCancel with hp0 | ⟨_, hR, _⟩
        · rw [hp0]; simp
        · have : P.wiBnd (D.boundary.next kEar) *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 +
            P.wjCut *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 =
            (P.wiBnd (D.boundary.next kEar) + P.wjCut) *
              (tb.psiMap.find? (P.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 := by ring
          rw [this, hR, zero_mul]
      hPsiOther := fun k hk1 hk2 hk3 => by
        dsimp only [wLInt, wRInt, psiV]
        rw [hNextPrev]
        rcases P.hPsiCancel with hp0 | ⟨_, _, hO⟩
        · rw [hp0]; simp
        · have : P.wiBnd k * (tb.psiMap.find? (P.vRole (D.boundary.owner k))).getD 0 +
            P.wjBnd (ownerPrev D k) * (tb.psiMap.find? (P.vRole (D.boundary.owner k))).getD 0 =
            (P.wiBnd k + P.wjBnd (ownerPrev D k)) *
              (tb.psiMap.find? (P.vRole (D.boundary.owner k))).getD 0 := by ring
          rw [this, hO k hk1 hk2 hk3, zero_mul]
      faceSlot := P.faceSlot
      bndSlot := P.bndSlot
      cutSlot := P.cutSlot
      faceGauge := P.faceGauge
      hFaceAlign := fun f hf => P.hFaceAlign f hf
      hBndAlign := fun k hk => by
        obtain ⟨hLt, hKey⟩ := P.hBndAlign k hk
        have hFluxB := canonicalEdgeFlux301_boundary D tb P.vRole P.faceType P.odInt
          P.wiBnd P.wjBnd (some (kEar, P.wiCut, P.wjCut)) k
        refine ⟨hLt, ?_⟩
        intro ui uj oa ob pi pj c
        have h1 : (flux (ui, uj)).1 =
            (tb.eLxLe 4 0 oa ob 0 false (P.wiBnd k) (P.wjBnd k)).1 := congrArg Prod.fst hFluxB
        have h2 : (flux (ui, uj)).2 =
            (tb.eLxLe 4 0 oa ob 0 false (P.wiBnd k) (P.wjBnd k)).2 := congrArg Prod.snd hFluxB
        rw [h1, h2]
        exact hKey
      hCutAlign := by
        obtain ⟨hLt, hKey⟩ := P.hCutAlign
        have hFluxC := canonicalEdgeFlux301_cutChord D tb P.vRole P.faceType P.odInt
          P.wiBnd P.wjBnd kEar P.wiCut P.wjCut
        refine ⟨hLt, ?_⟩
        intro ui uj oa ob pi pj c
        have h1 : (flux (ui, uj)).1 =
            (tb.eLxLe 4 0 oa ob 0 true P.wiCut P.wjCut).1 := congrArg Prod.fst hFluxC
        have h2 : (flux (ui, uj)).2 =
            (tb.eLxLe 4 0 oa ob 0 true P.wiCut P.wjCut).2 := congrArg Prod.snd hFluxC
        rw [h1, h2]
        exact hKey
      hFacePerm := P.hFacePerm
      hBndPerm := P.hBndPerm
      hPiInt := P.hPiInt }

/-- Direct `CyclicDPTableTelescoping` discharge from `CleanExcisedRolePlan301` via
`CyclicDP.WitnessConstruction.cyclicDP_telescoping_of_roleLedger_e1`. -/
theorem cyclicDP_telescoping_of_cleanExcisedRolePlan
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {rawCert : FixedSkeletonDPCert} {tb : BndTable301}
    {fKeys : Array FaceKey} {bKeys : Array BndKeyInt}
    {kEar : Fin D.B} {hEar : isRawOOOEars D kEar}
    {cycleSteps : List DPTransEdge}
    (hFK2 : ∀ idx < rawCert.faceBounds.size,
      K2FaceCert (faceSpecOfKey (fKeys.getD idx default)) (rawCert.faceBounds.getD idx 0))
    (hBK2 : ∀ idx < rawCert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (rawCert.bndBounds.getD idx 0))
    (P : CleanExcisedRolePlan301 D rawCert tb fKeys bKeys kEar hEar cycleSteps) :
    CyclicDPTableTelescoping rawCert cycleSteps 0 :=
  cyclicDP_telescoping_of_roleLedger_e1 D hT hFK2 hBK2
    (buildK301ExcisedRoleLedger_of_cleanEar D P)

/-! ## Section 4: Master Final `CyclicDP` Entrypoints (`cyclicDP_final_closed`) -/

/-- **Unified Final `CyclicDP` (`k301`) Cell Mode on Raw `D`**:
discharges `oooBoundaryEdges D = ∅` / unique `kEar` automatically via
`Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`, `maxFanDegree`/`hTipLe`
automatically via `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB` (or `DomainBox`),
and telescoping directly from `CoreFullRolePlan301` / `K301FullRoleLedger` / `CleanExcisedRolePlan301`. -/
inductive CyclicDPFinalMode
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (cert : K301FullCert) (skIdx : Nat) : Prop where
  | cleanOrd
      (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hB : D.B = cert.B)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (hHShell : (cert.skels.getD skIdx default).hShell =
        canonicalDihedralHShell D hT ha0 hK skShift mirror)
      (hEarTips : checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true)
      (hGmc : maxFanDegree D ≤ cert.gmc)
      (hGmt : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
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
      (hPlan : ∀ (i : Fin cert.items.size)
        (rw : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
          (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
        cert.items[i].skIdx = skIdx →
        let sk := cert.skels.getD skIdx default
        let mt := cert.mothers.getD cert.items[i].mid default
        let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
          | some (_, fu, _, _) => fu | none => 0
        let dpSh := dpShift sk.K fu0 skShift mirror
        let res := buildItem301RawGraph cert sk rw.raw.tb
        let rawCert := mkItem301RawCert cert sk mt cert.items[i] res.1 res.2.1
          rw.raw.faceBounds rw.raw.bndBounds
        let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
          (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 hK dpSh mirror) t)
          (buildE1StepTrace false rawCert.filter.psiMode 0 0 []) none
        Nonempty (CoreFullRolePlan301 D hT ha0 rawCert rw.raw.tb res.2.2.fList res.2.2.bList
          hK dpSh mirror cycleSteps))
  | singleCap
      (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
      (hC2Ne : cert.c2Flag ≠ 0)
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
      (hLedger : ∀ (i : Fin cert.items.size)
        (rw : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
          (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
        cert.items[i].skIdx = skIdx →
        let sk := cert.skels.getD skIdx default
        let mt := cert.mothers.getD cert.items[i].mid default
        let res := buildItem301RawGraph cert sk rw.raw.tb
        let rawCert := mkItem301RawCert cert sk mt cert.items[i] res.1 res.2.1
          rw.raw.faceBounds rw.raw.bndBounds
        let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
        let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
          (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
          ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
          (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))
        Nonempty (K301FullRoleLedger D rawCert cycleSteps rw.raw.tb res.2.2.fList res.2.2.bList))
  | excisedEar
      (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
      (hE1Ne : cert.e1Flag ≠ 0)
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
      (hPlan : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar),
        oooBoundaryEdges D = {boundaryPrev D kEar, kEar} →
        ∀ (i : Fin cert.items.size)
          (rw : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
            (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
          cert.items[i].skIdx = skIdx →
          let sk := cert.skels.getD skIdx default
          let mt := cert.mothers.getD cert.items[i].mid default
          let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
            | some (_, fu, _, _) => fu | none => 0
          let w := excisedEarWord
            (canonicalDihedralWord D hT ha0 hK (dpShift sk.K fu0 skShift mirror) mirror) tCut
          let res := buildItem301RawGraph cert sk rw.raw.tb
          let rawCert := mkItem301RawCert cert sk mt cert.items[i] res.1 res.2.1
            rw.raw.faceBounds rw.raw.bndBounds
          let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
            (k301LocalAt w)
            (buildE1StepTrace true rawCert.filter.psiMode (cert.B - 1)
              (excisedCutPos w tCut rCut)
              ((List.range rawCert.K).map fun t =>
                stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % rawCert.K) 0))) none
          Nonempty (CleanExcisedRolePlan301 D rawCert rw.raw.tb res.2.2.fList res.2.2.bList
            kEar hEar.1 cycleSteps))

/-- **Master Final `CyclicDP` Closure (`cyclicDP_final_closed`)**:
wired directly to `ShardExtract.extract_cyclicDP_bundle` (`CyclicDP/Part00..03`),
`VoronoiK2OnlineUbSound`, `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`,
`OuterShellDecomposition.coreBlockCover_of_cover`, and `buildK301FullRoleLedger_of_coreCover` /
`buildK301ExcisedRoleLedger_of_cleanEar`. -/
theorem cyclicDP_final_closed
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
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (mode : CyclicDPFinalMode D hT ha0 cert skIdx) :
    False := by
  have hNative : checkNativePayload p = true := extract_cyclicDP_bundle hShard idx hIdx heq
  obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
    native_checkK301FullFromPayload_raw_sound_ex hSound hNative
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, hiSk, _, ⟨rw⟩⟩ := hRawEx hSkLt
  set sk := cert.skels.getD skIdx default
  set mt := cert.mothers.getD cert.items[i].mid default
  set it := cert.items[i]
  set res := buildItem301RawGraph cert sk rw.raw.tb
  set rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 rw.raw.faceBounds rw.raw.bndBounds
  have hChkRaw : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkFixedSkeletonDP rawCert = true := rw.raw.hCheckRaw hWfSk
  have hSchema : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
  have hRawK : rawCert.K = sk.K := rfl
  have hRawFilt : rawCert.filter = mkItem301Filter cert sk := rfl
  cases mode with
  | cleanOrd he1 hq0 hE1Zero hC2Zero hB hK skShift mirror hHShell hEarTips
      hGmc hGmt hGBounds hNoOrd00 hPlan =>
      have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      let dpSh := dpShift sk.K fu0 skShift mirror
      have hFilt := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.wordMatchesDPFilter_k301_cleanOrd D hT ha0 hClean hValid
        hE1Zero hC2Zero hB hK skShift mirror hHShell
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkSkel301EarTips_sound hEarTips)
        hGmc hGmt hGBounds hNoOrd00
      have hE1False : rawCert.filter.e1Flag = false := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
      let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover D hT
        (canonicalCoreCover D hT ha0) hClean rawCert hFilterK (hK.trans hRawK.symm) hK3 hE1False
        dpSh mirror k301LocalCode (selectRawTermSpec rawCert)
        (rw.raw.hCoreComplete hE1Zero hWfSk)
        (by rw [hRawFilt]; exact hFilt)
      obtain ⟨P⟩ := hPlan i rw hiSk
      have hTel := cyclicDP_telescoping_of_coreFullRolePlan D hT ha0 hClean
        rw.raw.hFaceK2
        (fun idx hlt => by
          have h := rw.raw.hBndK2 idx hlt
          rw [hValid.hUNum, hValid.hUDen] at h
          exact h) P
      refine DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
      have hj0 : j = 0 := by
        have hk1 : rawCert.kTables = 1 := rfl
        omega
      subst hj0
      exact hTel
  | singleCap he1 hq0 hC2Ne hNoEars hB hKFull shift mirror capIdx hCapLt
      hCoreLe hTipALe hTipBLe hLedger =>
      have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
      let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
      have hFilt := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.wordMatchesDPFilter_k301_singleCap D hT ha0 hClean hValid
        hC2Ne hNoEars hB hKFull shift mirror capIdx hCapLt hCoreLe hTipALe hTipBLe
      have hE1Zero : cert.e1Flag = 0 := (hValid.hC2Compat hC2Ne).2.1
      have hE1False : rawCert.filter.e1Flag = false := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
      have hC2True : rawCert.filter.c2Flag = true := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hC2Ne]
      have hGLo0 : rawCert.filter.gLo = 0 := by
        rcases hValid.hMode with hm | hm <;>
          simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hm]
      let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover_c2 D rawCert hFilterK hK3
        hE1False hC2True shift mirror fullWord
        (canonicalDihedralWord_length D hT ha0 hKFull shift mirror)
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalCapWord_sum_pos D hT ha0 hClean hKFull shift mirror)
        capIdx hCapLt
        ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipALe⟩
        ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipBLe⟩
        k301LocalCode (selectRawTermSpec rawCert)
        (rw.raw.hCoreComplete hE1Zero hWfSk)
        (by rw [hRawFilt]; exact hFilt)
      obtain ⟨L⟩ := hLedger i rw hiSk
      have hTel := cyclicDP_telescoping_of_roleLedger_full D hT
        rw.raw.hFaceK2
        (fun idx hlt => by
          have h := rw.raw.hBndK2 idx hlt
          rw [hValid.hUNum, hValid.hUDen] at h
          exact h) L
      refine DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
      have hj0 : j = 0 := by
        have hk1 : rawCert.kTables = 1 := rfl
        omega
      subst hj0
      exact hTel
  | excisedEar he1 hq0 hE1Ne hB hK skShift mirror tCut htCut rCut hrCut
      hCoreLe hTipBounds hGBounds hNoOrd00 hPlan =>
      obtain ⟨kEar, hEar, hOOO⟩ := singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      let dpSh := dpShift sk.K fu0 skShift mirror
      let word := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
      have hWLen : word.length = sk.K :=
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.excisedEarWord_length _ _).trans
          (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
      have hWSum : word.sum = cert.B - 1 := by
        rw [← hB]
        exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
      have h7 := seven_le_boundary D
      have hB03 : 3 ≤ cert.B - 1 := by omega
      have hCutLt : excisedCutPos word tCut rCut < cert.B - 1 := by
        rw [← hWSum]
        exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
      have hFilt := DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.wordMatchesDPFilter_k301_excisedEar hValid hE1Ne
        hWLen hWSum hCoreLe hTipBounds hGBounds hNoOrd00
      have hE1True : rawCert.filter.e1Flag = true := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hE1Ne]
      let stepEdgeCounts := (List.range rawCert.K).map fun t =>
        stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % rawCert.K) 0)
      have hSecLen : stepEdgeCounts.length = rawCert.K := by simp [stepEdgeCounts]
      have hSecSum : stepEdgeCounts.sum = cert.B - 1 := by
        dsimp only [stepEdgeCounts]
        rw [hRawK, ← hWLen]
        exact (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepBndEdgeCounts_sum_eq_word_sum word (by omega)).trans hWSum
      have hStepCnt : ∀ t < rawCert.K, stepEdgeCounts.getD t 0 =
          stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % rawCert.K) 0) := by
        intro t ht
        simp [stepEdgeCounts, List.getD, ht]
      let w := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.k301_cycle_witness_of_online_complete_e1 D rawCert hFilterK hK3
        hE1True dpSh mirror word hWLen (by omega) (cert.B - 1) (excisedCutPos word tCut rCut)
        hB03 hCutLt stepEdgeCounts hSecLen hSecSum hStepCnt k301LocalCode
        (selectRawTermSpec rawCert) (rw.raw.hOnlineComplete hWfSk)
        (by rw [hRawFilt]; exact hFilt)
      obtain ⟨P⟩ := hPlan kEar hEar hOOO i rw hiSk
      have hTel := cyclicDP_telescoping_of_cleanExcisedRolePlan D hT
        rw.raw.hFaceK2
        (fun idx hlt => by
          have h := rw.raw.hBndK2 idx hlt
          rw [hValid.hUNum, hValid.hUDen] at h
          exact h) P
      refine DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
      have hj0 : j = 0 := by
        have hk1 : rawCert.kTables = 1 := rfl
        omega
      subst hj0
      exact hTel

/-- **Clean `m = 30` + `DomainBox` + `gReqByB` Convenience Specialization (`cyclicDP_clean_final_closed`)**:
automatically discharges `ha0`, `hClean`, `hMaxCore`, `hTipLe` (via `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB`
when `gReqByB D.B ≤ cert.gmc, cert.gmt`), `hNoOrd00` (when `cert.noOrd00 = 0 ∨ zeroFanCount D ≤ 1`),
and `skIdx`/`hHShell` (via `findSkelIdxByHShellDihedral`). -/
theorem cyclicDP_clean_final_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {payloads : Array Payload}
    (hShard : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (idx : Nat) (hIdx : idx < payloads.size) {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
    (hB : D.B = cert.B) (hGmcBnd : gReqByB D.B ≤ cert.gmc) (hGmtBnd : gReqByB D.B ≤ cert.gmt)
    {skIdx skShift : Nat} {mirror : Bool}
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (hFindSk : findSkelIdxByHShellDihedral cert.skels
      (canonicalDihedralHShell D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) hK 0 false) =
      some (skIdx, skShift, mirror))
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (hEarTips : checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true)
    (hGBounds : ∀ (pos lo hi : Nat), (pos, lo, hi) ∈ cert.gBounds →
      lo ≤ (canonicalDihedralWord D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
        skShift mirror).getD pos 0 ∧
      (canonicalDihedralWord D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
        skShift mirror).getD pos 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 = 0 ∨ zeroFanCount D ≤ 1)
    (hPlan : ∀ (i : Fin cert.items.size)
      (rw : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
        (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
      cert.items[i].skIdx = skIdx →
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let sk := cert.skels.getD skIdx default
      let mt := cert.mothers.getD cert.items[i].mid default
      let fu0 := match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0
      let dpSh := dpShift sk.K fu0 skShift mirror
      let res := buildItem301RawGraph cert sk rw.raw.tb
      let rawCert := mkItem301RawCert cert sk mt cert.items[i] res.1 res.2.1
        rw.raw.faceBounds rw.raw.bndBounds
      let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
        (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 hK dpSh mirror) t)
        (buildE1StepTrace false rawCert.filter.psiMode 0 0 []) none
      Nonempty (CoreFullRolePlan301 D hT ha0 rawCert rw.raw.tb res.2.2.fList res.2.2.bList
        hK dpSh mirror cycleSteps)) :
    False := by
  have ha0 : attachedLeafCount D = 0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  obtain ⟨hSkLt, hHShell⟩ := findSkelIdxByHShellDihedral_sound D hT ha0 hK hFindSk
  refine cyclicDP_final_closed hSound D hT ha0 hShard idx hIdx heq hDec hCert hSkLt hWfSk
    (.cleanOrd he1 hq0 hE1Zero hC2Zero hB hK skShift mirror hHShell hEarTips
      (maxFanDegree_le_of_gReqByB D hT hm30 hGmcBnd)
      (fun fm _ => canonicalDihedralWord_le_of_gReqByB D hT ha0 hm30 hK skShift mirror hGmtBnd fm)
      hGBounds
      (fun hnz => by
        rcases hNoOrd00 with h0 | hz1
        · exact absurd h0 hnz
        · exact noOrd00_of_zeroFan_le_one D hT ha0 hK skShift mirror hz1 _)
      hPlan)

/-- **Automatic `4`-Group `g_bounds` Dispatch (`cyclicDP_gBounds_final_closed`)**:
discharges `hLe` and `hTip` automatically from `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB`
and `canonicalDihedralWord_earTip_ge_one` across `ActivePartitionTable.d3GBoundsGroups`. -/
theorem cyclicDP_gBounds_final_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {grp : D3GBoundsGroup} (hGrp : grp ∈ d3GBoundsGroups)
    (hGReq : (gReqByB D.B : Int) = grp.gMaxReq)
    (hK : shellCount D = grp.isTip.length) (shift : Nat) (mirror : Bool)
    (hTipsDeg2 : ∀ i < grp.isTip.length, grp.isTip.getD i false = true →
      (canonicalDihedralHShell D hT ha0 hK shift mirror).getD i 0 = 2)
    (hClose : ∀ bIdx ∈ grp.bundleIdxs, ∀ spec : D3CyclicBundleSpec,
      d3CyclicBundleTable[bIdx]? = some spec →
      (∀ c ∈ spec.gBounds, c.pos < grp.isTip.length →
        c.lo ≤ ((canonicalDihedralWord D hT ha0 hK shift mirror).getD c.pos 0 : Int) ∧
        ((canonicalDihedralWord D hT ha0 hK shift mirror).getD c.pos 0 : Int) ≤ c.hi) →
      False) :
    False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hLen := canonicalDihedralWord_length D hT ha0 hK shift mirror
  refine native_cyclicDP_gBounds_group_closed hGrp hGReq hLen
    (fun i _ => canonicalDihedralWord_le_of_gReqByB D hT ha0 hm30 hK shift mirror le_rfl i)
    (fun i hi ht => canonicalDihedralWord_earTip_ge_one D hT ha0 hClean hK shift mirror hi
      (hTipsDeg2 i hi ht))
    (fun bIdx hb spec hSpec hSat =>
      hClose bIdx hb spec hSpec fun c hc hpos => hSat c hc (by omega))

/-! ## Section 5: Computable `PhysLeaf`, `Cand`, and `GlobalOracle` (`K5`) Shard Dischargers -/

/-- Pure computable online-K2 verifier certifying every face and boundary bound of
every word inside a decoded `PhysLeafCert` via `NativeKernel.VoronoiK2`. -/
def checkPhysLeafOnlineK2 (cert : PhysLeafCert) (tolFace tolBnd : Int) : Bool :=
  match decodePhysVecs cert with
  | none => false
  | some pvecs =>
    (List.range cert.words.size).all fun wi =>
      let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wi #[]
      ((List.range tri.faces.size).all fun fi =>
        match NativeKernel.VoronoiK2.evalFaceUpperOnline
          (toNKFaceSpec (physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[]))) tolFace with
        | some (v, _) => decide (v ≤ cert.faceBounds.getD (tri.faceBoundIdxs.getD fi 0) 0)
        | none => false) &&
      ((List.range tri.B).all fun j =>
        match NativeKernel.VoronoiK2.evalBoundaryUpperOnline
          (toNKBoundarySpec (physTriBndSpec cert.den tri pvec j)) tolBnd with
        | some (v, _) => decide (v ≤ cert.bndBounds.getD (tri.bndBoundIdxs.getD j 0) 0)
        | none => false)

/-- **Pure-`Bool` Online-K2 Soundness for `PhysLeaf`**:
discharges `PhysLeafK2Valid cert` (and hence `hWordArea`/`hEval`) directly from
`VoronoiK2OnlineUbSound` and `checkPhysLeafOnlineK2 cert tolFace tolBnd = true`. -/
theorem physLeafK2Valid_of_checkOnlineK2 (hSound : VoronoiK2OnlineUbSound)
    {cert : PhysLeafCert} {tolFace tolBnd : Int}
    (hOk : checkPhysLeafOnlineK2 cert tolFace tolBnd = true) :
    PhysLeafK2Valid cert := by
  refine physLeafK2Valid_of_nativeOnlineK2 hSound tolFace tolBnd ?_
  intro pvecs hpv wi hwi
  unfold checkPhysLeafOnlineK2 at hOk
  rw [hpv] at hOk
  dsimp only at hOk
  have hw := List.all_eq_true.mp hOk wi (List.mem_range.mpr hwi)
  have hwAnd := (Bool.and_eq_true _ _).mp hw
  set tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
  set pvec := pvecs.getD wi #[]
  refine ⟨fun fi hfi => ?_, fun j hj => ?_⟩
  · have hf := List.all_eq_true.mp hwAnd.1 fi (List.mem_range.mpr hfi)
    cases hEv : NativeKernel.VoronoiK2.evalFaceUpperOnline
        (toNKFaceSpec (physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[]))) tolFace with
    | none =>
      rw [hEv] at hf
      exact Bool.noConfusion hf
    | some p =>
      rcases p with ⟨v, fb⟩
      rw [hEv] at hf
      exact ⟨v, fb, rfl, of_decide_eq_true hf⟩
  · have hb := List.all_eq_true.mp hwAnd.2 j (List.mem_range.mpr hj)
    cases hEv : NativeKernel.VoronoiK2.evalBoundaryUpperOnline
        (toNKBoundarySpec (physTriBndSpec cert.den tri pvec j)) tolBnd with
    | none =>
      rw [hEv] at hb
      exact Bool.noConfusion hb
    | some p =>
      rcases p with ⟨v, fb⟩
      rw [hEv] at hb
      exact ⟨v, fb, rfl, of_decide_eq_true hb⟩

/-- **Direct Shard-Wired `PhysLeaf` Exclusion (`physLeaf_shard_final_closed`)**:
extracts `checkNativePhysLeafPayload` directly from `PartitionTree.checkShard` via
`ShardExtract.extract_physleaf_bundle` and closes from `VoronoiK2OnlineUbSound` +
`checkPhysLeafOnlineK2` + `checkPhysLeafWordComplete`. -/
theorem physLeaf_shard_final_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {ptreePayloads physLeafPayloads : Array Payload}
    (hPTShard : (ptreePayloads.all checkNativePTreePayload &&
      physLeafPayloads.all checkNativePhysLeafPayload) = true)
    (j : Nat) (hj : j < physLeafPayloads.size) {p : Payload} (heq : physLeafPayloads[j] = p)
    {cert : PhysLeafCert} (hDec : decodePhysLeafBundleFromPayload p = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (sid : Nat) (tolFace tolBnd : Int)
    (hComplete : checkPhysLeafWordComplete cert sid
      (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true)
    (hEvalOk : checkPhysLeafOnlineK2 cert tolFace tolBnd = true) :
    False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hNative : checkNativePhysLeafPayload p = true :=
    extract_physleaf_bundle hPTShard j hj heq
  have hAux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafBundleFromPayload p = true := by
    change DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload p = true
    rwa [← DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPhysLeafPayload_eq p]
  exact DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.physLeaf_payload_excluded_of_cover D hT ha0 hClean p hAux hDec
    hN hB sid (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkPhysLeafWordComplete_sound hComplete)
    (physLeafK2Valid_of_checkOnlineK2 hSound hEvalOk)

/-- Computable search finding a candidate leaf `k: Fin 21` embedding `k1Faces` under
`(candShift, isoMap, isoInv)`. -/
def findCand21K1Iso (k1Faces : Array TriFace) (candShift : Nat)
    (isoMap isoInv : Array Nat) : Option (Fin 21) :=
  (List.finRange 21).find? fun k =>
    checkFacesEdgesInCandidateLeafIso k k1Faces candShift isoMap isoInv

theorem cand_final_closed_of_findIso
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hm : D.m = 30) (hB : D.B = 16)
    (candShift : Nat) (isoMap isoInv : Array Nat) {k : Fin 21}
    (hFind : findCand21K1Iso (canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k) :
    False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hIso : checkFacesEdgesInCandidateLeafIso k (canonicalK1Faces D hT ha0)
      candShift isoMap isoInv = true := by
    unfold findCand21K1Iso at hFind
    have hs := List.find?_some (p := fun j =>
      checkFacesEdgesInCandidateLeafIso j (canonicalK1Faces D hT ha0) candShift isoMap isoInv) hFind
    exact hs
  exact candLeaf_forward_excluded_of_clean_cover D hT ha0 hClean hm hB k candShift isoMap isoInv hIso

/-- Computable `HermitianCert` exact-`k1Faces` guard (checking `n`, `B`, `upperRadiusQ ≤ U`,
and `k1Faces` equality). -/
def checkHermitianK1Match (n B : Nat) (k1Faces : Array TriFace) (cert : HermitianCert) : Bool :=
  (cert.n == n) && (cert.B == B) && decide (upperRadiusQ ≤ cert.U) && (cert.k1Faces == k1Faces)

/-- Computable `HermitianCert` dihedral-isomorphism guard. -/
def checkHermitianIsoMatch (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (cert : HermitianCert) : Bool :=
  (cert.n == n) && (cert.B == B) && decide (upperRadiusQ ≤ cert.U) &&
  checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv

/-- Computable `SchurRLTCert` dihedral-isomorphism guard. -/
def checkSchurK1Match (n B : Nat) (k1Faces : Array TriFace)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (cert : SchurRLTCert) : Bool :=
  (cert.n == n) && (cert.B == B) && decide (upperRadiusQ ≤ cert.U) &&
  checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv

private theorem upperRadius_le_of_rat_le {U : ℚ} (h : upperRadiusQ ≤ U) :
    upperRadius ≤ (U : ℝ) := by
  unfold upperRadius
  exact_mod_cast h

/-- **Shard-Wired `GlobalOracle` (`K5`) Leaf Witness**:
pulls verified Hermitian (`17`) and Schur-RLT (`3`) bundles directly out of
`GlobalOracle.checkShard` via `ShardExtract` and closes via `Bridges.NativeAuxGlobal` +
`CyclicDP.ExclusionBridge.canonicalK1Match`. -/
inductive GlobalOracleK5ShardWitness
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hermArr schurArr : Array Payload) : Prop where
  | ofHermitianK1
      (i : Nat) (hi : i < hermArr.size) (p : Payload) (heq : hermArr[i] = p)
      (certs : Array HermitianCert) (hDec : decodeHermitianPayload p = some certs)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (hMatch : checkHermitianK1Match D.m D.B (canonicalK1Faces D hT ha0) cert = true)
  | ofHermitianIso
      (i : Nat) (hi : i < hermArr.size) (p : Payload) (heq : hermArr[i] = p)
      (certs : Array HermitianCert) (hDec : decodeHermitianPayload p = some certs)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hMatch : checkHermitianIsoMatch D.m D.B (canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv cert = true)
  | ofSchurK1
      (i : Nat) (hi : i < schurArr.size) (p : Payload) (heq : schurArr[i] = p)
      (certs : Array SchurRLTCert) (hDec : decodeSchurPayload p = some certs)
      (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hMatch : checkSchurK1Match D.m D.B (canonicalK1Faces D hT ha0)
        isoShift isoMirror isoMap isoInv cert = true)

theorem GlobalOracleK5ShardWitness.toNativeK5Discharge
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    {hermArr schurArr cacheArr : Array Payload} {chkC : Payload → Bool}
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (w : GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    NativeK5Discharge D hT ha0 hClean := by
  cases w with
  | ofHermitianK1 i hi p heq certs hDec cert hMem hMatch =>
    unfold checkHermitianK1Match at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨hN, hB⟩, hU⟩, hFaces⟩ := hMatch
    exact .ofNativeHermitianK1 p (extract_hermitian_bundle hGOShard i hi heq)
      certs hDec cert hMem hN hB (upperRadius_le_of_rat_le hU) hFaces
  | ofHermitianIso i hi p heq certs hDec cert hMem isoShift isoMirror isoMap isoInv hMatch =>
    unfold checkHermitianIsoMatch at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨hN, hB⟩, hU⟩, hIso⟩ := hMatch
    exact .ofNativeHermitianIso p (extract_hermitian_bundle hGOShard i hi heq)
      certs hDec cert hMem hN hB (upperRadius_le_of_rat_le hU)
      isoShift isoMirror isoMap isoInv hIso
  | ofSchurK1 i hi p heq certs hDec cert hMem isoShift isoMirror isoMap isoInv hMatch =>
    unfold checkSchurK1Match at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨hN, hB⟩, hU⟩, hIso⟩ := hMatch
    exact .ofNativeSchurK1 p (extract_schur_bundle hGOShard i hi heq)
      certs hDec cert hMem hN hB (upperRadius_le_of_rat_le hU)
      isoShift isoMirror isoMap isoInv hIso

/-- Direct standalone exclusion from `GlobalOracle.checkShard` via `Bridges.NativeAuxGlobal`. -/
theorem globalOracle_k5_shard_final_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {hermArr schurArr cacheArr : Array Payload} {chkC : Payload → Bool}
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (w : GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  let m0 := DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Match D hT ha0 hClean
  cases w with
  | ofHermitianK1 i hi p heq certs hDec cert hMem hMatch =>
    unfold checkHermitianK1Match at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨hN, hB⟩, hU⟩, hFaces⟩ := hMatch
    have hm : DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces := by
      rw [hN, hB, hFaces]; exact m0
    exact nk_hermitian_payload_excluded_of_upperRadius p
      (extract_hermitian_bundle hGOShard i hi heq) certs hDec D
      ⟨cert, hMem, upperRadius_le_of_rat_le hU, ⟨hm⟩⟩
  | ofHermitianIso i hi p heq certs hDec cert hMem isoShift isoMirror isoMap isoInv hMatch =>
    exact (GlobalOracleK5ShardWitness.ofHermitianIso i hi p heq certs hDec cert hMem
      isoShift isoMirror isoMap isoInv hMatch |>.toNativeK5Discharge (hClean := hClean) hGOShard
      |>.toPayloadDischarge).excluded nkIvOps_sound
  | ofSchurK1 i hi p heq certs hDec cert hMem isoShift isoMirror isoMap isoInv hMatch =>
    unfold checkSchurK1Match at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨hN, hB⟩, hU⟩, hIso⟩ := hMatch
    have hm : DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch D cert.n cert.B
        (canonicalK1Faces D hT ha0) := by
      rw [hN, hB]; exact m0
    exact nk_schur_payload_k1_excluded p
      (extract_schur_bundle hGOShard i hi heq) certs hDec D
      ⟨cert, hMem, (DiskCovering.N30.Lower.Residual.Interface.rho_lt_upperRadius D).le.trans (upperRadius_le_of_rat_le hU),
        canonicalK1Faces D hT ha0, isoShift, isoMirror, isoMap, isoInv, hIso, ⟨hm⟩⟩

/-! ## Section 6: Master Final `PartitionTree` Entrypoints (`partitionTree_final_closed`) -/

/-- **Shard-Wired `PartitionTree` Active-Leaf Witness (`PTFinalActiveWitness`)**:
discharges an active leaf via EITHER:
1. a checked `CyclicDP` shard bundle + `CoreFullRolePlan301` (building `K301FullRoleLedger`
   automatically via `OuterShellDecomposition.coreBlockCover_of_cover`!), OR
2. a checked `PhysLeaf` bundle from the `PartitionTree` shard + pure-`Bool`
   `checkPhysLeafOnlineK2` & `checkPhysLeafWordComplete`. -/
inductive PTFinalActiveWitness
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    (physLeafPayloads : Array Payload) : Prop where
  | ofCyclicDPShard
      (cyclicPayloads : Array Payload)
      (hCyclicShard : cyclicPayloads.all (fun p =>
        match p.decode with
        | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
        | none => false) = true)
      (cIdx : Nat) (hcIdx : cIdx < cyclicPayloads.size) (p : Payload) (heq : cyclicPayloads[cIdx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hE1Zero : cert.e1Flag = 0)
      (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
      (hSkK : (cert.skels.getD skIdx default).K = dom.K)
      (hCompat : checkDPFilterCompat dom sk ob
        (mkItem301Filter cert (cert.skels.getD skIdx default)) = true)
      (hPlan : ∀ (i : Fin cert.items.size)
        (rw : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default)
          (cert.mothers.getD cert.items[i].mid default) cert.items[i]),
        cert.items[i].skIdx = skIdx →
        let sk3 := cert.skels.getD skIdx default
        let mt := cert.mothers.getD cert.items[i].mid default
        let res := buildItem301RawGraph cert sk3 rw.raw.tb
        let rawCert := mkItem301RawCert cert sk3 mt cert.items[i] res.1 res.2.1
          rw.raw.faceBounds rw.raw.bndBounds
        let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
          (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) shift mirror) t)
          (buildE1StepTrace false rawCert.filter.psiMode 0 0 []) none
        Nonempty (CoreFullRolePlan301 D hT ha0 rawCert rw.raw.tb res.2.2.fList res.2.2.bList
          (hK.trans hSkK.symm) shift mirror cycleSteps))
  | ofPhysLeafShard
      (j : Nat) (hj : j < physLeafPayloads.size) (p : Payload) (heq : physLeafPayloads[j] = p)
      (cert : PhysLeafCert) (hDec : decodePhysLeafBundleFromPayload p = some cert)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (tolFace tolBnd : Int)
      (hComplete : checkPhysLeafWordComplete cert sk.sid
        (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true)
      (hEvalOk : checkPhysLeafOnlineK2 cert tolFace tolBnd = true)

/-- **Master Final `PartitionTree` Closure (`partitionTree_final_closed`)**:
closes ANY `PartitionTree` bundle directly from:
- raw `D`, `hT`, `hInBox: extractDomainPoint D ∈ box` (automatically discharging `ha0`,
  `hClean` via `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`, `hN`, `hB`, `hK`,
  `hD`, `hGMax` via `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB` / `box`,
  and `hRegime`!),
- the checked `PartitionTree` and `GlobalOracle` shard predicates (`ShardExtract`),
- `VoronoiK2OnlineUbSound`,
- computable `findPTreeSkelCatalogMatch` (`SkelCatalogMatch`), and
- shard-wired leaf witnesses (`PTFinalActiveWitness`, `NativeCandDischarge`,
  `GlobalOracleK5ShardWitness`). -/
theorem partitionTree_final_closed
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
    (hMetaOk : checkBundleSkelsMeta b = true)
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
    {sid : Nat} {sk : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, sk, shift, mirror))
    (hActive :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid
            (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
          PTFinalActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror physLeafPayloads)
    (hCand :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .cand →
          (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          NativeCandDischarge D hT ha0)
    (hK5 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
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
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
  have hPtNative : checkNativePTreePayload ptPayload = true :=
    extract_ptree_bundle hPTShard ptIdx hPtIdx hPtEq
  have hPtAux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload ptPayload = true := by
    rwa [← DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPartitionTreePayload_eq ptPayload]
  obtain ⟨b', obs, hPtDec', hVal, hEmptyOk⟩ :=
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload_sound ptPayload hPtAux
  rw [hPtDec] at hPtDec'
  cases hPtDec'
  obtain ⟨hSkUniq, hEarAll⟩ := DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.checkBundleSkelsMeta_sound hMetaOk
  obtain ⟨hskMem, hSidEq⟩ := findSkelBySid_mem hSk.hFind
  have hSidInDom : hSk.sk.sid ∈ b.dom.sids := hSidEq.symm ▸ hSk.hSidInDom
  have hKPos : 0 < b.dom.K := hK ▸ shellCount_pos_of_residual D hT
  match DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.routePartitionTree_of_coreBlockCover hVal hEmptyOk hSkUniq D hT
      (canonicalCoreCover D hT ha0) hClean hN hB hK hD hGMax hRegime
      hSk.shift hSk.mirror hSk.sk hskMem hSidInDom hKPos hSk.hHShell (hEarAll hSk.sk hskMem) with
  | .active lid ob hlid hobMem hkind hwin =>
      cases hActive obs hVal lid ob hlid hobMem hkind hwin with
      | ofCyclicDPShard cyclicPayloads hCyclicShard cIdx hcIdx p heq data hDec cert hCert
          skIdx hSkLt hE1Zero hWfSk hSkK hCompat hPlan =>
          have hNative : checkNativePayload p = true :=
            extract_cyclicDP_bundle hCyclicShard cIdx hcIdx heq
          obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
            native_checkK301FullFromPayload_raw_sound_ex hSound hNative
          rcases Option.some.inj (hDec.symm.trans hDec') with rfl
          rcases Option.some.inj (hCert.symm.trans hCert') with rfl
          obtain ⟨i, hiSk, _, ⟨rw⟩⟩ := hRawEx hSkLt
          set sk3 := cert.skels.getD skIdx default
          set mt := cert.mothers.getD cert.items[i].mid default
          set it := cert.items[i]
          set res := buildItem301RawGraph cert sk3 rw.raw.tb
          set rawCert := mkItem301RawCert cert sk3 mt it res.1 res.2.1
            rw.raw.faceBounds rw.raw.bndBounds
          have hChkRaw : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkFixedSkeletonDP rawCert = true :=
            rw.raw.hCheckRaw hWfSk
          have hSchema : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode rawCert = true :=
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
          unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode at hSchema
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
          have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
          have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
          have hE1False : rawCert.filter.e1Flag = false := by
            simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
          have hFiltDom := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.wordMatchesDPFilter_of_wordInObligation hKPos hwin
            (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkDPFilterCompat_sound hCompat)
          have hFiltRaw : DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.WordMatchesDPFilter rawCert.filter
              (canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) hSk.shift hSk.mirror) none := by
            have hEqF : rawCert.filter = mkItem301Filter cert sk3 := rfl
            rw [hEqF, DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord_cast D hT ha0
              (hK.trans hSkK.symm) hK hSk.shift hSk.mirror]
            exact hFiltDom
          let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover D hT
            (canonicalCoreCover D hT ha0) hClean rawCert hFilterK (hK.trans hSkK.symm) hK3 hE1False
            hSk.shift hSk.mirror k301LocalCode (selectRawTermSpec rawCert)
            (rw.raw.hCoreComplete hE1Zero hWfSk) hFiltRaw
          obtain ⟨P⟩ := hPlan i rw hiSk
          have hTel := cyclicDP_telescoping_of_coreFullRolePlan D hT ha0 hClean
            rw.raw.hFaceK2
            (fun idx hlt => by
              have h := rw.raw.hBndK2 idx hlt
              rw [hValid.hUNum, hValid.hUDen] at h
              exact h) P
          refine DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
          have hj0 : j = 0 := by
            have hk1 : rawCert.kTables = 1 := rfl
            omega
          subst hj0
          exact hTel
      | ofPhysLeafShard j hj p heq cert hDec hCN hCB tolFace tolBnd hComplete hEvalOk =>
          exact physLeaf_shard_final_closed hSound D hT ha0 he1 hq0 hPTShard j hj heq
            hDec hCN hCB hSk.sk.sid tolFace tolBnd hComplete hEvalOk
  | .cand ob ws hobMem hkind _ hws =>
      exact (hCand obs hVal ob ws hobMem hkind hws.1 hws.2).excluded hClean
  | .k5 ob ws hobMem hkind _ hws =>
      exact globalOracle_k5_shard_final_closed D hT ha0 he1 hq0 hGOShard
        (hK5 obs hVal ob ws hobMem hkind hws.1 hws.2)

/-- **13-Cell `ActivePartitionTable.skeletonPartitionTable` Final Dispatch**:
routes any `sid < sp.totalSkels` across all `13` skeleton-partitioned `d = 3..5` cells
directly to its owning bundle `(bundleIdx, ranges)`. -/
theorem partitionTree_skelPartition_final_closed
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels)
    (hClose : ∀ part ∈ sp.parts,
      (∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2) → False) :
    False :=
  native_partitionTree_skelPartition_closed hSp hSid hClose

end DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
