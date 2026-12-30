module

public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Bridges.AuxNative
public import DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
public import DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
import Mathlib.Tactic

@[expose] public section

/-!
End-to-end `CompactStream.Payload`-parameterized exclusion bridge on any
prepared 30-disk strict Voronoi cover `D: RadialStrictVoronoiCover 30 radius`
satisfying `ResidualTarget D` and `attachedLeafCount D = 0`, unifying the six
verified residual layers (`OuterShellDecomposition`, `CyclicDP.AutomatonSpec`,
`Bridges.AuxNative`, `Bridges.CyclicDPOnline`, `Bridges.GlobalOracleNative`, and
`Oracles.OracleAdapter`):

1. **Canonical Cover Extraction & Skeleton-Metadata Checks**:
   Automatically constructs `CoreBlockCover D`, positivity `0 < shellCount D`,
   central triangulation `(deepMap, centralTriFaces)` with both `hCentral` and
   `hCentralCover`, canonical `K1` triangulation faces `canonicalK1Faces`, and
   `PhysicalK1TriangulationMatch D D.m D.B (canonicalK1Faces D hT ha0)`,
   eliminating all intermediate topological-extraction hypotheses.
2. **General-Rotation Evaluator-Agnostic `PhysLeaf` Payload Closure**:
   Defines certificate-only specs `physTriFaceSpec` and `physTriBndSpec` and
   `PhysLeafK2Valid cert` (independent of `D`, boundary rotation `rot`, and
   `BoxTree` representations), proves exact all-6-permutation face-weight and
   shifted boundary-weight identities directly from `PhysLeafTriWitness`, and
   exports `physLeaf_payload_excluded_of_cover`.
3. **Gauge-Shifted K2 Telescoping & Unified `CyclicDP` (`schema = 301`) Closure**:
   Lifts `Bridges.CyclicDPOnline.{faceKey_unshifted_le, bndKey_unshifted_le}` to
   physical dual face, ordinary-boundary, and excised-ear cut-chord weights,
   and exports the single `CompactStream.Payload`-parameterized entry point
   `cyclicDP_cell_payload_excluded_of_cover` covering ordinary (`e1 = 0, c2 = 0`),
   single-`C6` cap (`c2 = 1, e1 = 0`), and excised single-ear (`e1 = 1`) cells
   under arbitrary dihedral `(shift, mirror)` symmetries and online K2 bounds.
4. **Unified `K5` (`Hermitian` / `Schur-RLT`) & `Cand` Payload Leaf Dischargers**:
   Combines `canonicalK1Match` with `Bridges.GlobalOracleNative` payload verifiers
   (`hermitian_payload_excluded`, `hermitian_payload_direct_excluded`,
   `schur_payload_k1_excluded`) and `OuterShellDecomposition.candLeaf_forward_excluded_of_clean_cover`.
5. **Unified `PartitionTree` (`k = 3` / `k = 31`) Payload Closure**:
   Exports `partitionTree_cell_payload_excluded_of_cover` supporting arbitrary
   `(shift, mirror)` and closing every leaf kind: `EMPTY` (automatically via
   `checkPartitionTreeBundleFromPayload_sound`), `ACTIVE` (via `k301` payload,
   general multi-table `FixedSkeletonDPCert`, or `PhysLeaf` payload), `CAND`
   (via `Frontend.CandidateExit`), and `K5` (via `Hermitian` or `Schur-RLT` payloads).
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid directedEdges)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 ResidualTarget rho_lt_upperRadius)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount shell_ge_seven)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaled_owner_length_pos lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites oooBoundaryEdges attachedLeafCount isRawOOOEars
   boundaryEdgeFace fanDegree maxFanDegree zeroFanCount)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac ownerStep ownerPrev
   boundaryEdgeWeight physicalTriangleWeight physicalFaceWeight
   physicalBoundaryWeight_eq_boundaryObj ordinary_boundary_domain cut_chord_boundary_domain
   chain_polar_span_eq physicalTriangleWeight_eq_faceObj
   scaled_voronoiAdjacent_sqDist_lt
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   global_telescoping_nonneg)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DomainSpec SkelMeta PartitionTree LeafObligation
   DPFilterSpec DPTransEdge TableTermSpec FixedSkeletonDPCert
   checkDPSchemaMode checkFixedSkeletonDP evalTableTermReal
   validatePartitionTree checkAllEmptyLeaves wordInObligation
   PhysWordTri PhysLeafCert checkPhysEdgeBalance decodePhysVecs checkPhysWord
   checkPhysLeaf phys_leaf_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord extractedHShell
   ear_face_structure ownerStep_two_ownerPrev
   dualCutBoundaryWeight excisedPsiCoeff excised_ear_telescoping_nonneg
   oracleBoundVal k3OracleValid_of_oracleBoundVal
   PhysicalTableTelescoping allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
   sum_evalTableTermReal_eq_flattened physTriFaceWeight)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData shellRing dihedralShellRing
   centralFaces b15_oooBoundaryEdges_empty
   finset_toList_map_perm_of_step_partition
   physEdgeSqW physEdgeLenW k1FullFaces k1FullTriangulation_match_of_cover
   checkFacesEdgesInCandidateLeafIso)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (coreBlockCover_of_cover extractCentralTriangulation_of_cover
   candLeaf_forward_excluded_of_clean_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301LocalAt
   stepEarCarryG buildE1StepTrace buildK301CycleSteps buildK301CycleSteps_length
   WordMatchesDPFilter K301TransitionComplete K301CycleWitness
   coreStepFaces coreStepBnd coreStepFaces_partition coreStepBnd_partition
   k301_cycle_witness_of_coreBlockCover k301_cycle_witness_of_coreBlockCover_c2
   routePartitionTree_of_coreBlockCover DPFilterCompatibleWithObligation
   wordMatchesDPFilter_of_wordInObligation
   checkPhysTriEdgeIncidence_props checkPhysTriEdgeIncidence_validIdx
   PhysLeafWordComplete physTriBndWeightShifted
   physTriBndWeightShifted_eq_boundaryEdgeWeight
   physTri_telescoping_conservation_shifted
   PhysLeafTriWitness physLeafTriWitness_of_coreBlockCover
   forwardK1Match_to_physicalK1 CandWordSetComplete)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle
   decodePartitionTreeBundleFromPayload checkPartitionTreeBundleFromPayload
   checkPartitionTreeBundleFromPayload_sound
   decodePhysLeafBundleFromPayload checkPhysLeafBundleFromPayload
   checkPhysLeafBundleFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (FaceKey BndKeyInt OnlineK2Oracle faceSpecOfKey bndSpecOfIntKey
   sortFace3 mkUnshiftedFaceSpec mkUnshiftedBndSpec
   faceKey_unshifted_le bndKey_unshifted_le
   Skel301 K301FullMother K301FullItem K301FullCert decodeK301FullCert
   skel301WellFormed selectRawTermSpec stepBndEdgeCount stepBndEdgeCounts_sum_eq_word_sum
   mkItem301Filter K301ItemCertData K301ItemValid K301BundleValid
   checkK301FullFromPayload checkK301FullFromPayload_sound
   k301_cycle_witness_of_online_complete_e1)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
  (PhysicalK1TriangulationMatch PhysicalOrientedTriangulationMatch)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (IvOps decodeHermitianPayload checkHermitianPayload
   hermitian_payload_excluded hermitian_payload_direct_excluded
   decodeSchurPayload checkSchurPayload schur_payload_k1_excluded)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert CertifiedK2Oracle
   FaceVertexAlignment BoundaryWeightAlignment
   k301_fullComplex_telescoping_of_certifiedK2
   k301_excisedEar_telescoping_of_certifiedK2
   fixed_skeleton_excluded_of_certifiedK2)

open scoped BigOperators Classical

/-! ## Section 1: Canonical Cover Extraction & Computable Skeleton-Metadata Checks -/

/-- Unconditional `CoreBlockCover D` extracted directly from `(D, hT, ha0)`. -/
noncomputable def canonicalCoreCover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) :
    CoreBlockCover D :=
  coreBlockCover_of_cover D hT ha0

/-- Positivity of `shellCount D` directly from `ResidualTarget D` (since `7 ≤ shellCount D`). -/
theorem shellCount_pos_of_residual
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    0 < shellCount D := by
  have h7 := shell_ge_seven D hT.1
  omega

/-- Canonical CCW shell ring on `Fin K` aligned by dihedral `(shift, mirror)`. -/
noncomputable def canonicalDihedralRing
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) :
    Fin K → Fin D.m :=
  dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
    (fun t : Fin K =>
      shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) (t.cast hK.symm))
    shift mirror

/-- Canonical CCW shell fan-degree word extracted directly from `(D, hT, ha0)`. -/
noncomputable def canonicalShellWord
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : List Nat :=
  extractedShellWord D (shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)))

/-- Dihedral-aligned shell fan-degree word for `(shift, mirror)`. -/
noncomputable def canonicalDihedralWord
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) : List Nat :=
  extractedShellWord D (canonicalDihedralRing D hT ha0 hK shift mirror)

/-- Dihedral-aligned shell-degree array `hShell` for `(shift, mirror)`. -/
noncomputable def canonicalDihedralHShell
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (shift : Nat) (mirror : Bool) : Array Nat :=
  extractedHShell D (canonicalDihedralRing D hT ha0 hK shift mirror)

/-- Casting the index count `K1 = K2` preserves `canonicalDihedralWord`. -/
theorem canonicalDihedralWord_cast
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K1 K2 : Nat} (hK1 : shellCount D = K1) (hK2 : shellCount D = K2)
    (shift : Nat) (mirror : Bool) :
    canonicalDihedralWord D hT ha0 hK1 shift mirror =
      canonicalDihedralWord D hT ha0 hK2 shift mirror := by
  have hEq : K1 = K2 := hK1.symm.trans hK2
  subst hEq
  rfl

/-- Identity dihedral alignment `(0, false)` recovers `canonicalShellWord`. -/
theorem canonicalDihedralWord_zero_false
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) :
    canonicalDihedralWord D hT ha0 hK 0 false = canonicalShellWord D hT ha0 := by
  unfold canonicalDihedralWord canonicalDihedralRing canonicalShellWord
  apply List.ext_getElem
  · simp [extractedShellWord, hK]
  · intro i hi1 hi2
    have hiK : i < K := by simpa [extractedShellWord] using hi1
    have hiS : i < shellCount D := by omega
    simp only [extractedShellWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      dihedralShellRing]
    congr 1; congr 1; apply Fin.ext
    change (0 + i) % K = i
    simp [Nat.mod_eq_of_lt hiK]

/-- Canonical central-triangulation face array extracted unconditionally from `(D, hT, ha0)`. -/
noncomputable def canonicalCentralTriFaces
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : Array TriFace :=
  (extractCentralTriangulation_of_cover D hT (canonicalCoreCover D hT ha0)).val.2

/-- Canonical full `K1` triangulation faces `(SOO ++ SSO ++ Central)` extracted
unconditionally from `(D, hT, ha0)`. -/
noncomputable def canonicalK1Faces
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : Array TriFace :=
  k1FullFaces D.B (shellCount D) (canonicalCentralTriFaces D hT ha0)
    (canonicalShellWord D hT ha0)

/-- Unconditional `PhysicalK1TriangulationMatch` on `canonicalK1Faces D hT ha0`
for every clean-boundary (`oooBoundaryEdges D = ∅`) cover. -/
noncomputable def canonicalK1Match
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) :
    PhysicalK1TriangulationMatch D D.m D.B (canonicalK1Faces D hT ha0) :=
  let hCore := canonicalCoreCover D hT ha0
  let ext := extractCentralTriangulation_of_cover D hT hCore
  forwardK1Match_to_physicalK1
    (k1FullTriangulation_match_of_cover D hT hCore hClean ext.val.1 ext.val.2 ext.property.2.1)

/-- Computable check that all `SkelMeta` entries in `skels` have unique `sid`. -/
def checkSkelsSidUnique (skels : Array SkelMeta) : Bool :=
  skels.toList.all fun sk1 =>
    skels.toList.all fun sk2 =>
      !(sk1.sid == sk2.sid) || (sk1 == sk2)

theorem checkSkelsSidUnique_sound {skels : Array SkelMeta}
    (h : checkSkelsSidUnique skels = true) :
    ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2 := by
  unfold checkSkelsSidUnique at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at h
  intro sk1 h1 sk2 h2 hsid
  rcases h sk1 h1 sk2 h2 with hne | heq
  · exact absurd hsid hne
  · exact heq

/-- Computable check that every ear-tip index in `sk.earTips` is `< K` and has `hShell[fm] = 2`. -/
def checkSkelEarTips (K : Nat) (sk : SkelMeta) : Bool :=
  sk.earTips.all fun fm => decide (fm < K) && (sk.hShell.getD fm 0 == 2)

theorem checkSkelEarTips_sound {K : Nat} {sk : SkelMeta}
    (h : checkSkelEarTips K sk = true) :
    ∀ fm ∈ sk.earTips, fm < K ∧ sk.hShell.getD fm 0 = 2 := by
  unfold checkSkelEarTips at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

/-- Combined computable metadata guard for a decoded `PartitionTreeBundle`. -/
def checkBundleSkelsMeta (b : PartitionTreeBundle) : Bool :=
  checkSkelsSidUnique b.skels && b.skels.toList.all (checkSkelEarTips b.dom.K)

theorem checkBundleSkelsMeta_sound {b : PartitionTreeBundle}
    (h : checkBundleSkelsMeta b = true) :
    (∀ sk1 ∈ b.skels.toList, ∀ sk2 ∈ b.skels.toList, sk1.sid = sk2.sid → sk1 = sk2) ∧
    (∀ sk ∈ b.skels.toList, ∀ fm ∈ sk.earTips, fm < b.dom.K ∧ sk.hShell.getD fm 0 = 2) := by
  unfold checkBundleSkelsMeta at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨checkSkelsSidUnique_sound h.1, fun sk hsk => checkSkelEarTips_sound (h.2 sk hsk)⟩

/-! ## Section 2: General-Rotation Evaluator-Agnostic `PhysLeaf` Payload Closure -/

/-- Certificate-only `FaceSpec` (`ordered = false`) induced by a 3-corner face record
`fc` of a `PhysWordTri` under price vector `pvec` and denominator `den`
(completely independent of `D`, boundary rotation `rot`, or `BoxTree` certificates). -/
def physTriFaceSpec (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (fc : Array (Nat × Nat × Int)) : FaceSpec :=
  let (a, e0, s0) := fc.getD 0 (0, 0, 0)
  let (b, e1, s1) := fc.getD 1 (0, 0, 0)
  let (c, e2, s2) := fc.getD 2 (0, 0, 0)
  { p0 := (pvec.getD (1 + a) 0 : ℚ) / (den : ℚ)
    p1 := (pvec.getD (1 + b) 0 : ℚ) / (den : ℚ)
    p2 := (pvec.getD (1 + c) 0 : ℚ) / (den : ℚ)
    l0 := ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℚ) / (den : ℚ)
    l1 := ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℚ) / (den : ℚ)
    l2 := ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℚ) / (den : ℚ)
    m0 := ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℚ) / (den : ℚ)
    m1 := ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℚ) / (den : ℚ)
    m2 := ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℚ) / (den : ℚ)
    ordered := false }

/-- Certificate-only `BoundarySpec` at `N = 30` scale `Q0 = 10^9 / 218039432`
induced by boundary slot `j` of a `PhysWordTri` under price vector `pvec` and `den`
(completely independent of `D` and boundary rotation `rot`). -/
def physTriBndSpec (den : Int) (tri : PhysWordTri) (pvec : Array Int) (j : Nat) :
    BoundarySpec :=
  let nextJ := (j + 1) % tri.B
  let ei := (tri.bndEdges.getD j (0, 0, 0)).2.2
  { qNum := 1000000000
    qDen := 218039432
    L := (pvec.getD 0 0 : ℚ) / (den : ℚ)
    pi := (pvec.getD (1 + j) 0 : ℚ) / (den : ℚ)
    pj := (pvec.getD (1 + nextJ) 0 : ℚ) / (den : ℚ)
    lx := (pvec.getD (1 + tri.nVerts + ei) 0 : ℚ) / (den : ℚ)
    le := (pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0 : ℚ) / (den : ℚ)
    p1i := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + j) 0 : ℚ) / (den : ℚ)
    p1j := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + nextJ) 0 : ℚ) / (den : ℚ)
    p2i := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + j) 0 : ℚ) / (den : ℚ)
    p2j := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + nextJ) 0 : ℚ) / (den : ℚ)
    wi := 0
    wj := 0
    enforceLo := true
    cutMult := 0
    lMaxSq := 4 }

theorem physTriBndSpec_atScaleU30 (den : Int) (tri : PhysWordTri) (pvec : Array Int) (j : Nat) :
    AtScaleU30 (physTriBndSpec den tri pvec j) := by
  unfold AtScaleU30 physTriBndSpec
  simpa using Q0_eq_u30_frac.symm

theorem physTriBndSpec_lMaxSq (den : Int) (tri : PhysWordTri) (pvec : Array Int) (j : Nat) :
    (4 : ℝ) ≤ ((physTriBndSpec den tri pvec j).lMaxSq : ℝ) := by
  simp [physTriBndSpec]

private theorem triple_distinct_of_face_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {df : D.Face} {v0 v1 v2 : Fin D.m}
    (hEq : df.val = {v0, v1, v2}) :
    v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 := by
  have ht := positiveTriangle_valid D.normalizedCover df
  have hcard : df.val.card = 3 := by
    rw [← positiveTriangle_vertices df]
    dsimp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hab : (positiveTriangle df).a ≠ (positiveTriangle df).b := ht.1.1
    have hbc : (positiveTriangle df).b ≠ (positiveTriangle df).c := ht.2.1.1
    have hca : (positiveTriangle df).c ≠ (positiveTriangle df).a := ht.2.2.1
    simp [Finset.card_insert_of_notMem, hab, hbc, hca.symm]
  rw [hEq] at hcard
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h
    have : ({v0, v0, v2} : Finset (Fin D.m)).card ≤ 2 := by
      rw [Finset.insert_idem]
      exact (Finset.card_insert_le v0 {v2}).trans (by simp)
    omega
  · intro h; subst h
    have hset : ({v0, v1, v1} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp
    have : ({v0, v1, v1} : Finset (Fin D.m)).card ≤ 2 := by
      rw [hset]
      exact (Finset.card_insert_le v0 {v1}).trans (by simp)
    omega
  · intro h; subst h
    have hset : ({v0, v1, v0} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp; tauto
    have : ({v0, v1, v0} : Finset (Fin D.m)).card ≤ 2 := by
      rw [hset]
      exact (Finset.card_insert_le v0 {v1}).trans (by simp)
    omega

private def localFaceFlux {m : ℕ} (v0 v1 v2 : Fin m) (u12 u20 u01 : ℝ)
    (e : Fin m × Fin m) : ℝ :=
  if e = (v1, v2) then u12
  else if e = (v2, v1) then -u12
  else if e = (v2, v0) then u20
  else if e = (v0, v2) then -u20
  else if e = (v0, v1) then u01
  else if e = (v1, v0) then -u01
  else 0

private theorem localFaceFlux_antisymm {m : ℕ} {v0 v1 v2 : Fin m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (u12 u20 u01 : ℝ) (e : Fin m × Fin m) :
    localFaceFlux v0 v1 v2 u12 u20 u01 e.swap = -localFaceFlux v0 v1 v2 u12 u20 u01 e := by
  rcases e with ⟨x, y⟩
  unfold localFaceFlux
  dsimp only [Prod.swap]
  by_cases h1 : (y, x) = (v1, v2)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [h12, h12.symm]
  · by_cases h2 : (y, x) = (v2, v1)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [h12, h12.symm]
    · by_cases h3 : (y, x) = (v2, v0)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; simp [h01, h02, h12.symm, h02.symm]
      · by_cases h4 : (y, x) = (v0, v2)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; simp [h01, h02, h12.symm, h02.symm]
        · by_cases h5 : (y, x) = (v0, v1)
          · rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩; simp [h01, h12, h01.symm, h02]
          · by_cases h6 : (y, x) = (v1, v0)
            · rcases Prod.mk.inj h6 with ⟨rfl, rfl⟩; simp [h01, h12, h01.symm, h02]
            · have h1' : (x, y) ≠ (v1, v2) := fun h => h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h2' : (x, y) ≠ (v2, v1) := fun h => h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h3' : (x, y) ≠ (v2, v0) := fun h => h4 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h4' : (x, y) ≠ (v0, v2) := fun h => h3 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h5' : (x, y) ≠ (v0, v1) := fun h => h6 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h6' : (x, y) ≠ (v1, v0) := fun h => h5 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']

private theorem physEdgeSqW_eq_of_pair {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeSqW D edgeVerts ei =
      sqDist (scaledCenter D u) (scaledCenter D v) / (4 * upperRadius ^ 2) := by
  unfold physEdgeSqW
  rcases h with h | h <;> rw [h]
  rw [sqDist_swap]

private theorem physEdgeLenW_eq_of_pair {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeLenW D edgeVerts ei =
      length (vsub (scaledCenter D v) (scaledCenter D u)) / (2 * upperRadius) := by
  unfold physEdgeLenW
  rcases h with h | h <;> rw [h]
  rw [length_vsub_swap]

/-- **Exact All-6-Permutations `PhysLeaf` Face-Weight Identity from `PhysLeafTriWitness`**:
without ANY `BoxTree` or manual permutation-alignment hypotheses, identifies
`physTriFaceWeight` directly with `physicalTriangleWeight (physTriFaceSpec ...)`
and transfers ANY `K2FaceCert (physTriFaceSpec ...)` straight onto `df: D.Face`. -/
theorem physTriFaceWeight_le_of_witness
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {cert : PhysLeafCert} (w : PhysLeafTriWitness D cert)
    (pvec : Array Int) (df : D.Face) {boundRaw : Int}
    (hCert :
      let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      K2FaceCert (physTriFaceSpec cert.den tri pvec (tri.faces.getD (w.fMap df).val #[])) boundRaw) :
    let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    physTriFaceWeight D cert.den tri pvec (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
      (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) df ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  intro tri
  set fc := tri.faces.getD (w.fMap df).val #[]
  have hfcMem : fc ∈ tri.faces.toList := by
    have hlt : (w.fMap df).val < tri.faces.size := (w.fMap df).isLt
    have hget : fc = tri.faces[(w.fMap df).val]'hlt := by
      dsimp only [fc]
      simp [Array.getD, hlt]
    rw [hget]
    exact Array.getElem_mem_toList hlt
  have hfcSz : fc.size = 3 :=
    ((checkPhysTriEdgeIncidence_props w.hInc).2.2.2.2.2.1 fc hfcMem).1
  have hfcList : fc.toList = [fc.getD 0 (0, 0, 0), fc.getD 1 (0, 0, 0), fc.getD 2 (0, 0, 0)] := by
    apply List.ext_getElem
    · simp [hfcSz]
    · intro i hi1 hi2
      have hi3 : i < 3 := by simpa [hfcSz] using hi1
      have hget : fc.toList[i]'hi1 = fc.getD i (0, 0, 0) := by
        simp [Array.getD, show i < fc.size by omega]
      rw [hget]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
  rcases h0 : fc.getD 0 (0, 0, 0) with ⟨a, e0, s0⟩
  rcases h1 : fc.getD 1 (0, 0, 0) with ⟨b, e1, s1⟩
  rcases h2 : fc.getD 2 (0, 0, 0) with ⟨c, e2, s2⟩
  have hMatch := w.hFaceMatch df
  dsimp only at hMatch
  change let (a', e0', _) := fc.getD 0 (0, 0, 0)
         let (b', e1', _) := fc.getD 1 (0, 0, 0)
         let (c', e2', _) := fc.getD 2 (0, 0, 0)
         ∃ (ha : a' < tri.nVerts) (hb : b' < tri.nVerts) (hc : c' < tri.nVerts),
           df.val = {w.vMap.symm ⟨a', ha⟩, w.vMap.symm ⟨b', hb⟩, w.vMap.symm ⟨c', hc⟩} ∧
           (w.edgeVerts e0' = (w.vMap.symm ⟨b', hb⟩, w.vMap.symm ⟨c', hc⟩) ∨
            w.edgeVerts e0' = (w.vMap.symm ⟨c', hc⟩, w.vMap.symm ⟨b', hb⟩)) ∧
           (w.edgeVerts e1' = (w.vMap.symm ⟨c', hc⟩, w.vMap.symm ⟨a', ha⟩) ∨
            w.edgeVerts e1' = (w.vMap.symm ⟨a', ha⟩, w.vMap.symm ⟨c', hc⟩)) ∧
           (w.edgeVerts e2' = (w.vMap.symm ⟨a', ha⟩, w.vMap.symm ⟨b', hb⟩) ∨
            w.edgeVerts e2' = (w.vMap.symm ⟨b', hb⟩, w.vMap.symm ⟨a', ha⟩)) at hMatch
  rw [h0, h1, h2] at hMatch
  obtain ⟨ha, hb, hc, hdfVal, he0, he1, he2⟩ := hMatch
  set v0 := w.vMap.symm ⟨a, ha⟩
  set v1 := w.vMap.symm ⟨b, hb⟩
  set v2 := w.vMap.symm ⟨c, hc⟩
  obtain ⟨h01, h12, h02⟩ := triple_distinct_of_face_eq hdfVal
  have hv0Mem : v0 ∈ df.val := by rw [hdfVal]; simp
  have hv1Mem : v1 ∈ df.val := by rw [hdfVal]; simp
  have hv2Mem : v2 ∈ df.val := by rw [hdfVal]; simp
  have hv0Idx : (w.vMap v0).val = a := by simp [v0]
  have hv1Idx : (w.vMap v1).val = b := by simp [v1]
  have hv2Idx : (w.vMap v2).val = c := by simp [v2]
  let t := positiveTriangle df
  let lx0 : ℝ := ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℝ) / (cert.den : ℝ)
  let lx1 : ℝ := ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℝ) / (cert.den : ℝ)
  let lx2 : ℝ := ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℝ) / (cert.den : ℝ)
  let le0 : ℝ := ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℝ) / (cert.den : ℝ)
  let le1 : ℝ := ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℝ) / (cert.den : ℝ)
  let le2 : ℝ := ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℝ) / (cert.den : ℝ)
  let u12x : ℝ := if (v1, v2) ∈ directedEdges t then lx0 else -lx0
  let u20x : ℝ := if (v2, v0) ∈ directedEdges t then lx1 else -lx1
  let u01x : ℝ := if (v0, v1) ∈ directedEdges t then lx2 else -lx2
  let u12e : ℝ := if (v1, v2) ∈ directedEdges t then le0 else -le0
  let u20e : ℝ := if (v2, v0) ∈ directedEdges t then le1 else -le1
  let u01e : ℝ := if (v0, v1) ∈ directedEdges t then le2 else -le2
  let W : GlobalDualWeights D :=
    { L := 0
      p := fun v => (pvec.getD (1 + (w.vMap v).val) 0 : ℝ) / (cert.den : ℝ)
      lx := localFaceFlux v0 v1 v2 u12x u20x u01x
      lx_antisymm := localFaceFlux_antisymm h01 h12 h02 u12x u20x u01x
      le := localFaceFlux v0 v1 v2 u12e u20e u01e
      le_antisymm := localFaceFlux_antisymm h01 h12 h02 u12e u20e u01e
      phi1 := fun _ => 0, phi2 := fun _ => 0, wL := fun _ => 0, wR := fun _ => 0 }
  have hW_lx12 : (if (v1, v2) ∈ directedEdges t then W.lx (v1, v2) else W.lx (v2, v1)) = lx0 := by
    by_cases hd : (v1, v2) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u12x, hd, h12, h12.symm]
  have hW_lx20 : (if (v2, v0) ∈ directedEdges t then W.lx (v2, v0) else W.lx (v0, v2)) = lx1 := by
    by_cases hd : (v2, v0) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u20x, hd, h01, h12.symm, h02, h02.symm]
  have hW_lx01 : (if (v0, v1) ∈ directedEdges t then W.lx (v0, v1) else W.lx (v1, v0)) = lx2 := by
    by_cases hd : (v0, v1) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u01x, hd, h01, h01.symm, h12, h02]
  have hW_le12 : (if (v1, v2) ∈ directedEdges t then W.le (v1, v2) else W.le (v2, v1)) = le0 := by
    by_cases hd : (v1, v2) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u12e, hd, h12, h12.symm]
  have hW_le20 : (if (v2, v0) ∈ directedEdges t then W.le (v2, v0) else W.le (v0, v2)) = le1 := by
    by_cases hd : (v2, v0) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u20e, hd, h01, h12.symm, h02, h02.symm]
  have hW_le01 : (if (v0, v1) ∈ directedEdges t then W.le (v0, v1) else W.le (v1, v0)) = le2 := by
    by_cases hd : (v0, v1) ∈ directedEdges t <;>
      simp [W, localFaceFlux, u01e, hd, h01, h01.symm, h12, h02]
  let sp := physTriFaceSpec cert.den tri pvec fc
  have hspEq : sp =
      { p0 := (pvec.getD (1 + a) 0 : ℚ) / (cert.den : ℚ)
        p1 := (pvec.getD (1 + b) 0 : ℚ) / (cert.den : ℚ)
        p2 := (pvec.getD (1 + c) 0 : ℚ) / (cert.den : ℚ)
        l0 := ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℚ) / (cert.den : ℚ)
        l1 := ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℚ) / (cert.den : ℚ)
        l2 := ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℚ) / (cert.den : ℚ)
        m0 := ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℚ) / (cert.den : ℚ)
        m1 := ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℚ) / (cert.den : ℚ)
        m2 := ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℚ) / (cert.den : ℚ)
        ordered := false } := by
    unfold sp physTriFaceSpec
    rw [h0, h1, h2]
  let A : FaceVertexAlignment D W df sp :=
    { v0 := v0, v1 := v1, v2 := v2, h01 := h01, h12 := h12, h02 := h02
      hv0 := hv0Mem, hv1 := hv1Mem, hv2 := hv2Mem
      hp0 := by rw [hspEq]; simp [W, hv0Idx]
      hp1 := by rw [hspEq]; simp [W, hv1Idx]
      hp2 := by rw [hspEq]; simp [W, hv2Idx]
      hl0 := by rw [hspEq, hW_lx12]; simp [lx0]
      hl1 := by rw [hspEq, hW_lx20]; simp [lx1]
      hl2 := by rw [hspEq, hW_lx01]; simp [lx2]
      hm0 := by rw [hspEq, hW_le12]; simp [le0]
      hm1 := by rw [hspEq, hW_le20]; simp [le1]
      hm2 := by rw [hspEq, hW_le01]; simp [le2] }
  have hEqW :
      physTriFaceWeight D cert.den tri pvec (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
        (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) df =
      dualFaceWeight W df := by
    unfold physTriFaceWeight dualFaceWeight
    dsimp only
    congr 1
    change (fc.toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + tri.nVerts + ei) 0 : Int) : ℝ) / (cert.den : ℝ)) *
          physEdgeSqW D w.edgeVerts ei +
        (((sgn * pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0 : Int) : ℝ) / (cert.den : ℝ)) *
          physEdgeLenW D w.edgeVerts ei).sum =
      ∑ e ∈ directedEdges t,
        (W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
         W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius)))
    rw [hfcList, h0, h1, h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [physEdgeSqW_eq_of_pair D w.edgeVerts he0, physEdgeLenW_eq_of_pair D w.edgeVerts he0,
        physEdgeSqW_eq_of_pair D w.edgeVerts he1, physEdgeLenW_eq_of_pair D w.edgeVerts he1,
        physEdgeSqW_eq_of_pair D w.edgeVerts he2, physEdgeLenW_eq_of_pair D w.edgeVerts he2]
    have ht := positiveTriangle_valid D.normalizedCover df
    have hab : t.a ≠ t.b := ht.1.1
    have hbc : t.b ≠ t.c := ht.2.1.1
    have hca : t.c ≠ t.a := ht.2.2.1
    have hSumDir : ∀ g : Fin D.m × Fin D.m → ℝ,
        (∑ e ∈ directedEdges t, g e) = g (t.a, t.b) + g (t.b, t.c) + g (t.c, t.a) := by
      intro g
      have h1' : (t.a, t.b) ∉ ({(t.b, t.c), (t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hab h.1, fun h => hca h.1.symm⟩
      have h2' : (t.b, t.c) ∉ ({(t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        exact fun h => hbc h.1
      unfold directedEdges
      rw [Finset.sum_insert h1', Finset.sum_insert h2', Finset.sum_singleton]
      ring
    rw [hSumDir]
    have hmem (v : Fin D.m) (hv : v ∈ df.val) : v = t.a ∨ v = t.b ∨ v = t.c := by
      rw [← positiveTriangle_vertices df] at hv
      simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
    have hba_not : (t.b, t.a) ∉ directedEdges t := by
      simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hab h.1.symm, fun h => hca h.2.symm, fun h => hbc h.1⟩
    have hcb_not : (t.c, t.b) ∉ directedEdges t := by
      simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hca h.1, fun h => hbc h.1.symm, fun h => hab h.2.symm⟩
    have hac_not : (t.a, t.c) ∉ directedEdges t := by
      simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hbc h.2.symm, fun h => hab h.1, fun h => hca h.1.symm⟩
    have hab_in : (t.a, t.b) ∈ directedEdges t := by simp [directedEdges]
    have hbc_in : (t.b, t.c) ∈ directedEdges t := by simp [directedEdges]
    have hca_in : (t.c, t.a) ∈ directedEdges t := by simp [directedEdges]
    have hv0' := hmem v0 hv0Mem
    have hv1' := hmem v1 hv1Mem
    have hv2' := hmem v2 hv2Mem
    dsimp only [W, localFaceFlux, u12x, u20x, u01x, u12e, u20e, u01e]
    rcases hv0' with h0eq | h0eq | h0eq <;>
      rcases hv1' with h1eq | h1eq | h1eq <;>
      rcases hv2' with h2eq | h2eq | h2eq
    all_goals simp only [h0eq, h1eq, h2eq] at h01 h12 h02 ⊢
    all_goals try exact absurd rfl h01
    all_goals try exact absurd rfl h12
    all_goals try exact absurd rfl h02
    · simp only [hab_in, hbc_in, hca_in, ↓reduceIte, hab, hbc, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
    · simp only [hba_not, hcb_not, hac_not, ↓reduceIte, hab, hbc, hca, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self, neg_neg]
      rw [sqDist_swap (scaledCenter D t.c) (scaledCenter D t.b),
          sqDist_swap (scaledCenter D t.b) (scaledCenter D t.a),
          sqDist_swap (scaledCenter D t.a) (scaledCenter D t.c),
          length_vsub_swap (scaledCenter D t.c) (scaledCenter D t.b),
          length_vsub_swap (scaledCenter D t.b) (scaledCenter D t.a),
          length_vsub_swap (scaledCenter D t.a) (scaledCenter D t.c)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
    · simp only [hba_not, hcb_not, hac_not, ↓reduceIte, hab, hbc, hca, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self, neg_neg]
      rw [sqDist_swap (scaledCenter D t.a) (scaledCenter D t.c),
          sqDist_swap (scaledCenter D t.c) (scaledCenter D t.b),
          sqDist_swap (scaledCenter D t.b) (scaledCenter D t.a),
          length_vsub_swap (scaledCenter D t.a) (scaledCenter D t.c),
          length_vsub_swap (scaledCenter D t.c) (scaledCenter D t.b),
          length_vsub_swap (scaledCenter D t.b) (scaledCenter D t.a)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
    · simp only [hab_in, hbc_in, hca_in, ↓reduceIte, hbc, hca, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
    · simp only [hab_in, hbc_in, hca_in, ↓reduceIte, hab, hca, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
    · simp only [hba_not, hcb_not, hac_not, ↓reduceIte, hab, hbc, hca, hab.symm, hbc.symm, hca.symm,
        Prod.mk.injEq, and_false, false_and, and_self, neg_neg]
      rw [sqDist_swap (scaledCenter D t.b) (scaledCenter D t.a),
          sqDist_swap (scaledCenter D t.a) (scaledCenter D t.c),
          sqDist_swap (scaledCenter D t.c) (scaledCenter D t.b),
          length_vsub_swap (scaledCenter D t.b) (scaledCenter D t.a),
          length_vsub_swap (scaledCenter D t.a) (scaledCenter D t.c),
          length_vsub_swap (scaledCenter D t.c) (scaledCenter D t.b)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2]; ring
  rw [hEqW]
  exact A.dualFaceWeight_le_of_cert hU hCert

/-- **Exact Shifted-Rotation `PhysLeaf` Boundary-Weight Bound from `PhysLeafTriWitness`**:
transfers ANY `K2BoundaryCert (physTriBndSpec ...)` directly onto boundary slot `j`
at arbitrary cyclic rotation `w.rot`. -/
theorem physTriBndWeightShifted_le_of_witness
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {cert : PhysLeafCert} (w : PhysLeafTriWitness D cert)
    (pvec : Array Int) (j : Fin D.B) {boundRaw : Int}
    (hTriB : (cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).B = D.B)
    (hCert :
      let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      K2BoundaryCert (physTriBndSpec cert.den tri pvec j.val) boundRaw) :
    let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    physTriBndWeightShifted D cert.den tri pvec w.rot
      (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  intro tri
  have hTriB' : tri.B = D.B := hTriB
  have hNextEq : (j.val + 1) % tri.B = (D.boundary.next j).val := by
    rw [hTriB']; rfl
  have hEq := physTriBndWeightShifted_eq_boundaryEdgeWeight D cert.den tri pvec w.rot w.edgeVerts j
    (physTriBndSpec cert.den tri pvec j.val) hTriB' (w.hBndMatch j)
    (by simp [physTriBndSpec])
    (by simp [physTriBndSpec])
    (by simp [physTriBndSpec, hNextEq])
    (by simp [physTriBndSpec])
    (by simp [physTriBndSpec])
    (by simp [physTriBndSpec])
    (by simp [physTriBndSpec, hNextEq])
    (by simp [physTriBndSpec, hTriB'])
    (by
      have h1 : (physTriBndSpec cert.den tri pvec j.val).p2j =
          (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + (D.boundary.next j).val) 0 : ℚ) /
            (cert.den : ℚ) := by
        unfold physTriBndSpec
        dsimp only
        rw [hNextEq, hTriB']
      rw [h1]; simp)
    rfl rfl
  rw [hEq]
  exact hCert.ordinary_boundary_le D hU (physTriBndSpec_lMaxSq cert.den tri pvec j.val)
    (ownerStep D w.rot j)

/-- **Certificate-Only Semantic K2 Validity for `PhysLeafCert`**:
100% independent of `D`, boundary rotation `rot`, `vMap`, `fMap`, `edgeVerts`,
and `BoxTree` representations! Certifies every face and boundary entry of every
decoded word in `cert` via semantic `K2FaceCert` / `K2BoundaryCert`. -/
def PhysLeafK2Valid (cert : PhysLeafCert) : Prop :=
  ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
    ∀ (wi : Nat), wi < cert.words.size →
      let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wi #[]
      (∀ fi < tri.faces.size,
        K2FaceCert (physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[]))
          (cert.faceBounds.getD (tri.faceBoundIdxs.getD fi 0) 0)) ∧
      (∀ j < tri.B,
        K2BoundaryCert (physTriBndSpec cert.den tri pvec j)
          (cert.bndBounds.getD (tri.bndBoundIdxs.getD j 0) 0))

/-- Instantiate `PhysLeafK2Valid` directly from ANY `CertifiedK2Oracle cert.faceBounds cert.bndBounds #[]`
whose specs match `physTriFaceSpec` and `physTriBndSpec`. -/
theorem PhysLeafK2Valid.ofCertifiedK2Oracle {cert : PhysLeafCert}
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (hMatch : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      ∀ (wi : Nat), wi < cert.words.size →
        let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD wi #[]
        (∀ fi < tri.faces.size,
          let fIdx := tri.faceBoundIdxs.getD fi 0
          fIdx < cert.faceBounds.size ∧
          O.faceSpec fIdx = physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[])) ∧
        (∀ j < tri.B,
          let bIdx := tri.bndBoundIdxs.getD j 0
          bIdx < cert.bndBounds.size ∧
          O.bndSpec bIdx = physTriBndSpec cert.den tri pvec j)) :
    PhysLeafK2Valid cert := by
  intro pvecs hpv wi hwi
  obtain ⟨hF, hB⟩ := hMatch pvecs hpv wi hwi
  refine ⟨fun fi hfi => ?_, fun j hj => ?_⟩
  · obtain ⟨hLt, hSp⟩ := hF fi hfi
    rw [← hSp]
    exact O.faceCert _ hLt
  · obtain ⟨hLt, hSp⟩ := hB j hj
    rw [← hSp]
    exact O.bndCert _ hLt

/-- Instantiate `PhysLeafK2Valid` directly from an `OnlineK2Oracle` (evaluating each
face and boundary spec to an upper bound `≤` the stored integer bound). -/
theorem PhysLeafK2Valid.ofOnlineK2Oracle {cert : PhysLeafCert}
    (oracle : OnlineK2Oracle) (tolFace tolBnd : Int)
    (hEval : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      ∀ (wi : Nat), wi < cert.words.size →
        let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD wi #[]
        (∀ fi < tri.faces.size,
          ∃ (v : Int) (fb : Bool),
            oracle.evalFaceUpper (physTriFaceSpec cert.den tri pvec (tri.faces.getD fi #[])) tolFace =
              some (v, fb) ∧
            v ≤ cert.faceBounds.getD (tri.faceBoundIdxs.getD fi 0) 0) ∧
        (∀ j < tri.B,
          ∃ (v : Int) (fb : Bool),
            oracle.evalBndUpper (physTriBndSpec cert.den tri pvec j) tolBnd =
              some (v, fb) ∧
            v ≤ cert.bndBounds.getD (tri.bndBoundIdxs.getD j 0) 0)) :
    PhysLeafK2Valid cert := by
  intro pvecs hpv wi hwi
  obtain ⟨hF, hB⟩ := hEval pvecs hpv wi hwi
  refine ⟨fun fi hfi => ?_, fun j hj => ?_⟩
  · obtain ⟨v, fb, hev, hle⟩ := hF fi hfi
    refine ⟨Or.inl rfl, fun hdom => (oracle.face_sound _ _ _ _ hev hdom).trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le
  · obtain ⟨v, fb, hev, hle⟩ := hB j hj
    have hQ := physTriBndSpec_atScaleU30 cert.den
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) (pvecs.getD wi #[]) j
    refine ⟨hQ, fun hdom => (oracle.bnd_sound _ _ _ _ hQ hev hdom).trans ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le

/-- **General-Rotation Evaluator-Agnostic `PhysLeafCert` Exclusion Directly from Raw `D`**:
eliminates `CoreBlockCover`, `deepMap`, `centralTriFaces`, `hCentralCover`,
`BoxTree`, `rot = 0`, and all per-face/per-edge alignment obligations. -/
theorem physLeaf_cert_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert) (hchk : checkPhysLeaf cert = true)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid (canonicalShellWord D hT ha0)
      (canonicalK1Faces D hT ha0))
    (hK2Valid : PhysLeafK2Valid cert) :
    False := by
  let hCore := canonicalCoreCover D hT ha0
  let ext := extractCentralTriangulation_of_cover D hT hCore
  let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
    ext.val.1 ext.val.2 ext.property.2.2 sid hComplete
  have hchkSave := hchk
  unfold checkPhysLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, _⟩, _⟩, hDec⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  refine phys_leaf_excluded hchkSave
    { faceVal := oracleBoundVal cert.faceBounds
      bndVal := oracleBoundVal cert.bndBounds
      oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
      wordIdx := w.wordIdx
      hWordLt := w.hWordLt
      telescoping := fun pvecs hpv => by
        rw [hpv] at hDec
        simp only [Bool.and_eq_true, beq_iff_eq] at hDec
        have hWordOk := List.all_eq_true.mp hDec.2 w.wordIdx (List.mem_range.mpr w.hWordLt)
        set tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        set pvec := pvecs.getD w.wordIdx #[]
        unfold checkPhysWord at hWordOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hWordOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTriN, hTriB⟩, hTriE⟩, _⟩, _⟩, _⟩, hTriBsz⟩,
          hFaceIdxSz⟩, hBndIdxSz⟩, _⟩, _⟩, ⟨hBal, _⟩⟩ := hWordOk
        have hTriND : tri.nVerts = D.m := hTriN.trans hN
        have hTriBD : tri.B = D.B := hTriB.trans hB
        have hTriBCard : tri.bndEdges.size = D.B := by omega
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei =>
              pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa [hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation_shifted D hT.1 hdenNe w.rot
          hTriND hTriBD hTriBCard w.vMap w.hVBoundShifted w.fMap hBal'
          (checkPhysTriEdgeIncidence_validIdx w.hInc)
          (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts)
        obtain ⟨hFK2, hBK2⟩ := hK2Valid pvecs hpv w.wordIdx w.hWordLt
        have hFaceLe :
            (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f) ≤
            (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
          have h1 :
              (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
                (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
                (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f) ≤
              ∑ f : D.Face, oracleBoundVal cert.faceBounds
                (tri.faceBoundIdxs.getD (w.fMap f).val 0) :=
            Finset.sum_le_sum fun f _ =>
              physTriFaceWeight_le_of_witness D hT.1 w pvec f (hFK2 (w.fMap f).val (w.fMap f).isLt)
          have h2 :
              (∑ f : D.Face, oracleBoundVal cert.faceBounds
                (tri.faceBoundIdxs.getD (w.fMap f).val 0)) =
              (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
            rw [← Equiv.sum_comp w.fMap.symm]
            simp only [Equiv.apply_symm_apply]
            rw [← Equiv.sum_comp (finCongr hFaceIdxSz), Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.faceBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        have hBndLe :
            (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec w.rot
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j) ≤
            (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
          have h1 :
              (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec w.rot
                (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j) ≤
              ∑ j : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD j.val 0) :=
            Finset.sum_le_sum fun j _ =>
              physTriBndWeightShifted_le_of_witness D hT.1 w pvec j hTriBD
                (hBK2 j.val (hTriBD.symm ▸ j.isLt))
          have h2 :
              (∑ j : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD j.val 0)) =
              (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
            have hBndEq : tri.bndBoundIdxs.size = D.B := hBndIdxSz.trans hB
            rw [← Equiv.sum_comp (finCongr hBndEq), Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.bndBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        dsimp only at hCons ⊢
        have hIntSumEq :
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum =
            ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum := by
          rw [hTriN, hTriB]
        rw [hIntSumEq] at hCons
        have hNegEq :
            (((-2 * (pvec.getD 0 0 +
              ((List.range (cert.nTarget - cert.B)).map fun k =>
                pvec.getD (1 + cert.B + k) 0).sum) : Int) : ℝ) / (cert.den : ℝ)) * Real.pi =
            -(2 * Real.pi *
              (((pvec.getD 0 0 +
                ((List.range (cert.nTarget - cert.B)).map fun k =>
                  pvec.getD (1 + cert.B + k) 0).sum : Int) : ℝ) / (cert.den : ℝ))) := by
          push_cast; ring
        linarith }

/-- **`CompactStream.Payload`-Parameterized General-Rotation `PhysLeaf` Exclusion Directly from Raw `D`**:
combines `Bridges.AuxNative.checkPhysLeafBundleFromPayload_sound` with
`physLeaf_cert_excluded_of_cover`. -/
theorem physLeaf_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (payload : Payload)
    (hChk : checkPhysLeafBundleFromPayload payload = true)
    {cert : PhysLeafCert}
    (hDec : decodePhysLeafBundleFromPayload payload = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid (canonicalShellWord D hT ha0)
      (canonicalK1Faces D hT ha0))
    (hK2Valid : PhysLeafK2Valid cert) :
    False := by
  obtain ⟨cert', hDec', hLeaf⟩ := checkPhysLeafBundleFromPayload_sound payload hChk
  rw [hDec] at hDec'
  cases hDec'
  exact physLeaf_cert_excluded_of_cover D hT ha0 hClean cert hLeaf hN hB sid hComplete hK2Valid

/-! ## Section 3: Gauge-Shifted K2 Telescoping & Unified `CyclicDP` (`schema = 301`) Closure -/

private theorem sqDist_pos_of_cross_pos' {p q : ℝ × ℝ}
    (hcr : 0 < DiskCovering.Geometry.Basic.cross p q) :
    0 < sqDist p q := by
  by_contra! h0
  have hzero : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
  have heq : p = q := by
    apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
  have hcr0 : DiskCovering.Geometry.Basic.cross p q = 0 := by
    rw [heq]; dsimp [DiskCovering.Geometry.Basic.cross]; ring
  linarith

private theorem finset_sum_eq_toList_map_sum' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_map_finRange_eq_map' {α β : Type*} {K : ℕ}
    (L : List α) (hLen : L.length = K) (f : α → β) :
    (List.finRange K).map (fun t : Fin K => f (L[t.val]'(by omega))) = L.map f := by
  apply List.ext_getElem (by simp [hLen])
  intro i hi1 hi2
  simp

/-- Transfer `Bridges.CyclicDPOnline.faceKey_unshifted_le` directly onto `dualFaceWeight W f`
under ANY 6-permutation `FaceVertexAlignment` on raw `D`. -/
theorem dualFaceWeight_le_of_shiftedFaceKey
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (f : D.Face)
    {den p0 l0 m0 p1 l1 m1 p2 l2 m2 c raw : Int}
    (hden : 0 < den)
    (hAlign : FaceVertexAlignment D W f (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2))
    (hCert :
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
      K2FaceCert (faceSpecOfKey ⟨den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) raw) :
    dualFaceWeight W f ≤ (raw : ℝ) / (S : ℝ) + ((c : ℝ) / (den : ℝ)) * Real.pi := by
  rw [hAlign.dualFaceWeight_eq hU]
  obtain ⟨hdom, heq⟩ := physicalTriangleWeight_eq_faceObj D hU
    (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2) f
    hAlign.h01 hAlign.h12 hAlign.h02 hAlign.hv0 hAlign.hv1 hAlign.hv2
  rw [heq]
  exact faceKey_unshifted_le hden hCert hdom

/-- Transfer `Bridges.CyclicDPOnline.bndKey_unshifted_le` (ordinary boundary edge, `isCut = false`)
directly onto `dualBoundaryWeight W k` on raw `D`. -/
theorem dualBoundaryWeight_le_of_shiftedBndKey
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (k : Fin D.B)
    {den L pi pj lx le p1i p1j p2i p2j wi wj c raw : Int}
    (hden : 0 < den)
    (hAlign : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
      (mkUnshiftedBndSpec 218039432 1000000000 den L pi pj lx le p1i p1j p2i p2j wi wj false))
    (hCert : K2BoundaryCert
      (bndSpecOfIntKey 218039432 1000000000
        ⟨den, L + c, pi - c, pj - c, lx, le, p1i, p1j, p2i, p2j, wi, wj, false⟩) raw) :
    dualBoundaryWeight W k ≤
      (raw : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi := by
  set sp := mkUnshiftedBndSpec 218039432 1000000000 den L pi pj lx le p1i p1j p2i p2j wi wj false
  have hQ : AtScaleU30 sp := by
    unfold AtScaleU30 sp mkUnshiftedBndSpec
    simpa using Q0_eq_u30_frac.symm
  have hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ) := by
    dsimp only [sp, mkUnshiftedBndSpec]
    have h4 : (mkRat 4 1 : ℚ) = 4 := by rw [Rat.mkRat_eq_div]; norm_num
    rw [h4]; norm_num
  rw [hAlign.dualBoundaryWeight_eq]
  have hdom := (ordinary_boundary_domain D hU hQ hlmax k).1
  have hcr := (lemma_B4_ccw_order D hU).2.1 k
  have hsqPos := sqDist_pos_of_cross_pos' hcr
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le hsqPos
  unfold boundaryEdgeWeight
  rw [heq]
  exact bndKey_unshifted_le hden hCert hdom

/-- Transfer `Bridges.CyclicDPOnline.bndKey_unshifted_le` (`D_cut` single-ear cut chord, `isCut = true`)
directly onto `dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR` from raw `isRawOOOEars D kEar`. -/
theorem dualCutBoundaryWeight_le_of_shiftedBndKey
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    {den L pi pj lx le p1i p1j p2i p2j wi wj c raw : Int}
    (hden : 0 < den)
    (hAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR
      (mkUnshiftedBndSpec 218039432 1000000000 den L pi pj lx le p1i p1j p2i p2j wi wj true))
    (hCert : K2BoundaryCert
      (bndSpecOfIntKey 218039432 1000000000
        ⟨den, L + c, pi - c, pj - c, lx, le, p1i, p1j, p2i, p2j, wi, wj, true⟩) raw) :
    dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
      (raw : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi := by
  set sp := mkUnshiftedBndSpec 218039432 1000000000 den L pi pj lx le p1i p1j p2i p2j wi wj true
  have hQ : AtScaleU30 sp := by
    unfold AtScaleU30 sp mkUnshiftedBndSpec
    simpa using Q0_eq_u30_frac.symm
  have hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ) := by
    dsimp only [sp, mkUnshiftedBndSpec]
    have h4 : (mkRat 4 1 : ℚ) = 4 := by rw [Rat.mkRat_eq_div]; norm_num
    rw [h4]; norm_num
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    rw [ownerStep_two_ownerPrev D kEar]
    exact (ear_face_structure D hEar).2.2
  have hdist : sqDist (scaledCenter D (D.boundary.owner (ownerPrev D kEar)))
      (scaledCenter D (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
  rw [hAlign.dualCutBoundaryWeight_eq]
  have hdom := (cut_chord_boundary_domain D hU hQ rfl (r := 2) (by omega) (by omega)
    (by simp [sp, mkUnshiftedBndSpec]) (ownerPrev D kEar) hdist).1
  have hcr := (chain_polar_span_eq D hU (ownerPrev D kEar) (r := 2) (by omega) (by omega)).1
  have hsqPos := sqDist_pos_of_cross_pos' hcr
  have heq := physicalBoundaryWeight_eq_boundaryObj hQ
    (scaled_owner_length_pos D hU (ownerPrev D kEar))
    (scaled_owner_length_pos D hU (ownerStep D 2 (ownerPrev D kEar)))
    hcr.le hsqPos
  unfold boundaryEdgeWeight
  rw [heq]
  exact bndKey_unshifted_le hden hCert hdom

/-- **Gauge-Shifted Full-Complex Telescoping Inequality**:
handles constant-angle gauge shifts `(faceShift, bndShift)` (as emitted by
`Bridges.CyclicDPOnline.buildItem301RawGraph` where `c = min p0 (min p1 p2)` on faces
and `c = min pi pj` on boundary edges) with any evaluator-agnostic K2 bounds. -/
theorem k301_fullComplex_telescoping_of_gaugeShifted
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat)
    (faceShift : D.Face → ℝ) (bndShift : Fin D.B → ℝ)
    (hFaceLe : ∀ f : D.Face,
      dualFaceWeight W f ≤
        oracleBoundVal cert.faceBounds (faceSlot f) + faceShift f * Real.pi)
    (hBndLe : ∀ k : Fin D.B,
      dualBoundaryWeight W k ≤
        oracleBoundVal cert.bndBounds (bndSlot k) + bndShift k * Real.pi)
    (hFacePerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hPiMatch :
      -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  rw [sum_evalTableTermReal_eq_flattened]
  have htel := global_telescoping_nonneg D hT.1 W hpsi
  have hF : (∑ f : D.Face, dualFaceWeight W f) ≤
      ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum +
        (∑ f : D.Face, faceShift f) * Real.pi := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset D.Face)) fun f _ => hFaceLe f
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ f : D.Face, oracleBoundVal cert.faceBounds (faceSlot f)) =
        (((Finset.univ : Finset D.Face).toList.map faceSlot).map
          (oracleBoundVal cert.faceBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum']; rfl
    rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
    exact h1
  have hB : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
      ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum +
        (∑ k : Fin D.B, bndShift k) * Real.pi := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.B))) fun k _ => hBndLe k
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ k : Fin D.B, oracleBoundVal cert.bndBounds (bndSlot k)) =
        (((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).map
          (oracleBoundVal cert.bndBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum']; rfl
    rw [h2, (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq] at h1
    exact h1
  have hPiLe := mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
  linarith

/-- **Gauge-Shifted Core-Partition Telescoping Inequality**:
automatically discharges `hFacePerm` and `hBndPerm` from `coreStepFaces_partition`,
`coreStepBnd_partition`, and step-local slot permutations. -/
theorem k301_fullComplex_telescoping_of_corePartition
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (hK : shellCount D = cert.K) (hLen : cycleSteps.length = cert.K)
    (shift : Nat) (mirror : Bool)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat)
    (faceShift : D.Face → ℝ) (bndShift : Fin D.B → ℝ)
    (hFaceLe : ∀ f : D.Face,
      dualFaceWeight W f ≤
        oracleBoundVal cert.faceBounds (faceSlot f) + faceShift f * Real.pi)
    (hBndLe : ∀ k : Fin D.B,
      dualBoundaryWeight W k ≤
        oracleBoundVal cert.bndBounds (bndSlot k) + bndShift k * Real.pi)
    (hFaceFixPerm : ((centralFaces D).toList.map faceSlot).Perm
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hBndFixEmpty : (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList = [])
    (hStepPerm : ∀ t : Fin cert.K,
      let hCore := canonicalCoreCover D hT ha0
      let hKPos : 0 < cert.K := hK ▸ shellCount_pos_of_residual D hT
      let ts := (cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩
      ((coreStepFaces D hT hCore hK hKPos shift mirror t).toList.map faceSlot).Perm ts.faceIdxs.toList ∧
      ((coreStepBnd D hT hCore hK hKPos shift mirror t).toList.map bndSlot).Perm ts.bndIdxs.toList)
    (hPiMatch :
      -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  let hCore := canonicalCoreCover D hT ha0
  have hKPos : 0 < cert.K := hK ▸ shellCount_pos_of_residual D hT
  have hFP0 := coreStepFaces_partition D hT hCore hClean hK hKPos shift mirror
  have hBP0 := coreStepBnd_partition D hT hCore hClean hK hKPos shift mirror
  have hFP := finset_toList_map_perm_of_step_partition Finset.univ (centralFaces D)
    (coreStepFaces D hT hCore hK hKPos shift mirror) faceSlot
    (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)
    hFP0.1 hFP0.2.1 hFP0.2.2 hFaceFixPerm (fun t => (hStepPerm t).1)
  have hBP := finset_toList_map_perm_of_step_partition Finset.univ ∅
    (coreStepBnd D hT hCore hK hKPos shift mirror) bndSlot
    (cert.fixedTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList
    (fun t => ((cycleSteps[t.val]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)
    hBP0.1 hBP0.2.1 hBP0.2.2 (by rw [hBndFixEmpty]; simp) (fun t => (hStepPerm t).2)
  rw [list_map_finRange_eq_map' cycleSteps hLen
    (fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).faceIdxs.toList)] at hFP
  rw [list_map_finRange_eq_map' cycleSteps hLen
    (fun tr => (tr.tableTerms.getD j ⟨#[], #[], 0⟩).bndIdxs.toList)] at hBP
  exact k301_fullComplex_telescoping_of_gaugeShifted D hT W hpsi faceSlot bndSlot
    faceShift bndShift hFaceLe hBndLe hFP hBP hPiMatch

/-- **Gauge-Shifted Excised-Ear (`e1 = 1`) Telescoping Inequality**:
handles constant-angle gauge shifts `(faceShift, bndShift, cutShift)` on an actual
raw `OOO` ear `kEar` (`isRawOOOEars D kEar`) with any evaluator-agnostic K2 bounds. -/
theorem k301_excisedEar_telescoping_of_gaugeShifted
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
    (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat) (cutSlot : Nat)
    (faceShift : D.Face → ℝ) (bndShift : Fin D.B → ℝ) (cutShift : ℝ)
    (hFaceLe : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      dualFaceWeight W f ≤
        oracleBoundVal cert.faceBounds (faceSlot f) + faceShift f * Real.pi)
    (hBndLe : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      dualBoundaryWeight W k ≤
        oracleBoundVal cert.bndBounds (bndSlot k) + bndShift k * Real.pi)
    (hCutLe :
      dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
        oracleBoundVal cert.bndBounds cutSlot + cutShift * Real.pi)
    (hFacePerm :
      (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
        (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm :
      (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
        (allTableBndIdxs cert cycleSteps j))
    (hPiMatch :
      -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar), faceShift f) +
        (∑ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar), bndShift k) +
        cutShift ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  rw [sum_evalTableTermReal_eq_flattened]
  have htel := excised_ear_telescoping_nonneg D hT.1 hEar W wCutL wCutR hpsi
  let sExc := (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)
  let bOrd := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)
  have hF : (∑ f ∈ sExc, dualFaceWeight W f) ≤
      ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum +
        (∑ f ∈ sExc, faceShift f) * Real.pi := by
    have h1 := Finset.sum_le_sum fun f hf => hFaceLe f hf
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ f ∈ sExc, oracleBoundVal cert.faceBounds (faceSlot f)) =
        ((sExc.toList.map faceSlot).map (oracleBoundVal cert.faceBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum']; rfl
    rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
    exact h1
  have hB : (∑ k ∈ bOrd, dualBoundaryWeight W k) +
      dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
      ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum +
        ((∑ k ∈ bOrd, bndShift k) + cutShift) * Real.pi := by
    have h1 := Finset.sum_le_sum fun k hk => hBndLe k hk
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ k ∈ bOrd, oracleBoundVal cert.bndBounds (bndSlot k)) =
        ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum']; rfl
    have h3 : oracleBoundVal cert.bndBounds cutSlot +
        ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum =
        ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
      have hp := (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq
      simpa [List.map_cons, List.sum_cons] using hp
    linarith
  have hPiLe := mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
  linarith

/-- Semantic per-table telescoping lower bound (`0 ≤ evalTableTermReal ...`) for
any `FixedSkeletonDPCert` cycle trace, accepting `PhysicalTableTelescoping`,
unshifted `CertifiedK2Oracle` telescoping, OR gauge-shifted online-K2 telescoping. -/
def CyclicDPTableTelescoping
    (cert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge) (j : Nat) : Prop :=
  0 ≤ evalTableTermReal cert.den
      (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
      (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
    (cycleSteps.map fun tr =>
      evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum

theorem CyclicDPTableTelescoping.ofPhysical
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (h : PhysicalTableTelescoping D cert cycleSteps j) :
    CyclicDPTableTelescoping cert cycleSteps j :=
  h.telescoping_nonneg hT.1

theorem CyclicDPTableTelescoping.ofCertifiedK2Full
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f : D.Face, faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f : D.Face, FaceVertexAlignment D W f (O.faceSpec (faceSlot f)))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k : Fin D.B, bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k : Fin D.B, (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k : Fin D.B,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k)))
    (hFacePerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    CyclicDPTableTelescoping cert cycleSteps j :=
  k301_fullComplex_telescoping_of_certifiedK2 D hT W hpsi O faceSlot hFaceLt hFaceAlign
    bndSlot hBndLt hBndLmax hBndAlign hFacePerm hBndPerm hPiMatch

theorem CyclicDPTableTelescoping.ofCertifiedK2ExcisedEar
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      FaceVertexAlignment D W f (O.faceSpec (faceSlot f)))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k)))
    (cutSlot : Nat)
    (hCutLt : cutSlot < cert.bndBounds.size)
    (hCutEnf : (O.bndSpec cutSlot).enforceLo = false)
    (hCutCm : 2 ≤ (O.bndSpec cutSlot).cutMult)
    (hCutLmax : (4 : ℝ) ≤ ((O.bndSpec cutSlot).lMaxSq : ℝ))
    (hCutAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR (O.bndSpec cutSlot))
    (hFacePerm :
      (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
        (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm :
      (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
        (allTableBndIdxs cert cycleSteps j))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    CyclicDPTableTelescoping cert cycleSteps j :=
  k301_excisedEar_telescoping_of_certifiedK2 D hT kEar hEar W wCutL wCutR hpsi O
    faceSlot hFaceLt hFaceAlign bndSlot hBndLt hBndLmax hBndAlign
    cutSlot hCutLt hCutEnf hCutCm hCutLmax hCutAlign hFacePerm hBndPerm hPiMatch

/-- Helper closing any `K301CycleWitness` via `fixed_skeleton_excluded_of_certifiedK2`. -/
theorem fixed_skeleton_excluded_of_cycleWitness
    {D : RadialStrictVoronoiCover 30 radius} {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (w : K301CycleWitness D cert)
    (hTel : ∀ j < cert.kTables, CyclicDPTableTelescoping cert w.cycleSteps j) :
    False :=
  fixed_skeleton_excluded_of_certifiedK2 hchk w.s0Local w.g0 w.e1Prox0
    w.hStartMem w.hProxMem w.cycleSteps w.hKPos w.hLen w.hStepMem
    w.states w.hStatesLen w.hInit w.hAdvance w.hAccept hTel

/-- **Unified `CyclicDP` (`schema = 301`) Cell Realization Mode on Raw `D`**:
covers all three `k301` regimes cleanly under arbitrary `(shift, mirror)` symmetries:
1. `.cleanOrd`: ordinary clean-boundary (`e1Flag = 0`, `oooBoundaryEdges D = ∅`)
2. `.singleCap`: single-`C6` cap (`c2Flag ≠ 0`, `e1Flag = 0`)
3. `.excisedEar`: excised single-ear (`e1Flag ≠ 0`, `psiMode ∈ {0, 3}`)
Notice that every branch receives the verified `K301ItemValid` (including its
online `CertifiedK2Oracle`) and requires only the single-table (`j = 0`) semantic
telescoping proof `CyclicDPTableTelescoping` (discharged via `PhysicalTableTelescoping`,
`CertifiedK2Oracle`, OR gauge-shifted online-K2 telescoping). -/
inductive CyclicDPCellMode
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (cert : K301FullCert) (skIdx : Nat) : Prop where
  | cleanOrd
      (hE1Zero : cert.e1Flag = 0)
      (hClean : oooBoundaryEdges D = ∅)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (shift : Nat) (mirror : Bool)
      (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
        (canonicalDihedralWord D hT ha0 hK shift mirror) none)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
        (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
        it.skIdx = skIdx →
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 (hK.trans hv.hK.symm) shift mirror) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0)
  | singleCap
      (hC2Ne : cert.c2Flag ≠ 0)
      (shift : Nat) (mirror : Bool)
      (fullWord : List Nat)
      (hFullLen : fullWord.length = (cert.skels.getD skIdx default).K + 2)
      (hFullSumPos : 0 < fullWord.sum)
      (capIdx : Nat) (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
      (hTipA : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 1) 0 ∧
        fullWord.getD (capIdx + 1) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
      (hTipB : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 2) 0 ∧
        fullWord.getD (capIdx + 2) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
      (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
        ((List.range (cert.skels.getD skIdx default).K).map fun t =>
          fullWord.getD (if t ≤ capIdx then t else t + 2) 0)
        (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)))
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
        K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
        it.skIdx = skIdx →
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
            ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
            (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) 0)
  | excisedEar
      (hE1Ne : cert.e1Flag ≠ 0)
      (shift : Nat) (mirror : Bool)
      (word : List Nat) (hWordLen : word.length = (cert.skels.getD skIdx default).K)
      (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hWordSum : word.sum = B0)
      (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default)) word none)
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
        K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
        it.skIdx = skIdx →
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (k301LocalAt word)
            (buildE1StepTrace true dat.rawCert.filter.psiMode B0 cutPos
              ((List.range dat.rawCert.K).map fun t =>
                stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0))) none) 0)

/-- **Master End-to-End `CyclicDP` (`k301`) `CompactStream.Payload` Exclusion Directly from Raw `D`**:
combines `OuterShellDecomposition.coreBlockCover_of_cover`,
`Bridges.CyclicDPOnline.checkK301FullFromPayload_sound`, `CyclicDP.AutomatonSpec` cycle-witness
builders, and `Oracles.OracleAdapter.fixed_skeleton_excluded_of_certifiedK2` so ANY `k301`
cell (`e1 = 0/1`, `c2 = 0/1`, any `(shift, mirror)`) closes directly from raw `D`
and a verified `CompactStream.Payload`. -/
theorem cyclicDP_cell_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (oracle : OnlineK2Oracle) (payload : Payload)
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (mode : CyclicDPCellMode D hT ha0 cert skIdx) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ := checkK301FullFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, dat, hiSk, _, hv⟩ := hValid.validForSkel hSkLt
  have hchk : checkFixedSkeletonDP dat.rawCert = true := hv.hCheckRaw hWfSk
  have hSchema : checkDPSchemaMode dat.rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ dat.rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : dat.rawCert.filter.K = dat.rawCert.K := hSchema.1.1.1.1.1.1.2
  have hKT1 : dat.rawCert.kTables = 1 := hv.hKTables
  cases mode with
  | cleanOrd hE1Zero hClean hK shift mirror hFilt hTel =>
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hE1False : dat.rawCert.filter.e1Flag = false := by
        rw [hv.hFilterE1, hE1Zero]; rfl
      have hFiltRaw : WordMatchesDPFilter dat.rawCert.filter
          (canonicalDihedralWord D hT ha0 hKRaw shift mirror) none := by
        rw [hv.hFilterEq, canonicalDihedralWord_cast D hT ha0 hKRaw hK shift mirror]
        exact hFilt
      let w := k301_cycle_witness_of_coreBlockCover D hT (canonicalCoreCover D hT ha0) hClean
        dat.rawCert hFilterK hKRaw hK3 hE1False shift mirror k301LocalCode
        (selectRawTermSpec dat.rawCert) (hv.hCoreComplete hE1Zero hWfSk) hFiltRaw
      refine fixed_skeleton_excluded_of_cycleWitness hchk w fun j hj => ?_
      have hj0 : j = 0 := by omega
      subst hj0
      exact hTel (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat hv hiSk
  | singleCap hC2Ne shift mirror fullWord hFullLen hFullSumPos capIdx hCapLt hTipA hTipB hFilt hTel =>
      have hE1Zero : cert.e1Flag = 0 := (hValid.hC2Compat hC2Ne).2.1
      have hE1False : dat.rawCert.filter.e1Flag = false := by
        rw [hv.hFilterE1, hE1Zero]; rfl
      have hC2True : dat.rawCert.filter.c2Flag = true := by
        rw [hv.hFilterC2]; exact bne_iff_ne.mpr hC2Ne
      let w := k301_cycle_witness_of_coreBlockCover_c2 D dat.rawCert hFilterK hK3
        hE1False hC2True shift mirror fullWord (by rw [hv.hK]; exact hFullLen) hFullSumPos
        capIdx (by rw [hv.hK]; exact hCapLt)
        (by rw [hv.hFilterEq]; exact hTipA)
        (by rw [hv.hFilterEq]; exact hTipB)
        k301LocalCode (selectRawTermSpec dat.rawCert) (hv.hCoreComplete hE1Zero hWfSk)
        (by rw [hv.hFilterEq, hv.hK]; exact hFilt)
      refine fixed_skeleton_excluded_of_cycleWitness hchk w fun j hj => ?_
      have hj0 : j = 0 := by omega
      subst hj0
      exact hTel (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat hv hiSk
  | excisedEar hE1Ne shift mirror word hWordLen B0 cutPos hB3 hCut hWordSum hFilt hTel =>
      have hE1True : dat.rawCert.filter.e1Flag = true := by
        rw [hv.hFilterE1]; exact bne_iff_ne.mpr hE1Ne
      have hWordLenRaw : word.length = dat.rawCert.K := hWordLen.trans hv.hK.symm
      let stepEdgeCounts := (List.range dat.rawCert.K).map fun t =>
        stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0)
      have hSecLen : stepEdgeCounts.length = dat.rawCert.K := by simp [stepEdgeCounts]
      have hSecSum : stepEdgeCounts.sum = B0 := by
        dsimp only [stepEdgeCounts]
        rw [← hWordLenRaw]
        exact (stepBndEdgeCounts_sum_eq_word_sum word (by omega)).trans hWordSum
      have hStepCnt : ∀ t < dat.rawCert.K, stepEdgeCounts.getD t 0 =
          stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0) := by
        intro t ht
        simp [stepEdgeCounts, List.getD, ht]
      let w := k301_cycle_witness_of_online_complete_e1 D dat.rawCert hFilterK hK3
        hE1True shift mirror word hWordLenRaw (by omega) B0 cutPos hB3 hCut stepEdgeCounts
        hSecLen hSecSum hStepCnt k301LocalCode (selectRawTermSpec dat.rawCert)
        (hv.hOnlineComplete hWfSk) (by rw [hv.hFilterEq]; exact hFilt)
      refine fixed_skeleton_excluded_of_cycleWitness hchk w fun j hj => ?_
      have hj0 : j = 0 := by omega
      subst hj0
      exact hTel (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat hv hiSk

/-- Convenience specialization of `cyclicDP_cell_payload_excluded_of_cover` for
clean-boundary (`e1Flag = 0`, `oooBoundaryEdges D = ∅`) cells using the canonical
`coreStepFaces`/`coreStepBnd` partition and gauge-shifted online K2 bounds. -/
theorem cyclicDP_clean_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (oracle : OnlineK2Oracle) (payload : Payload)
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
      (canonicalDihedralWord D hT ha0 hK shift mirror) none)
    (hGauge : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hKPos : 0 < dat.rawCert.K := hKRaw ▸ shellCount_pos_of_residual D hT
      let word := canonicalDihedralWord D hT ha0 hKRaw shift mirror
      let cycleSteps := buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
        (fun t => k301LocalAt word t)
        (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none
      ∃ (W : GlobalDualWeights D) (faceSlot : D.Face → Nat) (bndSlot : Fin D.B → Nat)
        (faceShift : D.Face → ℝ) (bndShift : Fin D.B → ℝ),
        (∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0) ∧
        (∀ f : D.Face,
          dualFaceWeight W f ≤
            oracleBoundVal dat.rawCert.faceBounds (faceSlot f) + faceShift f * Real.pi) ∧
        (∀ k : Fin D.B,
          dualBoundaryWeight W k ≤
            oracleBoundVal dat.rawCert.bndBounds (bndSlot k) + bndShift k * Real.pi) ∧
        ((centralFaces D).toList.map faceSlot).Perm
          (dat.rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList ∧
        (dat.rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList = [] ∧
        (∀ t : Fin dat.rawCert.K,
          let ts := (cycleSteps[t.val]'(by
            rw [buildK301CycleSteps_length]; exact t.isLt)).tableTerms.getD 0 ⟨#[], #[], 0⟩
          ((coreStepFaces D hT (canonicalCoreCover D hT ha0) hKRaw hKPos shift mirror t).toList.map
            faceSlot).Perm ts.faceIdxs.toList ∧
          ((coreStepBnd D hT (canonicalCoreCover D hT ha0) hKRaw hKPos shift mirror t).toList.map
            bndSlot).Perm ts.bndIdxs.toList) ∧
        (-(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
            (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) ≤
          (allTablePiAngleNum dat.rawCert cycleSteps 0 : ℝ) / (dat.rawCert.den : ℝ))) :
    False :=
  cyclicDP_cell_payload_excluded_of_cover D hT ha0 oracle payload hPayload hDec hCert hSkLt hWfSk
    (.cleanOrd hE1Zero hClean hK shift mirror hFilt fun mt it dat hv hiSk => by
      obtain ⟨W, faceSlot, bndSlot, faceShift, bndShift,
        hpsi, hFLe, hBLe, hFFix, hBFix, hStep, hPi⟩ := hGauge mt it dat hv hiSk
      exact k301_fullComplex_telescoping_of_corePartition D hT ha0 hClean
        (hK.trans hv.hK.symm) (buildK301CycleSteps_length _ _ _ _ _ _) shift mirror
        W hpsi faceSlot bndSlot faceShift bndShift hFLe hBLe hFFix hBFix hStep hPi)

/-- `B = 15` specialization of `cyclicDP_clean_payload_excluded_of_cover` that
discharges `oooBoundaryEdges D = ∅` automatically via `b15_oooBoundaryEdges_empty`. -/
theorem cyclicDP_clean_payload_excluded_of_cover_b15
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB15 : D.B = 15)
    (oracle : OnlineK2Oracle) (payload : Payload)
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
      (canonicalDihedralWord D hT ha0 hK shift mirror) none)
    (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      CyclicDPTableTelescoping dat.rawCert
        (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
          (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 (hK.trans hv.hK.symm) shift mirror) t)
          (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0) :
    False :=
  cyclicDP_cell_payload_excluded_of_cover D hT ha0 oracle payload hPayload hDec hCert hSkLt hWfSk
    (.cleanOrd hE1Zero (b15_oooBoundaryEdges_empty D hT hB15) hK shift mirror hFilt hTel)

/-! ## Section 4: Unified `K5` (`Hermitian` / `Schur-RLT`) & `Cand` Payload Leaf Dischargers -/

private def physicalK1Match_cast
    {D : RadialStrictVoronoiCover 30 radius}
    {n1 n2 B1 B2 : Nat} {f1 f2 : Array TriFace}
    (hn : n1 = n2) (hB : B1 = B2) (hf : f1 = f2)
    (m : PhysicalK1TriangulationMatch D n1 B1 f1) :
    PhysicalK1TriangulationMatch D n2 B2 f2 := by
  subst hn; subst hB; subst hf; exact m

/-- **Payload-Parameterized K5 Leaf Discharge Directly from Raw `(D, hT, ha0, hClean)`**:
discharges any `K5` leaf using an abstract verified `CompactStream.Payload`
(Hermitian / OHP by exact `k1Faces` equality or dihedral `checkK1FaceIso`, or
Schur-RLT by dihedral `checkK1FaceIso`) against `canonicalK1Faces D hT ha0`. -/
inductive K5PayloadLeafDischarge
    (ops : IvOps)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) : Prop where
  | ofHermitianK1Payload
      (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
      (hDec : decodeHermitianPayload payload = some certs)
      (hChk : checkHermitianPayload ops payload = some cnt)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : D.rho ≤ (cert.U : ℝ))
      (hFaces : cert.k1Faces = canonicalK1Faces D hT ha0)
  | ofHermitianIsoPayload
      (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
      (hDec : decodeHermitianPayload payload = some certs)
      (hChk : checkHermitianPayload ops payload = some cnt)
      (cert : HermitianCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : D.rho ≤ (cert.U : ℝ))
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B
        (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true)
  | ofSchurK1Payload
      (payload : Payload) (certs : Array SchurRLTCert) (cnt : Nat)
      (hDec : decodeSchurPayload payload = some certs)
      (hChk : checkSchurPayload ops payload = some cnt)
      (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
      (hN : cert.n = D.m) (hB : cert.B = D.B)
      (hU : D.rho ≤ (cert.U : ℝ))
      (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
      (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B
        (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true)

theorem K5PayloadLeafDischarge.ofHermitianK1Payload_of_upperRadius
    {ops : IvOps} {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
    (hDec : decodeHermitianPayload payload = some certs)
    (hChk : checkHermitianPayload ops payload = some cnt)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (hFaces : cert.k1Faces = canonicalK1Faces D hT ha0) :
    K5PayloadLeafDischarge ops D hT ha0 hClean :=
  .ofHermitianK1Payload payload certs cnt hDec hChk cert hMem hN hB
    ((rho_lt_upperRadius D).le.trans hU) hFaces

theorem K5PayloadLeafDischarge.ofHermitianIsoPayload_of_upperRadius
    {ops : IvOps} {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
    (hDec : decodeHermitianPayload payload = some certs)
    (hChk : checkHermitianPayload ops payload = some cnt)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B
      (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true) :
    K5PayloadLeafDischarge ops D hT ha0 hClean :=
  .ofHermitianIsoPayload payload certs cnt hDec hChk cert hMem hN hB
    ((rho_lt_upperRadius D).le.trans hU) isoShift isoMirror isoMap isoInv hIso

theorem K5PayloadLeafDischarge.ofSchurK1Payload_of_upperRadius
    {ops : IvOps} {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    (payload : Payload) (certs : Array SchurRLTCert) (cnt : Nat)
    (hDec : decodeSchurPayload payload = some certs)
    (hChk : checkSchurPayload ops payload = some cnt)
    (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B
      (canonicalK1Faces D hT ha0) cert.faces isoShift isoMirror isoMap isoInv = true) :
    K5PayloadLeafDischarge ops D hT ha0 hClean :=
  .ofSchurK1Payload payload certs cnt hDec hChk cert hMem hN hB
    ((rho_lt_upperRadius D).le.trans hU) isoShift isoMirror isoMap isoInv hIso

theorem K5PayloadLeafDischarge.excluded
    {ops : IvOps} (hops : ops.Sound)
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {hClean : oooBoundaryEdges D = ∅}
    (h : K5PayloadLeafDischarge ops D hT ha0 hClean) : False := by
  let m0 := canonicalK1Match D hT ha0 hClean
  cases h with
  | ofHermitianK1Payload payload certs cnt hDec hChk cert hMem hN hB hU hFaces =>
      have mCast : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces :=
        physicalK1Match_cast hN.symm hB.symm hFaces.symm m0
      exact hermitian_payload_excluded ops hops payload certs cnt hDec hChk D
        ⟨cert, hMem, hU, ⟨mCast⟩⟩
  | ofHermitianIsoPayload payload certs cnt hDec hChk cert hMem hN hB hU
      isoShift isoMirror isoMap isoInv hIso =>
      have mCast : PhysicalK1TriangulationMatch D cert.n cert.B (canonicalK1Faces D hT ha0) :=
        physicalK1Match_cast hN.symm hB.symm rfl m0
      exact hermitian_payload_direct_excluded ops hops payload certs cnt hDec hChk D
        ⟨cert, hMem, hU, ⟨mCast.transportViaK1Iso hIso⟩⟩
  | ofSchurK1Payload payload certs cnt hDec hChk cert hMem hN hB hU
      isoShift isoMirror isoMap isoInv hIso =>
      have mCast : PhysicalK1TriangulationMatch D cert.n cert.B (canonicalK1Faces D hT ha0) :=
        physicalK1Match_cast hN.symm hB.symm rfl m0
      exact schur_payload_k1_excluded ops hops payload certs cnt hDec hChk D
        ⟨cert, hMem, hU, canonicalK1Faces D hT ha0, isoShift, isoMirror, isoMap, isoInv,
          hIso, ⟨mCast⟩⟩

/-- **Clean-Boundary `CAND`-Leaf Discharge Directly from Raw `(D, hT, ha0, hClean)`**:
verifies that every edge of `canonicalK1Faces D hT ha0` embeds into one of the
21 candidate leaves (`Frontend.CandidateExit`) via `checkFacesEdgesInCandidateLeafIso`. -/
def CandLeafPayloadDischarge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) : Prop :=
  D.m = 30 ∧ D.B = 16 ∧
    ∃ (k : Fin 21) (candShift : Nat) (isoMap isoInv : Array Nat),
      checkFacesEdgesInCandidateLeafIso k (canonicalK1Faces D hT ha0) candShift isoMap isoInv = true

theorem CandLeafPayloadDischarge.excluded
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hClean : oooBoundaryEdges D = ∅)
    (h : CandLeafPayloadDischarge D hT ha0) : False := by
  obtain ⟨hm, hB, k, candShift, isoMap, isoInv, hIso⟩ := h
  exact candLeaf_forward_excluded_of_clean_cover D hT ha0 hClean hm hB k candShift isoMap isoInv hIso

theorem CandLeafPayloadDischarge.ofWordSetComplete
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {ws : List (List Nat)}
    (hm : D.m = 30) (hB : D.B = 16)
    (hMem : canonicalShellWord D hT ha0 ∈ ws)
    (hComp : CandWordSetComplete D.B (shellCount D) (canonicalCentralTriFaces D hT ha0) ws) :
    CandLeafPayloadDischarge D hT ha0 :=
  ⟨hm, hB, hComp _ hMem⟩

/-! ## Section 5: Unified `PartitionTree` (`k = 3` / `k = 31`) Payload End-to-End Closure -/

/-- **Unified `CompactStream.Payload`-Parameterized Active-Leaf Discharge**:
closes an active leaf `ob` (`ob.kind = .active lid`) reached by routing raw `D`
at arbitrary `(shift, mirror)` via ANY of the three active backends:
1. `.ofK301Payload`: verified online-K2 `k301` `CompactStream.Payload`,
2. `.ofFixedSkeletonDPCert`: general multi-table (`kTables ≥ 1`) `FixedSkeletonDPCert`
   with `K301TransitionComplete` and `DPFilterCompatibleWithObligation`,
3. `.ofPhysLeafPayload`: verified `PhysLeaf` `CompactStream.Payload` (general rotation,
   evaluator-agnostic `PhysLeafK2Valid`, zero `BoxTree` requirement). -/
inductive PartitionTreeActivePayloadDischarge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool) : Prop where
  | ofK301Payload
      (oracle : OnlineK2Oracle) (payload : Payload)
      (hPayload : checkK301FullFromPayload oracle payload = true)
      (data : Array Int) (hDec : payload.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hE1Zero : cert.e1Flag = 0)
      (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
      (hSkK : (cert.skels.getD skIdx default).K = dom.K)
      (hCompat : DPFilterCompatibleWithObligation dom sk ob
        (mkItem301Filter cert (cert.skels.getD skIdx default)))
      (hTel : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
        (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
        it.skIdx = skIdx →
        CyclicDPTableTelescoping dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt
              (canonicalDihedralWord D hT ha0 ((hK.trans hSkK.symm).trans hv.hK.symm) shift mirror) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) 0)
  | ofFixedSkeletonDPCert
      (cert : FixedSkeletonDPCert)
      (hchk : checkFixedSkeletonDP cert = true)
      (hCertK : cert.K = dom.K)
      (hE1False : cert.filter.e1Flag = false)
      (localCode : K301LocalState → Nat)
      (termSpec : Nat → K301LocalState → K301LocalState →
        Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
      (hComplete : K301TransitionComplete cert localCode termSpec)
      (hCompat : DPFilterCompatibleWithObligation dom sk ob cert.filter)
      (hTel : ∀ j < cert.kTables,
        CyclicDPTableTelescoping cert
          (buildK301CycleSteps cert localCode termSpec
            (fun t => k301LocalAt
              (canonicalDihedralWord D hT ha0 (hK.trans hCertK.symm) shift mirror) t)
            (buildE1StepTrace false cert.filter.psiMode 0 0 []) none) j)
  | ofPhysLeafPayload
      (payload : Payload)
      (hChk : checkPhysLeafBundleFromPayload payload = true)
      (cert : PhysLeafCert)
      (hDec : decodePhysLeafBundleFromPayload payload = some cert)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (hComplete : PhysLeafWordComplete cert sk.sid
        (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0))
      (hK2Valid : PhysLeafK2Valid cert)

/-- **Master End-to-End `PartitionTree` (`k = 3` / `k = 31`) `CompactStream.Payload` Exclusion
Directly from Raw `D`**:
combines `OuterShellDecomposition.{coreBlockCover_of_cover, extractCentralTriangulation_of_cover}`,
`Bridges.AuxNative.{checkPartitionTreeBundleFromPayload_sound, checkPhysLeafBundleFromPayload_sound}`,
`Bridges.CyclicDPOnline.checkK301FullFromPayload_sound`,
`Bridges.GlobalOracleNative.{hermitian_payload_excluded, hermitian_payload_direct_excluded, schur_payload_k1_excluded}`,
`CyclicDP.AutomatonSpec.routePartitionTree_of_coreBlockCover`, and `Frontend.CandidateExit` so ANY
`PartitionTree` cell — at arbitrary `(shift, mirror)` and terminating in `EMPTY`,
`ACTIVE` (`k301` payload / multi-table DP / `PhysLeaf` payload), `CAND`, or `K5`
(`Hermitian` / `Schur-RLT` payloads) — closes directly from raw `D`. -/
theorem partitionTree_cell_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (ops : IvOps) (hops : ops.Sound)
    (ptPayload : Payload)
    (hPtChk : checkPartitionTreeBundleFromPayload ptPayload = true)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hSkUniq : ∀ sk1 ∈ b.skels.toList, ∀ sk2 ∈ b.skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (hN : D.m = b.dom.nTarget) (hB : D.B = b.dom.B)
    (hK : shellCount D = b.dom.K) (hD : deepCount D = b.dom.d)
    (hGMax : maxFanDegree D ≤ b.dom.gMax)
    (hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ b.skels.toList) (hSidInDom : sk.sid ∈ b.dom.sids)
    (hHShell : sk.hShell = canonicalDihedralHShell D hT ha0 hK shift mirror)
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < b.dom.K ∧ sk.hShell.getD fm 0 = 2)
    (hActive : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom sk sk.sid
          (canonicalDihedralWord D hT ha0 hK shift mirror) ob = true →
        PartitionTreeActivePayloadDischarge D hT ha0 hClean b.dom sk ob hK shift mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        CandLeafPayloadDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        K5PayloadLeafDischarge ops D hT ha0 hClean) :
    False := by
  obtain ⟨b', obs, hPtDec', hVal, hEmptyOk⟩ :=
    checkPartitionTreeBundleFromPayload_sound ptPayload hPtChk
  rw [hPtDec] at hPtDec'
  cases hPtDec'
  have hKPos : 0 < b.dom.K := hK ▸ shellCount_pos_of_residual D hT
  match routePartitionTree_of_coreBlockCover hVal hEmptyOk hSkUniq D hT
      (canonicalCoreCover D hT ha0) hClean hN hB hK hD hGMax hRegime
      shift mirror sk hskMem hSidInDom hKPos hHShell hEarSpec with
  | .active lid ob hlid hobMem hkind hwin =>
      cases hActive obs hVal lid ob hlid hobMem hkind hwin with
      | ofK301Payload oracle payload hPayload data hDec cert hCert skIdx hSkLt
          hE1Zero hWfSk hSkK hCompat hTel =>
          have hFiltDom := wordMatchesDPFilter_of_wordInObligation hKPos hwin hCompat
          have hFiltSk : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
              (canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) shift mirror) none := by
            rw [canonicalDihedralWord_cast D hT ha0 (hK.trans hSkK.symm) hK shift mirror]
            exact hFiltDom
          exact cyclicDP_cell_payload_excluded_of_cover D hT ha0 oracle payload hPayload
            hDec hCert hSkLt hWfSk
            (.cleanOrd hE1Zero hClean (hK.trans hSkK.symm) shift mirror hFiltSk hTel)
      | ofFixedSkeletonDPCert cert hchk hCertK hE1False localCode termSpec hComplete hCompat hTel =>
          have hSchema : checkDPSchemaMode cert = true :=
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
          unfold checkDPSchemaMode at hSchema
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
          have hK3 : 3 ≤ cert.K := hSchema.1.1.1.1.1.1.1.2
          have hFilterK : cert.filter.K = cert.K := hSchema.1.1.1.1.1.1.2
          have hFiltDom := wordMatchesDPFilter_of_wordInObligation hKPos hwin hCompat
          have hFiltCert : WordMatchesDPFilter cert.filter
              (canonicalDihedralWord D hT ha0 (hK.trans hCertK.symm) shift mirror) none := by
            rw [canonicalDihedralWord_cast D hT ha0 (hK.trans hCertK.symm) hK shift mirror]
            exact hFiltDom
          let w := k301_cycle_witness_of_coreBlockCover D hT (canonicalCoreCover D hT ha0) hClean
            cert hFilterK (hK.trans hCertK.symm) hK3 hE1False shift mirror localCode termSpec
            hComplete hFiltCert
          exact fixed_skeleton_excluded_of_cycleWitness hchk w hTel
      | ofPhysLeafPayload payload hChk cert hDec hCN hCB hComplete hK2Valid =>
          exact physLeaf_payload_excluded_of_cover D hT ha0 hClean payload hChk hDec
            hCN hCB sk.sid hComplete hK2Valid
  | .cand ob ws hobMem hkind _ hws =>
      exact (hCand obs hVal ob ws hobMem hkind hws.1 hws.2).excluded hClean
  | .k5 ob ws hobMem hkind _ hws =>
      exact (hK5 obs hVal ob ws hobMem hkind hws.1 hws.2).excluded hops

/-- Convenience specialization of `partitionTree_cell_payload_excluded_of_cover`
discharging BOTH `hSkUniq` and `hEarSpec` via the single computable guard
`checkBundleSkelsMeta b = true`. -/
theorem partitionTree_cell_payload_excluded_of_cover_checkedMeta
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (ops : IvOps) (hops : ops.Sound)
    (ptPayload : Payload)
    (hPtChk : checkPartitionTreeBundleFromPayload ptPayload = true)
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
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ b.skels.toList) (hSidInDom : sk.sid ∈ b.dom.sids)
    (hHShell : sk.hShell = canonicalDihedralHShell D hT ha0 hK shift mirror)
    (hActive : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom sk sk.sid
          (canonicalDihedralWord D hT ha0 hK shift mirror) ob = true →
        PartitionTreeActivePayloadDischarge D hT ha0 hClean b.dom sk ob hK shift mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        CandLeafPayloadDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        K5PayloadLeafDischarge ops D hT ha0 hClean) :
    False := by
  obtain ⟨hSkUniq, hEarAll⟩ := checkBundleSkelsMeta_sound hMetaOk
  exact partitionTree_cell_payload_excluded_of_cover D hT ha0 hClean ops hops
    ptPayload hPtChk hPtDec hSkUniq hN hB hK hD hGMax hRegime shift mirror
    sk hskMem hSidInDom hHShell (hEarAll sk hskMem) hActive hCand hK5

/-- `B = 15` specialization of `partitionTree_cell_payload_excluded_of_cover`
that discharges `oooBoundaryEdges D = ∅` automatically via `b15_oooBoundaryEdges_empty`. -/
theorem partitionTree_cell_payload_excluded_of_cover_b15
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hB15 : D.B = 15)
    (ops : IvOps) (hops : ops.Sound)
    (ptPayload : Payload)
    (hPtChk : checkPartitionTreeBundleFromPayload ptPayload = true)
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
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ b.skels.toList) (hSidInDom : sk.sid ∈ b.dom.sids)
    (hHShell : sk.hShell = canonicalDihedralHShell D hT ha0 hK shift mirror)
    (hActive : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom sk sk.sid
          (canonicalDihedralWord D hT ha0 hK shift mirror) ob = true →
        PartitionTreeActivePayloadDischarge D hT ha0 (b15_oooBoundaryEdges_empty D hT hB15)
          b.dom sk ob hK shift mirror)
    (hCand : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        CandLeafPayloadDischarge D hT ha0)
    (hK5 : ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        canonicalDihedralWord D hT ha0 hK shift mirror ∈ ws →
        K5PayloadLeafDischarge ops D hT ha0 (b15_oooBoundaryEdges_empty D hT hB15)) :
    False :=
  partitionTree_cell_payload_excluded_of_cover_checkedMeta D hT ha0
    (b15_oooBoundaryEdges_empty D hT hB15) ops hops ptPayload hPtChk hPtDec hMetaOk
    hN (hB15.trans hDomB.symm) hK hD hGMax hRegime shift mirror
    sk hskMem hSidInDom hHShell hActive hCand hK5

end DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
