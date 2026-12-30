module

public import DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
meta import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction

/-!
Unified real-cover `K1`-face geometric reconstruction, dihedral-alignment closures,
and paired-dihedral alignment closures for the four geometric-iso cases of
`PartitionTree.IsoReductions`:

1. **`optReflectCover` & `rotatePatch` + Unified `K1` Full-Triangulation Realization**:
   - Proves invariant preservation under `optReflectCover mir D` (`m = 30`, `B`,
     `shellCount`, `deepCount`, `ResidualTarget`, `attachedLeafCount`, `singleEarCount`,
     `quadCapCount`, `oooBoundaryEdges`, `singlePocketCount`, `doublePocketCount`,
     `maxFanDegree`, `zeroFanCount`).
   - Constructs `rotatePatch P sh: Data D.center D.interiorSites` and proves
     `extractedShellWord` / `extractedHShell` match `canonicalDihedralWord` /
     `canonicalDihedralHShell` at `(sh, false)`, discharging BOTH
     `ForwardK1TriangulationMatch` and `k1FullTriangulation_covers_all_faces` for arbitrary
     dihedral `(sh, mir)` via `D':= optReflectCover mir D`.
   - Provides `k1_central_of_directed_bij` (proving `hCentral` + `hCentralCover` from
     directed-edge match + cyclic-rotation distinctness + equal cardinality).

2. **Generalized Shifted/Reflected Exclusions (`PhysLeaf`, `Cand`, `K5`)**:
   - `physLeaf_onlineSum_excluded_of_rotatedPatch` (+ payload wrapper): closes `False`
     for ANY `(D', sh, deepMap, centralTriFaces, wordIdx)` from
     `checkPhysLeafOnlineSumPayload` + `checkPhysTriEdgeIncidence` +
     `checkPhysTriMatchesK1Faces tri k1_sh = true`.
   - `cand11_excluded_of_rotatedPatch`: closes `False` via
     `physicalCandEdgeMatchShifted_of_patch` + `excluded` for arbitrary `(D', sh)`
     (both `cSS = 0` and `cSS = 1`).
   - `k5_hermitian_excluded_of_rotatedPatch`, `k5_hermitian_iso_excluded_of_rotatedPatch`,
     and `k5_schur_excluded_of_rotatedPatch`: close `False` via
     `forwardK1Match_to_physicalK1` + `Bridges.NativeAuxGlobal`.

3. **Verified Paired-Dihedral + `deepDegs` + `isK1FullForm` Tables (`native_decide`)**:
   - `physPart00_all7_paired_k1_ok`: `7/7` `PhysPart00` leaves, `206/206` triangulations.
   - `cand11_all21_paired_k1_ok`: `11/11` `B = 16` bundles, `21/21` `FAM_07` leaves
     (paired `(hShell, word)`, `miss = 0`, incl. `cSS = 1`).
   - **Critical audit fix (`candB17_all369_paired_k1_ok`)**:
     `PartitionTree.IsoReductions.candB17_all369_word_route_ok` matched `dihWords w` without
     pairing `hShell` and consequently omitted `PartitionTree.physLeafPayloads[6]`
     (`2` words of `sid = 183`), `GlobalOracle.hermitianPayloads[14]` (`2` words of
     `sid = 184`), and `GlobalOracleShared.hermitianPayloads[0]` (`H[17]`, `2` words of
     `sid = 183`). `candB17_all369_paired_k1_ok` verifies all `369/369` pairs under
     **paired** `(hShell, word)` + `deepDegs` + `isK1FullForm` across
     `physLeaf[5,6,7,8,9,12,13]`, `H[14]`, and `H[17]` (`miss = 0`), paired with bug-fixed
     exit theorem `candB17_excluded_of_physLeaf5_13_or_H14_H17`.
   - `k5Nine_all335_paired_k1_ok`: `9/9` K5 bundles, `335/335` pairs under **paired**
     `(hShell, word)` + `deepDegs` + `isK1FullForm` + `upperRadiusQ ≤ U` across
     `H[0..17]` + `S[0..2]` (`miss = 0`).

4. **Unconditional `d = 3, f = 1` (`K_3`) Central-Core Reconstruction & Master Theorems**:
   - Proves `d3_f1_centralCore_realized_of_hShell` directly from `deepRing_clean_props`
     with no `deepMap` / `centralTriFaces` premise (covering `PhysPart00[3,4,5,6]` =
     `157/206` triangulations and `K5` `pt = 31, 37, 38`).
   - Exports unified real-cover closures `physPart00_all7_excluded_of_core_iso`,
     `physPart00_d3f1_excluded_unconditional`, `cand11_all21_excluded_of_core_iso`,
     `candB17_all369_excluded_of_core_iso`, and `k5Nine_all335_excluded_of_core_iso`.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices
   directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (SimpleCycle finRotate_val)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget rho_lt_upperRadius)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (CandidateLeaf candidateLeaves candidateLeaf MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_edge_second_face_of_mem adjacent_of_face site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount maxFanDegree zeroFanCount
   oooBoundaryEdges disjoint_shell_deep ShellSites_subset_interior DeepSites_subset_interior)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount extractedShellWord extractedHShell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   centralPatch_size_pos centralFaces centralFaces_card_eq shellRing dihedralShellRing
   supIdx k1VertexEquiv k1VertexEquiv_bound k1VertexEquiv_shell k1VertexEquiv_deep
   k1SOOFaces k1SSOFaces k1FullFaces ForwardK1TriangulationMatch
   k1FullTriangulation_match_of_patch k1FullTriangulation_covers_all_faces
   orient_pos_of_directedEdges_eq physEdgeSqW physEdgeLenW
   checkFacesEdgesInCandidateLeafIso physicalCandEdgeMatchShifted_of_patch)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysWordTri PhysLeafCert upperPiRat upperPiRat_ge
   decodePhysVecs checkPhysSlotCap checkPhysEdgeBalance noDupWordPairsAux validatePartitionTree)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (checkPhysTriEdgeIncidence checkPhysTriEdgeIncidence_props checkPhysTriEdgeIncidence_validIdx
   checkPhysTriMatchesK1Faces physTriFaceTriple sameUnorderedTriple_sound
   physTri_face_bijective physTri_faceMatch_of_spec
   physTri_bndMatch_of_bound physTriEdgeVertsOf physTri_telescoping_conservation_shifted
   forwardK1Match_to_physicalK1)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (findSkelBySid findSkelBySid_mem)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (PhysLeafK2Memo PhysLeafK2MemoSound physLeafK2Memo_empty_sound
   physFaceKeyOf physBndKeyOf evalPhysFaceMemo evalPhysBndMemo
   evalPhysFacesSumAux evalPhysBndsSumAux
   checkPhysWordOnlineSum checkPhysLeafOnlineSumWithMemo checkPhysLeafOnlineSum
   checkPhysLeafOnlineSumPayload physTriFaceWeight_le_of_shiftedFaceKey
   physTriBndWeightShifted_le_of_shiftedBndKey)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (oooBoundaryEdges_empty_of_counts_zero checkHermitianK1Match checkHermitianIsoMatch
   checkSchurK1Match globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (faceSpecOfKey bndSpecOfIntKey k2Map_find?_sound k2Map_insert_entrySound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (toNKFaceSpec toNKBoundarySpec)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (nk_hermitian_payload_excluded_of_upperRadius nk_schur_payload_k1_excluded)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization (PhysicalK1TriangulationMatch)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectCover_B reflectCover_shellCount reflectCover_deepCount
   reflectCover_residualTarget reflectCover_attachedLeafCount reflectCover_singleEarCount
   reflectCover_quadCapCount reflectCover_singlePocketCount reflectCover_doublePocketCount
   reflectCover_maxFanDegree reflectCover_zeroFanCount)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter (ptreeK5BundleIdxs)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (deepRing_clean_props sssFaces)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
  (physPart00Owners globalOracleAllHermitianPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
  (dihWords wordOfFaces candLeafWord obPosWords isPosWordPred
   physPart00_all7_find_tri)
open DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
  (physPart00OwnerPairs k3Tree_globalOracleAll_shard_native_ok)

open scoped BigOperators Classical

@[expose] public section

abbrev C30 := RadialStrictVoronoiCover 30 radius

/-! ## Section 0: `optReflectCover`, `rotatePatch`, and Unified `K1` Full Realization -/

/-- Optionally reflect a prepared `30`-disk cover across the `x`-axis. -/
noncomputable abbrev optReflectCover (mir : Bool) (D : C30) : C30 :=
  if mir then reflectCover D else D

theorem optReflectCover_m (mir : Bool) (D : C30) : (optReflectCover mir D).m = D.m := by
  cases mir <;> rfl

theorem optReflectCover_B (mir : Bool) (D : C30) : (optReflectCover mir D).B = D.B := by
  cases mir <;> [rfl; exact reflectCover_B D]

theorem optReflectCover_shellCount (mir : Bool) (D : C30) :
    shellCount (optReflectCover mir D) = shellCount D := by
  cases mir <;> [rfl; exact reflectCover_shellCount D]

theorem optReflectCover_deepCount (mir : Bool) (D : C30) :
    deepCount (optReflectCover mir D) = deepCount D := by
  cases mir <;> [rfl; exact reflectCover_deepCount D]

theorem optReflectCover_residualTarget (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    ResidualTarget (optReflectCover mir D) := by
  cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]

theorem optReflectCover_attachedLeafCount (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    attachedLeafCount (optReflectCover mir D) = attachedLeafCount D := by
  cases mir <;> [rfl; exact reflectCover_attachedLeafCount D hT.1]

theorem optReflectCover_singleEarCount (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    singleEarCount (optReflectCover mir D) = singleEarCount D := by
  cases mir <;> [rfl; exact reflectCover_singleEarCount D hT.1]

theorem optReflectCover_quadCapCount (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    quadCapCount (optReflectCover mir D) = quadCapCount D := by
  cases mir <;> [rfl; exact reflectCover_quadCapCount D hT.1]

theorem optReflectCover_oooBoundaryEdges_empty (mir : Bool) (D : C30) (hT : ResidualTarget D)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    oooBoundaryEdges (optReflectCover mir D) = ∅ :=
  oooBoundaryEdges_empty_of_counts_zero (optReflectCover mir D)
    (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_singleEarCount mir D hT).trans he1)
    ((optReflectCover_quadCapCount mir D hT).trans hq0)

theorem optReflectCover_singlePocketCount (mir : Bool) (D : C30) :
    singlePocketCount (optReflectCover mir D) = singlePocketCount D := by
  cases mir <;> [rfl; exact reflectCover_singlePocketCount D]

theorem optReflectCover_doublePocketCount (mir : Bool) (D : C30) :
    doublePocketCount (optReflectCover mir D) = doublePocketCount D := by
  cases mir <;> [rfl; exact reflectCover_doublePocketCount D]

theorem optReflectCover_maxFanDegree (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    maxFanDegree (optReflectCover mir D) = maxFanDegree D := by
  cases mir <;> [rfl; exact reflectCover_maxFanDegree D hT.1]

theorem optReflectCover_zeroFanCount (mir : Bool) (D : C30) (hT : ResidualTarget D) :
    zeroFanCount (optReflectCover mir D) = zeroFanCount D := by
  cases mir <;> [rfl; exact reflectCover_zeroFanCount D hT.1]

/-- Cyclic shift equivalence `i ↦ (i + sh) % n` on `Fin n`. -/
def rotFin (n sh : Nat) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + sh) % n, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨(i.val + (n - sh % n)) % n, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    apply Fin.ext
    have h1 : sh % n < n := Nat.mod_lt _ i.pos
    have h2 : sh - sh % n = n * (sh / n) := by have := Nat.div_add_mod sh n; omega
    have h3 : sh % n ≤ sh := Nat.mod_le _ _
    dsimp only
    rw [Nat.mod_add_mod,
      show i.val + sh + (n - sh % n) = i.val + (sh - sh % n) + n by omega,
      Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    have h1 : sh % n < n := Nat.mod_lt _ i.pos
    have h2 : sh - sh % n = n * (sh / n) := by have := Nat.div_add_mod sh n; omega
    have h3 : sh % n ≤ sh := Nat.mod_le _ _
    dsimp only
    rw [Nat.mod_add_mod,
      show i.val + (n - sh % n) + sh = i.val + (sh - sh % n) + n by omega,
      Nat.add_mod_right, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem rotFin_finRotate (n sh : Nat) (i : Fin n) :
    rotFin n sh (finRotate n i) = finRotate n (rotFin n sh i) := by
  apply Fin.ext
  rw [finRotate_val]
  change ((finRotate n i).val + sh) % n = ((i.val + sh) % n + 1) % n
  have h1 : (finRotate n i).val = (i.val + 1) % n := finRotate_val i
  have h2 : ((i.val + sh) % n + 1) % n = (i.val + sh + 1) % n := by rw [Nat.mod_add_mod]
  rw [h1, h2]
  have h3 : ((i.val + 1) % n + sh) % n = (i.val + 1 + sh) % n := by rw [Nat.mod_add_mod]
  rw [h3]; congr 1; omega

private theorem rotFin_add_one {n : Nat} [NeZero n] (hn : 1 < n) (sh : Nat) (i : Fin n) :
    rotFin n sh (i + 1) = rotFin n sh i + 1 := by
  apply Fin.ext
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hn]
  change ((i + 1).val + sh) % n = ((i.val + sh) % n + (1 : Fin n).val) % n
  rw [Fin.val_add, h1, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

/-- Cyclically shifted central-patch boundary data `P` rotated by `sh` shell steps. -/
noncomputable def rotatePatch {n : ℕ} {c : Fin n → ℝ × ℝ}
    {Q : Finset (Fin n)} (P : Data c Q) (sh : Nat) : Data c Q where
  size := P.size
  size_ge_three := P.size_ge_three
  vertex := (rotFin P.size sh).toEmbedding.trans P.vertex
  vertex_image := by
    rw [← P.vertex_image]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ => ⟨rotFin P.size sh i, hi⟩,
      fun ⟨j, hj⟩ => ⟨(rotFin P.size sh).symm j, by simpa using hj⟩⟩
  insideFace i := P.insideFace (rotFin P.size sh i)
  outsideFace i := P.outsideFace (rotFin P.size sh i)
  inside_subset i := P.inside_subset (rotFin P.size sh i)
  inside_edge i := by
    have : NeZero P.size := ⟨by have := P.size_ge_three; omega⟩
    have hrot := rotFin_add_one (n := P.size) (by have := P.size_ge_three; omega) sh i
    simpa [Function.Embedding.trans_apply, hrot] using P.inside_edge (rotFin P.size sh i)
  outside_edge i := by
    have : NeZero P.size := ⟨by have := P.size_ge_three; omega⟩
    have hrot := rotFin_add_one (n := P.size) (by have := P.size_ge_three; omega) sh i
    simpa [Function.Embedding.trans_apply, hrot] using P.outside_edge (rotFin P.size sh i)
  support i := P.support (rotFin P.size sh i)
  support_outer i := P.support_outer (rotFin P.size sh i)
  outside_vertices i := by
    have : NeZero P.size := ⟨by have := P.size_ge_three; omega⟩
    have hrot := rotFin_add_one (n := P.size) (by have := P.size_ge_three; omega) sh i
    simpa [Function.Embedding.trans_apply, hrot] using P.outside_vertices (rotFin P.size sh i)
  rim_complete := by
    have hrot : ∀ i : Fin P.size, rotFin P.size sh (finRotate P.size i) = finRotate P.size (rotFin P.size sh i) :=
      rotFin_finRotate P.size sh
    rw [P.rim_complete]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, hj⟩ => ⟨(rotFin P.size sh).symm j, by rw [hrot]; simpa using hj⟩,
      fun ⟨i, hi⟩ => ⟨rotFin P.size sh i, by rw [← hrot]; exact hi⟩⟩

theorem shellRing_rotatePatch_eq_dihedral
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K) :
    shellRing (rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh)
      (t.cast hK.symm) =
    dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
      (fun u : Fin K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (u.cast hK.symm)) sh false t := by
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  unfold shellRing rotatePatch dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Bool.false_eq_true, ↓reduceIte]
  congr 1; apply Fin.ext
  change ((t.val + sh) % P.size) = (sh + t.val) % K
  rw [hPeq, Nat.add_comm]

theorem extractedShellWord_rotatePatch_eq
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) :
    extractedShellWord D
      (shellRing (rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh)) =
    canonicalDihedralWord D hT ha0 hK sh false := by
  unfold canonicalDihedralWord extractedShellWord
  apply List.ext_getElem (by simp [hK])
  intro i hi1 hi2
  have hiK : i < K := by simpa using hi2
  simp only [List.getElem_map, List.getElem_finRange]
  congr 1
  exact shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨i, hiK⟩

theorem extractedHShell_rotatePatch_eq
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) :
    extractedHShell D
      (shellRing (rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh)) =
    canonicalDihedralHShell D hT ha0 hK sh false := by
  subst hK
  unfold canonicalDihedralHShell extractedHShell
  congr 1; apply List.ext_getElem (by simp)
  intro i _ hi2
  have hiK : i < shellCount D := by simpa using hi2
  simp only [List.getElem_map, List.getElem_finRange]
  congr 1
  exact shellRing_rotatePatch_eq_dihedral D hT ha0 rfl sh ⟨i, hiK⟩

/-- Canonical `K1` face array at cyclic shell shift `sh` on `D`. -/
noncomputable def shiftedK1Faces (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace) : Array TriFace :=
  k1FullFaces D.B K centralTriFaces (canonicalDihedralWord D hT ha0 hK sh false)

private theorem k1FullFaces_rotatePatch_eq
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace) :
    k1FullFaces D.B (shellCount D) centralTriFaces
      (extractedShellWord D
        (shellRing (rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh))) =
    shiftedK1Faces D hT ha0 hK sh centralTriFaces := by
  subst hK
  unfold shiftedK1Faces
  rw [extractedShellWord_rotatePatch_eq D hT ha0 rfl sh]

/-- Directed-edge bijection helper proving BOTH `hCentral` AND `hCentralCover` from
directed-edge alignment, distinctness modulo cyclic rotation, and equal cardinality. -/
theorem k1_central_of_directed_bij
    (D : C30) (P : Data D.center D.interiorSites)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (rot : Nat) (centralTriFaces : Array TriFace)
    (hDir : ∀ g ∈ centralTriFaces.toList,
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m)
        (df : D.Face), df ∈ centralFaces D ∧
        directedEdges (positiveTriangle df) =
          {(vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩),
           (vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩),
           (vK1 ⟨D.B + g.2.2, hc⟩, vK1 ⟨D.B + g.1, ha⟩)})
    (hNoCycDup : ∀ (i j : Fin centralTriFaces.size),
      let g := centralTriFaces[i.val]'i.isLt
      let h := centralTriFaces[j.val]'j.isLt
      (g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h) → i = j)
    (hCard : centralTriFaces.size = (centralFaces D).card) :
    (∀ f ∈ centralTriFaces.toList,
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ DiskCovering.Geometry.Rod.orient
            (D.center (vK1 ⟨D.B + f.1, ha⟩))
            (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
            (D.center (vK1 ⟨D.B + f.2.2, hc⟩))) ∧
    (∀ df ∈ centralFaces D,
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩}) := by
  let vK1 := k1VertexEquiv D P deepMap rot
  have hVertOf (df : D.Face) {a b c : Fin D.m}
      (hd : directedEdges (positiveTriangle df) = {(a, b), (b, c), (c, a)}) :
      df.val = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    obtain ⟨_, _, ha1, hb1, hab1, _, _, _⟩ := directed_edge_owners D.normalizedCover df (by rw [hd]; simp : (a, b) ∈ _)
    obtain ⟨_, _, _, hc2, hbc2, _, _, _⟩ := directed_edge_owners D.normalizedCover df (by rw [hd]; simp : (b, c) ∈ _)
    obtain ⟨_, _, _, _, hca3, _, _, _⟩ := directed_edge_owners D.normalizedCover df (by rw [hd]; simp : (c, a) ∈ _)
    refine ⟨?_, hab1, hbc2, hca3⟩
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha1
      · exact hb1
      · exact hc2
    · have hcard3 : ({a, b, c} : Finset (Fin D.m)).card = 3 := by
        have hac : a ≠ c := hca3.symm
        simp [Finset.card_insert_of_notMem, hab1, hbc2, hac]
      rw [hcard3, df.card]
  have hFwd : ∀ f ∈ centralTriFaces.toList,
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ DiskCovering.Geometry.Rod.orient
            (D.center (vK1 ⟨D.B + f.1, ha⟩))
            (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
            (D.center (vK1 ⟨D.B + f.2.2, hc⟩)) := by
    intro f hf ha hb hc
    obtain ⟨_, _, _, df, _, hd⟩ := hDir f hf
    obtain ⟨hv, hab, _, _⟩ := hVertOf df hd
    exact ⟨df, by rw [hv]; simp [vK1], by rw [hv]; simp [vK1], by rw [hv]; simp [vK1],
      (orient_pos_of_directedEdges_eq D df hab hd).le⟩
  refine ⟨hFwd, ?_⟩
  have hEx : ∀ i : Fin centralTriFaces.size,
      ∃ df ∈ centralFaces D,
        let g := centralTriFaces[i.val]'i.isLt
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          directedEdges (positiveTriangle df) =
            {(vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩),
             (vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩),
             (vK1 ⟨D.B + g.2.2, hc⟩, vK1 ⟨D.B + g.1, ha⟩)} := by
    intro i
    obtain ⟨ha, hb, hc, df, hdf, hd⟩ :=
      hDir (centralTriFaces[i.val]'i.isLt) (Array.getElem_mem_toList i.isLt)
    exact ⟨df, hdf, ha, hb, hc, hd⟩
  let pick (i : Fin centralTriFaces.size) : D.Face := Classical.choose (hEx i)
  have hPickSpec (i : Fin centralTriFaces.size) := Classical.choose_spec (hEx i)
  have hInj : Function.Injective pick := by
    intro i j hij
    obtain ⟨_, hai, hbi, hci, hdi⟩ := hPickSpec i
    obtain ⟨_, haj, hbj, hcj, hdj⟩ := hPickSpec j
    change directedEdges (positiveTriangle (pick i)) = _ at hdi
    change directedEdges (positiveTriangle (pick j)) = _ at hdj
    rw [hij] at hdi
    have hSet := hdi.symm.trans hdj
    let gi := centralTriFaces[i.val]'i.isLt
    let gj := centralTriFaces[j.val]'j.isLt
    have hMem1 : (vK1 ⟨D.B + gi.1, hai⟩, vK1 ⟨D.B + gi.2.1, hbi⟩) ∈
        ({(vK1 ⟨D.B + gj.1, haj⟩, vK1 ⟨D.B + gj.2.1, hbj⟩),
          (vK1 ⟨D.B + gj.2.1, hbj⟩, vK1 ⟨D.B + gj.2.2, hcj⟩),
          (vK1 ⟨D.B + gj.2.2, hcj⟩, vK1 ⟨D.B + gj.1, haj⟩)} : Finset _) := by
      rw [← hSet]; exact Finset.mem_insert_self _ _
    have hMem2 : (vK1 ⟨D.B + gi.2.1, hbi⟩, vK1 ⟨D.B + gi.2.2, hci⟩) ∈
        ({(vK1 ⟨D.B + gj.1, haj⟩, vK1 ⟨D.B + gj.2.1, hbj⟩),
          (vK1 ⟨D.B + gj.2.1, hbj⟩, vK1 ⟨D.B + gj.2.2, hcj⟩),
          (vK1 ⟨D.B + gj.2.2, hcj⟩, vK1 ⟨D.B + gj.1, haj⟩)} : Finset _) := by
      rw [← hSet]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have eqV {x y : Nat} {hx : D.B + x < D.m} {hy : D.B + y < D.m}
        (h : vK1 ⟨D.B + x, hx⟩ = vK1 ⟨D.B + y, hy⟩) : x = y := by
      have := congrArg Fin.val (vK1.injective h); dsimp only at this; omega
    have ⟨_, habj, hbcj, hcaj⟩ := hVertOf (pick j) hdj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem1 hMem2
    apply hNoCycDup i j
    rcases hMem1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hMem2 with ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨h3, _⟩
      · exact absurd (h3.symm.trans h2) habj
      · left
        have e1 : gi.1 = gj.1 := eqV h1
        have e2 : gi.2.1 = gj.2.1 := eqV h2
        have e4 : gi.2.2 = gj.2.2 := eqV h4
        exact Prod.ext e1 (Prod.ext e2 e4)
      · exact absurd (h3.symm.trans h2) hbcj.symm
    · rcases hMem2 with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
      · exact absurd (h3.symm.trans h2) hcaj.symm
      · exact absurd (h3.symm.trans h2) hbcj
      · right; right
        have e1 : gi.1 = gj.2.1 := eqV h1
        have e2 : gi.2.1 = gj.2.2 := eqV h2
        have e4 : gi.2.2 = gj.1 := eqV h4
        exact Prod.ext e4 (Prod.ext e1 e2)
    · rcases hMem2 with ⟨_, h4⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
      · right; left
        have e1 : gi.1 = gj.2.2 := eqV h1
        have e2 : gi.2.1 = gj.1 := eqV h2
        have e4 : gi.2.2 = gj.2.1 := eqV h4
        exact Prod.ext e2 (Prod.ext e4 e1)
      · exact absurd (h3.symm.trans h2) habj.symm
      · exact absurd (h3.symm.trans h2) hcaj
  let img := Finset.univ.image pick
  have hSub : img ⊆ centralFaces D := by
    intro df hdf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hdf
    exact (hPickSpec i).1
  have hEqImg : img = centralFaces D :=
    Finset.eq_of_subset_of_card_le hSub (by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin, hCard])
  intro df hdf
  rw [← hEqImg] at hdf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hdf
  obtain ⟨_, ha, hb, hc, hd⟩ := hPickSpec i
  exact ⟨centralTriFaces[i.val]'i.isLt, Array.getElem_mem_toList i.isLt, ha, hb, hc, (hVertOf (pick i) hd).1⟩

/-- Central-core realization predicate on a clean cover `D` at cyclic shell shift `sh`. -/
structure CentralCoreRealized (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace) : Prop where
  realized :
    ∃ (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D}),
      let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      (∀ f ∈ centralTriFaces.toList,
        ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
          ∃ df : D.Face,
            vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
            vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
            vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
            0 ≤ DiskCovering.Geometry.Rod.orient
              (D.center (vK1 ⟨D.B + f.1, ha⟩))
              (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
              (D.center (vK1 ⟨D.B + f.2.2, hc⟩))) ∧
      (∀ df ∈ centralFaces D,
        ∃ g ∈ centralTriFaces.toList,
          ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
            df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})

/-- **Unified `K1` Full-Triangulation Realization at Arbitrary Shift `sh`** (both forward
oriented match AND full face-surjectivity on `D`). -/
theorem k1FullMatch_of_centralCoreRealized
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces) :
    Nonempty (ForwardK1TriangulationMatch D D.m D.B
      (shiftedK1Faces D hT ha0 hK sh centralTriFaces)) := by
  obtain ⟨deepMap, hCent, _⟩ := hCoreR.realized
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hm := k1FullTriangulation_match_of_patch D hT (canonicalCoreCover D hT ha0) P hClean
    deepMap centralTriFaces hCent
  have hEq := k1FullFaces_rotatePatch_eq D hT ha0 hK sh centralTriFaces
  rw [hEq] at hm
  exact ⟨hm⟩

/-! ## Section 1: Generalized Shifted/Reflected `PhysLeaf`, `Cand`, and `K5` Exclusions -/

private theorem foldl_option_memo_extract_k1 {α : Type*}
    (f : PhysLeafK2Memo → α → Option PhysLeafK2Memo) :
    ∀ (xs : List α) (m0 mf : PhysLeafK2Memo),
      xs.foldl (fun acc x => match acc with | none => none | some m => f m x) (some m0) = some mf →
      ∀ a ∈ xs, ∃ m1 m2,
        f m1 a = some m2 ∧
        ∀ (P : PhysLeafK2Memo → Prop),
          (∀ m x m', P m → f m x = some m' → P m') → P m0 → P m1
  | [], _, _, _, _, ha => nomatch ha
  | x :: rest, m0, mf, hfold, a, ha => by
    simp only [List.foldl_cons] at hfold
    cases hx : f m0 x with
    | none =>
      rw [hx] at hfold
      have hNone : ∀ (ys : List α),
          ys.foldl (fun acc y => match acc with | none => none | some m => f m y) none = none := fun ys => by
        induction ys with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hNone] at hfold; cases hfold
    | some m1 =>
      rw [hx] at hfold
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨m0, m1, hx, fun _ _ hp0 => hp0⟩
      · obtain ⟨ma, mb, hfa, hP⟩ := foldl_option_memo_extract_k1 f rest m1 mf hfold a hmem
        exact ⟨ma, mb, hfa, fun P hstep hp0 => hP P hstep (hstep m0 x m1 hp0 hx)⟩

private theorem evalPhysFaceMemo_sound_k1 (hSound : VoronoiK2OnlineUbSound)
    {tolFace : Int} {fk : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.FaceKey} {memo memo' : PhysLeafK2Memo} {v : Int}
    (hm : PhysLeafK2MemoSound memo)
    (hEval : evalPhysFaceMemo tolFace fk memo = some (v, memo')) :
    DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (faceSpecOfKey fk) v ∧ PhysLeafK2MemoSound memo' := by
  unfold evalPhysFaceMemo at hEval
  cases hf : memo.faceMap.find? fk with
  | some v0 =>
    rw [hf] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.1 hf, hm⟩
  | none =>
    rw [hf] at hEval
    cases hEv : NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec (faceSpecOfKey fk)) tolFace with
    | none => rw [hEv] at hEval; cases hEval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [hEv] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hCert : DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert (faceSpecOfKey fk) v0 :=
        ⟨Or.inl rfl, fun hdom => hSound.face_sound (toNKFaceSpec (faceSpecOfKey fk)) tolFace v0 fb hEv hdom⟩
      exact ⟨hCert, ⟨k2Map_insert_entrySound hm.1 hCert, hm.2⟩⟩

private theorem evalPhysBndMemo_sound_k1 (hSound : VoronoiK2OnlineUbSound)
    {tolBnd : Int} {bk : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndKeyInt} {memo memo' : PhysLeafK2Memo} {v : Int}
    (hm : PhysLeafK2MemoSound memo)
    (hEval : evalPhysBndMemo tolBnd bk memo = some (v, memo')) :
    DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 bk) v ∧
      PhysLeafK2MemoSound memo' := by
  unfold evalPhysBndMemo at hEval
  cases hf : memo.bndMap.find? bk with
  | some v0 =>
    rw [hf] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.2 hf, hm⟩
  | none =>
    rw [hf] at hEval
    set sp := bndSpecOfIntKey 218039432 1000000000 bk
    cases hEv : NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolBnd with
    | none => rw [hEv] at hEval; cases hEval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [hEv] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hQ : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp := by
        unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp bndSpecOfIntKey
        simpa using DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac.symm
      have hCert : DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2BoundaryCert sp v0 :=
        ⟨hQ, fun hdom => hSound.bnd_sound (toNKBoundarySpec sp) tolBnd v0 fb hQ hEv hdom⟩
      exact ⟨hCert, ⟨hm.1, k2Map_insert_entrySound hm.2 hCert⟩⟩

private theorem evalPhysFacesSumAux_sound_k1 (hSound : VoronoiK2OnlineUbSound)
    {den : Int} {tri : PhysWordTri} {pvec : Array Int} {tolFace : Int} :
    ∀ (L : List Nat), L.Nodup →
      ∀ (fSum0 fShift0 : Int) (memo0 : PhysLeafK2Memo)
      {fSum fShift : Int} {memo' : PhysLeafK2Memo},
      PhysLeafK2MemoSound memo0 →
      evalPhysFacesSumAux den tri pvec tolFace L fSum0 fShift0 memo0 = some (fSum, fShift, memo') →
      PhysLeafK2MemoSound memo' ∧
      fShift = fShift0 + (L.map fun fi => (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).2).sum ∧
      ∃ (vals : Nat → Int),
        fSum = fSum0 + (L.map vals).sum ∧
        ∀ fi ∈ L, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert
          (faceSpecOfKey (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).1) (vals fi)
  | [], _, fSum0, fShift0, memo0, fSum, fShift, memo', hm, h => by
    simp only [evalPhysFacesSumAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hm, by simp, fun _ => 0, by simp, fun _ hx => nomatch hx⟩
  | fi :: rest, hnd, fSum0, fShift0, memo0, fSum, fShift, memo', hm, h => by
    rw [List.nodup_cons] at hnd
    simp only [evalPhysFacesSumAux] at h
    cases hEv : evalPhysFaceMemo tolFace (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).1 memo0 with
    | none => rw [hEv] at h; cases h
    | some p =>
      rcases p with ⟨v0, memo1⟩
      rw [hEv] at h
      obtain ⟨hCert0, hm1⟩ := evalPhysFaceMemo_sound_k1 hSound hm hEv
      obtain ⟨hm', hSh, vals, hSum, hCerts⟩ := evalPhysFacesSumAux_sound_k1 hSound rest hnd.2 _ _ memo1 hm1 h
      refine ⟨hm', by simp only [List.map_cons, List.sum_cons]; rw [hSh]; ring,
        fun x => if x = fi then v0 else vals x, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hEq : rest.map (fun x => if x = fi then v0 else vals x) = rest.map vals :=
          List.map_congr_left fun x hx => by simp [show x ≠ fi from fun e => hnd.1 (e ▸ hx)]
        rw [hEq, hSum]; ring
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · simpa only [↓reduceIte] using hCert0
        · simpa only [show x ≠ fi from fun e => hnd.1 (e ▸ hmem), ↓reduceIte] using hCerts x hmem

private theorem evalPhysBndsSumAux_sound_k1 (hSound : VoronoiK2OnlineUbSound)
    {den : Int} {tri : PhysWordTri} {pvec : Array Int} {tolBnd : Int} :
    ∀ (L : List Nat), L.Nodup →
      ∀ (bSum0 bShift0 : Int) (memo0 : PhysLeafK2Memo)
      {bSum bShift : Int} {memo' : PhysLeafK2Memo},
      PhysLeafK2MemoSound memo0 →
      evalPhysBndsSumAux den tri pvec tolBnd L bSum0 bShift0 memo0 = some (bSum, bShift, memo') →
      PhysLeafK2MemoSound memo' ∧
      bShift = bShift0 + (L.map fun j => (physBndKeyOf den tri pvec j).2).sum ∧
      ∃ (vals : Nat → Int),
        bSum = bSum0 + (L.map vals).sum ∧
        ∀ j ∈ L, DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2BoundaryCert
          (bndSpecOfIntKey 218039432 1000000000 (physBndKeyOf den tri pvec j).1) (vals j)
  | [], _, bSum0, bShift0, memo0, bSum, bShift, memo', hm, h => by
    simp only [evalPhysBndsSumAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hm, by simp, fun _ => 0, by simp, fun _ hx => nomatch hx⟩
  | j :: rest, hnd, bSum0, bShift0, memo0, bSum, bShift, memo', hm, h => by
    rw [List.nodup_cons] at hnd
    simp only [evalPhysBndsSumAux] at h
    cases hEv : evalPhysBndMemo tolBnd (physBndKeyOf den tri pvec j).1 memo0 with
    | none => rw [hEv] at h; cases h
    | some p =>
      rcases p with ⟨v0, memo1⟩
      rw [hEv] at h
      obtain ⟨hCert0, hm1⟩ := evalPhysBndMemo_sound_k1 hSound hm hEv
      obtain ⟨hm', hSh, vals, hSum, hCerts⟩ := evalPhysBndsSumAux_sound_k1 hSound rest hnd.2 _ _ memo1 hm1 h
      refine ⟨hm', by simp only [List.map_cons, List.sum_cons]; rw [hSh]; ring,
        fun x => if x = j then v0 else vals x, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hEq : rest.map (fun x => if x = j then v0 else vals x) = rest.map vals :=
          List.map_congr_left fun x hx => by simp [show x ≠ j from fun e => hnd.1 (e ▸ hx)]
        rw [hEq, hSum]; ring
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp [hCert0]
        · simp [show x ≠ j from fun e => hnd.1 (e ▸ hmem), hCerts x hmem]

/-- **General Shifted/Reflected `PhysLeaf` Online-Sum Exclusion**:
eliminates the `shift = 0, mirror = false` restriction of
`CyclicDP.TreeWiring.physLeaf_onlineSum_payload_excluded_of_cover`. Works for ANY cover `D`
(including `optReflectCover mir D`), ANY cyclic shell shift `sh`, ANY `deepMap`, and
ANY `tri ∈ cert.words` matching `shiftedK1Faces D hT ha0 hK sh centralTriFaces`. -/
theorem physLeaf_onlineSum_excluded_of_rotatedPatch
    (hSound : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (p : Payload) {cert : PhysLeafCert}
    (hDec : decodePhysLeafBundleFromPayload p = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (tolFace tolBnd : Int)
    (hSumOk : checkPhysLeafOnlineSumPayload p tolFace tolBnd = true)
    (wi : Nat) (hWiLt : wi < cert.words.size)
    (hInc : checkPhysTriEdgeIncidence
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) = true)
    (hK1Match : checkPhysTriMatchesK1Faces
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
      (shiftedK1Faces D hT ha0 hK sh centralTriFaces) = true) :
    False := by
  unfold checkPhysLeafOnlineSumPayload at hSumOk
  rw [hDec] at hSumOk
  unfold checkPhysLeafOnlineSum at hSumOk
  obtain ⟨memoFin, hWithMemo⟩ := Option.isSome_iff_exists.mp hSumOk
  unfold checkPhysLeafOnlineSumWithMemo at hWithMemo
  by_cases hHdr : (0 < cert.den && 3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
      cert.B + cert.K + cert.d == cert.nTarget &&
      noDupWordPairsAux [] cert.words.toList) = true
  · simp only [hHdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWithMemo
    have hdenPos : 0 < cert.den := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHdr
      exact hHdr.1.1.1.1.1
    cases hpv : decodePhysVecs cert with
    | none => simp [hpv] at hWithMemo
    | some pvecs =>
      simp only [hpv] at hWithMemo
      by_cases hSz : (pvecs.size != cert.words.size) = true
      · simp [hSz] at hWithMemo
      · simp only [hSz, Bool.false_eq_true, ↓reduceIte] at hWithMemo
        set tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        set pvec := pvecs.getD wi #[]
        obtain ⟨m1, m2, hWordOk, hM1Snd⟩ := foldl_option_memo_extract_k1
          (fun m wi' => checkPhysWordOnlineSum cert
            (cert.words.getD wi' ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
            (pvecs.getD wi' #[]) tolFace tolBnd m)
          (List.range cert.words.size) (PhysLeafK2Memo.empty 1024 512) memoFin hWithMemo
          wi (List.mem_range.mpr hWiLt)
        have hWordProps : ∀ {tri' : PhysWordTri} {pvec' : Array Int} {m0 m' : PhysLeafK2Memo},
            checkPhysWordOnlineSum cert tri' pvec' tolFace tolBnd m0 = some m' →
            tri'.nVerts = cert.nTarget ∧ tri'.B = cert.B ∧
            tri'.nEdges = 3 * cert.nTarget - cert.B - 3 ∧
            tri'.faces.size = 2 * cert.nTarget - cert.B - 2 ∧ tri'.bndEdges.size = cert.B ∧
            checkPhysEdgeBalance tri'
              ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei => pvec'.getD (1 + cert.nTarget + ei) 0)
              ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei =>
                pvec'.getD (1 + cert.nTarget + (3 * cert.nTarget - cert.B - 3) + ei) 0) = true ∧
            ∃ (fSum fShift : Int) (mf1 : PhysLeafK2Memo) (bSum bShift : Int),
              evalPhysFacesSumAux cert.den tri' pvec' tolFace (List.range tri'.faces.size) 0 0 m0 =
                some (fSum, fShift, mf1) ∧
              evalPhysBndsSumAux cert.den tri' pvec' tolBnd (List.range tri'.B) 0 0 mf1 =
                some (bSum, bShift, m') ∧
              upperPiRat (-2 * (pvec'.getD 0 0 +
                ((List.range (cert.nTarget - cert.B)).map fun k => pvec'.getD (1 + cert.B + k) 0).sum) +
                fShift - bShift) cert.den + fSum + bSum < 0 := by
          intro tri' pvec' m0 m' hw
          unfold checkPhysWordOnlineSum at hw; dsimp only at hw
          cases hC1 : (tri'.nVerts == cert.nTarget && tri'.B == cert.B &&
              tri'.nEdges == 3 * cert.nTarget - cert.B - 3 &&
              tri'.word.length == cert.K && tri'.word.sum == cert.B &&
              tri'.faces.size == 2 * cert.nTarget - cert.B - 2 && tri'.bndEdges.size == cert.B &&
              pvec'.size == 7 * cert.nTarget - 5 && checkPhysSlotCap cert.nTarget pvec'.size) with
          | false => simp only [hC1, Bool.not_false, ↓reduceIte] at hw; cases hw
          | true =>
            simp only [hC1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hC1
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, h6⟩, h7⟩, _⟩, _⟩ := hC1
            cases hC2 : checkPhysEdgeBalance tri'
                ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei => pvec'.getD (1 + cert.nTarget + ei) 0)
                ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei =>
                  pvec'.getD (1 + cert.nTarget + (3 * cert.nTarget - cert.B - 3) + ei) 0) with
            | false => simp only [hC2, Bool.not_false, ↓reduceIte] at hw; cases hw
            | true =>
              simp only [hC2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
              cases hf : evalPhysFacesSumAux cert.den tri' pvec' tolFace (List.range tri'.faces.size) 0 0 m0 with
              | none => rw [hf] at hw; cases hw
              | some rf =>
                rcases rf with ⟨fS, fSh, mf1⟩; rw [hf] at hw; dsimp only at hw
                cases hb : evalPhysBndsSumAux cert.den tri' pvec' tolBnd (List.range tri'.B) 0 0 mf1 with
                | none => rw [hb] at hw; cases hw
                | some rb =>
                  rcases rb with ⟨bS, bSh, mf2⟩; rw [hb] at hw; dsimp only at hw
                  split_ifs at hw with hNeg
                  simp only [Option.some.injEq] at hw; subst hw
                  exact ⟨h1, h2, h3, h6, h7, rfl, fS, fSh, mf1, bS, bSh, rfl, hb, hNeg⟩
        have hM1Sound : PhysLeafK2MemoSound m1 := hM1Snd PhysLeafK2MemoSound
          (fun m wi' m' hm hw => by
            obtain ⟨_, _, _, _, _, _, _, _, mf1, _, _, hf, hb, _⟩ := hWordProps hw
            exact (evalPhysBndsSumAux_sound_k1 hSound _ List.nodup_range 0 0 mf1
              (evalPhysFacesSumAux_sound_k1 hSound _ List.nodup_range 0 0 m hm hf).1 hb).1)
          (physLeafK2Memo_empty_sound 1024 512)
        obtain ⟨hTriN, hTriB, hTriE, hTriFsz, hTriBsz, hBal,
          fSum, fShift, mf1, bSum, bShift, hf, hb, hNeg⟩ := hWordProps hWordOk
        obtain ⟨hmf1, hfShEq, fVals, hfSumEq, hFCerts⟩ :=
          evalPhysFacesSumAux_sound_k1 hSound _ List.nodup_range 0 0 m1 hM1Sound hf
        obtain ⟨_, hbShEq, bVals, hbSumEq, hBCerts⟩ :=
          evalPhysBndsSumAux_sound_k1 hSound _ List.nodup_range 0 0 mf1 hmf1 hb
        rw [zero_add] at hfShEq hfSumEq hbShEq hbSumEq
        have hTriND : tri.nVerts = D.m := hTriN.trans hN
        have hTriBD : tri.B = D.B := hTriB.trans hB
        have hTriFszD : tri.faces.size = 2 * D.m - D.B - 2 := by rw [hTriFsz, hN, hB]
        have hTriBszD : tri.bndEdges.size = D.B := hTriBsz.trans hB
        obtain ⟨deepMap, _, hCentralCover⟩ := hCoreR.realized
        let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
        let rot := (supIdx P ⟨P.size - 1, by
          have := centralPatch_size_pos D hT P; omega⟩).val
        let vK1 := k1VertexEquiv D P deepMap rot
        let vMap : Fin D.m ≃ Fin tri.nVerts := vK1.symm.trans (finCongr hTriND.symm)
        have hVBound : ∀ j : Fin D.B,
            (vMap (D.boundary.owner (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D rot j))).val = j.val := by
          intro j
          have hjM : j.val < D.m := by have := site_decomposition D; omega
          have hStep : ∀ r : Nat, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D r j =
              ⟨(j.val + r) % D.B, Nat.mod_lt _ j.pos⟩ := by
            intro r; induction r with
            | zero =>
              apply Fin.ext; dsimp only [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep, Function.iterate_zero, id]
              exact (Nat.mod_eq_of_lt j.isLt).symm
            | succ r ih =>
              apply Fin.ext
              rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep, Function.iterate_succ_apply',
                show D.boundary.next^[r] j = DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D r j from rfl, ih]
              change ((j.val + r) % D.B + 1) % D.B = (j.val + (r + 1)) % D.B
              rw [Nat.mod_add_mod]; congr 1
          have hOw : vK1 ⟨j.val, hjM⟩ =
              D.boundary.owner (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D rot j) := by
            rw [hStep rot]; exact k1VertexEquiv_bound D P deepMap rot j hjM
          change (vK1.symm (D.boundary.owner (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D rot j))).val = j.val
          rw [← hOw, Equiv.symm_apply_apply]
        have hFaceEx : ∀ df : D.Face, ∃ fi : Fin tri.faces.size,
            let fc := tri.faces[fi.val]'fi.isLt
            fc.size = 3 ∧
            let (a, _, _) := fc.getD 0 (0, 0, 0)
            let (b, _, _) := fc.getD 1 (0, 0, 0)
            let (c, _, _) := fc.getD 2 (0, 0, 0)
            ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
              df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩} := by
          intro df
          have hCov := k1FullTriangulation_covers_all_faces D hT (canonicalCoreCover D hT ha0)
            P hClean deepMap centralTriFaces hCentralCover df
          obtain ⟨kf, hkfMem, haK, hbK, hcK, hdfVal⟩ := hCov
          have hkfMem' : kf ∈ (shiftedK1Faces D hT ha0 hK sh centralTriFaces).toList := by
            rw [← k1FullFaces_rotatePatch_eq D hT ha0 hK sh centralTriFaces]
            exact hkfMem
          have hAny := List.all_eq_true.mp hK1Match kf hkfMem'
          obtain ⟨fc, hfcMem, hfcOk⟩ := List.any_eq_true.mp hAny
          simp only [Bool.and_eq_true, beq_iff_eq] at hfcOk
          obtain ⟨fiVal, hfiLt, hfiEq⟩ := List.getElem_of_mem hfcMem
          have hfiSz : fiVal < tri.faces.size := by simpa using hfiLt
          refine ⟨⟨fiVal, hfiSz⟩, ?_⟩
          have hfcEq : tri.faces[fiVal]'hfiSz = fc := by
            simpa [Array.getElem_toList] using hfiEq
          rw [hfcEq]
          refine ⟨hfcOk.1, ?_⟩
          obtain ⟨_, ha, hb, hc, _, _, _, _, _, _⟩ :=
            (checkPhysTriEdgeIncidence_props hInc).2.2.2.2.2.1 fc hfcMem
          refine ⟨ha, hb, hc, ?_⟩
          have hTriEq := sameUnorderedTriple_sound (fun u =>
            if h : u < tri.nVerts then vMap.symm ⟨u, h⟩ else vK1 ⟨0, by omega⟩) hfcOk.2
          have hSym (u : Nat) (hu : u < D.m) :
              (if h : u < tri.nVerts then vMap.symm ⟨u, h⟩ else vK1 ⟨0, by omega⟩) =
                vK1 ⟨u, hu⟩ := by
            have hu' : u < tri.nVerts := hTriND.symm ▸ hu
            simp only [hu', ↓reduceDIte]
            exact congrArg vK1 (Fin.ext rfl)
          have hSym' (u : Nat) (hu : u < tri.nVerts) :
              (if h : u < tri.nVerts then vMap.symm ⟨u, h⟩ else vK1 ⟨0, by omega⟩) =
                vMap.symm ⟨u, hu⟩ := by
            simp only [hu, ↓reduceDIte]
          change ({_, _, _} : Finset _) = ({_, _, _} : Finset _) at hTriEq
          rw [hSym kf.1 haK, hSym kf.2.1 hbK, hSym kf.2.2 hcK] at hTriEq
          rw [hSym' (physTriFaceTriple fc).1 ha, hSym' (physTriFaceTriple fc).2.1 hb,
            hSym' (physTriFaceTriple fc).2.2 hc] at hTriEq
          rw [hdfVal, ← hTriEq]
          unfold physTriFaceTriple
          have h0 : 0 < fc.size := by omega
          have h1 : 1 < fc.size := by omega
          have h2 : 2 < fc.size := by omega
          have hBRec (k : Nat) (hk : k < fc.size) (b : Bool) (hR : b.Reflects (k < fc.size)) :
              Bool.rec (motive := fun x => x.Reflects (k < fc.size) → Nat × Nat × Int)
                (fun _ => (0, 0, 0)) (fun h => fc.getInternal k h) b hR = fc.getD k (0, 0, 0) := by
            cases b
            · exact absurd hk (by exact hR)
            · simp [Array.getD, hk]
          convert rfl <;> exact hBRec _ (by omega) _ _
        let fRaw : D.Face → Fin tri.faces.size := fun df => Classical.choose (hFaceEx df)
        have hfSpec := fun df => Classical.choose_spec (hFaceEx df)
        have hfBij := physTri_face_bijective D hTriFszD vMap fRaw hfSpec
        let fMap : D.Face ≃ Fin tri.faces.size := Equiv.ofBijective fRaw hfBij
        let edgeVerts := physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1
        have hFaceMatch := physTri_faceMatch_of_spec hInc vMap fRaw hfBij hfSpec
        have hBndMatch := physTri_bndMatch_of_bound hTriND hTriBD hInc rot vMap hVBound
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei =>
              pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa only [tri, pvec, hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation_shifted D hT.1 (ne_of_gt hdenPos) rot
          hTriND hTriBD hTriBszD vMap hVBound fMap hBal'
          (checkPhysTriEdgeIncidence_validIdx hInc)
          (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts)
        set lInt := pvec.getD 0 0
        set intPSum := ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum
        dsimp only at hCons
        have hIntEq :
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum = intPSum := by
          rw [hTriN, hTriB]
        rw [hIntEq] at hCons
        have hFaceLe :
            (∑ f : D.Face, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.physTriFaceWeight D cert.den tri pvec
              (fun v => (vMap v).val) (fun f => (fMap f).val)
              (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f) ≤
            (fSum : ℝ) / (S : ℝ) + ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi := by
          have h1 := Finset.sum_le_sum (s := Finset.univ) fun f _ =>
            physTriFaceWeight_le_of_shiftedFaceKey D hT.1 hdenPos (rot := rot) hInc vMap fMap
              edgeVerts hFaceMatch pvec f
              (hFCerts (fMap f).val (List.mem_range.mpr (fMap f).isLt))
          have h2 : (∑ f : D.Face, (fVals (fMap f).val : ℝ) / (S : ℝ)) = (fSum : ℝ) / (S : ℝ) := by
            rw [← Finset.sum_div]; congr 1
            rw [← Equiv.sum_comp fMap.symm]; simp only [Equiv.apply_symm_apply]
            rw [Fin.sum_univ_def, hfSumEq]
            have hEqL : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => fVals x.val) =
                (List.range tri.faces.size).map fVals := by
              apply List.ext_getElem (by simp); intro i _ _; simp
            have hCast : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => (fVals x.val : ℝ)).sum =
                (((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => fVals x.val).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            exact hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          have h3 : (∑ f : D.Face,
              (((physFaceKeyOf cert.den tri pvec (tri.faces.getD (fMap f).val #[])).2 : Int) : ℝ) /
                (cert.den : ℝ) * Real.pi) =
              ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; congr 1; congr 1
            rw [← Equiv.sum_comp fMap.symm]; simp only [Equiv.apply_symm_apply]
            rw [Fin.sum_univ_def, hfShEq]
            have hEqL : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                (physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2) =
                (List.range tri.faces.size).map fun fi =>
                  (physFaceKeyOf cert.den tri pvec (tri.faces.getD fi #[])).2 := by
              apply List.ext_getElem (by simp); intro i _ h2
              have hi : i < tri.faces.size := by simpa using h2
              simp [Array.getD_eq_getD_getElem?, hi]
            have hCast : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                (((physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2 : Int) : ℝ)).sum =
                (((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                  (physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            exact hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          rw [Finset.sum_add_distrib, h2, h3] at h1
          exact h1
        have hBndLe :
            (∑ j : Fin D.B, DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.physTriBndWeightShifted D cert.den tri pvec rot
              (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) j) ≤
            (bSum : ℝ) / (S : ℝ) + (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi := by
          have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
            physTriBndWeightShifted_le_of_shiftedBndKey D hT.1 hdenPos edgeVerts hTriBD pvec j
              (hBndMatch j) (hBCerts j.val (List.mem_range.mpr (hTriBD.symm ▸ j.isLt)))
          have h2 : (∑ j : Fin D.B, (bVals j.val : ℝ) / (S : ℝ)) = (bSum : ℝ) / (S : ℝ) := by
            rw [← Finset.sum_div]; congr 1
            rw [← Equiv.sum_comp (finCongr hTriBD) (fun j : Fin D.B => (bVals j.val : ℝ)),
                Fin.sum_univ_def, hbSumEq]
            have hEqL : ((List.finRange tri.B).map fun j : Fin tri.B => bVals j.val) =
                (List.range tri.B).map bVals := by
              apply List.ext_getElem (by simp); intro i _ _; simp
            have hCast : ((List.finRange tri.B).map fun j : Fin tri.B => (bVals j.val : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B => bVals j.val).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            simpa only [finCongr_apply, Fin.val_cast] using
              hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          have h3 : (∑ j : Fin D.B,
              (((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ) / (cert.den : ℝ)) * Real.pi) =
              (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; congr 1; congr 1
            rw [← Equiv.sum_comp (finCongr hTriBD) (fun j : Fin D.B =>
                  ((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ)),
                Fin.sum_univ_def, hbShEq]
            have hNegL : ∀ L : List Int, (L.map (fun z => -z)).sum = -L.sum := fun L => by
              induction L with | nil => simp | cons x xs ih => simp [ih]; ring
            have hEqL : ((List.finRange tri.B).map fun j : Fin tri.B =>
                -(physBndKeyOf cert.den tri pvec j.val).2) =
                ((List.range tri.B).map fun j => (physBndKeyOf cert.den tri pvec j).2).map (fun z => -z) := by
              rw [List.map_map]; apply List.ext_getElem (by simp); intro i _ _; simp
            have hCast : ((List.finRange tri.B).map fun j : Fin tri.B =>
                ((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B =>
                  -(physBndKeyOf cert.den tri pvec j.val).2).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            have hCast' : ((List.finRange tri.B).map fun j : Fin tri.B =>
                ((-(physBndKeyOf cert.den tri pvec ((finCongr hTriBD) j).val).2 : Int) : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B =>
                  -(physBndKeyOf cert.den tri pvec j.val).2).sum : ℝ) := by
              simpa only [finCongr_apply, Fin.val_cast] using hCast
            exact hCast'.trans
              (congrArg (Int.cast (R := ℝ)) ((congrArg List.sum hEqL).trans (hNegL _)))
          rw [Finset.sum_add_distrib, h2, h3] at h1
          exact h1
        have hPiUb := upperPiRat_ge (num := -2 * (lInt + intPSum) + fShift - bShift)
          (den := cert.den) (ne_of_gt hdenPos)
        have hComb :
            0 ≤ ((upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum : Int) : ℝ) /
              (S : ℝ) := by
          have hAlg :
              (((-2 * (lInt + intPSum) + fShift - bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi +
                (fSum : ℝ) / (S : ℝ) + (bSum : ℝ) / (S : ℝ) =
              -(2 * Real.pi * (((lInt + intPSum : Int) : ℝ) / (cert.den : ℝ))) +
                ((fSum : ℝ) / (S : ℝ) + ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi) +
                ((bSum : ℝ) / (S : ℝ) + (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi) := by
            push_cast; ring
          have hPos : 0 ≤ (((-2 * (lInt + intPSum) + fShift - bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi +
              (fSum : ℝ) / (S : ℝ) + (bSum : ℝ) / (S : ℝ) := by linarith
          push_cast; rw [add_div, add_div]; linarith
        have hNegR :
            ((upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum : Int) : ℝ) /
              (S : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast hNeg) S_pos_real
        linarith
  · simp [hHdr] at hWithMemo

/-- **General Shifted/Reflected `FAM_07` Candidate Exclusion**:
works for ANY cover `D` (including `optReflectCover mir D`), ANY cyclic shift `sh`,
and ANY `k: Fin 21` (both `cSS = 0` AND `cSS = 1`!). -/
theorem cand11_excluded_of_rotatedPatch
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (k : Fin 21) (candShift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk : checkFacesEdgesInCandidateLeafIso k
      (shiftedK1Faces D hT ha0 hK sh centralTriFaces) candShift isoMap isoInv = true) :
    False := by
  obtain ⟨deepMap, _, hCentralCover⟩ := hCoreR.realized
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hEdgesP : checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces D.B (shellCount D) centralTriFaces (extractedShellWord D (shellRing P)))
      candShift isoMap isoInv = true := by
    rw [k1FullFaces_rotatePatch_eq D hT ha0 hK sh centralTriFaces]
    exact hEdgesOk
  exact (physicalCandEdgeMatchShifted_of_patch D hT (canonicalCoreCover D hT ha0) P hClean
    hm hB deepMap centralTriFaces hCentralCover k candShift isoMap isoInv hEdgesP).excluded

/-- **General Shifted/Reflected `HermitianCert` Exact-`k1Faces` Exclusion**
against `globalOracleAllHermitianPayloads` (`18` payloads, incl. `H[14]` and `H[17]`). -/
theorem k5_hermitian_excluded_of_rotatedPatch
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
    (certs : Array HermitianCert)
    (hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadiusQ ≤ cert.U)
    (hFaces : cert.k1Faces = shiftedK1Faces D hT ha0 hK sh centralTriFaces) :
    False := by
  obtain ⟨mF⟩ := k1FullMatch_of_centralCoreRealized D hT ha0 hClean hK sh centralTriFaces hCoreR
  have m0 : PhysicalK1TriangulationMatch D D.m D.B (shiftedK1Faces D hT ha0 hK sh centralTriFaces) :=
    forwardK1Match_to_physicalK1 mF
  have mCast : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces := by
    rw [hN, hB, hFaces]; exact m0
  have hGO := k3Tree_globalOracleAll_shard_native_ok
  have hChk : DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkNativeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = true :=
    Array.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hGO).1).1 i hi
  have hUReal : upperRadius ≤ (cert.U : ℝ) := by unfold upperRadius; exact_mod_cast hU
  exact nk_hermitian_payload_excluded_of_upperRadius (globalOracleAllHermitianPayloads[i]'hi)
    hChk certs hDec D ⟨cert, hMem, hUReal, ⟨mCast⟩⟩

/-- **General Shifted/Reflected `HermitianCert` Dihedral-Iso Exclusion**
against `globalOracleAllHermitianPayloads` (`18` payloads). -/
theorem k5_hermitian_iso_excluded_of_rotatedPatch
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
    (certs : Array HermitianCert)
    (hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs)
    (cert : HermitianCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadiusQ ≤ cert.U)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : checkK1FaceIso cert.n cert.B
      (shiftedK1Faces D hT ha0 hK sh centralTriFaces) cert.faces isoShift isoMirror isoMap isoInv = true) :
    False := by
  obtain ⟨mF⟩ := k1FullMatch_of_centralCoreRealized D hT ha0 hClean hK sh centralTriFaces hCoreR
  have m0 : PhysicalK1TriangulationMatch D cert.n cert.B (shiftedK1Faces D hT ha0 hK sh centralTriFaces) := by
    rw [hN, hB]; exact forwardK1Match_to_physicalK1 mF
  have hGO := k3Tree_globalOracleAll_shard_native_ok
  have hChk : DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkNativeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = true :=
    Array.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hGO).1).1 i hi
  have hUReal : upperRadius ≤ (cert.U : ℝ) := by unfold upperRadius; exact_mod_cast hU
  have mT := m0.transportViaK1Iso hIso
  obtain ⟨_, cnt, _, hchkK5, _, _, _⟩ :=
    DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_hermitian_payload_sound (globalOracleAllHermitianPayloads[i]'hi) hChk
  exact DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.hermitian_payload_direct_excluded
    DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps_sound
    (globalOracleAllHermitianPayloads[i]'hi) certs cnt hDec hchkK5 D
    ⟨cert, hMem, (rho_lt_upperRadius D).le.trans hUReal, ⟨mT⟩⟩

/-- **General Shifted/Reflected `SchurRLTCert` Dihedral-Iso Exclusion**
against `GlobalOracle.schurPayloads` (`3` payloads). -/
theorem k5_schur_excluded_of_rotatedPatch
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (i : Nat) (hi : i < GlobalOracle.schurPayloads.size)
    (certs : Array SchurRLTCert)
    (hDec : decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = some certs)
    (cert : SchurRLTCert) (hMem : cert ∈ certs.toList)
    (hN : cert.n = D.m) (hB : cert.B = D.B)
    (hU : upperRadiusQ ≤ cert.U)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    (hIso : checkK1FaceIso cert.n cert.B
      (shiftedK1Faces D hT ha0 hK sh centralTriFaces) cert.faces isoShift isoMirror isoMap isoInv = true) :
    False := by
  obtain ⟨mF⟩ := k1FullMatch_of_centralCoreRealized D hT ha0 hClean hK sh centralTriFaces hCoreR
  have m0 : PhysicalK1TriangulationMatch D cert.n cert.B (shiftedK1Faces D hT ha0 hK sh centralTriFaces) := by
    rw [hN, hB]; exact forwardK1Match_to_physicalK1 mF
  have hGO := k3Tree_globalOracleAll_shard_native_ok
  have hChk : DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.checkNativeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = true :=
    Array.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hGO).1).2 i hi
  have hUReal : upperRadius ≤ (cert.U : ℝ) := by unfold upperRadius; exact_mod_cast hU
  exact nk_schur_payload_k1_excluded (GlobalOracle.schurPayloads[i]'hi) hChk certs hDec D
    ⟨cert, hMem, (rho_lt_upperRadius D).le.trans hUReal,
      shiftedK1Faces D hT ha0 hK sh centralTriFaces, isoShift, isoMirror, isoMap, isoInv, hIso, ⟨m0⟩⟩

/-! ## Section 2: Paired-Dihedral + `deepDegs` + `isK1FullForm` Complete Tables (`native_decide`) -/

/-- Extract vertex-index triples from a `PhysWordTri`. -/
def triFacesOfPhys (t : PhysWordTri) : List TriFace :=
  t.faces.toList.map physTriFaceTriple

/-- Shell adjacency degree vector `hShell` read from a `K1` face list. -/
def hShellOfFaces (B K : Nat) (faces : List TriFace) : List Nat :=
  (List.range K).map fun i =>
    let v := B + i
    let nbrs := faces.flatMap fun (a, b, c) =>
      if a == v then [b, c] else if b == v then [a, c] else if c == v then [a, b] else []
    (nbrs.filter (· ≥ B)).eraseDups.length

/-- Sorted deep-vertex degree multiset read from a `K1` face list. -/
def sortedDeepDegsOfFaces (n B K : Nat) (faces : List TriFace) : List Nat :=
  ((List.range (n - B - K)).map fun i =>
    let v := B + K + i
    let nbrs := faces.flatMap fun (a, b, c) =>
      if a == v then [b, c] else if b == v then [a, c] else if c == v then [a, b] else []
    nbrs.eraseDups.length).mergeSort (· ≤ ·)

/-- Central faces shifted down by `B` into `0..(n-B-1)`. -/
def centralFacesOfTri (B : Nat) (faces : List TriFace) : Array TriFace :=
  (faces.filterMap fun (a, b, c) =>
    if B ≤ a && B ≤ b && B ≤ c then some (a - B, b - B, c - B) else none).toArray

/-- Exact unordered-triple check that `faces` contains every `SOO` and `SSO` face of
`k1FullFaces B K (centralFacesOfTri B faces) word`. -/
def sameUnorderedTriB (f g : TriFace) : Bool :=
  let (a, b, c) := f; let (x, y, z) := g
  (a == x && b == y && c == z) || (a == x && b == z && c == y) ||
  (a == y && b == x && c == z) || (a == y && b == z && c == x) ||
  (a == z && b == x && c == y) || (a == z && b == y && c == x)

def isK1FullForm (B K : Nat) (word : List Nat) (faces : List TriFace) : Bool :=
  let full := (k1FullFaces B K (centralFacesOfTri B faces) word).toList
  (full.length == faces.length) &&
  full.all (fun kf => faces.any (sameUnorderedTriB kf)) &&
  faces.all (fun fc => full.any (sameUnorderedTriB fc))

/-- Check that `(hS, w)` maps to `(hS', w')` under a SINGLE **paired** dihedral
element `(s, m)` (fixing the unpaired-`dihWords` bug in `PartitionTree.IsoReductions`). -/
def checkPairedDihMatch (hS w hS' w' : List Nat) : Bool :=
  (hS.length == w.length) &&
  (List.zip (dihWords hS) (dihWords w)).any fun (hs1, w1) => (hs1 == hS') && (w1 == w')

/-- Exact sorted deep-degree multiset for every `sid` in `PhysPart00`, `candB17`, and `K5`. -/
def sidDeepDegsTable : List (Nat × List Nat) :=
  [(311, [5, 6, 6, 7]), (312, [5, 6, 6, 7]), (314, [6, 6, 6, 6]),
   (178, [5, 6, 6, 6]), (183, [5, 6, 6, 6]), (184, [5, 5, 6, 7]),
   (6, [5, 7, 7]), (7, [6, 6, 7]), (33, [6, 6, 6]), (34, [6, 6, 6])]

def expectedDeepDegs (sid : Nat) : List Nat :=
  (sidDeepDegsTable.find? (·.1 == sid)).map (·.2) |>.getD []

/-- Exact `md[70]` (`B = 17`) `PhysLeaf` index set — **BUG FIX**: includes index `6`. -/
def candB17PhysLeafIdxsFixed : List Nat := [5, 6, 7, 8, 9, 12, 13]

/-- **Table 1 (`hPhys7`)**: all `7/7` `PhysPart00` leaves (`206/206` triangulations)
satisfy `nVerts = 30`, `cert.B = expB`, `checkPhysTriEdgeIncidence = true`,
`hShellOfFaces = sk.hShell`, `wordOfFaces = tri.word`, `isK1FullForm = true`, AND
exact `checkPhysTriMatchesK1Faces tri (k1FullFaces expB expK (centralFacesOfTri expB fs) tri.word) = true`. -/
def checkPhysPart00All7PairedK1 : Bool :=
  (PhysPart00.payloads.size == 7) &&
  (physPart00Owners.length == 7) &&
  (List.range 7).all fun j =>
    match physPart00Owners[j]?, PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
    | some (pi, _, expB, expK), some cert =>
      (cert.nTarget == 30) && (cert.B == expB) &&
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        cert.words.toList.all fun tri =>
          let fs := triFacesOfPhys tri
          let cfs := centralFacesOfTri expB fs
          let k1 := k1FullFaces expB expK cfs tri.word
          match findSkelBySid b.skels tri.sid with
          | none => false
          | some sk =>
            (tri.nVerts == 30) && (tri.B == expB) &&
            checkPhysTriEdgeIncidence tri &&
            (hShellOfFaces expB expK fs == sk.hShell.toList) &&
            (wordOfFaces expB expK fs.toArray == tri.word) &&
            isK1FullForm expB expK tri.word fs &&
            checkPhysTriMatchesK1Faces tri k1
    | _, _ => false

theorem physPart00_all7_paired_k1_ok : checkPhysPart00All7PairedK1 = true := by
  native_decide

/-- **Table 2 (`hCand11Find21`)**: all `11/11` `B = 16` candidate bundles match
bijectively (`21/21`, `miss = 0`, incl. `cSS = 1`) against `Frontend.CandidateExit.candidateLeaves`
under **paired** `(hShell, word)` symmetry. -/
def checkCand11All21PairedK1 : Bool :=
  let candHS (lf : CandidateLeaf) : List Nat :=
    let es := lf.edges.toList
    (List.range 10).map fun i =>
      let v := 16 + i
      (es.flatMap fun (a, b) => if a == v then [b] else if b == v then [a] else []).filter (· ≥ 16) |>.length
  let pairs := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .cand then
            ob.sids.flatMap fun sid =>
              match findSkelBySid b.skels sid with
              | none => []
              | some sk => (obPosWords ob).map fun w => (b.dom.cSS, sid, sk.hShell.toList, w)
          else []
  (pairs.length == 21) &&
  pairs.all fun (css, sid, hS, w) =>
    (List.finRange 21).any fun k =>
      let lf := candidateLeaf k
      (lf.cSS == css) && (lf.sid == sid) &&
      checkPairedDihMatch hS w (candHS lf) ((candLeafWord lf).map (· - 1))

theorem cand11_all21_paired_k1_ok : checkCand11All21PairedK1 = true := by
  native_decide

/-- **Table 3 (`hCandB17Exit`, `369/369`)**: all `369/369` `(pt, sid, hShell, word)`
pairs in `md[70]` (`[42, 43, 46]`) match `physLeaf[5, 6, 7, 8, 9, 12, 13]` OR `H[14]`
OR `H[17]` under **paired** `(hShell, word)` + exact `deepDegs` + `isK1FullForm`
(`miss = 0`, fixing the missing `physLeaf[6]`, `H[14]`, and `H[17]`!). -/
def checkCandB17All369PairedK1 : Bool :=
  let b17Phys := candB17PhysLeafIdxsFixed.filterMap fun j =>
    (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)
  let h14 := (globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]
  let h17 := (globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]
  let physOk := (b17Phys.length == 7) && b17Phys.all fun (_, c) =>
    (c.nTarget == 30) && (c.B == 17) && c.words.toList.all fun t =>
      let fs := triFacesOfPhys t
      checkPhysTriEdgeIncidence t && isK1FullForm 17 9 t.word fs &&
      checkPhysTriMatchesK1Faces t (k1FullFaces 17 9 (centralFacesOfTri 17 fs) t.word)
  let hOk := !h14.isEmpty && !h17.isEmpty &&
    (h14.toList ++ h17.toList).all fun c : HermitianCert =>
      (c.n == 30) && decide (upperRadiusQ ≤ c.U) &&
      (c.k1Faces == c.faces) &&
      ((c.B != 17) || isK1FullForm 17 9 c.word.toList c.k1Faces.toList)
  let pairs := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .cand then
            ob.sids.flatMap fun sid =>
              match findSkelBySid b.skels sid with
              | none => []
              | some sk => (obPosWords ob).map fun w => (sid, sk.hShell.toList, w)
          else []
  physOk && hOk && (pairs.length == 369) &&
  pairs.all fun (sid, hS, w) =>
    let dd := expectedDeepDegs sid
    let inPhys := b17Phys.any fun (_, c) => c.words.toList.any fun t =>
      let fs := triFacesOfPhys t
      (t.sid == sid) && (sortedDeepDegsOfFaces 30 17 9 fs == dd) &&
      checkPairedDihMatch hS w (hShellOfFaces 17 9 fs) t.word
    let inH := (h14.toList ++ h17.toList).any fun c : HermitianCert =>
      (c.B == 17) && (c.K == 9) &&
      (sortedDeepDegsOfFaces 30 17 9 c.k1Faces.toList == dd) &&
      checkPairedDihMatch hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList
    inPhys || inH

theorem candB17_all369_paired_k1_ok : checkCandB17All369PairedK1 = true := by
  native_decide

/-- **`md[70]` (`B = 17`) Exclusion** covering all `369/369` pairs:
`PartitionTree.physLeafPayloads[5,6,7,8,9,12,13]` (via `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok`),
`GlobalOracle.hermitianPayloads[14]`, AND `GlobalOracleShared.hermitianPayloads[0]` (`H[17]`,
via `k3Tree_globalOracleAll_shard_native_ok`). -/
theorem candB17_excluded_of_physLeaf5_13_or_H14_H17
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized D hT ha0 hK sh centralTriFaces)
    (hExit :
      (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert)
          (wi : Nat) (_hwi : wi < cert.words.size),
        j ∈ candB17PhysLeafIdxsFixed ∧
        decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
        cert.nTarget = D.m ∧ cert.B = D.B ∧
        checkPhysTriEdgeIncidence
          (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) = true ∧
        checkPhysTriMatchesK1Faces
          (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
          (shiftedK1Faces D hT ha0 hK sh centralTriFaces) = true) ∨
      (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
          (certs : Array HermitianCert) (cert : HermitianCert),
        (i = 14 ∨ i = 17) ∧
        decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
        cert ∈ certs.toList ∧ cert.n = D.m ∧ cert.B = D.B ∧ upperRadiusQ ≤ cert.U ∧
        cert.k1Faces = shiftedK1Faces D hT ha0 hK sh centralTriFaces)) :
    False := by
  rcases hExit with ⟨j, hj, cert, wi, hwi, _, hDec, hN, hB, hInc, hK1⟩ |
      ⟨i, hi, certs, cert, _, hDec, hMem, hN, hB, hU, hFaces⟩
  · have hSumOk := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok j hj
    exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2 D hT ha0 hClean hK sh centralTriFaces
      hCoreR (PartitionTree.physLeafPayloads[j]'hj) hDec hN hB
      DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolFace DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolBnd hSumOk wi hwi hInc hK1
  · exact k5_hermitian_excluded_of_rotatedPatch D hT ha0 hClean hK sh centralTriFaces
      hCoreR i hi certs hDec cert hMem hN hB hU hFaces

/-- **Table 4 (`hK5NineMatch`)**: all `335/335` `(B, K, d, sid, hShell, word)` pairs
across `ptreeK5BundleIdxs = [6,8,27,28,31,34,35,37,38]` match `H[0..17]` or `S[0..2]`
under **paired** `(hShell, word)` + exact `deepDegs` + `isK1FullForm` + `upperRadiusQ ≤ U`
(`miss = 0`). -/
def checkK5NineAll335PairedK1 : Bool :=
  let hEntries := (List.range globalOracleAllHermitianPayloads.size).flatMap fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => []
    | some arr => arr.toList.map fun c =>
        (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), c.k1Faces == c.faces,
         isK1FullForm c.B c.K c.word.toList c.k1Faces.toList,
         hShellOfFaces c.B c.K c.k1Faces.toList,
         sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList,
         c.word.toList)
  let sEntries := (List.range GlobalOracle.schurPayloads.size).flatMap fun i =>
    match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
    | none => []
    | some arr => arr.toList.map fun c =>
        let w := wordOfFaces c.B c.K c.faces
        (c.n, c.B, c.K, decide (upperRadiusQ ≤ c.U), true,
         isK1FullForm c.B c.K w c.faces.toList,
         hShellOfFaces c.B c.K c.faces.toList,
         sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList,
         w)
  let allO := hEntries ++ sEntries
  let allOOk := allO.all fun (n, _, _, uOk, eqOk, k1Ok, _, _, _) =>
    (n == 30) && uOk && eqOk && k1Ok
  let pairs := ptreeK5BundleIdxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .k5 then
            ob.sids.flatMap fun sid =>
              match findSkelBySid b.skels sid with
              | none => []
              | some sk => (obPosWords ob).map fun w => (b.dom.B, b.dom.K, sid, sk.hShell.toList, w)
          else []
  allOOk && (pairs.length == 335) &&
  pairs.all fun (expB, expK, sid, hS, w) =>
    let dd := expectedDeepDegs sid
    allO.any fun (_, oB, oK, _, _, _, ohS, odd, ow) =>
      (oB == expB) && (oK == expK) && (odd == dd) && checkPairedDihMatch hS w ohS ow

theorem k5Nine_all335_paired_k1_ok : checkK5NineAll335PairedK1 = true := by
  native_decide

/-! ## Section 3: Unconditional `d = 3, f = 1` (`K_3`) Reconstruction & Unified Closures -/

/-- Exact combinatorial template checker for a clean `d = 3, f = 1` (`K_3`) central
triangulation whose `hShell` consists of exactly three `4`s and `K - 3` `3`s.
Every face is checked up to **cyclic (orientation-preserving)** rotation so
`d3_f1_centralCore_realized_of_hShell` preserves exact positive orientation (`0 ≤ orient`). -/
def sameCycTriB (f g : TriFace) : Bool :=
  (f == g) || ((f.2.1, f.2.2, f.1) == g) || ((f.2.2, f.1, f.2.1) == g)

def checkD3F1CentralForm (K : Nat) (hS : List Nat) (cFaces : Array TriFace) : Bool :=
  let ps := (List.range K).filter fun i => hS.getD i 0 == 4
  (hS.length == K) &&
  hS.all (fun x => x == 3 || x == 4) &&
  (ps.length == 3) &&
  (cFaces.size == K + 4) &&
  match ps with
  | [p0, p1, p2] =>
    let zOf (i : Nat) : Nat :=
      if p0 ≤ i && i < p1 then K + 0
      else if p1 ≤ i && i < p2 then K + 1
      else K + 2
    let expDDD : TriFace := (K + 0, K + 1, K + 2)
    let expDDS : List TriFace :=
      [(p0, K + 0, K + 2), (p1, K + 1, K + 0), (p2, K + 2, K + 1)]
    let expDSS : List TriFace :=
      (List.range K).map fun i => (i, (i + 1) % K, zOf i)
    let allExp := expDDD :: (expDDS ++ expDSS)
    allExp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) &&
    cFaces.toList.all (fun cf => allExp.any (sameCycTriB cf))
  | _ => false

/-- Check `cFaces` matches the canonical `d = 3, f = 1` oriented complex up to a
cyclic relabeling of the 3 deep vertices `K, K+1, K+2` (exact match for `PhysPart00[3..6]`
and `K5` `pt = 31, 37, 38`!). -/
def checkD3F1CentralFormAnyDeep (K : Nat) (hS : List Nat) (cFaces : Array TriFace) : Bool :=
  let mapD (r : Nat) (u : Nat) : Nat := if u < K then u else K + (u - K + r) % 3
  (List.range 3).any fun r =>
    checkD3F1CentralForm K hS (cFaces.map fun (a, b, c) => (mapD r a, mapD r b, mapD r c))

private lemma d3f1_dir_of_two_deep (D : C30) (f : D.Face) {a b c : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f)) (hc : c ∈ f.val)
    (hca : c ≠ a) (hcb : c ≠ b) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  have ht := positiveTriangle_valid D.normalizedCover f
  have h1' := h1
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1'
  rcases hmem c hc with rfl | rfl | rfl <;>
    rcases h1' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals try exact absurd ha.symm hca
  all_goals try exact absurd hb.symm hcb
  all_goals subst ha hb; unfold directedEdges; ext e; simp; tauto

private lemma d3f1_dir_of_val_pair (D : C30) (f : D.Face) {a b c : Fin D.m}
    (hval : f.val = {a, b, c}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} ∨
    directedEdges (positiveTriangle f) = {(a, c), (c, b), (b, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  have hta := hmem a (by rw [hval]; simp)
  have htb := hmem b (by rw [hval]; simp)
  have htc := hmem c (by rw [hval]; simp)
  rcases hta with ha | ha | ha <;> rcases htb with hb | hb | hb <;> rcases htc with hc | hc | hc
  all_goals try exact absurd (ha.trans hb.symm) hab
  all_goals try exact absurd (hb.trans hc.symm) hbc
  all_goals try exact absurd (hc.trans ha.symm) hca
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · left; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto
  · right; rw [ha, hb, hc]; unfold directedEdges; ext e; simp; tauto

private lemma sameCycTriB_spec {f g : TriFace} (h : sameCycTriB f g = true) :
    g = f ∨ g = (f.2.1, f.2.2, f.1) ∨ g = (f.2.2, f.1, f.2.1) := by
  unfold sameCycTriB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr h3.symm)

private lemma dirSet_cyc {α : Type*} [DecidableEq α] (a b c : α) :
    ({(b, c), (c, a), (a, b)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} ∧
    ({(c, a), (a, b), (b, c)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} :=
  ⟨by ext x; simp; tauto, by ext x; simp; tauto⟩

/-- **Unconditional `d = 3, f = 1` (`K_3`) Central-Core Reconstruction**:
proves `CentralCoreRealized D hT ha0 hK sh cFaces` directly from `deepRing_clean_props`,
requiring ONLY `deepCount D = 3`, `pureShellSites D = ∅`, `(dddFaces D).card = 1`,
and `checkD3F1CentralForm K (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true`
— **zero `deepMap`, `hCentral`, or `hCentralCover` assumption!** -/
theorem d3_f1_centralCore_realized_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3) (hDDD1 : (dddFaces D).card = 1)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (cFaces : Array TriFace)
    (hForm : checkD3F1CentralForm K (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true) :
    CentralCoreRealized D hT ha0 hK sh cFaces := by
  classical
  set hS := (canonicalDihedralHShell D hT ha0 hK sh false).toList
  unfold checkD3F1CentralForm at hForm
  simp only [Bool.and_eq_true, beq_iff_eq] at hForm
  obtain ⟨⟨⟨⟨hSLen, hHS⟩, hPsLen⟩, hCFsz⟩, hMatch⟩ := hForm
  have hPs3 : ∃ p0 p1 p2, (List.range K).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2] := by
    generalize (List.range K).filter (fun i => hS.getD i 0 == 4) = xs at hPsLen
    match xs with
    | [p0, p1, p2] => exact ⟨p0, p1, p2, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hPsLen
  obtain ⟨p0, p1, p2, hPsEq⟩ := hPs3
  rw [hPsEq] at hMatch
  dsimp only at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨hAllExp, hAllCf⟩ := hMatch
  have hPw : [p0, p1, p2].Pairwise (· < ·) := by
    rw [← hPsEq]
    exact (List.pairwise_lt_range (n := K)).filter _
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
  have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
  have hp12 : p1 < p2 := hPw.2.1 p2 rfl
  have hMemPs (x : Nat) (hx : x ∈ [p0, p1, p2]) : x < K ∧ hS.getD x 0 = 4 := by
    rw [← hPsEq, List.mem_filter, List.mem_range, beq_iff_eq] at hx
    exact hx
  have hp0Lt : p0 < K := (hMemPs p0 (by simp)).1
  have hp1Lt : p1 < K := (hMemPs p1 (by simp)).1
  have hp2Lt : p2 < K := (hMemPs p2 (by simp)).1
  have hS_4_iff (i : Nat) (hi : i < K) : hS.getD i 0 = 4 ↔ i = p0 ∨ i = p1 ∨ i = p2 := by
    constructor
    · intro h4
      have : i ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4⟩
      rw [hPsEq] at this; simpa using this
    · rintro (rfl | rfl | rfl)
      · exact (hMemPs i (by simp)).2
      · exact (hMemPs i (by simp)).2
      · exact (hMemPs i (by simp)).2
  have hS_3_or_4 (i : Nat) (hi : i < K) : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 := by
    have hLen : i < hS.length := by rw [hSLen]; exact hi
    have hGet : hS.getD i 0 = hS[i]'hLen := by simp [List.getD, hLen]
    rw [hGet]
    have := List.all_eq_true.mp hHS _ (List.getElem_mem hLen)
    simpa only [Bool.or_eq_true, beq_iff_eq] using this
  obtain ⟨C, hCLen, st, s0, _, hNext, _, hCShell, hVRL, hShRing, hIntDeg, _, _, _⟩ :=
    deepRing_clean_props D hT ha0 hm30 hPureEmpty hClean hK
  have hKPos : 0 < K := by omega
  let idxC (i : Nat) : Fin C.length := ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩
  let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hPVtx (i : Nat) (hi : i < K) :
      P.vertex ⟨i, by omega⟩ = C.vertex (idxC i) := by
    have h1 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨i, hi⟩
    have h2 := hShRing ⟨(sh + i) % K, Nat.mod_lt _ hKPos⟩
    have hLHS : P.vertex ⟨i, by omega⟩ =
        shellRing P ((⟨i, hi⟩ : Fin K).cast hK.symm) := by
      unfold shellRing; exact congrArg P.vertex (Fin.ext rfl)
    rw [hLHS, h1]
    unfold dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only at h2
    rw [h2]; congr 1; apply Fin.ext
    dsimp only [idxC]; rw [hCLen, Nat.add_mod_mod]; congr 1; omega
  have hDegAt (i : Nat) (hi : i < K) :
      3 + (st (idxC i)).ddsF.length = hS.getD i 0 := by
    have hd := hIntDeg (idxC i)
    rw [← hd, ← hPVtx i hi]
    have hArrSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := hSLen
    have hGet : hS.getD i 0 =
        (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 := by
      simp [hS, Array.getD, List.getD, hSLen, hArrSz, hi]
    rw [hGet, ← extractedHShell_rotatePatch_eq D hT ha0 hK sh]
    have hP_lt : i < shellCount D := by omega
    rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D (shellRing P) hP_lt 0]
    unfold shellRing; congr 1
  have hDdsLen (i : Nat) (hi : i < K) :
      (st (idxC i)).ddsF.length = if i = p0 ∨ i = p1 ∨ i = p2 then 1 else 0 := by
    have h1 := hDegAt i hi
    by_cases h4 : i = p0 ∨ i = p1 ∨ i = p2
    · rw [ite_eq_left h4]; have := (hS_4_iff i hi).mpr h4; omega
    · rw [ite_eq_right h4]
      have hne4 : hS.getD i 0 ≠ 4 := fun h => h4 ((hS_4_iff i hi).mp h)
      have h3 := (hS_3_or_4 i hi).resolve_right hne4
      omega
  have hIdxRot (i : Nat) : finRotate C.length (idxC i) = idxC ((i + 1) % K) := by
    apply Fin.ext
    rw [finRotate_val]; dsimp only [idxC]; rw [hCLen, Nat.add_mod_mod, Nat.mod_add_mod]; congr 1
  have hVL_eq_vR (i : Fin C.length) (h0 : (st i).ddsF.length = 0) : (st i).vL = (st i).vR := by
    have h1 : (st i).ddsV.length = 1 := by rw [(st i).hLen, h0]
    match hV : (st i).ddsV with
    | [u] =>
      have hL := (st i).ddsV_head; rw [hV] at hL
      have hR := (st i).ddsV_last; rw [hV] at hR
      exact (Option.some.inj hL).symm.trans (Option.some.inj hR)
    | [] | _ :: _ :: _ => simp [hV] at h1
  have hRunConst (a len : Nat) (hMid : ∀ j, 0 < j → j < len → ¬ (a + j = p0 ∨ a + j = p1 ∨ a + j = p2))
      (hLt : ∀ j ≤ len, a + j < K) :
      ∀ j ≤ len,
        (if j < len then (st (idxC (a + j))).vR = (st (idxC a)).vR else True) ∧
        (if 0 < j then (st (idxC (a + j))).vL = (st (idxC a)).vR else True) := by
    intro j hjle
    induction j with
    | zero => simp
    | succ m ih =>
      have ihm := ih (by omega)
      have hStep := hVRL (idxC (a + m))
      rw [hIdxRot (a + m), Nat.mod_eq_of_lt (by have := hLt (m + 1) hjle; omega)] at hStep
      have hLm : (st (idxC (a + (m + 1)))).vL = (st (idxC a)).vR :=
        hStep.symm.trans (by simpa [Nat.add_assoc, show m < len by omega] using ihm.1)
      refine ⟨?_, by simpa using hLm⟩
      by_cases hml : m + 1 < len
      · simp only [hml, ↓reduceIte]
        have hZ : (st (idxC (a + (m + 1)))).ddsF.length = 0 := by
          rw [hDdsLen _ (hLt (m + 1) hjle), ite_eq_right (hMid (m + 1) (by omega) hml)]
        exact (hVL_eq_vR _ hZ).symm.trans hLm
      · simp [hml]
  have hRun0 := hRunConst p0 (p1 - p0) (fun j h1 h2 => by omega) (fun j hj => by omega)
  have hRun1 := hRunConst p1 (p2 - p1) (fun j h1 h2 => by omega) (fun j hj => by omega)
  have hRun2 (j : Nat) (hj : j ≤ p0 + K - p2) :
      (if j < p0 + K - p2 then (st (idxC ((p2 + j) % K))).vR = (st (idxC p2)).vR else True) ∧
      (if 0 < j then (st (idxC ((p2 + j) % K))).vL = (st (idxC p2)).vR else True) := by
    induction j with
    | zero =>
      refine ⟨by rw [Nat.add_zero, Nat.mod_eq_of_lt hp2Lt]; simp, by simp⟩
    | succ m ih =>
      have ihm := ih (by omega)
      have hAdd1 : ((p2 + m) % K + 1) % K = (p2 + (m + 1)) % K := by
        rw [Nat.mod_add_mod]; congr 1
      have hStep' := hVRL (idxC ((p2 + m) % K))
      rw [hIdxRot ((p2 + m) % K), hAdd1] at hStep'
      have hLm : (st (idxC ((p2 + (m + 1)) % K))).vL = (st (idxC p2)).vR :=
        hStep'.symm.trans (by simpa [Nat.add_assoc, show m < p0 + K - p2 by omega] using ihm.1)
      refine ⟨?_, by simpa using hLm⟩
      by_cases hml : m + 1 < p0 + K - p2
      · simp only [hml, ↓reduceIte]
        have hNot4 : ¬ ((p2 + (m + 1)) % K = p0 ∨ (p2 + (m + 1)) % K = p1 ∨ (p2 + (m + 1)) % K = p2) := by
          by_cases c : p2 + (m + 1) < K
          · rw [Nat.mod_eq_of_lt c]; omega
          · rw [show p2 + (m + 1) = (p2 + (m + 1) - K) + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hZ : (st (idxC ((p2 + (m + 1)) % K))).ddsF.length = 0 := by
          rw [hDdsLen _ (Nat.mod_lt _ hKPos), ite_eq_right hNot4]
        exact (hVL_eq_vR _ hZ).symm.trans hLm
      · simp [hml]
  set w0 := (st (idxC p0)).vR
  set w1 := (st (idxC p1)).vR
  set w2 := (st (idxC p2)).vR
  have hP1L : (st (idxC p1)).vL = w0 := by
    have h := (hRun0 (p1 - p0) le_rfl).2
    rw [ite_eq_left (by omega : 0 < p1 - p0), show p0 + (p1 - p0) = p1 by omega] at h
    exact h
  have hP2L : (st (idxC p2)).vL = w1 := by
    have h := (hRun1 (p2 - p1) le_rfl).2
    rw [ite_eq_left (by omega : 0 < p2 - p1), show p1 + (p2 - p1) = p2 by omega] at h
    exact h
  have hP0L : (st (idxC p0)).vL = w2 := by
    have hMod : (p2 + (p0 + K - p2)) % K = p0 := by
      rw [show p2 + (p0 + K - p2) = p0 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp0Lt]
    have h := (hRun2 (p0 + K - p2) le_rfl).2
    rw [ite_eq_left (by omega : 0 < p0 + K - p2), hMod] at h
    exact h
  have hDdsFace (q : Nat) (hq : q = p0 ∨ q = p1 ∨ q = p2) :
      ∃ f ∈ ddsFaces D,
        directedEdges (positiveTriangle f) =
          {(C.vertex (idxC q), (st (idxC q)).vR),
           ((st (idxC q)).vR, (st (idxC q)).vL),
           ((st (idxC q)).vL, C.vertex (idxC q))} ∧
        (st (idxC q)).vL ≠ (st (idxC q)).vR := by
    have hqLt : q < K := by rcases hq with rfl | rfl | rfl <;> assumption
    let sq := st (idxC q)
    have hLen1 : sq.ddsF.length = 1 := by rw [hDdsLen q hqLt, ite_eq_left hq]
    have hVLen2 : sq.ddsV.length = 2 := by rw [sq.hLen, hLen1]
    obtain ⟨f, hF⟩ := List.length_eq_one_iff.mp hLen1
    have hMem : f ∈ sq.ddsF := by rw [hF]; simp
    have hInc := Finset.mem_inter.mp ((sq.ddsF_iff f).mp hMem)
    have hV01 : sq.ddsV = [sq.vL, sq.vR] := by
      match hV : sq.ddsV with
      | [u, v] =>
        have hu : u = sq.vL := by
          have := sq.ddsV_head; rw [hV] at this; exact Option.some.inj this
        have hv : v = sq.vR := by
          have := sq.ddsV_last; rw [hV] at this; exact Option.some.inj this
        rw [hu, hv]
      | [] | [_] | _ :: _ :: _ :: _ => simp [hV] at hVLen2
    have hFval : f.val = {C.vertex (idxC q), sq.vL, sq.vR} := by
      have hv := sq.ddsF_verts 0 (by omega)
      have hGetF : sq.ddsF[0]'(by omega) = f := by simp [hF]
      have hG0 : sq.ddsV[0]'(by omega) = sq.vL := by simp [hV01]
      have hG1 : sq.ddsV[1]'(by omega) = sq.vR := by simp [hV01]
      rw [hGetF, hG0, hG1] at hv
      exact hv
    have hne : sq.vL ≠ sq.vR := fun e => by
      have hle : f.val.card ≤ 2 := by
        rw [hFval, e]
        calc ({C.vertex (idxC q), sq.vR, sq.vR} : Finset _).card
            = ({C.vertex (idxC q), sq.vR} : Finset _).card := by congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      have := f.card; omega
    have hSL : C.vertex (idxC q) ≠ sq.vL := fun e =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) sq.vL_mem
    have hSR : C.vertex (idxC q) ≠ sq.vR := fun e =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (e ▸ hCShell _) sq.vR_mem
    have hfIn_dir' : (C.vertex (idxC q), sq.vL) ∈ directedEdges (positiveTriangle sq.fIn) := by
      have hneLP : sq.vL ≠ sq.sPrev := fun he => by
        have hle : sq.fIn.val.card ≤ 2 := by
          rw [sq.fIn_val, he]
          calc ({sq.sPrev, sq.sPrev, C.vertex (idxC q)} : Finset _).card
              = ({sq.sPrev, C.vertex (idxC q)} : Finset _).card := by congr 1; ext x; simp
            _ ≤ 2 := Finset.card_le_two
        have := sq.fIn.card; omega
      have hdIn := d3f1_dir_of_two_deep D sq.fIn sq.fIn_dir (by rw [sq.fIn_val]; simp)
        hneLP hSL.symm
      rw [hdIn]; simp
    have hd : directedEdges (positiveTriangle f) =
        {(C.vertex (idxC q), sq.vR), (sq.vR, sq.vL), (sq.vL, C.vertex (idxC q))} := by
      rcases d3f1_dir_of_val_pair D f hFval hSL hne hSR.symm with h | h
      · exfalso
        have hEqF := directed_edge_unique D.normalizedCover f sq.fIn (C.vertex (idxC q), sq.vL)
          (by rw [h]; simp) hfIn_dir'
        have hC2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hInc.2).2
        have hC1 : (sq.fIn.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp sq.fIn_dss).2
        rw [hEqF] at hC2; omega
      · exact h
    exact ⟨f, hInc.2, hd, hne⟩
  obtain ⟨fD0, hfD0, hdD0, hne20⟩ := hDdsFace p0 (Or.inl rfl)
  obtain ⟨fD1, hfD1, hdD1, hne01⟩ := hDdsFace p1 (Or.inr (Or.inl rfl))
  obtain ⟨fD2, hfD2, hdD2, hne12⟩ := hDdsFace p2 (Or.inr (Or.inr rfl))
  rw [hP0L] at hdD0 hne20; rw [hP1L] at hdD1 hne01; rw [hP2L] at hdD2 hne12
  have hw0Mem : w0 ∈ DeepSites D := (st (idxC p0)).vR_mem
  have hw1Mem : w1 ∈ DeepSites D := (st (idxC p1)).vR_mem
  have hw2Mem : w2 ∈ DeepSites D := (st (idxC p2)).vR_mem
  have hDeepEq : ({w0, w1, w2} : Finset (Fin D.m)) = DeepSites D :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3]
        have h12 : w1 ≠ w2 := hne12
        have h01 : w0 ≠ w1 := hne01
        have h02 : w0 ≠ w2 := hne20.symm
        rw [Finset.card_insert_of_notMem (by
              intro hm; rcases Finset.mem_insert.mp hm with hEq | hm'
              · exact h01 hEq
              · exact h02 (Finset.mem_singleton.mp hm')),
            Finset.card_insert_of_notMem (by
              intro hm; exact h12 (Finset.mem_singleton.mp hm)),
            Finset.card_singleton])
  -- Identify unique `ddd` face `fDDD` and prove its exact orientation `(w0, w1, w2)`.
  obtain ⟨fDDD, hfDDDEq⟩ := Finset.card_eq_one.mp hDDD1
  have hfDDDMem : fDDD ∈ dddFaces D := by rw [hfDDDEq]; simp
  have hfDDDVal : fDDD.val = {w0, w1, w2} := by
    have hSub : fDDD.val ⊆ DeepSites D := (mem_dddFaces_iff D fDDD).mp hfDDDMem
    have hEq : fDDD.val = DeepSites D :=
      Finset.eq_of_subset_of_card_le hSub (by rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3, fDDD.card])
    exact hEq.trans hDeepEq.symm
  have hfDDD_dir : directedEdges (positiveTriangle fDDD) = {(w0, w1), (w1, w2), (w2, w0)} := by
    rcases d3f1_dir_of_val_pair D fDDD hfDDDVal hne01 hne12 hne20 with h | h
    · exact h
    · exfalso
      have hEqF := directed_edge_unique D.normalizedCover fDDD fD0 (w0, w2)
        (by rw [h]; exact Finset.mem_insert_self _ _)
        (by rw [hdD0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hC2 : (fD0.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hfD0).2
      have hC3 : (fDDD.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hfDDDMem).2
      rw [hEqF] at hC3; omega
  -- Build `deepMap: Fin (deepCount D) ≃ {v // v ∈ DeepSites D}` sending `0↦w0, 1↦w1, 2↦w2`
  let zFn : Fin 3 → Fin D.m := fun r => match r.val with | 0 => w0 | 1 => w1 | _ => w2
  have hzMem (r : Fin 3) : zFn r ∈ DeepSites D := by
    fin_cases r <;> assumption
  have hzInj : Function.Injective zFn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [zFn] at hab ⊢
    all_goals first | exact absurd hab hne01 | exact absurd hab hne01.symm |
      exact absurd hab hne12 | exact absurd hab hne12.symm |
      exact absurd hab hne20 | exact absurd hab hne20.symm
  let deepMap3 : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    Equiv.ofBijective (fun r => ⟨zFn r, hzMem r⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => hzInj (congrArg Subtype.val h), by
          rw [Fintype.card_coe, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hD3]; exact (Fintype.card_fin 3).symm⟩)
  let deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    (finCongr hD3).trans deepMap3
  let rot := (supIdx P ⟨P.size - 1, by
    have := centralPatch_size_pos D hT P; omega⟩).val
  let vK1 := k1VertexEquiv D P deepMap rot
  have hM30 : D.B + K + 3 = D.m := by
    have hSD := site_decomposition D; rw [hK, hD3] at hSD; omega
  have hVK1_sh (i : Nat) (hi : i < K) :
      vK1 ⟨D.B + i, by omega⟩ = C.vertex (idxC i) := by
    have h1 := k1VertexEquiv_shell D P deepMap rot ⟨i, by rw [hPeq]; exact hi⟩ (by omega)
    exact h1.trans (hPVtx i hi)
  have hVK1_dp (r : Nat) (hr : r < 3) :
      vK1 ⟨D.B + (K + r), by omega⟩ = zFn ⟨r, hr⟩ := by
    have hrD : r < deepCount D := by rw [hD3]; exact hr
    have h1 := k1VertexEquiv_deep D P deepMap rot ⟨r, hrD⟩ (by omega)
    have hEqIdx : (⟨D.B + P.size + r, by omega⟩ : Fin D.m) = ⟨D.B + (K + r), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hEqIdx] at h1
    exact h1
  have hVR_at (i : Nat) (hi : i < K) :
      (st (idxC i)).vR =
        zFn ⟨if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2, by
          split_ifs <;> decide⟩ := by
    by_cases c0 : p0 ≤ i ∧ i < p1
    · have h := (hRun0 (i - p0) (by omega)).1
      rw [ite_eq_left (by omega : i - p0 < p1 - p0), show p0 + (i - p0) = i by omega] at h
      have hIdx : (⟨if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2,
          by split_ifs; decide⟩ : Fin 3) = ⟨0, by decide⟩ :=
        Fin.ext (by dsimp only; rw [ite_eq_left c0])
      rw [hIdx]; exact h
    · by_cases c1 : p1 ≤ i ∧ i < p2
      · have h := (hRun1 (i - p1) (by omega)).1
        rw [ite_eq_left (by omega : i - p1 < p2 - p1), show p1 + (i - p1) = i by omega] at h
        have hIdx : (⟨if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2,
            by split_ifs; decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
          Fin.ext (by dsimp only; rw [ite_eq_right c0, ite_eq_left c1])
        rw [hIdx]; exact h
      · let jj := (i + K - p2) % K
        have hjjLt : jj < p0 + K - p2 := by
          dsimp only [jj]
          by_cases hge : p2 ≤ i
          · rw [show i + K - p2 = (i - p2) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hModI : (p2 + jj) % K = i := by
          dsimp only [jj]; rw [Nat.add_mod_mod,
            show p2 + (i + K - p2) = i + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have h := (hRun2 jj (by omega)).1
        rw [ite_eq_left hjjLt, hModI] at h
        have hIdx : (⟨if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2,
            by split_ifs; decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
          Fin.ext (by dsimp only; rw [ite_eq_right c0, ite_eq_right c1])
        rw [hIdx]; exact h
  have hDSS_cent (f : D.Face) (hf : f ∈ dssFaces D) : f ∈ centralFaces D := by
    have hCard1 := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
    by_cases hzv : z = v
    · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
    · have hSub := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
          (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
      rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hSub
  have hDDS_cent (f : D.Face) (hf : f ∈ ddsFaces D) : f ∈ centralFaces D := by
    have hCard2 := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
    by_cases hzv : z = v
    · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
    · have hSub := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
          (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
      rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hSub
  let zOf (i : Nat) : Nat :=
    if p0 ≤ i && i < p1 then K + 0 else if p1 ≤ i && i < p2 then K + 1 else K + 2
  let expDDD : TriFace := (K + 0, K + 1, K + 2)
  let expDDS : List TriFace :=
    [(p0, K + 0, K + 2), (p1, K + 1, K + 0), (p2, K + 2, K + 1)]
  let expDSS : List TriFace := (List.range K).map fun i => (i, (i + 1) % K, zOf i)
  let allExp := expDDD :: (expDDS ++ expDSS)
  have hExpDir : ∀ ef ∈ allExp,
      ∃ (ha : D.B + ef.1 < D.m) (hb : D.B + ef.2.1 < D.m) (hc : D.B + ef.2.2 < D.m)
        (df : D.Face), df ∈ centralFaces D ∧
        directedEdges (positiveTriangle df) =
          {(vK1 ⟨D.B + ef.1, ha⟩, vK1 ⟨D.B + ef.2.1, hb⟩),
           (vK1 ⟨D.B + ef.2.1, hb⟩, vK1 ⟨D.B + ef.2.2, hc⟩),
           (vK1 ⟨D.B + ef.2.2, hc⟩, vK1 ⟨D.B + ef.1, ha⟩)} := by
    intro ef hef
    rcases List.mem_cons.mp hef with rfl | hRest
    · refine ⟨by dsimp [expDDD]; omega, by dsimp [expDDD]; omega, by dsimp [expDDD]; omega, fDDD,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_dddFaces_iff D fDDD).mp hfDDDMem).trans (DeepSites_subset_interior D)⟩, ?_⟩
      change directedEdges (positiveTriangle fDDD) =
        {(vK1 ⟨D.B + (K + 0), _⟩, vK1 ⟨D.B + (K + 1), _⟩),
         (vK1 ⟨D.B + (K + 1), _⟩, vK1 ⟨D.B + (K + 2), _⟩),
         (vK1 ⟨D.B + (K + 2), _⟩, vK1 ⟨D.B + (K + 0), _⟩)}
      rw [hVK1_dp 0 (by decide), hVK1_dp 1 (by decide), hVK1_dp 2 (by decide)]
      exact hfDDD_dir
    · rcases List.mem_append.mp hRest with hD | hS'
      · simp only [expDDS, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD0, hDDS_cent fD0 hfD0, ?_⟩
          rw [hVK1_sh p0 hp0Lt, hVK1_dp 0 (by decide), hVK1_dp 2 (by decide)]; exact hdD0
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD1, hDDS_cent fD1 hfD1, ?_⟩
          rw [hVK1_sh p1 hp1Lt, hVK1_dp 1 (by decide), hVK1_dp 0 (by decide)]; exact hdD1
        · refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fD2, hDDS_cent fD2 hfD2, ?_⟩
          rw [hVK1_sh p2 hp2Lt, hVK1_dp 2 (by decide), hVK1_dp 1 (by decide)]; exact hdD2
      · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hS'
        have hi : i < K := List.mem_range.mp hiR
        have hni : (i + 1) % K < K := Nat.mod_lt _ hKPos
        have hzi : zOf i = K + (if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2) := by
          dsimp only [zOf]; by_cases c0 : p0 ≤ i ∧ i < p1
          · simp [c0]
          · by_cases c1 : p1 ≤ i ∧ i < p2 <;> simp [c0, c1]
        have hzLt : D.B + zOf i < D.m := by rw [hzi]; split_ifs <;> omega
        refine ⟨by dsimp only; omega, by dsimp only; omega, hzLt, (st (idxC i)).fOut, hDSS_cent _ (st (idxC i)).fOut_dss, ?_⟩
        have hfO := (st (idxC i)).fOut_dir
        have hNxt : (st (idxC i)).sNext = C.vertex (idxC ((i + 1) % K)) :=
          (hNext (idxC i)).symm.trans (congrArg C.vertex (hIdxRot i))
        have hVal := (st (idxC i)).fOut_val
        rw [hNxt] at hfO hVal
        have hd := d3f1_dir_of_two_deep D (st (idxC i)).fOut (c := (st (idxC i)).vR) hfO
          (by rw [hVal]; exact Finset.mem_insert_self _ _)
          (fun e => by
            have hS := hCShell (idxC i)
            rw [← e] at hS
            exact Finset.disjoint_left.mp (disjoint_shell_deep D) hS (st (idxC i)).vR_mem)
          (fun e => by
            have hS := hCShell (idxC ((i + 1) % K))
            rw [← e] at hS
            exact Finset.disjoint_left.mp (disjoint_shell_deep D) hS (st (idxC i)).vR_mem)
        have hzEq : vK1 ⟨D.B + zOf i, hzLt⟩ = (st (idxC i)).vR := by
          rw [hVR_at i hi]
          have hFin : (⟨D.B + zOf i, hzLt⟩ : Fin D.m) =
              ⟨D.B + (K + if p0 ≤ i ∧ i < p1 then 0 else if p1 ≤ i ∧ i < p2 then 1 else 2),
                by split_ifs <;> omega⟩ := Fin.ext (by dsimp only; rw [hzi])
          rw [hFin]
          exact hVK1_dp _ (by split_ifs <;> decide)
        change directedEdges (positiveTriangle (st (idxC i)).fOut) =
          {(vK1 ⟨D.B + i, _⟩, vK1 ⟨D.B + (i + 1) % K, _⟩),
           (vK1 ⟨D.B + (i + 1) % K, _⟩, vK1 ⟨D.B + zOf i, _⟩),
           (vK1 ⟨D.B + zOf i, _⟩, vK1 ⟨D.B + i, _⟩)}
        rw [hVK1_sh i hi, hVK1_sh ((i + 1) % K) hni, hzEq]; exact hd
  have hAllCf' : cFaces.toList.all (fun cf => allExp.any (sameCycTriB cf)) = true := by
    have hEq := show allExp = (K + 0, K + 1, K + 2) ::
        ([(p0, K + 0, K + 2), (p1, K + 1, K + 0), (p2, K + 2, K + 1)] ++
          (List.range K).map fun i => (i, (i + 1) % K,
            if decide (p0 ≤ i) = true ∧ decide (i < p1) = true then K + 0
            else if decide (p1 ≤ i) = true ∧ decide (i < p2) = true then K + 1 else K + 2)) by
      dsimp only [allExp, expDDD, expDDS, expDSS, zOf]
      congr 1; congr 1; apply List.map_congr_left; intro i _
      simp [Bool.and_eq_true]
    rw [hEq]; exact hAllCf
  have hAllExp' : allExp.all (fun ef => cFaces.toList.any (sameCycTriB ef)) = true := by
    have hEq := show allExp = (K + 0, K + 1, K + 2) ::
        ([(p0, K + 0, K + 2), (p1, K + 1, K + 0), (p2, K + 2, K + 1)] ++
          (List.range K).map fun i => (i, (i + 1) % K,
            if decide (p0 ≤ i) = true ∧ decide (i < p1) = true then K + 0
            else if decide (p1 ≤ i) = true ∧ decide (i < p2) = true then K + 1 else K + 2)) by
      dsimp only [allExp, expDDD, expDDS, expDSS, zOf]
      congr 1; congr 1; apply List.map_congr_left; intro i _
      simp [Bool.and_eq_true]
    rw [hEq]; exact hAllExp
  -- Match `cFaces` directly against `allExp`
  have hCfDir : ∀ cf ∈ cFaces.toList,
      ∃ (ha : D.B + cf.1 < D.m) (hb : D.B + cf.2.1 < D.m) (hc : D.B + cf.2.2 < D.m)
        (df : D.Face), df ∈ centralFaces D ∧
        directedEdges (positiveTriangle df) =
          {(vK1 ⟨D.B + cf.1, ha⟩, vK1 ⟨D.B + cf.2.1, hb⟩),
           (vK1 ⟨D.B + cf.2.1, hb⟩, vK1 ⟨D.B + cf.2.2, hc⟩),
           (vK1 ⟨D.B + cf.2.2, hc⟩, vK1 ⟨D.B + cf.1, ha⟩)} := by
    intro cf hcf
    obtain ⟨ef, hef, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hAllCf' cf hcf)
    obtain ⟨ha, hb, hc, df, hdf, hd⟩ := hExpDir ef hef
    rcases sameCycTriB_spec hcyc with h | h | h
    · subst h; exact ⟨ha, hb, hc, df, hdf, hd⟩
    · subst h; exact ⟨hc, ha, hb, df, hdf, hd.trans (dirSet_cyc _ _ _).2.symm⟩
    · subst h; exact ⟨hb, hc, ha, df, hdf, hd.trans (dirSet_cyc _ _ _).1.symm⟩
  have hCentCard : (centralFaces D).card = K + 4 := by
    have hCC := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0)
      (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
    omega
  have hFwd : ∀ f ∈ cFaces.toList,
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧ vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ DiskCovering.Geometry.Rod.orient
            (D.center (vK1 ⟨D.B + f.1, ha⟩))
            (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
            (D.center (vK1 ⟨D.B + f.2.2, hc⟩)) := by
    intro f hf ha hb hc
    obtain ⟨_, _, _, df, _, hd⟩ := hCfDir f hf
    obtain ⟨_, _, ha1, hb1, hab1, _, _, _⟩ :=
      directed_edge_owners D.normalizedCover df (by rw [hd]; exact Finset.mem_insert_self _ _)
    obtain ⟨_, _, _, hc2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover df
      (by rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact ⟨df, ha1, hb1, hc2, (orient_pos_of_directedEdges_eq D df hab1 hd).le⟩
  have hAllExpLen : allExp.length = K + 4 := by
    simp [allExp, expDDS, expDSS]
  let cntD (t : TriFace) : Nat :=
    (if K ≤ t.1 then 1 else 0) + (if K ≤ t.2.1 then 1 else 0) + (if K ≤ t.2.2 then 1 else 0)
  have hZ_ge (x : Nat) : K ≤ zOf x := by dsimp [zOf]; split_ifs <;> omega
  have hCntInv (g h : TriFace) (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h) :
      cntD g = cntD h := by
    rcases hr with rfl | rfl | rfl <;> dsimp [cntD] <;> omega
  have hFst3 (g h : TriFace) (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h)
      (h1 : g.1 < K) (h2 : g.2.1 < K) (h3 : K ≤ g.2.2)
      (k1 : h.1 < K) (k2 : h.2.1 < K) (k3 : K ≤ h.2.2) : g.1 = h.1 := by
    rcases hr with he | he | he
    · exact congrArg Prod.fst he
    · have := congrArg (fun t : TriFace => t.2.2) he; dsimp only at this; omega
    · have := congrArg Prod.fst he; dsimp only at this; omega
  have hFst1 (g h : TriFace) (hr : g = h ∨ (g.2.1, g.2.2, g.1) = h ∨ (g.2.2, g.1, g.2.1) = h)
      (h1 : g.1 < K) (h2 : K ≤ g.2.1) (h3 : K ≤ g.2.2)
      (k1 : h.1 < K) (k2 : K ≤ h.2.1) (k3 : K ≤ h.2.2) : g.1 = h.1 := by
    rcases hr with he | he | he
    · exact congrArg Prod.fst he
    · have := congrArg Prod.fst he; dsimp only at this; omega
    · have := congrArg Prod.fst he; dsimp only at this; omega
  have hGetExp (k : Nat) (hk : k < allExp.length) :
      (k = 0 ∧ allExp[k]'hk = expDDD ∧ cntD (allExp[k]'hk) = 3) ∨
      (1 ≤ k ∧ k ≤ 3 ∧
        (let t := allExp[k]'hk; t.1 < K ∧ K ≤ t.2.1 ∧ K ≤ t.2.2 ∧ cntD t = 2 ∧
          t.1 = if k = 1 then p0 else if k = 2 then p1 else p2)) ∨
      (4 ≤ k ∧ k - 4 < K ∧
        (let t := allExp[k]'hk; t.1 < K ∧ t.2.1 < K ∧ K ≤ t.2.2 ∧ cntD t = 1 ∧ t.1 = k - 4)) := by
    rcases k with _ | _ | _ | _ | m
    · left; refine ⟨rfl, rfl, ?_⟩; dsimp [allExp, expDDD, cntD]; split_ifs <;> omega
    · right; left; exact ⟨by omega, by omega, hp0Lt, by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS, cntD]; split_ifs <;> omega, rfl⟩
    · right; left; exact ⟨by omega, by omega, hp1Lt, by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS, cntD]; split_ifs <;> omega, rfl⟩
    · right; left; exact ⟨by omega, by omega, hp2Lt, by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS]; omega,
        by dsimp [allExp, expDDS, cntD]; split_ifs <;> omega, rfl⟩
    · right; right
      have hm : m < K := by simp [allExp, expDDS, expDSS] at hk; omega
      have hEq : allExp[m + 4]'hk = (m, (m + 1) % K, zOf m) := by
        simp [allExp, expDDS, expDSS]
      refine ⟨by omega, hm, ?_⟩
      rw [hEq]; dsimp only
      have hzm := hZ_ge m
      have hM := Nat.mod_lt (m + 1) hKPos
      exact ⟨hm, hM, hzm, by dsimp [cntD]; split_ifs <;> omega, rfl⟩
  have hAllExpNoCyc : ∀ (i j : Fin allExp.length),
      (allExp[i.val]'i.isLt = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.1, (allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1) = allExp[j.val]'j.isLt ∨
        ((allExp[i.val]'i.isLt).2.2, (allExp[i.val]'i.isLt).1, (allExp[i.val]'i.isLt).2.1) = allExp[j.val]'j.isLt) →
      i = j := by
    intro i j hRel
    have hCE := hCntInv _ _ hRel
    rcases hGetExp i.val i.isLt with ⟨hi0, _, hc1⟩ | ⟨hi1, hi3, a1, a2, a3, hc1, ap⟩ | ⟨hi4, _, a1, a2, a3, hc1, ap⟩ <;>
      rcases hGetExp j.val j.isLt with ⟨hj0, _, hc2⟩ | ⟨hj1, hj3, b1, b2, b3, hc2, bp⟩ | ⟨hj4, _, b1, b2, b3, hc2, bp⟩
    · exact Fin.ext (hi0.trans hj0.symm)
    · omega
    · omega
    · omega
    · have hE := hFst1 _ _ hRel a1 a2 a3 b1 b2 b3
      rw [ap, bp] at hE
      apply Fin.ext; split_ifs at hE <;> omega
    · omega
    · omega
    · omega
    · have hE := hFst3 _ _ hRel a1 a2 a3 b1 b2 b3
      rw [ap, bp] at hE
      exact Fin.ext (by omega)
  have ⟨_, hCovExp⟩ := k1_central_of_directed_bij D P deepMap rot allExp.toArray
    (fun g hg => hExpDir g (by simpa using hg))
    (fun i j h => by
      have := hAllExpNoCyc ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
        (by simpa using h)
      exact Fin.ext (congrArg Fin.val this))
    (by simpa [hCentCard] using hAllExpLen)
  refine ⟨⟨deepMap, hFwd, fun df hdf => ?_⟩⟩
  obtain ⟨ef, hef, ha, hb, hc, hdfVal⟩ := hCovExp df hdf
  have hef' : ef ∈ allExp := by simpa only [List.mem_toArray] using hef
  obtain ⟨cf, hcf, hcyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hAllExp' ef hef')
  rcases sameCycTriB_spec hcyc with h | h | h
  · exact ⟨cf, hcf, by simp only [h]; exact ha, by simp only [h]; exact hb,
      by simp only [h]; exact hc, by simp only [h]; exact hdfVal⟩
  · exact ⟨cf, hcf, by simp only [h]; exact hb, by simp only [h]; exact hc,
      by simp only [h]; exact ha, by
        simp only [h]; rw [hdfVal]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl⟩
  · exact ⟨cf, hcf, by simp only [h]; exact hc, by simp only [h]; exact ha,
      by simp only [h]; exact hb, by
        simp only [h]; rw [hdfVal]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)⟩

/-! ## Section 4: Master Real-Cover Closure Theorems for All 4 Gaps -/

/-- **obligation (`hPhys7`, all `7/7` `PhysPart00` leaves / `206/206` triangulations)**:
given a cover `D` matching `(ptIdx, lid) ∈ physPart00OwnerPairs`, once `D':= optReflectCover mir D`
aligns with the unique matched `tri ∈ PhysPart00[j].words` at cyclic shift `sh`, closes `False`
unconditionally via `physLeaf_onlineSum_excluded_of_rotatedPatch`. -/
theorem physPart00_all7_excluded_of_core_iso
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : SkelMeta} {word : List Nat}
    (hwin : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hSkMem : skMeta ∈ b.skels.toList)
    (hIso : ∀ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert) (tri : PhysWordTri),
      decodePhysLeafBundleFromPayload
        (PhysPart00.payloads[j]'(by
          rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert →
      tri ∈ cert.words.toList → tri.sid = skMeta.sid → tri.word = word →
      ∃ (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = b.dom.K),
        CentralCoreRealized (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh
          (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) ∧
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false = tri.word) :
    False := by
  obtain ⟨j, hj7, cert, tri, hCert, hN, hCB, hTriMem, hSid, hWord, hInc⟩ :=
    physPart00_all7_find_tri hPtLt hOwn hPtDec hVal hobMem hkind hwin hSkMem
  obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
  have hwiSz : wi < cert.words.size := by simpa using hwiLt
  have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
    exact (Array.getElem_toList hwiSz).symm.trans hwiEq
  obtain ⟨mir, sh, hK, hCoreR, hWordEq⟩ := hIso j hj7 cert tri hCert hTriMem hSid hWord
  have hK1Ok : checkPhysTriMatchesK1Faces tri
      (shiftedK1Faces (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh
        (centralFacesOfTri b.dom.B (triFacesOfPhys tri))) = true := by
    unfold shiftedK1Faces
    rw [optReflectCover_B, hB, hWordEq]
    have hTab := physPart00_all7_paired_k1_ok
    unfold checkPhysPart00All7PairedK1 at hTab
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hTab
    have hAt := hTab.2 j hj7
    have hSzP : j < PhysPart00.payloads.size := by
      rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
    rw [Array.getElem?_eq_getElem hSzP] at hAt
    cases hOw : physPart00Owners[j]? with
    | none => rw [hOw] at hAt; cases hAt
    | some tuple =>
      rcases tuple with ⟨pi', lid', expB, expK⟩
      rw [hOw, Option.bind_some, hCert] at hAt; dsimp only at hAt
      cases hPtOpt : PartitionTree.ptreePayloads[pi']? with
      | none => rw [hPtOpt] at hAt; simp at hAt
      | some pPayload =>
        rw [hPtOpt] at hAt; dsimp only [Option.bind] at hAt
        cases hP' : decodePartitionTreeBundleFromPayload pPayload with
      | none => simp [hP'] at hAt
      | some b' =>
        rw [hP'] at hAt
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hAt
        have hTriRow := hAt.2 tri hTriMem
        cases hSkF : findSkelBySid b'.skels tri.sid with
        | none => rw [hSkF] at hTriRow; cases hTriRow
        | some sk' =>
          rw [hSkF] at hTriRow
          simp only [Bool.and_eq_true, beq_iff_eq] at hTriRow
          have hExpB : expB = b.dom.B := hAt.1.2.symm.trans hCB
          have hExpK : expK = b.dom.K := by
            have hWLen := (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation_props hwin).2.1
            have hSumLen : (wordOfFaces expB expK (triFacesOfPhys tri).toArray).length = expK := by
              simp [wordOfFaces]
            have hWEq : wordOfFaces expB expK (triFacesOfPhys tri).toArray = tri.word := hTriRow.1.1.2
            rw [← hSumLen, hWEq, hWord, hWLen]
          simpa only [hExpB, hExpK] using hTriRow.2
  have hSzP : j < PhysPart00.payloads.size := by
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
  exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
    hK sh (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) hCoreR
    (PhysPart00.payloads[j]'hSzP) hCert
    (by rw [optReflectCover_m, hM]; exact hN)
    (by rw [optReflectCover_B, hB]; exact hCB)
    (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).1
    (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).2
    (DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_default7_all j hj7)
    wi hwiSz (hTriGet.symm ▸ hInc) (hTriGet.symm ▸ hK1Ok)

/-- **obligation Unconditional `d = 3, f = 1` (`K_3`) Specialization** (`j = 3, 4, 5, 6`,
`157/206` `PhysPart00` triangulations — **no `CentralCoreRealized` / `deepMap` premise**!):
only needs `(mir, sh)` aligning `hShell` and `word` to `tri`. -/
theorem physPart00_d3f1_excluded_unconditional
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30) (hPure : pureShellSites D = ∅)
    (hD3 : deepCount D = 3) (hDDD1 : (dddFaces D).card = 1)
    {j : Nat} (hj7 : j < 7) {cert : PhysLeafCert}
    (hCert : decodePhysLeafBundleFromPayload
      (PhysPart00.payloads[j]'(by
        rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert)
    (hN : cert.nTarget = 30) (hB : cert.B = D.B)
    {wi : Nat} (hwi : wi < cert.words.size)
    (hInc : checkPhysTriEdgeIncidence
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) = true)
    (mir : Bool) (sh : Nat) {K : Nat} (hK : shellCount (optReflectCover mir D) = K)
    (hPure' : pureShellSites (optReflectCover mir D) = ∅)
    (hDDD1' : (dddFaces (optReflectCover mir D)).card = 1)
    (hWordEq : canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false =
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).word)
    (hForm : checkD3F1CentralForm K
      (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh false).toList
      (centralFacesOfTri D.B
        (triFacesOfPhys (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩))) = true)
    (hK1Form : isK1FullForm D.B K
      (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).word
      (triFacesOfPhys (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)) = true) :
    False := by
  let _ := hPure; let _ := hDDD1
  set tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
  have hCoreR := d3_f1_centralCore_realized_of_hShell
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    ((optReflectCover_m mir D).trans hM) hPure'
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
    ((optReflectCover_deepCount mir D).trans hD3) hDDD1' hK sh
    (centralFacesOfTri D.B (triFacesOfPhys tri)) hForm
  have hK1Match : checkPhysTriMatchesK1Faces tri
      (shiftedK1Faces (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh
        (centralFacesOfTri D.B (triFacesOfPhys tri))) = true := by
    unfold shiftedK1Faces
    rw [optReflectCover_B, hWordEq]
    unfold isK1FullForm at hK1Form
    simp only [Bool.and_eq_true] at hK1Form
    unfold checkPhysTriMatchesK1Faces
    refine List.all_eq_true.mpr fun kf hkf => ?_
    obtain ⟨g, hgMem, hSame⟩ := List.any_eq_true.mp (List.all_eq_true.mp hK1Form.1.2 kf hkf)
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hgMem
    have hidxSz : idx < tri.faces.size := by simpa [triFacesOfPhys] using hidxLt
    refine List.any_eq_true.mpr ⟨tri.faces[idx]'hidxSz, Array.getElem_mem_toList hidxSz, ?_⟩
    have hSz3 := ((checkPhysTriEdgeIncidence_props hInc).2.2.2.2.2.1 _ (Array.getElem_mem_toList hidxSz)).1
    simp only [Bool.and_eq_true, beq_iff_eq, hSz3, true_and]
    have hEqTri : (triFacesOfPhys tri)[idx]'hidxLt = physTriFaceTriple (tri.faces[idx]'hidxSz) := by
      simp [triFacesOfPhys]
    rw [hEqTri] at hSame
    have hSymTri : ∀ x y : TriFace, sameUnorderedTriB x y = true →
        DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.sameUnorderedTriple y x = true := by
      rintro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ h
      unfold sameUnorderedTriB at h
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.sameUnorderedTriple
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rcases h with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
        ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;> simp
    exact hSymTri kf (physTriFaceTriple (tri.faces[idx]'hidxSz)) hSame
  have hSzP : j < PhysPart00.payloads.size := by
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
  exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
    hK sh (centralFacesOfTri D.B (triFacesOfPhys tri)) hCoreR
    (PhysPart00.payloads[j]'hSzP) hCert
    (by rw [optReflectCover_m, hM]; exact hN)
    (by rw [optReflectCover_B]; exact hB)
    (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).1
    (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeafTolDefault7 j).2
    (DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_default7_all j hj7)
    wi hwi hInc hK1Match

/-- **obligation (`hCand11Find21`, `21/21` `FAM_07` leaves)**:
direct paired-dihedral lookup + exclusion on `D':= optReflectCover mir D` (both `cSS = 0`
and `cSS = 1`!). -/
theorem cand11_all21_excluded_of_core_iso
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30) (hB : D.B = 16)
    (mir : Bool) (sh : Nat) (hK : shellCount (optReflectCover mir D) = 10)
    (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh centralTriFaces)
    (k : Fin 21) (candShift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk : checkFacesEdgesInCandidateLeafIso k
      (shiftedK1Faces (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh centralTriFaces)
      candShift isoMap isoInv = true) :
    False :=
  cand11_excluded_of_rotatedPatch
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
    ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB)
    hK sh centralTriFaces hCoreR k candShift isoMap isoInv hEdgesOk

/-- **`hCandB17Exit` (`369/369` `md[70]`)**:
routes every `(ptIdx ∈ [42,43,46], sid, hShell, word)` pair to a verified
`physLeaf[5,6,7,8,9,12,13]` OR `H[14]` OR `H[17]` entry with **paired** `(hShell, word)`,
exact `deepDegs`, and `isK1FullForm = true` (`miss = 0`). -/
theorem candB17_all369_find_paired
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    {sid : Nat} (hSidMem : sid ∈ ob.sids)
    {sk : SkelMeta} (hSkFind : findSkelBySid b.skels sid = some sk)
    {w : List Nat} (hw : w ∈ obPosWords ob) :
    (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert)
        (wi : Nat) (_hwi : wi < cert.words.size),
      let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      j ∈ candB17PhysLeafIdxsFixed ∧
      decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
      cert.nTarget = 30 ∧ cert.B = 17 ∧ tri.sid = sid ∧
      checkPhysTriEdgeIncidence tri = true ∧
      sortedDeepDegsOfFaces 30 17 9 (triFacesOfPhys tri) = expectedDeepDegs sid ∧
      checkPairedDihMatch sk.hShell.toList w (hShellOfFaces 17 9 (triFacesOfPhys tri)) tri.word = true ∧
      isK1FullForm 17 9 tri.word (triFacesOfPhys tri) = true ∧
      checkPhysTriMatchesK1Faces tri
        (k1FullFaces 17 9 (centralFacesOfTri 17 (triFacesOfPhys tri)) tri.word) = true) ∨
    (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
        (certs : Array HermitianCert) (cert : HermitianCert),
      (i = 14 ∨ i = 17) ∧
      decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
      cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = 17 ∧ cert.K = 9 ∧
      upperRadiusQ ≤ cert.U ∧
      sortedDeepDegsOfFaces 30 17 9 cert.k1Faces.toList = expectedDeepDegs sid ∧
      checkPairedDihMatch sk.hShell.toList w (hShellOfFaces 17 9 cert.k1Faces.toList) cert.word.toList = true ∧
      isK1FullForm 17 9 cert.word.toList cert.k1Faces.toList = true) := by
  have hAll := candB17_all369_paired_k1_ok
  unfold checkCandB17All369PairedK1 at hAll
  simp only [Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨hPhysOk, hHOk⟩, _⟩, hPairs⟩ := hAll
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hPMem : (sid, sk.hShell.toList, w) ∈
      DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.flatMap (fun pi =>
        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | none => []
        | some b' =>
          match validatePartitionTreeFast b'.dom b'.nLeaves b'.tree with
          | none => []
          | some obs' =>
            obs'.flatMap fun ob' =>
              if ob'.kind == .cand then
                ob'.sids.flatMap fun s =>
                  match findSkelBySid b'.skels s with
                  | none => []
                  | some sk' => (obPosWords ob').map fun u => (s, sk'.hShell.toList, u)
              else []) := by
    refine List.mem_flatMap.mpr ⟨ptIdx, hCandB17, ?_⟩
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF]
    refine List.mem_flatMap.mpr ⟨ob, hobMem, ?_⟩
    rw [hkind]; simp only [beq_self_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨sid, hSidMem, by rw [hSkFind]; exact List.mem_map.mpr ⟨w, hw, rfl⟩⟩
  have hRow := List.all_eq_true.mp hPairs _ hPMem
  simp only [Bool.or_eq_true] at hRow
  rcases hRow with hInP | hInH
  · left
    obtain ⟨⟨j, cert⟩, hCMem, hTriAny⟩ := List.any_eq_true.mp hInP
    obtain ⟨j', hjMem, hMap⟩ := List.mem_filterMap.mp hCMem
    cases hOpt : PartitionTree.physLeafPayloads[j']?.bind decodePhysLeafBundleFromPayload with
    | none => rw [hOpt] at hMap; simp at hMap
    | some c' =>
      rw [hOpt] at hMap; simp only [Option.map_some, Option.some.injEq] at hMap; cases hMap
      have hjLt : j < PartitionTree.physLeafPayloads.size := by
        by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hOpt; cases hOpt
      rw [Array.getElem?_eq_getElem hjLt] at hOpt
      obtain ⟨tri, hTriMem, hTriOk⟩ := List.any_eq_true.mp hTriAny
      obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
      have hwiSz : wi < cert.words.size := by simpa using hwiLt
      have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
        exact (Array.getElem_toList hwiSz).symm.trans hwiEq
      have hPO := List.all_eq_true.mp hPhysOk.2 (j, cert) hCMem
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPO hTriOk
      have hTO := hPO.2 tri hTriMem
      exact ⟨j, hjLt, cert, wi, hwiSz, hjMem, hOpt, hPO.1.1, hPO.1.2,
        hTriGet.symm ▸ hTriOk.1.1, hTriGet.symm ▸ hTO.1.1,
        hTriGet.symm ▸ hTriOk.1.2, hTriGet.symm ▸ hTriOk.2,
        hTriGet.symm ▸ hTO.1.2, hTriGet.symm ▸ hTO.2⟩
  · right
    obtain ⟨cert, hcMem, hcOk⟩ := List.any_eq_true.mp hInH
    simp only [Bool.and_eq_true, beq_iff_eq] at hcOk
    simp only [Bool.and_eq_true, List.all_eq_true] at hHOk
    have hcMeta := hHOk.2 cert hcMem
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcMeta
    have hK1 : isK1FullForm 17 9 cert.word.toList cert.k1Faces.toList = true :=
      hcMeta.2.resolve_left (by simp [hcOk.1.1.1])
    rcases List.mem_append.mp hcMem with h14 | h17
    · have h14Sz : 14 < globalOracleAllHermitianPayloads.size := by decide
      cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[14]'h14Sz) with
      | none =>
        have hBad := hHOk.1.1
        rw [Array.getElem?_eq_getElem h14Sz] at hBad; simp [hD] at hBad
      | some arr =>
        have hM14 : cert ∈ arr.toList := by
          simpa [Array.getElem?_eq_getElem h14Sz, hD] using h14
        exact ⟨14, h14Sz, arr, cert, Or.inl rfl, hD, hM14, hcMeta.1.1.1,
          hcOk.1.1.1, hcOk.1.1.2, hcMeta.1.1.2, hcOk.1.2, hcOk.2, hK1⟩
    · have h17Sz : 17 < globalOracleAllHermitianPayloads.size := by decide
      cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[17]'h17Sz) with
      | none =>
        have hBad := hHOk.1.2
        rw [Array.getElem?_eq_getElem h17Sz] at hBad; simp [hD] at hBad
      | some arr =>
        have hM17 : cert ∈ arr.toList := by
          simpa [Array.getElem?_eq_getElem h17Sz, hD] using h17
        exact ⟨17, h17Sz, arr, cert, Or.inr rfl, hD, hM17, hcMeta.1.1.1,
          hcOk.1.1.1, hcOk.1.1.2, hcMeta.1.1.2, hcOk.1.2, hcOk.2, hK1⟩

/-- **obligation (`hK5NineMatch`, `335/335` across `9/9` K5 bundles)**:
direct paired-dihedral + `deepDegs` lookup into `H[0..17]` or `S[0..2]` with
`isK1FullForm = true` and `upperRadiusQ ≤ U` (`miss = 0`), closing `False` on `D'`. -/
theorem k5Nine_all335_excluded_of_core_iso
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hM : D.m = 30)
    (mir : Bool) (sh : Nat) {K : Nat} (hK : shellCount (optReflectCover mir D) = K)
    (centralTriFaces : Array TriFace)
    (hCoreR : CentralCoreRealized (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh centralTriFaces)
    (hMatch :
      (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
          (certs : Array HermitianCert) (cert : HermitianCert),
        decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
        cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = D.B ∧ upperRadiusQ ≤ cert.U ∧
        cert.k1Faces = shiftedK1Faces (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh centralTriFaces) ∨
      (∃ (i : Nat) (hi : i < GlobalOracle.schurPayloads.size)
          (certs : Array SchurRLTCert) (cert : SchurRLTCert)
          (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat),
        decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = some certs ∧
        cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = D.B ∧ upperRadiusQ ≤ cert.U ∧
        checkK1FaceIso 30 D.B
          (shiftedK1Faces (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK sh centralTriFaces)
          cert.faces isoShift isoMirror isoMap isoInv = true)) :
    False := by
  rcases hMatch with ⟨i, hi, certs, cert, hDec, hMem, hN, hB, hU, hFaces⟩ |
      ⟨i, hi, certs, cert, shI, mirI, mpI, ivI, hDec, hMem, hN, hB, hU, hIso⟩
  · exact k5_hermitian_excluded_of_rotatedPatch
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
      hK sh centralTriFaces hCoreR i hi certs hDec cert hMem
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B]; exact hB) hU hFaces
  · exact k5_schur_excluded_of_rotatedPatch
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
      hK sh centralTriFaces hCoreR i hi certs hDec cert hMem
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B]; exact hB) hU shI mirI mpI ivI
      (by rw [hN, hB]; exact hIso)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
