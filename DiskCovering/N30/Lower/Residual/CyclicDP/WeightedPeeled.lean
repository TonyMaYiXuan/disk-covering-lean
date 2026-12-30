module

public import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection
public import DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public import DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3AlignCore
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances

/-!
Closure of `CyclicDP.WeightedDispatch.K3WeightedPeeled7Hyp` (`7/10` remaining `k3Weighted`
cells, `18/22` sub-boxes, `36/45` `CyclicDP` bundles) up to ONLY the `15` `FlowDuality`
K4 core-peel exclusions `fd[0, 6, 8, 9, 203, 190, 191, 1, 7, 10, 154, 192, 193, 194, 195]`:

- **Clean `c1 = 1` (`md[20]`, `md[67]`)**: `fd[6, 0]` (`md[20]`) and `fd[7, 1, 195]` (`md[67]`).
- **Clean `c1 = 2` (`md[21]`, `md[68]`)**: `fd[8, 9, 203]` (`md[21]`) and `fd[10, 154]` (`md[68]`;
  note `fd[195]` is `.k4Slice` at `md[68]` and `.k3Weighted` at `md[67]`).
- **Cap `c2 = 1, c1 = 0` (`md[22]`, `md[69]`)**: `fd[190, 191]` (`md[22]`) and `fd[192, 193]` (`md[69]`).
- **Excised `e1 = 1, c1 = 1` (`md[79]`)**: `fd[194]` (`md[79]`).

Architecture:
1. One unified `d3_base_extract_coreSig` extracting exact `(zBij, sig)` in `excl` for ANY
   `D3BaseCycle D hd3` (`c1 = 1`, `c1 = 2`, AND `c2 = 1`).
2. One unified `d3_c1_pos_cleanCoreAlign_of_cover` handling `c1 ∈ {1, 2}, c2 = 0` (both clean
   and `e1 = 1, q0 = 0`), closing `5/7` cells (`md[20, 21, 67, 68, 79]`).
3. One unified `d3_cap_geomAlign_of_cover` handling `c2 = 1, c1 = 0` (with `diag' = 1 - diag`
   under `reflectCover`), closing `2/7` cells (`md[22, 69]`).
4. Self-contained `singleEar_sCut_fanDegree_le_two_of_B_le_17` and
   `cyclicDP_excisedEar_e1EdgeIdx_closed` for `md[79]` (zero dependency on
   `CyclicDP.WeightedDispatch`).
5. Exact `17` `native_decide` `(sig, ear)` catalog-coverage theorems (`miss = 0`), `36`-bundle
   header & `3`-`d3GBoundsGroups` skeleton-equality checks, `checkK3WeightedPeeled7SubBoxes`
   (`decide +kernel`), and `refute_peeled7_of_k4Peel` matching the exact signature of
   `CyclicDP.WeightedDispatch.K3WeightedPeeled7Hyp.refute_peeled7`.

-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeeled

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent pair_mem_voronoiEdges_iff mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle finRotate_val outgoing incoming)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (MultiDeepCellSpec DomainBox extractDomainPoint gReqByB maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (corePeelTable d3GBoundsGroups)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face
   interior_edge_second_face_of_mem interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites siteDegree deepDegree shellNeighborDegree fanDegree
   deepShellSites pureShellSites singlePocketSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges shellBoundaryEdges
   boundaryEdgeFace boundaryEdgeFace_val boundaryPrev isRawOOOEars seven_le_boundary
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   shell_union_deep_eq_interior site_trichotomy)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract (sssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deepVoronoiEdges deepDssCount deep_dss_run_n2_n3_on_cover sum_deepDssCount_eq_dssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deepRingEdges deepRingEdges_mem_iff deepRingEdges_cycle_covers_all deepRingEdges_star_data
   DeepRingStarData deep_euler_of_connected)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (opCoreCatalog canonAutVec K4OuterplanarCoreMatch classify_outerplanar_deep_core
   coreTupleOfMatch coreTupleOfEuler cmpNatArr)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (shellRing shellRing_shell shellRing_inj shellRing_surj dihedralShellRing dihedralShellIdx
   centralFaces centralFaces_card_eq centralPatch_size_eq_shellCount
   ssoFaces outsideFace_directedEdges boundaryEdgeFace_directedEdges
   clean_outer_fan_structure supIdx ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (unconditional_maxFanDegree_le_gReqByB angle_dlen4_two_edge_cap_excluded
   chainPolarSpan_lt_two_arcsin_two_div_M0)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (singleEar_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectFaceEquiv_val
   reflectCover_B reflectCover_neighbors reflectCover_siteDegree reflectCover_fanDegree
   reflectCover_DeepSites reflectCover_shellCount reflectCover_deepCount
   reflectCover_residualTarget reflectCover_attachedLeafCount
   reflectCover_singleEarCount reflectCover_quadCapCount
   reflectCover_singlePocketCount reflectCover_doublePocketCount reflectCover_directedEdge_swap)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (Skel301 K301FullCert decodeK301FullCert mkSkelMeta301
   mkItem301Filter mkItem301RawCert buildItem301RawGraph
   k301_cycle_witness_of_online_complete_e1
   befEdgeCount aftEdgeCount stepBndEdgeCount)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMode checkDPSchemaMode checkFixedSkeletonDP)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalAt k301LocalAt_fst k301LocalCode buildE1StepTrace)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralRing canonicalDihedralWord
   canonicalDihedralHShell fixed_skeleton_excluded_of_cycleWitness)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_getD canonicalDihedralWord_length
   canonicalDihedralWord_le_maxFanDegree canonicalDihedralHShell_getD
   domainPoint_mem_props wordMatchesDPFilter_k301_excisedEar)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (oooBoundaryEdges_empty_of_counts_zero singleEar_oooBoundaryEdges_eq_of_cover
   native_checkK301FullFromPayload_raw_sound_ex)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (cyclicDP_telescoping_auto_excisedEar)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkCyclicDPBundleReady checkCyclicDPBundleReady_sound
   buildE1MoveTrace k3_cyclicDP_cell_assembly_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
  (cyclicDPAllPayloads cyclicDP_allPayloads_native_ok)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
  (k3ShardGuards_concrete actualKernelSubBoxesIndexed cyclicDPAptToShard)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf checkSkel301D3WF Skel301D3Props
   D3CleanCoreAlign D3CapGeomAlign D3ExcisedGeomAlign
   checkSkel301D3WF_of_mem_cyclicDP skel301D3Props_of_wf step_edge_sum_eq
   boundaryPrev_eq_ownerPrev arr_ne_emp
   skel301CleanMatch_of_cover skel301CapMatch_of_cover skel301ExcisedMatch_of_cover)
open DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
  (dirE_of_mem_cyc dirE_of_val_and_edge dirE_either_of_val dirE_either_of_mem dirE_owners
   reflectCover_dirE_symm cRing_eq_canon cRing_eq_shellRing_shift cRing_shift_add
   centralFaces_card_part not_adj_bnd_deep' not_three_faces_pair ddsStep_pair_ne'
   d3_f0_range_cards d3_f1_range_cards d3_four_edge_order d3_f1_step_len_le_one
   reflectCover_dddFaces_eq reflectCover_dddFaces_card reflectCover_interiorNeighborCount
   reflectCover_oooBoundaryEdges_empty_iff mem_central_or_sso_of_two_shell_d3
   reflectCover_canonicalDihedralRing_mirror D3BaseCycle extractD3BaseCycle
   dss_chord_step d3CleanCoreAlign_of_base D3CoreSig sideF0Sig sideF1Sig
   d3PermEq d3RevSig d3Perm3 d3RotSig d3RevSig_lt3 d3Perm3_lt d3Perm3_equiv
   d3RotSig_getD off_inj_mod d3_f0_consec_link mkZBij_of_card
   d3CapGeomAlign_of_cover d3CapGeomAlign_of_match d3ExcisedGeomAlign_of_core)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter (k3Weighted_gBounds_select_of_group)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract (extract_cyclicDP_bundle)

@[expose] public section

/-! ### Section 1: Exact `15`-Slice K4 Peel Boundary & `(sig, ear)` Catalog Matcher -/

/-- Exact `corePeelTable` exclusion list for a `FlowDuality` bundle index `fd`. -/
def exclTuplesOf (fd : Nat) : List (List Nat) :=
  match corePeelTable.find? (·.bundleIdx == fd) with
  | some rec => rec.exclTuples
  | none => []

/-- Canonical `d = 3` deep-subgraph tuple `graphId:: degs.toList` matching `corePeelTable`. -/
noncomputable def d3CoreTupleList (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) : List Nat :=
  let hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  let ct := coreTupleOfEuler D (Or.inr (Or.inl hd3)) hEuler
  ct.graphId :: ct.degs.toList

/-- Exact `15` `FlowDuality` K4 core-peel exclusions required for the `7` remaining
`k3Weighted` cells (`md[20, 21, 22, 67, 68, 69, 79]`, `18` sub-boxes, `36/45` bundles). -/
structure K3WeightedK4Peel15Hyp : Prop where
  fd6_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 6
  fd0_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 0
  fd8_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 8
  fd9_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 9
  fd203_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
     (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3)) →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 203
  fd190_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 190
  fd191_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 16 → shellCount D = 11 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D = 3 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 191
  fd7_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 0 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 7
  fd1_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 1
  fd195_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 4 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 4) ∨
     (maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D = 4)) →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 195
  fd10_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 2 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 10
  fd154_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 →
    2 ≤ singlePocketCount D → singlePocketCount D ≤ 5 →
    doublePocketCount D = 0 → singleEarCount D = 0 → quadCapCount D = 0 →
    ((maxCoreFanDegree D = 3 ∧ 1 ≤ maxTipFanDegree D ∧ maxTipFanDegree D ≤ 3) ∨
     (maxCoreFanDegree D ≤ 2 ∧ maxTipFanDegree D = 3)) →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 154
  fd192_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 2 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 192
  fd193_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 0 →
    doublePocketCount D = 1 → singleEarCount D = 0 → quadCapCount D = 0 →
    3 ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ 4 → maxTipFanDegree D = 0 →
    (dddFaces D).card ≤ 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 193
  fd194_excl : ∀ (D : C30) (hT : ResidualTarget D) (hm : D.m = 30) (hd : deepCount D = 3),
    D.B = 17 → shellCount D = 10 → attachedLeafCount D = 0 → singlePocketCount D = 1 →
    doublePocketCount D = 0 → singleEarCount D = 1 → quadCapCount D = 0 →
    maxCoreFanDegree D ≤ 3 → 1 ≤ maxTipFanDegree D → maxTipFanDegree D ≤ 3 →
    (dddFaces D).card = 1 → d3CoreTupleList D hT hm hd ∈ exclTuplesOf 194

def enumD3F0CoreTups (Kp : Nat) (excl : List (List Nat)) : List D3CoreSig :=
  (List.range Kp).flatMap fun a0 =>
    (List.range Kp).flatMap fun a2 =>
      (List.range (Kp + 1)).flatMap fun b1i =>
        (List.range (Kp + 1)).flatMap fun b2i =>
          if a0 + a2 + b1i + b2i + 2 == Kp &&
             (excl.contains [1, a0 + 1, b1i + b2i, a2 + 1] ||
              excl.contains [1, a2 + 1, b1i + b2i, a0 + 1]) then
            [sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++
             sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])]
          else []

def enumD3F1CoreTups (Kp : Nat) (excl : List (List Nat)) : List D3CoreSig :=
  (List.range Kp).flatMap fun a1 =>
    (List.range Kp).flatMap fun a2 =>
      if 1 ≤ a1 && 1 ≤ a2 && a1 + a2 < Kp then
        let a3 := Kp - a1 - a2
        if excl.contains (0 :: ([a1, a2, a3].mergeSort (· ≤ ·))) then
          [sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3]
        else []
      else []

def addEarsCore (Kp c1 : Nat) (sig : D3CoreSig) : List (D3CoreSig × List Nat) :=
  match c1 with
  | 0 => [(sig, [])]
  | 1 => (List.range Kp).map fun r => (sig, [r])
  | 2 => (List.range Kp).flatMap fun r1 =>
      (List.range Kp).filterMap fun r2 =>
        if r1 < r2 then some (sig, [r1, r2]) else none
  | _ => []

def d3CoreOfSkel (sk : Skel301) : D3CoreSig :=
  (List.range sk.Kp).map fun u =>
    (sk.dssDeep.getD u 0,
     (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).map fun (a, b, _, _, _) => (a, b))

def earsMatchCore (Kp : Nat) (mir : Bool) (sh : Nat) (ears skEars : List Nat) : Bool :=
  let mapped := ears.map fun r =>
    let r' := if mir then (Kp + Kp - 2 - r) % Kp else r
    (r' + sh) % Kp
  mapped.length == skEars.length && mapped.all skEars.contains

def checkSkelMatchesCoreEarSig (sk : Skel301) (modeId f c1 : Nat)
    (sig : D3CoreSig) (ears : List Nat) : Bool :=
  let Kp := sig.length
  let ps := if f == 0 then [0, 3] else [0, 1, 2]
  let pm := if f == 0 then [0, 3] else [3, 4, 5]
  let skEars := sk.ears.toList.map (·.1)
  (modeId == 1 || modeId == 3) && sk.d == 3 && sk.Kp == Kp && sk.K == Kp + c1 &&
  sk.ears.size == c1 && sk.dddEdgeNbrs.size == f &&
  let c := d3CoreOfSkel sk
  (List.range Kp).any fun sh =>
    (earsMatchCore Kp false sh ears skEars &&
      ps.any (fun pk => d3PermEq (d3Perm3 pk) sig (d3RotSig c sh))) ||
    (earsMatchCore Kp true sh ears skEars &&
      pm.any (fun pk => d3PermEq (d3Perm3 pk) (d3RevSig sig) (d3RotSig c sh)))

def checkCyclicDPCoversCoreEarSigs (sis : List Nat) (f c1 Kp : Nat) (sigs : List D3CoreSig) : Bool :=
  let cat := sis.flatMap fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => []
    | some c => c.skels.toList.map (fun sk => (c.modeId, sk))
  let pairs := sigs.flatMap (addEarsCore Kp c1)
  pairs.all fun (sig, ears) => cat.any fun (md, sk) => checkSkelMatchesCoreEarSig sk md f c1 sig ears

private lemma sort3_eq {a1 a2 a3 b1 b2 b3 : Nat}
    (h1 : b1 ≤ b2) (h2 : b2 ≤ b3) (hp : [a1, a2, a3].Perm [b1, b2, b3]) :
    [a1, a2, a3].mergeSort (· ≤ ·) = [b1, b2, b3] := by
  have hs1 : ([a1, a2, a3].mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    have hP := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by by_cases h : a ≤ b <;> simp [h]; omega) [a1, a2, a3]
    exact hP.imp (by intro x y h; exact decide_eq_true_eq.mp h)
  have hs2 : ([b1, b2, b3] : List Nat).Pairwise (· ≤ ·) :=
    List.Pairwise.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
      (List.Pairwise.cons (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact h2)
        (List.pairwise_singleton _ _))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) hs1 hs2
    ((List.mergeSort_perm [a1, a2, a3] _).trans hp)

private lemma canonAutVec_mem_auts' (auts : Array (Array Nat)) (v : Array Nat) :
    canonAutVec auts v = v ∨
      ∃ p ∈ auts.toList, canonAutVec auts v =
        Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0 := by
  unfold canonAutVec
  have hGen : ∀ (ps : List (Array Nat)) (best : Array Nat),
      (best = v ∨ ∃ p ∈ auts.toList, best = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0) →
      (∀ p ∈ ps, p ∈ auts.toList) →
      let res := ps.foldl (fun b p =>
        let pv := Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0
        if cmpNatArr pv b == .lt then pv else b) best
      res = v ∨ ∃ p ∈ auts.toList, res = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0 := by
    intro ps; induction ps with
    | nil => intro best hB _; exact hB
    | cons p rest ih =>
      intro best hB hSub; rw [List.foldl_cons]
      refine ih _ ?_ (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
      dsimp only; split_ifs
      · exact Or.inr ⟨p, hSub p (by simp), rfl⟩
      · exact hB
  rw [← Array.foldl_toList]; exact hGen auts.toList v (Or.inl rfl) (fun _ h => h)

private lemma opCore3_ddd_sizes :
    (opCoreCatalog 3).size = 2 ∧
    ((opCoreCatalog 3)[0]!).ddd.size = 1 ∧
    ((opCoreCatalog 3)[1]!).ddd.size = 0 := by decide +kernel

private lemma d3_coreTuple_f0_mem (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (hF0 : (dddFaces D).card = 0)
    {z0 z1 z2 : Fin D.m} (hz01 : z0 ≠ z1) (hz12 : z1 ≠ z2) (hz02 : z0 ≠ z2)
    (hz0D : z0 ∈ DeepSites D) (hz1D : z1 ∈ DeepSites D) (hz2D : z2 ∈ DeepSites D)
    (hDD10 : deepDegree D z0 = 1) (hDD21 : deepDegree D z1 = 2) (hDD12 : deepDegree D z2 = 1)
    {a0 a2 b1i b2i : Nat}
    (hD0 : siteDegree D z0 = a0 + 3) (hD1 : siteDegree D z1 = b1i + b2i + 4)
    (hD2 : siteDegree D z2 = a2 + 3)
    {excl : List (List Nat)} (hIn : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    [1, a0 + 1, b1i + b2i, a2 + 1] ∈ excl ∨ [1, a2 + 1, b1i + b2i, a0 + 1] ∈ excl := by
  have hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  let M : K4OuterplanarCoreMatch D :=
    Classical.choice (classify_outerplanar_deep_core D (Or.inr (Or.inl hd3)) hEuler).1
  have hG1 : M.gIdx = 1 := by
    have hDdd := M.ddd_card_eq; rw [hF0] at hDdd
    have hLt : M.gIdx < 2 := by
      have hm := M.hgIdx; rw [hd3] at hm; exact hm.trans_eq opCore3_ddd_sizes.1
    have hCase : M.gIdx = 0 ∨ M.gIdx = 1 := by omega
    rcases hCase with h0 | h1
    · exfalso
      have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 0) (hL : idx < (opCoreCatalog n).size),
          ((opCoreCatalog n)[idx]'hL).ddd.size = ((opCoreCatalog 3)[0]!).ddd.size := by
        rintro _ rfl _ rfl _; exact congrArg (fun x => x.ddd.size) (getElem!_pos (opCoreCatalog 3) 0 (by decide)).symm
      rw [hAux _ hd3 _ h0 M.hgIdx, opCore3_ddd_sizes.2.1] at hDdd; omega
    · exact h1
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hGeq : g = (opCoreCatalog 3)[1]'(by decide) := by
    have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 1) (hL : idx < (opCoreCatalog n).size),
        (opCoreCatalog n)[idx]'hL = (opCoreCatalog 3)[1]'(by decide) := by
      rintro _ rfl _ rfl _; rfl
    exact hAux _ hd3 _ hG1 M.hgIdx
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  have hDeepC : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  have hDeepEq : DeepSites D = {z0, z1, z2} :=
    (Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [hDeepC, Finset.card_insert_of_notMem (by simp [hz01, hz02]),
              Finset.card_insert_of_notMem (by simp [hz12]), Finset.card_singleton])).symm
  have hDegB (j : Fin (deepCount D)) :
      siteDegree D (M.verts j).val = tVec.getD j.val 0 + 2 * g.bVec.getD j.val 0 + g.jVec.getD j.val 0 := by
    have hS := (deep_dss_run_n2_n3_on_cover D (M.verts j).property).2.2.1
    rw [M.branch_eq j, M.dddCount_eq j] at hS
    have htJ : tVec.getD j.val 0 = deepDssCount D (M.verts j).val := by simp [tVec, Array.getD, j.isLt]
    rw [htJ]; exact hS
  have hV1 : (M.verts ⟨1, by omega⟩).val = z1 := by
    have hB1 : g.bVec.getD 1 0 = 2 := by rw [hGeq]; decide
    have hDD_v : deepDegree D (M.verts ⟨1, by omega⟩).val = 2 := by
      have h1 := (deep_dss_run_n2_n3_on_cover D (M.verts ⟨1, by omega⟩).property).2.1
      rw [M.branch_eq ⟨1, by omega⟩, M.dddCount_eq ⟨1, by omega⟩] at h1
      have hJ1 : g.jVec.getD 1 0 = 0 := by rw [hGeq]; decide
      change deepDegree D (M.verts ⟨1, by omega⟩).val = g.jVec.getD 1 0 + g.bVec.getD 1 0 at h1
      omega
    have hm : (M.verts ⟨1, by omega⟩).val ∈ ({z0, z1, z2} : Finset _) := hDeepEq ▸ (M.verts _).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · rw [e, hDD10] at hDD_v; omega
    · exact e
    · rw [e, hDD12] at hDD_v; omega
  have hT1 : tVec.getD 1 0 = b1i + b2i := by
    have h := hDegB ⟨1, by omega⟩
    have hB : g.bVec.getD 1 0 = 2 := by rw [hGeq]; decide
    have hJ : g.jVec.getD 1 0 = 0 := by rw [hGeq]; decide
    change siteDegree D (M.verts ⟨1, by omega⟩).val = tVec.getD 1 0 + 2 * g.bVec.getD 1 0 + g.jVec.getD 1 0 at h
    rw [hV1, hD1, hB, hJ] at h; omega
  have hV0Mem : (M.verts ⟨0, by omega⟩).val = z0 ∨ (M.verts ⟨0, by omega⟩).val = z2 := by
    have hNe : (M.verts ⟨0, by omega⟩).val ≠ z1 := fun e => by
      have := congrArg Fin.val (M.verts.injective (Subtype.ext (e.trans hV1.symm))); simp at this
    have hm : (M.verts ⟨0, by omega⟩).val ∈ ({z0, z1, z2} : Finset _) := hDeepEq ▸ (M.verts _).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  have hV2Mem : (M.verts ⟨2, by omega⟩).val = z0 ∨ (M.verts ⟨2, by omega⟩).val = z2 := by
    have hNe : (M.verts ⟨2, by omega⟩).val ≠ z1 := fun e => by
      have := congrArg Fin.val (M.verts.injective (Subtype.ext (e.trans hV1.symm))); simp at this
    have hm : (M.verts ⟨2, by omega⟩).val ∈ ({z0, z1, z2} : Finset _) := hDeepEq ▸ (M.verts _).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  have h02Ne : (M.verts ⟨0, by omega⟩).val ≠ (M.verts ⟨2, by omega⟩).val := fun e => by
    have := congrArg Fin.val (M.verts.injective (Subtype.ext e)); simp at this
  have hT02 : (tVec.getD 0 0 = a0 + 1 ∧ tVec.getD 2 0 = a2 + 1) ∨
      (tVec.getD 0 0 = a2 + 1 ∧ tVec.getD 2 0 = a0 + 1) := by
    have hB0 : g.bVec.getD 0 0 = 1 := by rw [hGeq]; decide
    have hJ0 : g.jVec.getD 0 0 = 0 := by rw [hGeq]; decide
    have hB2 : g.bVec.getD 2 0 = 1 := by rw [hGeq]; decide
    have hJ2 : g.jVec.getD 2 0 = 0 := by rw [hGeq]; decide
    have h0 := hDegB ⟨0, by omega⟩
    change siteDegree D (M.verts ⟨0, by omega⟩).val = tVec.getD 0 0 + 2 * g.bVec.getD 0 0 + g.jVec.getD 0 0 at h0
    rw [hB0, hJ0] at h0
    have h2 := hDegB ⟨2, by omega⟩
    change siteDegree D (M.verts ⟨2, by omega⟩).val = tVec.getD 2 0 + 2 * g.bVec.getD 2 0 + g.jVec.getD 2 0 at h2
    rw [hB2, hJ2] at h2
    rcases hV0Mem with e0 | e0 <;> rcases hV2Mem with e2 | e2
    · exact absurd (e0.trans e2.symm) h02Ne
    · rw [e0, hD0] at h0; rw [e2, hD2] at h2; exact Or.inl ⟨by omega, by omega⟩
    · rw [e0, hD2] at h0; rw [e2, hD0] at h2; exact Or.inr ⟨by omega, by omega⟩
    · exact absurd (e0.trans e2.symm) h02Ne
  have hAut := canonAutVec_mem_auts' g.auts tVec
  have hSz3 : tVec.size = 3 := by simp [tVec, hd3]
  have hCTEq : d3CoreTupleList D hT hm30 hd3 = 1 :: (canonAutVec g.auts tVec).toList := by
    unfold d3CoreTupleList coreTupleOfEuler; change M.gIdx :: (canonAutVec g.auts tVec).toList = _
    rw [hG1]
  rw [hCTEq] at hIn
  have hL : (canonAutVec g.auts tVec).toList = [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] ∨
      (canonAutVec g.auts tVec).toList = [tVec.getD 2 0, tVec.getD 1 0, tVec.getD 0 0] := by
    rcases hAut with hId | ⟨p, hp, hEq⟩
    · left; rw [hId]
      apply List.ext_getElem (by simp [hSz3])
      intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
      simp only [Array.getElem_toList, Array.getD_eq_getD_getElem?]
      interval_cases i <;> simp [Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
    · rw [hGeq] at hp
      have hpC : p = #[0, 1, 2] ∨ p = #[2, 1, 0] := by
        simpa [opCoreCatalog] using hp
      rcases hpC with rfl | rfl
      · left; rw [hEq]
        simp [hSz3, Array.toList_ofFn, List.ofFn_succ]
      · right; rw [hEq]
        simp [hSz3, Array.toList_ofFn, List.ofFn_succ]
  rw [hT1] at hL
  rcases hL with hL | hL <;> rcases hT02 with ⟨e0, e2⟩ | ⟨e0, e2⟩ <;>
    simp only [hL, e0, e2] at hIn <;> [exact Or.inl hIn; exact Or.inr hIn; exact Or.inr hIn; exact Or.inl hIn]

private lemma d3_coreTuple_f1_mem (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (hF1 : (dddFaces D).card = 1)
    {z0 z1 z2 : Fin D.m} (hz01 : z0 ≠ z1) (hz12 : z1 ≠ z2) (hz20 : z2 ≠ z0)
    (hz0D : z0 ∈ DeepSites D) (hz1D : z1 ∈ DeepSites D) (hz2D : z2 ∈ DeepSites D)
    {a1 a2 a3 : Nat}
    (hD1 : siteDegree D z1 = a1 + 3) (hD2 : siteDegree D z2 = a2 + 3)
    (hD0 : siteDegree D z0 = a3 + 3)
    {excl : List (List Nat)} (hIn : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    0 :: ([a1, a2, a3].mergeSort (· ≤ ·)) ∈ excl := by
  have hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  let M : K4OuterplanarCoreMatch D :=
    Classical.choice (classify_outerplanar_deep_core D (Or.inr (Or.inl hd3)) hEuler).1
  have hG0 : M.gIdx = 0 := by
    have hDdd := M.ddd_card_eq; rw [hF1] at hDdd
    have hLt : M.gIdx < 2 := by
      have hm := M.hgIdx; rw [hd3] at hm; exact hm.trans_eq opCore3_ddd_sizes.1
    have hCase : M.gIdx = 0 ∨ M.gIdx = 1 := by omega
    rcases hCase with h0 | h1
    · exact h0
    · exfalso
      have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 1) (hL : idx < (opCoreCatalog n).size),
          ((opCoreCatalog n)[idx]'hL).ddd.size = ((opCoreCatalog 3)[1]!).ddd.size := by
        rintro _ rfl _ rfl _; exact congrArg (fun x => x.ddd.size) (getElem!_pos (opCoreCatalog 3) 1 (by decide)).symm
      rw [hAux _ hd3 _ h1 M.hgIdx, opCore3_ddd_sizes.2.2] at hDdd; omega
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hGeq : g = (opCoreCatalog 3)[0]'(by decide) := by
    have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 0) (hL : idx < (opCoreCatalog n).size),
        (opCoreCatalog n)[idx]'hL = (opCoreCatalog 3)[0]'(by decide) := by
      rintro _ rfl _ rfl _; rfl
    exact hAux _ hd3 _ hG0 M.hgIdx
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  have hSz3 : tVec.size = 3 := by simp [tVec, hd3]
  have hDegB (j : Fin (deepCount D)) : tVec.getD j.val 0 = siteDegree D (M.verts j).val - 3 := by
    have hS := (deep_dss_run_n2_n3_on_cover D (M.verts j).property).2.2.1
    rw [M.branch_eq j, M.dddCount_eq j] at hS
    have hB : g.bVec.getD j.val 0 = 1 := by
      have hj : j.val < 3 := hd3 ▸ j.isLt; rw [hGeq]; interval_cases j.val <;> decide
    have hJ : g.jVec.getD j.val 0 = 1 := by
      have hj : j.val < 3 := hd3 ▸ j.isLt; rw [hGeq]; interval_cases j.val <;> decide
    change siteDegree D (M.verts j).val = deepDssCount D (M.verts j).val + 2 * g.bVec.getD j.val 0 + g.jVec.getD j.val 0 at hS
    have htJ : tVec.getD j.val 0 = deepDssCount D (M.verts j).val := by simp [tVec, Array.getD, j.isLt]
    rw [← htJ, hB, hJ] at hS; omega
  have hCTEq : d3CoreTupleList D hT hm30 hd3 = 0 :: (canonAutVec g.auts tVec).toList := by
    unfold d3CoreTupleList coreTupleOfEuler; change M.gIdx :: (canonAutVec g.auts tVec).toList = _
    rw [hG0]
  rw [hCTEq] at hIn
  suffices hEqSort : (canonAutVec g.auts tVec).toList = [a1, a2, a3].mergeSort (· ≤ ·) by
    rwa [hEqSort] at hIn
  have hDeepC : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  let zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    mkZBij_of_card D hDeepC z1 z2 z0 hz12 hz20 hz01.symm hz1D hz2D hz0D
  let q : Fin 3 ≃ Fin 3 := zBij.trans (M.verts.symm.trans (finCongr hd3))
  have hTL : tVec.toList = [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] := by
    apply List.ext_getElem (by simp [hSz3])
    intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
    simp only [Array.getElem_toList, Array.getD_eq_getD_getElem?]
    interval_cases i <;> simp [Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
  have hVecPerm : tVec.toList.Perm [a1, a2, a3] := by
    have hVal (k : Fin 3) : tVec.getD (q k).val 0 = [a1, a2, a3][k.val]'k.isLt := by
      have hkEq : (M.verts ⟨(q k).val, hd3.symm ▸ (q k).isLt⟩).val = (zBij k).val := by
        have hEq : (⟨(q k).val, hd3.symm ▸ (q k).isLt⟩ : Fin (deepCount D)) = M.verts.symm (zBij k) :=
          Fin.ext (by dsimp [q])
        rw [hEq]; exact congrArg Subtype.val (M.verts.apply_symm_apply (zBij k))
      have hD := hDegB ⟨(q k).val, hd3.symm ▸ (q k).isLt⟩; dsimp only at hD; rw [hkEq] at hD
      fin_cases k
      · show tVec.getD (q ⟨0, by decide⟩).val 0 = a1
        have hz : (zBij ⟨0, by decide⟩).val = z1 := rfl
        rw [hz, hD1] at hD; dsimp only at hD; omega
      · show tVec.getD (q ⟨1, by decide⟩).val 0 = a2
        have hz : (zBij ⟨1, by decide⟩).val = z2 := rfl
        rw [hz, hD2] at hD; dsimp only at hD; omega
      · show tVec.getD (q ⟨2, by decide⟩).val 0 = a3
        have hz : (zBij ⟨2, by decide⟩).val = z0 := rfl
        rw [hz, hD0] at hD; dsimp only at hD; omega
    have hPQ : [q 0, q 1, q 2].Perm [0, 1, 2] := by
      have hNd : ([q 0, q 1, q 2] : List (Fin 3)).Nodup :=
        List.Pairwise.cons (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> (intro h; have := q.injective h; simp at this))
          (List.Pairwise.cons (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
            intro h; have := q.injective h; simp at this)
            (List.pairwise_singleton _ _))
      refine (List.perm_ext_iff_of_nodup hNd (by decide)).mpr fun x => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro _; fin_cases x <;> decide
      · intro _; obtain ⟨k, rfl⟩ := q.surjective x
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hQ : (List.ofFn fun k : Fin 3 => tVec.getD (q k).val 0).Perm tVec.toList := by
      rw [hTL]; exact hPQ.map (fun j : Fin 3 => tVec.getD j.val 0)
    have hEqOf : (List.ofFn fun k : Fin 3 => tVec.getD (q k).val 0) = [a1, a2, a3] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      exact congrArg₂ List.cons (hVal ⟨0, by decide⟩) (congrArg₂ List.cons (hVal ⟨1, by decide⟩) (congrArg₂ List.cons (hVal ⟨2, by decide⟩) rfl))
    rw [hEqOf] at hQ; exact hQ.symm
  -- Direct clean proof over `S_3`: `cmpNatArr` is strict lex order on length-3 arrays.
  have hCmp3 (u0 u1 u2 w0 w1 w2 : Nat) :
      cmpNatArr #[u0, u1, u2] #[w0, w1, w2] = .lt ↔
        (u0 < w0 ∨ (u0 = w0 ∧ (u1 < w1 ∨ (u1 = w1 ∧ u2 < w2)))) := by
    unfold cmpNatArr
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]; simp only [show (0 : Nat) < 3 by decide, ↓reduceDIte,
      List.size_toArray, List.length_cons, List.length_nil]
    by_cases h0 : u0 < w0
    · simp [h0]
    · by_cases h0' : w0 < u0
      · simp [h0, h0']; omega
      · have he0 : u0 = w0 := by omega
        subst he0; simp only [Nat.lt_irrefl]
        rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]; simp only [show (1 : Nat) < 3 by decide, ↓reduceDIte,
          List.size_toArray, List.length_cons, List.length_nil]
        by_cases h1 : u1 < w1
        · simp [h1]
        · by_cases h1' : w1 < u1
          · simp [h1, h1']; omega
          · have he1 : u1 = w1 := by omega
            subst he1; simp only [Nat.lt_irrefl]
            rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]; simp only [show (2 : Nat) < 3 by decide, ↓reduceDIte,
              List.size_toArray, List.length_cons, List.length_nil]
            by_cases h2 : u2 < w2
            · simp [h2]
            · by_cases h2' : w2 < u2
              · simp [h2, h2']
              · have he2 : u2 = w2 := by omega
                subst he2; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux]; simp
  have hLexMin : ∀ (b0 b1 b2 u0 u1 u2 : Nat), b0 ≤ b1 → b1 ≤ b2 →
      [u0, u1, u2].Perm [b0, b1, b2] → cmpNatArr #[u0, u1, u2] #[b0, b1, b2] ≠ .lt := by
    intro b0 b1 b2 u0 u1 u2 h01 h12 hP hLt
    have hL := (hCmp3 u0 u1 u2 b0 b1 b2).mp hLt
    have hPermCases :
        (u0 = b0 ∧ u1 = b1 ∧ u2 = b2) ∨ (u0 = b0 ∧ u1 = b2 ∧ u2 = b1) ∨
        (u0 = b1 ∧ u1 = b0 ∧ u2 = b2) ∨ (u0 = b1 ∧ u1 = b2 ∧ u2 = b0) ∨
        (u0 = b2 ∧ u1 = b0 ∧ u2 = b1) ∨ (u0 = b2 ∧ u1 = b1 ∧ u2 = b0) := by
      have hm (x : Nat) (hx : x ∈ [u0, u1, u2]) : x = b0 ∨ x = b1 ∨ x = b2 := by
        have := hP.subset hx; simpa using this
      have hSum : u0 + u1 + u2 = b0 + b1 + b2 := by
        have := hP.sum_eq; simp at this; omega
      have hCount (v : Nat) : [u0, u1, u2].count v = [b0, b1, b2].count v := hP.count_eq v
      have c0 := hCount b0; have c1 := hCount b1; have c2 := hCount b2
      rcases hm u0 (by simp) with e0 | e0 | e0 <;>
      rcases hm u1 (by simp) with e1 | e1 | e1 <;>
      rcases hm u2 (by simp) with e2 | e2 | e2 <;>
      subst e0 e1 e2 <;> simp_all <;> omega
    rcases hPermCases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hTV : tVec = #[tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] := by
    apply Array.ext (by simp [hSz3]); intro i hi _
    have hi3 : i < 3 := by simpa [hSz3] using hi
    interval_cases i <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
  have hGAut : g.auts = #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]] := by
    rw [hGeq]; rfl
  set bL := [a1, a2, a3].mergeSort (· ≤ ·) with hbL
  have hBSort : bL.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by by_cases h : a ≤ b <;> simp [h]; omega) [a1, a2, a3]).imp
      (fun h => decide_eq_true_eq.mp h)
  have hBLen : bL.length = 3 := by simp [hbL]
  obtain ⟨b0, b1, b2, hbEq⟩ : ∃ b0 b1 b2, bL = [b0, b1, b2] := by
    cases hb : bL with | nil => simp [hb] at hBLen | cons b0 r1 =>
    cases r1 with | nil => simp [hb] at hBLen | cons b1 r2 =>
    cases r2 with | nil => simp [hb] at hBLen | cons b2 r3 =>
    cases r3 with | cons _ _ => simp [hb] at hBLen | nil => exact ⟨b0, b1, b2, rfl⟩
  rw [hbEq] at hBSort ⊢
  have hb01 : b0 ≤ b1 := (List.pairwise_cons.mp hBSort).1 b1 (by simp)
  have hb12 : b1 ≤ b2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hBSort).2).1 b2 (by simp)
  have hTVPerm : [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0].Perm [b0, b1, b2] := by
    rw [← hTL, ← hbEq]; exact hVecPerm.trans (List.mergeSort_perm _ _).symm
  have hStepF (ps : List (Array Nat)) (best : Array Nat)
      (hBest : ∃ u0 u1 u2, best = #[u0, u1, u2] ∧ [u0, u1, u2].Perm [b0, b1, b2])
      (hPs : ∀ p ∈ ps, ∃ u0 u1 u2, p = #[u0, u1, u2] ∧ [u0, u1, u2].Perm [0, 1, 2]) :
      let res := ps.foldl (fun b p =>
        let pv := Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0
        if cmpNatArr pv b == .lt then pv else b) best
      (∃ u0 u1 u2, res = #[u0, u1, u2] ∧ [u0, u1, u2].Perm [b0, b1, b2]) ∧
      (best = #[b0, b1, b2] → res = #[b0, b1, b2]) ∧
      (∀ p ∈ ps, (Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0) = #[b0, b1, b2] → res = #[b0, b1, b2]) := by
    induction ps generalizing best with
    | nil =>
      refine ⟨hBest, fun h => h, fun _ h => (List.not_mem_nil h).elim⟩
    | cons p rest ih =>
      obtain ⟨i0, i1, i2, rfl, hIP⟩ := hPs p List.mem_cons_self
      have hPv : (Array.ofFn fun i : Fin tVec.size => tVec.getD ((#[i0, i1, i2] : Array Nat).getD i.val 0) 0) =
          #[tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0] := by
        apply Array.ext (by simp [hSz3]); intro i hi _
        have hi3 : i < 3 := by simpa [hSz3] using hi
        interval_cases i <;> simp [Array.getD_eq_getD_getElem?]
      have hPvP : [tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0].Perm [b0, b1, b2] :=
        (hIP.map (fun j => tVec.getD j 0)).trans hTVPerm
      have hNextB : ∃ u0 u1 u2, (if cmpNatArr #[tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0] best == .lt
            then #[tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0] else best) = #[u0, u1, u2] ∧
            [u0, u1, u2].Perm [b0, b1, b2] := by
        split_ifs
        · exact ⟨_, _, _, rfl, hPvP⟩
        · exact hBest
      have hRec := ih _ hNextB (fun q hq => hPs q (List.mem_cons_of_mem _ hq))
      dsimp only [List.foldl_cons] at hRec ⊢; rw [hPv]
      refine ⟨hRec.1, fun hb => ?_, fun q hq hEqB => ?_⟩
      · subst hb
        have hNot : ¬(cmpNatArr #[tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0] #[b0, b1, b2] == .lt) = true := by
          simp only [beq_iff_eq]; exact hLexMin b0 b1 b2 _ _ _ hb01 hb12 hPvP
        rw [ite_eq_right hNot] at hRec ⊢; exact hRec.2.1 rfl
      · rcases List.mem_cons.mp hq with rfl | hqr
        · rw [hPv] at hEqB; rw [hEqB] at hRec ⊢
          by_cases hIsB : best = #[b0, b1, b2]
          · subst hIsB
            have hNot : ¬(cmpNatArr #[b0, b1, b2] #[b0, b1, b2] == .lt) = true := by
              simp [hLexMin b0 b1 b2 _ _ _ hb01 hb12 (List.Perm.refl _)]
            rw [ite_eq_right hNot] at hRec ⊢; exact hRec.2.1 rfl
          · obtain ⟨u0, u1, u2, rfl, hUP⟩ := hBest
            have hLtB : cmpNatArr #[b0, b1, b2] #[u0, u1, u2] = .lt := by
              by_contra hNLt
              have hEqA : #[b0, b1, b2] = #[u0, u1, u2] := by
                have hGt : ¬(cmpNatArr #[u0, u1, u2] #[b0, b1, b2] = .lt) :=
                  hLexMin b0 b1 b2 u0 u1 u2 hb01 hb12 hUP
                rw [hCmp3] at hNLt hGt; push Not at hNLt hGt
                have : b0 = u0 ∧ b1 = u1 ∧ b2 = u2 := by omega
                simp [this.1, this.2.1, this.2.2]
              exact hIsB hEqA.symm
            rw [ite_eq_left (by simp [hLtB])] at hRec ⊢; exact hRec.2.1 rfl
        · exact hRec.2.2 q hqr hEqB
  have hExP : ∃ p ∈ g.auts.toList, (Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0) = #[b0, b1, b2] := by
    have hPosPerm : ∃ i0 i1 i2, [i0, i1, i2].Perm [0, 1, 2] ∧
        [tVec.getD i0 0, tVec.getD i1 0, tVec.getD i2 0] = [b0, b1, b2] := by
      let u0 := tVec.getD 0 0; let u1 := tVec.getD 1 0; let u2 := tVec.getD 2 0
      have hPermCases :
          (b0 = u0 ∧ b1 = u1 ∧ b2 = u2) ∨ (b0 = u0 ∧ b1 = u2 ∧ b2 = u1) ∨
          (b0 = u1 ∧ b1 = u0 ∧ b2 = u2) ∨ (b0 = u1 ∧ b1 = u2 ∧ b2 = u0) ∨
          (b0 = u2 ∧ b1 = u0 ∧ b2 = u1) ∨ (b0 = u2 ∧ b1 = u1 ∧ b2 = u0) := by
        have hP' := hTVPerm.symm
        have hAux (x y z a b c : Nat) (h : [x, y, z].Perm [a, b, c]) :
            (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
            (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
            (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
          have hm : x = a ∨ x = b ∨ x = c := by simpa using h.subset (by simp : x ∈ [x, y, z])
          rcases hm with rfl | rfl | rfl
          · have h2 : [y, z].Perm [b, c] := List.perm_cons x |>.mp h
            have hm2 : y = b ∨ y = c := by simpa using h2.subset (by simp : y ∈ [y, z])
            rcases hm2 with rfl | rfl
            · exact Or.inl ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2)⟩
            · have h2' : [y, z].Perm [y, b] := h2.trans (List.Perm.swap _ _ [])
              exact Or.inr (Or.inl ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2')⟩)
          · have h2 : [y, z].Perm [a, c] := (List.perm_cons x).mp (h.trans (List.Perm.swap _ _ [c]))
            have hm2 : y = a ∨ y = c := by simpa using h2.subset (by simp : y ∈ [y, z])
            rcases hm2 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2)⟩))
            · have h2' : [y, z].Perm [y, a] := h2.trans (List.Perm.swap _ _ [])
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2')⟩)))
          · have h2 : [y, z].Perm [a, b] := (List.perm_cons x).mp (h.trans ((List.Perm.cons a (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ [b])))
            have hm2 : y = a ∨ y = b := by simpa using h2.subset (by simp : y ∈ [y, z])
            rcases hm2 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2)⟩))))
            · have h2' : [y, z].Perm [y, a] := h2.trans (List.Perm.swap _ _ [])
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simpa using List.perm_singleton.mp ((List.perm_cons y).mp h2')⟩))))
        exact hAux b0 b1 b2 u0 u1 u2 hP'
      rcases hPermCases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · exact ⟨0, 1, 2, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
      · exact ⟨0, 2, 1, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
      · exact ⟨1, 0, 2, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
      · exact ⟨1, 2, 0, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
      · exact ⟨2, 0, 1, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
      · exact ⟨2, 1, 0, by decide, by simp [e0, e1, e2, u0, u1, u2]⟩
    obtain ⟨i0, i1, i2, hIP, hEqL⟩ := hPosPerm
    refine ⟨#[i0, i1, i2], ?_, ?_⟩
    · rw [hGAut]; have : [i0, i1, i2] = [0, 1, 2] ∨ [i0, i1, i2] = [0, 2, 1] ∨
        [i0, i1, i2] = [1, 0, 2] ∨ [i0, i1, i2] = [1, 2, 0] ∨
        [i0, i1, i2] = [2, 0, 1] ∨ [i0, i1, i2] = [2, 1, 0] := by
        have hAux (x y z : Nat) (h : [x, y, z].Perm [0, 1, 2]) :
            [x, y, z] = [0, 1, 2] ∨ [x, y, z] = [0, 2, 1] ∨ [x, y, z] = [1, 0, 2] ∨
            [x, y, z] = [1, 2, 0] ∨ [x, y, z] = [2, 0, 1] ∨ [x, y, z] = [2, 1, 0] := by
          have hm : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using h.subset (by simp : x ∈ [x, y, z])
          rcases hm with rfl | rfl | rfl
          · have h2 : [y, z].Perm [1, 2] := (List.perm_cons 0).mp h
            rcases (by simpa using h2.subset (by simp : y ∈ [y, z]) : y = 1 ∨ y = 2) with rfl | rfl
            · have hz : z = 2 := by simpa using (List.perm_cons 1).mp h2
              exact Or.inl (by subst hz; rfl)
            · have hz : z = 1 := by simpa using (List.perm_cons 2).mp (h2.trans (List.Perm.swap _ _ []))
              exact Or.inr (Or.inl (by subst hz; rfl))
          · have h2 : [y, z].Perm [0, 2] := (List.perm_cons 1).mp (h.trans (List.Perm.swap _ _ [2]))
            rcases (by simpa using h2.subset (by simp : y ∈ [y, z]) : y = 0 ∨ y = 2) with rfl | rfl
            · have hz : z = 2 := by simpa using (List.perm_cons 0).mp h2
              exact Or.inr (Or.inr (Or.inl (by subst hz; rfl)))
            · have hz : z = 0 := by simpa using (List.perm_cons 2).mp (h2.trans (List.Perm.swap _ _ []))
              exact Or.inr (Or.inr (Or.inr (Or.inl (by subst hz; rfl))))
          · have h2 : [y, z].Perm [0, 1] := (List.perm_cons 2).mp (h.trans ((List.Perm.cons 0 (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ [1])))
            rcases (by simpa using h2.subset (by simp : y ∈ [y, z]) : y = 0 ∨ y = 1) with rfl | rfl
            · have hz : z = 1 := by simpa using (List.perm_cons 0).mp h2
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by subst hz; rfl)))))
            · have hz : z = 0 := by simpa using (List.perm_cons 1).mp (h2.trans (List.Perm.swap _ _ []))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by subst hz; rfl)))))
        exact hAux i0 i1 i2 hIP
      rcases this with h | h | h | h | h | h <;>
        simp [show i0 = _ ∧ i1 = _ ∧ i2 = _ by simpa using h]
    · apply Array.ext (by simp [hSz3]); intro i hi _
      have hi3 : i < 3 := by simpa [hSz3] using hi
      have := congrArg (·[i]?) hEqL
      interval_cases i <;> simpa [Array.getD_eq_getD_getElem?] using this
  obtain ⟨pB, hpBM, hpBEq⟩ := hExP
  have hRes := (hStepF g.auts.toList tVec ⟨_, _, _, hTV, hTVPerm⟩ (by
    rw [hGAut]; intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, 2, rfl, by decide⟩
    · exact ⟨0, 2, 1, rfl, by decide⟩
    · exact ⟨1, 0, 2, rfl, by decide⟩
    · exact ⟨1, 2, 0, rfl, by decide⟩
    · exact ⟨2, 0, 1, rfl, by decide⟩
    · exact ⟨2, 1, 0, rfl, by decide⟩)).2.2 pB hpBM hpBEq
  unfold canonAutVec; rw [← Array.foldl_toList, hRes]

/-! ### Section 2: Generalized `d3_base_extract_coreSig` (Any `B: D3BaseCycle`, Any `excl`) -/

private lemma add_mod_sub_cancel {m s a : Nat} (hm : 0 < m) (ha : a < m) :
    ((s + a) % m + m - s % m) % m = a := by
  have hsm : s % m < m := Nat.mod_lt s hm
  rw [Nat.add_mod s a m]
  by_cases c : s % m + a < m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt c,
        show s % m + a + m - s % m = a + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt ha,
        show s % m + a = (s % m + a - m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : s % m + a - m < m),
        show s % m + a - m + m - s % m = a by omega, Nat.mod_eq_of_lt ha]

private lemma mod_add_sub_eq {m s a : Nat} (hm : 0 < m) (ha : a < m) :
    (s + (a + m - s % m) % m) % m = a := by
  have hsm : s % m < m := Nat.mod_lt s hm
  rw [Nat.add_mod s _ m, Nat.mod_mod]
  by_cases c : s % m ≤ a
  · rw [show a + m - s % m = (a - s % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - s % m < m),
        show s % m + (a - s % m) = a by omega, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : a + m - s % m < m),
        show s % m + (a + m - s % m) = a + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma prev_next_mod {m a : Nat} (hm : 0 < m) (ha : a < m) :
    ((a + m - 1) % m + 1) % m = a := by
  by_cases h0 : a = 0
  · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                  show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show a + m - 1 = (a - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - 1 < m), show a - 1 + 1 = a by omega,
        Nat.mod_eq_of_lt ha]

private lemma list_range_sum_eq_finset_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl

private lemma step_sum_lt (f : Nat → Nat) (n k r : Nat) (hk : k < n) (hr : r < f k) :
    ((List.range k).map f).sum + r < ((List.range n).map f).sum := by
  have hAux : ∀ m, k + 1 ≤ m → ((List.range (k + 1)).map f).sum ≤ ((List.range m).map f).sum := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : k + 1 = m + 1
      · rw [h]
      · have hStep : ((List.range (m + 1)).map f).sum = ((List.range m).map f).sum + f m := by
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [hStep]
        exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
  have h1 := hAux n (by omega)
  have hK1 : ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k := by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [hK1] at h1
  omega

private lemma flatMap_range_getElem {α : Type} [Inhabited α] (f : Nat → List α)
    (n k r : Nat) (hk : k < n) (hr : r < (f k).length) :
    ((List.range n).flatMap f).getD (((List.range k).map fun x => (f x).length).sum + r) default =
      (f k).getD r default := by
  have hSp : List.range n = List.range k ++ [k] ++ (List.range (n - k - 1)).map (k + 1 + ·) := by
    apply List.ext_getElem (by simp only [List.length_range, List.length_append, List.length_singleton, List.length_map]; omega)
    intro i hi _; simp only [List.getElem_range]
    by_cases h1 : i < k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact h1)]; simp
    · by_cases h2 : i = k
      · subst h2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hSp, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hLenK : ((List.range k).flatMap f).length = ((List.range k).map fun x => (f x).length).sum := by
    induction k with | zero => rfl | succ m ih => simp [List.range_succ, List.flatMap_append]
  rw [List.getD_eq_getElem _ _ (by simp [hLenK]; omega),
      List.getElem_append_left (by simp [hLenK]; omega),
      List.getElem_append_right (by rw [hLenK]; omega)]
  have hSubR : ((List.range k).map fun x => (f x).length).sum + r - ((List.range k).flatMap f).length = r := by
    rw [hLenK]; omega
  simp only [hSubR, List.getD_eq_getElem _ _ hr]

private lemma sideF0Sig_len (a b c n : Nat) : (sideF0Sig a b c n).length = n + 1 := by
  cases n <;> simp [sideF0Sig]

private lemma d3_f0_sig_getD {K p1 p2 p3 : Nat}
    (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (hp3pos : 0 < p3) (hp3Lt : p3 < K) (u : Fin K) :
    let b1i := p1; let a2 := p2 - p1 - 1; let b2i := p3 - p2; let a0 := K - 1 - p3
    let sig := sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])
    sig.getD u.val default =
      if u.val = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u.val < p1 then (1, #[])
      else if u.val = p1 then (2, #[(2, 1)])
      else if u.val < p2 then (2, #[])
      else if u.val = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u.val < p3 then (1, #[])
      else if u.val = p3 then (0, #[(0, 1)])
      else (0, #[]) := by
  intro b1i a2 b2i a0 sig
  have hL1 : (sideF0Sig 0 1 2 b1i).length = p1 + 1 := sideF0Sig_len 0 1 2 b1i
  have hL2 : (sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[])).length = p2 := by
    simp [hL1, a2]; omega
  have hL3 : (sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i).length = p3 + 1 := by
    rw [List.length_append, hL2, sideF0Sig_len]; dsimp [b2i]; omega
  have hSigL : sig.length = K := by
    show (sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])).length = K
    rw [List.length_append, hL3, List.length_replicate]; dsimp [a0]; omega
  rw [List.getD_eq_getElem _ _ (by rw [hSigL]; exact u.isLt)]
  have hSideG (a b c n k : Nat) (hk : k < n + 1) :
      (sideF0Sig a b c n)[k]'(by rw [sideF0Sig_len]; exact hk) =
        if n = 0 then (c, #[(b, a), (c, b)])
        else if k = 0 then (b, #[(b, a)])
        else if k < n then (b, #[])
        else (c, #[(c, b)]) := by
    cases n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sideF0Sig]
      by_cases h0 : k = 0
      · subst h0; simp
      · rw [ite_eq_right h0]
        by_cases hlt : k < m + 1
        · rw [ite_eq_left hlt, List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp
        · have hkm : k = m + 1 := by omega
          subst hkm; rw [ite_eq_right (Nat.lt_irrefl _), List.getElem_append_right (by simp)]
          simp
  change (sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++
    List.replicate a0 (0, #[]))[u.val]'(by change u.val < sig.length; rw [hSigL]; exact u.isLt) = _
  by_cases h0 : u.val = 0
  · rw [ite_eq_left h0, List.getElem_append_left (by rw [hL3]; omega),
        List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_left (by rw [hL1]; omega)]
    rw [hSideG 0 1 2 b1i u.val (by omega)]
    by_cases hp1 : p1 = 0 <;> simp [b1i, hp1, h0]
  · rw [ite_eq_right h0]
    by_cases h1 : u.val < p1
    · rw [ite_eq_left h1, List.getElem_append_left (by rw [hL3]; omega),
          List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_left (by rw [hL1]; omega)]
      rw [hSideG 0 1 2 b1i u.val (by omega)]; simp [b1i, h0, h1, show p1 ≠ 0 by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : u.val = p1
      · rw [ite_eq_left h2, List.getElem_append_left (by rw [hL3]; omega),
            List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_left (by rw [hL1]; omega)]
        rw [hSideG 0 1 2 b1i u.val (by omega)]; simp [b1i, h2, show p1 ≠ 0 by omega]
      · rw [ite_eq_right h2]
        by_cases h3 : u.val < p2
        · rw [ite_eq_left h3, List.getElem_append_left (by rw [hL3]; omega),
              List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_right (by rw [hL1]; omega)]
          simp
        · rw [ite_eq_right h3]
          by_cases h4 : u.val = p2
          · rw [ite_eq_left h4, List.getElem_append_left (by rw [hL3]; omega),
                List.getElem_append_right (by rw [hL2]; omega)]
            simp only [hL2, h4, Nat.sub_self]
            rw [hSideG 2 1 0 b2i 0 (by omega)]
            by_cases hp : p2 = p3 <;> simp [b2i, hp, show p3 - p2 = 0 ↔ p2 = p3 by omega]
          · rw [ite_eq_right h4]
            by_cases h5 : u.val < p3
            · rw [ite_eq_left h5, List.getElem_append_left (by rw [hL3]; omega),
                  List.getElem_append_right (by rw [hL2]; omega)]
              have hk := hSideG 2 1 0 b2i (u.val - p2) (by dsimp [b2i]; omega)
              simp only [hL2]; rw [hk]
              simp [b2i, show ¬(p3 - p2 = 0) by omega, show ¬(u.val - p2 = 0) by omega,
                    show u.val - p2 < p3 - p2 by omega]
            · rw [ite_eq_right h5]
              by_cases h6 : u.val = p3
              · rw [ite_eq_left h6, List.getElem_append_left (by rw [hL3]; omega),
                    List.getElem_append_right (by rw [hL2]; omega)]
                have hk := hSideG 2 1 0 b2i (u.val - p2) (by dsimp [b2i]; omega)
                simp only [hL2]; rw [hk]
                simp [b2i, show ¬(p3 - p2 = 0) by omega, h6]
              · rw [ite_eq_right h6, List.getElem_append_right (by rw [hL3]; omega)]
                simp

private lemma shiftD3BaseCycle_gen (D : C30) (hd3 : deepCount D = 3)
    (B : D3BaseCycle D hd3) (p0 : Nat) :
    ∃ B' : D3BaseCycle D hd3, ∃ hL' : B'.C.length = B.C.length,
      (∀ u : Fin B.C.length,
        B'.C.vertex (u.cast hL'.symm) =
          B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∧
      (∀ u : Fin B.C.length,
        (B'.st (u.cast hL'.symm)).vR =
          (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vR ∧
        (B'.st (u.cast hL'.symm)).vL =
          (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL ∧
        (B'.st (u.cast hL'.symm)).ddsF =
          (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF ∧
        (B'.st (u.cast hL'.symm)).ddsV =
          (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsV) := by
  let rotIdx (i : Fin B.C.length) : Fin B.C.length :=
    ⟨(p0 + i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
  have hRotInj : Function.Injective rotIdx := fun a b h => by
    have hv := congrArg Fin.val h; dsimp [rotIdx] at hv
    have := congrArg (fun x => (x + B.C.length - p0 % B.C.length) % B.C.length) hv
    rw [add_mod_sub_cancel B.C.length_pos a.isLt, add_mod_sub_cancel B.C.length_pos b.isLt] at this
    exact Fin.ext this
  have hRotFin (i : Fin B.C.length) : rotIdx (finRotate B.C.length i) = finRotate B.C.length (rotIdx i) := by
    apply Fin.ext; dsimp [rotIdx]; rw [finRotate_val, finRotate_val, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hRotSym (i : Fin B.C.length) : rotIdx ((finRotate B.C.length).symm i) = (finRotate B.C.length).symm (rotIdx i) := by
    apply (finRotate B.C.length).injective; rw [(finRotate B.C.length).apply_symm_apply, ← hRotFin, (finRotate B.C.length).apply_symm_apply]
  let C' : SimpleCycle (deepRingEdges D) := {
    length := B.C.length, length_pos := B.C.length_pos
    vertex := fun i => B.C.vertex (rotIdx i)
    vertex_injective := B.C.vertex_injective.comp hRotInj
    edge_mem := fun i => by rw [hRotFin i]; exact B.C.edge_mem (rotIdx i) }
  have hImg' : Finset.univ.image C'.vertex = deepShellSites D := by
    rw [← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨i, hi⟩ => ⟨rotIdx i, hi⟩, fun ⟨j, hj⟩ =>
      ⟨⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩,
       by have : rotIdx ⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ = j :=
            Fin.ext (mod_add_sub_eq B.C.length_pos j.isLt); rwa [this]⟩⟩
  exact ⟨{
    C := C', hGe4 := B.hGe4, st := fun i => B.st (rotIdx i), hImgDS := hImg'
    hS := fun i => B.hS (rotIdx i)
    hNext := fun i => by show B.C.vertex (rotIdx (finRotate B.C.length i)) = _; rw [hRotFin i]; exact B.hNext (rotIdx i)
    hPrev := fun i => by show B.C.vertex (rotIdx ((finRotate B.C.length).symm i)) = _; rw [hRotSym i]; exact B.hPrev (rotIdx i)
    hVRL := fun i => by show (B.st (rotIdx i)).vR = (B.st (rotIdx (finRotate B.C.length i))).vL; rw [hRotFin i]; exact B.hVRL (rotIdx i)
    hFOutInj := fun a b h => hRotInj (B.hFOutInj h)
    hDdsUniq := fun f hf => by
      obtain ⟨k, hk, hU⟩ := B.hDdsUniq f hf
      let k0 : Fin B.C.length := ⟨(k.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
      have hk0 : rotIdx k0 = k := Fin.ext (mod_add_sub_eq B.C.length_pos k.isLt)
      refine ⟨k0, ?_, fun j hj => hRotInj ((hU _ hj).trans hk0.symm)⟩
      change f ∈ (B.st (rotIdx k0)).ddsF; rwa [hk0]
    hSumDds := by
      let e : Fin B.C.length ≃ Fin B.C.length := Equiv.ofBijective rotIdx
        ((Fintype.bijective_iff_injective_and_card rotIdx).mpr ⟨hRotInj, rfl⟩)
      exact (Fintype.sum_equiv e (fun i => (B.st (rotIdx i)).ddsF.length) (fun k => (B.st k).ddsF.length) fun _ => rfl).trans B.hSumDds
    hEulerD := B.hEulerD, hDddLe1 := B.hDddLe1
    hDssDir := fun i => by
      show dirE (B.st (rotIdx i)).fOut =
        {(B.C.vertex (rotIdx i), B.C.vertex (rotIdx (finRotate B.C.length i))),
         (B.C.vertex (rotIdx (finRotate B.C.length i)), (B.st (rotIdx i)).vR),
         ((B.st (rotIdx i)).vR, B.C.vertex (rotIdx i))}
      rw [hRotFin i]; exact B.hDssDir (rotIdx i)
    hSddDir := fun i r => B.hSddDir (rotIdx i) r
  }, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private noncomputable def reflectD3StarGen (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (B : D3BaseCycle D hd3) (i : Fin B.C.length)
    (revIdx : Fin B.C.length → Fin B.C.length)
    (hEdgeR : ∀ j : Fin B.C.length,
      (B.C.vertex (revIdx j), B.C.vertex (revIdx (finRotate B.C.length j))) ∈ deepRingEdges (reflectCover D))
    (hRevFin : ∀ j : Fin B.C.length, revIdx (finRotate B.C.length j) = (finRotate B.C.length).symm (revIdx j))
    (hRevSym : ∀ j : Fin B.C.length, revIdx ((finRotate B.C.length).symm j) = finRotate B.C.length (revIdx j))
    (hMem : B.C.vertex (revIdx i) ∈ deepShellSites (reflectCover D)) :
    DeepRingStarData (reflectCover D) (B.C.vertex (revIdx i)) :=
  let D' := reflectCover D
  let hT' := reflectCover_residualTarget D hT
  have hDeep' : DeepSites D' = DeepSites D := reflectCover_DeepSites D
  have hConn' := deepGraphConnected_of_m30 D' hT' hm30
  let st0 := B.st (revIdx i)
  { sNext := st0.sPrev, sPrev := st0.sNext, vR := st0.vL, vL := st0.vR
    fOut := reflectFaceEquiv D st0.fIn, fIn := reflectFaceEquiv D st0.fOut
    ddsF := st0.ddsF.reverse.map (reflectFaceEquiv D), ddsV := st0.ddsV.reverse
    hLen := by simp [st0.hLen]
    vR_mem := by rw [reflectCover_DeepSites]; exact st0.vL_mem
    vL_mem := by rw [reflectCover_DeepSites]; exact st0.vR_mem
    out_eq := by
      have hBase := deepRingEdges_star_data D' hConn' (B.C.vertex (revIdx i)) hMem
      have hM : (B.C.vertex (revIdx i), st0.sPrev) ∈ outgoing (deepRingEdges D') (B.C.vertex (revIdx i)) :=
        Finset.mem_filter.mpr ⟨by rw [← B.hPrev (revIdx i), ← hRevFin i]; exact hEdgeR i, rfl⟩
      rw [hBase.out_eq, Finset.mem_singleton] at hM; rw [hBase.out_eq, hM]
    in_eq := by
      have hBase := deepRingEdges_star_data D' hConn' (B.C.vertex (revIdx i)) hMem
      have hM : (st0.sNext, B.C.vertex (revIdx i)) ∈ incoming (deepRingEdges D') (B.C.vertex (revIdx i)) :=
        Finset.mem_filter.mpr ⟨by
          have h := hEdgeR ((finRotate B.C.length).symm i)
          rw [(finRotate B.C.length).apply_symm_apply, hRevSym i, B.hNext (revIdx i)] at h; exact h, rfl⟩
      rw [hBase.in_eq, Finset.mem_singleton] at hM; rw [hBase.in_eq, hM]
    fOut_dss := by
      simp only [dssFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
        Finset.mem_univ, true_and, reflectFaceEquiv_val]
      rw [hDeep']; exact (Finset.mem_filter.mp st0.fIn_dss).2
    fOut_val := by
      change st0.fIn.val = _; rw [st0.fIn_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    fOut_dir := reflectCover_directedEdge_swap D st0.fIn st0.fIn_dir
    fIn_dss := by
      simp only [dssFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
        Finset.mem_univ, true_and, reflectFaceEquiv_val]
      rw [hDeep']; exact (Finset.mem_filter.mp st0.fOut_dss).2
    fIn_val := by
      change st0.fOut.val = _; rw [st0.fOut_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    fIn_dir := reflectCover_directedEdge_swap D st0.fOut st0.fOut_dir
    ddsLen_eq := by
      simp only [List.length_map, List.length_reverse]; rw [st0.ddsLen_eq]
      unfold deepDegree; rw [reflectCover_neighbors, hDeep']
    ddsV_mem := fun v hv => by rw [hDeep']; exact st0.ddsV_mem v (List.mem_reverse.mp hv)
    ddsV_head := by rw [List.head?_reverse]; exact st0.ddsV_last
    ddsV_last := by rw [List.getLast?_reverse]; exact st0.ddsV_head
    ddsF_verts := fun r hr => by
      have hL : r < st0.ddsF.length := by simpa using hr
      have hM : st0.ddsF.length - 1 - r < st0.ddsF.length := by omega
      simp only [List.getElem_map, List.getElem_reverse, reflectFaceEquiv_val]
      rw [st0.ddsF_verts (st0.ddsF.length - 1 - r) hM]
      have i1 : st0.ddsV.length - 1 - (r + 1) = st0.ddsF.length - 1 - r := by rw [st0.hLen]; omega
      have i2 : st0.ddsV.length - 1 - r = st0.ddsF.length - 1 - r + 1 := by rw [st0.hLen]; omega
      simp only [i1, i2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    ddsF_nodup := List.Nodup.map (reflectFaceEquiv D).injective (List.nodup_reverse.mpr st0.ddsF_nodup)
    ddsF_iff := fun f' => by
      simp only [List.mem_map, List.mem_reverse, Finset.mem_inter,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces, Finset.mem_filter, Finset.mem_univ, true_and,
        ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces]
      have hIf := st0.ddsF_iff ((reflectFaceEquiv D).symm f')
      simp only [Finset.mem_inter, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces,
        Finset.mem_filter, Finset.mem_univ, true_and, ddsFaces,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces] at hIf
      constructor
      · rintro ⟨f, hf, rfl⟩
        have h := (st0.ddsF_iff f).mp hf
        simp only [Finset.mem_inter, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces, Finset.mem_filter,
          Finset.mem_univ, true_and, ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces] at h
        rw [show (reflectFaceEquiv D f).val = f.val from rfl, hDeep']; exact h
      · intro h; rw [hDeep'] at h
        exact ⟨(reflectFaceEquiv D).symm f', hIf.mpr h, (reflectFaceEquiv D).apply_symm_apply f'⟩ }

set_option maxHeartbeats 600000 in
private theorem reflectD3BaseCycle_gen (D : C30) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3) (B : D3BaseCycle D hd3) :
    ∃ (B' : D3BaseCycle (reflectCover D) ((reflectCover_deepCount D).trans hd3))
      (hL : B'.C.length = B.C.length),
      ∀ (u : Fin B.C.length),
        let revIdx : Fin B.C.length := ⟨(B.C.length - 1 - u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
        B'.C.vertex (u.cast hL.symm) = B.C.vertex revIdx ∧
        (B'.st (u.cast hL.symm)).vR = (B.st revIdx).vL ∧
        (B'.st (u.cast hL.symm)).ddsF = ((B.st revIdx).ddsF.reverse.map (reflectFaceEquiv D)) ∧
        (B'.st (u.cast hL.symm)).ddsV = (B.st revIdx).ddsV.reverse := by
  classical
  let D' := reflectCover D
  let hT' := reflectCover_residualTarget D hT
  let revIdx (i : Fin B.C.length) : Fin B.C.length :=
    ⟨(B.C.length - 1 - i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
  have hRevInv (j : Fin B.C.length) : revIdx (revIdx j) = j := Fin.ext (by
    dsimp [revIdx]; have := j.isLt
    rw [Nat.mod_eq_of_lt (by omega : B.C.length - 1 - j.val < B.C.length),
        Nat.mod_eq_of_lt (by omega : B.C.length - 1 - (B.C.length - 1 - j.val) < B.C.length)]; omega)
  have hRevInj : Function.Injective revIdx := fun a b h => by
    have := congrArg revIdx h; rwa [hRevInv, hRevInv] at this
  have hRevFin (i : Fin B.C.length) :
      revIdx (finRotate B.C.length i) = (finRotate B.C.length).symm (revIdx i) := by
    apply (finRotate B.C.length).injective; rw [(finRotate B.C.length).apply_symm_apply]
    apply Fin.ext; rw [finRotate_val]; dsimp [revIdx]; rw [finRotate_val]; have hi := i.isLt
    by_cases c : i.val + 1 < B.C.length
    · rw [Nat.mod_eq_of_lt c,
          Nat.mod_eq_of_lt (by omega : B.C.length - 1 - (i.val + 1) < B.C.length),
          show B.C.length - 1 - (i.val + 1) + 1 = B.C.length - 1 - i.val by omega]
    · rw [show i.val + 1 = B.C.length by omega, Nat.mod_self, Nat.sub_zero,
          Nat.mod_eq_of_lt (by omega : B.C.length - 1 < B.C.length),
          show B.C.length - 1 + 1 = B.C.length by omega, Nat.mod_self,
          show B.C.length - 1 - i.val = 0 by omega, Nat.zero_mod]
  have hRevSym (i : Fin B.C.length) :
      revIdx ((finRotate B.C.length).symm i) = finRotate B.C.length (revIdx i) := by
    have := hRevFin ((finRotate B.C.length).symm i)
    rw [(finRotate B.C.length).apply_symm_apply] at this
    exact ((congrArg (finRotate B.C.length) this).trans ((finRotate B.C.length).apply_symm_apply _)).symm
  have hDeep' : DeepSites D' = DeepSites D := reflectCover_DeepSites D
  have hConn' := deepGraphConnected_of_m30 D' hT' hm30
  have hEdgeR (i : Fin B.C.length) :
      (B.C.vertex (revIdx i), B.C.vertex (revIdx (finRotate B.C.length i))) ∈ deepRingEdges D' := by
    refine (deepRingEdges_mem_iff D' hConn' _ _).mpr ⟨reflectFaceEquiv D (B.st (revIdx i)).fIn, ?_, ?_, ?_, ?_⟩
    · simp only [dssFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
        Finset.mem_univ, true_and, reflectFaceEquiv_val]
      rw [hDeep']; exact (Finset.mem_filter.mp (B.st (revIdx i)).fIn_dss).2
    · rw [hDeep']; exact Finset.disjoint_left.mp (disjoint_shell_deep D) (B.hS _)
    · rw [hDeep']; exact Finset.disjoint_left.mp (disjoint_shell_deep D) (B.hS _)
    · rw [hRevFin i, B.hPrev (revIdx i)]; exact reflectCover_directedEdge_swap D _ (B.st (revIdx i)).fIn_dir
  let C' : SimpleCycle (deepRingEdges D') :=
    { length := B.C.length, length_pos := B.C.length_pos
      vertex := fun i => B.C.vertex (revIdx i)
      vertex_injective := B.C.vertex_injective.comp hRevInj
      edge_mem := hEdgeR }
  have hDSEq : deepShellSites D' = deepShellSites D := by
    ext s; simp only [deepShellSites, Finset.mem_filter]
    rw [show ShellSites D' = ShellSites D from DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_ShellSites D, hDeep']
    have hEqA (v : Fin D.m) : VoronoiAdjacent D'.center s v ↔ VoronoiAdjacent D.center s v := by
      rw [← mem_neighbors, ← mem_neighbors, reflectCover_neighbors D s]
    simp only [hEqA]; rfl
  have hImg' : Finset.univ.image C'.vertex = deepShellSites D' := by
    rw [hDSEq, ← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨i, hi⟩ => ⟨revIdx i, hi⟩, fun ⟨j, hj⟩ => ⟨revIdx j, by rw [hRevInv]; exact hj⟩⟩
  let st' (i : Fin C'.length) : DeepRingStarData D' (C'.vertex i) :=
    reflectD3StarGen D hT hm30 hd3 B i revIdx hEdgeR hRevFin hRevSym
      (hImg' ▸ Finset.mem_image_of_mem C'.vertex (Finset.mem_univ i))
  let B' : D3BaseCycle D' ((reflectCover_deepCount D).trans hd3) :=
    { C := C', hGe4 := B.hGe4, st := st', hImgDS := hImg'
      hS := fun i => (Finset.mem_filter.mp (hImg' ▸ Finset.mem_image_of_mem C'.vertex (Finset.mem_univ i))).1
      hNext := fun i => by change B.C.vertex (revIdx (finRotate B.C.length i)) = (B.st (revIdx i)).sPrev; rw [hRevFin i]; exact B.hPrev (revIdx i)
      hPrev := fun i => by change B.C.vertex (revIdx ((finRotate B.C.length).symm i)) = (B.st (revIdx i)).sNext; rw [hRevSym i]; exact B.hNext (revIdx i)
      hVRL := fun i => by
        change (B.st (revIdx i)).vL = (B.st (revIdx (finRotate B.C.length i))).vR
        rw [hRevFin i]
        have h := B.hVRL ((finRotate B.C.length).symm (revIdx i))
        rw [(finRotate B.C.length).apply_symm_apply] at h; exact h.symm
      hFOutInj := fun a b h => by
        change reflectFaceEquiv D (B.st (revIdx a)).fIn = reflectFaceEquiv D (B.st (revIdx b)).fIn at h
        have hF := (reflectFaceEquiv D).injective h
        have h1 : (B.st (revIdx a)).fIn = (B.st ((finRotate B.C.length).symm (revIdx a))).fOut := by
          have := directed_edge_unique D.normalizedCover (B.st (revIdx a)).fIn
            (B.st ((finRotate B.C.length).symm (revIdx a))).fOut
            (B.C.vertex ((finRotate B.C.length).symm (revIdx a)), B.C.vertex (revIdx a))
            (by rw [B.hPrev]; exact (B.st _).fIn_dir)
            (by have hh := (B.st ((finRotate B.C.length).symm (revIdx a))).fOut_dir
                rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at hh; exact hh)
          exact this
        have h2 : (B.st (revIdx b)).fIn = (B.st ((finRotate B.C.length).symm (revIdx b))).fOut := by
          have := directed_edge_unique D.normalizedCover (B.st (revIdx b)).fIn
            (B.st ((finRotate B.C.length).symm (revIdx b))).fOut
            (B.C.vertex ((finRotate B.C.length).symm (revIdx b)), B.C.vertex (revIdx b))
            (by rw [B.hPrev]; exact (B.st _).fIn_dir)
            (by have hh := (B.st ((finRotate B.C.length).symm (revIdx b))).fOut_dir
                rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at hh; exact hh)
          exact this
        rw [h1, h2] at hF
        exact hRevInj ((finRotate B.C.length).symm.injective (B.hFOutInj hF))
      hDdsUniq := fun f' hf' => by
        have hf : (reflectFaceEquiv D).symm f' ∈ ddsFaces D := by
          simp only [ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
            Finset.mem_univ, true_and] at hf' ⊢
          rw [show ((reflectFaceEquiv D).symm f').val = f'.val from rfl, ← hDeep']; exact hf'
        obtain ⟨k, hk, hU⟩ := B.hDdsUniq _ hf
        refine ⟨revIdx k, ?_, fun j hj => ?_⟩
        · change f' ∈ ((B.st (revIdx (revIdx k))).ddsF.reverse.map (reflectFaceEquiv D))
          rw [hRevInv]; exact List.mem_map.mpr ⟨_, List.mem_reverse.mpr hk, (reflectFaceEquiv D).apply_symm_apply f'⟩
        · change f' ∈ ((B.st (revIdx j)).ddsF.reverse.map (reflectFaceEquiv D)) at hj
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
          have hg' : g ∈ (B.st (revIdx j)).ddsF := List.mem_reverse.mp hg
          have hEq : revIdx j = k := hU (revIdx j) (by simpa using hg')
          have := congrArg revIdx hEq; rwa [hRevInv] at this
      hSumDds := by
        have hCard : (ddsFaces D').card = (ddsFaces D).card := by
          refine Finset.card_bij (fun f' _ => (reflectFaceEquiv D).symm f')
            (fun f' hf' => by
              simp only [ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
                Finset.mem_univ, true_and] at hf' ⊢
              rw [show ((reflectFaceEquiv D).symm f').val = f'.val from rfl, ← hDeep']; exact hf')
            (fun _ _ _ _ h => (reflectFaceEquiv D).symm.injective h)
            (fun f hf => ⟨reflectFaceEquiv D f, by
              simp only [ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
                Finset.mem_univ, true_and] at hf ⊢
              rw [reflectFaceEquiv_val, hDeep']; exact hf, (reflectFaceEquiv D).symm_apply_apply f⟩)
        rw [hCard, ← B.hSumDds]
        let e : Fin B.C.length ≃ Fin B.C.length :=
          Equiv.ofBijective revIdx ((Fintype.bijective_iff_injective_and_card revIdx).mpr ⟨hRevInj, rfl⟩)
        exact Fintype.sum_equiv e (fun i => (st' i).ddsF.length) (fun k => (B.st k).ddsF.length) fun i => by
          change ((B.st (revIdx i)).ddsF.reverse.map (reflectFaceEquiv D)).length = (B.st (revIdx i)).ddsF.length
          simp
      hEulerD := by
        have hCard : (ddsFaces D').card = (ddsFaces D).card := by
          refine Finset.card_bij (fun f' _ => (reflectFaceEquiv D).symm f')
            (fun f' hf' => by
              simp only [ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
                Finset.mem_univ, true_and] at hf' ⊢
              rw [show ((reflectFaceEquiv D).symm f').val = f'.val from rfl, ← hDeep']; exact hf')
            (fun _ _ _ _ h => (reflectFaceEquiv D).symm.injective h)
            (fun f hf => ⟨reflectFaceEquiv D f, by
              simp only [ddsFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter,
                Finset.mem_univ, true_and] at hf ⊢
              rw [reflectFaceEquiv_val, hDeep']; exact hf, (reflectFaceEquiv D).symm_apply_apply f⟩)
        rw [hCard, reflectCover_dddFaces_card]; exact B.hEulerD
      hDddLe1 := by rw [reflectCover_dddFaces_card]; exact B.hDddLe1
      hDssDir := fun i => by
        change dirE (reflectFaceEquiv D (B.st (revIdx i)).fIn) = _
        have hD0 := (B.st (revIdx i)).fIn_dir
        have hV0 := (B.st (revIdx i)).fIn_val
        have hD' : dirE (reflectFaceEquiv D (B.st (revIdx i)).fIn) =
            {((B.st (revIdx i)).sPrev, (B.st (revIdx i)).vL),
             ((B.st (revIdx i)).vL, B.C.vertex (revIdx i)),
             (B.C.vertex (revIdx i), (B.st (revIdx i)).sPrev)} := by
          have hFull : dirE (B.st (revIdx i)).fIn =
              {((B.st (revIdx i)).sPrev, B.C.vertex (revIdx i)),
               (B.C.vertex (revIdx i), (B.st (revIdx i)).vL),
               ((B.st (revIdx i)).vL, (B.st (revIdx i)).sPrev)} := by
            have h := B.hDssDir ((finRotate B.C.length).symm (revIdx i))
            have hEqF : (B.st ((finRotate B.C.length).symm (revIdx i))).fOut = (B.st (revIdx i)).fIn :=
              directed_edge_unique D.normalizedCover
                (B.st ((finRotate B.C.length).symm (revIdx i))).fOut (B.st (revIdx i)).fIn
                (B.C.vertex ((finRotate B.C.length).symm (revIdx i)), B.C.vertex (revIdx i))
                (by have hh := (B.st ((finRotate B.C.length).symm (revIdx i))).fOut_dir
                    rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at hh; exact hh)
                (by rw [B.hPrev]; exact (B.st (revIdx i)).fIn_dir)
            rw [hEqF, (finRotate B.C.length).apply_symm_apply] at h
            have hV := B.hVRL ((finRotate B.C.length).symm (revIdx i))
            rw [(finRotate B.C.length).apply_symm_apply] at hV
            rw [hV] at h
            have hP := B.hPrev (revIdx i)
            exact h.trans (by rw [hP])
          ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro he
            have hr := reflectCover_dirE_symm he
            rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D _) = (B.st (revIdx i)).fIn from rfl] at hr
            rw [hFull] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with h | h | h
            · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
            · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
            · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          · intro he
            rcases he with rfl | rfl | rfl <;>
              exact reflectCover_directedEdge_swap D _ (show _ ∈ dirE _ by rw [hFull]; simp)
        rw [hD']; change _ = {(B.C.vertex (revIdx i), B.C.vertex (revIdx (finRotate B.C.length i))),
          (B.C.vertex (revIdx (finRotate B.C.length i)), (B.st (revIdx i)).vL),
          ((B.st (revIdx i)).vL, B.C.vertex (revIdx i))}
        rw [hRevFin i, B.hPrev (revIdx i)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      hSddDir := fun i r => by
        let st0 := B.st (revIdx i)
        have hL : r.val < st0.ddsF.length := by simpa [st', reflectD3StarGen, st0] using r.isLt
        let r0 : Fin st0.ddsF.length := ⟨st0.ddsF.length - 1 - r.val, by omega⟩
        have hD0 := B.hSddDir (revIdx i) r0
        dsimp only at hD0 ⊢
        have hF : (st' i).ddsF[r.val]'r.isLt = reflectFaceEquiv D (st0.ddsF[r0.val]'r0.isLt) := by
          simp [st', reflectD3StarGen, st0, r0]
        have hIdx1 : st0.ddsV.length - 1 - (r.val + 1) = r0.val := by have := st0.hLen; dsimp [r0]; omega
        have hIdx2 : st0.ddsV.length - 1 - r.val = r0.val + 1 := by have := st0.hLen; dsimp [r0]; omega
        have hV1 : (st' i).ddsV[r.val + 1]'(by rw [(st' i).hLen]; exact Nat.add_lt_add_right r.isLt 1) =
            st0.ddsV[r0.val]'(by rw [st0.hLen]; exact Nat.lt_trans r0.isLt (Nat.lt_succ_self _)) := by
          simp only [st', reflectD3StarGen, st0, List.getElem_reverse]; congr 1
        have hV2 : (st' i).ddsV[r.val]'(by rw [(st' i).hLen]; exact Nat.lt_trans r.isLt (Nat.lt_succ_self _)) =
            st0.ddsV[r0.val + 1]'(by rw [st0.hLen]; exact Nat.add_lt_add_right r0.isLt 1) := by
          simp only [st', reflectD3StarGen, st0, List.getElem_reverse]; congr 1
        rw [hF, hV1, hV2]
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he
          have hr := reflectCover_dirE_symm he
          change (e.2, e.1) ∈ dirE (st0.ddsF[r0.val]'r0.isLt) at hr
          rw [hD0] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with h | h | h
          · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        · intro he
          rcases he with rfl | rfl | rfl
          · exact reflectCover_directedEdge_swap D _ (show _ ∈ dirE _ by rw [hD0]; simp [C', st0])
          · exact reflectCover_directedEdge_swap D _ (show _ ∈ dirE _ by rw [hD0]; simp [st0])
          · exact reflectCover_directedEdge_swap D _ (show _ ∈ dirE _ by rw [hD0]; simp [C', st0]) }
  exact ⟨B', rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma d3_f0_step_ord' {L : Nat} (_hL : 0 < L)
    (q0 q1 q2 q3 r0 r1 r2 r3 : Fin L × Nat)
    (shR : Nat) (hShLt : shR < 4)
    (hSh : ∀ m (hm : m < 4), ([r0, r1, r2, r3][m]'(by simp; exact hm)) =
      ([q0, q1, q2, q3][(shR + m) % 4]'(by simp; exact Nat.mod_lt _ (by decide))))
    (hMonoQ : ∀ x y (hx : x < 4) (hy : y < 4), x ≤ y →
      let a := [q0, q1, q2, q3][x]'(by simp; exact hx)
      let b := [q0, q1, q2, q3][y]'(by simp; exact hy)
      a.1.val < b.1.val ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
    (hp30_ne : r3.1 ≠ r0.1)
    (m1 m2 : Nat) (h1 : m1 < 4) (h2 : m2 < 4) (hle : m1 ≤ m2) :
    let off (i : Fin L) := (i.val + L - r0.1.val) % L
    let rs : List (Fin L × Nat) := [r0, r1, r2, r3]
    off rs[m1].1 < off rs[m2].1 ∨ (off rs[m1].1 = off rs[m2].1 ∧ rs[m1].2 ≤ rs[m2].2) := by
  intro off rs
  have h0q : r0 = [q0, q1, q2, q3][shR]'(by simp; exact hShLt) := by
    simpa [Nat.mod_eq_of_lt hShLt] using hSh 0 (by decide)
  have h3q : r3 = [q0, q1, q2, q3][(shR + 3) % 4]'(by simp; exact Nat.mod_lt _ (by decide)) := hSh 3 (by decide)
  change off ([r0, r1, r2, r3][m1]'(by simp; exact h1)).1 < off ([r0, r1, r2, r3][m2]'(by simp; exact h2)).1 ∨ _
  rw [hSh m1 h1, hSh m2 h2]
  have hM0 (q : Fin L × Nat) (hM : r0.1.val ≤ q.1.val) : off q.1 = q.1.val - r0.1.val := by
    dsimp [off]; rw [show q.1.val + L - r0.1.val = (q.1.val - r0.1.val) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hM1 (q : Fin L × Nat) (hM : q.1.val < r0.1.val) : off q.1 = q.1.val + L - r0.1.val :=
    Nat.mod_eq_of_lt (by omega)
  have hExf (k : Nat) (hk1 : k ≤ shR + 3 - 4) (hsh : 4 ≤ shR + 3)
      (he2 : ([q0, q1, q2, q3][k]'(by simp; omega)).1 = r0.1) : False := by
    have hm3 := hMonoQ k (shR + 3 - 4) (by omega) (by omega) hk1
    have hm30 := hMonoQ (shR + 3 - 4) shR (by omega) hShLt (by omega)
    dsimp only at hm3 hm30; rw [← h0q] at hm30
    have hEq3 : [q0, q1, q2, q3][shR + 3 - 4]'(by simp; omega) = r3 := by
      simpa [show (shR + 3) % 4 = shR + 3 - 4 by omega] using h3q.symm
    rw [hEq3] at hm3 hm30
    have hLe1 : ([q0, q1, q2, q3][k]'(by simp; omega)).1.val ≤ r3.1.val := hm3.elim le_of_lt (fun h => by rw [h.1])
    have hLe2 : r3.1.val ≤ r0.1.val := hm30.elim le_of_lt (fun h => by rw [h.1])
    have hEqV : ([q0, q1, q2, q3][k]'(by simp; omega)).1.val = r0.1.val := congrArg Fin.val he2
    exact hp30_ne (Fin.ext (by omega))
  by_cases c1 : shR + m1 < 4 <;> by_cases c2 : shR + m2 < 4
  · simp only [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2]
    have hm0 := hMonoQ shR (shR + m1) hShLt c1 (by omega)
    have hm1 := hMonoQ (shR + m1) (shR + m2) c1 c2 (by omega)
    dsimp only at hm0 hm1; rw [← h0q] at hm0
    rcases hm0 with hl0 | ⟨he0, _⟩ <;> rcases hm1 with hl1 | ⟨he1, hle1⟩
    · rw [hM0 _ hl0.le, hM0 _ (hl0.trans hl1).le]; exact Or.inl (by omega)
    · rw [he1]; exact Or.inr ⟨rfl, hle1⟩
    · rw [← he0, hM0 _ le_rfl, hM0 _ (by rw [he0]; exact hl1.le)]; exact Or.inl (by rw [congrArg Fin.val he0]; omega)
    · rw [he1]; exact Or.inr ⟨rfl, hle1⟩
  · simp only [Nat.mod_eq_of_lt c1, show (shR + m2) % 4 = shR + m2 - 4 by omega]
    have hm0 := hMonoQ shR (shR + m1) hShLt c1 (by omega)
    have hm2 := hMonoQ (shR + m2 - 4) shR (by omega) hShLt (by omega)
    dsimp only at hm0 hm2; rw [← h0q] at hm0 hm2
    rcases hm2 with hl2 | ⟨he2, _⟩
    · rw [hM1 _ hl2]
      rcases hm0 with hl0 | ⟨he0, _⟩
      · rw [hM0 _ hl0.le]; exact Or.inl (by omega)
      · rw [← he0, hM0 _ le_rfl]; exact Or.inl (by omega)
    · exact (hExf (shR + m2 - 4) (by omega) (by omega) he2).elim
  · omega
  · simp only [show (shR + m1) % 4 = shR + m1 - 4 by omega, show (shR + m2) % 4 = shR + m2 - 4 by omega]
    have hm2 := hMonoQ (shR + m2 - 4) shR (by omega) hShLt (by omega)
    have hm1 := hMonoQ (shR + m1 - 4) (shR + m2 - 4) (by omega) (by omega) (by omega)
    dsimp only at hm2 hm1; rw [← h0q] at hm2
    rcases hm2 with hl2 | ⟨he2, _⟩
    · rcases hm1 with hl1 | ⟨he1, hle1⟩
      · rw [hM1 _ (hl1.trans hl2), hM1 _ hl2]; exact Or.inl (by omega)
      · rw [he1]; exact Or.inr ⟨rfl, hle1⟩
    · exact (hExf (shR + m2 - 4) (by omega) (by omega) he2).elim

set_option maxHeartbeats 800000 in
/-- **Unified `d = 3` Core-Signature Extractor** for ANY `B: D3BaseCycle D hd3` (`B.C.length = Kp`)
and ANY `excl` list containing `d3CoreTupleList D hT hm30 hd3` (`c1 ∈ {1, 2}` AND `c2 = 1`!). -/
theorem d3_base_extract_coreSig (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (B : D3BaseCycle D hd3) {Kp : Nat} (hCLen : B.C.length = Kp)
    {excl : List (List Nat)} (hInExcl : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    ∃ (B' : D3BaseCycle D hd3) (hL' : B'.C.length = Kp) (p0 : Nat)
      (zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}) (sig : D3CoreSig),
      sig.length = Kp ∧
      (∀ u : Fin Kp, B'.C.vertex (u.cast hL'.symm) =
        B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∧
      (∀ u : Fin Kp,
        let stU := B'.st (u.cast hL'.symm)
        let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) =
            (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) =
            (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) ∧
      (((dddFaces D).card = 0 ∧ sig ∈ enumD3F0CoreTups Kp excl) ∨
       ((dddFaces D).card = 1 ∧ sig ∈ enumD3F1CoreTups Kp excl ∧
        ∃ f : D.Face, f ∈ dddFaces D ∧
          dirE f = {((zBij 0).val, (zBij 1).val), ((zBij 1).val, (zBij 2).val),
                    ((zBij 2).val, (zBij 0).val)})) := by
  classical
  have hKpPos : 0 < Kp := by have := B.hGe4; omega
  have hDeepCard : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  let mkZBij := mkZBij_of_card D hDeepCard
  have hDeepDegEq (z : Fin D.m) (hz : z ∈ DeepSites D) :
      deepDegree D z = ((DeepSites D).filter fun w => w ≠ z ∧ VoronoiAdjacent D.center z w).card := by
    unfold deepDegree; congr 1; ext w; simp only [Finset.mem_inter, Finset.mem_filter, mem_neighbors]
    exact ⟨fun ⟨ha, hw⟩ => ⟨hw, ha.1.symm, ha⟩, fun ⟨hw, _, ha⟩ => ⟨ha, hw⟩⟩
  have hDegEq (z : Fin D.m) (hz : z ∈ DeepSites D) :
      siteDegree D z = deepDegree D z + shellNeighborDegree D z := by
    unfold siteDegree deepDegree shellNeighborDegree
    have hS' : neighbors D.center z ⊆ D.interiorSites := fun w hw =>
      (site_trichotomy D w).elim (fun hb => (not_adj_bnd_deep' D hz hb (mem_neighbors.mp hw)).elim)
        (fun hs => hs.elim (fun h => ShellSites_subset_interior D h) (fun h => DeepSites_subset_interior D h))
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D).symm)),
        ← Finset.inter_union_distrib_left, Finset.union_comm, shell_union_deep_eq_interior D,
        Finset.inter_eq_left.mpr hS']
  have hStepEnds' (B0 : D3BaseCycle D hd3) (i : Fin B0.C.length) (r : Nat) (hr : r < (B0.st i).ddsF.length) :
      (r = 0 → (B0.st i).ddsV[r]'(by rw [(B0.st i).hLen]; omega) = (B0.st i).vL) ∧
      (r + 1 = (B0.st i).ddsF.length → (B0.st i).ddsV[r + 1]'(by rw [(B0.st i).hLen]; omega) = (B0.st i).vR) := by
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last; have hl := (B0.st i).hLen
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · subst h0; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      simpa [show (B0.st i).ddsV.length - 1 = r + 1 by omega] using hb
  have hVL_eq_vR' (B0 : D3BaseCycle D hd3) (i : Fin B0.C.length) (h0 : (B0.st i).ddsF.length = 0) :
      (B0.st i).vL = (B0.st i).vR := by
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last
    have hl : (B0.st i).ddsV.length = 1 := by rw [(B0.st i).hLen, h0]
    cases hv : (B0.st i).ddsV with | nil => simp [hv] at hl | cons x xs =>
      cases xs with | nil => rw [hv] at ha hb; simp at ha hb; exact ha.symm.trans hb | cons _ _ => simp [hv] at hl
  have hMemV0' (B0 : D3BaseCycle D hd3) (i : Fin B0.C.length) (h0 : (B0.st i).ddsF.length = 0) (z : Fin D.m) :
      z ∈ (B0.st i).ddsV ↔ z = (B0.st i).vL := by
    have ha := (B0.st i).ddsV_head; have hl : (B0.st i).ddsV.length = 1 := by rw [(B0.st i).hLen, h0]
    cases hv : (B0.st i).ddsV with | nil => simp [hv] at hl | cons x xs =>
      cases xs with | nil => rw [hv] at ha; simp at ha; simp [ha] | cons _ _ => simp [hv] at hl
  have hMemV1' (B0 : D3BaseCycle D hd3) (i : Fin B0.C.length) (h1 : (B0.st i).ddsF.length = 1) (z : Fin D.m) :
      z ∈ (B0.st i).ddsV ↔ z = (B0.st i).vL ∨ z = (B0.st i).vR := by
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last
    have hl : (B0.st i).ddsV.length = 2 := by rw [(B0.st i).hLen, h1]
    cases hv : (B0.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => simp [hv] at hl | cons y ys =>
      cases ys with | nil => rw [hv] at ha hb; simp at ha hb; simp [ha, hb] | cons _ _ => simp [hv] at hl
  have hDddCases : (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 := by have := B.hDddLe1; omega
  rcases hDddCases with hF0 | hF1
  · -- **`f = 0` (`P_3` path)**
    have hSum4 : (∑ i : Fin B.C.length, (B.st i).ddsF.length) = 4 := by rw [B.hSumDds]; have := B.hEulerD; omega
    have hE2 : (deepVoronoiEdges D).card = 2 := by
      have h := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1; rw [hd3, hF0] at h; omega
    obtain ⟨eA, eB, heNe, hEdgesEq⟩ := Finset.card_eq_two.mp hE2
    have hEdgeP (e : Finset (Fin D.m)) (he : e ∈ deepVoronoiEdges D) :
        ∃ x y : Fin D.m, x ≠ y ∧ x ∈ DeepSites D ∧ y ∈ DeepSites D ∧ e = {x, y} := by
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp ((mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1
      exact ⟨x, y, ((pair_mem_voronoiEdges_iff D.center x y).mp (Finset.mem_filter.mp he).1).1,
        (Finset.mem_filter.mp he).2 (by simp), (Finset.mem_filter.mp he).2 (by simp), rfl⟩
    obtain ⟨a1, a2, haNe, _, _, heA⟩ := hEdgeP eA (by rw [hEdgesEq]; simp)
    obtain ⟨b1, b2, hbNe, _, _, heB⟩ := hEdgeP eB (by rw [hEdgesEq]; simp)
    have hPath : ∃ z0 z1 z2 : Fin D.m, z0 ≠ z1 ∧ z1 ≠ z2 ∧ z0 ≠ z2 ∧
        DeepSites D = {z0, z1, z2} ∧ deepVoronoiEdges D = {{z0, z1}, {z1, z2}} := by
      have hIU := Finset.card_union_add_card_inter eA eB
      have hUn : (eA ∪ eB).card ≤ 3 := (Finset.card_le_card (Finset.union_subset
        (by rw [heA]; intro x hx; simp at hx; rcases hx with rfl | rfl; exact (Finset.mem_filter.mp (show eA ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heA]; simp); exact (Finset.mem_filter.mp (show eA ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heA]; simp))
        (by rw [heB]; intro x hx; simp at hx; rcases hx with rfl | rfl; exact (Finset.mem_filter.mp (show eB ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heB]; simp); exact (Finset.mem_filter.mp (show eB ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heB]; simp)))).trans hDeepCard.le
      rw [show eA.card = 2 by rw [heA, Finset.card_pair haNe], show eB.card = 2 by rw [heB, Finset.card_pair hbNe]] at hIU
      obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (eA ∩ eB).card)
      have hOther (x y : Fin D.m) (hxy : x ≠ y) (hz : z1 ∈ ({x, y} : Finset _)) :
          ∃ w, w ≠ z1 ∧ ({x, y} : Finset _) = {w, z1} := by
        simp at hz; rcases hz with rfl | rfl
        · exact ⟨y, hxy.symm, Finset.pair_comm z1 y⟩
        · exact ⟨x, hxy, rfl⟩
      obtain ⟨z0, hz01, hEA'⟩ := hOther a1 a2 haNe (heA ▸ (Finset.mem_inter.mp hz1).1)
      obtain ⟨z2, hz21, hEB'⟩ := hOther b1 b2 hbNe (heB ▸ (Finset.mem_inter.mp hz1).2)
      have hz02 : z0 ≠ z2 := fun h => heNe (by rw [heA, heB, hEA', hEB', h])
      have hz0D : z0 ∈ DeepSites D := (Finset.mem_filter.mp (show eA ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heA, hEA']; simp)
      have hz1D : z1 ∈ DeepSites D := (Finset.mem_filter.mp (show eA ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (Finset.mem_inter.mp hz1).1
      have hz2D : z2 ∈ DeepSites D := (Finset.mem_filter.mp (show eB ∈ deepVoronoiEdges D by rw [hEdgesEq]; simp)).2 (by rw [heB, hEB']; simp)
      refine ⟨z0, z1, z2, hz01, hz21.symm, hz02,
        (Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
          (by rw [hDeepCard, Finset.card_insert_of_notMem (by simp [hz01, hz02]), Finset.card_insert_of_notMem (by simp [hz21.symm]), Finset.card_singleton])).symm,
        by rw [hEdgesEq, heA, heB, hEA', hEB', Finset.pair_comm z2 z1]⟩
    obtain ⟨z0, z1, z2, hz01, hz12, hz02, hDeepEq, hEDEq⟩ := hPath
    have hz0D : z0 ∈ DeepSites D := by rw [hDeepEq]; simp
    have hz1D : z1 ∈ DeepSites D := by rw [hDeepEq]; simp
    have hz2D : z2 ∈ DeepSites D := by rw [hDeepEq]; simp
    have hNot02 : ({z0, z2} : Finset _) ∉ deepVoronoiEdges D := fun hM => by
      rw [hEDEq] at hM; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with h1 | h2
      · have := congrArg (z2 ∈ ·) h1; simp [hz02.symm, hz12.symm] at this
      · have := congrArg (z0 ∈ ·) h2; simp [hz01, hz02] at this
    have hDD10 : deepDegree D z0 = 1 := by
      rw [hDeepDegEq z0 hz0D]
      have : (DeepSites D).filter (fun w => w ≠ z0 ∧ VoronoiAdjacent D.center z0 w) = {z1} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, hDeepEq, Finset.mem_insert]
        constructor
        · rintro ⟨hw, hwne, ha⟩; rcases hw with rfl | rfl | hw2
          · exact (hwne rfl).elim
          · rfl
          · rw [hw2] at ha; exact (hNot02 (Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center z0 z2).mpr ha, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩)).elim
        · intro hw; rw [hw]; exact ⟨Or.inr (Or.inl rfl), hz01.symm, (pair_mem_voronoiEdges_iff D.center z0 z1).mp (Finset.mem_filter.mp (by rw [hEDEq]; simp : ({z0, z1} : Finset _) ∈ deepVoronoiEdges D)).1⟩
      rw [this, Finset.card_singleton]
    have hDD12 : deepDegree D z2 = 1 := by
      rw [hDeepDegEq z2 hz2D]
      have : (DeepSites D).filter (fun w => w ≠ z2 ∧ VoronoiAdjacent D.center z2 w) = {z1} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, hDeepEq, Finset.mem_insert]
        constructor
        · rintro ⟨hw, hwne, ha⟩; rcases hw with hw0 | rfl | rfl
          · rw [hw0] at ha; exact (hNot02 (Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center z0 z2).mpr ha.symm, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩)).elim
          · rfl
          · exact (hwne rfl).elim
        · intro hw; rw [hw]; exact ⟨Or.inr (Or.inl rfl), hz12, ((pair_mem_voronoiEdges_iff D.center z1 z2).mp (Finset.mem_filter.mp (by rw [hEDEq]; simp : ({z1, z2} : Finset _) ∈ deepVoronoiEdges D)).1).symm⟩
      rw [this, Finset.card_singleton]
    have hDD21 : deepDegree D z1 = 2 := by
      rw [hDeepDegEq z1 hz1D]
      have : (DeepSites D).filter (fun w => w ≠ z1 ∧ VoronoiAdjacent D.center z1 w) = {z0, z2} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hDeepEq]
        constructor
        · rintro ⟨hw, hwne, _⟩; exact hw.elim Or.inl (fun h => h.elim (fun e => (hwne e).elim) Or.inr)
        · intro hw; rcases hw with hw0 | hw2
          · rw [hw0]; exact ⟨Or.inl rfl, hz01, ((pair_mem_voronoiEdges_iff D.center z0 z1).mp (Finset.mem_filter.mp (by rw [hEDEq]; simp : ({z0, z1} : Finset _) ∈ deepVoronoiEdges D)).1).symm⟩
          · rw [hw2]; exact ⟨Or.inr (Or.inr rfl), hz12.symm, (pair_mem_voronoiEdges_iff D.center z1 z2).mp (Finset.mem_filter.mp (by rw [hEDEq]; simp : ({z1, z2} : Finset _) ∈ deepVoronoiEdges D)).1⟩
      rw [this, Finset.card_pair hz02]
    let flatV (k : Nat) : List (Fin B.C.length × Nat × Fin D.m × Fin D.m) :=
      if hk : k < B.C.length then
        let i : Fin B.C.length := ⟨k, hk⟩
        (List.range (B.st i).ddsF.length).filterMap fun r =>
          if hr : r < (B.st i).ddsF.length then
            some (i, r, (B.st i).ddsV[r]'(by rw [(B.st i).hLen]; omega), (B.st i).ddsV[r + 1]'(by rw [(B.st i).hLen]; omega))
          else none
      else []
    let items := (List.range B.C.length).flatMap flatV
    have hFlatL (k : Nat) (hk : k < B.C.length) : (flatV k).length = (B.st ⟨k, hk⟩).ddsF.length := by
      dsimp only [flatV]; simp only [hk, ↓reduceDIte]
      have hAux : ∀ rs : List Nat, (∀ r ∈ rs, r < (B.st ⟨k, hk⟩).ddsF.length) →
          (rs.filterMap fun r => if hr : r < (B.st ⟨k, hk⟩).ddsF.length then
            some ((⟨k, hk⟩ : Fin B.C.length), r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = rs.length := fun rs hrs => by
        induction rs with | nil => rfl | cons r rr ih =>
          have hrc : r < (B.st ⟨k, hk⟩).ddsF.length := hrs r List.mem_cons_self
          simp only [List.filterMap_cons, hrc, ↓reduceDIte, List.length_cons]
          exact congrArg (· + 1) (ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)))
      rw [hAux _ (fun r hr => List.mem_range.mp hr), List.length_range]
    have hItemsLen : items.length = 4 := by
      have hFL : ∀ ks : List Nat, (ks.flatMap flatV).length = (ks.map (fun k => (flatV k).length)).sum := fun ks => by
        induction ks with | nil => rfl | cons k ks ih => simp [List.flatMap_cons, ih]
      rw [show items = _ from rfl, hFL, list_range_sum_eq_finset_sum]
      exact (Finset.sum_congr rfl fun i _ => hFlatL i.val i.isLt).trans hSum4
    have hItemsP (q : Fin B.C.length × Nat × Fin D.m × Fin D.m) (hq : q ∈ items) :
        ∃ hr : q.2.1 < (B.st q.1).ddsF.length,
          q.2.2.1 = (B.st q.1).ddsV[q.2.1]'(by rw [(B.st q.1).hLen]; omega) ∧
          q.2.2.2 = (B.st q.1).ddsV[q.2.1 + 1]'(by rw [(B.st q.1).hLen]; omega) := by
      obtain ⟨k, hkR, hkf⟩ := List.mem_flatMap.mp hq
      have hk : k < B.C.length := List.mem_range.mp hkR
      dsimp only [flatV] at hkf; simp only [hk, ↓reduceDIte] at hkf
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hkf
      by_cases hrr : r < (B.st ⟨k, hk⟩).ddsF.length
      · simp only [hrr, ↓reduceDIte, Option.some.injEq] at hr; subst hr; exact ⟨hrr, rfl, rfl⟩
      · simp [hrr] at hr
    have hStepEdge (i : Fin B.C.length) (r : Nat) (hr : r < (B.st i).ddsF.length) :
        let u := (B.st i).ddsV[r]'(by rw [(B.st i).hLen]; omega); let v := (B.st i).ddsV[r + 1]'(by rw [(B.st i).hLen]; omega)
        (u = z0 ∧ v = z1) ∨ (u = z1 ∧ v = z0) ∨ (u = z1 ∧ v = z2) ∨ (u = z2 ∧ v = z1) := by
      intro u v
      have huD := (B.st i).ddsV_mem u (List.getElem_mem _); have hvD := (B.st i).ddsV_mem v (List.getElem_mem _)
      have hne : u ≠ v := fun e => by
        have hc := ((B.st i).ddsF[r]'hr).card; rw [(B.st i).ddsF_verts r hr] at hc
        change ({B.C.vertex i, u, v} : Finset _).card = 3 at hc; rw [e] at hc
        have : ({B.C.vertex i, v, v} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le (B.C.vertex i) {v}
        omega
      have hadj := adjacent_of_face D ((B.st i).ddsF[r]'hr) hne (by rw [(B.st i).ddsF_verts r hr]; simp [u]) (by rw [(B.st i).ddsF_verts r hr]; simp [v])
      have hIn : ({u, v} : Finset _) ∈ deepVoronoiEdges D := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center u v).mpr hadj, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      rw [hEDEq] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with h1 | h2
      · have ha : u = z0 ∨ u = z1 := by
          have hm : u ∈ ({u, v} : Finset _) := by simp
          rw [h1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
        have hb : v = z0 ∨ v = z1 := by
          have hm : v ∈ ({u, v} : Finset _) := by simp
          rw [h1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha, hb⟩)
        · exact (hne (ha.trans hb.symm)).elim
      · have ha : u = z1 ∨ u = z2 := by
          have hm : u ∈ ({u, v} : Finset _) := by simp
          rw [h2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
        have hb : v = z1 ∨ v = z2 := by
          have hm : v ∈ ({u, v} : Finset _) := by simp
          rw [h2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))
        · exact (hne (ha.trans hb.symm)).elim
    have hFlatAt (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length) :
        (flatV k)[r]'(by rw [hFlatL k hk]; exact hr) =
          (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega),
                       (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
      dsimp only [flatV]; simp only [hk, ↓reduceDIte]
      have hAux : ∀ n r (hr : r < n) (hn : n ≤ (B.st ⟨k, hk⟩).ddsF.length),
          ((List.range n).filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
            some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none)[r]? =
          some (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
        intro n; induction n with | zero => intro _ hr; omega | succ m ih =>
          intro r hr hm; rw [List.range_succ, List.filterMap_append]
          have hLm : ((List.range m).filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
              some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = m := by
            have hA : ∀ rs : List Nat, (∀ x ∈ rs, x < (B.st ⟨k, hk⟩).ddsF.length) →
                (rs.filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
                  some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = rs.length := fun rs hrs => by
              induction rs with | nil => rfl | cons x xs ihs =>
                have hxc : x < (B.st ⟨k, hk⟩).ddsF.length := hrs x List.mem_cons_self
                simp only [List.filterMap_cons, hxc, ↓reduceDIte, List.length_cons]
                exact congrArg (· + 1) (ihs (fun y hy => hrs y (List.mem_cons_of_mem _ hy)))
            rw [hA _ (fun x hx => by have := List.mem_range.mp hx; omega), List.length_range]
          by_cases hlt : r < m
          · rw [List.getElem?_append_left (by rw [hLm]; exact hlt)]; exact ih r hlt (by omega)
          · have hrm : r = m := by omega
            simp only [hrm, List.getElem?_append_right hLm.le, hLm, Nat.sub_self, List.filterMap_cons,
              show m < (B.st ⟨k, hk⟩).ddsF.length by omega, ↓reduceDIte, List.getElem?_cons_zero]
      have h := hAux (B.st ⟨k, hk⟩).ddsF.length r hr le_rfl
      have hLenFM : ((List.range (B.st ⟨k, hk⟩).ddsF.length).filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
          some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = (B.st ⟨k, hk⟩).ddsF.length := by
        simpa only [flatV, hk, ↓reduceDIte] using hFlatL k hk
      rw [List.getElem?_eq_getElem (by rw [hLenFM]; exact hr)] at h; exact Option.some.inj h
    cases hItEq : items with
    | nil => simp [hItEq] at hItemsLen
    | cons q0 rest1 => cases rest1 with | nil => simp [hItEq] at hItemsLen | cons q1 rest2 =>
      cases rest2 with | nil => simp [hItEq] at hItemsLen | cons q2 rest3 =>
        cases rest3 with | nil => simp [hItEq] at hItemsLen | cons q3 rest4 =>
          cases rest4 with | cons _ _ => simp [hItEq] at hItemsLen | nil =>
          have hP (m : Nat) (hm : m < 4) := hItemsP ([q0, q1, q2, q3][m]'(by simp; exact hm)) (by rw [hItEq]; exact List.getElem_mem _)
          have : Inhabited (Fin B.C.length) := ⟨⟨0, B.C.length_pos⟩⟩
          have : Inhabited (Fin D.m) := ⟨⟨0, by omega⟩⟩
          have hItSub (k : Nat) (hk : k ≤ B.C.length) :
              ((List.range k).flatMap flatV).length = ((List.range k).map fun x => (flatV x).length).sum := by
            induction k with | zero => rfl | succ m ih => simp [List.range_succ, List.flatMap_append, ih (by omega)]
          have hConstV (a b : Fin B.C.length)
              (hgap : ∀ m < (b.val + B.C.length - (a.val + 1) % B.C.length) % B.C.length,
                (B.st ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0)
              (_hNe : a ≠ b) : (B.st a).vR = (B.st b).vL := by
            have hWalk : ∀ d, (∀ m < d, (B.st ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0) →
                (B.st a).vR = (B.st ⟨(a.val + 1 + d) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL := by
              intro d; induction d with
              | zero =>
                intro _; have h := B.hVRL a
                rwa [show finRotate B.C.length a = ⟨(a.val + 1 + 0) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ from
                  Fin.ext (by rw [finRotate_val, Nat.add_zero])] at h
              | succ m ih =>
                intro hz; have h1 := ih (fun x hx => hz x (by omega))
                have h2 := hVL_eq_vR' B ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ (hz m (by omega))
                have h3 := B.hVRL ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
                rw [show finRotate B.C.length ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ =
                  ⟨(a.val + 1 + (m + 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ from
                  Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])] at h3
                exact h1.trans (h2.trans h3)
            let d := (b.val + B.C.length - (a.val + 1) % B.C.length) % B.C.length
            have hdEq : (a.val + 1 + d) % B.C.length = b.val := by
              simpa [d, Nat.mod_add_mod] using mod_add_sub_eq B.C.length_pos b.isLt (s := (a.val + 1) % B.C.length)
            have hd := hWalk d hgap
            rwa [show (⟨(a.val + 1 + d) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = b from Fin.ext hdEq] at hd
          have hFlatGet (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length) :
              items.getD (((List.range k).map fun x => (flatV x).length).sum + r) default =
                (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega),
                             (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) :=
            (flatMap_range_getElem flatV B.C.length k r hk (by rw [hFlatL k hk]; exact hr)).trans
              (by rw [List.getD_eq_getElem _ _ (by rw [hFlatL k hk]; exact hr)]; exact hFlatAt k hk r hr)
          have hPosOf : ∀ m (hm : m < 4),
              let q := [q0, q1, q2, q3][m]'(by simp; exact hm)
              m = ((List.range q.1.val).map fun x => (flatV x).length).sum + q.2.1 := fun m hm => by
            let q := [q0, q1, q2, q3][m]'(by simp; exact hm)
            have hp := hP m hm; have hrF : q.2.1 < (flatV q.1.val).length := by rw [hFlatL q.1.val q.1.isLt]; exact hp.1
            have h1 := hFlatGet q.1.val q.1.isLt q.2.1 hp.1
            have hLt : ((List.range q.1.val).map fun x => (flatV x).length).sum + q.2.1 < 4 := by
              rw [← hItemsLen, show items = (List.range B.C.length).flatMap flatV from rfl, hItSub B.C.length le_rfl]
              exact step_sum_lt (fun x => (flatV x).length) B.C.length q.1.val q.2.1 q.1.isLt hrF
            have h2 : items.getD m default = q := by rw [hItEq, List.getD_eq_getElem _ _ (by simp; exact hm)]
            have hND : items.Nodup := by
              have hAux : ∀ ks : List Nat, ks.Nodup → (ks.flatMap flatV).Nodup := fun ks hnd => by
                induction ks with | nil => exact List.nodup_nil | cons k ks ih =>
                  rw [List.flatMap_cons, List.nodup_append]; refine ⟨?_, ih (List.nodup_cons.mp hnd).2, fun x hx y hy he => ?_⟩
                  · by_cases hk : k < B.C.length
                    · exact List.nodup_iff_injective_getElem.mpr fun a b hab => by
                        have hA := hFlatAt k hk a.val (by rw [← hFlatL k hk]; exact a.isLt)
                        have hB := hFlatAt k hk b.val (by rw [← hFlatL k hk]; exact b.isLt)
                        exact Fin.ext (congrArg (fun x => x.2.1) (hA.symm.trans (hab.trans hB)))
                    · simp [flatV, hk]
                  · subst he; obtain ⟨k', hk', hy'⟩ := List.mem_flatMap.mp hy
                    have getK z kk (hz : z ∈ flatV kk) : z.1.val = kk := by
                      dsimp only [flatV] at hz; split_ifs at hz with hkk
                      · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hz; split_ifs at hr with hrr
                        · simp only [Option.some.injEq] at hr; exact congrArg (fun x => x.1.val) hr.symm
                      · simp at hz
                    exact (List.nodup_cons.mp hnd).1 ((getK x k hx).symm.trans (getK x k' hy') ▸ hk')
              exact hAux (List.range B.C.length) List.nodup_range
            have hE : items.getD (((List.range q.1.val).map fun x => (flatV x).length).sum + q.2.1) default =
                items.getD m default := by
              rw [h1, h2]; exact Prod.ext (Fin.ext rfl) (Prod.ext rfl (Prod.ext hp.2.1.symm hp.2.2.symm))
            rw [List.getD_eq_getElem _ _ (by rw [hItemsLen]; exact hLt),
                List.getD_eq_getElem _ _ (by rw [hItemsLen]; exact hm)] at hE
            exact ((List.Nodup.getElem_inj_iff hND).mp hE).symm
          have hItSub' (m : Nat) (hm : m < 4) : ∀ (k : Nat) (hk : k < B.C.length) (r : Nat)
              (hr : r < (B.st ⟨k, hk⟩).ddsF.length),
              ((List.range k).map fun x => (flatV x).length).sum + r = m →
              [q0, q1, q2, q3][m]'(by simp; exact hm) =
                (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega),
                             (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
            intro k hk r hr he; have h := hFlatGet k hk r hr
            rw [he, hItEq, List.getD_eq_getElem _ _ (by simp; exact hm)] at h; exact h
          have hConsecLink := d3_f0_consec_link B flatV hFlatL hItemsLen hItSub (hStepEnds' B)
            (hVL_eq_vR' B) q0 q1 q2 q3 hP hConstV hPosOf hItSub'
          have hE (m : Nat) (hm : m < 4) :
              let q := [q0, q1, q2, q3][m]'(by simp; exact hm)
              (q.2.2.1 = z0 ∧ q.2.2.2 = z1) ∨ (q.2.2.1 = z1 ∧ q.2.2.2 = z0) ∨
              (q.2.2.1 = z1 ∧ q.2.2.2 = z2) ∨ (q.2.2.1 = z2 ∧ q.2.2.2 = z1) := by
            intro q; have hp := hP m hm; have hS := hStepEdge q.1 q.2.1 hp.1
            dsimp only at hS; rw [← hp.2.1, ← hp.2.2] at hS; exact hS
          have hNot3 (u v : Fin D.m) (huv : u ≠ v) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4)
              (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
              (ea : ({([q0, q1, q2, q3][a]'(by simp; exact ha)).2.2.1, ([q0, q1, q2, q3][a]'(by simp; exact ha)).2.2.2} : Finset _) = {u, v})
              (eb : ({([q0, q1, q2, q3][b]'(by simp; exact hb)).2.2.1, ([q0, q1, q2, q3][b]'(by simp; exact hb)).2.2.2} : Finset _) = {u, v})
              (ec : ({([q0, q1, q2, q3][c]'(by simp; exact hc)).2.2.1, ([q0, q1, q2, q3][c]'(by simp; exact hc)).2.2.2} : Finset _) = {u, v}) : False := by
            have hFne {x y : Nat} (hx : x < 4) (hy : y < 4) (hxy : x ≠ y) :
                (B.st ([q0, q1, q2, q3][x]'(by simp; exact hx)).1).ddsF[([q0, q1, q2, q3][x]'(by simp; exact hx)).2.1]'(hP x hx).1 ≠
                (B.st ([q0, q1, q2, q3][y]'(by simp; exact hy)).1).ddsF[([q0, q1, q2, q3][y]'(by simp; exact hy)).2.1]'(hP y hy).1 := fun h => by
              have hM1 := List.getElem_mem (hP x hx).1
              have hM2 := h ▸ List.getElem_mem (hP y hy).1
              have hD := (Finset.mem_inter.mp (((B.st _).ddsF_iff _).mp hM1)).2
              have hI := (B.hDdsUniq _ hD).unique hM1 hM2
              have hR : ([q0, q1, q2, q3][x]'(by simp; exact hx)).2.1 = ([q0, q1, q2, q3][y]'(by simp; exact hy)).2.1 := by
                have hPair : ∀ (a b : Fin B.C.length × Nat × Fin D.m × Fin D.m)
                    (ha : a.2.1 < (B.st a.1).ddsF.length) (hb : b.2.1 < (B.st b.1).ddsF.length),
                    a.1 = b.1 →
                    (B.st a.1).ddsF[a.2.1]'ha = (B.st b.1).ddsF[b.2.1]'hb →
                    a.2.1 = b.2.1 := by
                  rintro ⟨i1, r1, _⟩ ⟨i2, r2, _⟩ ha hb hi hf; dsimp only at hi hf; subst hi
                  exact (List.Nodup.getElem_inj_iff (B.st i1).ddsF_nodup).mp hf
                exact hPair _ _ (hP x hx).1 (hP y hy).1 hI h
              have px := hPosOf x hx; have py := hPosOf y hy; dsimp only at px py
              rw [hI, hR] at px; exact hxy (px.trans py.symm)
            have hMem (q : Fin B.C.length × Nat × Fin D.m × Fin D.m)
                (hq : ∃ hr : q.2.1 < (B.st q.1).ddsF.length, q.2.2.1 = (B.st q.1).ddsV[q.2.1]'(by rw [(B.st q.1).hLen]; omega) ∧ q.2.2.2 = (B.st q.1).ddsV[q.2.1 + 1]'(by rw [(B.st q.1).hLen]; omega))
                (e : ({q.2.2.1, q.2.2.2} : Finset _) = {u, v}) :
                u ∈ ((B.st q.1).ddsF[q.2.1]'hq.1).val ∧ v ∈ ((B.st q.1).ddsF[q.2.1]'hq.1).val := by
              rw [(B.st q.1).ddsF_verts q.2.1 hq.1, ← hq.2.1, ← hq.2.2]
              exact ⟨by have hm : u ∈ ({q.2.2.1, q.2.2.2} : Finset _) := by rw [e]; simp
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto,
                     by have hm : v ∈ ({q.2.2.1, q.2.2.2} : Finset _) := by rw [e]; simp
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto⟩
            exact not_three_faces_pair huv (hFne ha hb hab) (hFne ha hc hac) (hFne hb hc hbc)
              (hMem _ (hP a ha) ea).1 (hMem _ (hP a ha) ea).2
              (hMem _ (hP b hb) eb).1 (hMem _ (hP b hb) eb).2
              (hMem _ (hP c hc) ec).1 (hMem _ (hP c hc) ec).2
          obtain ⟨r0, r1, r2, r3, ⟨shR, hShLt, hShR⟩, hu0, hv0, hu1, hv1, hu2, hv2, hu3, hv3⟩ :=
            d3_four_edge_order q0 q1 q2 q3 (fun q => q.2.2.1) (fun q => q.2.2.2) z0 z1 z2
              hz01 hz12 hz02 (hConsecLink 0 (by decide)) (hConsecLink 1 (by decide))
              (hConsecLink 2 (by decide)) (hConsecLink 3 (by decide))
              (hE 0 (by decide)) (hE 1 (by decide)) (hE 2 (by decide)) (hE 3 (by decide)) hNot3
          obtain ⟨B', hL'0, hBV', hBS'⟩ := shiftD3BaseCycle_gen D hd3 B r0.1.val
          have hL' : B'.C.length = Kp := hL'0.trans hCLen
          let p0 := r0.1.val
          let off (i : Fin B.C.length) : Nat := (i.val + B.C.length - p0) % B.C.length
          let p1 := off r1.1; let p2 := off r2.1; let p3 := off r3.1
          have hShP (m : Nat) (hm : m < 4) :
              ([r0, r1, r2, r3][m]'(by simp; exact hm)) =
                ([q0, q1, q2, q3][(shR + m) % 4]'(by simp; exact Nat.mod_lt _ (by decide))) := by
            have h := hShR m hm
            simp only [List.getElem?_eq_getElem (show m < [r0, r1, r2, r3].length by simp; exact hm),
              List.getElem?_eq_getElem (show (shR + m) % 4 < [q0, q1, q2, q3].length by simp; exact Nat.mod_lt _ (by decide))] at h
            exact Option.some.inj h
          have hpr : ∀ (m : Nat) (hm : m < 4),
              ∃ (hr : ([r0, r1, r2, r3][m]'(by simp; exact hm)).2.1 < (B.st ([r0, r1, r2, r3][m]'(by simp; exact hm)).1).ddsF.length),
                ([r0, r1, r2, r3][m]'(by simp; exact hm)).2.2.1 = (B.st ([r0, r1, r2, r3][m]'(by simp; exact hm)).1).ddsV[([r0, r1, r2, r3][m]'(by simp; exact hm)).2.1]'(by rw [(B.st _).hLen]; omega) ∧
                ([r0, r1, r2, r3][m]'(by simp; exact hm)).2.2.2 = (B.st ([r0, r1, r2, r3][m]'(by simp; exact hm)).1).ddsV[([r0, r1, r2, r3][m]'(by simp; exact hm)).2.1 + 1]'(by rw [(B.st _).hLen]; omega) := fun m hm =>
            (show ∀ (rv q : Fin B.C.length × Nat × Fin D.m × Fin D.m), rv = q →
              (∃ hr : q.2.1 < (B.st q.1).ddsF.length,
                q.2.2.1 = (B.st q.1).ddsV[q.2.1]'(by rw [(B.st q.1).hLen]; omega) ∧
                q.2.2.2 = (B.st q.1).ddsV[q.2.1 + 1]'(by rw [(B.st q.1).hLen]; omega)) →
              (∃ hr : rv.2.1 < (B.st rv.1).ddsF.length,
                rv.2.2.1 = (B.st rv.1).ddsV[rv.2.1]'(by rw [(B.st rv.1).hLen]; omega) ∧
                rv.2.2.2 = (B.st rv.1).ddsV[rv.2.1 + 1]'(by rw [(B.st rv.1).hLen]; omega))
              from fun _ _ hE hp => by subst hE; exact hp)
              _ _ (hShP m hm) (hP ((shR + m) % 4) (Nat.mod_lt _ (by decide)))
          have hpr0 := hpr 0 (by decide); have hpr1 := hpr 1 (by decide)
          have hpr2 := hpr 2 (by decide); have hpr3 := hpr 3 (by decide)
          let rs : List (Fin B.C.length × Nat × Fin D.m × Fin D.m) := [r0, r1, r2, r3]
          have hRne (m1 m2 : Nat) (h1 : m1 < 4) (h2 : m2 < 4) (hne : m1 ≠ m2) :
              rs[m1].1 ≠ rs[m2].1 ∨ rs[m1].2.1 ≠ rs[m2].2.1 := by
            dsimp only [rs]; rw [hShP m1 h1, hShP m2 h2]
            by_contra hB; push Not at hB
            have px := hPosOf ((shR + m1) % 4) (Nat.mod_lt _ (by decide))
            have py := hPosOf ((shR + m2) % 4) (Nat.mod_lt _ (by decide))
            dsimp only at px py; rw [hB.1, hB.2] at px; omega
          have hPairNe (a b : Fin B.C.length × Nat × Fin D.m × Fin D.m)
              (hpa : ∃ hr : a.2.1 < (B.st a.1).ddsF.length, a.2.2.1 = (B.st a.1).ddsV[a.2.1]'(by rw [(B.st a.1).hLen]; omega) ∧ a.2.2.2 = (B.st a.1).ddsV[a.2.1 + 1]'(by rw [(B.st a.1).hLen]; omega))
              (hpb : ∃ hr : b.2.1 < (B.st b.1).ddsF.length, b.2.2.1 = (B.st b.1).ddsV[b.2.1]'(by rw [(B.st b.1).hLen]; omega) ∧ b.2.2.2 = (B.st b.1).ddsV[b.2.1 + 1]'(by rw [(B.st b.1).hLen]; omega))
              (hNeQ : a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1) (hSameE : ({a.2.2.1, a.2.2.2} : Finset _) = {b.2.2.1, b.2.2.2}) : a.1 ≠ b.1 := fun hEq =>
            ddsStep_pair_ne' (B.st a.1) hpa.1 (hEq ▸ hpb.1) (hNeQ.resolve_left (not_not.mpr hEq)) (by
              cases a; cases b; dsimp only at hEq hpa hpb hSameE ⊢; subst hEq
              rw [← hpa.2.1, ← hpa.2.2, hSameE, hpb.2.1, hpb.2.2])
          have hp12_ne : r1.1 ≠ r2.1 := hPairNe r1 r2 hpr1 hpr2 (hRne 1 2 (by decide) (by decide) (by decide)) (by rw [hu1, hv1, hu2, hv2, Finset.pair_comm])
          have hp30_ne : r3.1 ≠ r0.1 := hPairNe r3 r0 hpr3 hpr0 (hRne 3 0 (by decide) (by decide) (by decide)) (by rw [hu3, hv3, hu0, hv0, Finset.pair_comm])
          have hOffEq i j : off i = off j ↔ i = j :=
            ⟨fun h => Fin.ext (off_inj_mod i.isLt j.isLt r0.1.isLt h), fun h => by subst h; rfl⟩
          have hOffLt i : off i < Kp := by rw [← hCLen]; exact Nat.mod_lt _ B.C.length_pos
          have hOff0 : off r0.1 = 0 := by dsimp [off, p0]; rw [show r0.1.val + B.C.length - r0.1.val = B.C.length by omega, Nat.mod_self]
          have hOffPos (i : Fin B.C.length) (hne : i ≠ r0.1) : 0 < off i := by
            have := hOffEq i r0.1; omega
          have hStepOrd (m1 m2 : Nat) (h1 : m1 < 4) (h2 : m2 < 4) (hle : m1 ≤ m2) :
              off rs[m1].1 < off rs[m2].1 ∨ (off rs[m1].1 = off rs[m2].1 ∧ rs[m1].2.1 ≤ rs[m2].2.1) := by
            have hAuxR (k : Nat) (hk : k < 4) :
                [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][k]'(by simp; exact hk) =
                (([r0, r1, r2, r3][k]'(by simp; exact hk)).1, ([r0, r1, r2, r3][k]'(by simp; exact hk)).2.1) := by
              match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have hAuxQ (k : Nat) (hk : k < 4) :
                [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][k]'(by simp; exact hk) =
                (([q0, q1, q2, q3][k]'(by simp; exact hk)).1, ([q0, q1, q2, q3][k]'(by simp; exact hk)).2.1) := by
              match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have hRes := d3_f0_step_ord' B.C.length_pos (q0.1, q0.2.1) (q1.1, q1.2.1) (q2.1, q2.2.1) (q3.1, q3.2.1)
              (r0.1, r0.2.1) (r1.1, r1.2.1) (r2.1, r2.2.1) (r3.1, r3.2.1) shR hShLt
              (fun m hm => by rw [hAuxR m hm, hAuxQ _ (Nat.mod_lt _ (by decide)), hShP m hm])
              (fun x y hx hy hxy => by
                dsimp only; rw [hAuxQ x hx, hAuxQ y hy]
                have px := hPosOf x hx; have py := hPosOf y hy; dsimp only at px py
                set a := [q0, q1, q2, q3][x]'(by simp; exact hx)
                set b := [q0, q1, q2, q3][y]'(by simp; exact hy)
                by_cases hE : a.1 = b.1
                · rw [hE] at px; exact Or.inr ⟨hE, by omega⟩
                · by_contra hgt; push Not at hgt
                  have hss := step_sum_lt (fun z => (flatV z).length) a.1.val b.1.val b.2.1
                    (lt_of_le_of_ne hgt.1 (fun h => hE (Fin.ext h.symm))) (by rw [hFlatL]; exact (hP y hy).1)
                  omega) hp30_ne m1 m2 h1 h2 hle
            dsimp only [rs] at hRes ⊢
            have hr1 := hAuxR m1 h1; have hr2 := hAuxR m2 h2
            rw [show [r0, r1, r2, r3][m1].1 = [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][m1].1 from congrArg Prod.fst hr1.symm,
                show [r0, r1, r2, r3][m2].1 = [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][m2].1 from congrArg Prod.fst hr2.symm,
                show [r0, r1, r2, r3][m1].2.1 = [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][m1].2 from congrArg Prod.snd hr1.symm,
                show [r0, r1, r2, r3][m2].2.1 = [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][m2].2 from congrArg Prod.snd hr2.symm]
            exact hRes
          have h01 := hStepOrd 0 1 (by decide) (by decide) (by decide)
          have h12 := hStepOrd 1 2 (by decide) (by decide) (by decide)
          have h23 := hStepOrd 2 3 (by decide) (by decide) (by decide)
          have hp12 : p1 < p2 := h12.elim id (fun ⟨he, _⟩ => (hp12_ne ((hOffEq r1.1 r2.1).mp he)).elim)
          have hp23 : p2 ≤ p3 := h23.elim le_of_lt (fun ⟨he, _⟩ => le_of_eq he)
          have hp3pos : 0 < p3 := hOffPos r3.1 hp30_ne
          have hp3Lt : p3 < Kp := hOffLt r3.1
          have hp1_eq0 : p1 = 0 → r0.2.1 < r1.2.1 := fun h0 => by
            rcases h01 with hlt | ⟨_, hle⟩
            · change off r0.1 < p1 at hlt; rw [hOff0] at hlt; omega
            · exact lt_of_le_of_ne hle fun he => (hRne 0 1 (by decide) (by decide) (by decide)).elim
                (fun h1 => h1 ((hOffEq r0.1 r1.1).mp (hOff0.trans h0.symm))) (fun h2 => h2 he)
          have hp2_eq3 : p2 = p3 → r2.2.1 < r3.2.1 := fun hE => by
            rcases h23 with hlt | ⟨_, hle⟩
            · change p2 < p3 at hlt; omega
            · exact lt_of_le_of_ne hle fun he => (hRne 2 3 (by decide) (by decide) (by decide)).elim
                (fun h1 => h1 ((hOffEq r2.1 r3.1).mp hE)) (fun h2 => h2 he)
          let b1i := p1; let a2 := p2 - p1 - 1; let b2i := p3 - p2; let a0 := Kp - 1 - p3
          have hSumK : a0 + a2 + b1i + b2i + 2 = Kp := by omega
          let sig := sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])
          have hSigLen : sig.length = Kp := by simp [sig, sideF0Sig_len]; omega
          let zBij := mkZBij z0 z1 z2 hz01 hz12 hz02 hz0D hz1D hz2D
          have hLenAt (u : Fin Kp) : (B'.st (u.cast hL'.symm)).ddsF.length =
              (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
              (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0) := by
            let S := Finset.univ.filter fun m : Fin 4 => off ([r0, r1, r2, r3][m.val]'m.isLt).1 = u.val
            have hS : S.card = (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
                (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0) := by
              change ((Finset.univ : Finset (Fin 4)).filter _).card = _
              rw [Finset.card_filter, Fin.sum_univ_four]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
                List.getElem_cons_zero, List.getElem_cons_succ, hOff0]
              simp only [show (0 = u.val) ↔ (u.val = 0) from eq_comm, show (off r1.1 = u.val) ↔ (u.val = p1) from eq_comm,
                show (off r2.1 = u.val) ↔ (u.val = p2) from eq_comm, show (off r3.1 = u.val) ↔ (u.val = p3) from eq_comm]
            rw [← hS, ← Finset.card_fin (B'.st (u.cast hL'.symm)).ddsF.length]
            refine Finset.card_bij (fun (r : Fin (B'.st (u.cast hL'.symm)).ddsF.length) _ =>
              let idxQ := ((List.range ((p0 + u.val) % B.C.length)).map fun x => (flatV x).length).sum + r.val
              (⟨(idxQ + 4 - shR) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
              (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hBu := hBS' (u.cast hCLen.symm)
                have hBuF : (B'.st (u.cast hL'.symm)).ddsF =
                    (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF := hBu.2.2.1
                have hRLt : r.val < (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length := hBuF ▸ r.isLt
                have hPos := step_sum_lt (fun x => (flatV x).length) B.C.length ((p0 + u.val) % B.C.length) r.val
                  (Nat.mod_lt _ B.C.length_pos) (by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos)]; exact hRLt)
                have hTot : ((List.range B.C.length).map fun x => (flatV x).length).sum = 4 := by
                  rw [← hItSub B.C.length le_rfl]; exact hItemsLen
                set idxQ := ((List.range ((p0 + u.val) % B.C.length)).map fun x => (flatV x).length).sum + r.val
                have hEqM : (shR + (idxQ + 4 - shR) % 4) % 4 = idxQ := by
                  simpa [Nat.mod_eq_of_lt hShLt] using mod_add_sub_eq (by decide : 0 < 4) (by omega : idxQ < 4) (s := shR)
                have hRM := (hShP _ (Nat.mod_lt _ (by decide))).trans (by
                  have hIdxQ : ([q0, q1, q2, q3][(shR + (idxQ + 4 - shR) % 4) % 4]'(by simp; exact Nat.mod_lt _ (by decide))) =
                      ([q0, q1, q2, q3][idxQ]'(by simp; omega)) := by congr 1
                  exact hIdxQ.trans (hItSub' idxQ (by omega) ((p0 + u.val) % B.C.length) (Nat.mod_lt _ B.C.length_pos) r.val hRLt rfl))
                rw [hRM]; dsimp [off]
                simpa [p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using
                  add_mod_sub_cancel B.C.length_pos (hCLen.symm ▸ u.isLt) (s := r0.1.val)⟩)
              (fun r1 _ r2 _ hEq => Fin.ext (by
                have hBu := hBS' (u.cast hCLen.symm)
                have hBuF : (B'.st (u.cast hL'.symm)).ddsF =
                    (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF := hBu.2.2.1
                have hTot : ((List.range B.C.length).map fun x => (flatV x).length).sum = 4 := by
                  rw [← hItSub B.C.length le_rfl]; exact hItemsLen
                set pref := ((List.range ((p0 + u.val) % B.C.length)).map fun x => (flatV x).length).sum
                have hL1 : pref + r1.val < 4 := by
                  rw [← hTot]; exact step_sum_lt (fun x => (flatV x).length) B.C.length ((p0 + u.val) % B.C.length) r1.val
                    (Nat.mod_lt _ B.C.length_pos) (by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos)]; exact hBuF ▸ r1.isLt)
                have hL2 : pref + r2.val < 4 := by
                  rw [← hTot]; exact step_sum_lt (fun x => (flatV x).length) B.C.length ((p0 + u.val) % B.C.length) r2.val
                    (Nat.mod_lt _ B.C.length_pos) (by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos)]; exact hBuF ▸ r2.isLt)
                have hv : (pref + r1.val + 4 - shR) % 4 = (pref + r2.val + 4 - shR) % 4 := congrArg Fin.val hEq
                have hi1 := mod_add_sub_eq (by decide : 0 < 4) hL1 (s := shR)
                have hi2 := mod_add_sub_eq (by decide : 0 < 4) hL2 (s := shR)
                rw [Nat.mod_eq_of_lt hShLt] at hi1 hi2
                have hSumEq : pref + r1.val = pref + r2.val := by
                  rw [← hi1, ← hi2]; simpa [Nat.mod_add_mod] using congrArg (fun x => (shR + x) % 4) hv
                exact Nat.add_left_cancel hSumEq))
              (fun m hm => by
                have hmOff := (Finset.mem_filter.mp hm).2
                have hI : ([r0, r1, r2, r3][m.val]'m.isLt).1 =
                    ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := Fin.ext (by
                  have h1 := mod_add_sub_eq B.C.length_pos ([r0, r1, r2, r3][m.val]'m.isLt).1.isLt (s := p0 % B.C.length)
                  rw [Nat.mod_eq_of_lt r0.1.isLt] at h1
                  change ([r0, r1, r2, r3][m.val]'m.isLt).1.val = (p0 + u.val) % B.C.length
                  rw [← hmOff]; simpa [off, p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using h1.symm)
                have hBu := hBS' (u.cast hCLen.symm)
                have hBuF : (B'.st (u.cast hL'.symm)).ddsF =
                    (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF := hBu.2.2.1
                have hprM := hpr m.val m.isLt
                have hrLt : ([r0, r1, r2, r3][m.val]'m.isLt).2.1 < (B'.st (u.cast hL'.symm)).ddsF.length := by
                  rw [hBuF, ← hI]; exact hprM.1
                refine ⟨⟨([r0, r1, r2, r3][m.val]'m.isLt).2.1, hrLt⟩, Finset.mem_univ _, Fin.ext (by
                  have hpM := hPosOf ((shR + m.val) % 4) (Nat.mod_lt _ (by decide))
                  dsimp only at hpM; rw [← hShP m.val m.isLt, hI] at hpM
                  dsimp only; rw [← hpM]
                  simpa only [Nat.mod_eq_of_lt hShLt] using add_mod_sub_cancel (by decide : 0 < 4) m.isLt (s := shR))⟩)
          have hAtI (u : Nat) (hu : u < Kp) (m : Nat) (hm : m < 4) (hOffM : off ([r0, r1, r2, r3][m]'hm).1 = u) :
              ([r0, r1, r2, r3][m]'hm).1 = ⟨(p0 + u) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := Fin.ext (by
            have h1 := mod_add_sub_eq B.C.length_pos ([r0, r1, r2, r3][m]'hm).1.isLt (s := p0 % B.C.length)
            rw [Nat.mod_eq_of_lt r0.1.isLt] at h1
            change ([r0, r1, r2, r3][m]'hm).1.val = (p0 + u) % B.C.length
            rw [← hOffM]; simpa [off, p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using h1.symm)
          have hStM (m : Nat) (hm : m < 4) :
              let rm := [r0, r1, r2, r3][m]'hm; let u : Fin Kp := ⟨off rm.1, hOffLt rm.1⟩
              (B'.st (u.cast hL'.symm)).ddsF = (B.st rm.1).ddsF ∧
              (B'.st (u.cast hL'.symm)).ddsV = (B.st rm.1).ddsV := by
            intro rm u; have hEq := (hAtI u.val u.isLt m hm rfl).symm
            have hBu := hBS' (u.cast hCLen.symm)
            exact ⟨hBu.2.2.1.trans (congrArg (fun x => (B.st x).ddsF) hEq),
                   hBu.2.2.2.trans (congrArg (fun x => (B.st x).ddsV) hEq)⟩
          have hLen0 : (B'.st ⟨0, by omega⟩).ddsF.length = if p1 = 0 then 2 else 1 := by
            have h := hLenAt ⟨0, hKpPos⟩; dsimp only at h
            rw [ite_eq_left rfl, ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h
            by_cases hp : p1 = 0 <;> simp [hp, eq_comm] at h ⊢ <;> exact h
          have hLen1 : (B'.st ⟨p1, by omega⟩).ddsF.length = if p1 = 0 then 2 else 1 := by
            have h := hLenAt ⟨p1, by omega⟩; dsimp only at h
            rw [ite_eq_left rfl, ite_eq_right (by omega : p1 ≠ p2), ite_eq_right (by omega : p1 ≠ p3)] at h
            by_cases hp : p1 = 0 <;> simp [hp] at h ⊢ <;> exact h
          have hLen2 : (B'.st ⟨p2, by omega⟩).ddsF.length = if p2 = p3 then 2 else 1 := by
            have h := hLenAt ⟨p2, by omega⟩; dsimp only at h
            rw [ite_eq_right (by omega : p2 ≠ 0), ite_eq_right (by omega : p2 ≠ p1), ite_eq_left rfl] at h
            by_cases hp : p2 = p3 <;> simp [hp] at h ⊢ <;> exact h
          have hLen3 : (B'.st ⟨p3, by omega⟩).ddsF.length = if p2 = p3 then 2 else 1 := by
            have h := hLenAt ⟨p3, by omega⟩; dsimp only at h
            rw [ite_eq_right (by omega : p3 ≠ 0), ite_eq_right (by omega : p3 ≠ p1), ite_eq_left rfl] at h
            by_cases hp : p2 = p3 <;> simp [hp, eq_comm] at h ⊢ <;> exact h
          have hS0 : (B'.st ⟨0, by omega⟩).ddsF = (B.st r0.1).ddsF ∧ (B'.st ⟨0, by omega⟩).ddsV = (B.st r0.1).ddsV := by
            have hE := hStM 0 (by decide)
            have hIdx : (⟨off r0.1, hOffLt r0.1⟩ : Fin Kp).cast hL'.symm = ⟨0, by omega⟩ := Fin.ext hOff0
            dsimp only [List.getElem_cons_zero] at hE; rw [hIdx] at hE; exact hE
          have hS1 := hStM 1 (by decide); have hS2 := hStM 2 (by decide); have hS3 := hStM 3 (by decide)
          have hR0 : r0.2.1 = 0 := by
            have h0L : (B.st r0.1).ddsF.length = if p1 = 0 then 2 else 1 := (congrArg List.length hS0.1).symm.trans hLen0
            have hlt0 : r0.2.1 < (B.st r0.1).ddsF.length := hpr0.1
            by_cases hp : p1 = 0
            · have hEq01 : r1.1 = r0.1 := (hOffEq r1.1 r0.1).mp (by change p1 = off r0.1; rw [hOff0, hp])
              have hlt1 : r1.2.1 < (B.st r0.1).ddsF.length := hEq01 ▸ hpr1.1
              have h01' := hp1_eq0 hp; rw [ite_eq_left hp] at h0L; omega
            · rw [ite_eq_right hp] at h0L; omega
          have hR1 : r1.2.1 = if p1 = 0 then 1 else 0 := by
            have h1L : (B.st r1.1).ddsF.length = if p1 = 0 then 2 else 1 := (congrArg List.length hS1.1).symm.trans hLen1
            have hlt1 : r1.2.1 < (B.st r1.1).ddsF.length := hpr1.1
            by_cases hp : p1 = 0
            · have hEq01 : r0.1 = r1.1 := (hOffEq r0.1 r1.1).mp (by change off r0.1 = p1; rw [hOff0, hp])
              have hlt0 : r0.2.1 < (B.st r1.1).ddsF.length := hEq01 ▸ hpr0.1
              have h01' := hp1_eq0 hp; rw [ite_eq_left hp] at h1L ⊢; omega
            · rw [ite_eq_right hp] at h1L ⊢; omega
          have hR2 : r2.2.1 = 0 := by
            have h2L : (B.st r2.1).ddsF.length = if p2 = p3 then 2 else 1 := (congrArg List.length hS2.1).symm.trans hLen2
            have hlt2 : r2.2.1 < (B.st r2.1).ddsF.length := hpr2.1
            by_cases hp : p2 = p3
            · have hEq23 : r3.1 = r2.1 := (hOffEq r3.1 r2.1).mp hp.symm
              have hlt3 : r3.2.1 < (B.st r2.1).ddsF.length := hEq23 ▸ hpr3.1
              have h23' := hp2_eq3 hp; rw [ite_eq_left hp] at h2L; omega
            · rw [ite_eq_right hp] at h2L; omega
          have hR3 : r3.2.1 = if p2 = p3 then 1 else 0 := by
            have h3L : (B.st r3.1).ddsF.length = if p2 = p3 then 2 else 1 := (congrArg List.length hS3.1).symm.trans hLen3
            have hlt3 : r3.2.1 < (B.st r3.1).ddsF.length := hpr3.1
            by_cases hp : p2 = p3
            · have hEq23 : r2.1 = r3.1 := (hOffEq r2.1 r3.1).mp hp
              have hlt2 : r2.2.1 < (B.st r3.1).ddsF.length := hEq23 ▸ hpr2.1
              have h23' := hp2_eq3 hp; rw [ite_eq_left hp] at h3L ⊢; omega
            · rw [ite_eq_right hp] at h3L ⊢; omega
          have hD0P : (B'.st ⟨0, by omega⟩).ddsV[0]'(by rw [(B'.st _).hLen, hLen0]; split_ifs <;> omega) = z0 ∧
              (B'.st ⟨0, by omega⟩).ddsV[1]'(by rw [(B'.st _).hLen, hLen0]; split_ifs <;> omega) = z1 :=
            ⟨by simpa [hS0.2, hR0] using hpr0.2.1.symm.trans hu0,
             by simpa [hS0.2, hR0] using hpr0.2.2.symm.trans hv0⟩
          have hVGet {l1 l2 : List (Fin D.m)} (he : l1 = l2) {k1 k2 : Nat} (hk : k1 = k2)
              (h1 : k1 < l1.length) (h2 : k2 < l2.length) : l1[k1]'h1 = l2[k2]'h2 := by
            subst he hk; rfl
          have hD1P : (B'.st ⟨p1, by omega⟩).ddsV[if p1 = 0 then 1 else 0]'(by rw [(B'.st _).hLen, hLen1]; split_ifs <;> omega) = z1 ∧
              (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0) + 1]'(by rw [(B'.st _).hLen, hLen1]; split_ifs <;> omega) = z2 :=
            ⟨(hVGet hS1.2 hR1.symm _ _).trans (hpr1.2.1.symm.trans hu1),
             (hVGet hS1.2 (congrArg (· + 1) hR1.symm) _ _).trans (hpr1.2.2.symm.trans hv1)⟩
          have hD2P : (B'.st ⟨p2, by omega⟩).ddsV[0]'(by rw [(B'.st _).hLen, hLen2]; split_ifs <;> omega) = z2 ∧
              (B'.st ⟨p2, by omega⟩).ddsV[1]'(by rw [(B'.st _).hLen, hLen2]; split_ifs <;> omega) = z1 :=
            ⟨(hVGet hS2.2 hR2.symm _ _).trans (hpr2.2.1.symm.trans hu2),
             (hVGet hS2.2 (congrArg (· + 1) hR2.symm) _ _).trans (hpr2.2.2.symm.trans hv2)⟩
          have hD3P : (B'.st ⟨p3, by omega⟩).ddsV[if p2 = p3 then 1 else 0]'(by rw [(B'.st _).hLen, hLen3]; split_ifs <;> omega) = z1 ∧
              (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0) + 1]'(by rw [(B'.st _).hLen, hLen3]; split_ifs <;> omega) = z0 :=
            ⟨(hVGet hS3.2 hR3.symm _ _).trans (hpr3.2.1.symm.trans hu3),
             (hVGet hS3.2 (congrArg (· + 1) hR3.symm) _ _).trans (hpr3.2.2.symm.trans hv3)⟩
          have hConst' {a b : Nat} (hb : b < Kp) (hab : a ≤ b)
              (hz : ∀ u, a < u → u ≤ b → u ≠ 0 ∧ u ≠ p1 ∧ u ≠ p2 ∧ u ≠ p3) :
              (B'.st ⟨b, by omega⟩).vR = (B'.st ⟨a, by omega⟩).vR := by
            induction b with
            | zero =>
              have h0 : a = 0 := by omega
              exact congrArg (fun x : Fin B'.C.length => (B'.st x).vR) (Fin.ext h0.symm)
            | succ m ih =>
              by_cases hA : a = m + 1
              · subst hA; rfl
              · have h1 := B'.hVRL ⟨m, by omega⟩
                rw [show finRotate B'.C.length ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ from
                  Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at h1
                have hz' := hz (m + 1) (by omega) le_rfl
                have h0 : (B'.st ⟨m + 1, by omega⟩).ddsF.length = 0 := by
                  have h := hLenAt ⟨m + 1, hb⟩; dsimp only at h
                  simpa [hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2] using h
                exact (hVL_eq_vR' B' ⟨m + 1, by omega⟩ h0).symm.trans
                  (h1.symm.trans (ih (by omega) (by omega) (fun u h1 h2 => hz u h1 (by omega))))
          have hStepL (a b : Nat) (ha : a < Kp) (hb : b < Kp) (hsucc : (a + 1) % Kp = b) :
              (B'.st ⟨a, by omega⟩).vR = (B'.st ⟨b, by omega⟩).vL := by
            have h := B'.hVRL ⟨a, by omega⟩
            rwa [show finRotate B'.C.length ⟨a, by omega⟩ = ⟨b, by omega⟩ from
              Fin.ext (by rw [finRotate_val]; dsimp; rw [hL', hsucc])] at h
          have hGetS (u : Fin Kp) := d3_f0_sig_getD hp12 hp23 hp3pos hp3Lt u
          have hVR_p (u : Fin Kp) :
              let (zU, eU) := sig.getD u.val default
              (B'.st (u.cast hL'.symm)).vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              (B'.st (u.cast hL'.symm)).ddsF.length = eU.size ∧
              ∀ (j : Nat) (hj : j < (B'.st (u.cast hL'.symm)).ddsF.length),
                (B'.st (u.cast hL'.symm)).ddsV[j + 1]'(by rw [(B'.st _).hLen]; omega) =
                  (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                (B'.st (u.cast hL'.symm)).ddsV[j]'(by rw [(B'.st _).hLen]; omega) =
                  (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
            have hVR0 : (B'.st ⟨0, by omega⟩).vR = if p1 = 0 then z2 else z1 := by
              by_cases hp : p1 = 0
              · rw [ite_eq_left hp]
                have := (hStepEnds' B' ⟨0, by omega⟩ 1 (by rw [hLen0, ite_eq_left hp]; omega)).2 (by rw [hLen0, ite_eq_left hp])
                have hP := hD1P.2; simp only [hp, ↓reduceIte] at hP
                have hCast : (⟨p1, by omega⟩ : Fin B'.C.length) = ⟨0, by omega⟩ := Fin.ext hp
                have hEqV : ∀ (i1 i2 : Fin B'.C.length), i1 = i2 → (h1 : 2 < (B'.st i1).ddsV.length) → (h2 : 2 < (B'.st i2).ddsV.length) →
                    (B'.st i1).ddsV[2]'h1 = z2 → (B'.st i2).ddsV[2]'h2 = z2 := by
                  rintro _ _ rfl _ _ h; exact h
                exact this.symm.trans (hEqV ⟨p1, by omega⟩ ⟨0, by omega⟩ hCast _ _ hP)
              · rw [ite_eq_right hp]
                exact ((hStepEnds' B' ⟨0, by omega⟩ 0 (by rw [hLen0, ite_eq_right hp]; omega)).2 (by rw [hLen0, ite_eq_right hp])).symm.trans hD0P.2
            have hVR1 : (B'.st ⟨p1, by omega⟩).vR = z2 := by
              have := (hStepEnds' B' ⟨p1, by omega⟩ (if p1 = 0 then 1 else 0) (by rw [hLen1]; split_ifs <;> omega)).2 (by rw [hLen1]; split_ifs <;> omega)
              exact this.symm.trans hD1P.2
            have hVR2 : (B'.st ⟨p2, by omega⟩).vR = if p2 = p3 then z0 else z1 := by
              by_cases hp : p2 = p3
              · rw [ite_eq_left hp]
                have := (hStepEnds' B' ⟨p2, by omega⟩ 1 (by rw [hLen2, ite_eq_left hp]; omega)).2 (by rw [hLen2, ite_eq_left hp])
                have hP := hD3P.2; simp only [hp, ↓reduceIte] at hP
                have hCast : (⟨p3, by omega⟩ : Fin B'.C.length) = ⟨p2, by omega⟩ := Fin.ext hp.symm
                have hEqV : ∀ (i1 i2 : Fin B'.C.length), i1 = i2 → (h1 : 2 < (B'.st i1).ddsV.length) → (h2 : 2 < (B'.st i2).ddsV.length) →
                    (B'.st i1).ddsV[2]'h1 = z0 → (B'.st i2).ddsV[2]'h2 = z0 := by
                  rintro _ _ rfl _ _ h; exact h
                exact this.symm.trans (hEqV ⟨p3, by omega⟩ ⟨p2, by omega⟩ hCast _ _ hP)
              · rw [ite_eq_right hp]
                exact ((hStepEnds' B' ⟨p2, by omega⟩ 0 (by rw [hLen2, ite_eq_right hp]; omega)).2 (by rw [hLen2, ite_eq_right hp])).symm.trans hD2P.2
            have hVR3 : (B'.st ⟨p3, by omega⟩).vR = z0 := by
              have := (hStepEnds' B' ⟨p3, by omega⟩ (if p2 = p3 then 1 else 0) (by rw [hLen3]; split_ifs <;> omega)).2 (by rw [hLen3]; split_ifs <;> omega)
              exact this.symm.trans hD3P.2
            have hLift {i1 i2 : Fin B'.C.length} (hi : i1 = i2) {zU : Nat} {eU : Array (Nat × Nat)}
                (h : (B'.st i2).vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                     (B'.st i2).ddsF.length = eU.size ∧
                     ∀ (j : Nat) (hj : j < (B'.st i2).ddsF.length),
                       (B'.st i2).ddsV[j + 1]'(by rw [(B'.st i2).hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                       (B'.st i2).ddsV[j]'(by rw [(B'.st i2).hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) :
                (B'.st i1).vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                (B'.st i1).ddsF.length = eU.size ∧
                ∀ (j : Nat) (hj : j < (B'.st i1).ddsF.length),
                  (B'.st i1).ddsV[j + 1]'(by rw [(B'.st i1).hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                  (B'.st i1).ddsV[j]'(by rw [(B'.st i1).hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
              subst hi; exact h
            rw [hGetS u]; dsimp only
            by_cases h0 : u.val = 0
            · have huE : u.cast hL'.symm = ⟨0, by omega⟩ := Fin.ext h0
              rw [ite_eq_left h0]
              by_cases hp : p1 = 0
              · rw [ite_eq_left hp]; rw [ite_eq_left hp] at hVR0
                exact hLift huE ⟨hVR0, by rw [hLen0, ite_eq_left hp]; rfl, fun j hj => by
                  rw [hLen0, ite_eq_left hp] at hj; interval_cases j
                  · exact ⟨hD0P.2, hD0P.1⟩
                  · have := hD1P; simp only [hp, ↓reduceIte] at this
                    exact ⟨(show (B'.st ⟨0, by omega⟩).ddsV[2]'_ = _ from by
                      have hCast : (⟨p1, by omega⟩ : Fin B'.C.length) = ⟨0, by omega⟩ := Fin.ext hp
                      exact (show ∀ i1 i2 : Fin B'.C.length, i1 = i2 → (h1 : 2 < (B'.st i1).ddsV.length) → (h2 : 2 < (B'.st i2).ddsV.length) → (B'.st i1).ddsV[2]'h1 = z2 → (B'.st i2).ddsV[2]'h2 = z2 from by rintro _ _ rfl _ _ h; exact h) ⟨p1, by omega⟩ ⟨0, by omega⟩ hCast _ _ this.2),
                      (show (B'.st ⟨0, by omega⟩).ddsV[1]'_ = _ from by
                      have hCast : (⟨p1, by omega⟩ : Fin B'.C.length) = ⟨0, by omega⟩ := Fin.ext hp
                      exact (show ∀ i1 i2 : Fin B'.C.length, i1 = i2 → (h1 : 1 < (B'.st i1).ddsV.length) → (h2 : 1 < (B'.st i2).ddsV.length) → (B'.st i1).ddsV[1]'h1 = z1 → (B'.st i2).ddsV[1]'h2 = z1 from by rintro _ _ rfl _ _ h; exact h) ⟨p1, by omega⟩ ⟨0, by omega⟩ hCast _ _ this.1)⟩⟩
              · rw [ite_eq_right hp]; rw [ite_eq_right hp] at hVR0
                exact hLift huE ⟨hVR0, by rw [hLen0, ite_eq_right hp]; rfl, fun j hj => by
                  rw [hLen0, ite_eq_right hp] at hj; interval_cases j; exact ⟨hD0P.2, hD0P.1⟩⟩
            · simp only [h0, ↓reduceIte]
              by_cases h1 : u.val < p1
              · simp only [h1, ↓reduceIte]
                have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                  have h := hLenAt u; simpa [h0, show u.val ≠ p1 by omega, show u.val ≠ p2 by omega, show u.val ≠ p3 by omega] using h
                have hV := hConst' (a := 0) (b := u.val) u.isLt (by omega) (fun k hk1 hk2 => by omega)
                rw [hVR0, ite_eq_right (by omega : ¬(p1 = 0))] at hV
                exact ⟨hV, hL0, fun _ hj => by omega⟩
              · simp only [h1, ↓reduceIte]
                by_cases h2 : u.val = p1
                · have huE : u.cast hL'.symm = ⟨p1, by omega⟩ := Fin.ext h2
                  rw [ite_eq_left h2]
                  exact hLift huE ⟨hVR1, by rw [hLen1, ite_eq_right (by omega : ¬(p1 = 0))]; rfl, fun j hj => by
                    rw [hLen1, ite_eq_right (by omega : ¬(p1 = 0))] at hj; interval_cases j
                    have := hD1P; simp only [show ¬(p1 = 0) by omega, ↓reduceIte] at this; exact ⟨this.2, this.1⟩⟩
                · simp only [h2, ↓reduceIte]
                  by_cases h3 : u.val < p2
                  · simp only [h3, ↓reduceIte]
                    have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                      have h := hLenAt u; simpa [h0, h2, show u.val ≠ p2 by omega, show u.val ≠ p3 by omega] using h
                    have hV := hConst' (a := p1) (b := u.val) u.isLt (by omega) (fun k hk1 hk2 => by omega)
                    rw [hVR1] at hV; exact ⟨hV, hL0, fun _ hj => by omega⟩
                  · simp only [h3, ↓reduceIte]
                    by_cases h4 : u.val = p2
                    · have huE : u.cast hL'.symm = ⟨p2, by omega⟩ := Fin.ext h4
                      rw [ite_eq_left h4]
                      by_cases hp : p2 = p3
                      · rw [ite_eq_left hp]; rw [ite_eq_left hp] at hVR2
                        exact hLift huE ⟨hVR2, by rw [hLen2, ite_eq_left hp]; rfl, fun j hj => by
                          rw [hLen2, ite_eq_left hp] at hj; interval_cases j
                          · exact ⟨hD2P.2, hD2P.1⟩
                          · have := hD3P; simp only [hp, ↓reduceIte] at this
                            have hCast : (⟨p3, by omega⟩ : Fin B'.C.length) = ⟨p2, by omega⟩ := Fin.ext hp.symm
                            exact ⟨(show ∀ i1 i2 : Fin B'.C.length, i1 = i2 → (h1 : 2 < (B'.st i1).ddsV.length) → (h2 : 2 < (B'.st i2).ddsV.length) → (B'.st i1).ddsV[2]'h1 = z0 → (B'.st i2).ddsV[2]'h2 = z0 from by rintro _ _ rfl _ _ h; exact h) ⟨p3, by omega⟩ ⟨p2, by omega⟩ hCast _ _ this.2,
                                   (show ∀ i1 i2 : Fin B'.C.length, i1 = i2 → (h1 : 1 < (B'.st i1).ddsV.length) → (h2 : 1 < (B'.st i2).ddsV.length) → (B'.st i1).ddsV[1]'h1 = z1 → (B'.st i2).ddsV[1]'h2 = z1 from by rintro _ _ rfl _ _ h; exact h) ⟨p3, by omega⟩ ⟨p2, by omega⟩ hCast _ _ this.1⟩⟩
                      · rw [ite_eq_right hp]; rw [ite_eq_right hp] at hVR2
                        exact hLift huE ⟨hVR2, by rw [hLen2, ite_eq_right hp]; rfl, fun j hj => by
                          rw [hLen2, ite_eq_right hp] at hj; interval_cases j; exact ⟨hD2P.2, hD2P.1⟩⟩
                    · simp only [h4, ↓reduceIte]
                      by_cases h5 : u.val < p3
                      · simp only [h5, ↓reduceIte]
                        have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                          have h := hLenAt u; simpa [h0, h2, h4, show u.val ≠ p3 by omega] using h
                        have hV := hConst' (a := p2) (b := u.val) u.isLt (by omega) (fun k hk1 hk2 => by omega)
                        rw [hVR2, ite_eq_right (by omega : ¬(p2 = p3))] at hV
                        exact ⟨hV, hL0, fun _ hj => by omega⟩
                      · simp only [h5, ↓reduceIte]
                        by_cases h6 : u.val = p3
                        · have huE : u.cast hL'.symm = ⟨p3, by omega⟩ := Fin.ext h6
                          rw [ite_eq_left h6]
                          exact hLift huE ⟨hVR3, by rw [hLen3, ite_eq_right (by omega : ¬(p2 = p3))]; rfl, fun j hj => by
                            rw [hLen3, ite_eq_right (by omega : ¬(p2 = p3))] at hj; interval_cases j
                            have := hD3P; simp only [show ¬(p2 = p3) by omega, ↓reduceIte] at this; exact ⟨this.2, this.1⟩⟩
                        · simp only [h6, ↓reduceIte]
                          have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                            have h := hLenAt u; simpa [h0, h2, h4, h6] using h
                          have hV := hConst' (a := p3) (b := u.val) u.isLt (by omega) (fun k hk1 hk2 => by omega)
                          rw [hVR3] at hV; exact ⟨hV, hL0, fun _ hj => by omega⟩
          -- Compute exact degrees `(d0, d1, d2) = (a0+3, b1i+b2i+4, a2+3)`
          have hShC (k : Fin 3) : shellNeighborDegree D (zBij k).val =
              ((Finset.univ : Finset (Fin Kp)).filter fun u => (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV).card := by
            unfold shellNeighborDegree
            rw [DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deep_shell_neighbors_eq_ddsV_image D hT hm30 B'.C B'.hImgDS B'.st B'.hNext B'.hPrev (zBij k).property,
                Finset.card_image_of_injective _ B'.C.vertex_injective]
            exact Finset.card_bij (fun i _ => i.cast hL') (fun i hi => by simpa using hi)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun u hu => ⟨u.cast hL'.symm, by simpa using hu, rfl⟩)
          have hMemK (u : Fin Kp) (k : Fin 3) :
              (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV ↔
                let (zU, eU) := sig.getD u.val default
                zU % 3 = k.val ∨ ∃ j < eU.size, (eU.getD j default).1 % 3 = k.val ∨ (eU.getD j default).2 % 3 = k.val := by
            have hm := hVR_p u; rcases hgu : sig.getD u.val default with ⟨zU, eU⟩
            rw [hgu] at hm; dsimp only at hm
            constructor
            · intro hIn; obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hIn
              by_cases h0 : idx = 0
              · subst h0; by_cases he0 : eU.size = 0
                · have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by omega
                  have hV0 := (hMemV0' B' _ hL0 _).mp hIn; rw [hVL_eq_vR' B' _ hL0, hm.1] at hV0
                  exact Or.inl (congrArg Fin.val (zBij.injective (Subtype.ext hV0.symm)))
                · exact Or.inr ⟨0, by omega, Or.inr (congrArg Fin.val (zBij.injective (Subtype.ext ((hm.2.2 0 (by omega)).2.symm.trans hEq))))⟩
              · exact Or.inr ⟨idx - 1, by have := (B'.st (u.cast hL'.symm)).hLen; omega,
                  Or.inl (congrArg Fin.val (zBij.injective (Subtype.ext ((hm.2.2 (idx - 1) (by have := (B'.st (u.cast hL'.symm)).hLen; omega)).1.symm.trans
                    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hEq)))))⟩
            · rintro (hz | ⟨j, hj, h1 | h2⟩)
              · rw [show (zBij k).val = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext hz.symm), ← hm.1]
                have hl := (B'.st (u.cast hL'.symm)).ddsV_last
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(B'.st _).hLen]; omega)] at hl
                rw [← Option.some.inj hl]; exact List.getElem_mem _
              · rw [show (zBij k).val = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext h1.symm), ← (hm.2.2 j (hm.2.1.symm ▸ hj)).1]
                exact List.getElem_mem _
              · rw [show (zBij k).val = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext h2.symm), ← (hm.2.2 j (hm.2.1.symm ▸ hj)).2]
                exact List.getElem_mem _
          have hInPair (k : Fin 3) (u : Fin Kp) :
              (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV ↔
                (k.val = 0 ∧ (u.val = 0 ∨ p3 ≤ u.val)) ∨
                (k.val = 2 ∧ (p1 ≤ u.val ∧ u.val ≤ p2)) ∨
                (k.val = 1 ∧ (u.val ≤ p1 ∨ (p2 ≤ u.val ∧ u.val ≤ p3))) := by
            rw [hMemK u k, hGetS u]
            have hAux (uv p1' p2' p3' kv : Nat) (h12 : p1' < p2') (h23 : p2' ≤ p3') (hkv : kv < 3) :
                (let p := if uv = 0 then (if p1' = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
                    else if uv < p1' then (1, #[])
                    else if uv = p1' then (2, #[(2, 1)])
                    else if uv < p2' then (2, #[])
                    else if uv = p2' then (if p2' = p3' then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
                    else if uv < p3' then (1, #[])
                    else if uv = p3' then (0, #[(0, 1)])
                    else (0, #[])
                 p.1 % 3 = kv ∨ ∃ j < p.2.size, (p.2.getD j default).1 % 3 = kv ∨ (p.2.getD j default).2 % 3 = kv) ↔
                (kv = 0 ∧ (uv = 0 ∨ p3' ≤ uv)) ∨
                (kv = 2 ∧ (p1' ≤ uv ∧ uv ≤ p2')) ∨
                (kv = 1 ∧ (uv ≤ p1' ∨ (p2' ≤ uv ∧ uv ≤ p3'))) := by
              by_cases c0 : uv = 0
              · rw [ite_eq_left c0]; by_cases d1 : p1' = 0
                · simp only [d1, ↓reduceIte, c0]
                  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2) with rfl | rfl | rfl
                  · exact ⟨fun _ => Or.inl ⟨rfl, Or.inl trivial⟩, fun _ => Or.inr ⟨0, by decide, Or.inr (by decide)⟩⟩
                  · exact ⟨fun _ => Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩), fun _ => Or.inr ⟨0, by decide, Or.inl (by decide)⟩⟩
                  · exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, by omega, by omega⟩), fun _ => Or.inl (by decide)⟩
                · simp only [d1, ↓reduceIte, c0]
                  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2) with rfl | rfl | rfl
                  · exact ⟨fun _ => Or.inl ⟨rfl, Or.inl trivial⟩, fun _ => Or.inr ⟨0, by decide, Or.inr (by decide)⟩⟩
                  · exact ⟨fun _ => Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩), fun _ => Or.inl (by decide)⟩
                  · simp; omega
              · rw [ite_eq_right c0]; by_cases c1 : uv < p1'
                · rw [ite_eq_left c1]; simp; omega
                · rw [ite_eq_right c1]; by_cases c2 : uv = p1'
                  · rw [ite_eq_left c2]; simp [c2]; omega
                  · rw [ite_eq_right c2]; by_cases c3 : uv < p2'
                    · rw [ite_eq_left c3]; simp; omega
                    · rw [ite_eq_right c3]; by_cases c4 : uv = p2'
                      · rw [ite_eq_left c4]; by_cases d2 : p2' = p3'
                        · simp only [d2, ↓reduceIte, c4]
                          rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2) with rfl | rfl | rfl
                          · exact ⟨fun _ => Or.inl ⟨rfl, Or.inr (by omega)⟩, fun _ => Or.inl (by decide)⟩
                          · exact ⟨fun _ => Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩), fun _ => Or.inr ⟨0, by decide, Or.inl (by decide)⟩⟩
                          · exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, by omega, by omega⟩), fun _ => Or.inr ⟨0, by decide, Or.inr (by decide)⟩⟩
                        · simp only [d2, ↓reduceIte, c4]
                          rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2) with rfl | rfl | rfl
                          · simp; omega
                          · exact ⟨fun _ => Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩), fun _ => Or.inl (by decide)⟩
                          · exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, by omega, by omega⟩), fun _ => Or.inr ⟨0, by decide, Or.inr (by decide)⟩⟩
                      · rw [ite_eq_right c4]; by_cases c5 : uv < p3'
                        · rw [ite_eq_left c5]; simp; omega
                        · rw [ite_eq_right c5]; by_cases c6 : uv = p3'
                          · rw [ite_eq_left c6]; simp [c6]; omega
                          · rw [ite_eq_right c6]; simp; omega
            exact hAux u.val p1 p2 p3 k.val hp12 hp23 k.isLt
          have hCards := d3_f0_range_cards hp12 hp23 hp3pos hp3Lt
          have hC0 : shellNeighborDegree D z0 = a0 + 2 := by
            have h := hShC 0; change shellNeighborDegree D z0 = _ at h; rw [h, ← hCards.1]
            exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 0 u).mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 0 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
          have hC2 : shellNeighborDegree D z2 = a2 + 2 := by
            have h := hShC 2; change shellNeighborDegree D z2 = _ at h; rw [h, ← hCards.2.1]
            exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 2 u).mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 2 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
          have hC1 : shellNeighborDegree D z1 = b1i + b2i + 2 := by
            have h := hShC 1; change shellNeighborDegree D z1 = _ at h; rw [h, ← hCards.2.2]
            exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 1 u).mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 1 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
          have hD0 : siteDegree D z0 = a0 + 3 := by have := hDegEq z0 hz0D; omega
          have hD1 : siteDegree D z1 = b1i + b2i + 4 := by have := hDegEq z1 hz1D; omega
          have hD2 : siteDegree D z2 = a2 + 3 := by have := hDegEq z2 hz2D; omega
          have hTupOr := d3_coreTuple_f0_mem D hT hm30 hd3 hF0 hz01 hz12 hz02 hz0D hz1D hz2D hDD10 hDD21 hDD12 hD0 hD1 hD2 hInExcl
          have hSigIn : sig ∈ enumD3F0CoreTups Kp excl := by
            unfold enumD3F0CoreTups
            exact List.mem_flatMap.mpr ⟨a0, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨a2, List.mem_range.mpr (by omega),
                List.mem_flatMap.mpr ⟨b1i, List.mem_range.mpr (by omega),
                  List.mem_flatMap.mpr ⟨b2i, List.mem_range.mpr (by omega), by
                    have hCO : (excl.contains [1, a0 + 1, b1i + b2i, a2 + 1] || excl.contains [1, a2 + 1, b1i + b2i, a0 + 1]) = true := by
                      simpa only [Bool.or_eq_true, List.contains_iff_mem] using hTupOr
                    rw [show a0 + a2 + b1i + b2i + 2 = Kp from hSumK, hCO]; simp [sig]⟩⟩⟩⟩
          exact ⟨B', hL', p0, zBij, sig, hSigLen, fun u => hBV' (u.cast hCLen.symm), hVR_p, Or.inl ⟨hF0, hSigIn⟩⟩
  · -- **`f = 1` (`K_3` triangle)**
    obtain ⟨fDDD, hfDDD⟩ := Finset.card_pos.mp (by omega : 0 < (dddFaces D).card)
    have hSum3 : (∑ i : Fin B.C.length, (B.st i).ddsF.length) = 3 := by rw [B.hSumDds]; have := B.hEulerD; omega
    have hLe1 (i : Fin B.C.length) : (B.st i).ddsF.length ≤ 1 :=
      d3_f1_step_len_le_one D hd3 (B.hS i) (B.st i) hfDDD
    let ones := Finset.univ.filter fun i : Fin B.C.length => (B.st i).ddsF.length = 1
    have hOnesC : ones.card = 3 := by
      have hEq : ∑ i : Fin B.C.length, (B.st i).ddsF.length = ∑ i : Fin B.C.length, if i ∈ ones then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => by
          have := hLe1 i
          by_cases h1 : (B.st i).ddsF.length = 1
          · simp [ones, h1]
          · simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, h1, ↓reduceIte]; omega
      rw [hEq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter] at hSum3; exact hSum3
    have hDD2 z (hz : z ∈ DeepSites D) : deepDegree D z = 2 := by
      rw [hDeepDegEq z hz]
      have hEq : (DeepSites D).filter (fun w => w ≠ z ∧ VoronoiAdjacent D.center z w) = (DeepSites D).erase z := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hw, hn, _⟩ => ⟨hn, hw⟩, fun ⟨hn, hw⟩ => ⟨hw, hn, adjacent_of_face D fDDD hn.symm
          ((Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [hDeepCard, fDDD.card])).symm ▸ hz)
          ((Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [hDeepCard, fDDD.card])).symm ▸ hw)⟩⟩
      rw [hEq, Finset.card_erase_of_mem hz, hDeepCard]
    obtain ⟨p0Fin, hp0M⟩ := Finset.card_pos.mp (by omega : 0 < ones.card)
    obtain ⟨B', hL'0, hBV', hBS'⟩ := shiftD3BaseCycle_gen D hd3 B p0Fin.val
    have hL' : B'.C.length = Kp := hL'0.trans hCLen
    let off (q : Fin B.C.length) : Nat := (q.val + B.C.length - p0Fin.val) % B.C.length
    have hOffEq q1 q2 : off q1 = off q2 ↔ q1 = q2 :=
      ⟨fun h => Fin.ext (off_inj_mod q1.isLt q2.isLt p0Fin.isLt h), fun h => by subst h; rfl⟩
    let offs := (ones.erase p0Fin).image off
    have hOffsC : offs.card = 2 := by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h => (hOffEq _ _).mp h),
          Finset.card_erase_of_mem hp0M, hOnesC]
    obtain ⟨u1, v1, _, hOffsEq⟩ := Finset.card_eq_two.mp hOffsC
    let d1 := min u1 v1; let d2 := max u1 v1
    have hdOrd : 1 ≤ d1 ∧ d1 < d2 ∧ d2 < Kp := by
      have hm x (hx : x ∈ offs) : 1 ≤ x ∧ x < Kp := by
        obtain ⟨q, hqE, rfl⟩ := Finset.mem_image.mp hx
        have hqne := (Finset.mem_erase.mp hqE).1
        have h0 : off p0Fin = 0 := by dsimp [off]; rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self]
        have := hOffEq q p0Fin; have : off q < Kp := by rw [← hCLen]; exact Nat.mod_lt _ B.C.length_pos
        omega
      have h1 := hm u1 (by rw [hOffsEq]; simp); have h2 := hm v1 (by rw [hOffsEq]; simp); omega
    have hLen1' (u : Fin Kp) : (B'.st (u.cast hL'.symm)).ddsF.length =
        if u.val = 0 ∨ u.val = d1 ∨ u.val = d2 then 1 else 0 := by
      let q : Fin B.C.length := ⟨(p0Fin.val + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
      have hQoff : off q = u.val := by
        dsimp [off, q]; simpa [Nat.mod_eq_of_lt p0Fin.isLt] using
          add_mod_sub_cancel B.C.length_pos (hCLen.symm ▸ u.isLt) (s := p0Fin.val)
      have hIff : q ∈ ones ↔ u.val = 0 ∨ u.val = d1 ∨ u.val = d2 := by
        by_cases h0 : u.val = 0
        · have hOff0 : off p0Fin = 0 := by change (p0Fin.val + B.C.length - p0Fin.val) % B.C.length = 0; rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self]
          rw [(hOffEq q p0Fin).mp (hQoff.trans (h0.trans hOff0.symm)), h0]; exact ⟨fun _ => Or.inl rfl, fun _ => hp0M⟩
        · have hne : q ≠ p0Fin := fun h => h0 (by rw [← hQoff, h]; dsimp [off]; rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self])
          have : q ∈ ones ↔ off q ∈ offs := ⟨fun h => Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hne, h⟩, rfl⟩,
            fun h => by obtain ⟨q', hq', he⟩ := Finset.mem_image.mp h; rw [← (hOffEq q' q).mp he]; exact (Finset.mem_erase.mp hq').2⟩
          rw [this, hQoff, hOffsEq]; simp only [Finset.mem_insert, Finset.mem_singleton, h0, false_or, d1, d2]; omega
      have hBSeq : (B'.st (u.cast hL'.symm)).ddsF = (B.st q).ddsF := by
        simpa [Fin.cast] using (hBS' (u.cast hCLen.symm)).2.2.1
      rw [hBSeq]; have := hLe1 q
      by_cases hm : q ∈ ones
      · rw [ite_eq_left (hIff.mp hm)]; exact (Finset.mem_filter.mp hm).2
      · rw [ite_eq_right (mt hIff.mpr hm)]
        exact Nat.eq_zero_of_not_pos fun hp => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_antisymm (hLe1 q) hp⟩)
    have hConst1 {a b : Nat} (hb : b < Kp) (hab : a ≤ b)
        (hz : ∀ u, a < u → u ≤ b → ¬(u = 0 ∨ u = d1 ∨ u = d2)) :
        (B'.st ⟨b, by omega⟩).vR = (B'.st ⟨a, by omega⟩).vR := by
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        exact congrArg (fun i => (B'.st i).vR) (Fin.ext ha0.symm)
      | succ m ih =>
        by_cases hA : a = m + 1
        · exact congrArg (fun i => (B'.st i).vR) (Fin.ext hA.symm)
        · have h1 := B'.hVRL ⟨m, by omega⟩
          rw [show finRotate B'.C.length ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ from
            Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at h1
          have h0 : (B'.st ⟨m + 1, by omega⟩).ddsF.length = 0 := by
            have := hLen1' ⟨m + 1, hb⟩; rw [ite_eq_right (hz (m + 1) (by omega) le_rfl)] at this; exact this
          exact (hVL_eq_vR' B' ⟨m + 1, by omega⟩ h0).symm.trans (h1.symm.trans (ih (by omega) (by omega) (fun u h1 h2 => hz u h1 (by omega))))
    have h0L : (B'.st ⟨0, by omega⟩).ddsF.length = 1 := by simpa using hLen1' ⟨0, hKpPos⟩
    have h1L : (B'.st ⟨d1, by omega⟩).ddsF.length = 1 := by simpa [show d1 < Kp by omega] using hLen1' ⟨d1, by omega⟩
    have h2L : (B'.st ⟨d2, by omega⟩).ddsF.length = 1 := by simpa [show d2 < Kp by omega] using hLen1' ⟨d2, by omega⟩
    let z0 := (B'.st ⟨0, by omega⟩).vL; let z1 := (B'.st ⟨0, by omega⟩).vR; let z2 := (B'.st ⟨d1, by omega⟩).vR
    have hD0_dir : dirE ((B'.st ⟨0, by omega⟩).ddsF[0]'(by omega)) = {(B'.C.vertex ⟨0, by omega⟩, z1), (z1, z0), (z0, B'.C.vertex ⟨0, by omega⟩)} := by
      have h := B'.hSddDir ⟨0, by omega⟩ ⟨0, by omega⟩; dsimp only at h
      rw [(hStepEnds' B' ⟨0, by omega⟩ 0 (by omega)).1 rfl,
          (hStepEnds' B' ⟨0, by omega⟩ 0 (by omega)).2 (by omega)] at h; exact h
    have hV1L : (B'.st ⟨d1, by have := hdOrd.2.1; have := hdOrd.2.2; omega⟩).vL = z1 := by
      have h := hConst1 (a := 0) (b := d1 - 1) (by have := hdOrd.2.1; have := hdOrd.2.2; omega) (by omega) (fun u h1 h2 => by omega)
      have hR := B'.hVRL ⟨d1 - 1, by have := hdOrd.2.1; have := hdOrd.2.2; omega⟩
      rw [show finRotate B'.C.length ⟨d1 - 1, by have := hdOrd.2.1; have := hdOrd.2.2; omega⟩ = ⟨d1, by have := hdOrd.2.1; have := hdOrd.2.2; omega⟩ from
        Fin.ext (by rw [finRotate_val]; dsimp; rw [show d1 - 1 + 1 = d1 by have := hdOrd.1; omega, Nat.mod_eq_of_lt (by have := hdOrd.2.1; have := hdOrd.2.2; omega)])] at hR
      exact hR.symm.trans h
    have hV2L : (B'.st ⟨d2, by have := hdOrd.2.2; omega⟩).vL = z2 := by
      have h := hConst1 (a := d1) (b := d2 - 1) (by have := hdOrd.2.2; omega) (by have := hdOrd.2.1; omega) (fun u h1 h2 => by omega)
      have hR := B'.hVRL ⟨d2 - 1, by have := hdOrd.2.2; omega⟩
      rw [show finRotate B'.C.length ⟨d2 - 1, by have := hdOrd.2.2; omega⟩ = ⟨d2, by have := hdOrd.2.2; omega⟩ from
        Fin.ext (by rw [finRotate_val]; dsimp; rw [show d2 - 1 + 1 = d2 by have := hdOrd.1; have := hdOrd.2.1; omega, Nat.mod_eq_of_lt (by have := hdOrd.2.2; omega)])] at hR
      exact hR.symm.trans h
    have hV2R : (B'.st ⟨d2, by omega⟩).vR = z0 := by
      have h := hConst1 (a := d2) (b := Kp - 1) (by omega) (by omega) (fun u h1 h2 => by omega)
      have hR := B'.hVRL ⟨Kp - 1, by omega⟩
      rw [show finRotate B'.C.length ⟨Kp - 1, by omega⟩ = ⟨0, by omega⟩ from
        Fin.ext (by rw [finRotate_val]; dsimp; rw [show Kp - 1 + 1 = Kp by omega, hL', Nat.mod_self])] at hR
      exact h.symm.trans hR
    have hD0M := (B'.st ⟨0, by omega⟩).vL_mem; have hD1M := (B'.st ⟨0, by omega⟩).vR_mem; have hD2M := (B'.st ⟨d1, by omega⟩).vR_mem
    have hTriNe (i : Fin B'.C.length) (hL : (B'.st i).ddsF.length = 1) : (B'.st i).vL ≠ (B'.st i).vR := fun e => by
      have hc := ((B'.st i).ddsF[0]'(by omega)).card
      rw [(B'.st i).ddsF_verts 0 (by omega), (hStepEnds' B' i 0 (by omega)).1 rfl, (hStepEnds' B' i 0 (by omega)).2 (by omega), e] at hc
      have : ({B'.C.vertex i, (B'.st i).vR, (B'.st i).vR} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {(B'.st i).vR}
      omega
    have hz01 : z0 ≠ z1 := hTriNe ⟨0, by omega⟩ h0L
    have hz12 : z1 ≠ z2 := by rw [← hV1L]; exact hTriNe ⟨d1, by omega⟩ h1L
    have hz20 : z2 ≠ z0 := by rw [← hV2L, ← hV2R]; exact hTriNe ⟨d2, by omega⟩ h2L
    have hZCard3 : ({z0, z1, z2} : Finset (Fin D.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hz01, hz20.symm]), Finset.card_insert_of_notMem (by simp [hz12]), Finset.card_singleton]
    have hDeepEq3 : DeepSites D = {z0, z1, z2} :=
      (Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (by rw [hDeepCard, hZCard3])).symm
    have hfDDDVal : fDDD.val = {z0, z1, z2} :=
      Finset.eq_of_subset_of_card_le (by rw [← hDeepEq3]; exact (mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [hZCard3, fDDD.card])
    have hZ01D : (z0, z1) ∈ dirE fDDD :=
      (dirE_either_of_val hfDDDVal).resolve_right fun hr => by
        have hEq := directed_edge_unique D.normalizedCover ((B'.st ⟨0, by omega⟩).ddsF[0]'(by omega)) fDDD (z1, z0)
          (by change (z1, z0) ∈ dirE _; rw [hD0_dir]; simp) hr
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((B'.st ⟨0, by omega⟩).ddsF_iff _).mp (List.getElem_mem (show 0 < (B'.st ⟨0, by omega⟩).ddsF.length by omega)))).2).2
        have h3 := (Finset.mem_filter.mp hfDDD).2; rw [hEq] at h2; omega
    have hfDDDDir : dirE fDDD = {(z0, z1), (z1, z2), (z2, z0)} := dirE_of_val_and_edge hfDDDVal hZ01D
    let a1 := d1; let a2 := d2 - d1; let a3 := Kp - d2
    let sig := sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3
    have hSigLen : sig.length = Kp := by simp [sig, sideF1Sig, a1, a2, a3]; omega
    let zBij := mkZBij z0 z1 z2 hz01 hz12 hz20.symm hD0M hD1M hD2M
    have hMatch (u : Fin Kp) :
        let stU := B'.st (u.cast hL'.symm); let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
      have hG : sig.getD u.val default =
          if u.val = 0 then (1, #[(1, 0)])
          else if u.val < d1 then (1, #[])
          else if u.val = d1 then (2, #[(2, 1)])
          else if u.val < d2 then (2, #[])
          else if u.val = d2 then (0, #[(0, 2)])
          else (0, #[]) := by
        rw [List.getD_eq_getElem _ _ (by rw [hSigLen]; exact u.isLt)]
        have hL1' : (sideF1Sig 0 1 a1).length = d1 := by simp [sideF1Sig, a1]; omega
        have hL2' : (sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2).length = d2 := by simp [sideF1Sig, a1, a2]; omega
        have hConsRep {α : Type} (hd : α) (tl : α) (m n : Nat) (h1 : n < (hd :: List.replicate m tl).length) (hn : 0 < n) :
            (hd :: List.replicate m tl)[n]'h1 = tl := by cases n with | zero => omega | succ _ => simp
        change (sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3)[u.val]'(by change u.val < sig.length; rw [hSigLen]; exact u.isLt) = _
        by_cases c0 : u.val = 0
        · rw [ite_eq_left c0, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_left (by rw [hL1']; omega)]; simp [c0, sideF1Sig]
        · rw [ite_eq_right c0]
          by_cases c1 : u.val < d1
          · rw [ite_eq_left c1, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_left (by rw [hL1']; exact c1)]; exact hConsRep _ _ _ _ _ (by omega)
          · rw [ite_eq_right c1]
            by_cases c2 : u.val = d1
            · rw [ite_eq_left c2, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_right (by rw [hL1']; omega)]
              have hSub : u.val - (sideF1Sig 0 1 a1).length = 0 := by rw [hL1']; omega
              change (sideF1Sig 1 2 a2)[u.val - (sideF1Sig 0 1 a1).length]'(by simp [sideF1Sig]; omega) = (2, #[(2, 1)])
              simp only [hSub]; rfl
            · rw [ite_eq_right c2]
              by_cases c3 : u.val < d2
              · rw [ite_eq_left c3, List.getElem_append_left (by rw [hL2']; exact c3), List.getElem_append_right (by rw [hL1']; omega)]; simp only [hL1']; exact hConsRep _ _ _ _ _ (by omega)
              · rw [ite_eq_right c3]
                by_cases c4 : u.val = d2
                · rw [ite_eq_left c4, List.getElem_append_right (by rw [hL2']; omega)]
                  have hSub : u.val - (sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2).length = 0 := by rw [hL2']; omega
                  change (sideF1Sig 2 0 a3)[u.val - (sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2).length]'(by simp [sideF1Sig]; omega) = (0, #[(0, 2)])
                  simp only [hSub]; rfl
                · rw [ite_eq_right c4, List.getElem_append_right (by rw [hL2']; omega)]; simp only [hL2']; exact hConsRep _ _ _ _ _ (by omega)
      rw [hG]
      have hLu : (B'.st (u.cast hL'.symm)).ddsF.length = if u.val = 0 ∨ u.val = d1 ∨ u.val = d2 then 1 else 0 := hLen1' u
      by_cases c0 : u.val = 0
      · have hCast0 : u.cast hL'.symm = ⟨0, by omega⟩ := Fin.ext c0
        have hl1 : (B'.st (u.cast hL'.symm)).ddsF.length = 1 := by rw [hCast0]; exact h0L
        simp only [c0, ↓reduceIte]
        refine ⟨by rw [hCast0]; simp [zBij, mkZBij, mkZBij_of_card, z1], hl1, fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨((hStepEnds' B' _ 0 (by omega)).2 (by omega)).trans (congrArg (fun i => (B'.st i).vR) hCast0),
                 ((hStepEnds' B' _ 0 (by omega)).1 rfl).trans (congrArg (fun i => (B'.st i).vL) hCast0)⟩⟩
      · simp only [c0, ↓reduceIte]
        by_cases c1 : u.val < d1
        · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, show u.val ≠ d1 by omega, show u.val ≠ d2 by omega] using hLu
          simp only [c1, ↓reduceIte]
          exact ⟨hConst1 (a := 0) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega), hl0, fun j hj => by omega⟩
        · simp only [c1, ↓reduceIte]
          by_cases c2 : u.val = d1
          · have hCast1 : u.cast hL'.symm = ⟨d1, by omega⟩ := Fin.ext c2
            have hl1 : (B'.st (u.cast hL'.symm)).ddsF.length = 1 := by rw [hCast1]; exact h1L
            simp only [c2, ↓reduceIte]
            refine ⟨by rw [hCast1]; rfl, hl1, fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0
              exact ⟨((hStepEnds' B' _ 0 (by omega)).2 (by omega)).trans (by rw [hCast1]; rfl),
                     ((hStepEnds' B' _ 0 (by omega)).1 rfl).trans (by rw [hCast1]; exact hV1L)⟩⟩
          · simp only [c2, ↓reduceIte]
            by_cases c3 : u.val < d2
            · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, c2, show u.val ≠ d2 by omega] using hLu
              simp only [c3, ↓reduceIte]
              exact ⟨hConst1 (a := d1) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega), hl0, fun j hj => by omega⟩
            · simp only [c3, ↓reduceIte]
              by_cases c4 : u.val = d2
              · have hCast2 : u.cast hL'.symm = ⟨d2, by omega⟩ := Fin.ext c4
                have hl1 : (B'.st (u.cast hL'.symm)).ddsF.length = 1 := by rw [hCast2]; exact h2L
                simp only [c4, ↓reduceIte]
                refine ⟨by rw [hCast2]; exact hV2R, hl1, fun j hj => by
                  have hj0 : j = 0 := by omega
                  subst hj0
                  exact ⟨(hStepEnds' B' _ 0 (by omega)).2 (by omega) |>.trans (by rw [hCast2]; exact hV2R),
                         (hStepEnds' B' _ 0 (by omega)).1 rfl |>.trans (by rw [hCast2]; exact hV2L)⟩⟩
              · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, c2, c4] using hLu
                simp only [c4, ↓reduceIte]
                exact ⟨(hConst1 (a := d2) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega)).trans hV2R, hl0, fun j hj => by omega⟩
    have hCards := d3_f1_range_cards hdOrd.1 hdOrd.2.1 hdOrd.2.2
    have hShC (k : Fin 3) : shellNeighborDegree D (zBij k).val =
        ((Finset.univ : Finset (Fin Kp)).filter fun u => (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV).card := by
      unfold shellNeighborDegree
      rw [DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deep_shell_neighbors_eq_ddsV_image D hT hm30 B'.C B'.hImgDS B'.st B'.hNext B'.hPrev (zBij k).property,
          Finset.card_image_of_injective _ B'.C.vertex_injective]
      exact Finset.card_bij (fun i _ => i.cast hL') (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun u hu => ⟨u.cast hL'.symm, by simpa using hu, rfl⟩)
    have hMemF1 (u : Fin Kp) :
        ((z0 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ u.val = 0 ∨ d2 ≤ u.val) ∧
        ((z1 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ u.val ≤ d1) ∧
        ((z2 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ d1 ≤ u.val ∧ u.val ≤ d2) := by
      have hLu := hLen1' u
      by_cases c0 : u.val = 0
      · rw [show u.cast hL'.symm = ⟨0, by omega⟩ from Fin.ext c0, c0, hMemV1' B' _ h0L, hMemV1' B' _ h0L, hMemV1' B' _ h0L]
        simp only [true_or, iff_true, Nat.zero_le, show ¬(d1 ≤ 0) by omega, false_and, iff_false]
        exact ⟨Or.inl rfl, Or.inr rfl, fun h => h.elim (fun e => hz20 e) (fun e => hz12 e.symm)⟩
      · by_cases c1 : u.val < d1
        · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, show u.val ≠ d1 by omega, show u.val ≠ d2 by omega] using hLu
          rw [hMemV0' B' _ hl0, hMemV0' B' _ hl0, hMemV0' B' _ hl0, hVL_eq_vR' B' _ hl0,
              show (B'.st (u.cast hL'.symm)).vR = z1 from hConst1 (a := 0) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega)]
          exact ⟨⟨fun e => (hz01 e).elim, fun h => by omega⟩, ⟨fun _ => c1.le, fun _ => rfl⟩, ⟨fun e => (hz12 e.symm).elim, fun h => by omega⟩⟩
        · by_cases c2 : u.val = d1
          · rw [show u.cast hL'.symm = ⟨d1, by omega⟩ from Fin.ext c2, c2, hMemV1' B' _ h1L, hMemV1' B' _ h1L, hMemV1' B' _ h1L, hV1L]
            exact ⟨⟨fun h => (h.elim hz01 (fun e => hz20 e.symm)).elim, fun h => by omega⟩,
                   ⟨fun _ => le_rfl, fun _ => Or.inl rfl⟩, ⟨fun _ => ⟨le_rfl, by omega⟩, fun _ => Or.inr rfl⟩⟩
          · by_cases c3 : u.val < d2
            · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, c2, show u.val ≠ d2 by omega] using hLu
              rw [hMemV0' B' _ hl0, hMemV0' B' _ hl0, hMemV0' B' _ hl0, hVL_eq_vR' B' _ hl0,
                  show (B'.st (u.cast hL'.symm)).vR = z2 from hConst1 (a := d1) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega)]
              exact ⟨⟨fun e => (hz20 e.symm).elim, fun h => by omega⟩, ⟨fun e => (hz12 e).elim, fun h => by omega⟩, ⟨fun _ => ⟨by omega, c3.le⟩, fun _ => rfl⟩⟩
            · by_cases c4 : u.val = d2
              · rw [show u.cast hL'.symm = ⟨d2, by omega⟩ from Fin.ext c4, c4, hMemV1' B' _ h2L, hMemV1' B' _ h2L, hMemV1' B' _ h2L, hV2L, hV2R]
                exact ⟨⟨fun _ => Or.inr le_rfl, fun _ => Or.inr rfl⟩,
                       ⟨fun h => (h.elim hz12 (fun e => hz01 e.symm)).elim, fun h => by omega⟩, ⟨fun _ => ⟨by omega, le_rfl⟩, fun _ => Or.inl rfl⟩⟩
              · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa [c0, c2, c4] using hLu
                rw [hMemV0' B' _ hl0, hMemV0' B' _ hl0, hMemV0' B' _ hl0, hVL_eq_vR' B' _ hl0,
                    show (B'.st (u.cast hL'.symm)).vR = z0 from (hConst1 (a := d2) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega)).trans hV2R]
                exact ⟨⟨fun _ => Or.inr (by omega), fun _ => rfl⟩, ⟨fun e => (hz01 e.symm).elim, fun h => by omega⟩, ⟨fun e => (hz20 e).elim, fun h => by omega⟩⟩
    have hD1E : siteDegree D z1 = a1 + 3 := by
      have h1 := hDegEq z1 hD1M; rw [hDD2 z1 hD1M, show shellNeighborDegree D z1 = d1 + 1 by
        have hC := hShC 1; change shellNeighborDegree D z1 = _ at hC; rw [hC, ← hCards.1]
        exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).2.1.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).2.1.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
    have hD2E : siteDegree D z2 = a2 + 3 := by
      have h1 := hDegEq z2 hD2M; rw [hDD2 z2 hD2M, show shellNeighborDegree D z2 = d2 - d1 + 1 by
        have hC := hShC 2; change shellNeighborDegree D z2 = _ at hC; rw [hC, ← hCards.2.1]
        exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).2.2.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).2.2.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
    have hD0E : siteDegree D z0 = a3 + 3 := by
      have h1 := hDegEq z0 hD0M; rw [hDD2 z0 hD0M, show shellNeighborDegree D z0 = Kp - d2 + 1 by
        have hC := hShC 0; change shellNeighborDegree D z0 = _ at hC; rw [hC, ← hCards.2.2]
        exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).1.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).1.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
    have hTupIn := d3_coreTuple_f1_mem D hT hm30 hd3 hF1 hz01 hz12 hz20 hD0M hD1M hD2M hD1E hD2E hD0E hInExcl
    have hSigIn : sig ∈ enumD3F1CoreTups Kp excl := by
      unfold enumD3F1CoreTups
      refine List.mem_flatMap.mpr ⟨a1, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨a2, List.mem_range.mpr (by omega), ?_⟩⟩
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
          ite_eq_left (by rw [show Kp - a1 - a2 = a3 by omega]; exact List.contains_iff_mem.mpr hTupIn)]
      simp [sig, show Kp - a1 - a2 = a3 by omega]
    exact ⟨B', hL', p0Fin.val, zBij, sig, hSigLen, fun u => hBV' (u.cast hCLen.symm), hMatch,
      Or.inr ⟨hF1, hSigIn, fDDD, hfDDD, hfDDDDir⟩⟩

/-! ### Section 3: Unified `c1 ∈ {1, 2}, c2 = 0` Pure-Shell Geometry & `D3CleanCoreAlign` -/

private lemma finRotate_iter_val' {n : Nat} (_hn : 0 < n) (j : Fin n) (m : Nat) :
    ((finRotate n)^[m] j).val = (j.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]

private noncomputable def p3Equiv (pk : Nat) : Fin 3 ≃ Fin 3 :=
  d3Perm3_equiv pk

private lemma p3Equiv_apply (pk k : Nat) (hk : k < 3) :
    (p3Equiv pk ⟨k, hk⟩).val = d3Perm3 pk k := rfl

private lemma pureShell_eq_singlePocket_of_c2_zero (D : C30) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hc2 : doublePocketCount D = 0) :
    singlePocketSites D = pureShellSites D ∧
    ∀ s ∈ pureShellSites D, ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center s t := by
  classical
  have hCard := pureShell_pocket_conservation_of_cover D hT hm30
  have hSub : singlePocketSites D ⊆ pureShellSites D := Finset.filter_subset _ _
  have hEq : singlePocketSites D = pureShellSites D :=
    Finset.eq_of_subset_of_card_le hSub (by unfold singlePocketCount at hCard; omega)
  exact ⟨hEq, fun s hs t ht => (Finset.mem_filter.mp (hEq.symm ▸ hs : s ∈ singlePocketSites D)).2 t ht⟩

private lemma d3_non_sso_of_dist2 (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (hK5 : 5 ≤ K) (x y : Nat)
    (hDiff : (y + K - x % K) % K = 2)
    (f : D.Face) (hf : f ∈ ssoFaces (cPatch D hT ha0))
    (hx : shellRing (cPatch D hT ha0) ((⟨x % K, Nat.mod_lt _ (by omega)⟩ : Fin K).cast hK.symm) ∈ f.val)
    (hy : shellRing (cPatch D hT ha0) ((⟨y % K, Nat.mod_lt _ (by omega)⟩ : Fin K).cast hK.symm) ∈ f.val) :
    False := by
  let P := cPatch D hT ha0
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  obtain ⟨idx, _, hiEq⟩ := Finset.mem_image.mp hf
  have hOv := hiEq ▸ P.outside_vertices idx
  have hMem (q : Nat) (hq : shellRing P ((⟨q % K, Nat.mod_lt _ (by omega)⟩ : Fin K).cast hK.symm) ∈ f.val) :
      q % K = idx.val ∨ q % K = (idx.val + 1) % K := by
    have hm := hOv ▸ hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · left; have := congrArg Fin.val (shellRing_inj P (e.trans (show P.vertex idx = shellRing P (idx.cast (centralPatch_size_eq_shellCount P)) from rfl)))
      simpa [hSzP] using this
    · right
      have hN : P.vertex (finRotate P.size idx) =
          shellRing P ((⟨(idx.val + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K).cast hK.symm) := by
        unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [hSzP])
      have := congrArg Fin.val (shellRing_inj P (e.trans hN)); simpa using this
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (e ▸ P.support_outer idx) (shellRing_shell P _)).elim
  have hx' := hMem x hx; have hy' := hMem y hy
  have hIdxL : idx.val < K := Nat.lt_of_lt_of_eq idx.isLt hSzP
  have hModSub (k : Nat) (hk : k < K) : (y % K + K - k) % K = (y + K - k) % K := by
    have hYle := Nat.mod_le y K
    rw [show y % K + K - k = y % K + (K - k) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show y + (K - k) = y + K - k by omega]
  rcases hx' with ex | ex <;> rcases hy' with ey | ey
  · rw [ex, ← ey, show y + K - y % K = (y / K + 1) * K by
      have := Nat.div_add_mod y K; rw [Nat.mul_comm] at this; rw [Nat.add_mul, Nat.one_mul]; omega,
      Nat.mul_mod_left] at hDiff; omega
  · rw [ex, ← hModSub idx.val hIdxL, ey] at hDiff
    have h1 := add_mod_sub_cancel (by omega : 0 < K) (by omega : 1 < K) (s := idx.val)
    rw [Nat.mod_eq_of_lt hIdxL] at h1; rw [h1] at hDiff; omega
  · rw [ex, ← hModSub ((idx.val + 1) % K) (Nat.mod_lt _ (by omega)), ey] at hDiff
    by_cases c : idx.val + 1 < K
    · rw [Nat.mod_eq_of_lt c, show idx.val + K - (idx.val + 1) = K - 1 by omega,
          Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hDiff; omega
    · rw [show idx.val + 1 = K by omega, Nat.mod_self, Nat.sub_zero,
          show idx.val + K = (K - 1) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hDiff; omega
  · rw [ex, ← hModSub ((idx.val + 1) % K) (Nat.mod_lt _ (by omega)), ey] at hDiff
    have h1 := add_mod_sub_cancel (by omega : 0 < K) (by omega : 0 < K) (s := idx.val + 1)
    rw [h1] at hDiff; omega

private theorem pureShell_ear_geometry (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    {c1 K : Nat} (hc1_12 : c1 = 1 ∨ c1 = 2) (hc1 : singlePocketCount D = c1)
    (hc2 : doublePocketCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    (hK : shellCount D = K) (B : D3BaseCycle D hd3) :
    let P := cPatch D hT ha0
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    let hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
    let rP (t : Nat) := shellRing P ((⟨t % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm)
    let fP (t : Nat) := P.insideFace ((⟨t % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hSzP.symm)
    (B.C.length = K - c1) ∧ (5 ≤ K) ∧
    (Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D) ∧
    ((sssFaces D).card = c1) ∧
    (∀ s ∈ pureShellSites D, ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center s t) ∧
    (∀ (t : Nat), rP t ∈ pureShellSites D →
      rP (t + K - 1) ∈ deepShellSites D ∧
      rP (t + 1) ∈ deepShellSites D ∧
      fP (t + K - 1) = fP t ∧
      fP t ∈ sssFaces D ∧
      dirE (fP t) = {(rP (t + K - 1), rP t), (rP t, rP (t + 1)), (rP (t + 1), rP (t + K - 1))} ∧
      (∀ (iP : Fin B.C.length), B.C.vertex iP = rP (t + K - 1) →
        B.C.vertex (finRotate B.C.length iP) = rP (t + 1))) ∧
    (∀ (t : Nat), rP t ∈ deepShellSites D → rP (t + 1) ∈ deepShellSites D →
      fP t ∈ dssFaces D ∧
      ∀ (i : Fin B.C.length), B.C.vertex i = rP t →
        B.C.vertex (finRotate B.C.length i) = rP (t + 1)) := by
  intro P hKPos hSzP rP fP
  classical
  have ⟨hSPEq, hNoAdj⟩ := pureShell_eq_singlePocket_of_c2_zero D hT hm30 hc2
  have hPureC : (pureShellSites D).card = c1 := by rw [← hSPEq]; exact hc1
  have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
    ext s; simp only [Finset.mem_sdiff]
    exact ⟨fun hs => ⟨(Finset.mem_filter.mp hs).1, fun hp =>
      let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; (Finset.mem_filter.mp hp).2 z hz ha⟩,
      fun ⟨hsS, hnp⟩ => by
        by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩)⟩
  have hPureSub : pureShellSites D ⊆ ShellSites D := Finset.filter_subset _ _
  have hCLen : B.C.length = K - c1 := by
    have := congrArg Finset.card B.hImgDS
    rw [Finset.card_image_of_injective _ B.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hDSEq, Finset.card_sdiff_of_subset hPureSub, ShellSites_card, hK, hPureC] at this
    exact this
  have hK5 : 5 ≤ K := by have := B.hGe4; omega
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hPartC := centralFaces_card_part D
  have hDssGe : K - c1 ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i => (B.st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hSssLe : (sssFaces D).card ≤ c1 := by have := B.hEulerD; omega
  have hRP_edge (t : Nat) : (rP t, rP (t + 1)) ∈ dirE (fP t) := by
    have h := P.inside_edge ((⟨t % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((⟨t % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hSzP.symm)) = rP (t + 1) := by
      unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; change (t % K + 1) % P.size = (t + 1) % K; rw [hSzP, Nat.mod_add_mod])
    rwa [hN] at h
  have hRP_inj (x y : Nat) (h : rP x = rP y) : x % K = y % K := by
    have := congrArg Fin.val (shellRing_inj P h); simpa using this
  have hInSss (t : Nat) (hp : rP t ∈ pureShellSites D ∨ rP (t + 1) ∈ pureShellSites D) :
      fP t ∈ sssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩,
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)⟩
    obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
    obtain ⟨hvf, hwf, _⟩ := dirE_owners (hRP_edge t)
    rcases hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2 z hzD (adjacent_of_face D _ (fun he => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 (he ▸ hzD)) hvf hzF)
    · exact (Finset.mem_filter.mp h2).2 z hzD (adjacent_of_face D _ (fun he => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 (he ▸ hzD)) hwf hzF)
  have hPrevSucc (t : Nat) : rP (t + K - 1 + 1) = rP t := by
    dsimp [rP]; congr 1; exact Fin.ext (by change (t + K - 1 + 1) % K = t % K; rw [show t + K - 1 + 1 = t + K by omega, Nat.add_mod_right])
  have hEarFaceEq (t : Nat) (ht : rP t ∈ pureShellSites D) : fP (t + K - 1) = fP t := by
    have hf1 : fP (t + K - 1) ∈ sssFaces D := hInSss (t + K - 1) (Or.inr (by rwa [hPrevSucc]))
    have hf2 : fP t ∈ sssFaces D := hInSss t (Or.inl ht)
    rcases hc1_12 with rfl | rfl
    · exact Finset.card_le_one_iff.mp hSssLe hf1 hf2
    · obtain ⟨s1, s2, hs12, hPEq⟩ := Finset.card_eq_two.mp hPureC
      have hOther : ∃ sO ∈ pureShellSites D, sO ≠ rP t := by
        have hm : rP t ∈ ({s1, s2} : Finset _) := hPEq ▸ ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ⟨s2, by rw [hPEq]; simp, hs12.symm⟩
        · exact ⟨s1, by rw [hPEq]; simp, hs12⟩
      obtain ⟨sO, hsOP, hsOne⟩ := hOther
      obtain ⟨tO, _, htO⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact (Finset.mem_filter.mp hsOP).1)
      have hEqTO : rP tO.val = sO := by
        dsimp only [rP]
        have hLt : tO.val < K := hK ▸ tO.isLt
        have hCast : ((⟨tO.val % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) = tO :=
          Fin.ext (Nat.mod_eq_of_lt hLt)
        rw [hCast]; exact htO
      have hfO : fP tO.val ∈ sssFaces D := hInSss tO.val (Or.inl (hEqTO.symm ▸ hsOP))
      have hDisj (g : D.Face) (hg1 : rP t ∈ g.val) (hg2 : sO ∈ g.val) : False :=
        hNoAdj (rP t) ht sO hsOP (adjacent_of_face D g hsOne.symm hg1 hg2)
      have hNe1 : fP (t + K - 1) ≠ fP tO.val := fun e => by
        have h1 : rP t ∈ (fP (t + K - 1)).val := by rw [← hPrevSucc t]; exact (dirE_owners (hRP_edge (t + K - 1))).2.1
        have h2 : sO ∈ (fP tO.val).val := hEqTO ▸ (dirE_owners (hRP_edge tO.val)).1
        exact hDisj (fP (t + K - 1)) h1 (e ▸ h2)
      have hNe2 : fP t ≠ fP tO.val := fun e => by
        have h1 : rP t ∈ (fP t).val := (dirE_owners (hRP_edge t)).1
        have h2 : sO ∈ (fP tO.val).val := hEqTO ▸ (dirE_owners (hRP_edge tO.val)).1
        exact hDisj (fP t) h1 (e ▸ h2)
      by_contra h12
      have h3 : ({fP (t + K - 1), fP t, fP tO.val} : Finset D.Face) ⊆ sssFaces D := fun g hg => by
        simp at hg; rcases hg with rfl | rfl | rfl <;> assumption
      have hc := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [h12, hNe1]), Finset.card_insert_of_notMem (by simp [hNe2]), Finset.card_singleton] at hc
      omega
  have hIdxEx (s : Fin D.m) (hs : s ∈ ShellSites D) : ∃ t : Fin (shellCount D), shellRing P t = s := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hs)
    exact ⟨t, ht⟩
  let idxOfP (s : Fin D.m) : Nat := if hs : s ∈ ShellSites D then (hIdxEx s hs).choose.val else 0
  have hSpecP (s : Fin D.m) (hs : s ∈ pureShellSites D) : rP (idxOfP s) = s := by
    have hS := (Finset.mem_filter.mp hs).1
    dsimp only [idxOfP]; rw [dite_eq_left hS]
    have hL : (hIdxEx s hS).choose.val < K := hK ▸ (hIdxEx s hS).choose.isLt
    have hC : ((⟨(hIdxEx s hS).choose.val % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) = (hIdxEx s hS).choose :=
      Fin.ext (Nat.mod_eq_of_lt hL)
    dsimp only [rP]; rw [hC]; exact (hIdxEx s hS).choose_spec
  have hSubSss : (pureShellSites D).image (fun s => fP (idxOfP s)) ⊆ sssFaces D := fun g hg => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact hInSss (idxOfP s) (Or.inl (by rw [hSpecP s hs]; exact hs))
  have hInjSss : Set.InjOn (fun s => fP (idxOfP s)) (pureShellSites D) := fun s1 hs1 s2 hs2 hEq => by
    by_contra hne
    have h1 : s1 ∈ (fP (idxOfP s1)).val := by have := (dirE_owners (hRP_edge (idxOfP s1))).1; rwa [hSpecP s1 hs1] at this
    have h2 : s2 ∈ (fP (idxOfP s2)).val := by have := (dirE_owners (hRP_edge (idxOfP s2))).1; rwa [hSpecP s2 hs2] at this
    have h2' : s2 ∈ (fP (idxOfP s1)).val := by dsimp only at hEq; rw [hEq]; exact h2
    exact hNoAdj s1 hs1 s2 hs2 (adjacent_of_face D _ hne h1 h2')
  have hSssCard : (sssFaces D).card = c1 :=
    le_antisymm hSssLe (by have := Finset.card_le_card hSubSss; rwa [Finset.card_image_of_injOn hInjSss, hPureC] at this)
  have hDssEqImg : Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]
          have := B.hEulerD; omega)
  have hEarChar : ∀ (g : D.Face), g ∈ sssFaces D →
      ∃ t : Nat, rP t ∈ pureShellSites D ∧ g = fP t ∧
        g.val = {rP (t + K - 1), rP t, rP (t + 1)} := by
    have hEq := Finset.eq_of_subset_of_card_le hSubSss (by rw [Finset.card_image_of_injOn hInjSss, hPureC, hSssCard])
    intro g hg; rw [← hEq] at hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    have ht : rP (idxOfP s) ∈ pureShellSites D := by rw [hSpecP s hs]; exact hs
    have hEF := hEarFaceEq (idxOfP s) ht
    have hE1 : (rP (idxOfP s + K - 1), rP (idxOfP s)) ∈ dirE (fP (idxOfP s)) := by
      have := hRP_edge (idxOfP s + K - 1); rwa [hPrevSucc, hEF] at this
    have hE2 := hRP_edge (idxOfP s)
    have hD := dirE_of_mem_cyc hE1 hE2
    have hNePN : rP (idxOfP s + K - 1) ≠ rP (idxOfP s + 1) := fun e => by
      have hM := hRP_inj _ _ e
      have h1 := add_mod_sub_cancel hKPos (by omega : 2 < K) (s := idxOfP s + K - 1)
      have hE : (idxOfP s + K - 1 + 2) % K = (idxOfP s + 1) % K := by
        rw [show idxOfP s + K - 1 + 2 = (idxOfP s + 1) + K by omega, Nat.add_mod_right]
      rw [hE, ← hM, show (idxOfP s + K - 1) % K + K - (idxOfP s + K - 1) % K = K by
        have := Nat.mod_lt (idxOfP s + K - 1) hKPos; omega, Nat.mod_self] at h1
      omega
    refine ⟨idxOfP s, ht, rfl, (Finset.eq_of_subset_of_card_le (fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact (dirE_owners hE1).1
      · exact (dirE_owners hE2).1
      · exact (dirE_owners hE2).2.1)
      (by rw [(fP _).card, Finset.card_insert_of_notMem (by simp [(dirE_owners hE1).2.2, hNePN]),
              Finset.card_pair (dirE_owners hE2).2.2])).symm⟩
  have hDiff2 (t : Nat) : ((t + 1) + K - (t + K - 1) % K) % K = 2 := by
    have h1 := add_mod_sub_cancel hKPos (by omega : 2 < K) (s := t + K - 1)
    have hE : (t + K - 1 + 2) % K = (t + 1) % K := by
      rw [show t + K - 1 + 2 = (t + 1) + K by omega, Nat.add_mod_right]
    rw [hE] at h1
    have hL : ((t + 1) + K - (t + K - 1) % K) % K = ((t + 1) % K + K - (t + K - 1) % K) % K := by
      have hm := Nat.mod_lt (t + K - 1) hKPos
      have hdiv := Nat.div_add_mod (t + 1) K
      have hd : (t + 1) + K - (t + K - 1) % K = ((t + 1) % K + K - (t + K - 1) % K) + K * ((t + 1) / K) := by omega
      rw [hd, Nat.add_mul_mod_self_left]
    rw [hL, h1]
  have hEarP (t : Nat) (ht : rP t ∈ pureShellSites D) :
      rP (t + K - 1) ∈ deepShellSites D ∧
      rP (t + 1) ∈ deepShellSites D ∧
      fP (t + K - 1) = fP t ∧
      fP t ∈ sssFaces D ∧
      dirE (fP t) = {(rP (t + K - 1), rP t), (rP t, rP (t + 1)), (rP (t + 1), rP (t + K - 1))} ∧
      (∀ (iP : Fin B.C.length), B.C.vertex iP = rP (t + K - 1) →
        B.C.vertex (finRotate B.C.length iP) = rP (t + 1)) := by
    have hEF := hEarFaceEq t ht
    have hE1 : (rP (t + K - 1), rP t) ∈ dirE (fP t) := by
      have := hRP_edge (t + K - 1); rwa [hPrevSucc, hEF] at this
    have hE2 := hRP_edge t
    have hDir := dirE_of_mem_cyc hE1 hE2
    have hPM : rP (t + K - 1) ∈ deepShellSites D := by
      rw [hDSEq]; exact Finset.mem_sdiff.mpr ⟨shellRing_shell P _, fun hp =>
        hNoAdj (rP (t + K - 1)) hp (rP t) ht (adjacent_of_face D _ (dirE_owners hE1).2.2 (dirE_owners hE1).1 (dirE_owners hE1).2.1)⟩
    have hNM : rP (t + 1) ∈ deepShellSites D := by
      rw [hDSEq]; exact Finset.mem_sdiff.mpr ⟨shellRing_shell P _, fun hp =>
        hNoAdj (rP t) ht (rP (t + 1)) hp (adjacent_of_face D _ (dirE_owners hE2).2.2 (dirE_owners hE2).1 (dirE_owners hE2).2.1)⟩
    have hNePN : rP (t + K - 1) ≠ rP (t + 1) := fun e => by
      have hM := hRP_inj _ _ e
      have h1 := add_mod_sub_cancel hKPos (by omega : 2 < K) (s := t + K - 1)
      rw [show t + K - 1 + 2 = (t + 1) + K by omega, Nat.add_mod_right, ← hM,
          show (t + K - 1) % K + K - (t + K - 1) % K = K by have := Nat.mod_lt (t + K - 1) hKPos; omega,
          Nat.mod_self] at h1; omega
    have hNotOtherSss (g : D.Face) (hgNe : g ≠ fP t) (h1 : rP (t + K - 1) ∈ g.val) (h2 : rP (t + 1) ∈ g.val) :
        g ∉ sssFaces D := fun hgSss => by
      obtain ⟨t2, ht2, rfl, hVal2⟩ := hEarChar g hgSss
      have hModNe : t2 % K ≠ t % K := fun hm =>
        hgNe (by dsimp [fP]; congr 1; exact Fin.ext hm)
      have hNP1 : rP (t + K - 1) ≠ rP t2 := fun e =>
        (Finset.mem_sdiff.mp (hDSEq ▸ hPM)).2 (e ▸ ht2)
      have hNP2 : rP (t + 1) ≠ rP t2 := fun e =>
        (Finset.mem_sdiff.mp (hDSEq ▸ hNM)).2 (e ▸ ht2)
      rw [hVal2] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have h1' : (t + K - 1) % K = (t2 + K - 1) % K ∨ (t + K - 1) % K = (t2 + 1) % K := by
        rcases h1 with e | e | e
        · exact Or.inl (hRP_inj _ _ e)
        · exact (hNP1 e).elim
        · exact Or.inr (hRP_inj _ _ e)
      have h2' : (t + 1) % K = (t2 + K - 1) % K ∨ (t + 1) % K = (t2 + 1) % K := by
        rcases h2 with e | e | e
        · exact Or.inl (hRP_inj _ _ e)
        · exact (hNP2 e).elim
        · exact Or.inr (hRP_inj _ _ e)
      have hS1 (a b : Nat) (h : (a + K - 1) % K = (b + K - 1) % K) : a % K = b % K := by
        have := congrArg (fun x => (x + 1) % K) h
        simpa [Nat.mod_add_mod, show a + K - 1 + 1 = a + K by omega, show b + K - 1 + 1 = b + K by omega] using this
      have hS2 (a b : Nat) (h : (a + 1) % K = (b + 1) % K) : a % K = b % K := by
        have hAux (x : Nat) : ((x + 1) % K + K - 1) % K = x % K := by
          have hxm := Nat.mod_lt x hKPos
          rw [Nat.add_mod x 1 K, Nat.mod_eq_of_lt (by omega : 1 < K)]
          by_cases hc : x % K + 1 < K
          · rw [Nat.mod_eq_of_lt hc, show x % K + 1 + K - 1 = x % K + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hxm]
          · rw [show x % K + 1 = K by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega
        rw [← hAux a, h, hAux b]
      rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2
      · exact hNePN (by dsimp [rP]; congr 1; exact Fin.ext (e1.trans e2.symm))
      · exact hModNe (hS1 t t2 e1).symm
      · -- `(t + K - 1) ≡ t2 + 1` and `t + 1 ≡ t2 + K - 1` ⇒ `4 ≡ 0 (mod K)`, impossible since `K ≥ 5`.
        have h4 : 4 % K = 0 := by
          have ha := congrArg (fun x => (x + 2) % K) e1
          have hE1 : (t + 1) % K = (t2 + 3) % K := by
            have hL : ((t + K - 1) % K + 2) % K = (t + 1) % K := by
              rw [Nat.mod_add_mod, show t + K - 1 + 2 = (t + 1) + K by omega, Nat.add_mod_right]
            have hR : ((t2 + 1) % K + 2) % K = (t2 + 3) % K := by
              rw [Nat.mod_add_mod, show t2 + 1 + 2 = t2 + 3 by omega]
            exact hL.symm.trans (ha.trans hR)
          have hE2 : (t2 + 3) % K = (t2 + K - 1) % K := hE1.symm.trans e2
          have hE3 := congrArg (fun x => (x + K - t2 % K) % K) hE2
          have hL : ((t2 + 3) % K + K - t2 % K) % K = 3 := add_mod_sub_cancel hKPos (by omega : 3 < K)
          have hR : ((t2 + K - 1) % K + K - t2 % K) % K = K - 1 := by
            rw [show t2 + K - 1 = t2 + (K - 1) by omega]; exact add_mod_sub_cancel hKPos (by omega : K - 1 < K)
          rw [hL, hR] at hE3; omega
        rw [Nat.mod_eq_of_lt (by omega : 4 < K)] at h4; omega
      · exact hNePN (by dsimp [rP]; congr 1; exact Fin.ext (e1.trans e2.symm))
    exact ⟨hPM, hNM, hEF, hInSss t (Or.inl ht), hDir, fun iP hiP =>
      dss_chord_step D hT ha0 hm30 hd3 hBnd B hDssEqImg hPM hNM hNePN
        (by rw [hDir]; simp)
        (fun f _ h1 h2 hS => d3_non_sso_of_dist2 D hT ha0 hK hK5 (t + K - 1) (t + 1) (hDiff2 t) f hS h1 h2)
        hNotOtherSss hiP⟩
  have hNonPure (t : Nat) (h1 : rP t ∈ deepShellSites D) (h2 : rP (t + 1) ∈ deepShellSites D) :
      fP t ∈ dssFaces D ∧ ∀ (i : Fin B.C.length), B.C.vertex i = rP t →
        B.C.vertex (finRotate B.C.length i) = rP (t + 1) := by
    have hNotSss : fP t ∉ sssFaces D := fun hm => by
      obtain ⟨t2, ht2, hEq, _⟩ := hEarChar (fP t) hm
      have hV1 : rP t ∈ (fP t2).val := hEq ▸ (dirE_owners (hRP_edge t)).1
      have hV2 : rP (t + 1) ∈ (fP t2).val := hEq ▸ (dirE_owners (hRP_edge t)).2.1
      have hVal := (hEarChar (fP t2) (hInSss t2 (Or.inl ht2)))
      have hV2' : (fP t2).val = {rP (t2 + K - 1), rP t2, rP (t2 + 1)} := by
        have hP2 := hEarP t2 ht2
        have hM1 := dirE_owners (show (rP (t2 + K - 1), rP t2) ∈ dirE (fP t2) by rw [hP2.2.2.2.2.1]; simp)
        have hM2 := dirE_owners (show (rP t2, rP (t2 + 1)) ∈ dirE (fP t2) by rw [hP2.2.2.2.2.1]; simp)
        have hNePN : rP (t2 + K - 1) ≠ rP (t2 + 1) := fun e => by
          have hM := hRP_inj _ _ e
          have h1 := add_mod_sub_cancel hKPos (by omega : 2 < K) (s := t2 + K - 1)
          rw [show t2 + K - 1 + 2 = (t2 + 1) + K by omega, Nat.add_mod_right, ← hM,
              show (t2 + K - 1) % K + K - (t2 + K - 1) % K = K by have := Nat.mod_lt (t2 + K - 1) hKPos; omega,
              Nat.mod_self] at h1; omega
        exact (Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact hM1.1; exact hM1.2.1; exact hM2.2.1)
          (by rw [(fP t2).card, Finset.card_insert_of_notMem (by simp [hM1.2.2, hNePN]), Finset.card_pair hM2.2.2])).symm
      rw [hV2'] at hV1 hV2; simp only [Finset.mem_insert, Finset.mem_singleton] at hV1 hV2
      have hN1 : rP t ≠ rP t2 := fun e => (Finset.mem_sdiff.mp (hDSEq ▸ h1)).2 (e ▸ ht2)
      have hN2 : rP (t + 1) ≠ rP t2 := fun e => (Finset.mem_sdiff.mp (hDSEq ▸ h2)).2 (e ▸ ht2)
      have ha : t % K = (t2 + K - 1) % K ∨ t % K = (t2 + 1) % K := by
        rcases hV1 with e | e | e
        · exact Or.inl (hRP_inj _ _ e)
        · exact (hN1 e).elim
        · exact Or.inr (hRP_inj _ _ e)
      have hb : (t + 1) % K = (t2 + K - 1) % K ∨ (t + 1) % K = (t2 + 1) % K := by
        rcases hV2 with e | e | e
        · exact Or.inl (hRP_inj _ _ e)
        · exact (hN2 e).elim
        · exact Or.inr (hRP_inj _ _ e)
      rcases ha with e1 | e1 <;> rcases hb with e2 | e2
      · have hNe := (dirE_owners (hRP_edge t)).2.2
        exact hNe (by dsimp [rP]; congr 1; exact Fin.ext (e1.trans e2.symm))
      · have h1 := add_mod_sub_cancel hKPos (by omega : 2 < K) (s := t2 + K - 1)
        rw [show t2 + K - 1 + 2 = (t2 + 1) + K by omega, Nat.add_mod_right, ← e2, ← e1,
            add_mod_sub_cancel hKPos (by omega : 1 < K) (s := t)] at h1; omega
      · have hd : ((t + 1) % K + K - t % K) % K = 1 := by
          have h1 := add_mod_sub_cancel hKPos (by omega : 1 < K) (s := t); exact h1
        have hEq2 : (t2 + 1) % K + 1 ≡ (t2 + K - 1) % K [MOD K] := by
          change ((t2 + 1) % K + 1) % K = (t2 + K - 1) % K % K
          rw [← e1, Nat.mod_add_mod, e2, Nat.mod_mod]
        have hS := congrArg (fun x => (x + K - (t2 + K - 1) % K) % K) hEq2
        have hL1 : (((t2 + 1) % K + 1) % K + K - (t2 + K - 1) % K) % K = 3 := by
          have hM1 : (t2 + 1) % K = (t2 + K - 1 + 2) % K := by rw [show t2 + K - 1 + 2 = (t2 + 1) + K by omega, Nat.add_mod_right]
          rw [hM1, Nat.mod_add_mod, show t2 + K - 1 + 2 + 1 = t2 + K - 1 + 3 by omega]
          exact add_mod_sub_cancel hKPos (by omega : 3 < K)
        have hR1 : ((t2 + K - 1) % K % K + K - (t2 + K - 1) % K) % K = 0 := by
          rw [Nat.mod_mod, show (t2 + K - 1) % K + K - (t2 + K - 1) % K = K by
            have := Nat.mod_lt (t2 + K - 1) hKPos; omega, Nat.mod_self]
        rw [hL1, hR1] at hS; omega
      · have hNe := (dirE_owners (hRP_edge t)).2.2
        exact hNe (by dsimp [rP]; congr 1; exact Fin.ext (e1.trans e2.symm))
    have hfC : fP t ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩
    have hNot0 : ((fP t).val ∩ DeepSites D).card ≠ 0 := fun h0 => hNotSss (Finset.mem_filter.mpr ⟨hfC, h0⟩)
    have hLe1 : ((fP t).val ∩ DeepSites D).card ≤ 1 := by
      have hE := hRP_edge t; obtain ⟨hvf, hwf, hne⟩ := dirE_owners hE
      have hSub : (fP t).val ∩ DeepSites D ⊆ (fP t).val \ {rP t, rP (t + 1)} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _) (Finset.mem_inter.mp hz).2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _) (Finset.mem_inter.mp hz).2⟩
      have hPair : ({rP t, rP (t + 1)} : Finset _) ⊆ (fP t).val := fun x hx => by
        simp at hx; exact hx.elim (· ▸ hvf) (· ▸ hwf)
      have hc := Finset.card_le_card hSub
      rw [Finset.card_sdiff_of_subset hPair, (fP t).card, Finset.card_pair hne] at hc; omega
    have hfDss : fP t ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine ⟨hfDss, fun i hi => ?_⟩
    have hEdge : (rP t, rP (t + 1)) ∈ deepRingEdges D :=
      (deepRingEdges_mem_iff D (deepGraphConnected_of_m30 D hT hm30) _ _).mpr
        ⟨fP t, hfDss, Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _),
         Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _), hRP_edge t⟩
    rw [← hi] at hEdge
    have hm : (B.C.vertex i, rP (t + 1)) ∈ outgoing (deepRingEdges D) (B.C.vertex i) :=
      Finset.mem_filter.mpr ⟨hEdge, rfl⟩
    rw [(B.st i).out_eq, Finset.mem_singleton] at hm
    rw [B.hNext i]; exact (congrArg Prod.snd hm).symm
  exact ⟨hCLen, hK5, hDssEqImg, hSssCard, hNoAdj, hEarP, hNonPure⟩

set_option maxHeartbeats 400000 in
/-- **Exact `hHShell` & `1 ≤ fanDegree` on ear tips for ANY `D3CleanCoreAlign` with `c2 = 0`
(`ears.size ∈ {0, 1, 2}`, `oooBoundaryEdges D = ∅`)!** -/
theorem clean_hHShell_and_tips_of_align (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hClean : oooBoundaryEdges D = ∅)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF) :
    sk.hShell = canonicalDihedralHShell D hT ha0 hK skShift false ∧
    (∀ fm ∈ (mkSkelMeta301 sk modeId).earFm,
      1 ≤ fanDegree D (canonicalDihedralRing D hT ha0 hK skShift false
        ⟨fm % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩)) := by
  classical
  let P3 := skel301D3Props_of_wf hWF
  have hK4 : 4 ≤ sk.K := P3.hK
  have hKPos : 0 < sk.K := by omega
  have hKp4 : 4 ≤ sk.Kp := P3.hKp
  have hKpPos : 0 < sk.Kp := by omega
  let P := cPatch D hT ha0
  have hSzP : P.size = sk.K := (centralPatch_size_eq_shellCount P).trans hK
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  let sAt (idx : Nat) : Fin D.m :=
    canonicalDihedralRing D hT ha0 hK skShift false ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩
  have hCRingEq (idx : Nat) :
      cRing D hT ha0 hK dpSh ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩ = sAt idx :=
    cRing_eq_canon D hT ha0 sk modeId hK rfl skShift idx
  have hSAtMod (idx : Nat) : sAt (idx % sk.K) = sAt idx := by dsimp [sAt]; simp
  have hSAt_eq_P (idx : Nat) :
      P.vertex ((dihedralShellIdx hKPos skShift false ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩).cast hSzP.symm) = sAt idx := rfl
  -- Star-cycle helper around `sAt idx`
  have hStarWalk (idx : Nat) (hidx : idx < sk.K) :
      let s := sAt idx
      let g := fanDegree D s
      let sPrev := sAt ((idx + sk.K - 1) % sk.K)
      let sNext := sAt ((idx + 1) % sk.K)
      ∃ (deg : Nat) (v : Fin deg → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center s) (F : Fin deg ≃ {f : D.Face // s ∈ f.val}),
        deg = siteDegree D s ∧ 4 ≤ deg ∧
        siteDegree D s = interiorNeighborCount D s + g + 1 ∧
        Function.Injective v ∧
        (∀ j : Fin deg, (F j).val ∈ (Finset.univ : Finset D.Face) ∧
          dirE (F j).val = {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)}) ∧
        (∀ j : Fin deg, ∀ (f : D.Face) (x y : Fin D.m),
          dirE f = {(s, x), (x, y), (y, s)} → (v j).val = x → (v (finRotate deg j)).val = y) ∧
        (∃ j0 : Fin deg, (v j0).val = sPrev ∧ (v ((finRotate deg)^[g + 2] j0)).val = sNext ∧
          (∀ m, 1 ≤ m → m ≤ g + 1 → (v ((finRotate deg)^[m] j0)).val ∈ BoundarySites D)) := by
    intro s g sPrev sNext
    let i : Fin P.size := (dihedralShellIdx hKPos skShift false ⟨idx, hidx⟩).cast hSzP.symm
    have hVi : P.vertex i = s := by dsimp [s, sAt, i]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hidx])
    have hSInt : s ∈ D.interiorSites := by rw [← hVi]; exact (Finset.mem_inter.mp (P.vertex_mem i)).1
    have hSNb := (mem_interiorSites_iff D s).mp hSInt
    have hFan := clean_outer_fan_structure D hT (canonicalCoreCover D hT ha0) P hClean i
    rw [hVi] at hFan
    let deg := siteDegree D s
    obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hSNb (k := deg) rfl
    have hdeg4 : 4 ≤ deg := interior_degree_ge_four D hSInt
    have hv_inj : Function.Injective v := fun x y hxy => F.injective (by rw [(hcyc x).2, (hcyc y).2, hxy])
    have hstep_dir (j : Fin deg) :
        dirE (F j).val = {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} := by
      unfold dirE; rw [(hcyc j).2, step_edges D.normalizedCover hSNb (v j), (hcyc j).1]
    have hNextOfDir (j : Fin deg) (f : D.Face) (x y : Fin D.m)
        (hD : dirE f = {(s, x), (x, y), (y, s)}) (hVx : (v j).val = x) :
        (v (finRotate deg j)).val = y := by
      have hFeq : (F j).val = f := directed_edge_unique D.normalizedCover (F j).val f (s, x)
        (by change (s, x) ∈ dirE (F j).val; rw [hstep_dir j, hVx]; simp)
        (by change (s, x) ∈ dirE f; rw [hD]; simp)
      have hYS : (y, s) ∈ dirE (F j).val := by rw [hFeq, hD]; simp
      rw [hstep_dir j] at hYS
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hYS
      rcases hYS with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ((v j).property.1 h2).elim
      · exact ((v (finRotate deg j)).property.1 h2).elim
      · exact h1.symm
    let iPrev := (finRotate P.size).symm i
    have hiPrevRot : finRotate P.size iPrev = i := (finRotate P.size).apply_symm_apply i
    have hViPrev : P.vertex iPrev = sPrev := by
      dsimp [sPrev, sAt, iPrev, i]; congr 1; apply (finRotate P.size).injective
      rw [hiPrevRot]; apply Fin.ext
      rw [finRotate_val]; dsimp only [dihedralShellIdx, Fin.val_cast]
      have hLHS : ((dihedralShellIdx hKPos skShift false ⟨idx, hidx⟩).cast hSzP.symm : Fin P.size).val =
          (skShift + idx) % sk.K := by simp [dihedralShellIdx]
      simp only [hSzP, Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
      symm
      calc ((skShift + (idx + sk.K - 1) % sk.K) % sk.K + 1) % sk.K
          = (skShift + (idx + sk.K - 1) % sk.K + 1) % sk.K := by rw [Nat.mod_add_mod]
        _ = ((skShift + 1) + (idx + sk.K - 1) % sk.K) % sk.K := by rw [show skShift + (idx + sk.K - 1) % sk.K + 1 = (skShift + 1) + (idx + sk.K - 1) % sk.K by omega]
        _ = ((skShift + 1) + (idx + sk.K - 1)) % sk.K := by rw [Nat.add_mod_mod]
        _ = ((skShift + idx) + sk.K) % sk.K := by rw [show skShift + 1 + (idx + sk.K - 1) = (skShift + idx) + sk.K by omega]
        _ = (skShift + idx) % sk.K := Nat.add_mod_right _ _
    have hViNext : P.vertex (finRotate P.size i) = sNext := by
      dsimp [sNext, sAt, i]
      exact congrArg P.vertex (Fin.ext (by
        rw [finRotate_val]; dsimp only [dihedralShellIdx, Fin.val_cast]
        simp only [hSzP, Bool.false_eq_true, ↓reduceIte,
          Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]))
    let a := supIdx P iPrev; let b := supIdx P i
    have hsInPrev : s ∈ (P.outsideFace iPrev).val := by rw [P.outside_vertices iPrev, hiPrevRot, hVi]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    let j0 : Fin deg := F.symm ⟨P.outsideFace iPrev, hsInPrev⟩
    have hFj0 : (F j0).val = P.outsideFace iPrev := congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hsInPrev⟩)
    have hPrevDir : dirE (P.outsideFace iPrev) = {(s, sPrev), (sPrev, D.boundary.owner a), (D.boundary.owner a, s)} := by
      have h := outsideFace_directedEdges P iPrev; rw [hiPrevRot, hVi, hViPrev] at h
      rw [show P.support iPrev = D.boundary.owner a from (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev).symm] at h
      unfold dirE; rw [h]
    have hVj0 : (v j0).val = sPrev ∧ (v (finRotate deg j0)).val = D.boundary.owner a := by
      have hD := hstep_dir j0; rw [hFj0, hPrevDir] at hD
      have hm1 : (s, sPrev) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} : Finset _) := by rw [← hD]; simp
      have hm2 : (D.boundary.owner a, s) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} : Finset _) := by rw [← hD]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      refine ⟨?_, ?_⟩
      · rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h.symm
        · exact ((v j0).property.1 h1).elim
        · exact ((v (finRotate deg j0)).property.1 h1).elim
      · rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hSNb (h1.symm ▸ D.boundary.owner_boundary a)).elim
        · exact ((v (finRotate deg j0)).property.1 h2).elim
        · exact h1.symm
    have hWalkBnd : ∀ m ≤ g, (v ((finRotate deg)^[m + 1] j0)).val = D.boundary.owner (ownerStep D m a) := by
      intro m hm; induction m with
      | zero => simpa [ownerStep] using hVj0.2
      | succ k ih =>
        have hDir : dirE (boundaryEdgeFace D (ownerStep D k a)) =
            {(s, D.boundary.owner (ownerStep D k a)), (D.boundary.owner (ownerStep D k a), D.boundary.owner (ownerStep D (k + 1) a)), (D.boundary.owner (ownerStep D (k + 1) a), s)} := by
          have h := boundaryEdgeFace_directedEdges D (ownerStep D k a)
          have hAp := hFan.2.1 k (by omega)
          rw [hAp, show D.boundary.next (ownerStep D k a) = ownerStep D (k + 1) a from (Function.iterate_succ_apply' D.boundary.next k a).symm] at h
          unfold dirE
          rw [h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hDir (ih (by omega))
    have hCurDir : dirE (P.outsideFace i) = {(s, D.boundary.owner b), (D.boundary.owner b, sNext), (sNext, s)} := by
      have h := outsideFace_directedEdges P i
      rw [show P.support i = D.boundary.owner b from (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P i).symm, hVi, hViNext] at h
      unfold dirE; rw [h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hVg2 : (v ((finRotate deg)^[g + 2] j0)).val = sNext := by
      simpa only [← Function.iterate_succ_apply'] using hNextOfDir ((finRotate deg)^[g + 1] j0) (P.outsideFace i) (D.boundary.owner b) sNext hCurDir
        (by rw [hWalkBnd g le_rfl, hFan.1])
    exact ⟨deg, v, F, rfl, hdeg4, hFan.2.2.2, hv_inj, fun j => ⟨Finset.mem_univ _, hstep_dir j⟩, hNextOfDir,
      ⟨j0, hVj0.1, hVg2, fun m hm1 hm2 => by
        have hB := hWalkBnd (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hB; rw [hB]; exact D.boundary.owner_boundary _⟩⟩
  have hModEqOfClose {s : Fin D.m} {deg L : Nat} {j0 : Fin deg}
      {v : Fin deg → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center s} {sPrev : Fin D.m}
      (hdeg4 : 4 ≤ deg) (hL4 : 4 ≤ L ∨ L = 3) (hv_inj : Function.Injective v)
      (hStart : (v j0).val = sPrev)
      (hEnd : (v ((finRotate deg)^[L] j0)).val = sPrev)
      (hNot : ∀ m, 1 ≤ m → m < L → (v ((finRotate deg)^[m] j0)).val ≠ sPrev) :
      deg = L := by
    have hGe : L ≤ deg := by
      by_contra hlt; push Not at hlt
      exact hNot deg (by omega) hlt (by
        have : (finRotate deg)^[deg] j0 = j0 := Fin.ext (by rw [finRotate_iter_val' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt])
        rw [this, hStart])
    have hLe : deg ≤ L := by
      have hFin := hv_inj (Subtype.ext (hEnd.trans hStart.symm))
      have hM : (j0.val + L) % deg = j0.val := by have := congrArg Fin.val hFin; rwa [finRotate_iter_val' (by omega)] at this
      have h0 : L % deg = 0 := by
        have h1 : (j0.val + L % deg) % deg = j0.val := by rwa [Nat.add_mod_mod]
        have hLt := Nat.mod_lt L (by omega : 0 < deg)
        by_cases hc : j0.val + L % deg < deg
        · rw [Nat.mod_eq_of_lt hc] at h1; omega
        · rw [show j0.val + L % deg = (j0.val + L % deg - deg) + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
    exact le_antisymm hLe hGe
  have hSAtInj (a b : Nat) (ha : a < sk.K) (hb : b < sk.K) (h : sAt a = sAt b) : a = b := by
    have hv := congrArg Fin.val (shellRing_inj P h); dsimp [dihedralShellIdx] at hv
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact off_inj_mod ha hb (Nat.mod_lt skShift hKPos) (by
      have h1 := congrArg (fun x => (x + sk.K - skShift % sk.K) % sk.K) hv
      rw [add_mod_sub_cancel hKPos ha, add_mod_sub_cancel hKPos hb] at h1
      exact congrArg (fun x => (x + sk.K - skShift % sk.K) % sk.K) h1)
  have hEarMem_iff (i : Nat) (hi : i < sk.K) :
      (sk.ears.toList.map (·.2)).contains i = true ↔ ∃ e : Fin sk.ears.size, (sk.ears[e]).2 = i := by
    rw [List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨p, hp, hfm⟩ => let ⟨e, he, hE⟩ := List.getElem_of_mem hp; ⟨⟨e, he⟩, by simpa [← hE] using hfm⟩,
           fun ⟨e, he⟩ => ⟨sk.ears[e], Array.getElem_mem_toList e.isLt, he⟩⟩
  have hTipCalc (i : Nat) (hi : i < sk.K) (e : Fin sk.ears.size) (he : (sk.ears[e]).2 = i) :
      interiorNeighborCount D (sAt i) = 2 ∧ 1 ≤ fanDegree D (sAt i) := by
    obtain ⟨deg, v, F, hDegE, hdeg4, hFan1, hv_inj, _, hNextOfDir, ⟨j0, hStart, hVg2, hBndM⟩⟩ := hStarWalk i hi
    rcases hEp : sk.ears[e] with ⟨rep, fm⟩; rw [hEp] at he; dsimp only at he; subst he
    have hEarSpec := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList e.isLt)
    dsimp only at hEarSpec
    have hPrevEq : (fm + sk.K - 1) % sk.K = sk.i2f.getD rep 0 := by
      rw [hEarSpec.2.1]; have hL := P3.hI2fLt rep hEarSpec.1
      by_cases hc : sk.i2f.getD rep 0 + 1 < sk.K
      · rw [Nat.mod_eq_of_lt hc, show sk.i2f.getD rep 0 + 1 + sk.K - 1 = sk.i2f.getD rep 0 + sk.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hL]
      · rw [show sk.i2f.getD rep 0 + 1 = sk.K by omega, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)]; omega
    have hNextEq : (fm + 1) % sk.K = sk.i2f.getD ((rep + 1) % sk.Kp) 0 := hEarSpec.2.2.symm
    have hEarD := align.hEar_dir e; rw [hEp] at hEarD; dsimp only at hEarD
    rw [hCRingEq, hCRingEq, hCRingEq, ← hPrevEq, ← hNextEq] at hEarD
    have hD' : dirE (align.earFace e) = {(sAt fm, sAt ((fm + 1) % sk.K)), (sAt ((fm + 1) % sk.K), sAt ((fm + sk.K - 1) % sk.K)), (sAt ((fm + sk.K - 1) % sk.K), sAt fm)} := by
      rw [hEarD]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hVEnd : (v ((finRotate deg)^[fanDegree D (sAt fm) + 3] j0)).val = sAt ((fm + sk.K - 1) % sk.K) := by
      simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hD' hVg2
    have hNot : ∀ m, 1 ≤ m → m < fanDegree D (sAt fm) + 3 → (v ((finRotate deg)^[m] j0)).val ≠ sAt ((fm + sk.K - 1) % sk.K) := fun m hm1 hm2 heq => by
      by_cases hb : m ≤ fanDegree D (sAt fm) + 1
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (heq ▸ hBndM m hm1 hb) (by dsimp [sAt]; exact (Finset.mem_inter.mp (P.vertex_mem _)).2)
      · have hmE : m = fanDegree D (sAt fm) + 2 := by omega
        rw [hmE, hVg2] at heq
        have := hSAtInj ((fm + 1) % sk.K) ((fm + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) heq
        have h2 : 2 = 0 := by
          have := congrArg (fun x => (x + sk.K - (fm + sk.K - 1) % sk.K) % sk.K) this
          have hL : ((fm + 1) % sk.K + sk.K - (fm + sk.K - 1) % sk.K) % sk.K = 2 := by
            have := add_mod_sub_cancel hKPos (by omega : 2 < sk.K) (s := fm + sk.K - 1)
            rwa [show fm + sk.K - 1 + 2 = (fm + 1) + sk.K by omega, Nat.add_mod_right] at this
          have hR : ((fm + sk.K - 1) % sk.K + sk.K - (fm + sk.K - 1) % sk.K) % sk.K = 0 := by
            rw [show (fm + sk.K - 1) % sk.K + sk.K - (fm + sk.K - 1) % sk.K = sk.K by have := Nat.mod_lt (fm + sk.K - 1) hKPos; omega, Nat.mod_self]
          rw [hL, hR] at this; exact this
        omega
    have hDegEq := hModEqOfClose hdeg4 (if h : fanDegree D (sAt fm) = 0 then Or.inr (by omega) else Or.inl (by omega)) hv_inj hStart hVEnd hNot
    have hDegInt : deg = interiorNeighborCount D (sAt fm) + fanDegree D (sAt fm) + 1 := hDegE.trans (by
      have := hFan1; unfold siteDegree at this ⊢; exact this)
    omega
  have hCheckWF := hWF; unfold checkSkel301D3WF at hCheckWF
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hCheckWF
  have hSzSk : sk.hShell.size = sk.K := hCheckWF.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hKAll := hCheckWF.1.2
  have hKpAll := hCheckWF.1.1.1.1.2
  have hHShellEq : sk.hShell = canonicalDihedralHShell D hT ha0 hK skShift false := by
    apply Array.ext (hSzSk.trans (by simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]))
    intro i hi1 hi2
    have hiK : i < sk.K := hSzSk ▸ hi1
    have hG1 : sk.hShell.getD i 0 = sk.hShell[i]'hi1 := by simp [Array.getD, hi1]
    have hG2 : (canonicalDihedralHShell D hT ha0 hK skShift false).getD i 0 =
        (canonicalDihedralHShell D hT ha0 hK skShift false)[i]'hi2 := by simp [Array.getD, hi2]
    rw [← hG1, ← hG2, canonicalDihedralHShell_getD D hT ha0 hK skShift false hiK]
    rw [show canonicalDihedralRing D hT ha0 hK skShift false ⟨i, hiK⟩ = sAt i from by dsimp [sAt]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hiK).symm]
    by_cases hTip : (sk.ears.toList.map (·.2)).contains i = true
    · obtain ⟨e, he⟩ := (hEarMem_iff i hiK).mp hTip
      have hSk2 : sk.hShell.getD i 0 = 2 := by
        have := (hKAll i hiK).2; rw [ite_eq_left hTip] at this
        simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1
      rw [hSk2, (hTipCalc i hiK e he).1]
    · have hNT : (sk.ears.toList.map (·.2)).contains i = false := Bool.eq_false_of_not_eq_true hTip
      obtain ⟨u, hu, huE⟩ := P3.hI2fSurj i hiK hNT
      let earFu := sk.ears.toList.map fun (r, _) => sk.i2f.getD r 0
      let earFv := sk.ears.toList.map fun (r, _) => sk.i2f.getD ((r + 1) % sk.Kp) 0
      have hSkV : sk.hShell.getD i 0 = 2 + ((sk.sddEdgeNbrs.getD i #[]).size + 1) +
          (if earFu.contains i then 1 else 0) + (if earFv.contains i then 1 else 0) := by
        have h1 := (hKAll i hiK).2; rw [ite_eq_right hTip] at h1
        have h2 := hKpAll u hu
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
        have hSad := h2.2.1; rw [huE] at hSad
        rw [h1.2, hSad]
      rw [hSkV]
      obtain ⟨deg, v, F, hDegE, hdeg4, hFan1, hv_inj, _, hNextOfDir, ⟨j0, hStart, hVg2, hBndM⟩⟩ := hStarWalk i hiK
      set g := fanDegree D (sAt i)
      set r := (sk.sddEdgeNbrs.getD i #[]).size
      set cR := if earFu.contains i then 1 else 0
      set cL := if earFv.contains i then 1 else 0
      let z (k : Nat) : Fin D.m := (align.deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [P3.hd]; decide)⟩).val
      let uPrev := (u + sk.Kp - 1) % sk.Kp
      let uNext := (u + 1) % sk.Kp
      let sNextCore := sAt (sk.i2f.getD uNext 0)
      let sPrevCore := sAt (sk.i2f.getD uPrev 0)
      have hNextStep : (v ((finRotate deg)^[g + 2 + cR] j0)).val = sNextCore := by
        by_cases hRF : earFu.contains i = true
        · obtain ⟨p, hp, hpf⟩ := List.mem_map.mp (List.contains_iff_mem.mp hRF)
          obtain ⟨e, he, hE⟩ := List.getElem_of_mem hp
          rcases hEp : sk.ears[e] with ⟨rep, fm⟩
          have hEp' : sk.ears.toList[e] = (rep, fm) := by simpa using hEp
          rw [← hE, hEp'] at hpf; dsimp only at hpf
          have hrepU : rep = u := by
            have := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList he); dsimp only at this
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · exact Nat.ne_of_lt (P3.hI2fMono rep u h hu) (hpf.trans huE.symm)
            · exact Nat.ne_of_gt (P3.hI2fMono u rep h this.1) (hpf.trans huE.symm)
          have hES := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList he); dsimp only at hES
          rw [hrepU] at hES
          have hFmN : fm = (i + 1) % sk.K := by rw [hES.2.1, huE]
          have hD := align.hEar_dir ⟨e, by simpa using he⟩
          have hEp0 : sk.ears[(⟨e, by simpa using he⟩ : Fin sk.ears.size)] = (rep, fm) := hEp
          dsimp only at hD; simp only [hEp0, hrepU, huE] at hD
          have hD' : dirE (align.earFace ⟨e, by simpa using he⟩) = {(sAt i, sAt ((i + 1) % sk.K)), (sAt ((i + 1) % sk.K), sNextCore), (sNextCore, sAt i)} := by
            rw [hD]; dsimp only [sAt, sNextCore]
            rw [hCRingEq i, hCRingEq fm, hCRingEq (sk.i2f.getD ((u + 1) % sk.Kp) 0), hFmN]
          simp only [cR, hRF, ↓reduceIte]
          simpa only [← Function.iterate_succ_apply', Nat.add_assoc] using hNextOfDir _ _ _ _ hD' hVg2
        · have hRFF : earFu.contains i = false := Bool.eq_false_of_not_eq_true hRF
          have hEqN : (i + 1) % sk.K = sk.i2f.getD uNext 0 := by
            by_contra hne
            have hTipN : (sk.ears.toList.map (·.2)).contains ((i + 1) % sk.K) = true := by
              by_contra hnt; push Not at hnt
              have hntF := Bool.eq_false_of_not_eq_true hnt
              obtain ⟨u2, hu2, hu2E⟩ := P3.hI2fSurj ((i + 1) % sk.K) (Nat.mod_lt _ hKPos) hntF
              by_cases hw : u + 1 < sk.Kp
              · rw [show uNext = u + 1 from Nat.mod_eq_of_lt hw] at hne
                have hgt : i < sk.i2f.getD (u + 1) 0 := by rw [← huE]; exact P3.hI2fMono u (u + 1) (by omega) hw
                have hci : i + 1 < sk.K := by have := P3.hI2fLt (u + 1) hw; omega
                rw [Nat.mod_eq_of_lt hci] at hu2E hne
                by_cases hle : u + 1 ≤ u2
                · rcases Nat.eq_or_lt_of_le hle with rfl | h'
                  · exact hne hu2E.symm
                  · have := P3.hI2fMono (u + 1) u2 h' hu2; omega
                · have hLeU : sk.i2f.getD u2 0 ≤ i := by
                    rw [← huE]; exact if h0 : u2 = u then by rw [h0] else (P3.hI2fMono u2 u (by omega) hu).le
                  omega
              · have huLast : u = sk.Kp - 1 := by omega
                rw [show uNext = 0 by dsimp [uNext]; rw [show u + 1 = sk.Kp by omega, Nat.mod_self]] at hne
                have hci : i + 1 = sk.K := by
                  by_contra hlt; have hLtK : i + 1 < sk.K := by omega
                  rw [Nat.mod_eq_of_lt hLtK] at hu2E
                  have hLeU : sk.i2f.getD u2 0 ≤ i := by
                    rw [← huE]; exact if h0 : u2 = u then by rw [h0] else (P3.hI2fMono u2 u (by omega) hu).le
                  omega
                rw [hci, Nat.mod_self] at hu2E hne
                have h0 : u2 = 0 := by
                  by_contra hn0; have := P3.hI2fMono 0 u2 (by omega) hu2; omega
                exact hne (h0 ▸ hu2E.symm)
            obtain ⟨e, he⟩ := (hEarMem_iff _ (Nat.mod_lt _ hKPos)).mp hTipN
            rcases hEp : sk.ears[e] with ⟨rep, fm⟩; rw [hEp] at he; dsimp only at he
            have hES := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList (by simp)); dsimp only at hES
            have hIR : sk.i2f.getD rep 0 = i := by
              have h1 := hES.2.1; rw [he] at h1
              have hSub1 (a : Nat) (ha : a < sk.K) : ((a + 1) % sk.K + sk.K - 1) % sk.K = a := by
                by_cases h : a + 1 < sk.K
                · rw [Nat.mod_eq_of_lt h, show a + 1 + sk.K - 1 = a + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
                · have ha1 : a + 1 = sk.K := Nat.le_antisymm (Nat.succ_le_of_lt ha) (Nat.le_of_not_lt h)
                  rw [ha1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hKPos Nat.one_pos)]
                  exact (Nat.eq_sub_of_add_eq ha1).symm
              have h2 := congrArg (fun x => (x + sk.K - 1) % sk.K) h1
              rw [hSub1 i hiK, hSub1 _ (P3.hI2fLt rep hES.1)] at h2; exact h2.symm
            have hInF : earFu.contains i = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(rep, fm), hEp ▸ Array.getElem_mem_toList e.isLt, hIR⟩)
            rw [hInF] at hRFF; cases hRFF
          simp only [cR, hRFF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          simpa only [sNextCore, ← hEqN] using hVg2
      have hDssT : dirE (align.dssFace ⟨u, hu⟩) =
          {(sAt i, sNextCore), (sNextCore, z (sk.dssDeep.getD u 0)), (z (sk.dssDeep.getD u 0), sAt i)} := by
        have h := align.hDSS_dir ⟨u, hu⟩; dsimp only at h
        rw [hCRingEq, hCRingEq, huE] at h; exact h
      have hDssP : dirE (align.dssFace ⟨uPrev, Nat.mod_lt _ hKpPos⟩) =
          {(sAt i, z (sk.dssDeep.getD uPrev 0)), (z (sk.dssDeep.getD uPrev 0), sPrevCore), (sPrevCore, sAt i)} := by
        have h := align.hDSS_dir ⟨uPrev, Nat.mod_lt _ hKpPos⟩; dsimp only at h
        rw [hCRingEq, hCRingEq, prev_next_mod hKpPos hu, huE] at h
        rw [h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)],
               by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]⟩
      have hVg3 : (v ((finRotate deg)^[g + 2 + cR + 1] j0)).val = z (sk.dssDeep.getD u 0) := by
        simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hDssT hNextStep
      have hWalkSdd : ∀ m ≤ r, ∃ dm : Nat,
          (v ((finRotate deg)^[g + 2 + cR + 1 + m] j0)).val = z dm ∧
          (if m = 0 then dm = sk.dssDeep.getD u 0
           else dm = ((sk.sddEdgeNbrs.getD i #[]).getD (r - m) default).2.1) := by
        intro m hm; induction m with
        | zero => exact ⟨sk.dssDeep.getD u 0, hVg3, rfl⟩
        | succ k ih =>
          obtain ⟨dk, hVk, hDk⟩ := ih (by omega)
          have hSdd := align.hSDD_dir ⟨i, hiK⟩ ⟨r - (k + 1), by dsimp only [r]; omega⟩; dsimp only at hSdd
          rw [hCRingEq] at hSdd
          have hItem := P3.hSddItem u hu (r - (k + 1)) (by rw [huE]; dsimp only [r]; omega); rw [huE] at hItem
          have hDuEq : ((sk.sddEdgeNbrs.getD i #[]).getD (r - (k + 1)) default).1 = dk := by
            cases k with
            | zero =>
              have hEnds := P3.hSddEnds u hu (by rw [huE]; exact (arr_ne_emp _).mpr (by omega))
              rw [huE] at hEnds; simp only [↓reduceIte] at hDk
              rw [show r - (0 + 1) = (sk.sddEdgeNbrs.getD i #[]).size - 1 by rfl, hDk]; exact hEnds.2
            | succ k' =>
              have hPrev := hItem.2.2.2.2.1 (by omega)
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hDk
              rw [show r - (k' + 1 + 1) + 1 = r - (k' + 1) by omega] at hPrev; exact hPrev.trans hDk.symm
          let eK := (if h : r - (k + 1) < (if h : i < sk.sddEdgeNbrs.size then sk.sddEdgeNbrs[i] else #[]).size then (if h : i < sk.sddEdgeNbrs.size then sk.sddEdgeNbrs[i] else #[])[r - (k + 1)] else default)
          have hDuEq' : eK.1 = dk := hDuEq
          have h1 := hNextOfDir ((finRotate deg)^[g + 2 + cR + 1 + k] j0) (align.sddFace ⟨i, hiK⟩ ⟨r - (k + 1), by dsimp only [r]; omega⟩) (z dk) (z eK.2.1) (by rw [← hDuEq']; exact hSdd) hVk
          exact ⟨eK.2.1, by rwa [← Function.iterate_succ_apply' (finRotate deg) (g + 2 + cR + 1 + k) j0] at h1, by simp [eK, Array.getD]⟩
      obtain ⟨dLast, hVLast, hDLast⟩ := hWalkSdd r le_rfl
      have hdLastEq : dLast = sk.dssDeep.getD uPrev 0 := by
        by_cases hr0 : r = 0
        · rw [hr0] at hDLast; simp only [↓reduceIte] at hDLast
          have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).isEmpty = true := by
            rw [huE]; exact Array.isEmpty_iff_size_eq_zero.mpr hr0
          exact hDLast.trans (P3.hSddEmpty u hu hEmp).symm
        · simp only [hr0, ↓reduceIte, Nat.sub_self] at hDLast
          have hEnds := P3.hSddEnds u hu (by rw [huE]; exact (arr_ne_emp _).mpr (by omega))
          rw [huE] at hEnds; exact hDLast.trans hEnds.1
      have hToPrevCore : (v ((finRotate deg)^[g + 2 + cR + 1 + r + 1] j0)).val = sPrevCore := by
        have h1 := hNextOfDir ((finRotate deg)^[g + 2 + cR + 1 + r] j0) (align.dssFace ⟨uPrev, Nat.mod_lt _ hKpPos⟩)
          (z (sk.dssDeep.getD uPrev 0)) sPrevCore hDssP (hdLastEq ▸ hVLast)
        rw [show (finRotate deg)^[g + 2 + cR + 1 + r + 1] j0 = (finRotate deg) ((finRotate deg)^[g + 2 + cR + 1 + r] j0) from
          Function.iterate_succ_apply' _ _ _]
        exact h1
      have hEnd : (v ((finRotate deg)^[g + 2 + cR + 1 + r + 1 + cL] j0)).val = sAt ((i + sk.K - 1) % sk.K) := by
        by_cases hLF : earFv.contains i = true
        · obtain ⟨p, hp, hpf⟩ := List.mem_map.mp (List.contains_iff_mem.mp hLF)
          obtain ⟨e, he, hE⟩ := List.getElem_of_mem hp
          rcases hEp : sk.ears[e] with ⟨rep, fm⟩
          have hEp' : sk.ears.toList[e] = (rep, fm) := by simpa using hEp
          rw [← hE, hEp'] at hpf; dsimp only at hpf
          have hES := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList (by simpa using he)); dsimp only at hES
          have hSub1 (n a : Nat) (hn : 0 < n) (ha : a < n) : ((a + 1) % n + n - 1) % n = a := by
            by_cases h : a + 1 < n
            · rw [Nat.mod_eq_of_lt h, show a + 1 + n - 1 = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            · have ha1 : a + 1 = n := by omega
              rw [ha1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]; omega
          have hRepP : rep = uPrev := by
            have hInj : ∀ a b, a < sk.Kp → b < sk.Kp → sk.i2f.getD a 0 = sk.i2f.getD b 0 → a = b := fun a b ha hb e' => by
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> [exact Nat.ne_of_lt (P3.hI2fMono _ _ h hb) e'; exact Nat.ne_of_gt (P3.hI2fMono _ _ h ha) e']
            have h1 := hInj ((rep + 1) % sk.Kp) u (Nat.mod_lt _ hKpPos) hu (hpf.trans huE.symm)
            have h2 := congrArg (fun x => (x + sk.Kp - 1) % sk.Kp) h1
            rwa [hSub1 sk.Kp rep hKpPos hES.1] at h2
          have hFmP : fm = (i + sk.K - 1) % sk.K := by
            have h1 := hES.2.2; rw [hpf] at h1
            have h2 := congrArg (fun x => (x + sk.K - 1) % sk.K) h1
            have hL : fm < sk.K := hES.2.1 ▸ Nat.mod_lt (sk.i2f.getD rep 0 + 1) hKPos
            rw [hSub1 sk.K fm hKPos hL] at h2; exact h2.symm
          have hD := align.hEar_dir ⟨e, by simpa using he⟩
          have hEp0 : sk.ears[(⟨e, by simpa using he⟩ : Fin sk.ears.size)] = (rep, fm) := hEp
          dsimp only at hD; simp only [hEp0, hRepP, hFmP] at hD
          have hD' : dirE (align.earFace ⟨e, by simpa using he⟩) = {(sAt i, sPrevCore), (sPrevCore, sAt ((i + sk.K - 1) % sk.K)), (sAt ((i + sk.K - 1) % sk.K), sAt i)} := by
            rw [hD]; dsimp only [sAt, sPrevCore]
            rw [hCRingEq (sk.i2f.getD uPrev 0), hCRingEq ((i + sk.K - 1) % sk.K), hCRingEq (sk.i2f.getD ((uPrev + 1) % sk.Kp) 0), prev_next_mod hKpPos hu, huE]
            simp only [Nat.mod_mod]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp [sAt])
          simp only [cL, hLF, ↓reduceIte]
          have h1 := hNextOfDir ((finRotate deg)^[g + 2 + cR + 1 + r + 1] j0) (align.earFace ⟨e, by simpa using he⟩) sPrevCore (sAt ((i + sk.K - 1) % sk.K)) hD' hToPrevCore
          rwa [← Function.iterate_succ_apply' (finRotate deg) (g + 2 + cR + 1 + r + 1) j0] at h1
        · have hLFF : earFv.contains i = false := Bool.eq_false_of_not_eq_true hLF
          have hEqP : (i + sk.K - 1) % sk.K = sk.i2f.getD uPrev 0 := by
            by_contra hne
            have hTipP : (sk.ears.toList.map (·.2)).contains ((i + sk.K - 1) % sk.K) = true := by
              by_contra hnt; push Not at hnt
              obtain ⟨u2, hu2, hu2E⟩ := P3.hI2fSurj ((i + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos) (Bool.eq_false_of_not_eq_true hnt)
              by_cases hu0 : u = 0
              · subst hu0; rw [show uPrev = sk.Kp - 1 by dsimp [uPrev]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : sk.Kp - 1 < sk.Kp)]] at hne
                have hi0 : i = 0 := by
                  by_contra hn0
                  rw [show (i + sk.K - 1) % sk.K = i - 1 by rw [show i + sk.K - 1 = (i - 1) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hu2E
                  have hGe0 : sk.i2f.getD 0 0 ≤ sk.i2f.getD u2 0 :=
                    if h0' : u2 = 0 then by rw [h0'] else (P3.hI2fMono 0 u2 (by omega) hu2).le
                  rw [huE] at hGe0; omega
                rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)] at hu2E hne
                have hLast : u2 = sk.Kp - 1 := by
                  by_contra hnL
                  have hKpM : sk.Kp - 1 < sk.Kp := Nat.sub_lt hKpPos Nat.one_pos
                  have h1 := P3.hI2fMono u2 (sk.Kp - 1) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hu2) hnL) hKpM
                  have h2 := P3.hI2fLt (sk.Kp - 1) hKpM
                  rw [hu2E] at h1
                  exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_sub_one_of_lt h2)) (Nat.lt_irrefl _)
                exact hne (hLast ▸ hu2E.symm)
              · have hUpE : uPrev = u - 1 := by
                  dsimp [uPrev]
                  rw [show u + sk.Kp - 1 = (u - 1) + sk.Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hUpE] at hne
                have hlt : sk.i2f.getD (u - 1) 0 < i := by rw [← huE]; exact P3.hI2fMono (u - 1) u (by omega) hu
                have hiPos : 0 < i := by omega
                rw [show (i + sk.K - 1) % sk.K = i - 1 by rw [show i + sk.K - 1 = (i - 1) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hu2E hne
                by_cases hle : u2 ≤ u - 1
                · rcases Nat.eq_or_lt_of_le hle with rfl | h'
                  · exact hne hu2E.symm
                  · have := P3.hI2fMono u2 (u - 1) h' (by omega); omega
                · have hGeU : sk.i2f.getD u 0 ≤ sk.i2f.getD u2 0 :=
                    if hU : u2 = u then by rw [hU] else (P3.hI2fMono u u2 (by omega) hu2).le
                  rw [huE] at hGeU; omega
            obtain ⟨e, he⟩ := (hEarMem_iff _ (Nat.mod_lt _ hKPos)).mp hTipP
            rcases hEp : sk.ears[e] with ⟨rep, fm⟩; rw [hEp] at he; dsimp only at he
            have hES := P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList (by simp)); dsimp only at hES
            have hIF : sk.i2f.getD ((rep + 1) % sk.Kp) 0 = i := by
              rw [hES.2.2, he]; exact prev_next_mod hKPos hiK
            have hInF : earFv.contains i = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(rep, fm), hEp ▸ Array.getElem_mem_toList e.isLt, hIF⟩)
            rw [hInF] at hLFF; cases hLFF
          simp only [cL, hLFF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          simpa only [sPrevCore, ← hEqP] using hToPrevCore
      have hLVal : g + 2 + cR + 1 + r + 1 + cL = g + r + cR + cL + 4 := by omega
      rw [hLVal] at hEnd
      have hNot : ∀ m, 1 ≤ m → m < g + r + cR + cL + 4 →
          (v ((finRotate deg)^[m] j0)).val ≠ sAt ((i + sk.K - 1) % sk.K) := fun m hm1 hm2 heq => by
        have hPSh : sAt ((i + sk.K - 1) % sk.K) ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
        by_cases hb : m ≤ g + 1
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (heq ▸ hBndM m hm1 hb) hPSh
        · by_cases hR : m = g + 2
          · rw [hR, hVg2] at heq
            have := hSAtInj ((i + 1) % sk.K) ((i + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) heq
            have h2 : 2 % sk.K = 0 := by
              have hEq := congrArg (fun x => (x + sk.K - (i + sk.K - 1) % sk.K) % sk.K) this
              have hL : ((i + 1) % sk.K + sk.K - (i + sk.K - 1) % sk.K) % sk.K = 2 := by
                have := add_mod_sub_cancel hKPos (by omega : 2 < sk.K) (s := i + sk.K - 1)
                rwa [show i + sk.K - 1 + 2 = (i + 1) + sk.K by omega, Nat.add_mod_right] at this
              have hR0 : ((i + sk.K - 1) % sk.K + sk.K - (i + sk.K - 1) % sk.K) % sk.K = 0 := by
                rw [show (i + sk.K - 1) % sk.K + sk.K - (i + sk.K - 1) % sk.K = sk.K by have := Nat.mod_lt (i + sk.K - 1) hKPos; omega, Nat.mod_self]
              rw [hL, hR0] at hEq; rwa [Nat.mod_eq_of_lt (by omega : 2 < sk.K)]
            rw [Nat.mod_eq_of_lt (by omega : 2 < sk.K)] at h2; omega
          · by_cases hCR : m = g + 2 + cR
            · rw [hCR, hNextStep] at heq
              have := hSAtInj (sk.i2f.getD uNext 0) ((i + sk.K - 1) % sk.K) (P3.hI2fLt uNext (Nat.mod_lt _ hKpPos)) (Nat.mod_lt _ hKPos) heq
              have hNotEar : (sk.ears.toList.map (·.2)).contains (sk.i2f.getD uNext 0) = false :=
                Bool.eq_false_iff.mpr fun hm => by
                  obtain ⟨p, hp, hfm⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
                  exact P3.hEarNotI2f uNext (Nat.mod_lt _ hKpPos) p hp hfm.symm
              have hcR1 : cR = 1 := by
                have hcRle : cR ≤ 1 := by dsimp [cR]; split_ifs <;> omega
                have hgt : g + 2 < m := by omega
                omega
              have hRF : earFu.contains i = true := by
                by_contra h; dsimp [cR] at hcR1; rw [ite_eq_right (fun ht => h ht)] at hcR1; omega
              obtain ⟨p, hp, hpf⟩ := List.mem_map.mp (List.contains_iff_mem.mp hRF)
              have hES := P3.hEars p hp
              have hrepU : p.1 = u := by
                by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
                  [exact Nat.ne_of_lt (P3.hI2fMono _ _ h hu) (hpf.trans huE.symm); exact Nat.ne_of_gt (P3.hI2fMono _ _ h hES.1) (hpf.trans huE.symm)]
              have h2Eq : sk.i2f.getD uNext 0 = (i + 2) % sk.K := by
                dsimp [uNext]; rw [← hrepU, hES.2.2, hES.2.1, hrepU, huE, Nat.mod_add_mod, Nat.add_assoc]
              rw [h2Eq] at this
              have h3 : 3 = 0 := by
                have hEq := congrArg (fun x => (x + sk.K - (i + sk.K - 1) % sk.K) % sk.K) this
                have hL : ((i + 2) % sk.K + sk.K - (i + sk.K - 1) % sk.K) % sk.K = 3 := by
                  have := add_mod_sub_cancel hKPos (by omega : 3 < sk.K) (s := i + sk.K - 1)
                  rwa [show i + sk.K - 1 + 3 = (i + 2) + sk.K by omega, Nat.add_mod_right] at this
                have hR0 : ((i + sk.K - 1) % sk.K + sk.K - (i + sk.K - 1) % sk.K) % sk.K = 0 := by
                  rw [show (i + sk.K - 1) % sk.K + sk.K - (i + sk.K - 1) % sk.K = sk.K by have := Nat.mod_lt (i + sk.K - 1) hKPos; omega, Nat.mod_self]
                rw [hL, hR0] at hEq; exact hEq
              omega
            · by_cases hZ : m ≤ g + 2 + cR + 1 + r
              · have hcRle : cR ≤ 1 := by dsimp [cR]; split_ifs <;> omega
                have hMge : g + 2 + cR + 1 ≤ m := by omega
                obtain ⟨dm, hDm, _⟩ := hWalkSdd (m - (g + 2 + cR + 1)) (by omega)
                rw [show g + 2 + cR + 1 + (m - (g + 2 + cR + 1)) = m by omega] at hDm; rw [hDm] at heq
                exact Finset.disjoint_left.mp (disjoint_shell_deep D) hPSh (heq ▸ (align.deepBij _).property)
              · have hcLle : cL ≤ 1 := by dsimp [cL]; split_ifs <;> omega
                have hCP : m = g + 2 + cR + 1 + r + 1 := by omega
                rw [hCP, hToPrevCore] at heq
                have hPrevEq := hSAtInj (sk.i2f.getD uPrev 0) ((i + sk.K - 1) % sk.K) (P3.hI2fLt uPrev (Nat.mod_lt _ hKpPos)) (Nat.mod_lt _ hKPos) heq
                have hcL1 : cL = 1 := by omega
                have hLF : earFv.contains i = true := by
                  by_contra h; dsimp [cL] at hcL1; rw [ite_eq_right (fun ht => h ht)] at hcL1; omega
                obtain ⟨⟨pr, pf⟩, hp, hpf⟩ := List.mem_map.mp (List.contains_iff_mem.mp hLF)
                have hES := P3.hEars (pr, pf) hp; dsimp only at hES hpf
                have hSub1 (n a : Nat) (hn : 0 < n) (ha : a < n) : ((a + 1) % n + n - 1) % n = a := by
                  by_cases h : a + 1 < n
                  · rw [Nat.mod_eq_of_lt h, show a + 1 + n - 1 = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
                  · have ha1 : a + 1 = n := Nat.le_antisymm (Nat.succ_le_of_lt ha) (Nat.le_of_not_lt h)
                    rw [ha1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
                    exact (Nat.eq_sub_of_add_eq ha1).symm
                have hFmP : pf = (i + sk.K - 1) % sk.K := by
                  have h1 := hES.2.2; rw [hpf] at h1
                  have h2 := congrArg (fun x => (x + sk.K - 1) % sk.K) h1
                  have hL : pf < sk.K := hES.2.1 ▸ Nat.mod_lt (sk.i2f.getD pr 0 + 1) hKPos
                  rw [hSub1 sk.K pf hKPos hL] at h2; exact h2.symm
                exact P3.hEarNotI2f uPrev (Nat.mod_lt _ hKpPos) (pr, pf) hp (hPrevEq.trans hFmP.symm)
      have hDegEq := hModEqOfClose hdeg4 (Or.inl (by omega)) hv_inj hStart hEnd hNot
      omega
  refine ⟨hHShellEq, fun fm hfm => ?_⟩
  have hM : (sk.ears.toList.map (·.2)).contains (fm % sk.K) = true := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show fm ∈ sk.ears.toList.map (·.2) by
      unfold mkSkelMeta301 at hfm; simpa using hfm)
    have hL : p.2 < sk.K := (P3.hEars p hp).2.1 ▸ Nat.mod_lt _ hKPos
    rw [Nat.mod_eq_of_lt hL]; exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨e, he⟩ := (hEarMem_iff (fm % sk.K) (Nat.mod_lt _ hKPos)).mp hM
  simpa only [sAt, Nat.mod_mod] using (hTipCalc (fm % sk.K) (Nat.mod_lt _ hKPos) e he).2

set_option maxHeartbeats 1600000 in
/-- **Unified `c1 ∈ {1, 2}, c2 = 0` `D3CleanCoreAlign` Producer**
(handles clean `md[20, 21, 67, 68]` AND excised `md[79]` in ONE stroke!). -/
theorem d3_c1_pos_cleanCoreAlign_of_cover {sis : List Nat} {f c1 K : Nat} {excl : List (List Nat)}
    (hc1_12 : c1 = 1 ∨ c1 = 2)
    (hCat : (checkCyclicDPCoversCoreEarSigs sis f c1 (K - c1) (enumD3F0CoreTups (K - c1) excl) = true ∧ f = 0) ∨
            (checkCyclicDPCoversCoreEarSigs sis f c1 (K - c1) (enumD3F1CoreTups (K - c1) excl) = true ∧ f = 1))
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = c1) (hc2 : doublePocketCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    (hK : shellCount D = K) (hF : (dddFaces D).card = f)
    (hInExcl : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hK' : shellCount D' = K := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hK else by dsimp only [D']; rw [ite_eq_right h]; exact hK
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
        (skShift : Nat),
        si ∈ sis ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : K = sk.K) (hWF : checkSkel301D3WF sk cert.modeId = true),
          Nonempty (D3CleanCoreAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF) ∧
          (∀ fm ∈ (mkSkelMeta301 sk cert.modeId).earFm,
            canonicalDihedralRing D' hT' ha0' (hK'.trans hKK) skShift false
              ⟨fm % sk.K, Nat.mod_lt _ ((hK'.trans hKK) ▸ shellCount_pos_of_residual D' hT')⟩ ∈ singlePocketSites D') ∧
          (∀ i < sk.K, i ∉ (mkSkelMeta301 sk cert.modeId).earFm →
            canonicalDihedralRing D' hT' ha0' (hK'.trans hKK) skShift false
              ⟨i % sk.K, Nat.mod_lt _ ((hK'.trans hKK) ▸ shellCount_pos_of_residual D' hT')⟩ ∉ singlePocketSites D') := by
  let Kp := K - c1
  classical
  let B0 := extractD3BaseCycle D hT hm30 hd3
  have hG0 := pureShell_ear_geometry D hT ha0 hm30 hd3 hc1_12 hc1 hc2 hBnd hK B0
  have hB0L : B0.C.length = Kp := hG0.1
  have hK5 : 5 ≤ K := hG0.2.1
  have hKPos : 0 < K := by omega
  have hKp4 : 4 ≤ Kp := by have := B0.hGe4; omega
  have hKpPos : 0 < Kp := by omega
  obtain ⟨B, hBL, _, zBij, sig, hSigLen, _, hMatch, hCase⟩ :=
    d3_base_extract_coreSig D hT hm30 hd3 B0 hB0L hInExcl
  have hSigIn : sig ∈ (if f = 0 then enumD3F0CoreTups Kp excl else enumD3F1CoreTups Kp excl) := by
    rcases hCat with ⟨_, hf0⟩ | ⟨_, hf1⟩
    · rw [ite_eq_left hf0]; exact (hCase.resolve_right fun h => by omega).2
    · rw [ite_eq_right (by omega)]; exact (hCase.resolve_left fun h => by omega).2.1
  -- Extract exact `corePos: Fin Kp → Nat` and `ears: List Nat` along `shellRing P` starting at `B.C.vertex 0`.
  have extractEarsOn (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
      (hm300 : D0.m = 30)
      (hd30 : deepCount D0 = 3) (hc10 : singlePocketCount D0 = c1) (hc20 : doublePocketCount D0 = 0)
      (hBnd0 : oooBoundaryEdges D0 = ∅ ∨ (singleEarCount D0 = 1 ∧ quadCapCount D0 = 0))
      (hK0 : shellCount D0 = K) (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = Kp) :
      ∃ (s0 : Nat) (corePos : Fin Kp → Nat) (ears : List Nat),
        s0 < K ∧ corePos ⟨0, hKpPos⟩ = 0 ∧
        (∃ hCp : ∀ u : Fin Kp, corePos u < K,
        (∀ u v : Fin Kp, u.val < v.val → corePos u < corePos v) ∧
        (∀ u : Fin Kp,
          canonicalDihedralRing D0 hT0 ha00 hK0 s0 false ⟨corePos u, hCp u⟩ =
            B1.C.vertex (u.cast hB1L.symm)) ∧
        ears.length = c1 ∧ ears.Nodup ∧ ears.Pairwise (· < ·) ∧ (∀ r ∈ ears, r < Kp) ∧
        (∀ u : Fin Kp,
          let nextC := if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K
          (u.val ∈ ears →
            nextC = corePos u + 2 ∧
            canonicalDihedralRing D0 hT0 ha00 hK0 s0 false ⟨(corePos u + 1) % K, Nat.mod_lt _ hKPos⟩ ∈ pureShellSites D0 ∧
            ∃ fEar : D0.Face, dirE fEar =
              {(B1.C.vertex (u.cast hB1L.symm),
                canonicalDihedralRing D0 hT0 ha00 hK0 s0 false ⟨(corePos u + 1) % K, Nat.mod_lt _ hKPos⟩),
               (canonicalDihedralRing D0 hT0 ha00 hK0 s0 false ⟨(corePos u + 1) % K, Nat.mod_lt _ hKPos⟩,
                B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm))),
               (B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)),
                B1.C.vertex (u.cast hB1L.symm))}) ∧
          (u.val ∉ ears → nextC = corePos u + 1))) := by
    classical
    let P0 := cPatch D0 hT0 ha00
    have hSz0 : P0.size = K := (centralPatch_size_eq_shellCount P0).trans hK0
    have hG := pureShell_ear_geometry D0 hT0 ha00 hm300 hd30 hc1_12 hc10 hc20 hBnd0 hK0 B1
    have hS0Ex : B1.C.vertex ⟨0, B1.C.length_pos⟩ ∈ Finset.univ.image (shellRing P0) := by
      rw [shellRing_surj P0]; exact B1.hS ⟨0, B1.C.length_pos⟩
    obtain ⟨s0Fin, _, hs0⟩ := Finset.mem_image.mp hS0Ex
    let s0 := s0Fin.val
    have hS0Lt : s0 < K := hK0 ▸ s0Fin.isLt
    let rAt (j : Nat) := canonicalDihedralRing D0 hT0 ha00 hK0 s0 false ⟨j % K, Nat.mod_lt _ hKPos⟩
    have hRAtEq (j : Nat) : rAt j = shellRing P0 ((⟨(s0 + j) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) := by
      dsimp only [rAt]; rw [cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0 (j % K) (Nat.mod_lt _ hKPos)]
      congr 1; exact Fin.ext (by simp [Nat.add_mod])
    have hR0 : rAt 0 = B1.C.vertex ⟨0, B1.C.length_pos⟩ := by
      rw [hRAtEq 0]; have hCast : ((⟨(s0 + 0) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = s0Fin :=
        Fin.ext (by simp [s0, Nat.mod_eq_of_lt hS0Lt])
      rw [hCast]; exact hs0
    have hR0DS : rAt 0 ∈ deepShellSites D0 := by
      rw [hR0, ← B1.hImgDS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    -- Build the strictly increasing sequence of `deepShellSites` indices in `[0..K)`
    let dsList : List Nat := (List.range K).filter fun j => decide (rAt j ∈ deepShellSites D0)
    have hDsMem (j : Nat) : j ∈ dsList ↔ j < K ∧ rAt j ∈ deepShellSites D0 := by
      simp [dsList]
    have hDsND : dsList.Nodup := List.Nodup.filter _ List.nodup_range
    have hDsSorted : dsList.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hDsLen : dsList.length = Kp := by
      have hC := congrArg Finset.card B1.hImgDS
      rw [Finset.card_image_of_injective _ B1.C.vertex_injective, Finset.card_univ, Fintype.card_fin, hB1L] at hC
      have hCard : dsList.toFinset.card = Kp := by
        rw [hC]; exact Finset.card_bij (fun j _ => rAt j)
          (fun j hj => ((hDsMem j).mp (List.mem_toFinset.mp hj)).2)
          (fun a ha b hb he => by
            have h1 := ((hDsMem a).mp (List.mem_toFinset.mp ha)).1
            have h2 := ((hDsMem b).mp (List.mem_toFinset.mp hb)).1
            rw [hRAtEq a, hRAtEq b] at he
            have hv := congrArg Fin.val (shellRing_inj P0 he); dsimp at hv
            have hE := congrArg (fun x => (x + K - s0 % K) % K) hv
            simp only [add_mod_sub_cancel hKPos h1, add_mod_sub_cancel hKPos h2] at hE
            exact hE)
          (fun s hs => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (by rw [shellRing_surj P0]; exact (Finset.mem_filter.mp hs).1)
            let j := (t.val + K - s0) % K
            have hjLt : j < K := Nat.mod_lt _ hKPos
            have hjR : rAt j = s := by
              rw [hRAtEq j]; have hM := mod_add_sub_eq hKPos (by rw [← hK0]; exact t.isLt) (s := s0)
              rw [Nat.mod_eq_of_lt hS0Lt] at hM
              exact (congrArg (shellRing P0) (Fin.ext (by dsimp [Fin.val_cast, j]; exact hM))).trans ht
            exact ⟨j, List.mem_toFinset.mpr ((hDsMem j).mpr ⟨hjLt, by rw [hjR]; exact hs⟩), hjR⟩)
      rwa [List.toFinset_card_of_nodup hDsND] at hCard
    let corePos (u : Fin Kp) : Nat := dsList[u.val]'(hDsLen.symm ▸ u.isLt)
    have hCp0 : corePos ⟨0, hKpPos⟩ = 0 := by
      have hm : 0 ∈ dsList := (hDsMem 0).mpr ⟨hKPos, hR0DS⟩
      obtain ⟨idx, hidx, hE⟩ := List.getElem_of_mem hm
      have h0 : idx = 0 := by
        by_contra hne; have := List.pairwise_iff_getElem.mp hDsSorted 0 idx (by omega) hidx (by omega); omega
      subst h0; exact hE
    have hCpLt (u : Fin Kp) : corePos u < K := ((hDsMem _).mp (List.getElem_mem _)).1
    have hCpMono (u v : Fin Kp) (huv : u.val < v.val) : corePos u < corePos v :=
      List.pairwise_iff_getElem.mp hDsSorted u.val v.val (hDsLen.symm ▸ u.isLt) (hDsLen.symm ▸ v.isLt) huv
    have hCpDS (u : Fin Kp) : rAt (corePos u) ∈ deepShellSites D0 := ((hDsMem _).mp (List.getElem_mem _)).2
    have hNotPure_gap (u : Fin Kp) :
        let nextC := if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K
        (∀ j, corePos u < j → j < nextC → rAt j ∈ pureShellSites D0) ∧
        (nextC = corePos u + 1 ∨ nextC = corePos u + 2) := by
      intro nextC
      have hPureGap (j : Nat) (hj1 : corePos u < j) (hj2 : j < nextC) : rAt j ∈ pureShellSites D0 := by
        have hjK : j < K := by dsimp [nextC] at hj2; split_ifs at hj2 <;> [exact hj2.trans (hCpLt _); exact hj2]
        by_contra hnp
        have hDS : rAt j ∈ deepShellSites D0 := by
          by_contra hnd; exact hnp (Finset.mem_filter.mpr ⟨by rw [hRAtEq j]; exact shellRing_shell P0 _,
            fun v hv ha => hnd (Finset.mem_filter.mpr ⟨by rw [hRAtEq j]; exact shellRing_shell P0 _, v, hv, ha⟩)⟩)
        obtain ⟨idx, hidx, hE⟩ := List.getElem_of_mem ((hDsMem j).mpr ⟨hjK, hDS⟩)
        have hGt : u.val < idx := by
          by_contra hle; push Not at hle
          rcases Nat.eq_or_lt_of_le hle with hEqU | h'
          · subst hEqU; change dsList[u.val]'_ = j at hE; change dsList[u.val]'_ < j at hj1; rw [hE] at hj1; exact Nat.lt_irrefl _ hj1
          · exact absurd (List.pairwise_iff_getElem.mp hDsSorted idx u.val hidx (hDsLen.symm ▸ u.isLt) h') (by rw [hE]; exact Nat.not_lt_of_le hj1.le)
        by_cases h1 : u.val + 1 < Kp
        · simp only [nextC, h1, ↓reduceDIte] at hj2
          have hLe : u.val + 1 ≤ idx := by omega
          rcases Nat.eq_or_lt_of_le hLe with hEq1 | h'
          · subst hEq1; change dsList[u.val + 1]'_ = j at hE; change j < dsList[u.val + 1]'_ at hj2; rw [hE] at hj2; exact Nat.lt_irrefl _ hj2
          · exact absurd (List.pairwise_iff_getElem.mp hDsSorted (u.val + 1) idx (by omega) hidx h') (by rw [hE]; exact Nat.not_lt_of_le hj2.le)
        · omega
      have hGapLe2 : nextC ≤ corePos u + 2 := by
        by_contra hgt; push Not at hgt
        have h1 := hPureGap (corePos u + 1) (by omega) (by omega)
        have h2 := hPureGap (corePos u + 2) (by omega) (by omega)
        have hE1 := hG.2.2.2.2.2.1 (s0 + corePos u + 1) (by
          have : shellRing P0 ((⟨(s0 + corePos u + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = rAt (corePos u + 1) := by
            rw [hRAtEq]; exact congrArg (shellRing P0) (Fin.ext (by dsimp [Fin.val_cast]; rw [Nat.add_assoc]))
          dsimp only; rw [this]; exact h1)
        have hN : shellRing P0 ((⟨(s0 + corePos u + 1 + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = rAt (corePos u + 2) := by
          rw [hRAtEq]; exact congrArg (shellRing P0) (Fin.ext (by dsimp [Fin.val_cast]; rw [show s0 + corePos u + 1 + 1 = s0 + (corePos u + 2) by omega]))
        have h2D : rAt (corePos u + 2) ∈ deepShellSites D0 := by rw [← hN]; exact hE1.2.1
        let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp h2D
        exact (Finset.mem_filter.mp h2).2 z hz ha
      have hGapGe1 : corePos u + 1 ≤ nextC := by
        dsimp [nextC]; split_ifs with h
        · exact hCpMono u ⟨u.val + 1, h⟩ (Nat.lt_succ_self _)
        · exact hCpLt u
      exact ⟨hPureGap, by omega⟩
    have hNextB (u : Fin Kp) :
        let nextC := if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K
        (rAt (corePos u) = B1.C.vertex (u.cast hB1L.symm) →
         rAt (nextC % K) = B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm))) := by
      intro nextC hCur
      rcases (hNotPure_gap u).2 with h1 | h2
      · have hStep := (hG.2.2.2.2.2.2 (s0 + corePos u)
          (by simpa [hRAtEq] using hCpDS u)
          (by have hDS : rAt (corePos u + 1) ∈ deepShellSites D0 := by
                by_cases hu1 : u.val + 1 < Kp
                · have hN1 : corePos ⟨u.val + 1, hu1⟩ = corePos u + 1 := by simp only [hu1, ↓reduceDIte] at h1; exact h1
                  rw [← hN1]; exact hCpDS ⟨u.val + 1, hu1⟩
                · have hN1 : K = corePos u + 1 := by simp only [hu1, ↓reduceDIte] at h1; exact h1
                  have : rAt (corePos u + 1) = rAt 0 := by rw [← hN1]; dsimp [rAt]; congr 1; exact Fin.ext (Nat.mod_self K)
                  rw [this]; exact hR0DS
              simpa [hRAtEq, Nat.add_assoc] using hDS)).2 (u.cast hB1L.symm) (by simpa [hRAtEq] using hCur.symm)
        have hLHS : rAt (nextC % K) = rAt (corePos u + 1) := by
          change rAt ((if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K) % K) = _
          rw [h1]; dsimp [rAt]; congr 1; exact Fin.ext (Nat.mod_mod _ _)
        exact hLHS.trans (by rw [hRAtEq]; simpa [Nat.add_assoc] using hStep.symm)
      · have hPure : rAt (corePos u + 1) ∈ pureShellSites D0 := (hNotPure_gap u).1 (corePos u + 1) (by omega) (by omega)
        have hEP := hG.2.2.2.2.2.1 (s0 + corePos u + 1) (by simpa [hRAtEq, Nat.add_assoc] using hPure)
        have hPrevEq : shellRing P0 ((⟨(s0 + corePos u + 1 + K - 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = rAt (corePos u) := by
          rw [hRAtEq]; congr 1; exact Fin.ext (by change (s0 + corePos u + 1 + K - 1) % K = (s0 + corePos u) % K; rw [show s0 + corePos u + 1 + K - 1 = (s0 + corePos u) + K by omega, Nat.add_mod_right])
        have hStep := hEP.2.2.2.2.2 (u.cast hB1L.symm) (hCur.symm.trans hPrevEq.symm)
        have hLHS : rAt (nextC % K) = rAt (corePos u + 2) := by
          change rAt ((if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K) % K) = _
          rw [h2]; dsimp [rAt]; congr 1; exact Fin.ext (Nat.mod_mod _ _)
        exact hLHS.trans (by rw [hRAtEq]; simpa [Nat.add_assoc] using hStep.symm)
    have hVertAll (u : Fin Kp) : rAt (corePos u) = B1.C.vertex (u.cast hB1L.symm) := by
      rcases u with ⟨u, hu⟩
      induction u with
      | zero => rw [hCp0]; exact hR0
      | succ m ih =>
        have hStep := hNextB ⟨m, by omega⟩ (ih (by omega))
        simp only [hu, ↓reduceDIte, Nat.mod_eq_of_lt (hCpLt ⟨m + 1, hu⟩)] at hStep
        rw [show finRotate B1.C.length ((⟨m, by omega⟩ : Fin Kp).cast hB1L.symm) =
            (⟨m + 1, hu⟩ : Fin Kp).cast hB1L.symm from
          Fin.ext (by rw [finRotate_val]; dsimp; rw [hB1L, Nat.mod_eq_of_lt hu])] at hStep
        exact hStep
    let ears : List Nat := (List.range Kp).filter fun u =>
      if hu : u < Kp then
        let nextC := if h : u + 1 < Kp then corePos ⟨u + 1, h⟩ else K
        decide (nextC = corePos ⟨u, hu⟩ + 2)
      else false
    have hEarsMem (u : Nat) : u ∈ ears ↔ ∃ hu : u < Kp,
        (if h : u + 1 < Kp then corePos ⟨u + 1, h⟩ else K) = corePos ⟨u, hu⟩ + 2 := by
      simp only [ears, List.mem_filter, List.mem_range]
      exact ⟨fun ⟨hu, hd⟩ => ⟨hu, by simp only [hu, ↓reduceDIte, decide_eq_true_eq] at hd; exact hd⟩,
             fun ⟨hu, he⟩ => ⟨hu, by simp only [hu, ↓reduceDIte, he, decide_true]⟩⟩
    have hEarsLen : ears.length = c1 := by
      have hPureC0 : (pureShellSites D0).card = c1 := by rw [← (pureShell_eq_singlePocket_of_c2_zero D0 hT0 hm300 hc20).1]; exact hc10
      rw [← hPureC0, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      refine Finset.card_bij (fun u hu => rAt (corePos ⟨u, ((hEarsMem u).mp (List.mem_toFinset.mp hu)).1⟩ + 1))
        (fun u hu => by
          obtain ⟨huK, h2⟩ := (hEarsMem u).mp (List.mem_toFinset.mp hu)
          exact (hNotPure_gap ⟨u, huK⟩).1 (corePos ⟨u, huK⟩ + 1) (by omega) (by dsimp only at h2 ⊢; omega))
        (fun u1 hu1 u2 hu2 heq => by
          obtain ⟨h1K, _⟩ := (hEarsMem u1).mp (List.mem_toFinset.mp hu1)
          obtain ⟨h2K, _⟩ := (hEarsMem u2).mp (List.mem_toFinset.mp hu2)
          rw [hRAtEq, hRAtEq] at heq
          have hv := congrArg Fin.val (shellRing_inj P0 heq); dsimp at hv
          have h1L : corePos ⟨u1, h1K⟩ + 1 < K := by
            have h2 := ((hEarsMem u1).mp (List.mem_toFinset.mp hu1)).2
            split_ifs at h2 with h
            · have := hCpLt ⟨u1 + 1, h⟩; omega
            · omega
          have h2L : corePos ⟨u2, h2K⟩ + 1 < K := by
            have h2 := ((hEarsMem u2).mp (List.mem_toFinset.mp hu2)).2
            split_ifs at h2 with h
            · have := hCpLt ⟨u2 + 1, h⟩; omega
            · omega
          have hEqC : corePos ⟨u1, h1K⟩ + 1 = corePos ⟨u2, h2K⟩ + 1 := by
            have hE := congrArg (fun x => (x + K - s0 % K) % K) hv
            simp only [add_mod_sub_cancel hKPos h1L, add_mod_sub_cancel hKPos h2L] at hE
            exact hE
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
            [exact Nat.ne_of_lt (hCpMono ⟨u1, h1K⟩ ⟨u2, h2K⟩ h) (by omega); exact Nat.ne_of_gt (hCpMono ⟨u2, h2K⟩ ⟨u1, h1K⟩ h) (by omega)])
        (fun s hs => by
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (by rw [shellRing_surj P0]; exact (Finset.mem_filter.mp hs).1)
          let j := (t.val + K - s0) % K
          have hjK : j < K := Nat.mod_lt _ hKPos
          have hjR : rAt j = s := by
            rw [hRAtEq j]; have hM := mod_add_sub_eq hKPos (by rw [← hK0]; exact t.isLt) (s := s0)
            rw [Nat.mod_eq_of_lt hS0Lt] at hM
            exact (congrArg (shellRing P0) (Fin.ext (by dsimp [Fin.val_cast, j]; exact hM))).trans ht
          have hjNot : j ∉ dsList := fun hm => by
            have hd := ((hDsMem j).mp hm).2
            let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hd
            have hPs : rAt j ∈ pureShellSites D0 := by rw [hjR]; exact hs
            exact (Finset.mem_filter.mp hPs).2 z hz ha
          let pre := (Finset.univ : Finset (Fin Kp)).filter fun u => corePos u < j
          have hPreNE : pre.Nonempty := ⟨⟨0, hKpPos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hCp0]; by_contra h0; have : j = 0 := by omega
            exact hjNot (by rw [show j = 0 by omega]; exact (hDsMem 0).mpr ⟨hKPos, hR0DS⟩)⟩⟩
          let u := pre.max' hPreNE
          have huLt : corePos u < j := (Finset.mem_filter.mp (Finset.max'_mem pre hPreNE)).2
          have hjLtNext : j < (if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K) := by
            split_ifs with h
            · by_contra hge; push Not at hge
              rcases Nat.eq_or_lt_of_le hge with hEq | hLt
              · exact hjNot (hEq ▸ List.getElem_mem _)
              · have := Finset.le_max' pre ⟨u.val + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩)
                have hv := Fin.val_le_of_le this; dsimp at hv; omega
            · exact hjK
          have hGap := (hNotPure_gap u).2
          have h2Eq : (if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K) = corePos u + 2 := by omega
          have hjEq : j = corePos u + 1 := by omega
          exact ⟨u.val, List.mem_toFinset.mpr ((hEarsMem u.val).mpr ⟨u.isLt, h2Eq⟩), by rw [← hjEq, hjR]⟩)
    refine ⟨s0, corePos, ears, hS0Lt, hCp0, hCpLt, hCpMono,
      fun u => by simpa [rAt, Nat.mod_eq_of_lt (hCpLt u)] using hVertAll u,
      hEarsLen, List.Nodup.filter _ List.nodup_range,
      List.Pairwise.filter _ List.pairwise_lt_range,
      fun r hr => ((hEarsMem r).mp hr).1,
      fun u => ⟨fun hIn => by
        have h2 := ((hEarsMem u.val).mp hIn).2
        have hP : rAt (corePos u + 1) ∈ pureShellSites D0 := (hNotPure_gap u).1 (corePos u + 1) (by omega) (by rw [show (if h : u.val + 1 < Kp then corePos ⟨u.val + 1, h⟩ else K) = corePos u + 2 from h2]; omega)
        have hEP := hG.2.2.2.2.2.1 (s0 + corePos u + 1) (by simpa [hRAtEq, Nat.add_assoc] using hP)
        have hPR : shellRing P0 ((⟨(s0 + corePos u + 1 + K - 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = B1.C.vertex (u.cast hB1L.symm) := by
          rw [← hVertAll u, hRAtEq]; congr 1; apply Fin.ext; dsimp [Fin.val_cast]
          rw [show s0 + corePos u + 1 + K - 1 = (s0 + corePos u) + K by omega, Nat.add_mod_right]
        have hNR : shellRing P0 ((⟨(s0 + corePos u + 1 + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)) := by
          have hStep := hEP.2.2.2.2.2 (u.cast hB1L.symm) hPR.symm; exact hStep.symm
        have hER : shellRing P0 ((⟨(s0 + corePos u + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK0.symm) = rAt (corePos u + 1) := by
          rw [hRAtEq]; exact congrArg (shellRing P0) (Fin.ext (by dsimp [Fin.val_cast]; rw [Nat.add_assoc]))
        refine ⟨h2, hP, ?_⟩
        have hD := hEP.2.2.2.2.1; dsimp only at hD
        rw [hPR, hNR, hER] at hD; exact ⟨_, hD⟩,
      fun hNot => ((hNotPure_gap u).2).resolve_right fun h2 => hNot ((hEarsMem u.val).mpr ⟨u.isLt, h2⟩)⟩⟩
  obtain ⟨s0, corePos, ears, hS0Lt, hCp0, hCpLt, hCpMono, hVertAll, hEarsLen, hEarsND, hEarsSorted, hEarsLt, hEdgeSpec⟩ :=
    extractEarsOn D hT ha0 hm30 hd3 hc1 hc2 hBnd hK B hBL
  have hOk' : checkCyclicDPCoversCoreEarSigs sis f c1 Kp (if f = 0 then enumD3F0CoreTups Kp excl else enumD3F1CoreTups Kp excl) = true := by
    rcases hCat with ⟨ho, hf0⟩ | ⟨ho, hf1⟩ <;> [rwa [ite_eq_left hf0]; rwa [ite_eq_right (by omega)]]
  unfold checkCyclicDPCoversCoreEarSigs at hOk'
  have hPairIn : (sig, ears) ∈ (if f = 0 then enumD3F0CoreTups Kp excl else enumD3F1CoreTups Kp excl).flatMap (addEarsCore Kp c1) := by
    refine List.mem_flatMap.mpr ⟨sig, hSigIn, ?_⟩
    rcases hc1_12 with rfl | rfl
    · cases he : ears with | nil => simp [he] at hEarsLen | cons r rs => cases rs with | cons _ _ => simp [he] at hEarsLen | nil =>
      exact List.mem_map.mpr ⟨r, List.mem_range.mpr (hEarsLt r (by simp [he])), rfl⟩
    · cases he : ears with | nil => simp [he] at hEarsLen | cons a rs => cases rs with | nil => simp [he] at hEarsLen | cons b rs2 => cases rs2 with | cons _ _ => simp [he] at hEarsLen | nil =>
      have haL := hEarsLt a (by simp [he]); have hbL := hEarsLt b (by simp [he])
      have habLt : a < b := by
        rw [he] at hEarsSorted; exact (List.pairwise_cons.mp hEarsSorted).1 b (by simp)
      exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr haL,
        List.mem_filterMap.mpr ⟨b, List.mem_range.mpr hbL, by simp [habLt]⟩⟩
  have hAny := List.any_eq_true.mp (List.all_eq_true.mp hOk' (sig, ears) hPairIn)
  obtain ⟨⟨md, sk⟩, hMemCat, hSkM⟩ := hAny
  obtain ⟨si, hSiMem, hInSi⟩ := List.mem_flatMap.mp hMemCat
  have hSiLt : si < cyclicDPAllPayloads.size := by
    by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hInSi; simp at hInSi
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some] at hInSi
  cases hDec : (cyclicDPAllPayloads[si]'hSiLt).decode with
  | none => rw [hDec, Option.bind_none] at hInSi; simp at hInSi
  | some data =>
    rw [hDec, Option.bind_some] at hInSi
    cases hCert : decodeK301FullCert data with
    | none => rw [hCert] at hInSi; simp at hInSi
    | some cert =>
      rw [hCert] at hInSi
      obtain ⟨sk', hSkMem, hPair⟩ := List.mem_map.mp hInSi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨skIdx, hSkLt, rfl⟩ := List.getElem_of_mem hSkMem
      have hWF := checkSkel301D3WF_of_mem_cyclicDP hSiLt hDec hCert hSkLt
      let P3 := skel301D3Props_of_wf hWF
      set sk := cert.skels[skIdx]'hSkLt
      unfold checkSkelMatchesCoreEarSig at hSkM
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hSkM
      rcases hSkM with ⟨⟨⟨⟨⟨⟨_, hdSk⟩, hKpSk⟩, hKSk⟩, hEarSz⟩, hDddSz⟩, sh, hShLt, hDirOr⟩
      have hKpEq : sk.Kp = Kp := hKpSk.trans hSigLen
      have hKK : K = sk.K := by
        have hKE : sk.K = Kp + c1 := by simpa [sk, hEarSz, hSigLen] using hKSk
        omega
      have hShLtK : sh < sk.Kp := by rw [hKpEq, ← hSigLen]; exact hShLt
      -- Shared `mir = false` alignment builder for ANY `(D0, B1, sig0, ears0, pk)`
      have hMkAlign (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
          (hm300 : D0.m = 30) (hd30 : deepCount D0 = 3) (hc10 : singlePocketCount D0 = c1) (hc20 : doublePocketCount D0 = 0)
          (hK0 : shellCount D0 = K) (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = Kp)
          (s0_0 : Nat) (corePos0 : Fin Kp → Nat) (ears0 : List Nat)
          (hCp0_0 : corePos0 ⟨0, hKpPos⟩ = 0) (hCpLt_0 : ∀ u, corePos0 u < K)
          (hVert0 : ∀ u : Fin Kp, canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨corePos0 u, hCpLt_0 u⟩ = B1.C.vertex (u.cast hB1L.symm))
          (hEarsLen0 : ears0.length = c1) (hEarsND0 : ears0.Nodup) (hEarsLt0 : ∀ r ∈ ears0, r < Kp)
          (hEdge0 : ∀ u : Fin Kp,
            let nextC := if h : u.val + 1 < Kp then corePos0 ⟨u.val + 1, h⟩ else K
            (u.val ∈ ears0 → nextC = corePos0 u + 2 ∧
              canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(corePos0 u + 1) % K, Nat.mod_lt _ hKPos⟩ ∈ pureShellSites D0 ∧
              ∃ fEar : D0.Face, dirE fEar =
                {(B1.C.vertex (u.cast hB1L.symm), canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(corePos0 u + 1) % K, Nat.mod_lt _ hKPos⟩),
                 (canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(corePos0 u + 1) % K, Nat.mod_lt _ hKPos⟩, B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm))),
                 (B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)), B1.C.vertex (u.cast hB1L.symm))}) ∧
            (u.val ∉ ears0 → nextC = corePos0 u + 1))
          (zBij0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0}) (sig0 : D3CoreSig) (hSigL0 : sig0.length = Kp)
          (hMatch0 : ∀ u : Fin Kp,
            let stU := B1.st (u.cast hB1L.symm); let (zU, eU) := sig0.getD u.val default
            stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val)
          (hF0Card : (dddFaces D0).card = f)
          (hSigLt3_0 : ∀ x ∈ sig0, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3)
          (hEarM0 : earsMatchCore Kp false sh ears0 (sk.ears.toList.map (·.1)) = true)
          (pk : Nat) (hPEq0 : d3PermEq (d3Perm3 pk) sig0 (d3RotSig (d3CoreOfSkel sk) sh) = true)
          (hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size,
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D0.Face, g ∈ dddFaces D0 ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}) :
          ∃ skShift : Nat,
            Nonempty (D3CleanCoreAlign D0 hT0 ha00 sk cert.modeId (hK0.trans hKK) skShift hWF) ∧
            (∀ fm ∈ (mkSkelMeta301 sk cert.modeId).earFm,
              canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false
                ⟨fm % sk.K, Nat.mod_lt _ ((hK0.trans hKK) ▸ shellCount_pos_of_residual D0 hT0)⟩ ∈ singlePocketSites D0) ∧
            (∀ i < sk.K, i ∉ (mkSkelMeta301 sk cert.modeId).earFm →
              canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false
                ⟨i % sk.K, Nat.mod_lt _ ((hK0.trans hKK) ▸ shellCount_pos_of_residual D0 hT0)⟩ ∉ singlePocketSites D0) := by
        let skShift := (s0_0 + K - sk.i2f.getD (sh % sk.Kp) 0) % K
        let uShift := (Kp - sh % Kp) % Kp
        have hShKp : sh < Kp := by rw [← hKpEq]; exact hShLtK
        have hEarIff (r : Nat) (hr : r < Kp) :
            r ∈ ears0 ↔ (r + sh) % Kp ∈ sk.ears.toList.map (·.1) := by
          unfold earsMatchCore at hEarM0
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, Bool.false_eq_true, ↓reduceIte] at hEarM0
          let fMap (x : Nat) := (x + sh) % Kp
          have hSub : (ears0.map fMap).toFinset ⊆ (sk.ears.toList.map (·.1)).toFinset := fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
            exact List.mem_toFinset.mpr (hEarM0.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
          have hND1 : (ears0.map fMap).Nodup := hEarsND0.map_on fun a ha b hb h => by
            have h1 := hEarsLt0 a ha; have h2 := hEarsLt0 b hb
            have hE := congrArg (fun x => (x + Kp - sh % Kp) % Kp) h
            rw [show ((a + sh) % Kp + Kp - sh % Kp) % Kp = a from by
                  rw [Nat.add_comm a sh]; exact add_mod_sub_cancel hKpPos h1 (s := sh),
                show ((b + sh) % Kp + Kp - sh % Kp) % Kp = b from by
                  rw [Nat.add_comm b sh]; exact add_mod_sub_cancel hKpPos h2 (s := sh)] at hE
            exact hE
          have hND2 : (sk.ears.toList.map (·.1)).Nodup := by
            refine List.nodup_iff_injective_getElem.mpr fun a b h => ?_
            have ha := P3.hEars (sk.ears[a.val]'(by simpa using a.isLt)) (Array.getElem_mem_toList (by simpa using a.isLt))
            have hb := P3.hEars (sk.ears[b.val]'(by simpa using b.isLt)) (Array.getElem_mem_toList (by simpa using b.isLt))
            have hRepEq : (sk.ears[a.val]'(by simpa using a.isLt)).1 = (sk.ears[b.val]'(by simpa using b.isLt)).1 := by simpa using h
            have hFmEq : (sk.ears[a.val]'(by simpa using a.isLt)).2 = (sk.ears[b.val]'(by simpa using b.isLt)).2 := by
              rw [ha.2.1, hb.2.1, hRepEq]
            have := List.nodup_iff_injective_getElem.mp P3.hEarFmND (a₁ := ⟨a.val, by simpa using a.isLt⟩) (a₂ := ⟨b.val, by simpa using b.isLt⟩) (by simpa using hFmEq)
            exact Fin.ext (Fin.mk.inj this)
          have hEqFS : (ears0.map fMap).toFinset = (sk.ears.toList.map (·.1)).toFinset :=
            Finset.eq_of_subset_of_card_le hSub (by
              rw [List.toFinset_card_of_nodup hND1, List.toFinset_card_of_nodup hND2]
              have := hEarM0.1; simp only [List.length_map] at this ⊢; exact this.symm.le)
          constructor
          · intro h; exact hEarM0.2 _ (List.mem_map.mpr ⟨r, h, rfl⟩)
          · intro h; have hm := List.mem_toFinset.mp (hEqFS.symm ▸ List.mem_toFinset.mpr h)
            obtain ⟨a, ha, hab⟩ := List.mem_map.mp hm
            have hE := congrArg (fun x => (x + Kp - sh % Kp) % Kp) hab
            rw [show ((a + sh) % Kp + Kp - sh % Kp) % Kp = a from by
                  rw [Nat.add_comm a sh]; exact add_mod_sub_cancel hKpPos (hEarsLt0 a ha) (s := sh),
                show ((r + sh) % Kp + Kp - sh % Kp) % Kp = r from by
                  rw [Nat.add_comm r sh]; exact add_mod_sub_cancel hKpPos hr (s := sh)] at hE
            rwa [← hE]
        -- Induction proving `posSk u = corePos0 u` for all `u < Kp`.
        let posSk (u : Nat) : Nat := (sk.i2f.getD ((sh + u) % sk.Kp) 0 + sk.K - sk.i2f.getD sh 0) % sk.K
        have hSkStep (v : Nat) (hv : v < sk.Kp) :
            (sk.i2f.getD ((v + 1) % sk.Kp) 0 + sk.K - sk.i2f.getD v 0) % sk.K =
              if v ∈ sk.ears.toList.map (·.1) then 2 else 1 := by
          by_cases hIn : v ∈ sk.ears.toList.map (·.1)
          · rw [ite_eq_left hIn]; obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hIn
            have hES := P3.hEars p hp; rw [← hpf, hES.2.2, hES.2.1]
            have hL := P3.hI2fLt p.1 hES.1
            have h1 := add_mod_sub_cancel (by omega : 0 < sk.K) (by omega : 2 < sk.K) (s := sk.i2f.getD p.1 0)
            rw [Nat.mod_eq_of_lt hL] at h1
            simpa only [Nat.mod_add_mod, Nat.add_assoc] using h1
          · rw [ite_eq_right hIn]
            have hFm := (show (sk.i2f.getD v 0 + 1) % sk.K ∉ sk.ears.toList.map (·.2) from fun hm => by
              obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
              have hES := P3.hEars p hp
              have hEqI : sk.i2f.getD p.1 0 = sk.i2f.getD v 0 := by
                have := congrArg (fun x => (x + sk.K - 1) % sk.K) (hES.2.1.symm.trans hpf)
                have hSub1 (a : Nat) (ha : a < sk.K) : ((a + 1) % sk.K + sk.K - 1) % sk.K = a := by
                  by_cases hc : a + 1 < sk.K
                  · rw [Nat.mod_eq_of_lt hc, show a + 1 + sk.K - 1 = a + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
                  · rw [show a + 1 = sk.K by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)]; omega
                rwa [hSub1 _ (P3.hI2fLt p.1 hES.1), hSub1 _ (P3.hI2fLt v hv)] at this
              have hEqR : p.1 = v := by
                by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
                  [exact Nat.ne_of_lt (P3.hI2fMono _ _ h hv) hEqI; exact Nat.ne_of_gt (P3.hI2fMono _ _ h hES.1) hEqI]
              exact hIn (hEqR ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            have hNT : (sk.ears.toList.map (·.2)).contains ((sk.i2f.getD v 0 + 1) % sk.K) = false :=
              Bool.eq_false_iff.mpr (fun hc => hFm (List.contains_iff_mem.mp hc))
            obtain ⟨u2, hu2, hu2E⟩ := P3.hI2fSurj ((sk.i2f.getD v 0 + 1) % sk.K) (Nat.mod_lt _ (by omega)) hNT
            have hu2Eq : u2 = (v + 1) % sk.Kp := by
              by_cases hw : v + 1 < sk.Kp
              · rw [Nat.mod_eq_of_lt hw]
                have hgt : sk.i2f.getD v 0 < sk.i2f.getD (v + 1) 0 := P3.hI2fMono v (v + 1) (by omega) hw
                have hLtK : sk.i2f.getD v 0 + 1 < sk.K := by have := P3.hI2fLt (v + 1) hw; omega
                rw [Nat.mod_eq_of_lt hLtK] at hu2E
                by_contra hne; rcases lt_or_gt_of_ne hne with h | h
                · have := if h0 : u2 = v then h0 ▸ le_rfl else (P3.hI2fMono u2 v (by omega) hv).le; omega
                · have := P3.hI2fMono (v + 1) u2 h hu2; omega
              · rw [show v + 1 = sk.Kp by omega, Nat.mod_self]
                have hMax : sk.i2f.getD v 0 + 1 = sk.K := by
                  by_contra hlt; have hLtK : sk.i2f.getD v 0 + 1 < sk.K := by have := P3.hI2fLt v hv; omega
                  rw [Nat.mod_eq_of_lt hLtK] at hu2E
                  have := if h0 : u2 = v then h0 ▸ le_rfl else (P3.hI2fMono u2 v (by omega) hv).le; omega
                rw [hMax, Nat.mod_self] at hu2E
                by_contra hn0; have := P3.hI2fMono 0 u2 (by omega) hu2; omega
            rw [← hu2Eq, hu2E]
            have hL := P3.hI2fLt v hv
            have h1 := add_mod_sub_cancel (by omega : 0 < sk.K) (by omega : 1 < sk.K) (s := sk.i2f.getD v 0)
            rwa [Nat.mod_eq_of_lt hL] at h1
        have hPosEq (u : Nat) (hu : u < Kp) : posSk u = corePos0 ⟨u, hu⟩ := by
          induction u with
          | zero =>
            rw [hCp0_0]; dsimp only [posSk]; simp only [Nat.add_zero, Nat.mod_eq_of_lt hShLtK]
            rw [show sk.i2f.getD sh 0 + sk.K - sk.i2f.getD sh 0 = sk.K by have := P3.hI2fLt sh hShLtK; omega, Nat.mod_self]
          | succ m ih =>
            have hPrev := ih (by omega)
            have hStepD : corePos0 ⟨m + 1, hu⟩ = corePos0 ⟨m, by omega⟩ + (if m ∈ ears0 then 2 else 1) := by
              by_cases hm : m ∈ ears0
              · rw [ite_eq_left hm]; simpa [hu] using ((hEdge0 ⟨m, by omega⟩).1 hm).1
              · rw [ite_eq_right hm]; simpa [hu] using (hEdge0 ⟨m, by omega⟩).2 hm
            have hStepS := hSkStep ((sh + m) % sk.Kp) (Nat.mod_lt _ (by omega))
            have hIff : (sh + m) % sk.Kp ∈ sk.ears.toList.map (·.1) ↔ m ∈ ears0 := by
              rw [hKpEq, Nat.add_comm]; exact (hEarIff m (by omega)).symm
            have hAdd : posSk (m + 1) = (posSk m + (if m ∈ ears0 then 2 else 1)) % sk.K := by
              have hS1 : ((sh + m) % sk.Kp + 1) % sk.Kp = (sh + (m + 1)) % sk.Kp := by rw [Nat.mod_add_mod, Nat.add_assoc]
              rw [hS1] at hStepS
              have hIfEq : (if (sh + m) % sk.Kp ∈ sk.ears.toList.map (·.1) then 2 else 1) = (if m ∈ ears0 then 2 else 1) := by
                by_cases hM : m ∈ ears0 <;> simp [hM, hIff]
              rw [hIfEq] at hStepS
              have hSum : (posSk m + (sk.i2f.getD ((sh + (m + 1)) % sk.Kp) 0 + sk.K - sk.i2f.getD ((sh + m) % sk.Kp) 0) % sk.K) % sk.K = posSk (m + 1) := by
                dsimp [posSk]
                have hL0 := P3.hI2fLt sh hShLtK
                have hL1 := P3.hI2fLt ((sh + m) % sk.Kp) (Nat.mod_lt _ (by omega))
                have hL2 := P3.hI2fLt ((sh + (m + 1)) % sk.Kp) (Nat.mod_lt _ (by omega))
                rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
                    show sk.i2f.getD ((sh + m) % sk.Kp) 0 + sk.K - sk.i2f.getD sh 0 +
                      (sk.i2f.getD ((sh + (m + 1)) % sk.Kp) 0 + sk.K - sk.i2f.getD ((sh + m) % sk.Kp) 0) =
                      (sk.i2f.getD ((sh + (m + 1)) % sk.Kp) 0 + sk.K - sk.i2f.getD sh 0) + sk.K by omega,
                    Nat.add_mod_right]
              rw [← hSum, hStepS]
            rw [hAdd, hPrev, ← hStepD, ← hKK, Nat.mod_eq_of_lt (hCpLt_0 ⟨m + 1, hu⟩)]
        have hI2fShift (v : Fin sk.Kp) :
            canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false
              ⟨sk.i2f.getD v.val 0, P3.hI2fLt v.val v.isLt⟩ =
            B1.C.vertex ⟨(uShift + v.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ := by
          let u : Nat := (uShift + v.val) % Kp
          have huLt : u < Kp := Nat.mod_lt _ hKpPos
          have hVeq : (sh + u) % sk.Kp = v.val := by
            have hE : u = (v.val + Kp - sh % Kp) % Kp := by
              dsimp [u, uShift]
              have hSM : sh % Kp < Kp := Nat.mod_lt sh hKpPos
              by_cases hs0 : sh % Kp = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : Kp - sh % Kp < Kp), show Kp - sh % Kp + v.val = v.val + Kp - sh % Kp by omega]
            calc (sh + u) % sk.Kp = (sh + u) % Kp := by rw [hKpEq]
              _ = (sh + (v.val + Kp - sh % Kp) % Kp) % Kp := by rw [hE]
              _ = v.val := mod_add_sub_eq hKpPos (hKpEq ▸ v.isLt) (s := sh)
          have hP := hPosEq u huLt; dsimp [posSk] at hP; rw [hVeq] at hP
          have hEqR : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨sk.i2f.getD v.val 0, P3.hI2fLt v.val v.isLt⟩ =
              canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨corePos0 ⟨u, huLt⟩, hCpLt_0 ⟨u, huLt⟩⟩ := by
            rw [cRing_eq_shellRing_shift D0 hT0 ha00 (hK0.trans hKK) skShift _ _,
                cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0_0 _ _]
            congr 1; apply Fin.ext; dsimp [Fin.val_cast, skShift]
            rw [Nat.mod_eq_of_lt hShLtK, ← hP, ← hKK,
                Nat.add_mod ((s0_0 + K - sk.i2f.getD sh 0) % K) _ K, Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod s0_0 _ K, Nat.mod_mod, ← Nat.add_mod,
                show s0_0 + K - sk.i2f.getD sh 0 + sk.i2f.getD v.val 0 =
                  s0_0 + (sk.i2f.getD v.val 0 + K - sk.i2f.getD sh 0) by have := P3.hI2fLt v.val v.isLt; have := P3.hI2fLt sh hShLtK; omega]
          rw [hEqR, hVert0 ⟨u, huLt⟩]; congr 1; exact Fin.ext (by simp [u, hB1L])
        let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} :=
          ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0
        have hZEq (k1 k2 : Nat) (hk1 : k1 < 3) (hEqP : d3Perm3 pk k1 = k2) :
            (zBij0 ⟨k1, hk1⟩).val = (deepBij ⟨k2 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := by
          have hLt := d3Perm3_lt pk k1 hk1
          dsimp [deepBij]; symm; congr 1
          exact congrArg zBij0 ((p3Equiv pk).injective (by
            rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by
              change k2 % sk.d = d3Perm3 pk k1; rw [P3.hd, ← hEqP, Nat.mod_eq_of_lt hLt])))
        have hPE := by
          unfold d3PermEq at hPEq0
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hPEq0; exact hPEq0.2
        have hUOf (i : Fin sk.Kp) :
            let uK := (uShift + i.val) % sk.Kp
            (sh + uK) % sk.Kp = i.val ∧
            (d3RotSig (d3CoreOfSkel sk) sh).getD uK default = (d3CoreOfSkel sk).getD i.val default := by
          intro uK; have hSL : (d3CoreOfSkel sk).length = sk.Kp := by simp [d3CoreOfSkel]
          have h1 : (sh + uK) % sk.Kp = i.val := by
            have hE : uK = (i.val + sk.Kp - sh % sk.Kp) % sk.Kp := by
              dsimp [uK, uShift]; have hSM : sh % sk.Kp < sk.Kp := Nat.mod_lt sh (by omega)
              have hEq1 : (Kp - sh % Kp) % Kp = (sk.Kp - sh % sk.Kp) % sk.Kp := by rw [hKpEq]
              rw [hEq1]
              by_cases hs0 : sh % sk.Kp = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : sk.Kp - sh % sk.Kp < sk.Kp), show sk.Kp - sh % sk.Kp + i.val = i.val + sk.Kp - sh % sk.Kp by omega]
            rw [hE]; exact mod_add_sub_eq (by omega : 0 < sk.Kp) i.isLt (s := sh)
          have hG := d3RotSig_getD (d3CoreOfSkel sk) sh uK (by rw [hSL]; exact hShLtK) (by rw [hSL]; exact Nat.mod_lt _ (by omega))
          rw [hSL, h1] at hG; exact ⟨h1, hG⟩
        have hEarPosAt (e : Fin sk.ears.size) :
            let (rep, fm) := sk.ears[e]
            let u : Fin Kp := ⟨(uShift + rep) % Kp, Nat.mod_lt _ hKpPos⟩
            u.val ∈ ears0 ∧
            canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm % sk.K, Nat.mod_lt _ ((hK0.trans hKK) ▸ shellCount_pos_of_residual D0 hT0)⟩ =
              canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(corePos0 u + 1) % K, Nat.mod_lt _ hKPos⟩ := by
          rcases hEp : sk.ears[e] with ⟨rep, fm⟩; dsimp only
          have hES : rep < sk.Kp ∧ fm = (sk.i2f.getD rep 0 + 1) % sk.K ∧ sk.i2f.getD ((rep + 1) % sk.Kp) 0 = (fm + 1) % sk.K :=
            P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList e.isLt)
          let u : Fin Kp := ⟨(uShift + rep) % Kp, Nat.mod_lt _ hKpPos⟩
          have huI : (u.val + sh) % Kp = rep := by
            have h := (hUOf ⟨rep, hES.1⟩).1
            calc (u.val + sh) % Kp = (sh + (uShift + rep) % Kp) % Kp := by rw [Nat.add_comm]
              _ = (sh + (uShift + rep) % sk.Kp) % sk.Kp := by rw [hKpEq]
              _ = rep := h
          have huEar : u.val ∈ ears0 := (hEarIff u.val u.isLt).mpr (by rw [huI]; exact List.mem_map.mpr ⟨(rep, fm), hEp ▸ Array.getElem_mem_toList e.isLt, rfl⟩)
          refine ⟨huEar, ?_⟩
          have hPosU := hPosEq u.val u.isLt; dsimp [posSk] at hPosU
          have hShU : (sh + u.val) % sk.Kp = rep := by
            calc (sh + u.val) % sk.Kp = (u.val + sh) % Kp := by rw [hKpEq, Nat.add_comm]
              _ = rep := huI
          rw [hShU] at hPosU
          rw [cRing_eq_shellRing_shift D0 hT0 ha00 (hK0.trans hKK) skShift _ _,
              cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0_0 _ _]
          congr 1; apply Fin.ext; dsimp [Fin.val_cast, skShift]
          have hPosU' : (sk.i2f.getD rep 0 + K - sk.i2f.getD sh 0) % K = corePos0 u := by simpa only [hKK] using hPosU
          rw [Nat.mod_eq_of_lt hShLtK, hES.2.1, ← hKK,
              Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos), ← hPosU']
          have hI1 := P3.hI2fLt rep hES.1; have hI2 := P3.hI2fLt sh hShLtK
          calc ((s0_0 + K - sk.i2f.getD sh 0) % K + (sk.i2f.getD rep 0 + 1) % K) % K
              = ((s0_0 + K - sk.i2f.getD sh 0) + (sk.i2f.getD rep 0 + 1)) % K := by
                  simp only [Nat.add_mod, Nat.mod_mod]
            _ = (s0_0 + ((sk.i2f.getD rep 0 + K - sk.i2f.getD sh 0) + 1)) % K := by congr 1; omega
            _ = (s0_0 + ((sk.i2f.getD rep 0 + K - sk.i2f.getD sh 0) % K + 1) % K) % K := by
                  simp only [Nat.add_mod, Nat.mod_mod]
        let earF (e : Fin sk.ears.size) : D0.Face :=
          match hEp : sk.ears[e] with
          | (rep, _) =>
            Classical.choose ((hEdge0 ⟨(uShift + rep) % Kp, Nat.mod_lt _ hKpPos⟩).1 (by
              have h := (hEarPosAt e).1
              have hFst : (sk.ears.toList.get ⟨e.val, by simp⟩).1 = rep := by
                have h1 : sk.ears.toList.get ⟨e.val, by simp⟩ = sk.ears[e] := by simp
                rw [h1, hEp]
              rwa [hFst] at h)).2.2
        have hEarDir (e : Fin sk.ears.size) : let (rep, fm) := sk.ears[e]
            let sAt idx := canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false
              ⟨idx % sk.K, Nat.mod_lt _ ((hK0.trans hKK) ▸ shellCount_pos_of_residual D0 hT0)⟩
            dirE (earF e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
              (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
              (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))} := by
          rcases hEp : sk.ears[e] with ⟨rep, fm⟩; dsimp only
          have hES : rep < sk.Kp ∧ fm = (sk.i2f.getD rep 0 + 1) % sk.K ∧ sk.i2f.getD ((rep + 1) % sk.Kp) 0 = (fm + 1) % sk.K :=
            P3.hEars (rep, fm) (hEp ▸ Array.getElem_mem_toList e.isLt)
          let u : Fin Kp := ⟨(uShift + rep) % Kp, Nat.mod_lt _ hKpPos⟩
          have huE : u.val ∈ ears0 := by
            have h := (hEarPosAt e).1
            have hEqT : sk.ears.toList.get ⟨e.val, by simp⟩ = (rep, fm) := by simpa using hEp
            simpa only [hEqT] using h
          have hSp := Classical.choose_spec ((hEdge0 u).1 huE).2.2
          have hS1 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨sk.i2f.getD rep 0 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ =
              B1.C.vertex (u.cast hB1L.symm) := by
            have h := hI2fShift ⟨rep, hES.1⟩
            have hL : sk.i2f.getD rep 0 < sk.K := P3.hI2fLt rep hES.1
            have hEqF : (⟨sk.i2f.getD rep 0 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ : Fin sk.K) = ⟨sk.i2f.getD rep 0, hL⟩ := Fin.ext (Nat.mod_eq_of_lt hL)
            exact (congrArg (canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false) hEqF).trans (h.trans (congrArg B1.C.vertex (Fin.ext (by dsimp [u]; rw [hB1L]))))
          have hS2 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨sk.i2f.getD ((rep + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ =
              B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)) := by
            have h := hI2fShift ⟨(rep + 1) % sk.Kp, Nat.mod_lt _ (by omega)⟩
            have hL : sk.i2f.getD ((rep + 1) % sk.Kp) 0 < sk.K := P3.hI2fLt _ (Nat.mod_lt _ (by omega))
            have hEqF : (⟨sk.i2f.getD ((rep + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ : Fin sk.K) = ⟨sk.i2f.getD ((rep + 1) % sk.Kp) 0, hL⟩ := Fin.ext (Nat.mod_eq_of_lt hL)
            have hRot : (⟨(uShift + (rep + 1) % sk.Kp) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ : Fin B1.C.length) =
                finRotate B1.C.length (u.cast hB1L.symm) := Fin.ext (by
              rw [finRotate_val]; dsimp only [u, Fin.val_cast]; rw [hB1L, hKpEq]
              calc (uShift + (rep + 1) % Kp) % Kp = (uShift + (rep + 1)) % Kp := Nat.add_mod_mod _ _ _
                _ = ((uShift + rep) + 1) % Kp := by rw [Nat.add_assoc]
                _ = ((uShift + rep) % Kp + 1) % Kp := (Nat.mod_add_mod _ _ _).symm)
            rw [hRot] at h
            exact (congrArg (canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false) hEqF).trans h
          have hSFm : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ =
              canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(corePos0 u + 1) % K, Nat.mod_lt _ hKPos⟩ := by
            have h := (hEarPosAt e).2
            have hEqT : sk.ears.toList.get ⟨e.val, by simp⟩ = (rep, fm) := by
              have h1 : sk.ears.toList.get ⟨e.val, by simp⟩ = sk.ears[e] := by simp
              exact h1.trans hEp
            simpa only [hEqT] using h
          have hEarEq : earF e = Classical.choose ((hEdge0 u).1 huE).2.2 := by
            dsimp only [earF]
            have : ∀ (x : Nat × Nat) (hx : x = (rep, fm)) (hp : (uShift + x.1) % Kp ∈ ears0),
                Classical.choose ((hEdge0 ⟨(uShift + x.1) % Kp, Nat.mod_lt _ hKpPos⟩).1 hp).2.2 =
                Classical.choose ((hEdge0 u).1 huE).2.2 := by rintro _ rfl _; rfl
            exact this sk.ears[e] hEp (by simpa [hEp, u] using huE)
          rw [hEarEq, hSp, ← hS1, ← hS2, ← hSFm]
        have hEarInj : Function.Injective earF := fun e1 e2 hEq => by
          have hD1 := hEarDir e1; have hD2 := hEarDir e2
          rcases hEp1 : sk.ears[e1] with ⟨r1, fm1⟩; rcases hEp2 : sk.ears[e2] with ⟨r2, fm2⟩
          rw [hEp1] at hD1; rw [hEp2] at hD2; dsimp only at hD1 hD2
          have hS1P : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm1 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ ∈ pureShellSites D0 := by
            have hEq1 : sk.ears.toList.get ⟨e1.val, by simp⟩ = (r1, fm1) := by simpa using hEp1
            have h := (hEarPosAt e1).2; have h1 := (hEarPosAt e1).1
            simp only [hEq1] at h h1; rw [h]; exact ((hEdge0 _).1 h1).2.1
          have hS2P : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm2 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ ∈ pureShellSites D0 := by
            have hEq2 : sk.ears.toList.get ⟨e2.val, by simp⟩ = (r2, fm2) := by simpa using hEp2
            have h := (hEarPosAt e2).2; have h2 := (hEarPosAt e2).1
            simp only [hEq2] at h h2; rw [h]; exact ((hEdge0 _).1 h2).2.1
          have hM1 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm1 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ ∈ (earF e1).val :=
            (dirE_owners (show (_, _) ∈ dirE (earF e1) by rw [hD1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
          have hM2 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm2 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ ∈ (earF e1).val :=
            hEq ▸ (dirE_owners (show (_, _) ∈ dirE (earF e2) by rw [hD2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
          have hNoA := (pureShell_eq_singlePocket_of_c2_zero D0 hT0 hm300 hc20).2
          have hSame : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm1 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ =
              canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨fm2 % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ := by
            by_contra hne; exact hNoA _ hS1P _ hS2P (adjacent_of_face D0 _ hne hM1 hM2)
          have hInj := shellRing_inj (cPatch D0 hT0 ha00) hSame
          have hVal := congrArg Fin.val hInj; simp only [Fin.val_cast, dihedralShellIdx, Bool.false_eq_true, ↓reduceIte] at hVal
          have hFm1L : fm1 < sk.K := by
            have h := (P3.hEars (r1, fm1) (hEp1 ▸ Array.getElem_mem_toList e1.isLt)).2.1
            dsimp only at h; rw [h]; exact Nat.mod_lt _ (by omega)
          have hFm2L : fm2 < sk.K := by
            have h := (P3.hEars (r2, fm2) (hEp2 ▸ Array.getElem_mem_toList e2.isLt)).2.1
            dsimp only at h; rw [h]; exact Nat.mod_lt _ (by omega)
          rw [Nat.mod_eq_of_lt hFm1L, Nat.mod_eq_of_lt hFm2L] at hVal
          have hFmEq : fm1 = fm2 := by
            have hE := congrArg (fun x => (x + sk.K - skShift % sk.K) % sk.K) hVal
            simpa [Nat.mod_add_mod, add_mod_sub_cancel (by omega : 0 < sk.K) hFm1L, add_mod_sub_cancel (by omega : 0 < sk.K) hFm2L] using hE
          have hG1 : (sk.ears.toList.map (·.2))[e1.val]'(by simp) = fm1 := by
            rw [List.getElem_map]; change (sk.ears[e1]).2 = fm1; rw [hEp1]
          have hG2 : (sk.ears.toList.map (·.2))[e2.val]'(by simp) = fm2 := by
            rw [List.getElem_map]; change (sk.ears[e2]).2 = fm2; rw [hEp2]
          exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp P3.hEarFmND (a₁ := ⟨e1.val, by simp⟩) (a₂ := ⟨e2.val, by simp⟩) (hG1.trans (hFmEq.trans hG2.symm))))
        have hStEq (i1 i2 : Fin B1.C.length) (h : i1 = i2) :
            (B1.st i1).ddsF = (B1.st i2).ddsF ∧ (B1.st i1).ddsV = (B1.st i2).ddsV ∧ (B1.st i1).vR = (B1.st i2).vR := by
          subst h; exact ⟨rfl, rfl, rfl⟩
        let align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D0 hT0 ha00 sk cert.modeId (hK0.trans hKK) skShift hWF :=
          d3CleanCoreAlign_of_base D0 hT0 ha00 hd30 hK0 B1 sk cert.modeId hKK skShift hWF deepBij uShift
            hI2fShift (hB1L.trans hKpEq.symm)
            (fun u => by
              set uK := (uShift + u.val) % sk.Kp
              have hP := hPE uK (by rw [hSigL0, ← hKpEq]; exact Nat.mod_lt _ (by omega))
              rw [(hUOf u).2] at hP
              have hSkG : (d3CoreOfSkel sk).getD u.val default =
                  (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).map fun (a, b, _, _, _) => (a, b)) := by
                simp [d3CoreOfSkel, List.getD, u.isLt]
              rw [hSkG] at hP
              have hM := hMatch0 ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩
              have hSE := hStEq (Fin.cast hB1L.symm ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩)
                ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ (Fin.ext (by simp [uK, hB1L, hKpEq]))
              rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
              have hSzEq : eU.size = (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).size := by
                have := congrArg Array.size hP.2; simpa using this
              refine ⟨(congrArg List.length hSE.1).symm.trans (hM.2.1.trans hSzEq), fun j hj => ?_⟩
              have hj0 : j < (B1.st (Fin.cast hB1L.symm ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩)).ddsF.length := by rw [hSE.1]; exact hj
              have hjS : j < (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).size := by omega
              have hjE : j < eU.size := by omega
              have hPairJ := congrArg (fun a : Array (Nat × Nat) => a.getD j default) hP.2
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < (eU.map _).size by simpa using hjE),
                Array.getElem_map, Option.getD_some] at hPairJ
              rcases hSx : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).getD j default with ⟨du, dv, fd, fsv, fsu⟩
              have hPairJ' : (d3Perm3 pk (eU[j]'hjE).1, d3Perm3 pk (eU[j]'hjE).2) = (du, dv) := by
                have hS' : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[])[j]'hjS = (du, dv, fd, fsv, fsu) := by
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjS, Option.getD_some] at hSx; exact hSx
                have hIdx : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[])[j]? = some (du, dv, fd, fsv, fsu) := by
                  rw [Array.getElem?_eq_getElem hjS]; exact congrArg some hS'
                have hIdx' : (sk.sddEdgeNbrs[sk.i2f[u.val]?.getD 0]?.getD #[])[j]? = some (du, dv, fd, fsv, fsu) := by
                  simpa only [Array.getD_eq_getD_getElem?] using hIdx
                simp only [Array.getElem?_map, hIdx', Option.map_some, Option.getD_some] at hPairJ
                exact hPairJ
              simp only [Prod.mk.injEq] at hPairJ'
              have hmJ := hM.2.2 j hj0; rw [show eU.getD j default = eU[j]'hjE by simp [Array.getD, hjE]] at hmJ
              have hMemS : sig0.getD uK default ∈ sig0 := by
                rw [List.getD_eq_getElem _ _ (by rw [hSigL0, ← hKpEq]; exact Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
              rw [hG] at hMemS
              have hD1 := ((hSigLt3_0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).1
              have hD2 := ((hSigLt3_0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).2
              have hVGet {l1 l2 : List (Fin D0.m)} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
                  l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
              have hV1 : (B1.st ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩).ddsV[j + 1]'(by rw [(B1.st _).hLen]; omega) =
                  (B1.st (Fin.cast hB1L.symm ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩)).ddsV[j + 1]'(by rw [(B1.st _).hLen]; omega) :=
                hVGet hSE.2.1.symm _ _
              have hV2 : (B1.st ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩).ddsV[j]'(by rw [(B1.st _).hLen]; omega) =
                  (B1.st (Fin.cast hB1L.symm ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩)).ddsV[j]'(by rw [(B1.st _).hLen]; omega) :=
                hVGet hSE.2.1.symm _ _
              exact ⟨hV1.trans (hmJ.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD1]; exact hPairJ'.1))),
                     hV2.trans (hmJ.2.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD2]; exact hPairJ'.2)))⟩)
            (fun u => by
              set uK := (uShift + u.val) % sk.Kp
              have hP := hPE uK (by rw [hSigL0, ← hKpEq]; exact Nat.mod_lt _ (by omega))
              rw [(hUOf u).2] at hP
              have hSkG : (d3CoreOfSkel sk).getD u.val default =
                  (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).map fun (a, b, _, _, _) => (a, b)) := by
                simp [d3CoreOfSkel, List.getD, u.isLt]
              rw [hSkG] at hP
              have hM := hMatch0 ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩
              have hSE := hStEq (Fin.cast hB1L.symm ⟨uK, hKpEq ▸ Nat.mod_lt _ (by omega)⟩)
                ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ (Fin.ext (by simp [uK, hB1L, hKpEq]))
              rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
              have hMemS : sig0.getD uK default ∈ sig0 := by
                rw [List.getD_eq_getElem _ _ (by rw [hSigL0, ← hKpEq]; exact Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
              rw [hG] at hMemS
              exact hSE.2.2.symm.trans (hM.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt (hSigLt3_0 _ hMemS).1]; exact hP.1))))
            hDDD0 (fun h0 => by rw [hF0Card, ← (show sk.dddEdgeNbrs.size = f from hDddSz), h0]) earF hEarDir hEarInj
        have hSPEq := (pureShell_eq_singlePocket_of_c2_zero D0 hT0 hm300 hc20).1
        refine ⟨skShift, ⟨align⟩, fun fm hfm => ?_, fun i hi hnot => ?_⟩
        · have hMem : fm ∈ sk.ears.toList.map (·.2) := by unfold mkSkelMeta301 at hfm; simpa using hfm
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMem
          obtain ⟨e, he, hE⟩ := List.getElem_of_mem hp
          have heA : e < sk.ears.size := by simpa using he
          have hEp : sk.ears.toList.get ⟨e, he⟩ = p := hE
          have h := (hEarPosAt ⟨e, heA⟩).2
          have h1 := (hEarPosAt ⟨e, heA⟩).1
          rw [show sk.ears.toList.get ⟨e, by simpa using heA⟩ = p from hEp] at h h1; dsimp only at h h1
          rw [h, hSPEq]; exact ((hEdge0 _).1 h1).2.1
        · have hNT : (sk.ears.toList.map (·.2)).contains i = false := Bool.eq_false_iff.mpr fun hc =>
            hnot (by unfold mkSkelMeta301; simpa using List.contains_iff_mem.mp hc)
          obtain ⟨u, hu, huE⟩ := P3.hI2fSurj i hi hNT
          have hR := hI2fShift ⟨u, hu⟩
          have hCastI : (⟨i % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ : Fin sk.K) = ⟨sk.i2f.getD u 0, P3.hI2fLt u hu⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hi, huE])
          rw [hCastI, hR]
          have hDS : B1.C.vertex ⟨(uShift + u) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ ∈ deepShellSites D0 :=
            B1.hImgDS ▸ Finset.mem_image_of_mem B1.C.vertex (Finset.mem_univ _)
          intro hSP; rw [hSPEq] at hSP
          obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hDS
          exact (Finset.mem_filter.mp hSP).2 z hz ha
      have hSigLt3 : ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
        rcases hCase with ⟨_, hS⟩ | ⟨_, hS, _⟩
        · unfold enumD3F0CoreTups at hS
          obtain ⟨a0, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨a2, _, hS⟩ := List.mem_flatMap.mp hS
          obtain ⟨b1i, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨b2i, _, hS⟩ := List.mem_flatMap.mp hS
          split_ifs at hS
          · simp only [List.mem_singleton] at hS; subst hS
            intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ((hx | ⟨_, rfl⟩) | hx) | ⟨_, rfl⟩
            · exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
            · exact ⟨by decide, fun _ hp => by simp at hp⟩
            · exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
            · exact ⟨by decide, fun _ hp => by simp at hp⟩
          · simp at hS
        · unfold enumD3F1CoreTups at hS
          obtain ⟨a1, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨a2, _, hS⟩ := List.mem_flatMap.mp hS
          by_cases hc1' : (1 ≤ a1 && 1 ≤ a2 && a1 + a2 < Kp) = true
          · rw [ite_eq_left hc1'] at hS
            by_cases hc2' : excl.contains (0 :: ([a1, a2, Kp - a1 - a2].mergeSort (· ≤ ·))) = true
            · rw [ite_eq_left hc2', List.mem_singleton] at hS; subst hS
              have hS' {a b n : Nat} (ha : a < 3) (hb : b < 3) :
                  ∀ x ∈ sideF1Sig a b n, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := fun x hx => by
                simp only [sideF1Sig, List.mem_cons, List.mem_replicate] at hx
                rcases hx with rfl | ⟨_, rfl⟩
                · exact ⟨hb, fun p hp => by simp at hp; subst hp; exact ⟨hb, ha⟩⟩
                · exact ⟨hb, fun _ hp => by simp at hp⟩
              intro x hx; simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact hS' (by decide) (by decide) x hx
              · exact hS' (by decide) (by decide) x hx
              · exact hS' (by decide) (by decide) x hx
            · rw [ite_eq_right hc2'] at hS; cases hS
          · rw [ite_eq_right hc1'] at hS; cases hS
      have hZPermOk (D0 : C30) (zBij0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0}) (pk k : Nat) (hk : k < 3) :
          ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0)
            ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij0 ⟨k, hk⟩).val := by
        have hLt := d3Perm3_lt pk k hk; dsimp only [Equiv.trans_apply]; congr 1
        exact congrArg zBij0 ((p3Equiv pk).injective (by
          rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by change d3Perm3 pk k % sk.d = d3Perm3 pk k; rw [P3.hd, Nat.mod_eq_of_lt hLt])))
      rcases hDirOr with ⟨hEarM, pk, hPkM, hPEq⟩ | ⟨hEarM, pk, hPkM, hPEq⟩
      · -- `mir = false`
        have hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D.Face, g ∈ dddFaces D ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
          have hf1 : f = 1 := hDddSz.symm.trans h1
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 h1
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 0 ∨ pk = 1 ∨ pk = 2 := by rw [hf1] at hPkM; simpa using hPkM
          have hZ k (hk : k < 3) := hZPermOk D zBij pk k hk
          refine ⟨g, hgM, ?_⟩; rw [hgD]
          have hCyc3 (a b c : Fin D.m × Fin D.m) : ({a, b, c} : Finset (Fin D.m × Fin D.m)) = {b, c, a} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)],
                   by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]⟩
          rcases hPk with rfl | rfl | rfl
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
            exact (hCyc3 _ _ _).trans (hCyc3 _ _ _)
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
            exact hCyc3 _ _ _
        have hEarM' : earsMatchCore Kp false sh ears (sk.ears.toList.map (·.1)) = true := by rwa [← hSigLen]
        obtain ⟨skShift, hAl, hTipS, hCoreS⟩ := hMkAlign D hT ha0 hm30 hd3 hc1 hc2 hK B hBL s0 corePos ears hCp0 hCpLt hVertAll hEarsLen hEarsND hEarsLt hEdgeSpec zBij sig hSigLen hMatch hF hSigLt3 hEarM' pk hPEq hDDD0
        exact ⟨false, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, hAl, hTipS, hCoreS⟩
      · -- `mir = true`: reflect `D` to `D':= reflectCover D`.
        let D' := reflectCover D
        let hT' := reflectCover_residualTarget D hT
        let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
        let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
        have hc1' : singlePocketCount D' = c1 := (reflectCover_singlePocketCount D).trans hc1
        have hc2' : doublePocketCount D' = 0 := (reflectCover_doublePocketCount D).trans hc2
        have hF' : (dddFaces D').card = f := (reflectCover_dddFaces_card D).trans hF
        obtain ⟨sh0, _, hRevRing⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 hBnd hK
        obtain ⟨B', hB'L0, hB'V⟩ := reflectD3BaseCycle_gen D hT hm30 hd3 B
        have hB'L : B'.C.length = Kp := hB'L0.trans hBL
        let revIdx (i : Fin B.C.length) : Fin B.C.length := ⟨(B.C.length - 1 - i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
        let s0' := (sh0 + K - (s0 + K - 1) % K) % K
        let corePos' (u : Fin Kp) : Nat := (K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩) % K
        let ears' : List Nat := (ears.map fun r => (Kp + Kp - 2 - r) % Kp).reverse
        let zBij' : Fin 3 ≃ {v : Fin D'.m // v ∈ DeepSites D'} :=
          zBij.trans (Equiv.subtypeEquivRight fun _ => by rw [reflectCover_DeepSites])
        have hRevR (j : Nat) (hj : j < K) :
            canonicalDihedralRing D' hT' ha0' hK' s0' false ⟨j, hj⟩ =
              canonicalDihedralRing D hT ha0 hK s0 false ⟨(K - 1 - j) % K, Nat.mod_lt _ hKPos⟩ := by
          rw [hRevRing (s0 + K - 1) ⟨j, hj⟩]; unfold canonicalDihedralRing dihedralShellRing
          have hIdxEq : dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) (s0 + K - 1) true ⟨j, hj⟩ =
              ⟨(s0 + (K - 1 - j)) % K, Nat.mod_lt _ hKPos⟩ := by
            apply Fin.ext; dsimp [dihedralShellIdx]
            have hDiv := Nat.div_add_mod s0 K; rw [Nat.mul_comm] at hDiv
            have h1 : (s0 + K - 1) % K = (s0 % K + K - 1) % K := by
              rw [show s0 + K - 1 = (s0 % K + K - 1) + (s0 / K) * K by omega, Nat.add_mul_mod_self_right]
            rw [h1]; by_cases c0 : s0 % K = 0
            · rw [c0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K), show K - 1 + K - j = (K - 1 - j) + K by omega, Nat.add_mod_right, show s0 + (K - 1 - j) = (K - 1 - j) + (s0 / K) * K by omega, Nat.add_mul_mod_self_right]
            · rw [show s0 % K + K - 1 = (s0 % K - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s0 % K - 1 < K), show s0 % K - 1 + K - j = s0 % K + (K - 1 - j) by omega, show s0 + (K - 1 - j) = (s0 % K + (K - 1 - j)) + (s0 / K) * K by omega, Nat.add_mul_mod_self_right]
          dsimp only; rw [hIdxEq]
          congr 1; apply Fin.ext; dsimp [dihedralShellIdx]; rw [Nat.add_mod_mod]
        -- Shift `s0'` so `corePos' 0 = 0`.
        let off0 := corePos' ⟨0, hKpPos⟩
        let s0'' := (s0' + off0) % K
        let corePos'' (u : Fin Kp) : Nat := (corePos' u + K - off0) % K
        have hCp'Lt (u : Fin Kp) : corePos' u < K := Nat.mod_lt _ hKPos
        have hCp''Lt (u : Fin Kp) : corePos'' u < K := Nat.mod_lt _ hKPos
        have hCp''0 : corePos'' ⟨0, hKpPos⟩ = 0 := by dsimp [corePos'', off0]; rw [show corePos' ⟨0, hKpPos⟩ + K - corePos' ⟨0, hKpPos⟩ = K by have := hCp'Lt ⟨0, hKpPos⟩; omega, Nat.mod_self]
        have hVert'' (u : Fin Kp) :
            canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨corePos'' u, hCp''Lt u⟩ =
              B'.C.vertex (u.cast hB'L.symm) := by
          have h1 : canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨corePos'' u, hCp''Lt u⟩ =
              canonicalDihedralRing D' hT' ha0' hK' s0' false ⟨corePos' u, hCp'Lt u⟩ := by
            rw [cRing_eq_shellRing_shift D' hT' ha0' hK' s0'' _ _, cRing_eq_shellRing_shift D' hT' ha0' hK' s0' _ _]
            congr 1; apply Fin.ext; dsimp [Fin.val_cast, s0'', corePos'']
            calc ((s0' + off0) % K + (corePos' u + K - off0) % K) % K
                = (s0' + off0 + (corePos' u + K - off0)) % K := by simp only [Nat.add_mod, Nat.mod_mod]
              _ = ((s0' + corePos' u) + K) % K := by congr 1; have := hCp'Lt ⟨0, hKpPos⟩; omega
              _ = (s0' + corePos' u) % K := Nat.add_mod_right _ _
          have hBV (u : Fin Kp) : B'.C.vertex (u.cast hB'L.symm) = B.C.vertex (revIdx (u.cast hBL.symm)) :=
            (hB'V (u.cast hBL.symm)).1
          rw [h1, hRevR (corePos' u) (hCp'Lt u), hBV u]
          have hK1 : (K - 1 - corePos' u) % K = corePos ⟨Kp - 1 - u.val, by omega⟩ := by
            dsimp [corePos']
            rw [Nat.mod_eq_of_lt (by omega : K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ < K),
                Nat.mod_eq_of_lt (by have := hCpLt ⟨Kp - 1 - u.val, by omega⟩; omega)]
            have := hCpLt ⟨Kp - 1 - u.val, by omega⟩
            rw [show K - 1 - (K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩) = corePos ⟨Kp - 1 - u.val, by omega⟩ by omega]
          have hR := hVertAll ⟨Kp - 1 - u.val, by omega⟩
          rw [show (⟨(K - 1 - corePos' u) % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨corePos ⟨Kp - 1 - u.val, by omega⟩, hCpLt _⟩ from Fin.ext hK1, hR]
          congr 1; exact Fin.ext (by dsimp [revIdx]; rw [hBL, Nat.mod_eq_of_lt (by omega : Kp - 1 - u.val < Kp)])
        have hPure' : pureShellSites D' = pureShellSites D := by
          ext s; simp only [pureShellSites, Finset.mem_filter]
          rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_ShellSites, reflectCover_DeepSites]
          have hEqA (v : Fin D.m) : VoronoiAdjacent D'.center s v ↔ VoronoiAdjacent D.center s v := by
            rw [← mem_neighbors, ← mem_neighbors, reflectCover_neighbors]
          simp only [hEqA]; rfl
        have hEdge'' (u : Fin Kp) :
            let nextC := if h : u.val + 1 < Kp then corePos'' ⟨u.val + 1, h⟩ else K
            (u.val ∈ ears' → nextC = corePos'' u + 2 ∧
              canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨(corePos'' u + 1) % K, Nat.mod_lt _ hKPos⟩ ∈ pureShellSites D' ∧
              ∃ fEar : D'.Face, dirE fEar =
                {(B'.C.vertex (u.cast hB'L.symm), canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨(corePos'' u + 1) % K, Nat.mod_lt _ hKPos⟩),
                 (canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨(corePos'' u + 1) % K, Nat.mod_lt _ hKPos⟩, B'.C.vertex (finRotate B'.C.length (u.cast hB'L.symm))),
                 (B'.C.vertex (finRotate B'.C.length (u.cast hB'L.symm)), B'.C.vertex (u.cast hB'L.symm))}) ∧
            (u.val ∉ ears' → nextC = corePos'' u + 1) := by
          have hRevEdge (r : Nat) (hr : r < Kp) : (Kp + Kp - 2 - r) % Kp =
              if r = Kp - 1 then Kp - 1 else Kp - 2 - r := by
            by_cases hL : r = Kp - 1
            · rw [ite_eq_left hL, hL, show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            · rw [ite_eq_right hL, show Kp + Kp - 2 - r = (Kp - 2 - r) + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hUIn : u.val ∈ ears' ↔ (Kp + Kp - 2 - u.val) % Kp ∈ ears := by
            simp only [ears', List.mem_reverse, List.mem_map]
            constructor
            · rintro ⟨r, hr, hEq⟩
              have hInv : (Kp + Kp - 2 - (Kp + Kp - 2 - r) % Kp) % Kp = r := by
                have := hEarsLt r hr; rw [hRevEdge r this]
                by_cases hL : r = Kp - 1
                · rw [ite_eq_left hL, hL, show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                · rw [ite_eq_right hL, show Kp + Kp - 2 - (Kp - 2 - r) = r + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]
              rw [← hEq, hInv]; exact hr
            · intro h; refine ⟨(Kp + Kp - 2 - u.val) % Kp, h, ?_⟩
              rw [hRevEdge u.val u.isLt]
              by_cases hL : u.val = Kp - 1
              · rw [ite_eq_left hL, hL, show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              · rw [ite_eq_right hL, show Kp + Kp - 2 - (Kp - 2 - u.val) = u.val + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          let w : Fin Kp := ⟨(Kp + Kp - 2 - u.val) % Kp, Nat.mod_lt _ hKpPos⟩
          have hWS : (w.val = Kp - 1 ∧ u.val = Kp - 1) ∨ (u.val + 1 < Kp ∧ w.val = Kp - 2 - u.val) := by
            have := hRevEdge u.val u.isLt; dsimp [w]; rw [this]
            by_cases hL : u.val = Kp - 1
            · rw [ite_eq_left hL]; exact Or.inl ⟨hL ▸ rfl, hL⟩
            · rw [ite_eq_right hL]; exact Or.inr ⟨by omega, rfl⟩
          have hOff0Val : off0 = K - 1 - corePos ⟨Kp - 1, by omega⟩ := by
            dsimp only [off0, corePos', Fin.val_zero]
            have hIdx : (⟨Kp - 1 - 0, by omega⟩ : Fin Kp) = ⟨Kp - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hIdx, Nat.mod_eq_of_lt (by have := hCpLt ⟨Kp - 1, by omega⟩; omega)]
          have hGapEq : (if h : u.val + 1 < Kp then corePos'' ⟨u.val + 1, h⟩ else K) =
              corePos'' u + (if w.val ∈ ears then 2 else 1) := by
            have hWSp := hEdgeSpec w
            have hGapW : (if h : w.val + 1 < Kp then corePos ⟨w.val + 1, h⟩ else K) = corePos w + (if w.val ∈ ears then 2 else 1) := by
              by_cases hw : w.val ∈ ears
              · rw [ite_eq_left hw]; exact (hWSp.1 hw).1
              · rw [ite_eq_right hw]; exact hWSp.2 hw
            rcases hWS with ⟨hwL, huL⟩ | ⟨hu1, hwE⟩
            · simp only [show ¬(u.val + 1 < Kp) by omega, ↓reduceDIte]
              have hW1 : (if h : w.val + 1 < Kp then corePos ⟨w.val + 1, h⟩ else K) = K := dite_eq_right (by omega)
              rw [hW1] at hGapW
              have hCW : corePos w = corePos ⟨Kp - 1, by omega⟩ := congrArg corePos (Fin.ext hwL)
              rw [hCW] at hGapW
              have hU0 : corePos ⟨Kp - 1 - u.val, by omega⟩ = 0 := by
                have : (⟨Kp - 1 - u.val, by omega⟩ : Fin Kp) = ⟨0, hKpPos⟩ := Fin.ext (by dsimp only; omega)
                rw [this, hCp0]
              dsimp [corePos'', corePos']; rw [hU0, Nat.sub_zero, hOff0Val]
              have := hCpLt ⟨Kp - 1, by omega⟩
              rw [show K - 1 = (K - 1) by rfl, Nat.mod_eq_of_lt (by omega : K - 1 < K),
                  show K - 1 + K - (K - 1 - corePos ⟨Kp - 1, by omega⟩) = corePos ⟨Kp - 1, by omega⟩ + K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt this]; omega
            · simp only [hu1, ↓reduceDIte]
              have hw1 : w.val + 1 < Kp := by omega
              simp only [hw1, ↓reduceDIte] at hGapW
              have hCW1 : corePos ⟨w.val + 1, hw1⟩ = corePos ⟨Kp - 1 - u.val, by omega⟩ :=
                congrArg corePos (Fin.ext (by dsimp only; omega))
              have hCW2 : corePos w = corePos ⟨Kp - 1 - (u.val + 1), by omega⟩ :=
                congrArg corePos (Fin.ext (by dsimp only; omega))
              rw [hCW1, hCW2] at hGapW
              have hLe1 : corePos ⟨Kp - 1, by omega⟩ ≥ corePos ⟨Kp - 1 - u.val, by omega⟩ :=
                if he : Kp - 1 - u.val = Kp - 1 then by simp [he] else (hCpMono _ _ (by dsimp only; omega)).le
              have hLe2 : corePos ⟨Kp - 1 - u.val, by omega⟩ < corePos ⟨Kp - 1 - (u.val + 1), by omega⟩ ∨ True := Or.inr trivial
              have hCpA := hCpLt ⟨Kp - 1 - u.val, by omega⟩
              have hCpB := hCpLt ⟨Kp - 1 - (u.val + 1), by omega⟩
              have hCpL := hCpLt ⟨Kp - 1, by omega⟩
              have hM1 : corePos'' u = corePos ⟨Kp - 1, by omega⟩ - corePos ⟨Kp - 1 - u.val, by omega⟩ := by
                have hCpU : corePos' u = K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ := Nat.mod_eq_of_lt (by omega)
                change (corePos' u + K - off0) % K = _
                rw [hCpU, hOff0Val,
                  show K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ + K - (K - 1 - corePos ⟨Kp - 1, by omega⟩) =
                    (corePos ⟨Kp - 1, by omega⟩ - corePos ⟨Kp - 1 - u.val, by omega⟩) + K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hM2 : corePos'' ⟨u.val + 1, hu1⟩ = corePos ⟨Kp - 1, by omega⟩ - corePos ⟨Kp - 1 - (u.val + 1), by omega⟩ := by
                have hLe3 : corePos ⟨Kp - 1 - (u.val + 1), by omega⟩ ≤ corePos ⟨Kp - 1, by omega⟩ :=
                  if he : Kp - 1 - (u.val + 1) = Kp - 1 then by simp [he] else (hCpMono _ _ (by dsimp only; omega)).le
                have hSubLt (x : Nat) : K - 1 - x < K := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hKPos Nat.one_pos)
                have hRevSub (a b : Nat) (hab : a ≤ b) (hb : b < K) : K - 1 - a + K - (K - 1 - b) = (b - a) + K := by omega
                have hCpU1 : corePos' ⟨u.val + 1, hu1⟩ = K - 1 - corePos ⟨Kp - 1 - (u.val + 1), by omega⟩ := Nat.mod_eq_of_lt (hSubLt _)
                change (corePos' ⟨u.val + 1, hu1⟩ + K - off0) % K = _
                rw [hCpU1, hOff0Val, hRevSub _ _ hLe3 hCpL,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCpL)]
              rw [hM1, hM2]; omega
          refine ⟨fun hIn => ?_, fun hNot => by
            have hNW : w.val ∉ ears := mt hUIn.mpr hNot
            rwa [ite_eq_right hNW] at hGapEq⟩
          have hWIn : w.val ∈ ears := hUIn.mp hIn
          rw [ite_eq_left hWIn] at hGapEq
          have hWSp := (hEdgeSpec w).1 hWIn
          obtain ⟨fW, hfWD⟩ := hWSp.2.2
          have hS0Eq : canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨(corePos'' u + 1) % K, Nat.mod_lt _ hKPos⟩ =
              canonicalDihedralRing D hT ha0 hK s0 false ⟨(corePos w + 1) % K, Nat.mod_lt _ hKPos⟩ := by
            have h1 : canonicalDihedralRing D' hT' ha0' hK' s0'' false ⟨(corePos'' u + 1) % K, Nat.mod_lt _ hKPos⟩ =
                canonicalDihedralRing D' hT' ha0' hK' s0' false ⟨(corePos' u + 1) % K, Nat.mod_lt _ hKPos⟩ := by
              rw [cRing_eq_shellRing_shift D' hT' ha0' hK' s0'' _ _, cRing_eq_shellRing_shift D' hT' ha0' hK' s0' _ _]
              congr 1; apply Fin.ext; dsimp [Fin.val_cast, s0'', corePos'']
              calc ((s0' + off0) % K + ((corePos' u + K - off0) % K + 1) % K) % K
                  = (s0' + off0 + (corePos' u + K - off0 + 1)) % K := by
                      have hStep : ((s0' + off0) % K + ((corePos' u + K - off0) % K + 1) % K) % K =
                          ((s0' + off0) + ((corePos' u + K - off0) + 1)) % K := by simp only [Nat.add_mod, Nat.mod_mod]
                      rw [hStep, Nat.add_assoc]
                _ = ((s0' + (corePos' u + 1)) + K) % K := by congr 1; have := hCp'Lt ⟨0, hKpPos⟩; omega
                _ = (s0' + (corePos' u + 1)) % K := Nat.add_mod_right _ _
                _ = (s0' + (corePos' u + 1) % K) % K := (Nat.add_mod_mod _ _ _).symm
            rw [h1, hRevR ((corePos' u + 1) % K) (Nat.mod_lt _ hKPos)]
            congr 1; apply Fin.ext; dsimp only
            have hW1Eq : corePos w + 1 = (K - 1 - (corePos' u + 1) % K) % K := by
              have hP1 := hWSp.1
              have hCW := hCpLt w
              have hM1 : (corePos' u + 1) % K = (K - 1 - (corePos w + 1)) % K := by
                rcases hWS with ⟨hwL, huL⟩ | ⟨hu1, hwE⟩
                · have hCW' : corePos w = corePos ⟨Kp - 1, by omega⟩ := congrArg corePos (Fin.ext hwL)
                  have hU0 : corePos ⟨Kp - 1 - u.val, by omega⟩ = 0 := by
                    have : (⟨Kp - 1 - u.val, by omega⟩ : Fin Kp) = ⟨0, hKpPos⟩ := Fin.ext (by dsimp only; omega)
                    rw [this, hCp0]
                  have hW1 : (if h : w.val + 1 < Kp then corePos ⟨w.val + 1, h⟩ else K) = K := dite_eq_right (by omega)
                  rw [hW1] at hP1
                  have hEqCp : corePos' u = K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ := Nat.mod_eq_of_lt (by omega)
                  rw [hEqCp, hU0, Nat.sub_zero, show K - 1 + 1 = K by omega, Nat.mod_self, show K - 1 - (corePos w + 1) = 0 by omega, Nat.zero_mod]
                · have hw1 : w.val + 1 < Kp := by omega
                  simp only [hw1, ↓reduceDIte] at hP1
                  have hCW1 : corePos ⟨w.val + 1, hw1⟩ = corePos ⟨Kp - 1 - u.val, by omega⟩ := congrArg corePos (Fin.ext (by dsimp only; omega))
                  rw [hCW1] at hP1
                  have hCpA := hCpLt ⟨Kp - 1 - u.val, by omega⟩
                  have hEqCp : corePos' u = K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ := Nat.mod_eq_of_lt (by omega)
                  rw [hEqCp,
                    show K - 1 - corePos ⟨Kp - 1 - u.val, by omega⟩ + 1 = K - 1 - (corePos w + 1) by omega,
                    Nat.mod_eq_of_lt (by omega : K - 1 - (corePos w + 1) < K)]
              have hLt2 : corePos w + 1 < K := by split_ifs at hP1 with h <;> [(have := hCpLt ⟨w.val + 1, h⟩; omega); omega]
              rw [hM1, Nat.mod_eq_of_lt (by omega : K - 1 - (corePos w + 1) < K),
                  show K - 1 - (K - 1 - (corePos w + 1)) = corePos w + 1 by omega, Nat.mod_eq_of_lt hLt2]
            have hLt2 : corePos w + 1 < K := by
              have hP1 := hWSp.1; split_ifs at hP1 with h <;> [(have := hCpLt ⟨w.val + 1, h⟩; omega); omega]
            rw [Nat.mod_eq_of_lt hLt2]; exact hW1Eq.symm
          have hB'U : B'.C.vertex (u.cast hB'L.symm) = B.C.vertex (finRotate B.C.length (w.cast hBL.symm)) := by
            have hBV : B'.C.vertex (u.cast hB'L.symm) = B.C.vertex (revIdx (u.cast hBL.symm)) := (hB'V (u.cast hBL.symm)).1
            rw [hBV]; congr 1; apply Fin.ext
            rw [finRotate_val]; dsimp [revIdx, w]; rw [hBL]
            rcases hWS with ⟨hwL, huL⟩ | ⟨hu1, hwE⟩
            · rw [huL, Nat.mod_eq_of_lt (by omega : Kp - 1 - (Kp - 1) < Kp),
                  show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega : Kp - 1 < Kp),
                  show Kp - 1 + 1 = Kp by omega, Nat.mod_self, Nat.sub_self]
            · rw [Nat.mod_eq_of_lt (by omega : Kp - 1 - u.val < Kp),
                  show Kp + Kp - 2 - u.val = (Kp - 2 - u.val) + Kp by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : Kp - 2 - u.val < Kp),
                  show Kp - 2 - u.val + 1 = Kp - 1 - u.val by omega, Nat.mod_eq_of_lt (by omega)]
          have hB'N : B'.C.vertex (finRotate B'.C.length (u.cast hB'L.symm)) = B.C.vertex (w.cast hBL.symm) := by
            have hRot : finRotate B'.C.length (u.cast hB'L.symm) = (⟨(u.val + 1) % Kp, Nat.mod_lt _ hKpPos⟩ : Fin Kp).cast hB'L.symm :=
              Fin.ext (by rw [finRotate_val]; dsimp; rw [hB'L])
            rw [hRot]
            exact (hB'V ((⟨(u.val + 1) % Kp, Nat.mod_lt _ hKpPos⟩ : Fin Kp).cast hBL.symm)).1.trans (by
              congr 1; apply Fin.ext; dsimp [revIdx, w]; rw [hBL]
              rcases hWS with ⟨hwL, huL⟩ | ⟨hu1, hwE⟩
              · rw [huL, show Kp - 1 + 1 = Kp by omega, Nat.mod_self, Nat.sub_zero,
                    show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              · rw [Nat.mod_eq_of_lt hu1, show Kp - 1 - (u.val + 1) = Kp - 2 - u.val by omega,
                    show Kp + Kp - 2 - u.val = (Kp - 2 - u.val) + Kp by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : Kp - 2 - u.val < Kp)])
          refine ⟨hGapEq, by rw [hS0Eq, hPure']; exact hWSp.2.1, reflectFaceEquiv D fW, ?_⟩
          rw [hS0Eq, hB'U, hB'N]
          ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro he; have hr := reflectCover_dirE_symm he
            rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D fW) = fW from rfl, hfWD] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with h | h | h
            · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
            · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          · intro he; rcases he with rfl | rfl | rfl <;>
              exact reflectCover_directedEdge_swap D fW (by change _ ∈ dirE fW; rw [hfWD]; simp)
        have hMatch' (u : Fin Kp) :
            let stU := B'.st (u.cast hB'L.symm); let (zU, eU) := (d3RevSig sig).getD u.val default
            stU.vR = (zBij' ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
          have hG : (d3RevSig sig).getD u.val default =
              ((sig.getD ((Kp - 1 - u.val + Kp - 1) % Kp) default).1,
               ((sig.getD (Kp - 1 - u.val) default).2.toList.reverse.map Prod.swap).toArray) := by
            simp [d3RevSig, hSigLen, u.isLt, Nat.mod_eq_of_lt (show Kp - 1 - u.val < Kp by omega)]
          rw [hG]; let i : Fin Kp := ⟨Kp - 1 - u.val, by omega⟩
          let iP : Fin Kp := ⟨(i.val + Kp - 1) % Kp, Nat.mod_lt _ hKpPos⟩
          have hMi := hMatch i; have hMp := hMatch iP
          have hIeq : (⟨(B.C.length - 1 - (u.cast hBL.symm).val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = i.cast hBL.symm :=
            Fin.ext (by dsimp [i]; rw [hBL, Nat.mod_eq_of_lt (show Kp - 1 - u.val < Kp by omega)])
          have hSt := hB'V (u.cast hBL.symm)
          have hVR' : (B'.st (u.cast hB'L.symm)).vR = (B.st (iP.cast hBL.symm)).vR := by
            have h1 := hSt.2.1; rw [hIeq] at h1
            have h2 := B.hVRL (iP.cast hBL.symm)
            rw [show finRotate B.C.length (iP.cast hBL.symm) = i.cast hBL.symm from
              Fin.ext (by rw [finRotate_val]; dsimp [iP]; rw [hBL]; exact prev_next_mod hKpPos i.isLt)] at h2
            exact h1.trans h2.symm
          have hStF : (B'.st (u.cast hB'L.symm)).ddsF = ((B.st (i.cast hBL.symm)).ddsF.reverse.map (reflectFaceEquiv D)) := by
            have h1 := hSt.2.2.1; rwa [hIeq] at h1
          have hStV : (B'.st (u.cast hB'L.symm)).ddsV = (B.st (i.cast hBL.symm)).ddsV.reverse := by
            have h1 := hSt.2.2.2; rwa [hIeq] at h1
          rcases hGi : sig.getD i.val default with ⟨zi, ei⟩; rcases hGp : sig.getD iP.val default with ⟨zp, ep⟩
          rw [hGi] at hMi; rw [hGp] at hMp; dsimp only at hMi hMp ⊢
          have hFLen' : (B'.st (u.cast hB'L.symm)).ddsF.length = ei.size := by rw [hStF, List.length_map, List.length_reverse]; exact hMi.2.1
          refine ⟨hVR'.trans hMp.1, by simpa using hFLen', fun j hj => ?_⟩
          have hjE : j < ei.size := by rw [← hFLen']; exact hj
          let r0 := ei.size - 1 - j; have hr0 : r0 < ei.size := by omega
          have hPair := hMi.2.2 r0 (by rw [hMi.2.1]; exact hr0)
          have hGetJ : ((ei.toList.reverse.map Prod.swap).toArray.getD j default) = ((ei.getD r0 default).2, (ei.getD r0 default).1) := by
            rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem (by simp; exact hjE)]
            simp only [Option.getD_some, List.getElem_map, List.getElem_reverse, Array.getElem_toList]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr0, Option.getD_some]; rfl
          rw [hGetJ]
          have hLenV : (B.st (i.cast hBL.symm)).ddsV.length = ei.size + 1 := by rw [(B.st _).hLen]; exact congrArg (· + 1) hMi.2.1
          have hV1 : (B'.st (u.cast hB'L.symm)).ddsV[j + 1]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast hBL.symm)).ddsV[r0]'(by omega) := by simp only [hStV, List.getElem_reverse]; congr 1; omega
          have hV2 : (B'.st (u.cast hB'L.symm)).ddsV[j]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast hBL.symm)).ddsV[r0 + 1]'(by omega) := by simp only [hStV, List.getElem_reverse]; congr 1; omega
          exact ⟨hV1.trans hPair.2, hV2.trans hPair.1⟩
        have hDDD' : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D'.m // v ∈ DeepSites D'} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij'
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D'.Face, g ∈ dddFaces D' ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
          have hf1 : f = 1 := hDddSz.symm.trans h1
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 h1
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 3 ∨ pk = 4 ∨ pk = 5 := by rw [hf1] at hPkM; simpa using hPkM
          have hZ k (hk : k < 3) := hZPermOk D' zBij' pk k hk
          have hgM' : reflectFaceEquiv D g ∈ dddFaces D' := by rw [reflectCover_dddFaces_eq]; exact Finset.mem_image_of_mem _ hgM
          have hgD' : dirE (reflectFaceEquiv D g) = {((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} := by
            ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro he; have hr := reflectCover_dirE_symm he
              rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D g) = g from rfl, hgD] at hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with h | h | h
              · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            · intro he; rcases he with rfl | rfl | rfl <;>
                exact reflectCover_directedEdge_swap D g (by change _ ∈ dirE g; rw [hgD]; simp)
          refine ⟨reflectFaceEquiv D g, hgM', ?_⟩; rw [hgD']
          let z k := ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij') ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
          have hZEq : ∀ (k : Nat) (hk : k < 3), z (d3Perm3 pk k) = (zBij ⟨k, hk⟩).val := fun k hk => hZ k hk
          rcases hPk with rfl | rfl | rfl
          · have h0 : z 2 = (zBij 0).val := hZEq 0 (by decide)
            have h1 : z 1 = (zBij 1).val := hZEq 1 (by decide)
            have h2 : z 0 = (zBij 2).val := hZEq 2 (by decide)
            change ({((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} : Finset _) = {(z 0, z 1), (z 1, z 2), (z 2, z 0)}
            rw [h0, h1, h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
          · have h0 : z 0 = (zBij 0).val := hZEq 0 (by decide)
            have h1 : z 2 = (zBij 1).val := hZEq 1 (by decide)
            have h2 : z 1 = (zBij 2).val := hZEq 2 (by decide)
            change ({((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} : Finset _) = {(z 0, z 1), (z 1, z 2), (z 2, z 0)}
            rw [h0, h1, h2]
          · have h0 : z 1 = (zBij 0).val := hZEq 0 (by decide)
            have h1 : z 0 = (zBij 1).val := hZEq 1 (by decide)
            have h2 : z 2 = (zBij 2).val := hZEq 2 (by decide)
            change ({((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} : Finset _) = {(z 0, z 1), (z 1, z 2), (z 2, z 0)}
            rw [h0, h1, h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        have hEarM' : earsMatchCore Kp false sh ears' (sk.ears.toList.map (·.1)) = true := by
          unfold earsMatchCore at hEarM ⊢
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, Bool.false_eq_true, ↓reduceIte] at hEarM ⊢
          refine ⟨by simpa [ears'] using hEarM.1, fun x hx => ?_⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          simp only [ears', List.mem_reverse, List.mem_map] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr
          exact hEarM.2 _ (List.mem_map.mpr ⟨r0, hr0, by rw [hSigLen]⟩)
        have hEarsND' : ears'.Nodup := by
          refine List.nodup_reverse.mpr (hEarsND.map_on fun a ha b hb he => ?_)
          have h1 := hEarsLt a ha; have h2 := hEarsLt b hb
          have hRev (r : Nat) (hr : r < Kp) : (Kp + Kp - 2 - (Kp + Kp - 2 - r) % Kp) % Kp = r := by
            by_cases hL : r = Kp - 1
            · rw [hL, show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega : Kp - 1 < Kp),
                  show Kp + Kp - 2 - (Kp - 1) = Kp - 1 by omega, Nat.mod_eq_of_lt (by omega : Kp - 1 < Kp)]
            · rw [show Kp + Kp - 2 - r = (Kp - 2 - r) + Kp by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : Kp - 2 - r < Kp),
                  show Kp + Kp - 2 - (Kp - 2 - r) = r + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          have := congrArg (fun x => (Kp + Kp - 2 - x) % Kp) he
          rwa [hRev a h1, hRev b h2] at this
        obtain ⟨skShift, hAl, hTipS, hCoreS⟩ := hMkAlign D' hT' ha0' (by cases D; exact hm30) ((reflectCover_deepCount D).trans hd3) hc1' hc2' hK' B' hB'L s0'' corePos'' ears' hCp''0 hCp''Lt hVert'' (by simpa [ears'] using hEarsLen) hEarsND' (fun r hr => by simp only [ears', List.mem_reverse, List.mem_map] at hr; obtain ⟨r0, _, rfl⟩ := hr; exact Nat.mod_lt _ hKpPos) hEdge'' zBij' (d3RevSig sig) (by simp [d3RevSig, hSigLen]) hMatch' hF' (d3RevSig_lt3 hSigLt3) hEarM' pk hPEq hDDD'
        exact ⟨true, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, hAl, hTipS, hCoreS⟩

/-! ### Section 4: Unified `c2 = 1, c1 = 0` `D3CapGeomAlign` Producer (`md[22, 69]`) -/

set_option maxHeartbeats 800000 in
/-- **Unified `c2 = 1, c1 = 0` `D3CapGeomAlign` Producer** (closing `md[22, 69]`). -/
theorem d3_cap_geomAlign_of_cover_peeled {sis : List Nat} {f K : Nat} {excl : List (List Nat)}
    (hCat : (checkCyclicDPCoversCoreEarSigs sis f 0 K (enumD3F0CoreTups K excl) = true ∧ f = 0) ∨
            (checkCyclicDPCoversCoreEarSigs sis f 0 K (enumD3F1CoreTups K excl) = true ∧ f = 1))
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (hClean : oooBoundaryEdges D = ∅)
    (hKFull : shellCount D = K + 2) (hF : (dddFaces D).card = f)
    (hInExcl : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hKF' : shellCount D' = K + 2 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hKFull else by dsimp only [D']; rw [ite_eq_right h]; exact hKFull
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
        (shift capIdx diag : Nat),
        si ∈ sis ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : K = sk.K) (hWF : checkSkel301D3WF sk 3 = true)
          (_hEarsE : sk.ears = #[]) (_hCapLt : capIdx < sk.K) (_hDiag : diag = 0 ∨ diag = 1),
          Nonempty (DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CapGeomAlign D' hT' ha0' sk (by rw [← hKK]; exact hKF') shift capIdx diag hWF) := by
  classical
  let B0 := extractD3BaseCycle D hT hm30 hd3
  have hPure2 : (pureShellSites D).card = 2 := by
    have := pureShell_pocket_conservation_of_cover D hT hm30; omega
  have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
    ext s; simp only [Finset.mem_sdiff]
    exact ⟨fun hs => ⟨(Finset.mem_filter.mp hs).1, fun hp =>
      let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; (Finset.mem_filter.mp hp).2 z hz ha⟩,
      fun ⟨hsS, hnp⟩ => by
        by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩)⟩
  have hB0L : B0.C.length = K := by
    have := congrArg Finset.card B0.hImgDS
    rw [Finset.card_image_of_injective _ B0.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hDSEq, Finset.card_sdiff_of_subset (by intro x hx; exact (Finset.mem_filter.mp hx).1), ShellSites_card, hKFull, hPure2] at this
    omega
  have hK4 : 4 ≤ K := by have := B0.hGe4; omega
  have hKPos : 0 < K := by omega
  have hMPos : 0 < K + 2 := by omega
  obtain ⟨B, hBL, _, zBij, sig, hSigLen, _, hMatch, hCase⟩ :=
    d3_base_extract_coreSig D hT hm30 hd3 B0 hB0L hInExcl
  have hSigIn : sig ∈ (if f = 0 then enumD3F0CoreTups K excl else enumD3F1CoreTups K excl) := by
    rcases hCat with ⟨_, hf0⟩ | ⟨_, hf1⟩
    · rw [ite_eq_left hf0]; exact (hCase.resolve_right fun h => by omega).2
    · rw [ite_eq_right (by omega)]; exact (hCase.resolve_left fun h => by omega).2.1
  have hOk' : checkCyclicDPCoversCoreEarSigs sis f 0 K (if f = 0 then enumD3F0CoreTups K excl else enumD3F1CoreTups K excl) = true := by
    rcases hCat with ⟨ho, hf0⟩ | ⟨ho, hf1⟩ <;> [rwa [ite_eq_left hf0]; rwa [ite_eq_right (by omega)]]
  unfold checkCyclicDPCoversCoreEarSigs at hOk'
  have hAny := List.any_eq_true.mp (List.all_eq_true.mp hOk' (sig, []) (List.mem_flatMap.mpr ⟨sig, hSigIn, by simp [addEarsCore]⟩))
  obtain ⟨⟨md, sk⟩, hMemCat, hSkM⟩ := hAny
  obtain ⟨si, hSiMem, hInSi⟩ := List.mem_flatMap.mp hMemCat
  have hSiLt : si < cyclicDPAllPayloads.size := by
    by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hInSi; simp at hInSi
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some] at hInSi
  cases hDec : (cyclicDPAllPayloads[si]'hSiLt).decode with
  | none => rw [hDec, Option.bind_none] at hInSi; simp at hInSi
  | some data =>
    rw [hDec, Option.bind_some] at hInSi
    cases hCert : decodeK301FullCert data with
    | none => rw [hCert] at hInSi; simp at hInSi
    | some cert =>
      rw [hCert] at hInSi
      obtain ⟨sk', hSkMem, hPair⟩ := List.mem_map.mp hInSi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨skIdx, hSkLt, rfl⟩ := List.getElem_of_mem hSkMem
      have hWF0 := checkSkel301D3WF_of_mem_cyclicDP hSiLt hDec hCert hSkLt
      set sk := cert.skels[skIdx]'hSkLt
      unfold checkSkelMatchesCoreEarSig at hSkM
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hSkM
      rcases hSkM with ⟨⟨⟨⟨⟨⟨_, hdSk⟩, hKpSk⟩, hKSk⟩, hEarSz⟩, hDddSz⟩, sh, hShLt, hDirOr⟩
      have hKK : K = sk.K := by
        have hKE : sk.K = K + 0 := by simpa [sk, hEarSz, hSigLen] using hKSk
        omega
      have hKpK : sk.Kp = sk.K := by
        have hKP : sk.Kp = K := by simpa [sk, hSigLen] using hKpSk
        have hKE : sk.K = K + 0 := by simpa [sk, hEarSz, hSigLen] using hKSk
        omega
      have hEarsE : sk.ears = #[] := Array.eq_empty_of_size_eq_zero hEarSz
      have hWF3 : checkSkel301D3WF sk 3 = true := by
        unfold checkSkel301D3WF at hWF0 ⊢
        dsimp only at hWF0 ⊢
        cases hm : (cert.modeId == 1 || cert.modeId == 3)
        · simp [hm] at hWF0
        · rw [hm] at hWF0; simpa only [show (3 == 1 || 3 == 3) = true from rfl] using hWF0
      let P3 := skel301D3Props_of_wf hWF3
      have hI2fId (u : Nat) (hu : u < sk.K) : sk.i2f.getD u 0 = u := by
        have hGe : ∀ m < sk.Kp, m ≤ sk.i2f.getD m 0 := fun m hm => by
          induction m with | zero => exact Nat.zero_le _ | succ m ih => have := ih (by omega); have := P3.hI2fMono m (m + 1) (by omega) hm; omega
        have hLe : ∀ d m, m + d < sk.Kp → sk.i2f.getD m 0 + d < sk.K := fun d => by
          induction d with | zero => intro m hm; simpa using P3.hI2fLt m hm | succ d ih => intro m hm; have := ih (m + 1) (by omega); have := P3.hI2fMono m (m + 1) (by omega) (by omega); omega
        have := hGe u (by omega); have := hLe (sk.Kp - 1 - u) u (by omega); omega
      -- Extract cap geometry from `PartitionTree.D3Align.d3CapGeomAlign_of_cover`.
      obtain ⟨Bc, hBcL, shiftC, capIdxC, diagC, hCapLtC, hDiagC, capA, capB, hCapNe, hRingIdxC, hCapDirC⟩ :=
        d3CapGeomAlign_of_cover D hT ha0 hm30 hd3 hc1 hc2 hClean sk (hKK ▸ hKFull) hWF3 hEarsE
      -- `Bc` and `B` cover the exact same `deepShellSites D` cycle, so `Bc` is a shift of `B`.
      have hOffEx : ∃ off : Nat, off < K ∧
          ∀ u : Fin K, Bc.C.vertex (u.cast (hBcL.trans hKK.symm).symm) =
            B.C.vertex ⟨(off + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := by
        have hm : Bc.C.vertex ⟨0, Bc.C.length_pos⟩ ∈ Finset.univ.image B.C.vertex := by
          rw [B.hImgDS, ← Bc.hImgDS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨offF, _, hOff⟩ := Finset.mem_image.mp hm
        refine ⟨offF.val, hBL ▸ offF.isLt, fun u => ?_⟩
        rcases u with ⟨u, hu⟩
        induction u with
        | zero =>
          exact hOff.symm.trans (congrArg B.C.vertex (Fin.ext (by
            change offF.val = (offF.val + 0) % B.C.length
            rw [Nat.add_zero, Nat.mod_eq_of_lt offF.isLt])))
        | succ m ih =>
          have hPrev := ih (by omega)
          have hE1 : (Bc.C.vertex ⟨m, by omega⟩, Bc.C.vertex ⟨m + 1, by omega⟩) ∈ deepRingEdges D := by
            have := Bc.C.edge_mem ⟨m, by omega⟩
            rwa [show finRotate Bc.C.length ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ from
              Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at this
          have hE2 : (B.C.vertex ⟨(offF.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩,
              B.C.vertex ⟨(offF.val + (m + 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∈ deepRingEdges D := by
            have := B.C.edge_mem ⟨(offF.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
            rwa [show finRotate B.C.length ⟨(offF.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ =
              ⟨(offF.val + (m + 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ from
              Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])] at this
          rw [show Bc.C.vertex ⟨m, by omega⟩ = B.C.vertex ⟨(offF.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ from hPrev] at hE1
          have hOut := (B.st ⟨(offF.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).out_eq
          have hm1 : (_, _) ∈ outgoing (deepRingEdges D) _ := Finset.mem_filter.mpr ⟨hE1, rfl⟩
          have hm2 : (_, _) ∈ outgoing (deepRingEdges D) _ := Finset.mem_filter.mpr ⟨hE2, rfl⟩
          rw [hOut, Finset.mem_singleton] at hm1 hm2
          exact (congrArg Prod.snd (hm1.trans hm2.symm))
      obtain ⟨off, hOffLt, hBcB⟩ := hOffEx
      -- Helper: shift `cRing shiftC` and `capIdxC` so core index `u` maps to `Bc.C.vertex ((v0 + u) % K)`.
      have hShiftCap (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
          (hd30 : deepCount D0 = 3)
          (hKF0 : shellCount D0 = sk.K + 2) (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = sk.K)
          (sh0 cap0 d0 : Nat) (hCap0 : cap0 < sk.K) (hD0 : d0 = 0 ∨ d0 = 1)
          (cA cB : D0.Face) (hCNe : cA ≠ cB)
          (hRI0 : ∀ u : Fin sk.K, cRing D0 hT0 ha00 hKF0 sh0 ⟨if u.val ≤ cap0 then u.val else u.val + 2, by split_ifs <;> omega⟩ = B1.C.vertex (u.cast hB1L.symm))
          (hCD0 : let rAt j hj := cRing D0 hT0 ha00 hKF0 sh0 ⟨j, hj⟩
            let sI := rAt cap0 (by omega); let sA := rAt (cap0 + 1) (by omega); let sB := rAt (cap0 + 2) (by omega)
            let sN := rAt (if (cap0 + 1) % sk.K ≤ cap0 then (cap0 + 1) % sk.K else (cap0 + 1) % sk.K + 2) (by have := Nat.mod_lt (cap0 + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
            if d0 = 0 then dirE cA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE cB = {(sI, sA), (sA, sB), (sB, sI)}
            else dirE cA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE cB = {(sA, sB), (sB, sN), (sN, sA)})
          (v0 : Nat) (hv0 : v0 < sk.K) :
          let tN := if v0 ≤ cap0 then v0 else v0 + 2
          let sh1 := (sh0 + tN) % (sk.K + 2)
          let cap1 := (cap0 + sk.K - v0) % sk.K
          cap1 < sk.K ∧
          (∀ u : Fin sk.K, cRing D0 hT0 ha00 hKF0 sh1 ⟨if u.val ≤ cap1 then u.val else u.val + 2, by split_ifs <;> omega⟩ =
            B1.C.vertex ⟨(v0 + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩) ∧
          (let rAt j hj := cRing D0 hT0 ha00 hKF0 sh1 ⟨j, hj⟩
           let sI := rAt cap1 (by have : cap1 < sk.K := Nat.mod_lt _ (by omega); omega)
           let sA := rAt (cap1 + 1) (by have : cap1 < sk.K := Nat.mod_lt _ (by omega); omega)
           let sB := rAt (cap1 + 2) (by have : cap1 < sk.K := Nat.mod_lt _ (by omega); omega)
           let sN := rAt (if (cap1 + 1) % sk.K ≤ cap1 then (cap1 + 1) % sk.K else (cap1 + 1) % sk.K + 2) (by have := Nat.mod_lt (cap1 + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
           if d0 = 0 then dirE cA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE cB = {(sI, sA), (sA, sB), (sB, sI)}
           else dirE cA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE cB = {(sA, sB), (sB, sN), (sN, sA)}) := by
        intro tN sh1 cap1
        have hKP : 0 < sk.K := by omega
        have hMP : 0 < sk.K + 2 := by omega
        have hCap1Lt : cap1 < sk.K := Nat.mod_lt _ hKP
        have hShiftEq (j : Nat) (hj : j < sk.K + 2) :
            cRing D0 hT0 ha00 hKF0 sh1 ⟨j, hj⟩ = cRing D0 hT0 ha00 hKF0 sh0 ⟨(tN + j) % (sk.K + 2), Nat.mod_lt _ hMP⟩ := by
          change canonicalDihedralRing D0 hT0 ha00 hKF0 sh1 false ⟨j, hj⟩ =
            canonicalDihedralRing D0 hT0 ha00 hKF0 sh0 false ⟨(tN + j) % (sk.K + 2), Nat.mod_lt _ hMP⟩
          rw [cRing_eq_shellRing_shift D0 hT0 ha00 hKF0 sh1 j hj,
              cRing_eq_shellRing_shift D0 hT0 ha00 hKF0 sh0 _ (Nat.mod_lt _ hMP)]
          congr 1; apply Fin.ext; dsimp [sh1]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
        have hCapPosEq :
            ∀ u : Nat, u < sk.K →
            (tN + (if u ≤ cap1 then u else u + 2)) % (sk.K + 2) =
              if (v0 + u) % sk.K ≤ cap0 then (v0 + u) % sk.K else (v0 + u) % sk.K + 2 := by
          intro u hu
          have hCap1 : cap1 = if v0 ≤ cap0 then cap0 - v0 else cap0 + sk.K - v0 := by
            dsimp [cap1]; by_cases h : v0 ≤ cap0
            · rw [ite_eq_left h, show cap0 + sk.K - v0 = (cap0 - v0) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
          have hModWrap (hW : ¬(v0 + u < sk.K)) : (v0 + u) % sk.K = v0 + u - sk.K := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          by_cases hv : v0 ≤ cap0 <;> simp only [tN, hv, ↓reduceIte, hCap1]
          · by_cases huC : u ≤ cap0 - v0
            · rw [ite_eq_left huC, Nat.mod_eq_of_lt (by omega : v0 + u < sk.K), ite_eq_left (by omega : v0 + u ≤ cap0), Nat.mod_eq_of_lt (by omega : v0 + u < sk.K + 2)]
            · by_cases hWrap : v0 + u < sk.K
              · rw [ite_eq_right huC, Nat.mod_eq_of_lt hWrap, ite_eq_right (by omega : ¬(v0 + u ≤ cap0)), show v0 + (u + 2) = v0 + u + 2 by omega, Nat.mod_eq_of_lt (by omega : v0 + u + 2 < sk.K + 2)]
              · rw [ite_eq_right huC, hModWrap hWrap, ite_eq_left (by omega : v0 + u - sk.K ≤ cap0), show v0 + (u + 2) = (v0 + u - sk.K) + (sk.K + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v0 + u - sk.K < sk.K + 2)]
          · by_cases huC : u ≤ cap0 + sk.K - v0
            · by_cases hWrap : v0 + u < sk.K
              · rw [ite_eq_left huC, Nat.mod_eq_of_lt hWrap, ite_eq_right (by omega : ¬(v0 + u ≤ cap0)), show v0 + 2 + u = v0 + u + 2 by omega, Nat.mod_eq_of_lt (by omega : v0 + u + 2 < sk.K + 2)]
              · rw [ite_eq_left huC, hModWrap hWrap, ite_eq_left (by omega : v0 + u - sk.K ≤ cap0), show v0 + 2 + u = (v0 + u - sk.K) + (sk.K + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v0 + u - sk.K < sk.K + 2)]
            · have hWrap : ¬(v0 + u < sk.K) := by omega
              rw [ite_eq_right huC, hModWrap hWrap, ite_eq_right (by omega : ¬(v0 + u - sk.K ≤ cap0)), show v0 + 2 + (u + 2) = (v0 + u - sk.K + 2) + (sk.K + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v0 + u - sk.K + 2 < sk.K + 2)]
        have hCapAdd (offC : Nat) (hO : offC = 1 ∨ offC = 2) : (tN + (cap1 + offC)) % (sk.K + 2) = cap0 + offC := by
          have hCap1 : cap1 = if v0 ≤ cap0 then cap0 - v0 else cap0 + sk.K - v0 := by
            dsimp [cap1]; by_cases h : v0 ≤ cap0
            · rw [ite_eq_left h, show cap0 + sk.K - v0 = (cap0 - v0) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
          rcases hO with rfl | rfl <;> by_cases hv : v0 ≤ cap0 <;> simp only [tN, hv, ↓reduceIte, hCap1]
          · rw [show v0 + (cap0 - v0 + 1) = cap0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show v0 + 2 + (cap0 + sk.K - v0 + 1) = (cap0 + 1) + (sk.K + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · rw [show v0 + (cap0 - v0 + 2) = cap0 + 2 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show v0 + 2 + (cap0 + sk.K - v0 + 2) = (cap0 + 2) + (sk.K + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨hCap1Lt, fun u => ?_, ?_⟩
        · rw [hShiftEq _ (by split_ifs <;> omega)]
          have hE := hCapPosEq u.val u.isLt
          have hR := hRI0 ⟨(v0 + u.val) % sk.K, Nat.mod_lt _ hKP⟩
          refine (congrArg (cRing D0 hT0 ha00 hKF0 sh0) (Fin.ext hE)).trans (hR.trans ?_)
          congr 1; exact Fin.ext (by simp [hB1L])
        · dsimp only
          have hCapM : (v0 + cap1) % sk.K = cap0 := by
            simpa [cap1, Nat.mod_eq_of_lt hv0] using mod_add_sub_eq hKP hCap0 (s := v0)
          have hI : cRing D0 hT0 ha00 hKF0 sh1 ⟨cap1, by omega⟩ = cRing D0 hT0 ha00 hKF0 sh0 ⟨cap0, by omega⟩ := by
            rw [hShiftEq _ (by omega)]; congr 1; exact Fin.ext (by
              have hE := hCapPosEq cap1 hCap1Lt
              simpa [hCapM] using hE)
          have hA : cRing D0 hT0 ha00 hKF0 sh1 ⟨cap1 + 1, by omega⟩ = cRing D0 hT0 ha00 hKF0 sh0 ⟨cap0 + 1, by omega⟩ := by
            rw [hShiftEq _ (by omega)]; congr 1; exact Fin.ext (hCapAdd 1 (Or.inl rfl))
          have hB : cRing D0 hT0 ha00 hKF0 sh1 ⟨cap1 + 2, by omega⟩ = cRing D0 hT0 ha00 hKF0 sh0 ⟨cap0 + 2, by omega⟩ := by
            rw [hShiftEq _ (by omega)]; congr 1; exact Fin.ext (hCapAdd 2 (Or.inr rfl))
          have hN : cRing D0 hT0 ha00 hKF0 sh1 ⟨if (cap1 + 1) % sk.K ≤ cap1 then (cap1 + 1) % sk.K else (cap1 + 1) % sk.K + 2, by have := Nat.mod_lt (cap1 + 1) hKP; split_ifs <;> omega⟩ =
              cRing D0 hT0 ha00 hKF0 sh0 ⟨if (cap0 + 1) % sk.K ≤ cap0 then (cap0 + 1) % sk.K else (cap0 + 1) % sk.K + 2, by have := Nat.mod_lt (cap0 + 1) hKP; split_ifs <;> omega⟩ := by
            rw [hShiftEq _ (by have := Nat.mod_lt (cap1 + 1) hKP; split_ifs <;> omega)]
            congr 1; exact Fin.ext (by
              have hM : (v0 + (cap1 + 1) % sk.K) % sk.K = (cap0 + 1) % sk.K := by
                rw [Nat.add_mod_mod, show v0 + (cap1 + 1) = (v0 + cap1) + 1 by omega,
                    Nat.add_mod (v0 + cap1) 1 sk.K, hCapM, Nat.add_mod_mod]
              have hE := hCapPosEq ((cap1 + 1) % sk.K) (Nat.mod_lt _ hKP)
              simpa [hM] using hE)
          rw [hI, hA, hB, hN]; exact hCD0
      have hSigLt3 : ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
        rcases hCase with ⟨_, hS⟩ | ⟨_, hS, _⟩
        · unfold enumD3F0CoreTups at hS
          obtain ⟨a0, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨a2, _, hS⟩ := List.mem_flatMap.mp hS
          obtain ⟨b1i, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨b2i, _, hS⟩ := List.mem_flatMap.mp hS
          split_ifs at hS
          · simp only [List.mem_singleton] at hS; subst hS
            intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ((hx | ⟨_, rfl⟩) | hx) | ⟨_, rfl⟩
            · exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
            · exact ⟨by decide, fun _ hp => by simp at hp⟩
            · exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
            · exact ⟨by decide, fun _ hp => by simp at hp⟩
          · simp at hS
        · unfold enumD3F1CoreTups at hS
          obtain ⟨a1, _, hS⟩ := List.mem_flatMap.mp hS; obtain ⟨a2, _, hS⟩ := List.mem_flatMap.mp hS
          by_cases hc1' : (1 ≤ a1 && 1 ≤ a2 && a1 + a2 < K) = true
          · rw [ite_eq_left hc1'] at hS
            by_cases hc2' : excl.contains (0 :: ([a1, a2, K - a1 - a2].mergeSort (· ≤ ·))) = true
            · rw [ite_eq_left hc2', List.mem_singleton] at hS; subst hS
              have hS' {a b n : Nat} (ha : a < 3) (hb : b < 3) :
                  ∀ x ∈ sideF1Sig a b n, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := fun x hx => by
                simp only [sideF1Sig, List.mem_cons, List.mem_replicate] at hx
                rcases hx with rfl | ⟨_, rfl⟩
                · exact ⟨hb, fun p hp => by simp at hp; subst hp; exact ⟨hb, ha⟩⟩
                · exact ⟨hb, fun _ hp => by simp at hp⟩
              intro x hx; simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact hS' (by decide) (by decide) x hx
              · exact hS' (by decide) (by decide) x hx
              · exact hS' (by decide) (by decide) x hx
            · rw [ite_eq_right hc2'] at hS; cases hS
          · rw [ite_eq_right hc1'] at hS; cases hS
      have hZPermOk (D0 : C30) (zBij0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0}) (pk k : Nat) (hk : k < 3) :
          ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0)
            ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij0 ⟨k, hk⟩).val := by
        have hLt := d3Perm3_lt pk k hk; dsimp only [Equiv.trans_apply]; congr 1
        exact congrArg zBij0 ((p3Equiv pk).injective (by
          rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by change d3Perm3 pk k % sk.d = d3Perm3 pk k; rw [P3.hd, Nat.mod_eq_of_lt hLt])))
      have hPackCap (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
          (hm300 : D0.m = 30) (hd30 : deepCount D0 = 3) (hKF0 : shellCount D0 = sk.K + 2)
          (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = sk.K)
          (shF capF diagF : Nat) (hCapF : capF < sk.K) (hDiagF : diagF = 0 ∨ diagF = 1)
          (cA cB : D0.Face) (hCNe : cA ≠ cB)
          (hRI : ∀ u : Fin sk.K, cRing D0 hT0 ha00 hKF0 shF ⟨if u.val ≤ capF then u.val else u.val + 2, by split_ifs <;> omega⟩ = B1.C.vertex (u.cast hB1L.symm))
          (hCD : let rAt j hj := cRing D0 hT0 ha00 hKF0 shF ⟨j, hj⟩
            let sI := rAt capF (by omega); let sA := rAt (capF + 1) (by omega); let sB := rAt (capF + 2) (by omega)
            let sN := rAt (if (capF + 1) % sk.K ≤ capF then (capF + 1) % sk.K else (capF + 1) % sk.K + 2) (by have := Nat.mod_lt (capF + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
            if diagF = 0 then dirE cA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE cB = {(sI, sA), (sA, sB), (sB, sI)}
            else dirE cA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE cB = {(sA, sB), (sB, sN), (sN, sA)})
          (zBij0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0}) (sig0 : D3CoreSig) (hSigL0 : sig0.length = sk.K)
          (hMatch0 : ∀ u : Fin sk.K,
            let stU := B1.st (u.cast hB1L.symm); let (zU, eU) := sig0.getD u.val default
            stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val)
          (hF0Card : (dddFaces D0).card = f)
          (hSigLt3_0 : ∀ x ∈ sig0, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3)
          (pk : Nat) (hPEq0 : d3PermEq (d3Perm3 pk) sig0 (d3RotSig (d3CoreOfSkel sk) sh) = true)
          (hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size,
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D0.Face, g ∈ dddFaces D0 ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}) :
          ∃ (sh' cap' : Nat) (_ : cap' < sk.K),
            Nonempty (DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CapGeomAlign D0 hT0 ha00 sk hKF0 sh' cap' diagF hWF3) := by
        let uShift := (sk.K - sh % sk.K) % sk.K
        have hShLtK : sh < sk.K := by rw [← hKK, ← hSigLen]; exact hShLt
        have hRes := hShiftCap D0 hT0 ha00 hd30 hKF0 B1 hB1L shF capF diagF hCapF hDiagF cA cB hCNe hRI hCD uShift (Nat.mod_lt _ (by omega))
        -- Wait: `hShiftCap` fixed `hd3`, which equals `hd30` by proof irrelevance.
        obtain ⟨hCap', hRI', hCD'⟩ := hRes
        let tN := if uShift ≤ capF then uShift else uShift + 2
        let sh' := (shF + tN) % (sk.K + 2)
        let cap' := (capF + sk.K - uShift) % sk.K
        obtain ⟨B1s, hB1sL0, hB1sV, hB1sSt⟩ := shiftD3BaseCycle_gen D0 hd30 B1 uShift
        have hB1sL : B1s.C.length = sk.K := hB1sL0.trans hB1L
        let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} :=
          ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij0
        have hZEq (k1 k2 : Nat) (hk1 : k1 < 3) (hEqP : d3Perm3 pk k1 = k2) :
            (zBij0 ⟨k1, hk1⟩).val = (deepBij ⟨k2 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := by
          have hLt := d3Perm3_lt pk k1 hk1; dsimp [deepBij]; symm; congr 1
          exact congrArg zBij0 ((p3Equiv pk).injective (by
            rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by
              change k2 % sk.d = d3Perm3 pk k1; rw [P3.hd, ← hEqP, Nat.mod_eq_of_lt hLt])))
        have hPE := by unfold d3PermEq at hPEq0; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hPEq0; exact hPEq0.2
        have hUOf (i : Fin sk.K) :
            let uK := (uShift + i.val) % sk.K
            (sh + uK) % sk.K = i.val ∧
            (d3RotSig (d3CoreOfSkel sk) sh).getD uK default = (d3CoreOfSkel sk).getD i.val default := by
          intro uK; have hSL : (d3CoreOfSkel sk).length = sk.K := by simp [d3CoreOfSkel, hKpK]
          have h1 : (sh + uK) % sk.K = i.val := by
            have hE : uK = (i.val + sk.K - sh % sk.K) % sk.K := by
              have hSM : sh % sk.K < sk.K := Nat.mod_lt sh (by omega)
              dsimp [uK, uShift]; by_cases hs0 : sh % sk.K = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : sk.K - sh % sk.K < sk.K), show sk.K - sh % sk.K + i.val = i.val + sk.K - sh % sk.K by omega]
            rw [hE]; exact mod_add_sub_eq (by omega : 0 < sk.K) i.isLt (s := sh)
          have hG := d3RotSig_getD (d3CoreOfSkel sk) sh uK (by rw [hSL]; exact hShLtK) (by rw [hSL]; exact Nat.mod_lt _ (by omega))
          rw [hSL, h1] at hG; exact ⟨h1, hG⟩
        refine ⟨sh', cap', hCap', ⟨d3CapGeomAlign_of_match D0 hT0 ha00 hm300 hd30 sk hKF0 hWF3 hEarsE B1s hB1sL sh' cap' diagF hCap' hDiagF cA cB hCNe
          (fun u => (hRI' u).trans (hB1sV (u.cast hB1L.symm)).symm) hCD' deepBij
          (fun u => by
            set uK := (uShift + u.val) % sk.K
            have hP := hPE uK (by rw [hSigL0]; exact Nat.mod_lt _ (by omega))
            rw [(hUOf u).2] at hP
            have hSkG : (d3CoreOfSkel sk).getD u.val default =
                (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD u.val #[]).map fun (a, b, _, _, _) => (a, b)) := by
              have hId : sk.i2f[u.val]?.getD 0 = u.val := by simpa [Array.getD_eq_getD_getElem?] using hI2fId u.val u.isLt
              simp [d3CoreOfSkel, List.getD, hKpK, u.isLt, hId]
            rw [hSkG] at hP
            have hM := hMatch0 ⟨uK, Nat.mod_lt _ (by omega)⟩
            have hBst := hB1sSt (u.cast hB1L.symm)
            have hDdsFEq : (B1s.st (u.cast hB1sL.symm)).ddsF = (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).ddsF :=
              hBst.2.2.1.trans (congrArg (fun x => (B1.st x).ddsF) (Fin.ext (by simp [uK, hB1L])))
            have hDdsVEq : (B1s.st (u.cast hB1sL.symm)).ddsV = (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).ddsV :=
              hBst.2.2.2.trans (congrArg (fun x => (B1.st x).ddsV) (Fin.ext (by simp [uK, hB1L])))
            rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
            have hSzEq : eU.size = (sk.sddEdgeNbrs.getD u.val #[]).size := by have := congrArg Array.size hP.2; simpa using this
            refine ⟨(congrArg List.length hDdsFEq).trans (hM.2.1.trans hSzEq), fun j hj => ?_⟩
            have hj0 : j < (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).ddsF.length := by rwa [← hDdsFEq]
            have hjS : j < (sk.sddEdgeNbrs.getD u.val #[]).size := by omega
            have hjE : j < eU.size := by omega
            have hPairJ := congrArg (fun a : Array (Nat × Nat) => a.getD j default) hP.2
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < (eU.map _).size by simpa using hjE),
              Array.getElem_map, Option.getD_some] at hPairJ
            rcases hSx : (sk.sddEdgeNbrs.getD u.val #[]).getD j default with ⟨du, dv, fd, fsv, fsu⟩
            have hPairJ' : (d3Perm3 pk (eU[j]'hjE).1, d3Perm3 pk (eU[j]'hjE).2) = (du, dv) := by
              have hS' : (sk.sddEdgeNbrs.getD u.val #[])[j]'hjS = (du, dv, fd, fsv, fsu) := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjS, Option.getD_some] at hSx; exact hSx
              have hIdx : (sk.sddEdgeNbrs.getD u.val #[])[j]? = some (du, dv, fd, fsv, fsu) := by
                rw [Array.getElem?_eq_getElem hjS]; exact congrArg some hS'
              have hIdx' : (sk.sddEdgeNbrs[u.val]?.getD #[])[j]? = some (du, dv, fd, fsv, fsu) := by
                simpa only [Array.getD_eq_getD_getElem?] using hIdx
              simp only [Array.getElem?_map, hIdx', Option.map_some, Option.getD_some] at hPairJ
              exact hPairJ
            simp only [Prod.mk.injEq] at hPairJ'
            have hmJ := hM.2.2 j hj0; rw [show eU.getD j default = eU[j]'hjE by simp [Array.getD, hjE]] at hmJ
            have hMemS : sig0.getD uK default ∈ sig0 := by rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
            rw [hG] at hMemS
            have hV1Eq : (B1s.st (Fin.cast hB1sL.symm u)).ddsV[j + 1]'(by rw [(B1s.st _).hLen]; omega) =
                (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).ddsV[j + 1]'(by rw [(B1.st _).hLen]; omega) := by
              simp [hDdsVEq]
            have hV2Eq : (B1s.st (Fin.cast hB1sL.symm u)).ddsV[j]'(by rw [(B1s.st _).hLen]; omega) =
                (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).ddsV[j]'(by rw [(B1.st _).hLen]; omega) := by
              simp [hDdsVEq]
            exact ⟨hV1Eq.trans (hmJ.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt ((hSigLt3_0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).1]; exact hPairJ'.1))),
                   hV2Eq.trans (hmJ.2.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt ((hSigLt3_0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).2]; exact hPairJ'.2)))⟩)
          (fun u => by
            set uK := (uShift + u.val) % sk.K
            have hP := hPE uK (by rw [hSigL0]; exact Nat.mod_lt _ (by omega))
            rw [(hUOf u).2] at hP
            have hSkG : (d3CoreOfSkel sk).getD u.val default =
                (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD u.val #[]).map fun (a, b, _, _, _) => (a, b)) := by
              have hId : sk.i2f[u.val]?.getD 0 = u.val := by simpa [Array.getD_eq_getD_getElem?] using hI2fId u.val u.isLt
              simp [d3CoreOfSkel, List.getD, hKpK, u.isLt, hId]
            rw [hSkG] at hP
            have hM := hMatch0 ⟨uK, Nat.mod_lt _ (by omega)⟩
            have hBst := hB1sSt (u.cast hB1L.symm)
            rw [show (B1s.st (u.cast hB1sL.symm)).vR = (B1.st ((⟨uK, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast hB1L.symm)).vR from
              hBst.1.trans (congrArg (fun x => (B1.st x).vR) (Fin.ext (by simp [uK, hB1L])))]
            rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
            have hMemS : sig0.getD uK default ∈ sig0 := by rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
            rw [hG] at hMemS
            exact hM.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt (hSigLt3_0 _ hMemS).1]; exact hP.1)))
          hDDD0 (fun h0 => by rw [hF0Card, ← (show sk.dddEdgeNbrs.size = f from hDddSz), h0])⟩⟩
      -- Shift `Bc` to align with `B`.
      have hv0 := hShiftCap D hT ha0 hd3 (hKK ▸ hKFull) Bc hBcL shiftC capIdxC diagC hCapLtC hDiagC capA capB hCapNe hRingIdxC hCapDirC ((K - off % K) % K) (by rw [← hKK]; exact Nat.mod_lt _ hKPos)
      obtain ⟨hCapA, hRIA, hCDA⟩ := hv0
      -- `hRI_B`: `cRing shA` maps `u` to `B.C.vertex u`.
      let shA := (shiftC + (if (K - off % K) % K ≤ capIdxC then (K - off % K) % K else (K - off % K) % K + 2)) % (sk.K + 2)
      let capA' := (capIdxC + sk.K - (K - off % K) % K) % sk.K
      have hRIB (u : Fin sk.K) :
          cRing D hT ha0 (hKK ▸ hKFull) shA ⟨if u.val ≤ capA' then u.val else u.val + 2, by split_ifs <;> omega⟩ =
            B.C.vertex (u.cast (hBL.trans hKK).symm) := by
        rw [hRIA u]; have h := hBcB ⟨((K - off % K) % K + u.val) % K, Nat.mod_lt _ hKPos⟩
        have hEq1 : (⟨((K - off % K) % K + u.val) % Bc.C.length, Nat.mod_lt _ Bc.C.length_pos⟩ : Fin Bc.C.length) =
            (⟨((K - off % K) % K + u.val) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast (hBcL.trans hKK.symm).symm :=
          Fin.ext (by simp [hBcL, hKK])
        rw [hEq1, h]; congr 1; apply Fin.ext; dsimp only [Fin.val_cast]
        rw [show (off + ((K - off % K) % K + u.val) % K) % B.C.length =
              (off + ((K - off % K) + u.val)) % K by
              rw [hBL]; simp only [Nat.add_mod, Nat.mod_mod]]
        have hE : (off + (K - off % K)) % K = 0 := by
          have hDiv := Nat.div_add_mod off K; rw [Nat.mul_comm] at hDiv
          rw [show off + (K - off % K) = (off / K + 1) * K by rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_mod_left]
        calc (off + (K - off % K + u.val)) % K
            = ((off + (K - off % K)) + u.val) % K := by rw [Nat.add_assoc]
          _ = ((off + (K - off % K)) % K + u.val % K) % K := Nat.add_mod _ _ _
          _ = u.val := by rw [hE, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hKK ▸ u.isLt)]
      rcases hDirOr with ⟨_, pk, hPkM, hPEq⟩ | ⟨_, pk, hPkM, hPEq⟩
      · -- `mir = false`
        have hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D.Face, g ∈ dddFaces D ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
          have hf1 : f = 1 := hDddSz.symm.trans h1
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 h1
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 0 ∨ pk = 1 ∨ pk = 2 := by rw [hf1] at hPkM; simpa using hPkM
          have hZ k (hk : k < 3) := hZPermOk D zBij pk k hk
          refine ⟨g, hgM, ?_⟩; rw [hgD]
          have hCyc3 (a b c : Fin D.m × Fin D.m) : ({a, b, c} : Finset (Fin D.m × Fin D.m)) = {b, c, a} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)],
                   by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]⟩
          rcases hPk with rfl | rfl | rfl
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
            exact (hCyc3 _ _ _).trans (hCyc3 _ _ _)
          · have h0 := hZ 0 (by decide); have h1 := hZ 1 (by decide); have h2 := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1 h2
            rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, ← h0, ← h1, ← h2]
            exact hCyc3 _ _ _
        obtain ⟨sh', cap', hCap', hAl⟩ := hPackCap D hT ha0 hm30 hd3 (show shellCount D = sk.K + 2 by rw [hKFull, hKK]) B (hBL.trans hKK) shA capA' diagC hCapA hDiagC capA capB hCapNe hRIB hCDA zBij sig (hSigLen.trans hKK) (fun u => hMatch (u.cast hKK.symm)) hF hSigLt3 pk hPEq hDDD0
        exact ⟨false, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, sh', cap', diagC, hSiMem, hKK, hWF3, hEarsE, hCap', hDiagC, hAl⟩
      · -- `mir = true`: reflect `D` to `D'`, flip `diag' = 1 - diagC`.
        let D' := reflectCover D
        let hT' := reflectCover_residualTarget D hT
        let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
        let hKF' : shellCount D' = sk.K + 2 := (reflectCover_shellCount D).trans (hKK ▸ hKFull)
        have hF' : (dddFaces D').card = f := (reflectCover_dddFaces_card D).trans hF
        have hClean' : oooBoundaryEdges D' = ∅ :=
          DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_d2OuterBoundaryRegime D hT.1 (e1Flag := false) hClean
        let M := sk.K + 2
        obtain ⟨sh0, _, hRevRing⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) (show shellCount D = M by rw [hKFull, hKK])
        obtain ⟨B', hB'L0, hB'V⟩ := reflectD3BaseCycle_gen D hT hm30 hd3 B
        have hB'L : B'.C.length = sk.K := hB'L0.trans (hBL.trans hKK)
        let s0' := (sh0 + M - (shA + M - 1) % M) % M
        -- Under `rev(j) = (M - 1 - j) % M`: `sA` is at `M - 1 - (capA' + 1)`, `sB` is at `M - 1 - (capA' + 2)`.
        -- So the NEW `cap` starts at `sI' = sN` (`M - 1 - (capA' + 3)`), shifted by `tM:= (M - 1 - (capA' + 2)) % M`?
        -- Simpler: shift `s0'` by `shR:= (sh0 + M - (shA + capA' + 2) % M) % M`.
        -- Check `cRing D' shR j = cRing D shA ((capA' + 2 + M - j) % M)`.
        -- Wait: we want `cRing D' shR 0 = sN`, `cRing D' shR (K-1) = sI`, `cRing D' shR K = sB`, `cRing D' shR (K+1) = sA`.
        -- Since `cRing D' shR j = cRing D shA ((capA' + 2 + M - j) % M)`:
        -- At `j = 0`: `capA' + 2` = `sB` (off by 1!). So use `capA' + 3`.
        -- At `j = 0`: `capA' + 3` → `sN`.
        -- At `j = K - 1`: `capA' + 3 + M - (K - 1) = capA' + 6`? Wait: `capA' + 3 - (K - 1) = capA' + 3 - (M - 3) ≡ capA' + 6`.
        -- NO: `j ↦ capA' + 2 - (K - 1)` is `capA' + 3 - (K - 1)`...
        -- Let's check exact arithmetic with `cRing D' shR j = cRing D shA ((shA_end - j) % M)`:
        --   `j = K - 1 ↦ sI = capA'`,
        --   `j = K     ↦ sB = capA' + 2`,
        --   `j = K + 1 ↦ sA = capA' + 1`,
        --   `j = 0     ↦ sN` (`= (capA' + 3) % M`!)
        -- Wait: as `j` increases by `1`, `M - j` decreases by `1`.
        --   `j = K - 1`: `(capA' + 1) - (K - 1)`... no! `sI = capA'`, `sA = capA' + 1`, `sB = capA' + 2`, `sN = capA' + 3`.
        --   So decreasing by `1` from `sN = capA' + 3`:
        --     `j = 0 ↦ sB (capA' + 2)`
        --     `j = 1 ↦ sA (capA' + 1)`
        --     `j = 2 ↦ sI (capA')`
        --     `j = K + 1 ↦ sN (capA' + 3)`.
        --   Shift `j` forward by `3`:
        --     `j = K - 1 ↦ sN (capA' + 3)`
        --     `j = K     ↦ sB (capA' + 2)`
        --     `j = K + 1 ↦ sA (capA' + 1)`
        --     `j = 0     ↦ sI (capA')`.
        -- **Exact** That sets `cap':= K - 1`, `sI' = sN`, `sA' = sB`, `sB' = sA`, `sN' = sI`.
        -- And `u ∈ Fin K` maps to `revIdx ((capA' + 1 + u) % K)` on `B'`.
        let shR := (sh0 + M - (shA + capA') % M) % M
        have hRevAt (j : Nat) (hj : j < M) :
            cRing D' hT' ha0' hKF' shR ⟨j, hj⟩ =
              cRing D hT ha0 (show shellCount D = M by rw [hKFull, hKK]) shA ⟨(capA' + M - j) % M, Nat.mod_lt _ (by omega)⟩ := by
          have hStep := hRevRing (shA + capA') ⟨j, hj⟩
          have hL : cRing D' hT' ha0' hKF' shR ⟨j, hj⟩ =
              canonicalDihedralRing (reflectCover D) (reflectCover_residualTarget D hT)
                ((reflectCover_attachedLeafCount D hT.1).trans ha0)
                ((reflectCover_shellCount D).trans (show shellCount D = M by rw [hKFull, hKK]))
                ((sh0 + M - (shA + capA') % M) % M) false ⟨j, hj⟩ := rfl
          rw [hL, hStep]; unfold cRing canonicalDihedralRing dihedralShellRing
          congr 1; apply Fin.ext; dsimp [dihedralShellIdx]
          have h1 := Nat.div_add_mod (shA + capA') M; rw [Nat.mul_comm] at h1
          have h2 : ((shA + capA') % M + M - j) % M = (shA + (capA' + M - j)) % M := by
            rw [show shA + (capA' + M - j) = ((shA + capA') % M + M - j) + (shA + capA') / M * M by omega,
                Nat.add_mul_mod_self_right]
          have h3 : (shA + (capA' + M - j)) % M = (shA + (capA' + M - j) % M) % M := (Nat.add_mod_mod _ _ _).symm
          exact h2.trans h3
        let diag' := 1 - diagC
        have hDiag' : diag' = 0 ∨ diag' = 1 := by rcases hDiagC with rfl | rfl <;> decide
        let capA'F := reflectFaceEquiv D capA; let capB'F := reflectFaceEquiv D capB
        have hCNe' : capA'F ≠ capB'F := fun h => hCapNe ((reflectFaceEquiv D).injective h)
        let sI := cRing D hT ha0 (hKK ▸ hKFull) shA ⟨capA', by omega⟩
        let sA := cRing D hT ha0 (hKK ▸ hKFull) shA ⟨capA' + 1, by omega⟩
        let sB := cRing D hT ha0 (hKK ▸ hKFull) shA ⟨capA' + 2, by omega⟩
        let sN := cRing D hT ha0 (hKK ▸ hKFull) shA ⟨if (capA' + 1) % sk.K ≤ capA' then (capA' + 1) % sk.K else (capA' + 1) % sk.K + 2, by have := Nat.mod_lt (capA' + 1) (by omega : 0 < sk.K); split_ifs <;> omega⟩
        have hRI_0 : cRing D' hT' ha0' hKF' shR ⟨0, by omega⟩ = sI := by
          rw [hRevAt 0 (by omega)]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : capA' < M)])
        have hRI_K1 : cRing D' hT' ha0' hKF' shR ⟨sk.K - 1, by omega⟩ = sN := by
          rw [hRevAt (sk.K - 1) (by omega)]; congr 1; apply Fin.ext; dsimp only
          have hS : (capA' + M - (sk.K - 1)) % M = (capA' + 3) % M := by
            rw [show capA' + M - (sk.K - 1) = capA' + 3 by omega]
          rw [hS]; by_cases c : capA' + 1 < sk.K
          · rw [ite_eq_right (by rw [Nat.mod_eq_of_lt c]; omega), Nat.mod_eq_of_lt c,
                Nat.mod_eq_of_lt (by omega : capA' + 3 < M)]
          · rw [show capA' + 1 = sk.K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _),
                show capA' + 3 = M by omega, Nat.mod_self]
        have hRI_K : cRing D' hT' ha0' hKF' shR ⟨sk.K, by omega⟩ = sB := by
          rw [hRevAt sk.K (by omega)]; congr 1; exact Fin.ext (by dsimp only; rw [show capA' + M - sk.K = capA' + 2 by omega, Nat.mod_eq_of_lt (by omega)])
        have hRI_K1' : cRing D' hT' ha0' hKF' shR ⟨sk.K + 1, by omega⟩ = sA := by
          rw [hRevAt (sk.K + 1) (by omega)]; congr 1; exact Fin.ext (by dsimp only; rw [show capA' + M - (sk.K + 1) = capA' + 1 by omega, Nat.mod_eq_of_lt (by omega)])
        have hCD' : let rAt j hj := cRing D' hT' ha0' hKF' shR ⟨j, hj⟩
            let sI' := rAt (sk.K - 1) (by omega); let sA' := rAt (sk.K - 1 + 1) (by omega); let sB' := rAt (sk.K - 1 + 2) (by omega)
            let sN' := rAt (if (sk.K - 1 + 1) % sk.K ≤ sk.K - 1 then (sk.K - 1 + 1) % sk.K else (sk.K - 1 + 1) % sk.K + 2) (by have := Nat.mod_lt (sk.K - 1 + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
            if diag' = 0 then dirE capA'F = {(sI', sB'), (sB', sN'), (sN', sI')} ∧ dirE capB'F = {(sI', sA'), (sA', sB'), (sB', sI')}
            else dirE capA'F = {(sI', sA'), (sA', sN'), (sN', sI')} ∧ dirE capB'F = {(sA', sB'), (sB', sN'), (sN', sA')} := by
          dsimp only
          simp only [show sk.K - 1 + 1 = sk.K by omega, show sk.K - 1 + 2 = sk.K + 1 by omega, Nat.mod_self,
              ite_eq_left (Nat.zero_le _)]
          rw [hRI_K1, hRI_K, hRI_K1', hRI_0]
          have hRevF (f0 : D.Face) (x y z : Fin D.m) (hd : dirE f0 = {(x, y), (y, z), (z, x)}) :
              dirE (reflectFaceEquiv D f0) = {(z, y), (y, x), (x, z)} := by
            ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro he; have hr := reflectCover_dirE_symm he
              rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D f0) = f0 from rfl, hd] at hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with h | h | h
              · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
            · intro he; rcases he with rfl | rfl | rfl <;>
                exact reflectCover_directedEdge_swap D f0 (by change _ ∈ dirE f0; rw [hd]; simp)
          rcases hDiagC with rfl | rfl
          · simp only [↓reduceIte, diag'] at hCDA ⊢
            rw [hRevF capA sI sB sN hCDA.1, hRevF capB sI sA sB hCDA.2]; exact ⟨rfl, rfl⟩
          · simp only [Nat.one_ne_zero, ↓reduceIte, diag', Nat.sub_self] at hCDA ⊢
            rw [hRevF capA sI sA sN hCDA.1, hRevF capB sA sB sN hCDA.2]; exact ⟨rfl, rfl⟩
        -- Align `cRing D' shR` (`u ≤ K - 1`) with `B'` shifted by `pB:= (sk.K - 1 - capA') % sk.K`.
        let pB := (sk.K - 1 - capA') % sk.K
        obtain ⟨B'', hB''L0, hB''V, hB''St⟩ := shiftD3BaseCycle_gen D' ((reflectCover_deepCount D).trans hd3) B' pB
        have hB''L : B''.C.length = sk.K := hB''L0.trans hB'L
        have hRI'' (u : Fin sk.K) :
            cRing D' hT' ha0' hKF' shR ⟨if u.val ≤ sk.K - 1 then u.val else u.val + 2, by split_ifs <;> omega⟩ =
              B''.C.vertex (u.cast hB''L.symm) := by
          have huL : u.val ≤ sk.K - 1 := by omega
          simp only [huL, ↓reduceIte]; rw [hRevAt u.val (by omega)]
          have hIdxB : (⟨(B.C.length - 1 - ((pB + u.val) % sk.K)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) =
              (⟨(capA' + sk.K - u.val) % sk.K, Nat.mod_lt _ (by omega)⟩ : Fin sk.K).cast (hBL.trans hKK).symm := by
            apply Fin.ext; dsimp [pB]; rw [hBL, hKK]
            have hCapL : capA' < sk.K := hCapA
            rw [Nat.mod_eq_of_lt (by omega : sk.K - 1 - capA' < sk.K)]
            by_cases h1 : sk.K - 1 - capA' + u.val < sk.K
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : sk.K - 1 - (sk.K - 1 - capA' + u.val) < sk.K),
                  show sk.K - 1 - (sk.K - 1 - capA' + u.val) = capA' - u.val by omega,
                  show capA' + sk.K - u.val = (capA' - u.val) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rw [show sk.K - 1 - capA' + u.val = (u.val - 1 - capA') + sk.K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : u.val - 1 - capA' < sk.K),
                  Nat.mod_eq_of_lt (by omega : sk.K - 1 - (u.val - 1 - capA') < sk.K),
                  show sk.K - 1 - (u.val - 1 - capA') = capA' + sk.K - u.val by omega, Nat.mod_eq_of_lt (by omega)]
          have hB''V' : B''.C.vertex (u.cast hB''L.symm) = B'.C.vertex ⟨(pB + u.val) % B'.C.length, Nat.mod_lt _ B'.C.length_pos⟩ :=
            hB''V (u.cast hB'L.symm)
          have hBV (x : Fin sk.K) : B'.C.vertex (x.cast hB'L.symm) = B.C.vertex ⟨(B.C.length - 1 - x.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
            (hB'V (x.cast (hBL.trans hKK).symm)).1
          rw [hB''V', show (⟨(pB + u.val) % B'.C.length, Nat.mod_lt _ B'.C.length_pos⟩ : Fin B'.C.length) = Fin.cast hB'L.symm ⟨(pB + u.val) % sk.K, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by simp [hB'L]), (hBV ⟨(pB + u.val) % sk.K, Nat.mod_lt _ (by omega)⟩).trans (congrArg B.C.vertex hIdxB), ← hRIB ⟨(capA' + sk.K - u.val) % sk.K, Nat.mod_lt _ (by omega)⟩]
          congr 1; apply Fin.ext; dsimp only
          by_cases hle : u.val ≤ capA'
          · have hEqM : (capA' + sk.K - u.val) % sk.K = capA' - u.val := by
              rw [show capA' + sk.K - u.val = (capA' - u.val) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hEqM, show capA' - u.val ≤ capA' by omega, ↓reduceIte]
            rw [show capA' + M - u.val = (capA' - u.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hEqM : (capA' + sk.K - u.val) % sk.K = capA' + sk.K - u.val := Nat.mod_eq_of_lt (by omega)
            simp only [hEqM, show ¬(capA' + sk.K - u.val ≤ capA') by omega, ↓reduceIte]
            rw [show capA' + M - u.val = capA' + sk.K - u.val + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        -- Match `B''` with `d3RotSig (d3RevSig sig) pB` — wait: `d3RevSig sig` matches `B'`,
        -- so `d3RevSig` shifted by `pB` matches `B''`, which means `sh:= (sh_in + pB) % sk.K`?
        -- WAIT! `hDirOr` says `d3PermEq (d3Perm3 pk) (d3RevSig sig) (d3RotSig c sh)`.
        -- So `B'` matches `d3RevSig sig`, and `B'` shifted by `pB` (`B''`) matches `d3RotSig (d3RevSig sig) pB`.
        -- Therefore `B''` matches `c` with shift `sh':= (sh + pB) % sk.K` — NO, wait.
        -- `hPackCap` shifts `B''` by `uShift:= (sk.K - sh % sk.K) % sk.K`.
        -- Since `B'' = B' << pB`, shifting `B'` by `uShift` equals shifting `B''` by `(uShift + sk.K - pB) % sk.K`.
        -- So call `hPackCap` on `B'` shifted by `0`? Wait: `hRI` needs `cRing D' shR` to match `B'`.
        -- `cRing D' shR` matches `B'` shifted by `pB`, so shift `shR` by `M - pB` (just call `hShiftCap` with `v0 = (sk.K - pB) % sk.K`).
        have hv1 := hShiftCap D' hT' ha0' ((reflectCover_deepCount D).trans hd3) hKF' B'' hB''L shR (sk.K - 1) diag' (by omega) hDiag' capA'F capB'F hCNe' hRI'' hCD' ((sk.K - pB) % sk.K) (Nat.mod_lt _ (by omega))
        obtain ⟨hCap1, hRI1, hCD1⟩ := hv1
        let v0' := (sk.K - pB) % sk.K
        let sh1' := (shR + if v0' ≤ sk.K - 1 then v0' else v0' + 2) % (sk.K + 2)
        let cap1' := ((sk.K - 1) + sk.K - v0') % sk.K
        have hRI1_B' (u : Fin sk.K) :
            cRing D' hT' ha0' hKF' sh1' ⟨if u.val ≤ cap1' then u.val else u.val + 2, by split_ifs <;> omega⟩ =
              B'.C.vertex (u.cast hB'L.symm) := by
          rw [hRI1 u, show (⟨((sk.K - pB) % sk.K + u.val) % B''.C.length, Nat.mod_lt _ B''.C.length_pos⟩ : Fin B''.C.length) = Fin.cast hB''L0.symm ⟨((sk.K - pB) % sk.K + u.val) % B'.C.length, Nat.mod_lt _ B'.C.length_pos⟩ from Fin.ext (by simp [hB''L0]), hB''V _]; congr 1; apply Fin.ext; simp only [Fin.val_cast, hB'L, Nat.add_mod_mod]
          have hPBL : pB < sk.K := Nat.mod_lt _ (by omega)
          have hE : (sk.K - pB) % sk.K = (0 + sk.K - pB % sk.K) % sk.K := by simp [Nat.mod_eq_of_lt hPBL]
          rw [show pB + ((sk.K - pB) % sk.K + u.val) = (pB + (0 + sk.K - pB % sk.K) % sk.K) + u.val by rw [hE]; omega,
              Nat.add_mod _ u.val sk.K, mod_add_sub_eq (by omega : 0 < sk.K) (by omega : 0 < sk.K) (s := pB),
              Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
        let zBij' : Fin 3 ≃ {v : Fin D'.m // v ∈ DeepSites D'} :=
          zBij.trans (Equiv.subtypeEquivRight fun _ => by rw [reflectCover_DeepSites])
        have hMatch' (u : Fin sk.K) :
            let stU := B'.st (u.cast hB'L.symm); let (zU, eU) := (d3RevSig sig).getD u.val default
            stU.vR = (zBij' ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
          have hSL : sig.length = sk.K := hSigLen.trans hKK
          have hG : (d3RevSig sig).getD u.val default =
              ((sig.getD ((sk.K - 1 - u.val + sk.K - 1) % sk.K) default).1,
               ((sig.getD (sk.K - 1 - u.val) default).2.toList.reverse.map Prod.swap).toArray) := by
            simp [d3RevSig, hSL, u.isLt, Nat.mod_eq_of_lt (show sk.K - 1 - u.val < sk.K by omega)]
          rw [hG]; let i : Fin sk.K := ⟨sk.K - 1 - u.val, by omega⟩
          let iP : Fin sk.K := ⟨(i.val + sk.K - 1) % sk.K, Nat.mod_lt _ (by omega)⟩
          have hMi := hMatch ⟨i.val, by omega⟩; have hMp := hMatch ⟨iP.val, by omega⟩
          have hIeq : (⟨(B.C.length - 1 - (u.cast (hBL.trans hKK).symm).val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = i.cast (hBL.trans hKK).symm :=
            Fin.ext (by dsimp [i]; rw [hBL, hKK, Nat.mod_eq_of_lt (show sk.K - 1 - u.val < sk.K by omega)])
          have hSt := hB'V (u.cast (hBL.trans hKK).symm)
          have hVR' : (B'.st (u.cast hB'L.symm)).vR = (B.st (iP.cast (hBL.trans hKK).symm)).vR := by
            have h1 := hSt.2.1; rw [hIeq] at h1
            have h2 := B.hVRL (iP.cast (hBL.trans hKK).symm)
            rw [show finRotate B.C.length (iP.cast (hBL.trans hKK).symm) = i.cast (hBL.trans hKK).symm from
              Fin.ext (by rw [finRotate_val]; dsimp [iP]; rw [hBL, hKK]; exact prev_next_mod (by omega) i.isLt)] at h2
            exact h1.trans h2.symm
          have hStF : (B'.st (u.cast hB'L.symm)).ddsF = ((B.st (i.cast (hBL.trans hKK).symm)).ddsF.reverse.map (reflectFaceEquiv D)) := by
            have h1 := hSt.2.2.1; rwa [hIeq] at h1
          have hStV : (B'.st (u.cast hB'L.symm)).ddsV = (B.st (i.cast (hBL.trans hKK).symm)).ddsV.reverse := by
            have h1 := hSt.2.2.2; rwa [hIeq] at h1
          rcases hGi : sig.getD i.val default with ⟨zi, ei⟩; rcases hGp : sig.getD iP.val default with ⟨zp, ep⟩
          rw [hGi] at hMi; rw [hGp] at hMp; dsimp only at hMi hMp ⊢
          have hFLen' : (B'.st (u.cast hB'L.symm)).ddsF.length = ei.size := by rw [hStF, List.length_map, List.length_reverse]; exact hMi.2.1
          refine ⟨hVR'.trans hMp.1, by simpa using hFLen', fun j hj => ?_⟩
          have hjE : j < ei.size := by rw [← hFLen']; exact hj
          let r0 := ei.size - 1 - j; have hr0 : r0 < ei.size := by omega
          have hPair := hMi.2.2 r0 (by rw [hMi.2.1]; exact hr0)
          have hGetJ : ((ei.toList.reverse.map Prod.swap).toArray.getD j default) = ((ei.getD r0 default).2, (ei.getD r0 default).1) := by
            rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem (by simp; exact hjE)]
            simp only [Option.getD_some, List.getElem_map, List.getElem_reverse, Array.getElem_toList]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr0, Option.getD_some]; rfl
          rw [hGetJ]
          have hLenV : (B.st (i.cast (hBL.trans hKK).symm)).ddsV.length = ei.size + 1 := by rw [(B.st _).hLen]; exact congrArg (· + 1) hMi.2.1
          have hV1 : (B'.st (u.cast hB'L.symm)).ddsV[j + 1]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast (hBL.trans hKK).symm)).ddsV[r0]'(by omega) := by simp only [hStV, List.getElem_reverse]; congr 1; omega
          have hV2 : (B'.st (u.cast hB'L.symm)).ddsV[j]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast (hBL.trans hKK).symm)).ddsV[r0 + 1]'(by omega) := by simp only [hStV, List.getElem_reverse]; congr 1; omega
          exact ⟨hV1.trans hPair.2, hV2.trans hPair.1⟩
        have hDDD' : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D'.m // v ∈ DeepSites D'} := ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij'
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D'.Face, g ∈ dddFaces D' ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
          have hf1 : f = 1 := hDddSz.symm.trans h1
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 h1
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 3 ∨ pk = 4 ∨ pk = 5 := by rw [hf1] at hPkM; simpa using hPkM
          have hZ (k : Nat) (hk : k < 3) :
              ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij')
                ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij ⟨k, hk⟩).val :=
            hZPermOk D' zBij' pk k hk
          have hgM' : reflectFaceEquiv D g ∈ dddFaces D' := by rw [reflectCover_dddFaces_eq]; exact Finset.mem_image_of_mem _ hgM
          have hgD' : dirE (reflectFaceEquiv D g) = {((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} := by
            ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro he; have hr := reflectCover_dirE_symm he
              rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D g) = g from rfl, hgD] at hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with h | h | h
              · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            · intro he
              have hDb := hgD; unfold dirE at hDb
              rcases he with rfl | rfl | rfl
              · exact reflectCover_directedEdge_swap D g (by rw [hDb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact reflectCover_directedEdge_swap D g (by rw [hDb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact reflectCover_directedEdge_swap D g (by rw [hDb]; exact Finset.mem_insert_self _ _)
          refine ⟨reflectFaceEquiv D g, hgM', ?_⟩; rw [hgD']
          let z k := ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zBij') ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
          have hZEq : ∀ (k : Nat) (hk : k < 3), z (d3Perm3 pk k) = (zBij ⟨k, hk⟩).val := fun k hk => hZ k hk
          have hTarget : ({((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} : Finset _) =
              {(z 0, z 1), (z 1, z 2), (z 2, z 0)} := by
            rcases hPk with rfl | rfl | rfl
            · have h0 : z 2 = (zBij 0).val := hZEq 0 (by decide)
              have h1 : z 1 = (zBij 1).val := hZEq 1 (by decide)
              have h2 : z 0 = (zBij 2).val := hZEq 2 (by decide)
              rw [h0, h1, h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
            · have h0 : z 0 = (zBij 0).val := hZEq 0 (by decide)
              have h1 : z 2 = (zBij 1).val := hZEq 1 (by decide)
              have h2 : z 1 = (zBij 2).val := hZEq 2 (by decide)
              rw [h0, h1, h2]
            · have h0 : z 1 = (zBij 0).val := hZEq 0 (by decide)
              have h1 : z 0 = (zBij 1).val := hZEq 1 (by decide)
              have h2 : z 2 = (zBij 2).val := hZEq 2 (by decide)
              rw [h0, h1, h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
          exact hTarget
        obtain ⟨sh', cap', hCap', hAl⟩ := hPackCap D' hT' ha0' hm30 ((reflectCover_deepCount D).trans hd3) hKF' B' hB'L _ _ diag' hCap1 hDiag' capA'F capB'F hCNe' hRI1_B' hCD1 zBij' (d3RevSig sig) (by rw [show (d3RevSig sig).length = sig.length from by simp [d3RevSig], hSigLen, hKK]) hMatch' hF' (d3RevSig_lt3 hSigLt3) pk hPEq hDDD'
        exact ⟨true, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, sh', cap', diag', hSiMem, hKK, hWF3, hEarsE, hCap', hDiag', hAl⟩

/-! ### Section 5: `md[79]` (`e1 = 1, c1 = 1`) Excised-Ear Closure -/

/-- For any `m = 30, B ≤ 17, e1 = 1, q0 = 0` cover, the single-ear cut vertex satisfies
`fanDegree D cd.sCut ≤ 2`, so its excised effective fan degree is `≤ 3 = cert.gmt ≤ 4 = cert.gmc`. -/
theorem singleEar_sCut_fanDegree_le_two_of_B_le_17 (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB17 : D.B ≤ 17)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) :
    let P := cPatch D hT ha0
    let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P
      (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)
    fanDegree D cd.sCut ≤ 2 := by
  intro P cd
  by_contra hGt; push Not at hGt
  have hMax := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
  have hGR : gReqByB D.B ≤ 4 := by unfold gReqByB; split_ifs <;> omega
  have hSCutLe : fanDegree D cd.sCut ≤ 4 :=
    (Finset.le_sup (f := fanDegree D) cd.sCut_shell).trans (hMax.trans hGR)
  obtain ⟨iCut, hiCut, _⟩ :=
    DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.exists_unique_rimIdx P cd.sCut_shell
  have hFan := singleEar_outer_fan_structure D P cd iCut
  rw [hiCut] at hFan
  obtain ⟨_, _, hStep, _, _⟩ := hFan.2.2 rfl
  set a := supIdx P ((finRotate P.size).symm iCut)
  set b := supIdx P iCut
  have h7 := seven_le_boundary D
  have haAdj : VoronoiAdjacent D.center cd.sCut (D.boundary.owner a) := by
    let iPrev := (finRotate P.size).symm iCut
    have hOwn : D.boundary.owner a = P.support iPrev := by
      exact DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev
    exact adjacent_of_face D (P.outsideFace iPrev)
      (fun he => (mem_interiorSites_iff D cd.sCut).mp (ShellSites_subset_interior D cd.sCut_shell) (he ▸ D.boundary.owner_boundary a))
      (by rw [P.outside_vertices iPrev, (finRotate P.size).apply_symm_apply iCut, hiCut]; simp)
      (by rw [P.outside_vertices iPrev, hOwn]; simp)
  have hbAdj : VoronoiAdjacent D.center cd.sCut (D.boundary.owner (ownerStep D (fanDegree D cd.sCut + 2) a)) := by
    rw [show ownerStep D (fanDegree D cd.sCut + 2) a = b by simpa using hStep]
    have hOwn : D.boundary.owner b = P.support iCut := by
      exact DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iCut
    exact adjacent_of_face D (P.outsideFace iCut)
      (fun he => (mem_interiorSites_iff D cd.sCut).mp (ShellSites_subset_interior D cd.sCut_shell) (he ▸ D.boundary.owner_boundary b))
      (by rw [P.outside_vertices iCut, hiCut]; simp)
      (by rw [P.outside_vertices iCut, hOwn]; simp)
  have hL1 : 1 ≤ fanDegree D cd.sCut + 2 := by omega
  have hL7 : fanDegree D cd.sCut + 2 ≤ 7 := by omega
  have hShort := chainPolarSpan_lt_two_arcsin_two_div_M0 D hT hL1 hL7 haAdj hbAdj
  exact angle_dlen4_two_edge_cap_excluded D hT hL1 (by omega) haAdj hbAdj hShort (by omega)

/-- Direct `excisedEar` closure parameterized by `cutPos:= e1EdgeIdx (cert.B - 1) word tCut rCut`
(self-contained copy matching `CyclicDP.WeightedDispatch.cyclicDP_excisedEar_e1EdgeIdx_closed`,
avoiding any dependency on `CyclicDP.WeightedDispatch`). -/
theorem cyclicDP_excisedEar_e1EdgeIdx_closed'
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (_he1 : singleEarCount D = 1) (_hq0 : quadCapCount D = 0)
    (idx : Nat) (hIdx : idx < cyclicDPAllPayloads.size)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[idx]'hIdx).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hE1Eq1 : cert.e1Flag = 1) (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hB : D.B = cert.B)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (skShift : Nat)
    (hWF : checkSkel301D3WF (cert.skels.getD skIdx default) cert.modeId = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D hT ha0 (cert.skels.getD skIdx default)
      cert.modeId hK skShift hWF kEar hEar word tCut rCut cutPos)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K, word.getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let i := (earFu0 sk cert.modeId + t) % sk.K
      ∀ lo hi, cert.gBounds.find? (fun (j, _, _) => j == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let sk := cert.skels.getD skIdx default
      ¬ ∃ t < sk.K,
        word.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
        word.getD ((t + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3) :
    False := by
  have hSound := DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
  have hNative := extract_cyclicDP_bundle cyclicDP_allPayloads_native_ok idx hIdx rfl
  obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
    native_checkK301FullFromPayload_raw_sound_ex hSound hNative
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hReady := k3ShardGuards_concrete.cyclicDP_ready_at idx hIdx rfl hDec hCert
  have hWfSk := (checkCyclicDPBundleReady_sound hReady hSkLt).1
  obtain ⟨i, _, _, ⟨rw⟩⟩ := hRawEx hSkLt
  set sk := cert.skels.getD skIdx default
  set mt := cert.mothers.getD cert.items[i].mid default
  set it := cert.items[i]
  set res := buildItem301RawGraph cert sk rw.raw.tb
  set rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 rw.raw.faceBounds rw.raw.bndBounds
  have hChkRaw : checkFixedSkeletonDP rawCert = true := rw.raw.hCheckRaw hWfSk
  have hSchema : checkDPSchemaMode rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
  have hRawK : rawCert.K = sk.K := rfl
  have hRawFilt : rawCert.filter = mkItem301Filter cert sk := rfl
  have hE1Ne : cert.e1Flag ≠ 0 := by omega
  have h7 := seven_le_boundary D
  have hB03 : 3 ≤ cert.B - 1 := by omega
  have hWLen : word.length = sk.K := align.hWLen
  have hWSum : word.sum = cert.B - 1 := by rw [← hB]; exact align.hWSum
  have hCutLt : cutPos < cert.B - 1 := by rw [align.hCutEq, ← hB]; exact Nat.mod_lt _ (by omega)
  have hFilt := wordMatchesDPFilter_k301_excisedEar hValid hE1Ne hWLen hWSum hCoreLe hTipBounds hGBounds hNoOrd00
  let stepCnt := (List.range sk.K).map fun t => stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % sk.K) 0)
  have hSecLen : stepCnt.length = sk.K := by simp [stepCnt]
  have hSecSum : stepCnt.sum = cert.B - 1 := by
    rw [step_edge_sum_eq (by have := (skel301D3Props_of_wf hWF).hK; omega) word hWLen, hWSum]
  have hStepCnt : ∀ t < sk.K, stepCnt.getD t 0 =
      befEdgeCount (k301LocalAt word t).1 + aftEdgeCount (k301LocalAt word ((t + 1) % sk.K)).1 :=
    fun t ht => by simp [stepCnt, List.getD, ht, k301LocalAt_fst, stepBndEdgeCount]
  let tr := buildE1MoveTrace sk.K cert.psiMode (cert.B - 1) cutPos word hB03 hCutLt hPsi
    stepCnt hSecLen hSecSum hStepCnt
  let match301 := skel301ExcisedMatch_of_cover D hT ha0 sk cert.modeId cert.psiMode hPsi
    hK skShift hWF kEar hEar word tCut rCut cutPos align
  have hPsiEq : (mkItem301Filter cert sk).psiMode = (if cert.psiMode == 0 then .off else .cutEp) := rfl
  have hB0Eq : D.B - 1 = cert.B - 1 := congrArg (· - 1) hB
  let e1Tr := buildE1StepTrace true (mkItem301Filter cert sk).psiMode (cert.B - 1) cutPos stepCnt
  let hTr1 : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.E1MoveTrace sk.K cert.e1Flag cert.psiMode word e1Tr :=
    hE1Eq1.symm ▸ tr
  have match301' : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
      D hT ha0 sk cert.modeId cert.psiMode cert.e1Flag hK skShift false kEar hEar word e1Tr hTr1 := by
    have hGen : ∀ (e1 : Nat) (hE : e1 = 1) (t0 : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.E1MoveTrace sk.K 1 cert.psiMode word e1Tr),
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
          D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift false kEar hEar word e1Tr t0 →
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
          D hT ha0 sk cert.modeId cert.psiMode e1 hK skShift false kEar hEar word e1Tr (hE.symm ▸ t0) := by
      rintro _ rfl _ h; exact h
    have hM1 : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
        D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift false kEar hEar word e1Tr tr := by
      have hGenB : ∀ (b1 b2 : Nat) (hb : b1 = b2)
          (hb1 : 3 ≤ b1) (hb2 : 3 ≤ b2) (hc1 : cutPos < b1) (hc2 : cutPos < b2)
          (hs1 : stepCnt.sum = b1) (hs2 : stepCnt.sum = b2),
          DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
            D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift false kEar hEar word
            (buildE1StepTrace true (if (cert.psiMode == 0) = true then .off else .cutEp) b1 cutPos stepCnt)
            (buildE1MoveTrace sk.K cert.psiMode b1 cutPos word hb1 hc1 hPsi stepCnt hSecLen hs1 hStepCnt) →
          DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch
            D hT ha0 sk cert.modeId cert.psiMode 1 hK skShift false kEar hEar word
            (buildE1StepTrace true (if (cert.psiMode == 0) = true then .off else .cutEp) b2 cutPos stepCnt)
            (buildE1MoveTrace sk.K cert.psiMode b2 cutPos word hb2 hc2 hPsi stepCnt hSecLen hs2 hStepCnt) := by
        intro b1 b2 hb hb1 hb2 hc1 hc2 hs1 hs2 h; subst hb; exact h
      exact hGenB (D.B - 1) (cert.B - 1) hB0Eq (by omega) hB03 (by rw [align.hCutEq]; exact Nat.mod_lt _ (by omega)) hCutLt (by rw [hB0Eq]; exact hSecSum) hSecSum match301
    exact hGen cert.e1Flag hE1Eq1 tr hM1
  obtain ⟨termSpec, hComp, hTel⟩ := cyclicDP_telescoping_auto_excisedEar D hT ha0
    hValid hE1Ne hWfSk hK hEar hWLen (by omega)
    ⟨cert.B - 1, cutPos, stepCnt, rfl⟩ hTr1 rw hFilt match301'
  have hE1True : rawCert.filter.e1Flag = true := by
    simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hE1Ne]
  let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift false
  let w := k301_cycle_witness_of_online_complete_e1 D rawCert hFilterK hK3
    hE1True dpSh false word hWLen (by omega) (cert.B - 1) cutPos
    hB03 hCutLt stepCnt (by simpa [hRawK] using hSecLen) hSecSum
    (fun t ht => by simp [stepCnt, List.getD, hRawK ▸ ht, hRawK])
    k301LocalCode termSpec hComp (by rw [hRawFilt]; exact hFilt)
  refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
  have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
  subst hj0; exact hTel

/-! ### Section 6: Real-Data Checks (`36` Bundles, `3` Groups, `17` Catalogs) & `7/7` Closure -/

/-- All `36` peeled `k3Weighted` bundles decode cleanly with `noOrd00 = 0`, `psiMode = 0`,
`d = 3`, `K = Kp + ears.size`, and exact `(B, K, Kp, e1, c2, gmc, gmt, gBounds)`. -/
def checkPeeled36Headers : Bool :=
  let chk (si B K Kp eSz e1 c2 gmc gmt gbEmp : Nat) : Bool :=
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      c.B == B && c.e1Flag == e1 && c.c2Flag == c2 && c.psiMode == 0 && c.noOrd00 == 0 &&
      c.gmc == gmc && c.gmt == gmt && (if gbEmp == 1 then c.gBounds.isEmpty else true) &&
      c.skels.toList.all fun sk : Skel301 =>
        sk.d == 3 && sk.K == K && sk.Kp == Kp && sk.ears.size == eSz
  -- `md[20]`
  chk 33 16 11 10 1 0 0 3 3 1 && chk 34 16 11 10 1 0 0 3 3 1 &&
  chk 0  16 11 10 1 0 0 3 3 1 && chk 1  16 11 10 1 0 0 3 3 1 &&
  chk 35 16 11 10 1 0 0 3 3 0 && chk 11 16 11 10 1 0 0 3 3 0 &&
  chk 21 16 11 10 1 0 0 3 3 0 && chk 36 16 11 10 1 0 0 3 3 0 &&
  -- `md[21]`
  chk 24 16 11 9  2 0 0 2 2 1 && chk 39 16 11 9  2 0 0 2 2 1 && chk 4  16 11 9  2 0 0 3 3 1 &&
  -- `md[22]`
  chk 41 16 9  9  0 0 1 2 2 1 && chk 28 16 9  9  0 0 1 3 3 1 &&
  -- `md[67]`
  chk 22 17 10 9  1 0 0 3 3 1 && chk 12 17 10 9  1 0 0 3 3 1 &&
  chk 13 17 10 9  1 0 0 3 3 1 && chk 37 17 10 9  1 0 0 3 3 1 &&
  chk 23 17 10 9  1 0 0 3 3 0 && chk 38 17 10 9  1 0 0 3 3 0 &&
  chk 2  17 10 9  1 0 0 3 3 0 && chk 3  17 10 9  1 0 0 3 3 0 && chk 14 17 10 9  1 0 0 3 3 0 &&
  chk 29 17 10 9  1 0 0 4 4 1 && chk 42 17 10 9  1 0 0 4 4 1 &&
  chk 30 17 10 9  1 0 0 4 4 0 && chk 18 17 10 9  1 0 0 4 4 0 &&
  chk 43 17 10 9  1 0 0 4 4 0 && chk 8  17 10 9  1 0 0 4 4 0 &&
  chk 31 17 10 9  1 0 0 4 4 0 && chk 44 17 10 9  1 0 0 4 4 0 &&
  -- `md[68]`
  chk 40 17 10 8  2 0 0 2 2 1 && chk 32 17 10 8  2 0 0 3 3 1 &&
  -- `md[69]`
  chk 5  17 8  8  0 0 1 2 2 1 && chk 6  17 8  8  0 0 1 4 4 1 && chk 17 17 8  8  0 0 1 4 4 1 &&
  -- `md[79]`
  chk 7  17 10 9  1 1 0 4 3 1

theorem peeled36_headers_ok : checkPeeled36Headers = true := by native_decide

def skel301Eq (a b : Skel301) : Bool :=
  a.d == b.d && a.K == b.K && a.Kp == b.Kp && a.cSS == b.cSS &&
  a.hShell == b.hShell && a.i2f == b.i2f && a.ears == b.ears &&
  a.isTip == b.isTip && a.portType == b.portType && a.shellAdjDeep == b.shellAdjDeep &&
  a.dssDeep == b.dssDeep && a.dssLeftIsSdd == b.dssLeftIsSdd && a.dssRightIsSdd == b.dssRightIsSdd &&
  a.sddEdgeNbrs == b.sddEdgeNbrs && a.dddEdgeNbrs == b.dddEdgeNbrs && a.degD == b.degD

def checkGBoundsGroupSameSkel (sis : List Nat) (expB expK expG : Nat) : Bool :=
  match sis.head?.bind fun si => cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
  | none => false
  | some c0 =>
    let sk0 := c0.skels.getD 0 default
    c0.B == expB && c0.modeId == 3 && c0.e1Flag == 0 && c0.c2Flag == 0 &&
    c0.psiMode == 0 && c0.noOrd00 == 0 && c0.gmc == expG && c0.gmt == expG &&
    c0.skels.size == 1 && sk0.K == expK && sk0.ears == #[(0, 1)] && sk0.i2f.getD 0 0 == 0 &&
    sis.all fun si =>
      match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
      | none => false
      | some c =>
        c.B == c0.B && c.modeId == c0.modeId && c.e1Flag == 0 && c.c2Flag == 0 &&
        c.psiMode == 0 && c.noOrd00 == 0 && c.gmc == c0.gmc && c.gmt == c0.gmt &&
        c.skels.size == 1 && skel301Eq (c.skels.getD 0 default) sk0

theorem gBounds3_same_skel_ok :
    checkGBoundsGroupSameSkel [35, 11, 21, 36] 16 11 3 = true ∧
    checkGBoundsGroupSameSkel [23, 38, 2, 3, 14] 17 10 3 = true ∧
    checkGBoundsGroupSameSkel [30, 18, 43, 8, 31, 44] 17 10 4 = true := by native_decide

/-- Soundness of `skel301Eq` (all fields used by `D3CleanCoreAlign` & `earFu0` & `sk.hShell` match!). -/
private lemma skel301_same_data {a b : Skel301} (h : skel301Eq a b = true) :
    a.d = b.d ∧ a.K = b.K ∧ a.Kp = b.Kp ∧ a.cSS = b.cSS ∧
    a.hShell = b.hShell ∧ a.i2f = b.i2f ∧ a.ears = b.ears ∧
    a.isTip = b.isTip ∧ a.portType = b.portType ∧ a.shellAdjDeep = b.shellAdjDeep ∧
    a.dssDeep = b.dssDeep ∧ a.dssLeftIsSdd = b.dssLeftIsSdd ∧ a.dssRightIsSdd = b.dssRightIsSdd ∧
    a.sddEdgeNbrs = b.sddEdgeNbrs ∧ a.dddEdgeNbrs = b.dddEdgeNbrs ∧ a.degD = b.degD := by
  unfold skel301Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  tauto

/-- All `17` exact `(sig, ear)` catalog-coverage checks (`0` misses across `1,879` pairs!). -/
theorem cov_md20_f0_ok : checkCyclicDPCoversCoreEarSigs [33, 34] 0 1 10 (enumD3F0CoreTups 10 (exclTuplesOf 6)) = true := by native_decide
theorem cov_md20_f1_ok : checkCyclicDPCoversCoreEarSigs [0, 1, 35, 11, 21, 36] 1 1 10 (enumD3F1CoreTups 10 (exclTuplesOf 0)) = true := by native_decide
theorem cov_md21_f0_ok : checkCyclicDPCoversCoreEarSigs [24] 0 2 9 (enumD3F0CoreTups 9 (exclTuplesOf 8)) = true := by native_decide
theorem cov_md21_f1_le2_ok : checkCyclicDPCoversCoreEarSigs [39] 1 2 9 (enumD3F1CoreTups 9 (exclTuplesOf 9)) = true := by native_decide
theorem cov_md21_f1_g3_ok : checkCyclicDPCoversCoreEarSigs [4] 1 2 9 (enumD3F1CoreTups 9 (exclTuplesOf 203)) = true := by native_decide
theorem cov_md22_f0_le2_ok : checkCyclicDPCoversCoreEarSigs [41, 28] 0 0 9 (enumD3F0CoreTups 9 (exclTuplesOf 190)) = true := by native_decide
theorem cov_md22_f1_le2_ok : checkCyclicDPCoversCoreEarSigs [41, 28] 1 0 9 (enumD3F1CoreTups 9 (exclTuplesOf 190)) = true := by native_decide
theorem cov_md22_f1_g3_ok : checkCyclicDPCoversCoreEarSigs [28] 1 0 9 (enumD3F1CoreTups 9 (exclTuplesOf 191)) = true := by native_decide
theorem cov_md67_f0_le3_ok : checkCyclicDPCoversCoreEarSigs [22, 12] 0 1 9 (enumD3F0CoreTups 9 (exclTuplesOf 7)) = true := by native_decide
theorem cov_md67_f1_le3_ok : checkCyclicDPCoversCoreEarSigs [13, 37, 23, 38, 2, 3, 14] 1 1 9 (enumD3F1CoreTups 9 (exclTuplesOf 1)) = true := by native_decide
theorem cov_md67_f0_g4_ok : checkCyclicDPCoversCoreEarSigs [29, 42, 30, 18, 43, 8, 31, 44] 0 1 9 (enumD3F0CoreTups 9 (exclTuplesOf 195)) = true := by native_decide
theorem cov_md67_f1_g4_ok : checkCyclicDPCoversCoreEarSigs [29, 42, 30, 18, 43, 8, 31, 44] 1 1 9 (enumD3F1CoreTups 9 (exclTuplesOf 195)) = true := by native_decide
theorem cov_md68_f1_le2_ok : checkCyclicDPCoversCoreEarSigs [40] 1 2 8 (enumD3F1CoreTups 8 (exclTuplesOf 10)) = true := by native_decide
theorem cov_md68_f1_g3_ok : checkCyclicDPCoversCoreEarSigs [32] 1 2 8 (enumD3F1CoreTups 8 (exclTuplesOf 154)) = true := by native_decide
theorem cov_md69_f1_le2_ok : checkCyclicDPCoversCoreEarSigs [5, 6, 17] 1 0 8 (enumD3F1CoreTups 8 (exclTuplesOf 192)) = true := by native_decide
theorem cov_md69_f1_g34_ok : checkCyclicDPCoversCoreEarSigs [6, 17] 1 0 8 (enumD3F1CoreTups 8 (exclTuplesOf 193)) = true := by native_decide
theorem cov_md79_f1_ok : checkCyclicDPCoversCoreEarSigs [7] 1 1 9 (enumD3F1CoreTups 9 (exclTuplesOf 194)) = true := by native_decide

/-- `fd[191, 192, 193]` contain zero `gIdx = 1` (`f = 0`) tuples. -/
theorem f0_empty_fd191_192_193_ok :
    enumD3F0CoreTups 9 (exclTuplesOf 191) = [] ∧
    enumD3F0CoreTups 8 (exclTuplesOf 192) = [] ∧
    enumD3F0CoreTups 8 (exclTuplesOf 193) = [] := by native_decide

/-- Helper: `reflectCover` preserves `maxCoreFanDegree` and `maxTipFanDegree`. -/
private lemma reflectCover_maxCore_maxTip (D : C30) (hR : D.rho < DiskCovering.N30.Root.upperRadius) :
    maxCoreFanDegree (reflectCover D) = maxCoreFanDegree D ∧
    maxTipFanDegree (reflectCover D) = maxTipFanDegree D := by
  classical
  have hS : ShellSites (reflectCover D) = ShellSites D := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_ShellSites D
  have hP : singlePocketSites (reflectCover D) = singlePocketSites D := by
    refine Finset.ext fun x => ?_
    simp only [singlePocketSites, pureShellSites, Finset.mem_filter]
    rw [hS, reflectCover_DeepSites]
    constructor
    · rintro ⟨⟨hxS, hxND⟩, hxNP⟩
      refine ⟨⟨hxS, fun v hv ha => hxND v hv ?_⟩, fun t ht ha => hxNP t ?_ ?_⟩
      · exact mem_neighbors.mp (by rw [reflectCover_neighbors D x]; exact mem_neighbors.mpr ha)
      · exact ⟨ht.1, fun v hv ha' => ht.2 v hv (mem_neighbors.mp (by rw [← reflectCover_neighbors D t]; exact mem_neighbors.mpr ha'))⟩
      · exact mem_neighbors.mp (by rw [reflectCover_neighbors D x]; exact mem_neighbors.mpr ha)
    · rintro ⟨⟨hxS, hxND⟩, hxNP⟩
      refine ⟨⟨hxS, fun v hv ha => hxND v hv ?_⟩, fun t ht ha => hxNP t ?_ ?_⟩
      · exact mem_neighbors.mp (by rw [← reflectCover_neighbors D x]; exact mem_neighbors.mpr ha)
      · exact ⟨ht.1, fun v hv ha' => ht.2 v (reflectCover_DeepSites D ▸ hv) (mem_neighbors.mp (by rw [reflectCover_neighbors D t]; exact mem_neighbors.mpr ha'))⟩
      · exact mem_neighbors.mp (by rw [← reflectCover_neighbors D x]; exact mem_neighbors.mpr ha)
  refine ⟨?_, ?_⟩
  · unfold maxCoreFanDegree; rw [hS, hP]
    exact Finset.sup_congr rfl fun s _ => reflectCover_fanDegree D hR s
  · unfold maxTipFanDegree; rw [hP]
    exact Finset.sup_congr rfl fun s _ => reflectCover_fanDegree D hR s

/-- Helper: close any clean `c1 ∈ {1, 2}` slice (`noOrd00 = 0`, `psiMode = 0`, optional `d3GBoundsGroups`). -/
private theorem close_clean_peeled {sis freeSis grpSis : List Nat} {f c1 K B gCoreMax gTipMax : Nat}
    {excl : List (List Nat)} {optGrp : Option DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.D3GBoundsGroup}
    (hc1_12 : c1 = 1 ∨ c1 = 2)
    (hSiPart : ∀ si ∈ sis, si ∈ freeSis ∨ si ∈ grpSis)
    (hFreeInfo : ∀ (si : Nat) (hSL : si < cyclicDPAllPayloads.size), si ∈ freeSis →
      ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
      ∀ (c : K301FullCert), decodeK301FullCert d = some c →
        c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 0 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
        gCoreMax ≤ c.gmc ∧ gTipMax ≤ c.gmt ∧ gTipMax ≤ c.gmc ∧ c.gBounds = [])
    (hGrpInfo : ∀ grp, optGrp = some grp →
      grp ∈ d3GBoundsGroups ∧
      grp.isTip.length = K ∧
      (∀ i < K, grp.isTip.getD i false = (i == 1)) ∧
      (gCoreMax ≤ grp.gMaxReq.toNat ∧ gTipMax ≤ grp.gMaxReq.toNat) ∧
      (∀ (bIdx si : Nat) (hSL : si < cyclicDPAllPayloads.size),
        bIdx ∈ grp.bundleIdxs → cyclicDPAptToShard[bIdx]? = some si →
        ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
        ∀ (c : K301FullCert), decodeK301FullCert d = some c →
          c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 0 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
          gCoreMax ≤ c.gmc ∧ gTipMax ≤ c.gmt ∧ gTipMax ≤ c.gmc ∧ c.skels.size = 1) ∧
      (∀ (si : Nat) (hSL : si < cyclicDPAllPayloads.size), si ∈ grpSis →
        ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
        ∀ (c : K301FullCert), decodeK301FullCert d = some c →
          c.skels.size = 1 ∧ c.modeId = 3 ∧
          (c.skels.getD 0 default).ears = #[(0, 1)] ∧ (c.skels.getD 0 default).i2f.getD 0 0 = 0 ∧
          ∀ (bIdx siF : Nat) (hSFL : siF < cyclicDPAllPayloads.size),
            bIdx ∈ grp.bundleIdxs → cyclicDPAptToShard[bIdx]? = some siF →
            ∀ (dF : Array Int), (cyclicDPAllPayloads[siF]'hSFL).decode = some dF →
            ∀ (cF : K301FullCert), decodeK301FullCert dF = some cF →
              cF.modeId = c.modeId ∧ skel301Eq (cF.skels.getD 0 default) (c.skels.getD 0 default) = true))
    (hNoGrp : optGrp = none → grpSis = [])
    (hCat : (checkCyclicDPCoversCoreEarSigs sis f c1 (K - c1) (enumD3F0CoreTups (K - c1) excl) = true ∧ f = 0) ∨
            (checkCyclicDPCoversCoreEarSigs sis f c1 (K - c1) (enumD3F1CoreTups (K - c1) excl) = true ∧ f = 1))
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = B) (hK : shellCount D = K) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = c1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hGC : maxCoreFanDegree D ≤ gCoreMax) (hGT : maxTipFanDegree D ≤ gTipMax)
    (hF : (dddFaces D).card = f)
    (hInExcl : d3CoreTupleList D hT hm30 hd3 ∈ excl) : False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩, hTipS, hCoreS⟩ :=
    d3_c1_pos_cleanCoreAlign_of_cover hc1_12 hCat D hT ha0 hm30 hd3 hc1 hc2 (Or.inl hClean) hK hF hInExcl
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hB' : D'.B = B := by cases mir <;> [exact hB; exact (reflectCover_B D).trans hB]
  have hK' : shellCount D' = K := by cases mir <;> [exact hK; exact (reflectCover_shellCount D).trans hK]
  have he1' : singleEarCount D' = 0 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hClean' : oooBoundaryEdges D' = ∅ := oooBoundaryEdges_empty_of_counts_zero D' hT' he1' hq0'
  have hGC' : maxCoreFanDegree D' ≤ gCoreMax := by
    have hEq : maxCoreFanDegree D' = maxCoreFanDegree D := by
      cases mir <;> [rfl; exact (reflectCover_maxCore_maxTip D hT.1).1]
    rw [hEq]; exact hGC
  have hGT' : maxTipFanDegree D' ≤ gTipMax := by
    have hEq : maxTipFanDegree D' = maxTipFanDegree D := by
      cases mir <;> [rfl; exact (reflectCover_maxCore_maxTip D hT.1).2]
    rw [hEq]; exact hGT
  let sk0 : Skel301 := cert.skels[skIdx]'hSkLt
  have hSkEq : cert.skels.getD skIdx default = sk0 := by simp [sk0, Array.getD, hSkLt]
  have hKF : shellCount D' = sk0.K := hK'.trans hKK
  have hWFF : checkSkel301D3WF sk0 cert.modeId = true := hWF
  have alignF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' sk0 cert.modeId hKF skShift hWFF := align
  obtain ⟨hHShell, hTipsGe1⟩ := clean_hHShell_and_tips_of_align D' hT' ha0' hClean' sk0 cert.modeId hKF skShift hWFF alignF
  have hCoreBnd (i : Nat) (hi : i < sk0.K)
      (hNot : i ∉ (mkSkelMeta301 sk0 cert.modeId).earFm) :
      fanDegree D' (canonicalDihedralRing D' hT' ha0' hKF skShift false ⟨i, hi⟩) ≤ gCoreMax := by
    have hNS := hCoreS i hi hNot
    have hM : canonicalDihedralRing D' hT' ha0' hKF skShift false ⟨i, hi⟩ ∈ ShellSites D' \ singlePocketSites D' :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ((cPatch D' hT' ha0').vertex_mem _)).2, by simpa [sk0, Nat.mod_eq_of_lt hi] using hNS⟩
    exact (Finset.le_sup (f := fanDegree D') hM).trans hGC'
  have hTipBnd (fm : Nat) (hfm : fm ∈ (mkSkelMeta301 sk0 cert.modeId).earFm) :
      fanDegree D' (canonicalDihedralRing D' hT' ha0' hKF skShift false ⟨fm % sk0.K, Nat.mod_lt _ (hKF ▸ shellCount_pos_of_residual D' hT')⟩) ≤ gTipMax := by
    have hIn := hTipS fm hfm
    exact (Finset.le_sup (f := fanDegree D') hIn).trans hGT'
  have hWordMax (sG : Nat) (hC : gCoreMax ≤ sG) (hT_ : gTipMax ≤ sG) :
      ∀ i < sk0.K,
        (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 ≤ sG := by
    intro i hi; rw [canonicalDihedralWord_getD D' hT' ha0' hKF skShift false hi]
    by_cases hTip : i ∈ (mkSkelMeta301 sk0 cert.modeId).earFm
    · have h1 := hTipBnd i hTip; simp only [Nat.mod_eq_of_lt hi] at h1; exact h1.trans hT_
    · exact (hCoreBnd i hi hTip).trans hC
  have hCloseWith (siF : Nat) (hSFL : siF < cyclicDPAllPayloads.size)
      (dF : Array Int) (hDecF : (cyclicDPAllPayloads[siF]'hSFL).decode = some dF)
      (cF : K301FullCert) (hCertF : decodeK301FullCert dF = some cF)
      (hCB : cF.B = B) (hCE1 : cF.e1Flag = 0) (hCC2 : cF.c2Flag = 0)
      (hCPsi : cF.psiMode = 0) (hCNo00 : cF.noOrd00 = 0)
      (hCGmc : gCoreMax ≤ cF.gmc) (hCGmt : gTipMax ≤ cF.gmt) (hCGmtC : gTipMax ≤ cF.gmc)
      (hSkLtF : skIdx < cF.skels.size)
      (hModeEq : cF.modeId = cert.modeId)
      (hSkDataEq : skel301Eq (cF.skels.getD skIdx default) (cert.skels.getD skIdx default) = true)
      (hGB : ∀ (i lo hi : Nat), (i, lo, hi) ∈ cF.gBounds →
        lo ≤ (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 ∧
        (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 ≤ hi) : False := by
    have hSD := skel301_same_data hSkDataEq
    have hSkEqS : cF.skels.getD skIdx default = sk0 := by
      rw [hSkEq] at hSD
      cases ha : cF.skels.getD skIdx default; cases hb : sk0
      rw [ha, hb] at hSD; dsimp only at hSD
      rcases hSD with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
      simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
    have hKFF : shellCount D' = (cF.skels.getD skIdx default).K := by rw [hSkEqS]; exact hKF
    have hWFFF : checkSkel301D3WF (cF.skels.getD skIdx default) cF.modeId = true := by rw [hSkEqS, hModeEq]; exact hWFF
    have alignFF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' (cF.skels.getD skIdx default) cF.modeId hKFF skShift hWFFF := by
      have hGen : ∀ (s1 s2 : Skel301) (m1 m2 : Nat) (hS : s1 = s2) (hM : m1 = m2)
          (hK1 : shellCount D' = s1.K) (hK2 : shellCount D' = s2.K)
          (hW1 : checkSkel301D3WF s1 m1 = true) (hW2 : checkSkel301D3WF s2 m2 = true),
          DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' s2 m2 hK2 skShift hW2 →
          DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' s1 m1 hK1 skShift hW1 := by
        rintro _ _ _ _ rfl rfl _ _ _ _ a; exact a
      exact hGen _ _ _ _ hSkEqS hModeEq hKFF hKF hWFFF hWFF alignF
    have hHSF : (cF.skels.getD skIdx default).hShell = canonicalDihedralHShell D' hT' ha0' hKFF skShift false := by
      have hGen : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (hK1 : shellCount D' = s1.K) (hK2 : shellCount D' = s2.K),
          s2.hShell = canonicalDihedralHShell D' hT' ha0' hK2 skShift false →
          s1.hShell = canonicalDihedralHShell D' hT' ha0' hK1 skShift false := by rintro _ _ rfl _ _ h; exact h
      exact hGen _ _ hSkEqS hKFF hKF hHShell
    have hReady := k3ShardGuards_concrete.cyclicDP_ready_at siF hSFL rfl hDecF hCertF
    have hEarTips := (checkCyclicDPBundleReady_sound hReady hSkLtF).2
    have hMaxLe : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D' ≤ cF.gmc := by
      classical
      have hPart : ShellSites D' = (ShellSites D' \ singlePocketSites D') ∪ singlePocketSites D' :=
        (Finset.sdiff_union_of_subset ((pureShell_eq_singlePocket_of_c2_zero D' hT' (by cases mir <;> exact hm30) (by cases mir <;> [exact hc2; exact (reflectCover_doublePocketCount D).trans hc2])).1.symm ▸ Finset.filter_subset _ _)).symm
      change (ShellSites D').sup (fanDegree D') ≤ cF.gmc
      rw [hPart, Finset.sup_union, sup_le_iff]
      exact ⟨hGC'.trans hCGmc, hGT'.trans hCGmtC⟩
    have hGmtAll : ∀ fm ∈ (mkSkelMeta301 (cF.skels.getD skIdx default) cF.modeId).earFm,
        (canonicalDihedralWord D' hT' ha0' hKFF skShift false).getD fm 0 ≤ cF.gmt := fun fm hfm => by
      have hL : fm < sk0.K := by
        have hWF0' := skel301D3Props_of_wf hWFF
        have hFmMem : fm ∈ sk0.ears.toList.map (·.2) := by
          rw [hSkEqS, hModeEq] at hfm; unfold mkSkelMeta301 at hfm; simpa using hfm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hFmMem
        rw [(hWF0'.hEars p hp).2.1]; exact Nat.mod_lt _ (by have := hWF0'.hK; omega)
      rw [canonicalDihedralWord_getD D' hT' ha0' hKFF skShift false (by rw [hSkEqS]; exact hL)]
      have h := hTipBnd fm (by rwa [hSkEqS, hModeEq] at hfm)
      have hGenR : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (h1 : shellCount D' = s1.K) (h2 : shellCount D' = s2.K) (hf1 : fm < s1.K) (hf2 : fm < s2.K),
          canonicalDihedralRing D' hT' ha0' h1 skShift false ⟨fm, hf1⟩ =
          canonicalDihedralRing D' hT' ha0' h2 skShift false ⟨fm % s2.K, Nat.mod_lt _ (h2 ▸ shellCount_pos_of_residual D' hT')⟩ := by
        rintro _ _ rfl _ _ _ hf2; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hf2).symm
      rw [hGenR _ _ hSkEqS hKFF hKF (by rw [hSkEqS]; exact hL) hL]; exact h.trans hCGmt
    have hMatch0 := skel301CleanMatch_of_cover D' hT' ha0' hClean' (cF.skels.getD skIdx default) cF.modeId hKFF skShift hWFFF alignFF
    have hMatch : DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.Skel301CleanMatch
        D' hT' ha0' (cF.skels.getD skIdx default) cF.modeId cF.psiMode hKFF skShift false := by
      rw [hCPsi]; exact hMatch0
    have hGB' : ∀ (i lo hi : Nat), (i, lo, hi) ∈ cF.gBounds →
        lo ≤ (canonicalDihedralWord D' hT' ha0' hKFF skShift false).getD i 0 ∧
        (canonicalDihedralWord D' hT' ha0' hKFF skShift false).getD i 0 ≤ hi := by
      have hGen : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (hK1 : shellCount D' = s1.K) (hK2 : shellCount D' = s2.K),
          (∀ (i lo hi : Nat), (i, lo, hi) ∈ cF.gBounds →
            lo ≤ (canonicalDihedralWord D' hT' ha0' hK2 skShift false).getD i 0 ∧
            (canonicalDihedralWord D' hT' ha0' hK2 skShift false).getD i 0 ≤ hi) →
          (∀ (i lo hi : Nat), (i, lo, hi) ∈ cF.gBounds →
            lo ≤ (canonicalDihedralWord D' hT' ha0' hK1 skShift false).getD i 0 ∧
            (canonicalDihedralWord D' hT' ha0' hK1 skShift false).getD i 0 ≤ hi) := by rintro _ _ rfl _ _ h; exact h
      exact hGen _ _ hSkEqS hKFF hKF hGB
    exact k3_cyclicDP_cell_assembly_closed DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound D' hT' ha0'
      cyclicDP_allPayloads_native_ok siF hSFL rfl hDecF hCertF hReady hSkLtF
      (.cleanOrd he1' hq0' hCE1 hCC2 (hB'.trans hCB.symm) hKFF skShift false
        hHSF hEarTips hMaxLe hGmtAll hGB'
        (fun h => absurd hCNo00 h) hMatch)
  rcases hSiPart si hSiMem with hF | hG
  · obtain ⟨hCB, hCE1, hCC2, hCPsi, hCNo00, hCGmc, hCGmt, hCGmtC, hGBE⟩ := hFreeInfo si hSiLt hF data hDec cert hCert
    exact hCloseWith si hSiLt data hDec cert hCert hCB hCE1 hCC2 hCPsi hCNo00 hCGmc hCGmt hCGmtC hSkLt rfl
      (by unfold skel301Eq; simp) (by rw [hGBE]; simp)
  · cases hOG : optGrp with
    | none => rw [hNoGrp hOG] at hG; cases hG
    | some grp =>
      obtain ⟨hGrpMem, hGrpLen, hGrpTip, ⟨hGM1, hGM2⟩, hGrpB, hSiB⟩ := hGrpInfo grp hOG
      obtain ⟨hSz1, hM3, hE01, hI0, hEqAll⟩ := hSiB si hSiLt hG data hDec cert hCert
      have hSk0 : skIdx = 0 := by omega
      subst hSk0
      have hWLen : (canonicalDihedralWord D' hT' ha0' hK' skShift false).length = grp.isTip.length := by
        rw [canonicalDihedralWord_length, hGrpLen]
      have hWordEqK : canonicalDihedralWord D' hT' ha0' hK' skShift false =
          canonicalDihedralWord D' hT' ha0' hKF skShift false := by
        have hGen : ∀ (k1 k2 : Nat) (hE : k1 = k2) (h1 : shellCount D' = k1) (h2 : shellCount D' = k2),
            canonicalDihedralWord D' hT' ha0' h1 skShift false = canonicalDihedralWord D' hT' ha0' h2 skShift false := by
          rintro _ _ rfl _ _; rfl
        exact hGen K sk0.K hKK hK' hKF
      have hLeGrp : ∀ i < grp.isTip.length, (canonicalDihedralWord D' hT' ha0' hK' skShift false).getD i 0 ≤ grp.gMaxReq.toNat := by
        intro i hi; rw [hWordEqK]; exact hWordMax grp.gMaxReq.toNat hGM1 hGM2 i (by omega)
      have hTipGrp : ∀ i < grp.isTip.length, grp.isTip.getD i false = true →
          1 ≤ (canonicalDihedralWord D' hT' ha0' hK' skShift false).getD i 0 := by
        intro i hi hT1; have hI1 : i = 1 := by simpa using (hGrpTip i (hGrpLen ▸ hi)).symm.trans hT1
        subst hI1
        have hFm1 : 1 ∈ (mkSkelMeta301 sk0 cert.modeId).earFm := by
          unfold mkSkelMeta301; simp [show sk0.ears = #[(0, 1)] by rw [← hSkEq]; exact hE01]
        have h := hTipsGe1 1 hFm1
        rw [hWordEqK, canonicalDihedralWord_getD D' hT' ha0' hKF skShift false (by omega)]
        simpa [Nat.mod_eq_of_lt (by omega : 1 < sk0.K)] using h
      obtain ⟨bIdx, siF, hSFL, dF, hDecF, cF, hCertF, hbM, hMap, hGBF⟩ :=
        k3Weighted_gBounds_select_of_group D' hT' ha0' hGrpMem (by
          have hNonneg : ∀ g ∈ d3GBoundsGroups, 0 ≤ g.gMaxReq := by decide +kernel
          exact Int.toNat_of_nonneg (hNonneg grp hGrpMem))
          hK' skShift false hWLen hLeGrp hTipGrp
      obtain ⟨hCB, hCE1, hCC2, hCPsi, hCNo00, hCGmc, hCGmt, hCGmtC, hSz1F⟩ := hGrpB bIdx siF hSFL hbM hMap dF hDecF cF hCertF
      obtain ⟨hModeEq, hSkEqB⟩ := hEqAll bIdx siF hSFL hbM hMap dF hDecF cF hCertF
      exact hCloseWith siF hSFL dF hDecF cF hCertF hCB hCE1 hCC2 hCPsi hCNo00 hCGmc hCGmt hCGmtC (by omega) hModeEq hSkEqB
        (fun i lo hi hm => by rw [← hWordEqK]; exact hGBF i lo hi hm)

/-- Helper: close any `singleCap` (`c2 = 1, c1 = 0, e1 = 0`) slice (`md[22, 69]`). -/
private theorem close_cap_peeled {sis : List Nat} {f K B gCoreMax : Nat} {excl : List (List Nat)}
    (hInfo : ∀ (si : Nat) (hSL : si < cyclicDPAllPayloads.size), si ∈ sis →
      ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
      ∀ (c : K301FullCert), decodeK301FullCert d = some c →
        c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 1 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
        gCoreMax ≤ c.gmc ∧ c.gmc = c.gmt ∧ c.gBounds = [] ∧ c.modeId = 3)
    (hCat : (checkCyclicDPCoversCoreEarSigs sis f 0 K (enumD3F0CoreTups K excl) = true ∧ f = 0) ∨
            (checkCyclicDPCoversCoreEarSigs sis f 0 K (enumD3F1CoreTups K excl) = true ∧ f = 1))
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = B) (hKFull : shellCount D = K + 2) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hGC : maxCoreFanDegree D ≤ gCoreMax)
    (hF : (dddFaces D).card = f)
    (hInExcl : d3CoreTupleList D hT hm30 hd3 ∈ excl) : False := by
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, shift, capIdx, diag, hSiMem, hKK, hWF3, hEarsE, hCapLt, hDiag, ⟨align⟩⟩ :=
    d3_cap_geomAlign_of_cover_peeled hCat D hT ha0 hm30 hd3 hc1 hc2 hClean hKFull hF hInExcl
  obtain ⟨hCB, hCE1, hCC2, hCPsi, hCNo00, hCGmc, hGeq, _, hMode3⟩ := hInfo si hSiLt hSiMem data hDec cert hCert
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hB' : D'.B = B := by cases mir <;> [exact hB; exact (reflectCover_B D).trans hB]
  have he1' : singleEarCount D' = 0 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hClean' : oooBoundaryEdges D' = ∅ := oooBoundaryEdges_empty_of_counts_zero D' hT' he1' hq0'
  have hc1' : singlePocketCount D' = 0 := by cases mir <;> [exact hc1; exact (reflectCover_singlePocketCount D).trans hc1]
  have hAllLe : ∀ s ∈ ShellSites D', fanDegree D' s ≤ gCoreMax := fun s hs => by
    have hSPEmp : singlePocketSites D' = ∅ := Finset.card_eq_zero.mp hc1'
    have hMaxEq : maxCoreFanDegree D' = maxCoreFanDegree D := by
      cases mir <;> [rfl; exact (reflectCover_maxCore_maxTip D hT.1).1]
    have hM : s ∈ ShellSites D' \ singlePocketSites D' := by rw [hSPEmp, Finset.sdiff_empty]; exact hs
    have hLe := Finset.le_sup (f := fanDegree D') hM
    change fanDegree D' s ≤ maxCoreFanDegree D' at hLe
    exact hLe.trans (hMaxEq.le.trans hGC)
  let sk0 : Skel301 := cert.skels[skIdx]'hSkLt
  have hSkEq : cert.skels.getD skIdx default = sk0 := by simp [sk0, Array.getD, hSkLt]
  have hKF : shellCount D' = sk0.K + 2 := by
    rw [← hKK]; cases mir <;> [exact hKFull; exact (reflectCover_shellCount D).trans hKFull]
  have hWFF : checkSkel301D3WF sk0 3 = true := hWF3
  have hEarsF : sk0.ears = #[] := hEarsE
  have alignF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CapGeomAlign D' hT' ha0' sk0 hKF shift capIdx diag hWFF := align
  have hMatch0 := skel301CapMatch_of_cover D' hT' ha0' hClean' sk0 hKF shift capIdx diag hWFF alignF
  have hMatch : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301CapMatch
      D' hT' ha0' sk0 cert.modeId hKF shift false capIdx diag := by
    rw [hMode3]; exact hMatch0
  have hReady := k3ShardGuards_concrete.cyclicDP_ready_at si hSiLt rfl hDec hCert
  have hWLe (j : Nat) (hj : j < sk0.K + 2) :
      (canonicalDihedralWord D' hT' ha0' hKF shift false).getD j 0 ≤ cert.gmc := by
    rw [canonicalDihedralWord_getD D' hT' ha0' hKF shift false hj]
    exact (hAllLe _ (Finset.mem_inter.mp ((cPatch D' hT' ha0').vertex_mem _)).2).trans hCGmc
  have hKFF : shellCount D' = (cert.skels.getD skIdx default).K + 2 := by rw [hSkEq]; exact hKF
  have hMatch' : DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301CapMatch
      D' hT' ha0' (cert.skels.getD skIdx default) cert.modeId hKFF shift false capIdx diag := by
    have hGen : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (h1 : shellCount D' = s1.K + 2) (h2 : shellCount D' = s2.K + 2),
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301CapMatch D' hT' ha0' s2 cert.modeId h2 shift false capIdx diag →
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301CapMatch D' hT' ha0' s1 cert.modeId h1 shift false capIdx diag := by
      rintro _ _ rfl _ _ h; exact h
    exact hGen _ _ hSkEq hKFF hKF hMatch
  have hWLe' (j : Nat) (hj : j < (cert.skels.getD skIdx default).K + 2) :
      (canonicalDihedralWord D' hT' ha0' hKFF shift false).getD j 0 ≤ cert.gmc := by
    have hGen : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (h1 : shellCount D' = s1.K + 2) (h2 : shellCount D' = s2.K + 2),
        (∀ j < s2.K + 2, (canonicalDihedralWord D' hT' ha0' h2 shift false).getD j 0 ≤ cert.gmc) →
        (∀ j < s1.K + 2, (canonicalDihedralWord D' hT' ha0' h1 shift false).getD j 0 ≤ cert.gmc) := by
      rintro _ _ rfl _ _ h; exact h
    exact hGen _ _ hSkEq hKFF hKF hWLe j hj
  have hKPosC : 0 < (cert.skels.getD skIdx default).K := by
    have := (skel301D3Props_of_wf hWFF).hK; rw [hSkEq]; omega
  have hCapLtC' : capIdx < (cert.skels.getD skIdx default).K := by rw [hSkEq]; exact hCapLt
  exact k3_cyclicDP_cell_assembly_closed DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound D' hT' ha0'
    cyclicDP_allPayloads_native_ok si hSiLt rfl hDec hCert hReady hSkLt
    (.singleCap he1' hq0' (by omega) (by rw [hSkEq]; exact hEarsF) (hB'.trans hCB.symm) hKFF shift false capIdx diag
      hCapLtC' hDiag
      (fun t ht => hWLe' (if t ≤ capIdx then t else t + 2)
        (by by_cases h : t ≤ capIdx
            · rw [ite_eq_left h]; exact Nat.lt_trans ht (Nat.lt_add_of_pos_right (by decide))
            · rw [ite_eq_right h]; exact Nat.add_lt_add_right ht 2))
      (by rw [← hGeq]; exact hWLe' (capIdx + 1) (by omega))
      (by rw [← hGeq]; exact hWLe' (capIdx + 2) (by omega))
      hMatch')

/-- Unconditional `modeId = 3` check on all `5` `singleCap` bundles (`[5, 6, 17, 28, 41]`). -/
theorem singleCap5_mode3_ok :
    [5, 6, 17, 28, 41].all (fun si =>
      match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
      | none => false | some c => c.modeId == 3) = true := by native_decide

/-- Clean helper reading a single bundle's header fields from `peeled36_headers_ok`. -/
private lemma peeled_hdr_get {si : Nat} (hSL : si < cyclicDPAllPayloads.size)
    {d : Array Int} (hD : (cyclicDPAllPayloads[si]'hSL).decode = some d)
    {c : K301FullCert} (hC : decodeK301FullCert d = some c)
    {P : K301FullCert → Bool}
    (hChk : (match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
             | none => false | some cert => P cert) = true) :
    P c = true := by
  rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hChk
  exact hChk

/-- Close `md[79]` (`B = 17, K = 10, d = 3, c1 = 1, c2 = 0, e1 = 1, q0 = 0, f = 1, gCore ≤ 3, gTip ≤ 3`)
conditioned ONLY on `fd[194]`. -/
theorem close_md79_of_fd194 (hPeel : K3WeightedK4Peel15Hyp)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB17 : D.B = 17) (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (hGC : maxCoreFanDegree D ≤ 3) (hGT1 : 1 ≤ maxTipFanDegree D) (hGT3 : maxTipFanDegree D ≤ 3)
    (hF1 : (dddFaces D).card = 1) : False := by
  classical
  have hInExcl := hPeel.fd194_excl D hT hm30 hd3 hB17 hK10 ha0 hc1 hc2 he1 hq0 hGC hGT1 hGT3 hF1
  have hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0) := Or.inr ⟨he1, hq0⟩
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨core⟩, hTipS, hCoreS⟩ :=
    d3_c1_pos_cleanCoreAlign_of_cover (Or.inl rfl) (Or.inr ⟨cov_md79_f1_ok, rfl⟩)
      D hT ha0 hm30 hd3 hc1 hc2 hBnd hK10 hF1 hInExcl
  have hEq7 : si = 7 := List.mem_singleton.mp hSiMem; subst hEq7
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hm30' : D'.m = 30 := by cases mir <;> exact hm30
  have hB17' : D'.B = 17 := by cases mir <;> [exact hB17; exact (reflectCover_B D).trans hB17]
  have hK10' : shellCount D' = 10 := by cases mir <;> [exact hK10; exact (reflectCover_shellCount D).trans hK10]
  have he1' : singleEarCount D' = 1 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hAllLe3 : ∀ s ∈ ShellSites D', fanDegree D' s ≤ 3 := fun s hs => by
    have hGC' : maxCoreFanDegree D' ≤ 3 := by
      cases mir <;> [exact hGC; exact (reflectCover_maxCore_maxTip D hT.1).1.le.trans hGC]
    have hGT' : maxTipFanDegree D' ≤ 3 := by
      cases mir <;> [exact hGT3; exact (reflectCover_maxCore_maxTip D hT.1).2.le.trans hGT3]
    by_cases hSP : s ∈ singlePocketSites D'
    · exact (Finset.le_sup (f := fanDegree D') hSP).trans hGT'
    · exact (Finset.le_sup (f := fanDegree D') (Finset.mem_sdiff.mpr ⟨hs, hSP⟩)).trans hGC'
  have hHdr := peeled_hdr_get hSiLt hDec hCert (P := fun c =>
    c.B == 17 && c.e1Flag == 1 && c.c2Flag == 0 && c.psiMode == 0 && c.noOrd00 == 0 &&
    c.gmc == 4 && c.gmt == 3 && c.gBounds.isEmpty) (by native_decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
  rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨hCB, hCE1⟩, _⟩, hCPsi⟩, hCNo00⟩, hCGmc⟩, hCGmt⟩, hGbEmp⟩
  have hGbNil : cert.gBounds = [] := by simpa using hGbEmp
  let sk0 : Skel301 := cert.skels[skIdx]'hSkLt
  have hSkEq : cert.skels.getD skIdx default = sk0 := by simp [sk0, Array.getD, hSkLt]
  have hKF : shellCount D' = sk0.K := hK10'.trans hKK
  have hWFF : checkSkel301D3WF sk0 cert.modeId = true := hWF
  have coreF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' sk0 cert.modeId hKF skShift hWFF := core
  obtain ⟨kEar, hEar, word, tCut, rCut, cutPos, ⟨alignF⟩⟩ :=
    d3ExcisedGeomAlign_of_core D' hT' ha0' sk0 cert.modeId hKF skShift hWFF he1' hq0' coreF
  let P := cPatch D' hT' ha0'
  have hSzP : P.size = sk0.K := (centralPatch_size_eq_shellCount P).trans hKF
  let cd := extractSingleEarCutData D' hT' (canonicalCoreCover D' hT' ha0') P
    (singleEar_oooBoundaryEdges_eq_of_cover D' hT' he1' hq0')
  let dpSh := dpShift sk0.K (earFu0 sk0 cert.modeId) skShift false
  have hKe : cd.kEar = kEar := by
    have h1 := cd.ooo_eq; rw [alignF.hOOO] at h1
    have hm : kEar ∈ ({boundaryPrev D' cd.kEar, cd.kEar} : Finset _) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine hm.elim (fun h => (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D' hEar ?_).elim) (·.symm)
    rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' cd.kEar]; exact cd.isSingle.1
  have hFBackEq : alignF.chordFace = cd.fBack := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; dsimp only at hDirBack; simp only [and_self, ↓reduceIte] at hDirBack
    have hPrevEq := hTC.1 ⟨rfl, rfl⟩; dsimp only at hPrevEq
    have h2 : ownerStep D' 2 (ownerPrev D' kEar) = D'.boundary.next kEar := by
      rw [show (2 : Nat) = 1 + 1 by rfl, ← ownerStep_add]
      have s1 : ownerStep D' 1 (ownerPrev D' kEar) = kEar := by
        show D'.boundary.next (ownerPrev D' kEar) = kEar
        rw [← boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' kEar
      rw [s1]; exact Fin.ext (by rw [ownerStep_val]; rfl)
    have hM1 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (D'.boundary.next kEar)) ∈ dirE alignF.chordFace := by
      simp only [eq_self, Nat.lt_irrefl, and_false, ↓reduceIte] at hDirBack hPrevEq
      change _ ∈ dirE alignF.chordFace; rw [hDirBack, hPrevEq, h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hM2 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (D'.boundary.next kEar)) ∈ dirE cd.fBack := by
      unfold dirE; rw [cd.fBack_dir, cd.kPrev_eq, cd.kNext_eq, hKe]; simp
    exact directed_edge_unique D'.normalizedCover alignF.chordFace cd.fBack _ hM1 hM2
  have hSCutEq : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ = cd.sCut := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; dsimp only at hDirBack; simp only [and_self, ↓reduceIte] at hDirBack
    have hIn : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ ∈ alignF.chordFace.val :=
      (dirE_owners (f := alignF.chordFace) (by have hDb := hDirBack; unfold dirE at hDb; rw [hDb]; exact Finset.mem_insert_self _ _)).1
    rw [hFBackEq, cd.fBack_val] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
    have hShT : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ ∈ ShellSites D' := (Finset.mem_inter.mp (P.vertex_mem _)).2
    have hNotB (k : Fin D'.B) : D'.boundary.owner k ∈ BoundarySites D' := D'.boundary.owner_boundary k
    rcases hIn with h | h | h
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ hNotB cd.kPrev) hShT).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ hNotB cd.kNext) hShT).elim
    · exact h
  have hWordEq (t : Nat) (ht : t < sk0.K) :
      word.getD t 0 = fanDegree D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) + if t = tCut then 1 else 0 := by
    have hImg : shellBoundaryEdges D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) =
        ((Finset.univ : Finset (Fin (word.getD t 0))).filter (fun r => ¬(t = tCut ∧ r.val = rCut))).image
          (fun r => ownerStep D' (if t = tCut ∧ rCut < r.val then r.val + 1 else r.val)
            (cBOf D' hT' ha0' hKF dpSh ((t + sk0.K - 1) % sk0.K))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hk
        have hap := (Finset.mem_filter.mp hk).2
        have hNotOOO : k ∉ oooBoundaryEdges D' := fun hm =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D') (Finset.mem_filter.mp hm).2 (hap ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)
        rw [alignF.hOOO, Finset.mem_insert, Finset.mem_singleton, not_or] at hNotOOO
        have hkMem : k ∈ ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) := by
          simp [boundaryPrev_eq_ownerPrev] at hNotOOO ⊢; exact ⟨hNotOOO.1, hNotOOO.2⟩
        obtain ⟨⟨tq, rq⟩, ⟨hnc, heq⟩, _⟩ := alignF.hSurvBndUniq k hkMem
        have hD := (alignF.hFanDir tq rq.val rq.isLt).2.2; rw [ite_eq_right hnc] at hD
        have hApQ : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D' k = cRing D' hT' ha0' hKF dpSh tq := by
          have hMemA : cRing D' hT' ha0' hKF dpSh tq ∈ (boundaryEdgeFace D' k).val :=
            (dirE_owners (f := boundaryEdgeFace D' k) (by have hDb := hD; unfold dirE at hDb; rw [← heq, hDb]; exact Finset.mem_insert_self _ _)).1
          rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
          rcases hMemA with h | h | h
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (Finset.mem_inter.mp (P.vertex_mem _)).2).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (Finset.mem_inter.mp (P.vertex_mem _)).2).elim
          · exact h.symm
        have htEq : tq = ⟨t, ht⟩ := by
          have hVal := congrArg Fin.val (shellRing_inj P (hApQ.symm.trans hap))
          simp only [dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, Fin.val_cast] at hVal
          exact Fin.ext (by
            have hE := congrArg (fun x => (x + sk0.K - dpSh % sk0.K) % sk0.K) hVal
            rw [add_mod_sub_cancel (by omega : 0 < sk0.K) tq.isLt, add_mod_sub_cancel (by omega : 0 < sk0.K) ht] at hE
            exact hE)
        have htVal : tq.val = t := congrArg Fin.val htEq
        have hnc' : ¬(t = tCut ∧ rq.val = rCut) := by rwa [← htVal]
        refine ⟨rq.cast (by rw [htVal]), hnc', ?_⟩
        have hCastEq : ∀ (t1 t2 : Nat) (h : t1 = t2) (r : Fin (word.getD t1 0)) (hL : word.getD t1 0 = word.getD t2 0),
            ownerStep D' (if t2 = tCut ∧ rCut < (r.cast hL).val then (r.cast hL).val + 1 else (r.cast hL).val)
              (cBOf D' hT' ha0' hKF dpSh ((t2 + sk0.K - 1) % sk0.K)) =
            ownerStep D' (if t1 = tCut ∧ rCut < r.val then r.val + 1 else r.val)
              (cBOf D' hT' ha0' hKF dpSh ((t1 + sk0.K - 1) % sk0.K)) := by
          rintro _ _ rfl _ _; rfl
        exact (hCastEq tq.val t htVal rq (by rw [htVal])).trans heq
      · rintro ⟨r, hnc, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hD := (alignF.hFanDir ⟨t, ht⟩ r.val r.isLt).2.2; rw [ite_eq_right hnc] at hD
        have hMemA : cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩ ∈ (boundaryEdgeFace D' _).val :=
          (dirE_owners (f := boundaryEdgeFace D' _) (b := D'.boundary.owner _) (by have hDb := hD; unfold dirE at hDb; rw [hDb]; exact Finset.mem_insert_self _ _)).1
        rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
        rcases hMemA with h | h | h
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (Finset.mem_inter.mp (P.vertex_mem _)).2).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (Finset.mem_inter.mp (P.vertex_mem _)).2).elim
        · exact h.symm
    have hCard : fanDegree D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) + (if t = tCut then 1 else 0) = word.getD t 0 := by
      rw [fanDegree, hImg, Finset.card_image_of_injOn (fun r1 hr1 r2 hr2 heq => by
        have hnc1 := (Finset.mem_filter.mp hr1).2; have hnc2 := (Finset.mem_filter.mp hr2).2
        have hNe := (alignF.hFanDir ⟨t, ht⟩ r1.val r1.isLt).2.1 hnc1
        let k1 := ownerStep D' (if t = tCut ∧ rCut < r1.val then r1.val + 1 else r1.val) (cBOf D' hT' ha0' hKF dpSh ((t + sk0.K - 1) % sk0.K))
        have hk1M : k1 ∈ ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) :=
          Finset.mem_erase.mpr ⟨hNe.2, Finset.mem_erase.mpr ⟨hNe.1, Finset.mem_univ _⟩⟩
        obtain ⟨_, _, hUniq⟩ := alignF.hSurvBndUniq k1 hk1M
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((hUniq ⟨⟨t, ht⟩, r1⟩ ⟨hnc1, rfl⟩).trans (hUniq ⟨⟨t, ht⟩, r2⟩ ⟨hnc2, heq.symm⟩).symm)).2)]
      by_cases hc : t = tCut
      · rw [hc]; simp only [true_and, ↓reduceIte]
        have hFE : (Finset.univ : Finset (Fin (word.getD tCut 0))).filter (fun r => ¬(r.val = rCut)) = Finset.univ.erase ⟨rCut, alignF.hRcutLt⟩ := by
          ext r; simp [Fin.ext_iff]
        rw [hFE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; have := alignF.hRcutLt; omega
      · simp only [hc, false_and, not_false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact hCard.symm
  have hSCutLe2 : fanDegree D' cd.sCut ≤ 2 :=
    singleEar_sCut_fanDegree_le_two_of_B_le_17 D' hT' ha0' hm30' (by omega) he1' hq0'
  have hCoreLe (t : Nat) (ht : t < sk0.K) : word.getD t 0 ≤ cert.gmc := by
    rw [hCGmc, hWordEq t ht]
    by_cases hc : t = tCut
    · simp only [hc, ↓reduceIte, hSCutEq]; omega
    · rw [ite_eq_right hc, Nat.add_zero]
      have hEqSz : (cPatch D' hT' ha0').size = sk0.K := (centralPatch_size_eq_shellCount _).trans hKF
      have hMemS : cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩ ∈ ShellSites D' :=
        (Finset.mem_inter.mp ((cPatch D' hT' ha0').vertex_mem (Fin.cast hEqSz.symm (dihedralShellIdx (by omega) dpSh false ⟨t, ht⟩)))).2
      have := hAllLe3 _ hMemS; omega
  have hTipBounds (t : Nat) (ht : t < sk0.K) :
      let meta_ := mkSkelMeta301 sk0 cert.modeId
      let i := (earFu0 sk0 cert.modeId + t) % sk0.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt := by
    intro meta_ i hC
    have hFm : i ∈ meta_.earFm := List.contains_iff_mem.mp hC
    have hW := hWordEq t ht
    have hRingEq : cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩ =
        canonicalDihedralRing D' hT' ha0' hKF skShift false ⟨i % sk0.K, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWFF).hK; omega)⟩ := by
      have := cRing_eq_canon D' hT' ha0' sk0 cert.modeId hKF rfl skShift i
      have hSub : (i + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K = t := by
        dsimp [i]; exact add_mod_sub_cancel (by omega : 0 < sk0.K) ht (s := earFu0 sk0 cert.modeId)
      simpa [dpSh, hSub] using this
    have hSP : cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩ ∈ singlePocketSites D' := by
      rw [hRingEq]; exact hTipS i hFm
    have hLe3 : word.getD t 0 ≤ 3 := by
      rw [hW]; by_cases hc : t = tCut
      · subst hc; simp only [↓reduceIte]; rw [hSCutEq]; omega
      · simp only [hc, ↓reduceIte, Nat.add_zero]
        exact hAllLe3 _ (Finset.mem_inter.mp (P.vertex_mem _)).2
    have hGe1 : 1 ≤ word.getD t 0 := by
      rw [hW]; by_cases hc : t = tCut
      · subst hc; simp only [↓reduceIte]; omega
      · simp only [hc, ↓reduceIte, Nat.add_zero]
        -- `sEar ∈ singlePocketSites D'` with `sEar ≠ cd.sCut` has `interiorNeighborCount = 2` and `siteDegree ≥ 4 ⇒ fanDegree ≥ 1`.
        let sEar := cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩
        have hNeCut : sEar ≠ cd.sCut := fun he => by
          have hInj := shellRing_inj P (he.trans hSCutEq.symm)
          have hVal := congrArg Fin.val hInj; simp only [dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, Fin.val_cast] at hVal
          exact hc (by
            have hE := congrArg (fun x => (x + sk0.K - dpSh % sk0.K) % sk0.K) hVal
            rw [add_mod_sub_cancel (by omega : 0 < sk0.K) ht, add_mod_sub_cancel (by omega : 0 < sk0.K) alignF.hTcutLt] at hE
            exact hE)
        have hMem : i ∈ sk0.ears.toList.map (·.2) := by
          dsimp only [meta_, mkSkelMeta301] at hFm
          obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hFm
          rw [Array.toList_map] at hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact List.mem_map.mpr ⟨p, hp, hqf⟩
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hMem
        obtain ⟨e, he, hE⟩ := List.getElem_of_mem hp
        have heA : e < sk0.ears.size := by simpa using he
        rcases hEp : sk0.ears[e]'heA with ⟨rep, fm⟩
        have hEp' : p = (rep, fm) := hE.symm.trans (by simpa using hEp)
        subst hEp'; dsimp only at hpf; subst hpf
        have hES := (skel301D3Props_of_wf hWFF).hEars (rep, i) (hEp ▸ Array.getElem_mem_toList he)
        dsimp only at hES
        have hKPos : 0 < sk0.K := by omega
        have hFmLt : i < sk0.K := hES.2.1 ▸ Nat.mod_lt _ hKPos
        have hPrevEq : (i + sk0.K - 1) % sk0.K = sk0.i2f.getD rep 0 := by
          rw [hES.2.1]; have hL := (skel301D3Props_of_wf hWFF).hI2fLt rep hES.1
          by_cases hc : sk0.i2f.getD rep 0 + 1 < sk0.K
          · rw [Nat.mod_eq_of_lt hc, show sk0.i2f.getD rep 0 + 1 + sk0.K - 1 = sk0.i2f.getD rep 0 + sk0.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hL]
          · rw [show sk0.i2f.getD rep 0 + 1 = sk0.K by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sk0.K - 1 < sk0.K)]; omega
        have hNextEq : (i + 1) % sk0.K = sk0.i2f.getD ((rep + 1) % sk0.Kp) 0 := hES.2.2.symm
        let idxP : Fin P.size := (dihedralShellIdx hKPos dpSh false ⟨t, ht⟩).cast hSzP.symm
        have hVIdx : P.vertex idxP = sEar := rfl
        have hSF := singleEar_outer_fan_structure D' P cd idxP
        rw [hVIdx] at hSF
        have hSInt := (Finset.mem_inter.mp (P.vertex_mem idxP)).1
        have hSNb := (mem_interiorSites_iff D' sEar).mp hSInt
        obtain ⟨v, F, hcyc⟩ := exists_cycle D'.normalizedCover hSNb (k := siteDegree D' sEar) rfl
        have hv_inj : Function.Injective v := fun x y hxy => F.injective (by rw [(hcyc x).2, (hcyc y).2, hxy])
        have hstep_dir (j : Fin (siteDegree D' sEar)) : dirE (F j).val = {(sEar, (v j).val), ((v j).val, (v (finRotate _ j)).val), ((v (finRotate _ j)).val, sEar)} := by
          unfold dirE; rw [(hcyc j).2, step_edges D'.normalizedCover hSNb (v j), (hcyc j).1]
        have hNextOfDir (j : Fin (siteDegree D' sEar)) (f : D'.Face) (x y : Fin D'.m)
            (hD : dirE f = {(sEar, x), (x, y), (y, sEar)}) (hVx : (v j).val = x) : (v (finRotate _ j)).val = y := by
          have hFeq : (F j).val = f := directed_edge_unique D'.normalizedCover (F j).val f (sEar, x)
            (by change _ ∈ dirE (F j).val; rw [hstep_dir j, hVx]; simp)
            (by change _ ∈ dirE f; rw [hD]; simp)
          have hYS : (y, sEar) ∈ dirE (F j).val := by rw [hFeq, hD]; simp
          rw [hstep_dir j] at hYS; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hYS
          rcases hYS with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ((v j).property.1 h2).elim
          · exact ((v (finRotate _ j)).property.1 h2).elim
          · exact h1.symm
        let iPrev := (finRotate P.size).symm idxP
        have hiPrevRot : finRotate P.size iPrev = idxP := (finRotate P.size).apply_symm_apply idxP
        let sPrev := cRing D' hT' ha0' hKF dpSh ⟨(t + sk0.K - 1) % sk0.K, Nat.mod_lt _ hKPos⟩
        let sNext := cRing D' hT' ha0' hKF dpSh ⟨(t + 1) % sk0.K, Nat.mod_lt _ hKPos⟩
        have hViPrev : P.vertex iPrev = sPrev := by
          dsimp [sPrev, iPrev, idxP]
          apply congrArg P.vertex
          apply (finRotate P.size).injective; rw [hiPrevRot]; apply Fin.ext
          rw [finRotate_val]
          simp only [Fin.val_cast, dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, hSzP]
          symm
          calc ((dpSh + (t + sk0.K - 1) % sk0.K) % sk0.K + 1) % sk0.K
              = (dpSh + (t + sk0.K - 1) + 1) % sk0.K := by simp only [Nat.add_mod, Nat.mod_mod]
            _ = ((dpSh + t) + sk0.K) % sk0.K := by congr 1; omega
            _ = (dpSh + t) % sk0.K := Nat.add_mod_right _ _
        have hViNext : P.vertex (finRotate P.size idxP) = sNext := by
          dsimp [sNext, idxP]; apply congrArg P.vertex; apply Fin.ext; rw [finRotate_val]
          simp only [Fin.val_cast, dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, hSzP]
          calc ((dpSh + t) % sk0.K + 1) % sk0.K
              = (dpSh + t + 1) % sk0.K := Nat.mod_add_mod _ _ _
            _ = (dpSh + (t + 1)) % sk0.K := by rw [Nat.add_assoc]
            _ = (dpSh + (t + 1) % sk0.K) % sk0.K := (Nat.add_mod_mod _ _ _).symm
        let a := supIdx P iPrev; let b := supIdx P idxP
        have hsInPrev : sEar ∈ (P.outsideFace iPrev).val := by rw [P.outside_vertices iPrev, hiPrevRot, hVIdx]; simp
        let j0 := F.symm ⟨P.outsideFace iPrev, hsInPrev⟩
        have hPrevDir : dirE (P.outsideFace iPrev) = {(sEar, sPrev), (sPrev, D'.boundary.owner a), (D'.boundary.owner a, sEar)} := by
          have h := outsideFace_directedEdges P iPrev; rw [hiPrevRot, hVIdx, hViPrev] at h
          rw [show P.support iPrev = D'.boundary.owner a from (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev).symm] at h
          unfold dirE; rw [h]
        have hVj0 : (v j0).val = sPrev ∧ (v (finRotate _ j0)).val = D'.boundary.owner a := by
          have hD := hstep_dir j0; rw [congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hsInPrev⟩), hPrevDir] at hD
          have hm1 : (sEar, sPrev) ∈ ({(sEar, (v j0).val), ((v j0).val, (v (finRotate _ j0)).val), ((v (finRotate _ j0)).val, sEar)} : Finset _) := by rw [← hD]; simp
          have hm2 : (D'.boundary.owner a, sEar) ∈ ({(sEar, (v j0).val), ((v j0).val, (v (finRotate _ j0)).val), ((v (finRotate _ j0)).val, sEar)} : Finset _) := by rw [← hD]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
          refine ⟨?_, ?_⟩
          · rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h.symm
            · exact ((v j0).property.1 h1).elim
            · exact ((v (finRotate _ j0)).property.1 h1).elim
          · rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (hSNb (h1.symm ▸ D'.boundary.owner_boundary a)).elim
            · exact ((v (finRotate _ j0)).property.1 h2).elim
            · exact h1.symm
        have hWalkBnd : ∀ m ≤ fanDegree D' sEar, (v ((finRotate _)^[m + 1] j0)).val = D'.boundary.owner (ownerStep D' m a) := by
          intro m hm; induction m with
          | zero => simpa [ownerStep] using hVj0.2
          | succ k ih =>
            have hDir : dirE (boundaryEdgeFace D' (ownerStep D' k a)) =
                {(sEar, D'.boundary.owner (ownerStep D' k a)), (D'.boundary.owner (ownerStep D' k a), D'.boundary.owner (ownerStep D' (k + 1) a)), (D'.boundary.owner (ownerStep D' (k + 1) a), sEar)} := by
              have h := boundaryEdgeFace_directedEdges D' (ownerStep D' k a)
              have hAp := ((hSF.2.1 hNeCut).2.1 k (by simp [hNeCut]; omega)).2
              rw [hAp, show D'.boundary.next (ownerStep D' k a) = ownerStep D' (k + 1) a from (Function.iterate_succ_apply' D'.boundary.next k a).symm] at h
              unfold dirE; rw [h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl],
                     by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)]⟩
            simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hDir (ih (by omega))
        have hCurDir : dirE (P.outsideFace idxP) = {(sEar, D'.boundary.owner b), (D'.boundary.owner b, sNext), (sNext, sEar)} := by
          have h := outsideFace_directedEdges P idxP
          rw [show P.support idxP = D'.boundary.owner b from (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P idxP).symm, hVIdx, hViNext] at h
          unfold dirE; rw [h]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)],
                 by rintro (rfl | rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]⟩
        have hVg2 : (v ((finRotate _)^[fanDegree D' sEar + 2] j0)).val = sNext := by
          have hEndB := (hSF.2.1 hNeCut).1; simp only [hNeCut, ↓reduceIte, Nat.add_zero] at hEndB
          have h1 := hNextOfDir ((finRotate _)^[fanDegree D' sEar + 1] j0) (P.outsideFace idxP) (D'.boundary.owner b) sNext hCurDir (by rw [hWalkBnd _ le_rfl, hEndB])
          rwa [← Function.iterate_succ_apply' (finRotate (siteDegree D' sEar)) (fanDegree D' sEar + 1) j0] at h1
        have hEarD := coreF.hEar_dir ⟨e, he⟩; simp only at hEarD
        have hAtSh (q : Nat) :
            cRing D' hT' ha0' hKF dpSh ⟨(q + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K, Nat.mod_lt _ hKPos⟩ =
              canonicalDihedralRing D' hT' ha0' hKF skShift false ⟨q % sk0.K, Nat.mod_lt _ hKPos⟩ :=
          cRing_eq_canon D' hT' ha0' sk0 cert.modeId hKF rfl skShift q
        have hShiftSub (x : Nat) : ((i + x) % sk0.K + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K = (t + x) % sk0.K := by
          have hMod := Nat.mod_lt (earFu0 sk0 cert.modeId) hKPos
          have hDiv := Nat.div_add_mod (earFu0 sk0 cert.modeId) sk0.K
          rw [show (i + x) % sk0.K + sk0.K - earFu0 sk0 cert.modeId % sk0.K =
                (i + x) % sk0.K + (sk0.K - earFu0 sk0 cert.modeId % sk0.K) by omega,
              Nat.mod_add_mod]
          dsimp only [i]
          rw [show (earFu0 sk0 cert.modeId + t) % sk0.K + x + (sk0.K - earFu0 sk0 cert.modeId % sk0.K) =
                (earFu0 sk0 cert.modeId + t) % sk0.K + (x + (sk0.K - earFu0 sk0 cert.modeId % sk0.K)) by omega,
              Nat.mod_add_mod,
              show earFu0 sk0 cert.modeId + t + (x + (sk0.K - earFu0 sk0 cert.modeId % sk0.K)) =
                (t + x) + (earFu0 sk0 cert.modeId / sk0.K + 1) * sk0.K by
                  rw [Nat.mul_comm] at hDiv; rw [Nat.add_mul, Nat.one_mul]; omega,
              Nat.add_mul_mod_self_right]
        have hPrevF : (sk0.i2f.getD rep 0 + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K = (t + sk0.K - 1) % sk0.K := by
          rw [← hPrevEq]; have h1 := hShiftSub (sk0.K - 1)
          rwa [show i + (sk0.K - 1) = i + sk0.K - 1 by omega, show t + (sk0.K - 1) = t + sk0.K - 1 by omega] at h1
        have hNextF : (sk0.i2f.getD ((rep + 1) % sk0.Kp) 0 + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K = (t + 1) % sk0.K := by
          rw [← hNextEq]; exact hShiftSub 1
        have hEarD' : dirE (coreF.earFace ⟨e, he⟩) = {(sEar, sNext), (sNext, sPrev), (sPrev, sEar)} := by
          have hEp' : sk0.ears[(⟨e, he⟩ : Fin sk0.ears.size)] = (rep, i) := hEp
          rw [hEp'] at hEarD; dsimp only at hEarD
          rw [hEarD]
          have hCurF : (i + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K = t := by
            have h1 := hShiftSub 0; rwa [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hFmLt, Nat.mod_eq_of_lt ht] at h1
          have hS1 : cRing D' hT' ha0' hKF dpSh ⟨(sk0.i2f.getD rep 0 + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K, Nat.mod_lt _ hKPos⟩ = sPrev := by
            dsimp [sPrev]; congr 1; exact Fin.ext hPrevF
          have hS2 : cRing D' hT' ha0' hKF dpSh ⟨(sk0.i2f.getD ((rep + 1) % sk0.Kp) 0 + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K, Nat.mod_lt _ hKPos⟩ = sNext := by
            dsimp [sNext]; congr 1; exact Fin.ext hNextF
          have hS3 : cRing D' hT' ha0' hKF dpSh ⟨(i + sk0.K - earFu0 sk0 cert.modeId % sk0.K) % sk0.K, Nat.mod_lt _ hKPos⟩ = sEar := by
            dsimp [sEar]; congr 1; exact Fin.ext hCurF
          rw [hS1, hS2, hS3]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        have hVEnd : (v ((finRotate _)^[fanDegree D' sEar + 3] j0)).val = sPrev := by
          have h1 := hNextOfDir ((finRotate _)^[fanDegree D' sEar + 2] j0) (coreF.earFace ⟨e, he⟩) sNext sPrev hEarD' hVg2
          rwa [← Function.iterate_succ_apply' (finRotate (siteDegree D' sEar)) (fanDegree D' sEar + 2) j0] at h1
        have hFinEq : (finRotate (siteDegree D' sEar))^[fanDegree D' sEar + 3] j0 = j0 :=
          hv_inj (Subtype.ext (hVEnd.trans hVj0.1.symm))
        have hDeg4 : 4 ≤ siteDegree D' sEar := interior_degree_ge_four D' hSInt
        have hMod : (j0.val + (fanDegree D' sEar + 3)) % siteDegree D' sEar = j0.val := by
          have := congrArg Fin.val hFinEq
          rwa [finRotate_iter_val' (by omega)] at this
        have hLe : siteDegree D' sEar ≤ fanDegree D' sEar + 3 := by
          have hLt := j0.isLt
          have hR := Nat.mod_lt (fanDegree D' sEar + 3) (by omega : 0 < siteDegree D' sEar)
          have hM : (j0.val + (fanDegree D' sEar + 3) % siteDegree D' sEar) % siteDegree D' sEar = j0.val := by
            calc (j0.val + (fanDegree D' sEar + 3) % siteDegree D' sEar) % siteDegree D' sEar
                = (j0.val + (fanDegree D' sEar + 3)) % siteDegree D' sEar := Nat.add_mod_mod _ _ _
              _ = j0.val := hMod
          have h0 : (fanDegree D' sEar + 3) % siteDegree D' sEar = 0 := by
            by_contra hne
            by_cases hlt2 : j0.val + (fanDegree D' sEar + 3) % siteDegree D' sEar < siteDegree D' sEar
            · rw [Nat.mod_eq_of_lt hlt2] at hM; omega
            · have hSub := Nat.add_sub_cancel' (show siteDegree D' sEar ≤ j0.val + (fanDegree D' sEar + 3) % siteDegree D' sEar by omega)
              rw [← hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hM; omega
          exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        exact Nat.le_of_add_le_add_right (Nat.le_trans hDeg4 hLe)
    exact ⟨hGe1, by rw [hCGmt]; exact hLe3⟩
  have hGBounds (t : Nat) (_ : t < sk0.K) :
      let i := (earFu0 sk0 cert.modeId + t) % sk0.K
      ∀ lo hi, cert.gBounds.find? (fun (j, _, _) => j == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi := fun _ _ hF => by rw [hGbNil] at hF; cases hF
  have hKF' : shellCount D' = (cert.skels.getD skIdx default).K := by rw [hSkEq]; exact hKF
  have hWFF' : checkSkel301D3WF (cert.skels.getD skIdx default) cert.modeId = true := by rw [hSkEq]; exact hWFF
  have hGenA : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (h1 : shellCount D' = s1.K) (h2 : shellCount D' = s2.K)
      (hW1 : checkSkel301D3WF s1 cert.modeId = true) (hW2 : checkSkel301D3WF s2 cert.modeId = true),
      DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D' hT' ha0' s2 cert.modeId h2 skShift hW2 kEar hEar word tCut rCut cutPos →
      DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D' hT' ha0' s1 cert.modeId h1 skShift hW1 kEar hEar word tCut rCut cutPos := by
    rintro _ _ rfl _ _ _ _ a; exact a
  exact cyclicDP_excisedEar_e1EdgeIdx_closed' D' hT' ha0' he1' hq0' 7 hSiLt hDec hCert
    hCE1 (Or.inl hCPsi) (hB17'.trans hCB.symm) hSkLt hKF' skShift hWFF' kEar hEar word tCut rCut cutPos
    (hGenA _ _ hSkEq hKF' hKF hWFF' hWFF alignF)
    (by simpa [hSkEq] using hCoreLe) (by simpa [hSkEq] using hTipBounds) (by simpa [hSkEq] using hGBounds) (fun h => absurd hCNo00 h)

/-- Exact coordinate check verifying all `18` peeled sub-boxes of `actualKernelSubBoxesIndexed .k3Weighted`
across the `7` cells `md[20, 21, 22, 67, 68, 69, 79]`. -/
def checkK3WeightedPeeled7SubBoxes : Bool :=
  let peeled := (actualKernelSubBoxesIndexed .k3Weighted).filter fun (i, _, _) =>
    [20, 21, 22, 67, 68, 69, 79].contains i
  (peeled.length == 18) &&
  peeled.all fun (i, _, box) =>
    let eqB (B K d e1 c1 c2 gCL gCH gTL gTH fL fH : Int) : Bool :=
      (box.m.lo == 30 && box.m.hi == 30) && (box.B.lo == B && box.B.hi == B) &&
      (box.K.lo == K && box.K.hi == K) && (box.d.lo == d && box.d.hi == d) &&
      (box.e1.lo == e1 && box.e1.hi == e1) && (box.e2.lo == 0 && box.e2.hi == 0) &&
      (box.a.lo == 0 && box.a.hi == 0) &&
      (box.c1.lo == c1 && box.c1.hi == c1) && (box.c2.lo == c2 && box.c2.hi == c2) &&
      (box.gCore.lo == gCL && box.gCore.hi == gCH) &&
      (box.gTip.lo == gTL && box.gTip.hi == gTH) &&
      (box.f.lo == fL && box.f.hi == fH)
    (i == 20 && (eqB 16 11 3 0 1 0 0 3 1 3 0 0 || eqB 16 11 3 0 1 0 0 3 1 3 1 1)) ||
    (i == 21 &&
      (box.m.lo == 30 && box.m.hi == 30) && (box.B.lo == 16 && box.B.hi == 16) &&
      (box.K.lo == 11 && box.K.hi == 11) && (box.d.lo == 3 && box.d.hi == 3) &&
      (box.e1.lo == 0 && box.e1.hi == 0) && (box.e2.lo == 0 && box.e2.hi == 0) &&
      (box.a.lo == 0 && box.a.hi == 0) && (box.c1.lo == 2 && box.c1.hi == 5) &&
      (box.c2.lo == 0 && box.c2.hi == 0) &&
      (((box.gCore.lo == 0 && box.gCore.hi == 2) && (box.gTip.lo == 1 && box.gTip.hi == 2) && (box.f.lo == 0 && box.f.hi == 0)) ||
       ((box.gCore.lo == 0 && box.gCore.hi == 2) && (box.gTip.lo == 1 && box.gTip.hi == 2) && (box.f.lo == 1 && box.f.hi == 1)) ||
       ((box.gCore.lo == 3 && box.gCore.hi == 3) && (box.gTip.lo == 1 && box.gTip.hi == 3) && (box.f.lo == 1 && box.f.hi == 1)) ||
       ((box.gCore.lo == 0 && box.gCore.hi == 2) && (box.gTip.lo == 3 && box.gTip.hi == 3) && (box.f.lo == 1 && box.f.hi == 1)))) ||
    (i == 22 && (eqB 16 11 3 0 0 1 0 2 0 0 0 1 || eqB 16 11 3 0 0 1 3 3 0 0 0 1)) ||
    (i == 67 && (eqB 17 10 3 0 1 0 0 3 1 3 0 0 || eqB 17 10 3 0 1 0 0 3 1 3 1 1 ||
                 eqB 17 10 3 0 1 0 4 4 1 4 0 1 || eqB 17 10 3 0 1 0 0 3 4 4 0 1)) ||
    (i == 68 &&
      (box.m.lo == 30 && box.m.hi == 30) && (box.B.lo == 17 && box.B.hi == 17) &&
      (box.K.lo == 10 && box.K.hi == 10) && (box.d.lo == 3 && box.d.hi == 3) &&
      (box.e1.lo == 0 && box.e1.hi == 0) && (box.e2.lo == 0 && box.e2.hi == 0) &&
      (box.a.lo == 0 && box.a.hi == 0) && (box.c1.lo == 2 && box.c1.hi == 5) &&
      (box.c2.lo == 0 && box.c2.hi == 0) &&
      (((box.gCore.lo == 0 && box.gCore.hi == 2) && (box.gTip.lo == 1 && box.gTip.hi == 2) && (box.f.lo == 1 && box.f.hi == 1)) ||
       ((box.gCore.lo == 3 && box.gCore.hi == 3) && (box.gTip.lo == 1 && box.gTip.hi == 3) && (box.f.lo == 1 && box.f.hi == 1)) ||
       ((box.gCore.lo == 0 && box.gCore.hi == 2) && (box.gTip.lo == 3 && box.gTip.hi == 3) && (box.f.lo == 1 && box.f.hi == 1)))) ||
    (i == 69 && (eqB 17 10 3 0 0 1 0 2 0 0 0 1 || eqB 17 10 3 0 0 1 3 4 0 0 0 1)) ||
    (i == 79 && eqB 17 10 3 1 1 0 0 3 1 3 1 1)

theorem k3Weighted_peeled7_subBoxes_ok : checkK3WeightedPeeled7SubBoxes = true := by
  decide +kernel

private lemma free_info_ok {sis : List Nat} {B gC gT : Nat}
    (h : sis.all (fun si =>
      match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
      | none => false
      | some c => c.B == B && c.e1Flag == 0 && c.c2Flag == 0 && c.psiMode == 0 &&
          c.noOrd00 == 0 && gC ≤ c.gmc && gT ≤ c.gmt && gT ≤ c.gmc && c.gBounds.isEmpty) = true) :
    ∀ (si : Nat) (hSL : si < cyclicDPAllPayloads.size), si ∈ sis →
      ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
      ∀ (c : K301FullCert), decodeK301FullCert d = some c →
        c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 0 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
        gC ≤ c.gmc ∧ gT ≤ c.gmt ∧ gT ≤ c.gmc ∧ c.gBounds = [] := by
  intro si hSL hMem d hD c hC
  have hx := List.all_eq_true.mp h si hMem
  rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simpa using h9⟩

private lemma cap_info_ok {sis : List Nat} {B gC : Nat}
    (h : sis.all (fun si =>
      match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
      | none => false
      | some c => c.B == B && c.e1Flag == 0 && c.c2Flag == 1 && c.psiMode == 0 &&
          c.noOrd00 == 0 && gC ≤ c.gmc && c.gmc == c.gmt && c.gBounds.isEmpty &&
          c.modeId == 3) = true) :
    ∀ (si : Nat) (hSL : si < cyclicDPAllPayloads.size), si ∈ sis →
      ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
      ∀ (c : K301FullCert), decodeK301FullCert d = some c →
        c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 1 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
        gC ≤ c.gmc ∧ c.gmc = c.gmt ∧ c.gBounds = [] ∧ c.modeId = 3 := by
  intro si hSL hMem d hD c hC
  have hx := List.all_eq_true.mp h si hMem
  rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by simpa using h8, h9⟩

private lemma grp_bundle_ok {grp : DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.D3GBoundsGroup} {B gC gT : Nat}
    (h : grp.bundleIdxs.all (fun bIdx =>
      match cyclicDPAptToShard[bIdx]? with
      | none => false
      | some si =>
        match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
        | none => false
        | some c => c.B == B && c.e1Flag == 0 && c.c2Flag == 0 && c.psiMode == 0 &&
            c.noOrd00 == 0 && gC ≤ c.gmc && gT ≤ c.gmt && gT ≤ c.gmc && c.skels.size == 1) = true) :
    ∀ (bIdx si : Nat) (hSL : si < cyclicDPAllPayloads.size),
      bIdx ∈ grp.bundleIdxs → cyclicDPAptToShard[bIdx]? = some si →
      ∀ (d : Array Int), (cyclicDPAllPayloads[si]'hSL).decode = some d →
      ∀ (c : K301FullCert), decodeK301FullCert d = some c →
        c.B = B ∧ c.e1Flag = 0 ∧ c.c2Flag = 0 ∧ c.psiMode = 0 ∧ c.noOrd00 = 0 ∧
        gC ≤ c.gmc ∧ gT ≤ c.gmt ∧ gT ≤ c.gmc ∧ c.skels.size = 1 := by
  intro bIdx si hSL hbM hMap d hD c hC
  have hx := List.all_eq_true.mp h bIdx hbM
  rw [hMap] at hx; dsimp only at hx
  rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  tauto

/-- Exact `c1` pinning from any `CorePeelRecord` whose tuples all have degree sum `Kp`. -/
private lemma d3_c1_eq_of_excl (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (hc2 : doublePocketCount D = 0)
    {excl : List (List Nat)} {Kp : Nat}
    (hExclSum : (excl.all fun t => t.tail.sum == Kp) = true)
    (hIn : d3CoreTupleList D hT hm30 hd3 ∈ excl) :
    shellCount D - singlePocketCount D = Kp := by
  classical
  have hS : (d3CoreTupleList D hT hm30 hd3).tail.sum = Kp :=
    beq_iff_eq.mp (List.all_eq_true.mp hExclSum _ hIn)
  have hEuler := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  let M : K4OuterplanarCoreMatch D :=
    Classical.choice (classify_outerplanar_deep_core D (Or.inr (Or.inl hd3)) hEuler).1
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  have hSz3 : tVec.size = 3 := by simp [tVec, hd3]
  have hAut := canonAutVec_mem_auts' g.auts tVec
  have hSumPerm : (canonAutVec g.auts tVec).toList.sum = tVec.toList.sum := by
    rcases hAut with hId | ⟨p, hp, hEq⟩
    · rw [hId]
    · have hLt2 : M.gIdx < 2 := by have := M.hgIdx; rw [hd3] at this; exact this.trans_eq opCore3_ddd_sizes.1
      have hPermP : p.toList.Perm [0, 1, 2] := by
        have hCases : M.gIdx = 0 ∨ M.gIdx = 1 := by omega
        rcases hCases with h0 | h1
        · have hG : g = (opCoreCatalog 3)[0]'(by decide) := by
            have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 0) (hL : idx < (opCoreCatalog n).size),
                (opCoreCatalog n)[idx]'hL = (opCoreCatalog 3)[0]'(by decide) := by rintro _ rfl _ rfl _; rfl
            exact hAux _ hd3 _ h0 M.hgIdx
          rw [hG] at hp
          change p ∈ [#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have hG : g = (opCoreCatalog 3)[1]'(by decide) := by
            have hAux : ∀ (n : Nat) (hn : n = 3) (idx : Nat) (hI : idx = 1) (hL : idx < (opCoreCatalog n).size),
                (opCoreCatalog n)[idx]'hL = (opCoreCatalog 3)[1]'(by decide) := by rintro _ rfl _ rfl _; rfl
            exact hAux _ hd3 _ h1 M.hgIdx
          rw [hG] at hp
          change p ∈ [#[0, 1, 2], #[2, 1, 0]] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> decide
      have hP : (p.toList.map fun j => tVec.getD j 0).Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] :=
        hPermP.map (fun j => tVec.getD j 0)
      have hPL : p.size = 3 := by rw [← Array.length_toList, hPermP.length_eq]; rfl
      have hL1 : (Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0).toList =
          p.toList.map (fun j => tVec.getD j 0) := by
        apply List.ext_getElem (by simp [hSz3, hPL])
        intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < p.size)]
      have hL2 : tVec.toList = [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] := by
        apply List.ext_getElem (by simp [hSz3])
        intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
        interval_cases i <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
      rw [hEq, hL1, hL2]; exact hP.sum_eq
  have hSumDss : tVec.toList.sum = (dssFaces D).card := by
    rw [← sum_deepDssCount_eq_dssFaces D]
    have h1 : tVec.toList.sum = ∑ i : Fin (deepCount D), deepDssCount D (M.verts i).val := by
      have : tVec.toList = List.ofFn (fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val) := by
        simp [tVec, Array.toList_ofFn]
      rw [this, List.sum_ofFn]
    rw [h1]
    exact Finset.sum_bij (fun i _ => (M.verts i).val) (fun i _ => (M.verts i).property)
      (fun _ _ _ _ h => M.verts.injective (Subtype.ext h))
      (fun v hv => ⟨M.verts.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (M.verts.apply_symm_apply ⟨v, hv⟩)⟩)
      (fun _ _ => rfl)
  let B := extractD3BaseCycle D hT hm30 hd3
  have hDssEqB : (dssFaces D).card = B.C.length := by
    have hConn := deepGraphConnected_of_m30 D hT hm30
    have hImg : Finset.univ.image (fun i : Fin B.C.length => (B.st i).fOut) = dssFaces D := by
      ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (B.st i).fOut_dss
      · intro hf
        have hfC1 : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hf).2
        have hSdiff : (f.val \ DeepSites D).card = 2 := by
          have := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
          rw [hfC1, f.card] at this; omega
        obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hSdiff
        have haS : a ∈ f.val ∧ a ∉ DeepSites D := by
          have hm : a ∈ f.val \ DeepSites D := by rw [hAB]; simp
          exact Finset.mem_sdiff.mp hm
        have hbS : b ∈ f.val ∧ b ∉ DeepSites D := by
          have hm : b ∈ f.val \ DeepSites D := by rw [hAB]; simp
          exact Finset.mem_sdiff.mp hm
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hfC1
        have hzM : z ∈ f.val ∧ z ∈ DeepSites D := Finset.mem_inter.mp (by rw [hz]; simp)
        have hEq : f.val = {a, b, z} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hxD : x ∈ DeepSites D
          · constructor
            · intro hx; have : x ∈ f.val ∩ DeepSites D := Finset.mem_inter.mpr ⟨hx, hxD⟩
              rw [hz, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
            · rintro (rfl | rfl | rfl)
              · exact (haS.2 hxD).elim
              · exact (hbS.2 hxD).elim
              · exact hzM.1
          · constructor
            · intro hx; have : x ∈ f.val \ DeepSites D := Finset.mem_sdiff.mpr ⟨hx, hxD⟩
              rw [hAB] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.elim Or.inl (fun h => Or.inr (Or.inl h))
            · rintro (rfl | rfl | rfl)
              · exact haS.1
              · exact hbS.1
              · exact (hxD hzM.2).elim
        have hEdgeStep : ∀ x y : Fin D.m, (x, y) ∈ dirE f → x ∈ f.val → x ∉ DeepSites D → y ∉ DeepSites D →
            ∃ i : Fin B.C.length, (B.st i).fOut = f := fun x y hdir hxF hxND hyND => by
          have hRE : (x, y) ∈ deepRingEdges D :=
            (deepRingEdges_mem_iff D hConn x y).mpr ⟨f, hf, hxND, hyND, hdir⟩
          have hxAdj : VoronoiAdjacent D.center x z :=
            adjacent_of_face D f (fun h => hxND (h ▸ hzM.2)) hxF hzM.1
          have hxS : x ∈ ShellSites D := (site_trichotomy D x).elim
            (fun hb => (not_adj_bnd_deep' D hzM.2 hb hxAdj.symm).elim)
            (fun h => h.elim id (fun hd => (hxND hd).elim))
          have hxDS : x ∈ deepShellSites D := Finset.mem_filter.mpr ⟨hxS, z, hzM.2, hxAdj⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (B.hImgDS.symm ▸ hxDS)
          have hInOut : (B.C.vertex i, y) ∈ outgoing (deepRingEdges D) (B.C.vertex i) :=
            Finset.mem_filter.mpr ⟨hi ▸ hRE, rfl⟩
          rw [(B.st i).out_eq, Finset.mem_singleton] at hInOut
          have hyNext : y = (B.st i).sNext := congrArg Prod.snd hInOut
          refine ⟨i, directed_edge_unique D.normalizedCover (B.st i).fOut f (x, y) ?_ hdir⟩
          rw [← hi, hyNext]; exact (B.st i).fOut_dir
        rcases dirE_either_of_val hEq with h1 | h2
        · exact hEdgeStep a b h1 haS.1 haS.2 hbS.2
        · exact hEdgeStep b a h2 hbS.1 hbS.2 haS.2
    rw [← hImg, Finset.card_image_of_injective _ B.hFOutInj, Finset.card_fin]
  have hPure := (pureShell_eq_singlePocket_of_c2_zero D hT hm30 hc2).1
  have hDSCard : B.C.length = (deepShellSites D).card := by
    rw [← B.hImgDS, Finset.card_image_of_injective _ B.C.vertex_injective, Finset.card_fin]
  have hPart : (deepShellSites D).card + (pureShellSites D).card = shellCount D := by
    have hD : Disjoint (deepShellSites D) (pureShellSites D) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        let ⟨z, hz, ha⟩ := h1; h2 z hz ha
    have hU : deepShellSites D ∪ pureShellSites D = ShellSites D := by
      ext s; simp only [deepShellSites, pureShellSites, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hs =>
        if h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z then Or.inl ⟨hs, h⟩
        else Or.inr ⟨hs, fun z hz ha => h ⟨z, hz, ha⟩⟩⟩
    rw [← Finset.card_union_of_disjoint hD, hU, ShellSites_card]
  have hTail : (d3CoreTupleList D hT hm30 hd3).tail = (canonAutVec g.auts tVec).toList := rfl
  rw [hTail, hSumPerm, hSumDss, hDssEqB, hDSCard] at hS
  have hPC : (pureShellSites D).card = singlePocketCount D := by
    rw [← hPure]; rfl
  omega

/-- **Main Theorem**: Discharges `CyclicDP.WeightedDispatch.K3WeightedPeeled7Hyp` (`7/7` cells,
`18/18` sub-boxes, `36/36` `CyclicDP` bundles) up to ONLY `K3WeightedK4Peel15Hyp` (`15` K4 peels). -/
theorem refute_peeled7_of_k4Peel (hPeel : K3WeightedK4Peel15Hyp) :
    ∀ (D : C30), ResidualTarget D →
      ∀ (i : Nat) (spec : MultiDeepCellSpec) (box : DomainBox),
        i ∈ [20, 21, 22, 67, 68, 69, 79] →
        (i, spec, box) ∈ actualKernelSubBoxesIndexed .k3Weighted →
        extractDomainPoint D ∈ box → False := by
  intro D hT i spec box hiMem hIdxMem hInBox
  have hFilt : checkK3WeightedPeeled7SubBoxes = true := k3Weighted_peeled7_subBoxes_ok
  unfold checkK3WeightedPeeled7SubBoxes at hFilt
  have hCls := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hFilt).2 (i, spec, box)
    (List.mem_filter.mpr ⟨hIdxMem, by simp only [List.contains_iff_mem]; exact hiMem⟩)
  have hP := domainPoint_mem_props hInBox
  have hFBox : box.f.lo ≤ ((dddFaces D).card : Int) ∧ ((dddFaces D).card : Int) ≤ box.f.hi := by
    have hM := hInBox
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hM
    have hEqF : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces D = dddFaces D := by
      ext f; simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, dddFaces,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hs => by rw [Finset.inter_eq_left.mpr hs, f.card],
             fun hc => by have hE : f.val ∩ DeepSites D = f.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc, f.card]); exact hE ▸ Finset.inter_subset_right⟩
    simpa [extractDomainPoint, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff,
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount, hEqF] using hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hU (B K d e1 c1 c2 gCL gCH gTL gTH fL fH : Int)
      (h : (((((((((((box.m.lo = 30 ∧ box.m.hi = 30) ∧ box.B.lo = B ∧ box.B.hi = B) ∧
      box.K.lo = K ∧ box.K.hi = K) ∧ box.d.lo = d ∧ box.d.hi = d) ∧
      box.e1.lo = e1 ∧ box.e1.hi = e1) ∧ box.e2.lo = 0 ∧ box.e2.hi = 0) ∧
      box.a.lo = 0 ∧ box.a.hi = 0) ∧
      box.c1.lo = c1 ∧ box.c1.hi = c1) ∧ box.c2.lo = c2 ∧ box.c2.hi = c2) ∧
      box.gCore.lo = gCL ∧ box.gCore.hi = gCH) ∧
      box.gTip.lo = gTL ∧ box.gTip.hi = gTH) ∧
      box.f.lo = fL ∧ box.f.hi = fH) :
      (D.m : Int) = 30 ∧ (D.B : Int) = B ∧ (shellCount D : Int) = K ∧ (deepCount D : Int) = d ∧
      (singleEarCount D : Int) = e1 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
      (singlePocketCount D : Int) = c1 ∧ (doublePocketCount D : Int) = c2 ∧
      gCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ gCH ∧
      gTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ gTH ∧
      fL ≤ ((dddFaces D).card : Int) ∧ ((dddFaces D).card : Int) ≤ fH := by omega
  have hU2 (B K d e1 c1L c1H c2 gCL gCH gTL gTH fL fH : Int)
      (h : ((box.m.lo == 30 && box.m.hi == 30) && (box.B.lo == B && box.B.hi == B) &&
      (box.K.lo == K && box.K.hi == K) && (box.d.lo == d && box.d.hi == d) &&
      (box.e1.lo == e1 && box.e1.hi == e1) && (box.e2.lo == 0 && box.e2.hi == 0) &&
      (box.a.lo == 0 && box.a.hi == 0) &&
      (box.c1.lo == c1L && box.c1.hi == c1H) && (box.c2.lo == c2 && box.c2.hi == c2) &&
      (box.gCore.lo == gCL && box.gCore.hi == gCH) &&
      (box.gTip.lo == gTL && box.gTip.hi == gTH) &&
      (box.f.lo == fL && box.f.hi == fH)) = true) :
      (D.m : Int) = 30 ∧ (D.B : Int) = B ∧ (shellCount D : Int) = K ∧ (deepCount D : Int) = d ∧
      (singleEarCount D : Int) = e1 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
      c1L ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ c1H ∧
      (doublePocketCount D : Int) = c2 ∧
      gCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ gCH ∧
      gTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ gTH ∧
      fL ≤ ((dddFaces D).card : Int) ∧ ((dddFaces D).card : Int) ≤ fH := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hCls
  have hMd21 (h : ((((((((box.m.lo = 30 ∧ box.m.hi = 30) ∧ box.B.lo = 16 ∧ box.B.hi = 16) ∧
      box.K.lo = 11 ∧ box.K.hi = 11) ∧ box.d.lo = 3 ∧ box.d.hi = 3) ∧
      box.e1.lo = 0 ∧ box.e1.hi = 0) ∧ box.e2.lo = 0 ∧ box.e2.hi = 0) ∧
      box.a.lo = 0 ∧ box.a.hi = 0) ∧ box.c1.lo = 2 ∧ box.c1.hi = 5) ∧ box.c2.lo = 0 ∧ box.c2.hi = 0)
      {gCL gCH gTL gTH fL fH : Int}
      (ht : ((box.gCore.lo = gCL ∧ box.gCore.hi = gCH) ∧ (box.gTip.lo = gTL ∧ box.gTip.hi = gTH)) ∧ box.f.lo = fL ∧ box.f.hi = fH) :
      (D.m : Int) = 30 ∧ (D.B : Int) = 16 ∧ (shellCount D : Int) = 11 ∧ (deepCount D : Int) = 3 ∧
      (singleEarCount D : Int) = 0 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
      2 ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ 5 ∧ (doublePocketCount D : Int) = 0 ∧
      gCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ gCH ∧
      gTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ gTH ∧
      fL ≤ ((dddFaces D).card : Int) ∧ ((dddFaces D).card : Int) ≤ fH := by omega
  have hMd68 (h : ((((((((box.m.lo = 30 ∧ box.m.hi = 30) ∧ box.B.lo = 17 ∧ box.B.hi = 17) ∧
      box.K.lo = 10 ∧ box.K.hi = 10) ∧ box.d.lo = 3 ∧ box.d.hi = 3) ∧
      box.e1.lo = 0 ∧ box.e1.hi = 0) ∧ box.e2.lo = 0 ∧ box.e2.hi = 0) ∧
      box.a.lo = 0 ∧ box.a.hi = 0) ∧ box.c1.lo = 2 ∧ box.c1.hi = 5) ∧ box.c2.lo = 0 ∧ box.c2.hi = 0)
      {gCL gCH gTL gTH fL fH : Int}
      (ht : ((box.gCore.lo = gCL ∧ box.gCore.hi = gCH) ∧ (box.gTip.lo = gTL ∧ box.gTip.hi = gTH)) ∧ box.f.lo = fL ∧ box.f.hi = fH) :
      (D.m : Int) = 30 ∧ (D.B : Int) = 17 ∧ (shellCount D : Int) = 10 ∧ (deepCount D : Int) = 3 ∧
      (singleEarCount D : Int) = 0 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
      2 ≤ (singlePocketCount D : Int) ∧ (singlePocketCount D : Int) ≤ 5 ∧ (doublePocketCount D : Int) = 0 ∧
      gCL ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ gCH ∧
      gTL ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ gTH ∧
      fL ≤ ((dddFaces D).card : Int) ∧ ((dddFaces D).card : Int) ≤ fH := by omega
  have hiCases : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 79 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiMem; exact hiMem
  rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, false_and, true_and, or_false] at hCls
    rcases hCls with h0 | h1
    · -- **`md[20]` `f = 0` (`fd[6]`, `[33, 34]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h0
      exact close_clean_peeled (sis := [33, 34]) (freeSis := [33, 34]) (grpSis := [])
        (f := 0) (c1 := 1) (K := 11) (B := 16) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 6) (optGrp := none) (Or.inl rfl)
        (fun _ h => Or.inl h)
        (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inl ⟨cov_md20_f0_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (hPeel.fd6_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega))
    · -- **`md[20]` `f = 1` (`fd[0]`, `[0, 1]` + `grp[0] = [35, 11, 21, 36]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h1
      exact close_clean_peeled (sis := [0, 1, 35, 11, 21, 36]) (freeSis := [0, 1]) (grpSis := [35, 11, 21, 36])
        (f := 1) (c1 := 1) (K := 11) (B := 16) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 0) (optGrp := some ⟨16, 11, 1, 7, 3, [false,true,false,false,false,false,false,false,false,false,false], [4,5,6,7]⟩)
        (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (free_info_ok (by native_decide))
        (fun grp hG => by
          cases hG
          refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
            grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
              have hAll := (by native_decide : ([35, 11, 21, 36].all fun s =>
                match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                | none => false
                | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                  (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                  [4,5,6,7].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                    | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                      | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
              have hx := List.all_eq_true.mp hAll si hSM
              rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
              refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
              have hy := hx.2 bIdx hbM
              rw [hMap] at hy; dsimp only at hy
              rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
              simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
        (fun h => by cases h) (Or.inr ⟨cov_md20_f1_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (hPeel.fd0_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega))
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    rcases hCls with ⟨h21, h21g⟩
    rcases h21g with ((h0 | h1) | h2) | h3
    · have hb := hMd21 h21 h0
      have hIn := hPeel.fd8_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 8).all fun t => t.tail.sum == 9) = true) hIn; omega
      exact close_clean_peeled (sis := [24]) (freeSis := [24]) (grpSis := [])
        (f := 0) (c1 := 2) (K := 11) (B := 16) (gCoreMax := 2) (gTipMax := 2)
        (excl := exclTuplesOf 8) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inl ⟨cov_md21_f0_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
    · -- **`md[21]` `f = 1, g ≤ 2` (`fd[9]`, `[39]`)**
      have hb := hMd21 h21 h1
      have hIn := hPeel.fd9_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 9).all fun t => t.tail.sum == 9) = true) hIn; omega
      exact close_clean_peeled (sis := [39]) (freeSis := [39]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 11) (B := 16) (gCoreMax := 2) (gTipMax := 2)
        (excl := exclTuplesOf 9) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md21_f1_le2_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
    · -- **`md[21]` `f = 1, gCore = 3` (`fd[203]`, `[4]`)**
      have hb := hMd21 h21 h2
      have hIn := hPeel.fd203_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inl ⟨by omega, by omega, by omega⟩) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 203).all fun t => t.tail.sum == 9) = true) hIn; omega
      exact close_clean_peeled (sis := [4]) (freeSis := [4]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 11) (B := 16) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 203) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md21_f1_g3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
    · -- **`md[21]` `f = 1, gTip = 3` (`fd[203]`, `[4]`)**
      have hb := hMd21 h21 h3
      have hIn := hPeel.fd203_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inr ⟨by omega, by omega⟩) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 203).all fun t => t.tail.sum == 9) = true) hIn; omega
      exact close_clean_peeled (sis := [4]) (freeSis := [4]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 11) (B := 16) (gCoreMax := 2) (gTipMax := 3)
        (excl := exclTuplesOf 203) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md21_f1_g3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    rcases hCls with h0 | h1
    · -- **`md[22]` `gCore ≤ 2` (`fd[190]`, `[41, 28]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h0
      have hIn := hPeel.fd190_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · exact close_cap_peeled (sis := [41, 28]) (f := 0) (K := 9) (B := 16) (gCoreMax := 2)
          (cap_info_ok (by native_decide)) (Or.inl ⟨cov_md22_f0_le2_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) hf0 hIn
      · exact close_cap_peeled (sis := [41, 28]) (f := 1) (K := 9) (B := 16) (gCoreMax := 2)
          (cap_info_ok (by native_decide)) (Or.inr ⟨cov_md22_f1_le2_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) hf1 hIn
    · -- **`md[22]` `gCore = 3` (`fd[191]`, `[28]`, `f = 0` empty!)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h1
      have hIn := hPeel.fd191_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · classical
        let B0 := extractD3BaseCycle D hT (by omega) (by omega)
        have hPure2 : (pureShellSites D).card = 2 := by have := pureShell_pocket_conservation_of_cover D hT (by omega); omega
        have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
          ext s; simp only [Finset.mem_sdiff]
          exact ⟨fun hs => ⟨(Finset.mem_filter.mp hs).1, fun hp => let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; (Finset.mem_filter.mp hp).2 z hz ha⟩,
            fun ⟨hsS, hnp⟩ => by by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩)⟩
        have hSub : pureShellSites D ⊆ ShellSites D := Finset.filter_subset _ _
        have hB0L : B0.C.length = 9 := by
          have := congrArg Finset.card B0.hImgDS
          rw [Finset.card_image_of_injective _ B0.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
              hDSEq, Finset.card_sdiff_of_subset hSub, ShellSites_card, hPure2] at this; omega
        obtain ⟨_, _, _, _, sig, _, _, _, hC⟩ := d3_base_extract_coreSig D hT (by omega) (by omega) B0 hB0L hIn
        have hM := (hC.resolve_right (fun h => by omega)).2
        rw [f0_empty_fd191_192_193_ok.1] at hM; cases hM
      · exact close_cap_peeled (sis := [28]) (f := 1) (K := 9) (B := 16) (gCoreMax := 3)
          (cap_info_ok (by native_decide)) (Or.inr ⟨cov_md22_f1_g3_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) hf1 hIn
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    rcases hCls with ((h0 | h1) | h2) | h3
    · -- **`md[67]` `f = 0, g ≤ 3` (`fd[7]`, `[22, 12]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h0
      exact close_clean_peeled (sis := [22, 12]) (freeSis := [22, 12]) (grpSis := [])
        (f := 0) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 7) (optGrp := none) (Or.inl rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inl ⟨cov_md67_f0_le3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (hPeel.fd7_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega))
    · -- **`md[67]` `f = 1, g ≤ 3` (`fd[1]`, `[13, 37]` + `grp[1] = [23, 38, 2, 3, 14]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h1
      exact close_clean_peeled (sis := [13, 37, 23, 38, 2, 3, 14]) (freeSis := [13, 37]) (grpSis := [23, 38, 2, 3, 14])
        (f := 1) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 1) (optGrp := some ⟨17, 10, 1, 6, 3, [false,true,false,false,false,false,false,false,false,false], [12,13,14,15,16]⟩)
        (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (free_info_ok (by native_decide))
        (fun grp hG => by
          cases hG
          refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
            grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
              have hAll := (by native_decide : ([23, 38, 2, 3, 14].all fun s =>
                match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                | none => false
                | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                  (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                  [12,13,14,15,16].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                    | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                      | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
              have hx := List.all_eq_true.mp hAll si hSM
              rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
              refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
              have hy := hx.2 bIdx hbM
              rw [hMap] at hy; dsimp only at hy
              rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
              simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
        (fun h => by cases h) (Or.inr ⟨cov_md67_f1_le3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (hPeel.fd1_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega))
    · -- **`md[67]` `gCore = 4` (`fd[195]`, `[29, 42]` + `grp[2] = [30, 18, 43, 8, 31, 44]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h2
      have hIn := hPeel.fd195_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inl ⟨by omega, by omega, by omega⟩) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · exact close_clean_peeled (sis := [29, 42, 30, 18, 43, 8, 31, 44]) (freeSis := [29, 42]) (grpSis := [30, 18, 43, 8, 31, 44])
          (f := 0) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 4) (gTipMax := 4)
          (excl := exclTuplesOf 195) (optGrp := some ⟨17, 10, 1, 6, 4, [false,true,false,false,false,false,false,false,false,false], [34,35,36,37,38,39]⟩)
          (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (free_info_ok (by native_decide))
          (fun grp hG => by
            cases hG
            refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
              grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
                have hAll := (by native_decide : ([30, 18, 43, 8, 31, 44].all fun s =>
                  match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                  | none => false
                  | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                    (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                    [34,35,36,37,38,39].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                      | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                        | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
                have hx := List.all_eq_true.mp hAll si hSM
                rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
                refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
                have hy := hx.2 bIdx hbM
                rw [hMap] at hy; dsimp only at hy
                rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
                simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
          (fun h => by cases h) (Or.inl ⟨cov_md67_f0_g4_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) hf0 hIn
      · exact close_clean_peeled (sis := [29, 42, 30, 18, 43, 8, 31, 44]) (freeSis := [29, 42]) (grpSis := [30, 18, 43, 8, 31, 44])
          (f := 1) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 4) (gTipMax := 4)
          (excl := exclTuplesOf 195) (optGrp := some ⟨17, 10, 1, 6, 4, [false,true,false,false,false,false,false,false,false,false], [34,35,36,37,38,39]⟩)
          (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (free_info_ok (by native_decide))
          (fun grp hG => by
            cases hG
            refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
              grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
                have hAll := (by native_decide : ([30, 18, 43, 8, 31, 44].all fun s =>
                  match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                  | none => false
                  | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                    (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                    [34,35,36,37,38,39].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                      | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                        | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
                have hx := List.all_eq_true.mp hAll si hSM
                rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
                refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
                have hy := hx.2 bIdx hbM
                rw [hMap] at hy; dsimp only at hy
                rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
                simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
          (fun h => by cases h) (Or.inr ⟨cov_md67_f1_g4_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) hf1 hIn
    · -- **`md[67]` `gTip = 4` (`fd[195]`, `[29, 42]` + `grp[2] = [30, 18, 43, 8, 31, 44]`)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h3
      have hIn := hPeel.fd195_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inr ⟨by omega, by omega⟩) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · exact close_clean_peeled (sis := [29, 42, 30, 18, 43, 8, 31, 44]) (freeSis := [29, 42]) (grpSis := [30, 18, 43, 8, 31, 44])
          (f := 0) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 3) (gTipMax := 4)
          (excl := exclTuplesOf 195) (optGrp := some ⟨17, 10, 1, 6, 4, [false,true,false,false,false,false,false,false,false,false], [34,35,36,37,38,39]⟩)
          (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (free_info_ok (by native_decide))
          (fun grp hG => by
            cases hG
            refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
              grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
                have hAll := (by native_decide : ([30, 18, 43, 8, 31, 44].all fun s =>
                  match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                  | none => false
                  | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                    (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                    [34,35,36,37,38,39].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                      | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                        | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
                have hx := List.all_eq_true.mp hAll si hSM
                rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
                refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
                have hy := hx.2 bIdx hbM
                rw [hMap] at hy; dsimp only at hy
                rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
                simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
          (fun h => by cases h) (Or.inl ⟨cov_md67_f0_g4_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) hf0 hIn
      · exact close_clean_peeled (sis := [29, 42, 30, 18, 43, 8, 31, 44]) (freeSis := [29, 42]) (grpSis := [30, 18, 43, 8, 31, 44])
          (f := 1) (c1 := 1) (K := 10) (B := 17) (gCoreMax := 3) (gTipMax := 4)
          (excl := exclTuplesOf 195) (optGrp := some ⟨17, 10, 1, 6, 4, [false,true,false,false,false,false,false,false,false,false], [34,35,36,37,38,39]⟩)
          (Or.inl rfl) (fun si h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (free_info_ok (by native_decide))
          (fun grp hG => by
            cases hG
            refine ⟨by decide, by decide, fun i hi => by interval_cases i <;> decide, ⟨by decide, by decide⟩,
              grp_bundle_ok (by native_decide), fun si hSL hSM d hD c hC => by
                have hAll := (by native_decide : ([30, 18, 43, 8, 31, 44].all fun s =>
                  match cyclicDPAllPayloads[s]?.bind Payload.decode |>.bind decodeK301FullCert with
                  | none => false
                  | some cc => cc.skels.size == 1 && cc.modeId == 3 &&
                    (cc.skels.getD 0 default).ears == #[(0, 1)] && (cc.skels.getD 0 default).i2f.getD 0 0 == 0 &&
                    [34,35,36,37,38,39].all fun bIdx => match cyclicDPAptToShard[bIdx]? with
                      | none => false | some sf => match cyclicDPAllPayloads[sf]?.bind Payload.decode |>.bind decodeK301FullCert with
                        | none => false | some cf => cf.modeId == cc.modeId && skel301Eq (cf.skels.getD 0 default) (cc.skels.getD 0 default)) = true)
                have hx := List.all_eq_true.mp hAll si hSM
                rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hD, Option.bind_some, hC] at hx
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
                refine ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, fun bIdx siF hSFL hbM hMap dF hDF cF hCF => ?_⟩
                have hy := hx.2 bIdx hbM
                rw [hMap] at hy; dsimp only at hy
                rw [Array.getElem?_eq_getElem hSFL, Option.bind_some, hDF, Option.bind_some, hCF] at hy
                simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact hy⟩)
          (fun h => by cases h) (Or.inr ⟨cov_md67_f1_g4_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) hf1 hIn
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    rcases hCls with ⟨h68, h68g⟩
    rcases h68g with (h0 | h1) | h2
    · have hb := hMd68 h68 h0
      have hIn := hPeel.fd10_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 10).all fun t => t.tail.sum == 8) = true) hIn; omega
      exact close_clean_peeled (sis := [40]) (freeSis := [40]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 10) (B := 17) (gCoreMax := 2) (gTipMax := 2)
        (excl := exclTuplesOf 10) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md68_f1_le2_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
    · -- **`md[68]` `f = 1, gCore = 3` (`fd[154]`, `[32]`)**
      have hb := hMd68 h68 h1
      have hIn := hPeel.fd154_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inl ⟨by omega, by omega, by omega⟩) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 154).all fun t => t.tail.sum == 8) = true) hIn; omega
      exact close_clean_peeled (sis := [32]) (freeSis := [32]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 10) (B := 17) (gCoreMax := 3) (gTipMax := 3)
        (excl := exclTuplesOf 154) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md68_f1_g3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
    · -- **`md[68]` `f = 1, gTip = 3` (`fd[154]`, `[32]`)**
      have hb := hMd68 h68 h2
      have hIn := hPeel.fd154_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (Or.inr ⟨by omega, by omega⟩) (by omega)
      have hC1 : singlePocketCount D = 2 := by
        have := d3_c1_eq_of_excl D hT (by omega) (by omega) (by omega) (by decide : ((exclTuplesOf 154).all fun t => t.tail.sum == 8) = true) hIn; omega
      exact close_clean_peeled (sis := [32]) (freeSis := [32]) (grpSis := [])
        (f := 1) (c1 := 2) (K := 10) (B := 17) (gCoreMax := 2) (gTipMax := 3)
        (excl := exclTuplesOf 154) (optGrp := none) (Or.inr rfl)
        (fun _ h => Or.inl h) (free_info_ok (by native_decide)) (fun _ h => by cases h) (fun _ => rfl)
        (Or.inr ⟨cov_md68_f1_g3_ok, rfl⟩)
        D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
        hC1 (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) hIn
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    rcases hCls with h0 | h1
    · -- **`md[69]` `gCore ≤ 2` (`fd[192]`, `[5, 6, 17]`, `f = 0` empty!)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h0
      have hIn := hPeel.fd192_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · classical
        let B0 := extractD3BaseCycle D hT (by omega) (by omega)
        have hPure2 : (pureShellSites D).card = 2 := by have := pureShell_pocket_conservation_of_cover D hT (by omega); omega
        have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
          ext s; simp only [Finset.mem_sdiff]
          exact ⟨fun hs => ⟨(Finset.mem_filter.mp hs).1, fun hp => let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; (Finset.mem_filter.mp hp).2 z hz ha⟩,
            fun ⟨hsS, hnp⟩ => by by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩)⟩
        have hSub : pureShellSites D ⊆ ShellSites D := Finset.filter_subset _ _
        have hB0L : B0.C.length = 8 := by
          have := congrArg Finset.card B0.hImgDS
          rw [Finset.card_image_of_injective _ B0.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
              hDSEq, Finset.card_sdiff_of_subset hSub, ShellSites_card, hPure2] at this; omega
        obtain ⟨_, _, _, _, sig, _, _, _, hC⟩ := d3_base_extract_coreSig D hT (by omega) (by omega) B0 hB0L hIn
        have hM := (hC.resolve_right (fun h => by omega)).2
        rw [f0_empty_fd191_192_193_ok.2.1] at hM; cases hM
      · exact close_cap_peeled (sis := [5, 6, 17]) (f := 1) (K := 8) (B := 17) (gCoreMax := 2)
          (cap_info_ok (by native_decide)) (Or.inr ⟨cov_md69_f1_le2_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) hf1 hIn
    · -- **`md[69]` `gCore ∈ [3, 4]` (`fd[193]`, `[6, 17]`, `f = 0` empty!)**
      have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h1
      have hIn := hPeel.fd193_excl D hT (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      rcases (show (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 by omega) with hf0 | hf1
      · classical
        let B0 := extractD3BaseCycle D hT (by omega) (by omega)
        have hPure2 : (pureShellSites D).card = 2 := by have := pureShell_pocket_conservation_of_cover D hT (by omega); omega
        have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
          ext s; simp only [Finset.mem_sdiff]
          exact ⟨fun hs => ⟨(Finset.mem_filter.mp hs).1, fun hp => let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; (Finset.mem_filter.mp hp).2 z hz ha⟩,
            fun ⟨hsS, hnp⟩ => by by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩)⟩
        have hSub : pureShellSites D ⊆ ShellSites D := Finset.filter_subset _ _
        have hB0L : B0.C.length = 8 := by
          have := congrArg Finset.card B0.hImgDS
          rw [Finset.card_image_of_injective _ B0.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
              hDSEq, Finset.card_sdiff_of_subset hSub, ShellSites_card, hPure2] at this; omega
        obtain ⟨_, _, _, _, sig, _, _, _, hC⟩ := d3_base_extract_coreSig D hT (by omega) (by omega) B0 hB0L hIn
        have hM := (hC.resolve_right (fun h => by omega)).2
        rw [f0_empty_fd191_192_193_ok.2.2] at hM; cases hM
      · exact close_cap_peeled (sis := [6, 17]) (f := 1) (K := 8) (B := 17) (gCoreMax := 4)
          (cap_info_ok (by native_decide)) (Or.inr ⟨cov_md69_f1_g34_ok, rfl⟩)
          D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) hf1 hIn
  · simp only [Nat.reduceEqDiff, false_and, true_and, false_or, or_false] at hCls
    have h0 := hCls
    have hb := hU _ _ _ _ _ _ _ _ _ _ _ _ h0
    exact close_md79_of_fd194 hPeel D hT hb.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hb.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)


end

end DiskCovering.N30.Lower.Residual.CyclicDP.WeightedPeeled
