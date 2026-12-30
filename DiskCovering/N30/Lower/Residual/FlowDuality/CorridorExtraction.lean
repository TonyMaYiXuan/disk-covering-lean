module

public import DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
import Mathlib.Tactic

@[expose] public section

/-!
Geometric cyclic boundary-corridor decomposition and certified K2-oracle slot
alignment directly on any prepared strict 30-disk Voronoi competitor
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`) equipped with a
cyclic excised complex `E: K4ExcisedComplex D cert.B0`:

1. **All-`d` Deep-Core Connectivity, Euler Formula & Boundary Ring (`extractDeepCoreRing`)**:
   - Proves `(deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card`
     unconditionally from `DeepGraphConnected D` via
     `FiniteCycleFilling.restricted_euler` and `ZMod 2` cycle filling.
   - Proves that around every `s ∈ deepShellSites D`, the deep neighbors form a
     single proper contiguous cyclic interval in `s`'s full star, no two `DSS`
     faces share an `SS` edge, and the deep-core boundary is a single simple
     cycle `core: Fin R → Fin D.m` (`4 ≤ R`) carrying exact `ddsChain`,
     `ddsVerts`, `dssFace`, and `outerCoreApex` decompositions together with
     all-`d` `ZMod 2` pure-shell planar separation.

2. **Excised Core-Block Cover, 3-Way Surviving Face Partition & Outer-Fan Walk**:
   - Generalizes `CoreBlockCover` to `ExcisedCoreBlockCover D E`
     (`originalBlock root = DeepSites D ∪ E.survivingShell`), covering both
     `a = 0` (`E.excisedLeafSites = ∅`) and `a = 1` attached-leaf excisions.
   - Proves the exact 3-way partition of `E.survivingFaces` across all 6
     `K4ExcisionBlock` variants and walks CCW around every surviving shell
     vertex to prove contiguous cyclic `Fin cert.B0` outer-fan block arcs and
     exact degree accounting (including automatic `1 ≤ gT` on double-pocket
     tips and automatic `ear1`/`quad2` block counts at `cert.a = 0`).

3. **Surviving Pocket Attachment & `k4CorridorDecomp_of_excised`**:
   - Attaches every surviving single pocket (`c1`) and double pocket
     (`left2L` / `right2R`) to a unique core-ring step `j: Fin R` and builds
     `K4AutomatonSpec.K4CorridorDecomp D cert E` directly from `(D, E)`
     (plus clean specializations `k4CorridorDecomp_of_excised_a0` and
     `k4CorridorDecomp_of_clean`).

4. **Schema-Driven K2 Slot Alignment & Master K4 Exclusion**:
   - Connects `Oracles.OracleAdapter.k4CertifiedSlotOracle_of_cover` (from
     `CertifiedK2BoxOracle`) directly to
     `K4AutomatonSpec.K4OracleSlotAlignment D cert E P O S CD` via
     `k4OracleSlotAlignment_of_certifiedK2`, and exports
     `k4_cover_excluded_of_excised_and_k2`,
     `k4_cover_excluded_of_excised_a0_and_k2`, and
     `k4_cover_excluded_of_box_and_k2`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem deep_neighbor_mem_interior
   site_decomposition face_count_euler)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy exists_origin_deep_site
   seven_le_boundary boundaryShift boundaryShift_zero boundaryShift_one boundaryShift_add
   boundaryShift_eq_iff boundaryPrev boundaryNext_prev boundaryPrev_next
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell oooBoundaryEdges shellBoundaryEdges
   fanDegree zeroFanCount zeroFanSites maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars_face_val forwardQuadCap_face_val backwardQuadCap_face_val
   singleEarIndices quadCapIndices singleEarCount quadCapCount attachedLeafCount
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount deepFaces nonDeepFaces)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext GlobalDualWeights)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (IntCoreTuple K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces mem_dddFaces_iff MatchesK4Family)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint checkNo00Immune)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4SliceGuards checkK4Slice_full_guards checkK4SliceMatchesBox
   matchesK4Family_of_domainBox PhysicalLeaf4
   forwardQuadCap_excision backwardQuadCap_excision
   eq17LeftWeight eq17RightWeight K4ExcisionBlock K4ExcisedComplex
   deepDssCount deepDdsCount deepDddCount deepBranchCount deepVoronoiEdges
   K4DualPriceData buildK4GlobalDualWeights K4CertifiedSlotOracle
   k4_no00_immunity_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (boundaryPrev_eq_ownerPrev ownerStep_two_ownerPrev ear_face_structure)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover ownerStep_val ownerStep_add ownerStep_eq_boundaryShift
   outsideFace_directedEdges boundaryEdgeFace_directedEdges
   centralFaces ssoFaces sooFacesClean clean_face_partition)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization
  (deepShellSites_union_pureShellSites
   finRotate_ne_self_of_two_le finRotate_two_ne_self_of_three_le
   finRotate_three_ne_self_of_four_le cycle_no_triangle)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (filling_eval_edge filling_pair_add interior_cycle_filling_no_untouched_shell
   exists_filling_of_simple_cycle doublePocketSites)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (CertifiedK2BoxOracle FaceVertexAlignment BoundaryWeightAlignment
   BlockBoundarySpecCompat blockIsLeafPad blockPadParamsOpt excisedLeafPadBlocks
   k4CertifiedSlotOracle_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CutKind K4CutPair K4ShellSig K4Ear2Orient K4AutomatonSchema
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind
   classify_outerplanar_deep_core coreTupleOfEuler coreTupleOfEuler_dddFaces
   excised_B0_pos excisedBlock_disjoint_dddFaces_of_nonCm4
   dddFaces_subset_survivingFaces dddFace_sorted_tau_triple deep_dds_count_euler
   K4TransitionComplete K4PocketAndFanGuards k4PocketAndFanGuards_of_domainBox K4PocketGuardsAt
   K4CorridorStep K4CorridorDecomp cutPairAt
   K4CoreOracleAlignment K4OracleSlotAlignment
   k4_cover_excluded_of_excised_complete k4_cover_excluded_of_box_complete
   cleanExcisedComplex cleanExcisedComplex_balance
   opCoreCatalog finRotate_iterate_val finRotate_iterate_self
   finRotate_map_finRange_perm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent unitBoundaryCells voronoiEdges mem_voronoiEdges_iff
   pair_mem_voronoiEdges_iff face_exists_third_label)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph activeLink)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three exists_free_directed_edge)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
  (exists_ordered_boundary_link nextNeighbor prevNeighbor
   BoundaryTie boundaryTie_iff link_degree_pair link_degree prev next_prev)
open DiskCovering.Geometry.CentralPatch
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary faceBoundary_closed
   faceBoundary_linearIndependent existsUnique_actual_filling)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral (boundaryEdges)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (Balanced outgoing incoming SimpleCycle exists_simpleCycle finRotate_val)
open DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
  (LabelConnected restrictedSrc restrictedDst restricted_euler)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (shellSites deepSites)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex originalBlock origin_mem originalBlock_subset mem_originalBlock adj)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
  (pairFaces pair_card_le_two positive_no_reverse)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
  (faces rim Data of_normalizedCover rim_order_of_edge_eq)
open DiskCovering.Geometry.CentralPatch.CentralPatchEuler (face_count face_card)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: All-`d` Deep-Core Connectivity, Euler Formula & Boundary Ring -/

/-- Induced connectivity of the deep subgraph `(DeepSites D, deepVoronoiEdges D)`. -/
def DeepGraphConnected {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Prop :=
  ∀ u ∈ DeepSites D, ∀ v ∈ DeepSites D,
    Relation.ReflTransGen
      (fun a b => a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ VoronoiAdjacent D.center a b) u v

theorem deepGraphConnected_of_d1 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd1 : deepCount D = 1) : DeepGraphConnected D := by
  intro u hu v hv
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (DeepSites D).card = 1 by rw [DeepSites_card]; exact hd1)
  have hu' : u = w := Finset.mem_singleton.mp (hw ▸ hu)
  have hv' : v = w := Finset.mem_singleton.mp (hw ▸ hv)
  subst hu'; subst hv'
  exact Relation.ReflTransGen.refl

theorem deepGraphConnected_of_d2_adj {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd2 : deepCount D = 2)
    {v0 v1 : Fin D.m} (hv0 : v0 ∈ DeepSites D) (hv1 : v1 ∈ DeepSites D)
    (hadj : VoronoiAdjacent D.center v0 v1) : DeepGraphConnected D := by
  have hpair : DeepSites D = {v0, v1} := by
    have hsub : ({v0, v1} : Finset (Fin D.m)) ⊆ DeepSites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hadj.1, DeepSites_card, hd2])).symm
  intro u hu v hv
  rw [hpair] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hv0, hv1, hadj⟩
  · exact Relation.ReflTransGen.single ⟨hv1, hv0, hadj.symm⟩
  · exact Relation.ReflTransGen.refl

theorem deepGraphConnected_of_euler_le_four (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    DeepGraphConnected D := by
  obtain ⟨⟨M⟩, _⟩ := classify_outerplanar_deep_core D hd hEuler
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hStep (i j : Fin (deepCount D))
      (h : j.val ∈ g.adj.getD i.val #[]) :
      Relation.ReflTransGen
        (fun a b => a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ VoronoiAdjacent D.center a b)
        (M.verts i).val (M.verts j).val :=
    Relation.ReflTransGen.single ⟨(M.verts i).property, (M.verts j).property, (M.adj_iff i j).mpr h⟩
  have hReach0 : ∀ i : Fin (deepCount D),
      Relation.ReflTransGen
        (fun a b => a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ VoronoiAdjacent D.center a b)
        (M.verts ⟨0, by rcases hd with h | h | h <;> omega⟩).val (M.verts i).val := by
    rcases hd with hd2 | hd3 | hd4
    · have hgLt : M.gIdx < 1 := by simpa [opCoreCatalog, hd2] using M.hgIdx
      have hg0 : M.gIdx = 0 := by omega
      intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with h0 | h1
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
        exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [g, hd2, hg0, opCoreCatalog])
    · have hgLt : M.gIdx < 2 := by simpa [opCoreCatalog, hd3] using M.hgIdx
      have h01 : 1 ∈ g.adj.getD 0 #[] := by
        rcases (show M.gIdx = 0 ∨ M.gIdx = 1 by omega) with hg | hg <;>
          simp [g, hd3, hg, opCoreCatalog]
      have h12 : 2 ∈ g.adj.getD 1 #[] := by
        rcases (show M.gIdx = 0 ∨ M.gIdx = 1 by omega) with hg | hg <;>
          simp [g, hd3, hg, opCoreCatalog]
      intro i
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with h0 | h1 | h2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]
        exact (hStep ⟨0, by omega⟩ ⟨1, by omega⟩ h01).trans (hStep ⟨1, by omega⟩ ⟨2, by omega⟩ h12)
    · have hgLt : M.gIdx < 4 := by simpa [opCoreCatalog, hd4] using M.hgIdx
      intro i
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases (show M.gIdx = 0 ∨ M.gIdx = 1 ∨ M.gIdx = 2 ∨ M.gIdx = 3 by omega) with
        hg | hg | hg | hg
      · have h01 : 1 ∈ g.adj.getD 0 #[] := by simp [g, hd4, hg, opCoreCatalog]
        have h12 : 2 ∈ g.adj.getD 1 #[] := by simp [g, hd4, hg, opCoreCatalog]
        have h23 : 3 ∈ g.adj.getD 2 #[] := by simp [g, hd4, hg, opCoreCatalog]
        rcases hi with h0 | h1 | h2 | h3
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
        · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]
          exact (hStep ⟨0, by omega⟩ ⟨1, by omega⟩ h01).trans (hStep ⟨1, by omega⟩ ⟨2, by omega⟩ h12)
        · rw [show i = ⟨3, by omega⟩ from Fin.ext h3]
          exact ((hStep ⟨0, by omega⟩ ⟨1, by omega⟩ h01).trans
            (hStep ⟨1, by omega⟩ ⟨2, by omega⟩ h12)).trans (hStep ⟨2, by omega⟩ ⟨3, by omega⟩ h23)
      · rcases hi with h0 | h1 | h2 | h3
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
          exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]
          exact hStep ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨3, by omega⟩ from Fin.ext h3]
          exact hStep ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
      · rcases hi with h0 | h1 | h2 | h3
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
          exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]
          exact hStep ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨3, by omega⟩ from Fin.ext h3]
          exact hStep ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
      · rcases hi with h0 | h1 | h2 | h3
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
          exact hStep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨2, by omega⟩ from Fin.ext h2]
          exact hStep ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
        · rw [show i = ⟨3, by omega⟩ from Fin.ext h3]
          exact hStep ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [g, hd4, hg, opCoreCatalog])
  have hSymm : ∀ {a b : Fin D.m},
      Relation.ReflTransGen
        (fun x y => x ∈ DeepSites D ∧ y ∈ DeepSites D ∧ VoronoiAdjacent D.center x y) a b →
      Relation.ReflTransGen
        (fun x y => x ∈ DeepSites D ∧ y ∈ DeepSites D ∧ VoronoiAdjacent D.center x y) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩).trans ih
  intro u hu v hv
  let iu := M.verts.symm ⟨u, hu⟩
  let iv := M.verts.symm ⟨v, hv⟩
  have hiu : (M.verts iu).val = u := congrArg Subtype.val (M.verts.apply_symm_apply ⟨u, hu⟩)
  have hiv : (M.verts iv).val = v := congrArg Subtype.val (M.verts.apply_symm_apply ⟨v, hv⟩)
  rw [← hiu, ← hiv]
  exact (hSymm (hReach0 iu)).trans (hReach0 iv)

/-- **Unconditional All-`d` Deep-Core Euler Formula**:
for ANY strict 30-disk competitor `D` (`ResidualTarget D`) with connected deep
subgraph `DeepGraphConnected D`, the deep subcomplex satisfies
`|deepVoronoiEdges D| + 1 = deepCount D + |dddFaces D|`, and when
`2 ≤ deepCount D`, every deep vertex has `1 ≤ deepDegree D v`. -/
theorem deep_euler_of_connected (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) :
    (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card ∧
    (2 ≤ deepCount D → ∀ v ∈ DeepSites D, 1 ≤ deepDegree D v) := by
  obtain ⟨v0, hv0D, _⟩ := exists_origin_deep_site D hT
  have : Nonempty {v : Fin D.m // v ∈ DeepSites D} := ⟨⟨v0, hv0D⟩⟩
  let pv : Fin D.m → Prop := fun v => v ∈ DeepSites D
  let pe : Edge D.center → Prop := fun e => e.val ⊆ DeepSites D
  let pf : D.Face → Prop := fun f => f ∈ dddFaces D
  have hends : ∀ e : Edge D.center, pe e → pv e.src ∧ pv e.dst := fun e he =>
    ⟨he (e.labels_mem 0), he (e.labels_mem 1)⟩
  have hface : ∀ f : D.Face, pf f → ∀ e : Edge D.center, ¬ pe e → faceBoundary f e = 0 := by
    intro f hf e hne
    have hnot : ¬ touch f e := by
      intro ht
      exact hne (ht.trans ((mem_dddFaces_iff D f).mp hf))
    simp [faceBoundary, hnot]
  have hLabelConn : LabelConnected
      (restrictedSrc (Edge.src (c := D.center)) Edge.dst pv pe hends)
      (restrictedDst (Edge.src (c := D.center)) Edge.dst pv pe hends) := by
    intro x hx u v
    have hreach := hConn u.val u.property v.val v.property
    have haux : ∀ {a b : Fin D.m},
        Relation.ReflTransGen
          (fun p q => p ∈ DeepSites D ∧ q ∈ DeepSites D ∧ VoronoiAdjacent D.center p q) a b →
        ∀ (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D), x ⟨a, ha⟩ = x ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | refl => intro _ _; rfl
      | @tail b c _ hstep ih =>
        intro ha hc
        rw [ih ha hstep.1]
        let e : Edge D.center := edgeOfAdjacent hstep.2.2
        have hpe : pe e := by
          intro w hw
          simp only [e, edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hstep.1
          · exact hstep.2.1
        have hxe := hx ⟨e, hpe⟩
        have hbMem : b ∈ e.val := by simp [e, edgeOfAdjacent]
        have hcMem : c ∈ e.val := by simp [e, edgeOfAdjacent]
        rcases (e.mem_iff b).mp hbMem with hbs | hbd <;>
          rcases (e.mem_iff c).mp hcMem with hcs | hcd
        · exact (hstep.2.2.1 (hbs.trans hcs.symm)).elim
        · have h1 : (⟨b, hstep.1⟩ : {v // pv v}) = restrictedSrc (Edge.src (c := D.center)) Edge.dst pv pe hends ⟨e, hpe⟩ :=
            Subtype.ext hbs
          have h2 : (⟨c, hc⟩ : {v // pv v}) = restrictedDst (Edge.src (c := D.center)) Edge.dst pv pe hends ⟨e, hpe⟩ :=
            Subtype.ext hcd
          rw [h1, h2]; exact hxe
        · have h1 : (⟨b, hstep.1⟩ : {v // pv v}) = restrictedDst (Edge.src (c := D.center)) Edge.dst pv pe hends ⟨e, hpe⟩ :=
            Subtype.ext hbd
          have h2 : (⟨c, hc⟩ : {v // pv v}) = restrictedSrc (Edge.src (c := D.center)) Edge.dst pv pe hends ⟨e, hpe⟩ :=
            Subtype.ext hcs
          rw [h1, h2]; exact hxe.symm
        · exact (hstep.2.2.1 (hbd.trans hcd.symm)).elim
    exact haux hreach u.property v.property
  have hfill : ∀ z : Edge D.center → ZMod 2,
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence
        (Edge.src (c := D.center)) Edge.dst).mulVecLin z = 0 →
      (∀ e : Edge D.center, ¬ pe e → z e = 0) →
      ∃ c : D.Face → ZMod 2,
        (∑ f : D.Face, c f • faceBoundary f) = z ∧ ∀ f : D.Face, ¬ pf f → c f = 0 := by
    intro z hz hsupp
    obtain ⟨c, hc, _⟩ := existsUnique_actual_filling D.normalizedCover z hz
    have hintCycle : ∀ e : Edge D.center, z e ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne
      have hpe : pe e := by by_contra hnp; exact hne (hsupp e hnp)
      exact hpe.trans (DeepSites_subset_interior D)
    obtain ⟨hBnd0, _, hSh0⟩ := interior_cycle_filling_no_untouched_shell D hc hintCycle
    refine ⟨c, hc, fun f hnf => ?_⟩
    have hnotSub : ¬ f.val ⊆ DeepSites D := fun hsub => hnf ((mem_dddFaces_iff D f).mpr hsub)
    rw [Finset.not_subset] at hnotSub
    obtain ⟨w, hwf, hwnD⟩ := hnotSub
    rcases site_trichotomy D w with hwB | hwS | hwD
    · exact hBnd0 f w hwB hwf
    · refine hSh0 w hwS (fun e hwe => ?_) f hwf
      apply hsupp e
      intro hpe
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hpe hwe)
    · exact (hwnD hwD).elim
  have hRes := restricted_euler (Edge.src (c := D.center)) Edge.dst Edge.src_ne_dst
    faceBoundary (faceBoundary_linearIndependent D.normalizedCover)
    (faceBoundary_closed D.normalizedCover)
    pv pe pf hends hface hLabelConn hfill
  have hcardF : @Fintype.card {f : D.Face // pf f} (Subtype.fintype pf) = (dddFaces D).card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext f; simp [pf])
  have hcardV : @Fintype.card {v : Fin D.m // pv v} (Subtype.fintype pv) = deepCount D := by
    rw [← DeepSites_card, Fintype.card_subtype]
    exact congrArg Finset.card (by ext v; simp [pv])
  have hcardE : @Fintype.card {e : Edge D.center // pe e} (Subtype.fintype pe) =
      (deepVoronoiEdges D).card := by
    let equivE : {e : Edge D.center // pe e} ≃ {s : Finset (Fin D.m) // s ∈ deepVoronoiEdges D} :=
      { toFun := fun e => ⟨e.val.val, Finset.mem_filter.mpr ⟨e.val.property, e.property⟩⟩
        invFun := fun s => ⟨⟨s.val, (Finset.mem_filter.mp s.property).1⟩,
          (Finset.mem_filter.mp s.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [@Fintype.card_congr _ _ (Subtype.fintype pe) _ equivE, Fintype.card_coe]
  have hRes' : (dddFaces D).card + deepCount D = (deepVoronoiEdges D).card + 1 := by
    rw [hcardF, hcardV, hcardE] at hRes
    exact hRes
  refine ⟨by omega, fun hd2 v hv => ?_⟩
  have hne : ∃ w ∈ DeepSites D, w ≠ v := by
    by_contra hall; push Not at hall
    have hsub : DeepSites D ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (hall w hw)
    have hle : (DeepSites D).card ≤ 1 := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton v))
    rw [DeepSites_card] at hle; omega
  obtain ⟨w, hwD, hwv⟩ := hne
  have hreach := hConn v hv w hwD
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hwv rfl).elim
  | @head a b hstep _ _ =>
    exact Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hstep.2.2, hstep.2.1⟩⟩

/-- Shortest simple path inside `DeepSites D` between any two deep vertices under
`DeepGraphConnected D`. -/
theorem exists_simple_deep_path {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hConn : DeepGraphConnected D) {u v : Fin D.m}
    (hu : u ∈ DeepSites D) (hv : v ∈ DeepSites D) :
    ∃ (q : List (Fin D.m)) (hqlen : 1 ≤ q.length), q.Nodup ∧
      q[0]'(by omega) = u ∧ q[q.length - 1]'(by omega) = v ∧
      (∀ x ∈ q, x ∈ DeepSites D) ∧
      (∀ i (hi : i + 1 < q.length), VoronoiAdjacent D.center (q[i]'(by omega)) (q[i + 1]'hi)) := by
  let P := fun (q : List (Fin D.m)) =>
    1 ≤ q.length ∧ q.head? = some u ∧ q.getLast? = some v ∧
    (∀ x ∈ q, x ∈ DeepSites D) ∧
    (∀ i (hi : i + 1 < q.length), VoronoiAdjacent D.center (q[i]'(by omega)) (q[i + 1]'hi))
  have hex : ∃ q : List (Fin D.m), P q := by
    have hreach := hConn u hu v hv
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨[v], by simp, rfl, rfl, fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hv,
        fun i hi => by simp at hi⟩
    | @head a b hstep _ ih =>
      obtain ⟨q, hqlen, hqhead, hqlast, hqmem, hqadj⟩ := ih hstep.2.1
      refine ⟨a :: q, by simp, rfl, ?_, fun x hx => ?_, fun i hi => ?_⟩
      · cases q with
        | nil => simp at hqlen
        | cons _ _ => simpa using hqlast
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hstep.1
        · exact hqmem x hx
      · cases i with
        | zero =>
          cases q with
          | nil => simp at hqlen
          | cons b' qs =>
            simp only [List.head?_cons, Option.some.injEq] at hqhead
            subst hqhead
            simpa using hstep.2.2
        | succ m =>
          simpa using hqadj m (by simp at hi; omega)
  let minLen := Nat.find (show ∃ k, ∃ q, P q ∧ q.length = k from
    let ⟨q, hq⟩ := hex; ⟨q.length, q, hq, rfl⟩)
  obtain ⟨q, hqP, hqLenEq⟩ := Nat.find_spec (show ∃ k, ∃ q, P q ∧ q.length = k from
    let ⟨q, hq⟩ := hex; ⟨q.length, q, hq, rfl⟩)
  have hMin : ∀ q', P q' → q.length ≤ q'.length := fun q' hq' => by
    rw [hqLenEq]; exact Nat.find_min' _ ⟨q', hq', rfl⟩
  have hnd : q.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
    have hshort : ∀ (a b : Fin q.length), a.val < b.val → q[a.val] = q[b.val] → False := by
      intro a b hab hEq
      let q' : List (Fin D.m) := q.take a.val ++ q.drop b.val
      have hq'len : q'.length = a.val + (q.length - b.val) := by
        simp [q']
      have hltLen : q'.length < q.length := by omega
      have hq'pos : 1 ≤ q'.length := by have := b.isLt; omega
      have hq'head : q'.head? = some u := by
        by_cases ha0 : a.val = 0
        · have hq0 : q[0]'(by omega) = u := by
            have := hqP.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
            exact Option.some.inj this
          have hqb : q[b.val]'b.isLt = u := hEq.symm.trans (by simpa [ha0] using hq0)
          simp only [q', ha0, List.take_zero, List.nil_append, List.head?_eq_getElem?,
            List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem b.isLt, hqb]
        · have hneTake : q.take a.val ≠ [] := by
            intro he; have := congrArg List.length he; simp at this; omega
          rw [List.head?_append_of_ne_nil _ hneTake, List.head?_take]
          simp [ha0, hqP.2.1]
      have hq'last : q'.getLast? = some v := by
        have hneDrop : q.drop b.val ≠ [] := by
          intro he; have := congrArg List.length he; simp at this; omega
        rw [List.getLast?_append_of_ne_nil _ hneDrop, List.getLast?_drop]
        have hnotle : ¬ q.length ≤ b.val := by have := b.isLt; omega
        simp [hnotle, hqP.2.2.1]
      have hq'mem : ∀ x ∈ q', x ∈ DeepSites D := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hqP.2.2.2.1 x (List.mem_of_mem_take h1)
        · exact hqP.2.2.2.1 x (List.mem_of_mem_drop h2)
      have hq'adj : ∀ k (hk : k + 1 < q'.length),
          VoronoiAdjacent D.center (q'[k]'(by omega)) (q'[k + 1]'hk) := by
        intro k hk
        have hltA : (q.take a.val).length = a.val := by simp
        by_cases hk1 : k + 1 < a.val
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hqP.2.2.2.2 k (by omega)
        · by_cases hk2 : k < a.val
          · have hka : k + 1 = a.val := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              List.getElem_take, List.getElem_drop]
            have hidx : b.val + (k + 1 - (q.take a.val).length) = b.val := by omega
            simp only [hidx, ← hEq]
            have hka' : k + 1 = a.val := hka
            convert hqP.2.2.2.2 k (by omega) using 1
            simp [hka']
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hidx : b.val + (k + 1 - (q.take a.val).length) =
                (b.val + (k - (q.take a.val).length)) + 1 := by omega
            simp only [hidx]
            exact hqP.2.2.2.2 (b.val + (k - (q.take a.val).length)) (by omega)
      have := hMin q' ⟨hq'pos, hq'head, hq'last, hq'mem, hq'adj⟩
      omega
    rcases hlt_or with h | h
    · exact hshort i j h hij
    · exact hshort j i h hij.symm
  have h0 : q[0]'(by omega) = u := by
    have := hqP.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hlast : q[q.length - 1]'(by omega) = v := by
    have := hqP.2.2.1; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  exact ⟨q, hqP.1, hnd, h0, hlast, hqP.2.2.2.1, hqP.2.2.2.2⟩

private theorem cyclic_add_mod_eq {k a x : ℕ} (ha : a < k) (hx : x < k) :
    (a + x) % k = if a + x < k then a + x else a + x - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : a + x - k < k := by omega
    conv_lhs => rw [show a + x = (a + x - k) + k by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem cyclic_dist_rotate {k : ℕ} (iStart : Fin k) (t : ℕ) (ht : t < k) :
    (((finRotate k)^[t] iStart).val + k - iStart.val) % k = t := by
  rw [finRotate_iterate_val, cyclic_add_mod_eq iStart.isLt ht]
  split_ifs with hc
  · rw [show iStart.val + t + k - iStart.val = t + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · rw [show iStart.val + t - k + k - iStart.val = t by omega, Nat.mod_eq_of_lt ht]

/-- Around any `s ∈ deepShellSites D` under `DeepGraphConnected D`, the deep
neighbors of `s` form a single proper contiguous cyclic interval in `s`'s full
CCW star `(u, F)`. -/
theorem deep_neighbors_contiguous_around_deepShell {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hConn : DeepGraphConnected D)
    {s : Fin D.m} (hs : s ∈ deepShellSites D) :
    let hsS : s ∈ ShellSites D := (Finset.mem_filter.mp hs).1
    let hsNb : s ∉ unitBoundaryCells D.center :=
      (mem_interiorSites_iff D s).mp (ShellSites_subset_interior D hsS)
    let k := siteDegree D s
    ∀ (u : Fin k → Neighbor D.center s) (F : Fin k ≃ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center s),
      (∀ i : Fin k,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hsNb (u i)).next = u (finRotate k i) ∧
        F i = (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hsNb (u i)).face) →
      ∃ (iStart : Fin k) (m : ℕ),
        1 ≤ m ∧ m < k ∧ m = deepDegree D s ∧
        ∀ i : Fin k, (u i).val ∈ DeepSites D ↔
          (i.val + k - iStart.val) % k < m := by
  intro hsS hsNb k u F hcyc
  have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D hsS
  have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij]
    exact F.injective hF
  have hu_image : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; exact le_rfl
  have hF_verts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hsNb (u i)).complete_faces, (hcyc i).1]
  have hHasDeep : ∃ i : Fin k, (u i).val ∈ DeepSites D := by
    obtain ⟨v, hvD, hadj⟩ := (Finset.mem_filter.mp hs).2
    have hmem : v ∈ Finset.univ.image (fun i : Fin k => (u i).val) := by
      rw [hu_image]; exact mem_neighbors.mpr hadj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi ▸ hvD⟩
  have hHasNonDeep : ∃ i : Fin k, (u i).val ∉ DeepSites D := by
    obtain ⟨_, o, hoB, hadj⟩ := (mem_ShellSites_iff D s).mp hsS
    have hmem : o ∈ Finset.univ.image (fun i : Fin k => (u i).val) := by
      rw [hu_image]; exact mem_neighbors.mpr hadj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, fun hD => Finset.disjoint_left.mp (disjoint_boundary_deep D) hoB (hi ▸ hD)⟩
  -- Key separation: no alternating 4-tuple `d1, n1, d2, n2` in cyclic order around `s`
  have hNoAlt : ∀ (a : Fin k) (r1 r2 r3 : ℕ),
      0 < r1 → r1 < r2 → r2 < r3 → r3 < k →
      (u a).val ∈ DeepSites D →
      (u ((finRotate k)^[r1] a)).val ∉ DeepSites D →
      (u ((finRotate k)^[r2] a)).val ∈ DeepSites D →
      (u ((finRotate k)^[r3] a)).val ∉ DeepSites D → False := by
    intro a r1 r2 r3 hr1 hr12 hr23 hr3k haD hn1 hd2 hn2
    let i2 := (finRotate k)^[r2] a
    have ha_ne_i2 : a ≠ i2 := by
      intro h
      have hv := congrArg Fin.val h
      rw [finRotate_iterate_val, cyclic_add_mod_eq a.isLt (by omega)] at hv
      split_ifs at hv <;> omega
    obtain ⟨q, hqlen, hqnd, hq0, hqlast, hqmem, hqadj⟩ :=
      exists_simple_deep_path D hConn haD hd2
    have hq2 : 2 ≤ q.length := by
      by_contra hlt
      have h1 : q.length = 1 := by omega
      have : (u a).val = (u i2).val := hq0.symm.trans (by convert hqlast; omega)
      exact ha_ne_i2 (hu_inj this)
    let vs : List (Fin D.m) := s :: q
    have hvs_len : 3 ≤ vs.length := by simp [vs]; omega
    have hs_not_q : s ∉ q := fun hm =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) hsS (hqmem s hm)
    have hvs_nd : vs.Nodup := List.nodup_cons.mpr ⟨hs_not_q, hqnd⟩
    have hvs_adj : ∀ t (ht : t < vs.length),
        VoronoiAdjacent D.center (vs[t]'ht) (vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : (1 : ℕ) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, List.getElem_cons_zero, h1, List.getElem_cons_succ, hq0]
        exact (u a).property
      · by_cases htl : t + 1 = vs.length
        · have hm0 : (t + 1) % vs.length = 0 := by rw [htl, Nat.mod_self]
          simp only [vs, hm0, List.getElem_cons_zero]
          cases t with
          | zero => omega
          | succ m =>
            simp only [vs, List.getElem_cons_succ]
            have hm : m = q.length - 1 := by simp [vs] at htl; omega
            simpa [hm, hqlast] using (u i2).property.symm
        · have hlt : t + 1 < vs.length := by omega
          have hm : (t + 1) % vs.length = t + 1 := Nat.mod_eq_of_lt hlt
          simp only [hm]
          cases t with
          | zero => omega
          | succ m =>
            simp only [vs, List.getElem_cons_succ]
            exact hqadj m (by simp [vs] at hlt; omega)
    obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ :=
      exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun t =>
        {vs[t.val]'t.isLt, vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    have hintCycle : ∀ e : Edge D.center, cyc e ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hxVs : x ∈ vs := List.mem_toFinset.mp (hcycSub e hne hx)
      simp only [vs, List.mem_cons] at hxVs
      rcases hxVs with rfl | hxq
      · exact hsI
      · exact DeepSites_subset_interior D (hqmem x hxq)
    obtain ⟨hBnd0, _, hSh0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    -- Identify cycle edges incident to `s`: ONLY `{s, u a}` and `{s, u i2}`
    have hs_cyc_iff (j : Fin k) :
        cyc (edgeOfAdjacent (u j).property) = 1 ↔ j = a ∨ j = i2 := by
      have hmem_iff : ({s, (u j).val} : Finset (Fin D.m)) ∈ edgeSet ↔ j = a ∨ j = i2 := by
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, htEq⟩
          have hsIn : s ∈ ({vs[t.val]'t.isLt,
              vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
            rw [htEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsIn
          rcases hsIn with h1 | h2
          · have ht0 : t.val = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := t) (a₂ := ⟨0, by omega⟩) h1.symm)
            have h1mod : (t.val + 1) % vs.length = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
            have hvs0 : vs[t.val]'t.isLt = s := by simp only [ht0, vs, List.getElem_cons_zero]
            have hvs1 : vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = (u a).val := by
              simp only [h1mod, vs, List.getElem_cons_succ, hq0]
            have hpair : ({s, (u a).val} : Finset (Fin D.m)) = {s, (u j).val} := by
              rw [← htEq, hvs0, hvs1]
            have hm : (u a).val ∈ ({s, (u j).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact Or.inl (hu_inj (hm.resolve_left (u a).property.1.symm)).symm
          · have htl : (t.val + 1) % vs.length = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := ⟨(t.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨0, by omega⟩) h2.symm)
            have htLast : t.val = q.length := by
              have hlt := t.isLt
              by_cases hc : t.val + 1 < vs.length
              · rw [Nat.mod_eq_of_lt hc] at htl; omega
              · simp [vs] at hlt hc; omega
            have hget : vs[t.val]'t.isLt = (u i2).val := by
              have h1 : vs[(q.length - 1) + 1]'(by simp [vs]; omega) = q[q.length - 1]'(by omega) := rfl
              have htv : t.val = (q.length - 1) + 1 := by omega
              calc vs[t.val]'t.isLt = vs[(q.length - 1) + 1]'(by simp [vs]; omega) := by congr 1
                _ = q[q.length - 1]'(by omega) := h1
                _ = (u i2).val := hqlast
            have hvsEnd : vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              simp only [htl, vs, List.getElem_cons_zero]
            have hpair : ({(u i2).val, s} : Finset (Fin D.m)) = {s, (u j).val} := by
              rw [← htEq, hget, hvsEnd]
            have hm : (u i2).val ∈ ({s, (u j).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact Or.inr (hu_inj (hm.resolve_left (u i2).property.1.symm)).symm
        · rintro (hj | hj)
          · rw [hj]
            refine ⟨⟨0, by omega⟩, ?_⟩
            have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hvs0 : vs[0]'(by omega) = s := rfl
            have hvs1 : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = (u a).val := by
              have hvs1' : vs[1]'(by omega) = q[0]'(by omega) := rfl
              calc vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = vs[1]'(by omega) := by congr 1
                _ = q[0]'(by omega) := hvs1'
                _ = (u a).val := hq0
            rw [hvs0, hvs1]
          · rw [hj]
            refine ⟨⟨q.length, by simp [vs]⟩, ?_⟩
            have h0 : (q.length + 1) % vs.length = 0 := by simp [vs]
            have hget : vs[q.length]'(by simp [vs]) = (u i2).val := by
              have h1 : vs[(q.length - 1) + 1]'(by simp [vs]; omega) = q[q.length - 1]'(by omega) := rfl
              calc vs[q.length]'(by simp [vs]) = vs[(q.length - 1) + 1]'(by simp [vs]; omega) := by
                    congr 1; omega
                _ = q[q.length - 1]'(by omega) := h1
                _ = (u i2).val := hqlast
            have hvsEnd : vs[(q.length + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              simp only [h0, vs, List.getElem_cons_zero]
            rw [hget, hvsEnd, Finset.pair_comm]
      dsimp only [cyc, edgeOfAdjacent]
      by_cases hm : ({s, (u j).val} : Finset (Fin D.m)) ∈ edgeSet
      · simp [hm, hmem_iff.mp hm]
      · simp only [hm, ↓reduceIte, zero_ne_one, false_iff]
        intro hor; exact hm (hmem_iff.mpr hor)
    have hstep_coeff (r : ℕ) :
        coeff (F ((finRotate k)^[r] a)).val + coeff (F ((finRotate k)^[r + 1] a)).val =
          if (finRotate k)^[r + 1] a = a ∨ (finRotate k)^[r + 1] a = i2 then 1 else 0 := by
      let idx1 := (finRotate k)^[r] a
      let idx2 := (finRotate k)^[r + 1] a
      have hidx2 : idx2 = finRotate k idx1 := Function.iterate_succ_apply' (finRotate k) r a
      have hneF : (F idx1).val ≠ (F idx2).val := by
        intro hEq
        exact finRotate_ne_self_of_two_le (by omega) idx1
          ((F.injective (Subtype.ext hEq)).trans hidx2).symm
      have hadd := filling_pair_add D hfill hneF (e := edgeOfAdjacent (u idx2).property)
        (by
          change ({s, (u idx2).val} : Finset (Fin D.m)) ⊆ (F idx1).val.val
          rw [hF_verts idx1, ← hidx2]; simp [Finset.insert_subset_iff])
        (by
          change ({s, (u idx2).val} : Finset (Fin D.m)) ⊆ (F idx2).val.val
          rw [hF_verts idx2]; simp [Finset.insert_subset_iff])
      change coeff (F idx1).val + coeff (F idx2).val = cyc (edgeOfAdjacent (u idx2).property) at hadd
      rw [hadd]
      by_cases hor : idx2 = a ∨ idx2 = i2
      · have hite : (if idx2 = a ∨ idx2 = i2 then (1 : ZMod 2) else 0) = 1 := by simp [hor]
        rw [hite]; exact (hs_cyc_iff idx2).mpr hor
      · have hite : (if idx2 = a ∨ idx2 = i2 then (1 : ZMod 2) else 0) = 0 := by simp [hor]
        rw [hite]
        have hnot1 : cyc (edgeOfAdjacent (u idx2).property) ≠ 1 := fun h => hor ((hs_cyc_iff idx2).mp h)
        dsimp only [cyc] at hnot1 ⊢
        split_ifs at hnot1 ⊢ <;> first | rfl | contradiction
    have hrot_ne (t : ℕ) (ht0 : 0 < t) (htk : t < k) : (finRotate k)^[t] a ≠ a := by
      intro h; have hv := congrArg Fin.val h
      rw [finRotate_iterate_val, cyclic_add_mod_eq a.isLt htk] at hv
      split_ifs at hv <;> omega
    have hrot_ne2 (t : ℕ) (htk : t < k) (htne : t ≠ r2) : (finRotate k)^[t] a ≠ i2 := by
      intro h; have hv := congrArg Fin.val h
      rw [finRotate_iterate_val, finRotate_iterate_val,
        cyclic_add_mod_eq a.isLt htk, cyclic_add_mod_eq a.isLt (by omega)] at hv
      split_ifs at hv <;> omega
    have hconst1 : ∀ t < r2, coeff (F ((finRotate k)^[t] a)).val = coeff (F a).val := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hst := hstep_coeff m
        have hn1' : (finRotate k)^[m + 1] a ≠ a := hrot_ne (m + 1) (by omega) (by omega)
        have hn2' : (finRotate k)^[m + 1] a ≠ i2 := hrot_ne2 (m + 1) (by omega) (by omega)
        simp only [hn1', hn2', or_self, ↓reduceIte] at hst
        have hEq : coeff (F ((finRotate k)^[m] a)).val = coeff (F ((finRotate k)^[m + 1] a)).val := by
          have := congrArg (· + coeff (F ((finRotate k)^[m + 1] a)).val) hst
          have h2 : coeff (F ((finRotate k)^[m + 1] a)).val + coeff (F ((finRotate k)^[m + 1] a)).val = 0 :=
            CharTwo.add_self_eq_zero _
          rw [add_assoc, h2, add_zero, zero_add] at this
          exact this
        rw [← hEq, ih (by omega)]
    have hflip : coeff (F i2).val = coeff (F a).val + 1 := by
      have hst := hstep_coeff (r2 - 1)
      have hr2eq : r2 - 1 + 1 = r2 := by omega
      rw [hr2eq] at hst
      simp only [i2, or_true, ↓reduceIte] at hst
      have hprev := hconst1 (r2 - 1) (by omega)
      rw [hprev] at hst
      have := congrArg (coeff (F a).val + ·) hst
      have h2 : coeff (F a).val + coeff (F a).val = 0 := CharTwo.add_self_eq_zero _
      rw [← add_assoc, h2, zero_add] at this
      exact this
    have hconst2 : ∀ t, r2 ≤ t → t < k → coeff (F ((finRotate k)^[t] a)).val = coeff (F a).val + 1 := by
      intro t
      induction t with
      | zero => intro h _; omega
      | succ m ih =>
        intro hm hlt
        by_cases hmeq : m + 1 = r2
        · rw [hmeq]; exact hflip
        · have hst := hstep_coeff m
          have hn1' : (finRotate k)^[m + 1] a ≠ a := hrot_ne (m + 1) (by omega) hlt
          have hn2' : (finRotate k)^[m + 1] a ≠ i2 := hrot_ne2 (m + 1) hlt hmeq
          simp only [hn1', hn2', or_self, ↓reduceIte] at hst
          have hEq : coeff (F ((finRotate k)^[m] a)).val = coeff (F ((finRotate k)^[m + 1] a)).val := by
            have := congrArg (· + coeff (F ((finRotate k)^[m + 1] a)).val) hst
            have h2 : coeff (F ((finRotate k)^[m + 1] a)).val + coeff (F ((finRotate k)^[m + 1] a)).val = 0 :=
              CharTwo.add_self_eq_zero _
            rw [add_assoc, h2, add_zero, zero_add] at this
            exact this
          rw [← hEq, ih (by omega) (by omega)]
    -- Both `u (rot r1 a)` and `u (rot r3 a)` are non-deep and ≠ s, hence ∉ vs, forcing coeff = 0.
    have hkill_nonDeep (r : ℕ) (hndR : (u ((finRotate k)^[r] a)).val ∉ DeepSites D) :
        coeff (F ((finRotate k)^[r] a)).val = 0 := by
      let w := (u ((finRotate k)^[r] a)).val
      have hwf : w ∈ (F ((finRotate k)^[r] a)).val.val := by
        rw [hF_verts]; simp [w]
      have hw_not_vs : w ∉ vs := by
        simp only [vs, List.mem_cons, not_or]
        exact ⟨(u ((finRotate k)^[r] a)).property.1.symm, fun hq => hndR (hqmem w hq)⟩
      rcases site_trichotomy D w with hwB | hwS | hwD
      · exact hBnd0 _ w hwB hwf
      · refine hSh0 w hwS (fun e hwe => ?_) _ hwf
        by_contra hne
        exact hw_not_vs (List.mem_toFinset.mp (hcycSub e hne hwe))
      · exact (hndR hwD).elim
    have hc1 := (hconst1 r1 hr12).symm.trans (hkill_nonDeep r1 hn1)
    have hc2 := (hconst2 r3 (by omega) hr3k).symm.trans (hkill_nonDeep r3 hn2)
    rw [hc1, zero_add] at hc2
    exact one_ne_zero hc2
  -- Find a transition `non-deep → deep`: pick `i0` non-deep, walk forward to first deep `iStart`
  obtain ⟨iND, hiND⟩ := hHasNonDeep
  obtain ⟨iD, hiD⟩ := hHasDeep
  let distD := (iD.val + k - iND.val) % k
  have hreachD : (finRotate k)^[distD] iND = iD := by
    apply Fin.ext; rw [finRotate_iterate_val]
    have h1 := iND.isLt; have h2 := iD.isLt
    dsimp [distD]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show iND.val + (iD.val + k - iND.val) = iD.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  have hExDeep : ∃ r : ℕ, (u ((finRotate k)^[r] iND)).val ∈ DeepSites D :=
    ⟨distD, hreachD.symm ▸ hiD⟩
  let r0 := Nat.find hExDeep
  have hr0D : (u ((finRotate k)^[r0] iND)).val ∈ DeepSites D := Nat.find_spec hExDeep
  have hr0Pos : 1 ≤ r0 := by
    by_contra h0; have hz : r0 = 0 := by omega
    rw [hz] at hr0D; exact hiND hr0D
  have hr0Lt : r0 < k := lt_of_le_of_lt (Nat.find_min' hExDeep (hreachD.symm ▸ hiD))
    (Nat.mod_lt _ (by omega))
  let iStart := (finRotate k)^[r0] iND
  have hPrevND : (u ((finRotate k)^[k - 1] iStart)).val ∉ DeepSites D := by
    have hEq : (finRotate k)^[k - 1] iStart = (finRotate k)^[r0 - 1] iND := by
      apply Fin.ext; rw [finRotate_iterate_val, finRotate_iterate_val, finRotate_iterate_val]
      rw [Nat.mod_add_mod, show iND.val + r0 + (k - 1) = (iND.val + (r0 - 1)) + k by omega,
        Nat.add_mod_right]
    rw [hEq]
    exact Nat.find_min hExDeep (show r0 - 1 < r0 by omega)
  -- Find the first non-deep index `m` strictly after `iStart`
  have hExND : ∃ r : ℕ, (u ((finRotate k)^[r] iStart)).val ∉ DeepSites D :=
    ⟨k - 1, hPrevND⟩
  let m := Nat.find hExND
  have hmND : (u ((finRotate k)^[m] iStart)).val ∉ DeepSites D := Nat.find_spec hExND
  have hmPos : 1 ≤ m := by
    by_contra h0; have hz : m = 0 := by omega
    rw [hz] at hmND; exact hmND hr0D
  have hmLt : m < k := lt_of_le_of_lt (Nat.find_min' hExND hPrevND) (by omega)
  have hChar : ∀ r < k, (u ((finRotate k)^[r] iStart)).val ∈ DeepSites D ↔ r < m := by
    intro r hrk
    constructor
    · intro hrD
      by_contra hge
      have hge' : m ≤ r := Nat.le_of_not_lt hge
      have hrm : m < r := lt_of_le_of_ne hge' (fun h => hmND (h.symm ▸ hrD))
      have hrLt1 : r < k - 1 := by
        by_contra hge1
        have heq : r = k - 1 := by omega
        exact hPrevND (heq ▸ hrD)
      exact hNoAlt iStart m r (k - 1) hmPos hrm hrLt1 (by omega) hr0D hmND hrD hPrevND
    · intro hlt
      by_contra hnd
      exact Nat.find_min hExND hlt hnd
  have hIff : ∀ i : Fin k, (u i).val ∈ DeepSites D ↔ (i.val + k - iStart.val) % k < m := by
    intro i
    let r := (i.val + k - iStart.val) % k
    have hrk : r < k := Nat.mod_lt _ (by omega)
    have hreach : (finRotate k)^[r] iStart = i := by
      apply Fin.ext; rw [finRotate_iterate_val]
      have h1 := iStart.isLt; have h2 := i.isLt
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iStart.val + (i.val + k - iStart.val) = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    change (u i).val ∈ DeepSites D ↔ r < m
    rw [← hreach]; exact hChar r hrk
  have hmEq : m = deepDegree D s := by
    unfold deepDegree
    rw [← hu_image]
    have hfilt : (Finset.univ.image (fun i : Fin k => (u i).val)) ∩ DeepSites D =
        (Finset.univ.filter fun i : Fin k => (i.val + k - iStart.val) % k < m).image
          (fun i : Fin k => (u i).val) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, hD⟩; exact ⟨i, (hIff i).mp hD, rfl⟩
      · rintro ⟨i, hlt, rfl⟩; exact ⟨⟨i, rfl⟩, (hIff i).mpr hlt⟩
    rw [hfilt, Finset.card_image_of_injective _ hu_inj]
    let eShift : Fin m ↪ Fin k :=
      ⟨fun t => (finRotate k)^[t.val] iStart, fun a b hab => by
        have h1 := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) hab
        dsimp only at h1
        rw [cyclic_dist_rotate iStart a.val (lt_trans a.isLt hmLt),
          cyclic_dist_rotate iStart b.val (lt_trans b.isLt hmLt)] at h1
        exact Fin.ext h1⟩
    have himg : Finset.univ.filter (fun i : Fin k => (i.val + k - iStart.val) % k < m) =
        Finset.univ.map eShift := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hlt
        refine ⟨⟨(i.val + k - iStart.val) % k, hlt⟩, ?_⟩
        change (finRotate k)^[(i.val + k - iStart.val) % k] iStart = i
        apply Fin.ext; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (i.val + k - iStart.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      · rintro ⟨t, rfl⟩
        change (((finRotate k)^[t.val] iStart).val + k - iStart.val) % k < m
        rw [cyclic_dist_rotate iStart t.val (lt_trans t.isLt hmLt)]
        exact t.isLt
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ⟨iStart, m, hmPos, hmLt, hmEq, hIff⟩

/-- Under `DeepGraphConnected D`, no two distinct `DSS` faces share an `SS` edge. -/
theorem no_shared_dss_ss_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hConn : DeepGraphConnected D) {f1 f2 : D.Face}
    (hf1 : f1 ∈ dssFaces D) (hf2 : f2 ∈ dssFaces D) (hne : f1 ≠ f2)
    {s1 s2 : Fin D.m} (hs12 : s1 ≠ s2)
    (hs1ND : s1 ∉ DeepSites D) (hs2ND : s2 ∉ DeepSites D)
    (h1 : s1 ∈ f1.val ∧ s2 ∈ f1.val) (h2 : s1 ∈ f2.val ∧ s2 ∈ f2.val) : False := by
  -- Extract the distinct deep vertices `v1 ∈ f1`, `v2 ∈ f2`
  have hvEx (f : D.Face) (hf : f ∈ dssFaces D) (ha : s1 ∈ f.val) (hb : s2 ∈ f.val) :
      ∃ v ∈ DeepSites D, f.val = {s1, s2, v} := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2
    have hvMem : v ∈ f.val ∩ DeepSites D := by rw [hv]; simp
    have hvF := (Finset.mem_inter.mp hvMem).1
    have hvD := (Finset.mem_inter.mp hvMem).2
    have hvs1 : s1 ≠ v := fun h => hs1ND (h ▸ hvD)
    have hvs2 : s2 ≠ v := fun h => hs2ND (h ▸ hvD)
    exact ⟨v, hvD, face_vertices_of_three D.normalizedCover f hs12 hvs1 hvs2 ha hb hvF⟩
  obtain ⟨v1, hv1D, hf1Val⟩ := hvEx f1 hf1 h1.1 h1.2
  obtain ⟨v2, hv2D, hf2Val⟩ := hvEx f2 hf2 h2.1 h2.2
  have hv12 : v1 ≠ v2 := fun h => hne (Subtype.ext (by rw [hf1Val, hf2Val, h]))
  have hs1AdjV1 : VoronoiAdjacent D.center s1 v1 :=
    adjacent_of_face D f1 (fun h => hs1ND (h ▸ hv1D)) h1.1 (by rw [hf1Val]; simp)
  have hs1I : s1 ∈ D.interiorSites := deep_neighbor_mem_interior D hv1D hs1AdjV1.symm
  have hs1S : s1 ∈ ShellSites D := by
    have hu := shell_union_deep_eq_interior D
    rw [← hu, Finset.mem_union] at hs1I
    exact hs1I.resolve_right hs1ND
  have hs1DS : s1 ∈ deepShellSites D :=
    Finset.mem_filter.mpr ⟨hs1S, v1, hv1D, hs1AdjV1⟩
  have hs1Nb : s1 ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s1).mp hs1I
  let k := siteDegree D s1
  have hk4 : 4 ≤ k := interior_degree_ge_four D hs1I
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hs1Nb rfl
  obtain ⟨iStart, m, hm1, hmk, _, hIff⟩ :=
    deep_neighbors_contiguous_around_deepShell D hConn hs1DS u F hcyc
  have hF_verts (i : Fin k) : (F i).val.val = {s1, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hs1Nb (u i)).complete_faces, (hcyc i).1]
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij]
    exact F.injective hF
  -- Locate `s2 = u j0`; then `{F (prev j0), F j0} = {f1, f2}`, so both `u (prev j0)` and `u (next j0)` are deep.
  have hs1AdjS2 : VoronoiAdjacent D.center s1 s2 := adjacent_of_face D f1 hs12 h1.1 h1.2
  have hj0Ex : ∃ j0 : Fin k, (u j0).val = s2 := by
    let h1F := F.symm ⟨f1, h1.1⟩
    have hEq : (F h1F).val = f1 := congrArg Subtype.val (F.apply_symm_apply ⟨f1, h1.1⟩)
    have hm : s2 ∈ ({s1, (u h1F).val, (u (finRotate k h1F)).val} : Finset (Fin D.m)) := by
      rw [← hF_verts h1F, hEq]; exact h1.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (hs12 h.symm).elim
    · exact ⟨h1F, h.symm⟩
    · exact ⟨finRotate k h1F, h.symm⟩
  obtain ⟨j0, hj0⟩ := hj0Ex
  let jPrev := (finRotate k).symm j0
  let jNext := finRotate k j0
  have hIncS2 : ∀ i : Fin k, s2 ∈ (F i).val.val ↔ i = jPrev ∨ i = j0 := by
    intro i
    rw [hF_verts i]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact (hs12 h.symm).elim
      · exact Or.inr (hu_inj (h.symm.trans hj0.symm))
      · left
        have := hu_inj (h.symm.trans hj0.symm)
        exact ((finRotate k).eq_symm_apply.mpr this)
    · rintro (rfl | rfl)
      · right; right; rw [(finRotate k).apply_symm_apply, hj0]
      · right; left; exact hj0.symm
  let i1 := F.symm ⟨f1, h1.1⟩
  let i2 := F.symm ⟨f2, h2.1⟩
  have hi1Eq : (F i1).val = f1 := congrArg Subtype.val (F.apply_symm_apply ⟨f1, h1.1⟩)
  have hi2Eq : (F i2).val = f2 := congrArg Subtype.val (F.apply_symm_apply ⟨f2, h2.1⟩)
  have hi12 : i1 ≠ i2 := fun h => hne (by rw [← hi1Eq, ← hi2Eq, h])
  have hi1Mem := (hIncS2 i1).mp (hi1Eq.symm ▸ h1.2)
  have hi2Mem := (hIncS2 i2).mp (hi2Eq.symm ▸ h2.2)
  have hPairF : ((F jPrev).val = f1 ∧ (F j0).val = f2) ∨ ((F jPrev).val = f2 ∧ (F j0).val = f1) := by
    rcases hi1Mem with h1' | h1' <;> rcases hi2Mem with h2' | h2'
    · exact (hi12 (h1'.trans h2'.symm)).elim
    · exact Or.inl ⟨h1' ▸ hi1Eq, h2' ▸ hi2Eq⟩
    · exact Or.inr ⟨h2' ▸ hi2Eq, h1' ▸ hi1Eq⟩
    · exact (hi12 (h1'.trans h2'.symm)).elim
  have hPrevDeep : (u jPrev).val ∈ DeepSites D := by
    have hvPrev : (u jPrev).val ∈ (F jPrev).val.val := by rw [hF_verts]; simp
    have hneS1 : (u jPrev).val ≠ s1 := (u jPrev).property.1.symm
    have hneS2 : (u jPrev).val ≠ s2 := by
      rw [← hj0]; intro h
      exact finRotate_ne_self_of_two_le (by omega) jPrev
        ((finRotate k).apply_symm_apply j0 ▸ (hu_inj h).symm)
    rcases hPairF with ⟨hp, _⟩ | ⟨hp, _⟩
    · rw [hp, hf1Val] at hvPrev
      simp only [Finset.mem_insert, Finset.mem_singleton, hneS1, hneS2, false_or] at hvPrev
      exact hvPrev ▸ hv1D
    · rw [hp, hf2Val] at hvPrev
      simp only [Finset.mem_insert, Finset.mem_singleton, hneS1, hneS2, false_or] at hvPrev
      exact hvPrev ▸ hv2D
  have hNextDeep : (u jNext).val ∈ DeepSites D := by
    have hvNext : (u jNext).val ∈ (F j0).val.val := by rw [hF_verts]; simp [jNext]
    have hneS1 : (u jNext).val ≠ s1 := (u jNext).property.1.symm
    have hneS2 : (u jNext).val ≠ s2 := by
      rw [← hj0]; intro h
      exact finRotate_ne_self_of_two_le (by omega) j0 (hu_inj h)
    rcases hPairF with ⟨_, hn⟩ | ⟨_, hn⟩
    · rw [hn, hf2Val] at hvNext
      simp only [Finset.mem_insert, Finset.mem_singleton, hneS1, hneS2, false_or] at hvNext
      exact hvNext ▸ hv2D
    · rw [hn, hf1Val] at hvNext
      simp only [Finset.mem_insert, Finset.mem_singleton, hneS1, hneS2, false_or] at hvNext
      exact hvNext ▸ hv1D
  -- Contradiction with contiguous interval of length `m < k` around `iStart`:
  -- `jPrev` and `jNext` are in `< m`, while `j0` between them is `≥ m`.
  let r0 := (j0.val + k - iStart.val) % k
  let rP := (jPrev.val + k - iStart.val) % k
  let rN := (jNext.val + k - iStart.val) % k
  have hr0_ge : m ≤ r0 := by
    by_contra hlt; exact hs2ND (hj0 ▸ (hIff j0).mpr (Nat.lt_of_not_le hlt))
  have hrP_lt : rP < m := (hIff jPrev).mp hPrevDeep
  have hrN_lt : rN < m := (hIff jNext).mp hNextDeep
  have hr0_lt : r0 < k := Nat.mod_lt _ (by omega)
  have hStepN : rN = (r0 + 1) % k := by
    dsimp [rN, r0, jNext]
    rw [finRotate_val]
    have h1 := j0.isLt; have h2 := iStart.isLt
    by_cases hc : j0.val + 1 < k
    · rw [Nat.mod_eq_of_lt hc, Nat.mod_add_mod, show j0.val + 1 + k - iStart.val = j0.val + k - iStart.val + 1 by omega]
    · have hjk : j0.val + 1 = k := by omega
      rw [hjk, Nat.mod_self, zero_add, Nat.mod_add_mod,
        show j0.val + k - iStart.val + 1 = (k - iStart.val) + k by omega, Nat.add_mod_right]
  have hStepP : r0 = (rP + 1) % k := by
    have hj0_eq : j0 = finRotate k jPrev := ((finRotate k).apply_symm_apply j0).symm
    dsimp [r0, rP]; conv_lhs => rw [hj0_eq, finRotate_val]
    have h1 := jPrev.isLt; have h2 := iStart.isLt
    by_cases hc : jPrev.val + 1 < k
    · rw [Nat.mod_eq_of_lt hc, Nat.mod_add_mod, show jPrev.val + 1 + k - iStart.val = jPrev.val + k - iStart.val + 1 by omega]
    · have hjk : jPrev.val + 1 = k := by omega
      rw [hjk, Nat.mod_self, zero_add, Nat.mod_add_mod,
        show jPrev.val + k - iStart.val + 1 = (k - iStart.val) + k by omega, Nat.add_mod_right]
  -- From `rP < m ≤ r0 = (rP + 1) % k` and `rP + 1 < k`, we get `r0 = m`, `rP = m - 1`.
  -- Then `rN = (m + 1) % k < m` forces `m + 1 = k`, i.e., `m = k - 1`, `r0 = k - 1`, `rN = 0` —
  -- wait: then `s1` has `k - 1` deep neighbors and ONLY `s2` non-deep, impossible since `s1 ∈ ShellSites D`
  -- has a boundary neighbor `o ∈ BoundarySites D` distinct from `s2` (`s2` is adjacent to `v1 ∈ DeepSites D`).
  have hrP_lt_k : rP + 1 < k := by omega
  rw [Nat.mod_eq_of_lt hrP_lt_k] at hStepP
  have hr0_eq_m : r0 = m := by omega
  have hm_eq_k1 : m = k - 1 := by
    rw [hr0_eq_m] at hStepN
    by_cases hc : m + 1 < k
    · rw [Nat.mod_eq_of_lt hc] at hStepN; omega
    · omega
  -- Then `s1` has NO boundary neighbor in `u` besides possibly `s2`, contradicting `s2 ∉ BoundarySites D`.
  obtain ⟨_, o, hoB, hadjO⟩ := (mem_ShellSites_iff D s1).mp hs1S
  have hoMem : o ∈ Finset.univ.image (fun i : Fin k => (u i).val) := by
    have himg : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center s1 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact mem_neighbors.mpr (u i).property
      · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; exact le_rfl
    rw [himg]; exact mem_neighbors.mpr hadjO
  obtain ⟨jO, _, hjO⟩ := Finset.mem_image.mp hoMem
  have hjO_nd : (u jO).val ∉ DeepSites D := fun hD =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) hoB (hjO ▸ hD)
  have hrO_ge : m ≤ (jO.val + k - iStart.val) % k := by
    by_contra hlt; exact hjO_nd ((hIff jO).mpr (Nat.lt_of_not_le hlt))
  have hrO_lt : (jO.val + k - iStart.val) % k < k := Nat.mod_lt _ (by omega)
  have hrO_eq : (jO.val + k - iStart.val) % k = r0 := by omega
  have hjO_eq_j0 : jO = j0 := by
    have hreach (x : Fin k) : (finRotate k)^[(x.val + k - iStart.val) % k] iStart = x := by
      apply Fin.ext; rw [finRotate_iterate_val]
      have h1 := iStart.isLt; have h2 := x.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iStart.val + (x.val + k - iStart.val) = x.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [← hreach jO, ← hreach j0, hrO_eq]
  have hs2B : s2 ∈ BoundarySites D := by rw [← hj0, ← hjO_eq_j0, hjO]; exact hoB
  have hs2I : s2 ∈ D.interiorSites := by
    have hne21 : s2 ≠ v1 := fun h => hs2ND (h ▸ hv1D)
    exact deep_neighbor_mem_interior D hv1D
      (adjacent_of_face D f1 hne21 h1.2 (by rw [hf1Val]; simp)).symm
  exact (mem_interiorSites_iff D s2).mp hs2I hs2B

/-- Canonical all-`d` deep-core boundary ring on `D` extracted unconditionally
from `DeepGraphConnected D`. -/
structure DeepCoreRing (D : RadialStrictVoronoiCover 30 radius) where
  R : ℕ
  hR4 : 4 ≤ R
  core : Fin R → Fin D.m
  core_inj : Function.Injective core
  core_surj : Finset.univ.image core = deepShellSites D
  deepLeft : Fin R → Fin D.m
  deepRight : Fin R → Fin D.m
  deepLeft_mem : ∀ j : Fin R, deepLeft j ∈ DeepSites D
  deepRight_mem : ∀ j : Fin R, deepRight j ∈ DeepSites D
  deep_chained : ∀ j : Fin R, deepRight j = deepLeft (finRotate R j)
  ddsChain : Fin R → List D.Face
  ddsVerts : Fin R → List (Fin D.m)
  ddsVerts_len : ∀ j : Fin R, (ddsVerts j).length = (ddsChain j).length + 1
  ddsVerts_mem : ∀ j : Fin R, ∀ v ∈ ddsVerts j, v ∈ DeepSites D
  ddsVerts_head : ∀ j : Fin R, (ddsVerts j).head? = some (deepLeft j)
  ddsVerts_last : ∀ j : Fin R, (ddsVerts j).getLast? = some (deepRight j)
  ddsChain_face_verts : ∀ (j : Fin R) (r : Nat) (hr : r < (ddsChain j).length),
    ((ddsChain j)[r]'hr).val =
      {core j,
       (ddsVerts j)[r]'(by rw [ddsVerts_len j]; omega),
       (ddsVerts j)[r + 1]'(by rw [ddsVerts_len j]; omega)}
  ddsChain_len_eq : ∀ j : Fin R, (ddsChain j).length + 1 = deepDegree D (core j)
  dds_perm : ((List.finRange R).flatMap ddsChain).Perm (ddsFaces D).toList
  dssFace : Fin R → D.Face
  dssFace_verts : ∀ j : Fin R, (dssFace j).val = {deepRight j, core j, core (finRotate R j)}
  dssFace_dir : ∀ j : Fin R,
    (core j, core (finRotate R j)) ∈ directedEdges (positiveTriangle (dssFace j))
  dss_perm : ((List.finRange R).map dssFace).Perm (dssFaces D).toList

theorem DeepCoreRing.core_mem_deepShell {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) : CR.core j ∈ deepShellSites D := by
  rw [← CR.core_surj]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem DeepCoreRing.core_mem_shell {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) : CR.core j ∈ ShellSites D :=
  (Finset.mem_filter.mp (CR.core_mem_deepShell j)).1

theorem DeepCoreRing.core_adj_next {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    VoronoiAdjacent D.center (CR.core j) (CR.core (finRotate CR.R j)) := by
  have hne : CR.core j ≠ CR.core (finRotate CR.R j) :=
    CR.core_inj.ne (finRotate_ne_self_of_two_le (by have := CR.hR4; omega) j).symm
  exact adjacent_of_face D (CR.dssFace j) hne
    (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)

theorem DeepCoreRing.core_adj_deepRight {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    VoronoiAdjacent D.center (CR.core j) (CR.deepRight j) := by
  have hne : CR.core j ≠ CR.deepRight j := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) (h ▸ CR.deepRight_mem j)
  exact adjacent_of_face D (CR.dssFace j) hne
    (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)

theorem DeepCoreRing.core_next_adj_deepRight {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    VoronoiAdjacent D.center (CR.core (finRotate CR.R j)) (CR.deepRight j) := by
  have hne : CR.core (finRotate CR.R j) ≠ CR.deepRight j := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) (h ▸ CR.deepRight_mem j)
  exact adjacent_of_face D (CR.dssFace j) hne
    (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)

/-- Oriented boundary edges of `deepFaces D`. -/
def deepRingEdges (D : RadialStrictVoronoiCover 30 radius) :
    Finset (Fin D.m × Fin D.m) :=
  boundaryEdges (deepFaces D) (fun f => directedEdges (positiveTriangle f))

theorem deepRingEdges_mem_iff (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) (a b : Fin D.m) :
    (a, b) ∈ deepRingEdges D ↔
      ∃ f ∈ dssFaces D, a ∉ DeepSites D ∧ b ∉ DeepSites D ∧
        (a, b) ∈ directedEdges (positiveTriangle f) := by
  constructor
  · intro he
    obtain ⟨hIn, hNoRev⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfDeep, hfe⟩ := Finset.mem_biUnion.mp hIn
    obtain ⟨_, _, haf, hbf, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
    have haND : a ∉ DeepSites D := by
      intro haD
      obtain ⟨g, hgf, hag, hbg⟩ := interior_edge_second_face_of_mem D
        (DeepSites_subset_interior D haD) f haf hbf hab
      have hgDeep : g ∈ deepFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj =>
        Finset.disjoint_left.mp hdisj hag haD⟩
      have hba : (b, a) ∈ directedEdges (positiveTriangle g) := by
        rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
          (positiveTriangle_valid D.normalizedCover g) a b).mpr
          ⟨hab, by rw [positiveTriangle_vertices]; exact hag,
            by rw [positiveTriangle_vertices]; exact hbg⟩ with h | h
        · exact (hgf (directed_edge_unique D.normalizedCover g f (a, b) h hfe)).elim
        · exact h
      exact hNoRev (Finset.mem_biUnion.mpr ⟨g, hgDeep, hba⟩)
    have hbND : b ∉ DeepSites D := by
      intro hbD
      obtain ⟨g, hgf, hbg, hag⟩ := interior_edge_second_face_of_mem D
        (DeepSites_subset_interior D hbD) f hbf haf hab.symm
      have hgDeep : g ∈ deepFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj =>
        Finset.disjoint_left.mp hdisj hbg hbD⟩
      have hba : (b, a) ∈ directedEdges (positiveTriangle g) := by
        rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
          (positiveTriangle_valid D.normalizedCover g) a b).mpr
          ⟨hab, by rw [positiveTriangle_vertices]; exact hag,
            by rw [positiveTriangle_vertices]; exact hbg⟩ with h | h
        · exact (hgf (directed_edge_unique D.normalizedCover g f (a, b) h hfe)).elim
        · exact h
      exact hNoRev (Finset.mem_biUnion.mpr ⟨g, hgDeep, hba⟩)
    have hNotDisj := (Finset.mem_filter.mp hfDeep).2
    rw [Finset.not_disjoint_iff] at hNotDisj
    obtain ⟨v, hvf, hvD⟩ := hNotDisj
    have hva : a ≠ v := fun h => haND (h ▸ hvD)
    have hvb : b ≠ v := fun h => hbND (h ▸ hvD)
    have hfVal : f.val = {a, b, v} :=
      face_vertices_of_three D.normalizedCover f hab hva hvb haf hbf hvf
    have hfDss : f ∈ dssFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      have hEq : f.val ∩ DeepSites D = {v} := by
        rw [hfVal]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxD⟩
          · exact (haND hxD).elim
          · exact (hbND hxD).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hvD⟩
      rw [hEq, Finset.card_singleton]
    exact ⟨f, hfDss, haND, hbND, hfe⟩
  · rintro ⟨f, hfDss, haND, hbND, hfe⟩
    have hfDeep : f ∈ deepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun hdisj => ?_⟩
      have hc := (Finset.mem_filter.mp hfDss).2
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hc; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfDeep, hfe⟩, ?_⟩
    intro hRev
    obtain ⟨g, hgDeep, hge⟩ := Finset.mem_biUnion.mp hRev
    have hfg : f ≠ g := fun h => positive_no_reverse D.normalizedCover f hfe (h ▸ hge)
    obtain ⟨_, _, hbg, hag, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hge
    obtain ⟨_, _, haf, hbf, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
    have hNotDisj := (Finset.mem_filter.mp hgDeep).2
    rw [Finset.not_disjoint_iff] at hNotDisj
    obtain ⟨v, hvg, hvD⟩ := hNotDisj
    have hgVal : g.val = {a, b, v} :=
      face_vertices_of_three D.normalizedCover g hab (fun h => haND (h ▸ hvD))
        (fun h => hbND (h ▸ hvD)) hag hbg hvg
    have hgDss : g ∈ dssFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      have hEq : g.val ∩ DeepSites D = {v} := by
        rw [hgVal]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxD⟩
          · exact (haND hxD).elim
          · exact (hbND hxD).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hvD⟩
      rw [hEq, Finset.card_singleton]
    exact no_shared_dss_ss_edge D hConn hfDss hgDss hfg hab haND hbND ⟨haf, hbf⟩ ⟨hag, hbg⟩

theorem deepRingEdges_verts_deepShell (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) {a b : Fin D.m} (he : (a, b) ∈ deepRingEdges D) :
    a ∈ deepShellSites D ∧ b ∈ deepShellSites D := by
  obtain ⟨f, hfDss, haND, hbND, hfe⟩ := (deepRingEdges_mem_iff D hConn a b).mp he
  obtain ⟨_, _, haf, hbf, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hfDss).2
  have hvM : v ∈ f.val ∩ DeepSites D := by rw [hv]; simp
  have hvF := (Finset.mem_inter.mp hvM).1
  have hvD := (Finset.mem_inter.mp hvM).2
  have hadjA := adjacent_of_face D f (fun h => haND (by rw [h]; exact hvD)) haf hvF
  have hadjB := adjacent_of_face D f (fun h => hbND (by rw [h]; exact hvD)) hbf hvF
  have haU : a ∈ ShellSites D ∪ DeepSites D := by
    rw [shell_union_deep_eq_interior D]; exact deep_neighbor_mem_interior D hvD hadjA.symm
  have hbU : b ∈ ShellSites D ∪ DeepSites D := by
    rw [shell_union_deep_eq_interior D]; exact deep_neighbor_mem_interior D hvD hadjB.symm
  have haS : a ∈ ShellSites D := (Finset.mem_union.mp haU).resolve_right haND
  have hbS : b ∈ ShellSites D := (Finset.mem_union.mp hbU).resolve_right hbND
  exact ⟨Finset.mem_filter.mpr ⟨haS, v, hvD, hadjA⟩, Finset.mem_filter.mpr ⟨hbS, v, hvD, hadjB⟩⟩

/-- Local deep-star data around one `s ∈ deepShellSites D`. -/
structure DeepRingStarData (D : RadialStrictVoronoiCover 30 radius) (s : Fin D.m) where
  sNext : Fin D.m
  sPrev : Fin D.m
  vR : Fin D.m
  vL : Fin D.m
  fOut : D.Face
  fIn : D.Face
  ddsF : List D.Face
  ddsV : List (Fin D.m)
  hLen : ddsV.length = ddsF.length + 1
  vR_mem : vR ∈ DeepSites D
  vL_mem : vL ∈ DeepSites D
  out_eq : outgoing (deepRingEdges D) s = {(s, sNext)}
  in_eq : incoming (deepRingEdges D) s = {(sPrev, s)}
  fOut_dss : fOut ∈ dssFaces D
  fOut_val : fOut.val = {vR, s, sNext}
  fOut_dir : (s, sNext) ∈ directedEdges (positiveTriangle fOut)
  fIn_dss : fIn ∈ dssFaces D
  fIn_val : fIn.val = {vL, sPrev, s}
  fIn_dir : (sPrev, s) ∈ directedEdges (positiveTriangle fIn)
  ddsLen_eq : ddsF.length + 1 = deepDegree D s
  ddsV_mem : ∀ v ∈ ddsV, v ∈ DeepSites D
  ddsV_head : ddsV.head? = some vL
  ddsV_last : ddsV.getLast? = some vR
  ddsF_verts : ∀ r (hr : r < ddsF.length), (ddsF[r]'hr).val =
    {s, ddsV[r]'(by rw [hLen]; omega), ddsV[r + 1]'(by rw [hLen]; omega)}
  ddsF_nodup : ddsF.Nodup
  ddsF_iff : ∀ f : D.Face, f ∈ ddsF ↔ f ∈ incidentFaces D s ∩ ddsFaces D

theorem deepRingEdges_star_data_nonempty (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) (s : Fin D.m) (hs : s ∈ deepShellSites D) :
    Nonempty (DeepRingStarData D s) := by
  have hsS : s ∈ ShellSites D := (Finset.mem_filter.mp hs).1
  have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D hsS
  have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI
  let k := siteDegree D s
  have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hsNb rfl
  obtain ⟨iStart, m, hm1, hmk, hmDeg, hIff⟩ :=
    deep_neighbors_contiguous_around_deepShell D hConn hs u F hcyc
  have hstep_dir (i : Fin k) :
      directedEdges (positiveTriangle (F i).val) =
        {(s, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, s)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hsNb (u i), (hcyc i).1]
  have hF_verts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hsNb (u i)).complete_faces, (hcyc i).1]
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij]
    exact F.injective hF
  let sh (t : ℕ) : Fin k := (finRotate k)^[t] iStart
  have hsh_dist (t : ℕ) (ht : t < k) : ((sh t).val + k - iStart.val) % k = t :=
    cyclic_dist_rotate iStart t ht
  have hsh_deep (t : ℕ) (ht : t < k) : (u (sh t)).val ∈ DeepSites D ↔ t < m := by
    rw [hIff (sh t), hsh_dist t ht]
  have hsh_succ (t : ℕ) : finRotate k (sh t) = sh (t + 1) :=
    (Function.iterate_succ_apply' (finRotate k) t iStart).symm
  have hsh_k : sh k = iStart := finRotate_iterate_self iStart
  have hsh_inj (a b : ℕ) (ha : a < k) (hb : b < k) (h : sh a = sh b) : a = b := by
    have := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) h
    rwa [hsh_dist a ha, hsh_dist b hb] at this
  have hsND : s ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsS
  let iPrev : Fin k := sh (k - 1)
  let iEnd : Fin k := sh (m - 1)
  let iNext : Fin k := sh m
  have hPrev_rot : finRotate k iPrev = iStart := by
    dsimp [iPrev]; rw [hsh_succ, show k - 1 + 1 = k by omega]; exact hsh_k
  have hEnd_rot : finRotate k iEnd = iNext := by
    dsimp [iEnd, iNext]; rw [hsh_succ, show m - 1 + 1 = m by omega]
  have hPrev_nd : (u iPrev).val ∉ DeepSites D := by
    rw [hsh_deep (k - 1) (by omega)]; omega
  have hNext_nd : (u iNext).val ∉ DeepSites D := by
    rw [hsh_deep m hmk]; omega
  have hStart_d : (u iStart).val ∈ DeepSites D := by
    have := (hsh_deep 0 (by omega)).mpr hm1; simpa [sh] using this
  have hEnd_d : (u iEnd).val ∈ DeepSites D := (hsh_deep (m - 1) (by omega)).mpr (by omega)
  let sNext := (u iPrev).val
  let sPrev := (u iNext).val
  let vR := (u iStart).val
  let vL := (u iEnd).val
  let fOut := (F iPrev).val
  let fIn := (F iEnd).val
  have hfOut_val : fOut.val = {vR, s, sNext} := by
    dsimp [fOut, vR, sNext]; rw [hF_verts iPrev, hPrev_rot]; ext x; simp; tauto
  have hfIn_val : fIn.val = {vL, sPrev, s} := by
    dsimp [fIn, vL, sPrev]; rw [hF_verts iEnd, hEnd_rot]; ext x; simp; tauto
  have hfOut_dir : (s, sNext) ∈ directedEdges (positiveTriangle fOut) := by
    dsimp [fOut, sNext]; rw [hstep_dir iPrev]; simp
  have hfIn_dir : (sPrev, s) ∈ directedEdges (positiveTriangle fIn) := by
    dsimp [fIn, sPrev]; rw [hstep_dir iEnd, hEnd_rot]; simp
  have hfOut_dss : fOut ∈ dssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : fOut.val ∩ DeepSites D = {vR} := by
      rw [hfOut_val]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · rfl
        · exact (hsND hxD).elim
        · exact (hPrev_nd hxD).elim
      · rintro rfl; exact ⟨Or.inl rfl, hStart_d⟩
    rw [hEq, Finset.card_singleton]
  have hfIn_dss : fIn ∈ dssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : fIn.val ∩ DeepSites D = {vL} := by
      rw [hfIn_val]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · rfl
        · exact (hNext_nd hxD).elim
        · exact (hsND hxD).elim
      · rintro rfl; exact ⟨Or.inl rfl, hEnd_d⟩
    rw [hEq, Finset.card_singleton]
  have hout_eq : outgoing (deepRingEdges D) s = {(s, sNext)} := by
    ext ⟨a, b⟩
    simp only [outgoing, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨he, ha⟩
      subst a
      obtain ⟨f, hfDss, _, hbND, hfe⟩ := (deepRingEdges_mem_iff D hConn s b).mp he
      obtain ⟨_, _, hsf, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
      let i := F.symm ⟨f, hsf⟩
      have hiEq : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hsf⟩)
      rw [← hiEq, hstep_dir i] at hfe
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfe
      have hbu : b = (u i).val := by
        rcases hfe with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · exact ((u i).property.1 h1).elim
        · exact ((u (finRotate k i)).property.1 h1).elim
      have hrotD : (u (finRotate k i)).val ∈ DeepSites D := by
        have h1 := (Finset.mem_filter.mp hfDss).2
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hvM : v ∈ f.val ∩ DeepSites D := by rw [hv]; simp
        have hvF := (Finset.mem_inter.mp hvM).1
        have hvD := (Finset.mem_inter.mp hvM).2
        rw [← hiEq, hF_verts i] at hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | h2 | h3
        · exact (hsND hvD).elim
        · exact (hbND (hbu.symm ▸ h2 ▸ hvD)).elim
        · exact h3 ▸ hvD
      let r := (i.val + k - iStart.val) % k
      have hrk : r < k := Nat.mod_lt _ (by omega)
      have hri : sh r = i := by
        apply Fin.ext; dsimp [sh, r]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (i.val + k - iStart.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hr_ge : m ≤ r := by
        by_contra hlt
        have hD : (u (sh r)).val ∈ DeepSites D := (hsh_deep r hrk).mpr (Nat.lt_of_not_le hlt)
        rw [hri, ← hbu] at hD; exact hbND hD
      have hr_succ : r + 1 = k := by
        by_contra hne
        have hD' : (u (sh (r + 1))).val ∈ DeepSites D := by
          rw [← hsh_succ r, hri]; exact hrotD
        have := (hsh_deep (r + 1) (by omega)).mp hD'
        omega
      have hiPrev : i = iPrev := by rw [← hri, show r = k - 1 by omega]
      exact ⟨rfl, hbu.trans (by rw [hiPrev])⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      exact ⟨(deepRingEdges_mem_iff D hConn s sNext).mpr ⟨fOut, hfOut_dss, hsND, hPrev_nd, hfOut_dir⟩, rfl⟩
  have hin_eq : incoming (deepRingEdges D) s = {(sPrev, s)} := by
    ext ⟨a, b⟩
    simp only [incoming, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨he, hb⟩
      subst b
      obtain ⟨f, hfDss, haND, _, hfe⟩ := (deepRingEdges_mem_iff D hConn a s).mp he
      obtain ⟨_, _, _, hsf, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
      let i := F.symm ⟨f, hsf⟩
      have hiEq : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hsf⟩)
      rw [← hiEq, hstep_dir i] at hfe
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfe
      have hau : a = (u (finRotate k i)).val := by
        rcases hfe with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ((u i).property.1 h2).elim
        · exact ((u (finRotate k i)).property.1 h2).elim
        · exact h1
      have huiD : (u i).val ∈ DeepSites D := by
        have h1 := (Finset.mem_filter.mp hfDss).2
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hvM : v ∈ f.val ∩ DeepSites D := by rw [hv]; simp
        have hvF := (Finset.mem_inter.mp hvM).1
        have hvD := (Finset.mem_inter.mp hvM).2
        rw [← hiEq, hF_verts i] at hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | h2 | h3
        · exact (hsND hvD).elim
        · exact h2 ▸ hvD
        · exact (haND (hau.symm ▸ h3 ▸ hvD)).elim
      let r := (i.val + k - iStart.val) % k
      have hrk : r < k := Nat.mod_lt _ (by omega)
      have hri : sh r = i := by
        apply Fin.ext; dsimp [sh, r]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (i.val + k - iStart.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hr_lt : r < m := (hsh_deep r hrk).mp (by rw [hri]; exact huiD)
      have hr_eq : r = m - 1 := by
        by_contra hne
        have hD' : (u (finRotate k i)).val ∈ DeepSites D := by
          rw [← hri, hsh_succ r]; exact (hsh_deep (r + 1) (by omega)).mpr (by omega)
        rw [← hau] at hD'; exact haND hD'
      have hiEnd : i = iEnd := by rw [← hri, hr_eq]
      exact ⟨hau.trans (by rw [hiEnd, hEnd_rot]), rfl⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      exact ⟨(deepRingEdges_mem_iff D hConn sPrev s).mpr ⟨fIn, hfIn_dss, hNext_nd, hsND, hfIn_dir⟩, rfl⟩
  let ddsF : List D.Face := (List.range (m - 1)).map fun r => (F (sh (m - 2 - r))).val
  let ddsV : List (Fin D.m) := (List.range m).map fun r => (u (sh (m - 1 - r))).val
  have hlenF : ddsF.length = m - 1 := by simp [ddsF]
  have hlenV : ddsV.length = m := by simp [ddsV]
  refine ⟨
    { sNext := sNext, sPrev := sPrev, vR := vR, vL := vL, fOut := fOut, fIn := fIn
      ddsF := ddsF, ddsV := ddsV, hLen := by rw [hlenV, hlenF]; omega
      vR_mem := hStart_d, vL_mem := hEnd_d
      out_eq := hout_eq, in_eq := hin_eq
      fOut_dss := hfOut_dss, fOut_val := hfOut_val, fOut_dir := hfOut_dir
      fIn_dss := hfIn_dss, fIn_val := hfIn_val, fIn_dir := hfIn_dir
      ddsLen_eq := by rw [hlenF]; omega
      ddsV_mem := ?_, ddsV_head := ?_, ddsV_last := ?_,
      ddsF_verts := ?_, ddsF_nodup := ?_, ddsF_iff := ?_ }⟩
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    have hrm := List.mem_range.mp hr
    exact (hsh_deep (m - 1 - r) (by omega)).mpr (by omega)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlenV]; omega)]
    simp [ddsV, vL, iEnd]
  · rw [List.getLast?_eq_getElem?, hlenV, List.getElem?_eq_getElem (by omega)]
    simp [ddsV, vR, sh]
  · intro r hr
    have hrm : r < m - 1 := by rw [hlenF] at hr; exact hr
    simp only [ddsF, ddsV, List.getElem_map, List.getElem_range]
    rw [hF_verts (sh (m - 2 - r)), hsh_succ]
    have h1 : m - 2 - r + 1 = m - 1 - r := by omega
    have h2 : m - 1 - (r + 1) = m - 2 - r := by omega
    rw [h1, h2]; ext x; simp; tauto
  · refine List.nodup_map_iff_inj_on List.nodup_range |>.mpr fun a ha b hb hEq => ?_
    have ha' := List.mem_range.mp ha; have hb' := List.mem_range.mp hb
    have hF' := F.injective (Subtype.ext hEq)
    have := hsh_inj (m - 2 - a) (m - 2 - b) (by omega) (by omega) hF'
    omega
  · intro f
    constructor
    · intro hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
      have hrm := List.mem_range.mp hr
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F _).property⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv1 : (u (sh (m - 2 - r))).val ∈ DeepSites D :=
        (hsh_deep (m - 2 - r) (by omega)).mpr (by omega)
      have hv2 : (u (sh (m - 2 - r + 1))).val ∈ DeepSites D :=
        (hsh_deep (m - 2 - r + 1) (by omega)).mpr (by omega)
      have hne12 : (u (sh (m - 2 - r))).val ≠ (u (sh (m - 2 - r + 1))).val := by
        intro h
        have := hsh_inj (m - 2 - r) (m - 2 - r + 1) (by omega) (by omega) (hu_inj h)
        omega
      have hEq : (F (sh (m - 2 - r))).val.val ∩ DeepSites D =
          {(u (sh (m - 2 - r))).val, (u (sh (m - 2 - r + 1))).val} := by
        rw [hF_verts, hsh_succ]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxD⟩
          · exact (hsND hxD).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hv1⟩
          · exact ⟨Or.inr (Or.inr rfl), hv2⟩
      rw [hEq, Finset.card_pair hne12]
    · intro hf
      obtain ⟨hfInc, hfDds⟩ := Finset.mem_inter.mp hf
      have hsf : s ∈ f.val := (Finset.mem_filter.mp hfInc).2
      let i := F.symm ⟨f, hsf⟩
      have hiEq : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hsf⟩)
      let t := (i.val + k - iStart.val) % k
      have htk : t < k := Nat.mod_lt _ (by omega)
      have hti : sh t = i := by
        apply Fin.ext; dsimp [sh, t]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (i.val + k - iStart.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hcard2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hfDds).2
      have hBothD : (u i).val ∈ DeepSites D ∧ (u (finRotate k i)).val ∈ DeepSites D := by
        have hsub : f.val ∩ DeepSites D ⊆ {(u i).val, (u (finRotate k i)).val} := by
          intro x hx
          have hxf := (Finset.mem_inter.mp hx).1
          have hxD := (Finset.mem_inter.mp hx).2
          rw [← hiEq, hF_verts i] at hxf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
          exact hxf.resolve_left fun h => hsND (h ▸ hxD)
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact Finset.card_le_two)
        have h1 : (u i).val ∈ f.val ∩ DeepSites D := by rw [hEq]; simp
        have h2 : (u (finRotate k i)).val ∈ f.val ∩ DeepSites D := by rw [hEq]; simp
        exact ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have htLt : t < m := (hsh_deep t htk).mp (by rw [hti]; exact hBothD.1)
      have ht1Lt : t + 1 < m := by
        have hD2 : (u (sh (t + 1))).val ∈ DeepSites D := by
          rw [← hsh_succ t, hti]; exact hBothD.2
        exact (hsh_deep (t + 1) (by omega)).mp hD2
      refine List.mem_map.mpr ⟨m - 2 - t, List.mem_range.mpr (by omega), ?_⟩
      rw [show m - 2 - (m - 2 - t) = t by omega, hti, hiEq]

def deepRingEdges_star_data (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) (s : Fin D.m) (hs : s ∈ deepShellSites D) :
    DeepRingStarData D s :=
  Classical.choice (deepRingEdges_star_data_nonempty D hConn s hs)

theorem deepRingEdges_balanced_nonempty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) :
    Balanced (deepRingEdges D) ∧ (deepRingEdges D).Nonempty := by
  constructor
  · intro v
    by_cases hv : v ∈ deepShellSites D
    · let st := deepRingEdges_star_data D hConn v hv
      rw [st.out_eq, st.in_eq, Finset.card_singleton, Finset.card_singleton]
    · have hout0 : outgoing (deepRingEdges D) v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨a, b⟩ h
        have h' := Finset.mem_filter.mp h
        exact hv (h'.2 ▸ (deepRingEdges_verts_deepShell D hConn h'.1).1)
      have hin0 : incoming (deepRingEdges D) v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨a, b⟩ h
        have h' := Finset.mem_filter.mp h
        exact hv (h'.2 ▸ (deepRingEdges_verts_deepShell D hConn h'.1).2)
      rw [hout0, hin0]
  · obtain ⟨v0, hv0D, _⟩ := exists_origin_deep_site D hT
    have hv0I := DeepSites_subset_interior D hv0D
    have hv0Nb : v0 ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v0).mp hv0I
    have hdeg4 : 4 ≤ siteDegree D v0 := interior_degree_ge_four D hv0I
    obtain ⟨u0, F0, _⟩ := exists_cycle (k := siteDegree D v0) D.normalizedCover hv0Nb rfl
    have hDeepNe : (deepFaces D).Nonempty := by
      refine ⟨(F0 ⟨0, by omega⟩).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj => ?_⟩⟩
      exact Finset.disjoint_left.mp hdisj (F0 ⟨0, by omega⟩).property hv0D
    obtain ⟨e, he, hfree⟩ := exists_free_directed_edge D.normalizedCover (deepFaces D) hDeepNe
    have hNoRev : (e.2, e.1) ∉ (deepFaces D).biUnion (fun f => directedEdges (positiveTriangle f)) := by
      intro hrev
      obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp he
      obtain ⟨g, hg, hge⟩ := Finset.mem_biUnion.mp hrev
      have hfg : f ≠ g := fun h => positive_no_reverse D.normalizedCover f hfe (h ▸ hge)
      have hsub : ({f, g} : Finset D.Face) ⊆
          (deepFaces D).filter (fun h => e ∈ directedEdges (positiveTriangle h) ∨
            e.swap ∈ directedEdges (positiveTriangle h)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hf, Or.inl hfe⟩
        · exact Finset.mem_filter.mpr ⟨hg, Or.inr hge⟩
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hfg, hfree] at hcard2
      omega
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hNoRev⟩⟩

theorem deepRingEdges_cycle_covers_all (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) (C : SimpleCycle (deepRingEdges D)) :
    Finset.univ.image C.vertex = deepShellSites D ∧ 4 ≤ C.length := by
  have hC_ge3 : 3 ≤ C.length := C.length_ge_three
    (fun x hx => by
      obtain ⟨f, _, _, _, hfe⟩ := (deepRingEdges_mem_iff D hConn x x).mp hx
      obtain ⟨_, _, _, _, hxx, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
      exact hxx rfl)
    (fun x y hxy hyx => (Finset.mem_filter.mp hxy).2 (Finset.mem_filter.mp hyx).1)
  let vs : List (Fin D.m) := (List.finRange C.length).map C.vertex
  have hvs_len : 3 ≤ vs.length := by simp [vs]; exact hC_ge3
  have hvs_nd : vs.Nodup := (List.nodup_finRange C.length).map C.vertex_injective
  have hvs_ds : ∀ x ∈ vs, x ∈ deepShellSites D := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact (deepRingEdges_verts_deepShell D hConn (C.edge_mem j)).1
  have hvs_adj : ∀ t (ht : t < vs.length),
      VoronoiAdjacent D.center (vs[t]'ht) (vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
    intro t ht
    have htC : t < C.length := by simpa [vs] using ht
    have h1 : vs[t]'ht = C.vertex ⟨t, htC⟩ := by simp [vs]
    have h2 : vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (finRotate C.length ⟨t, htC⟩) := by
      simp only [vs, List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext
      simpa [vs] using (finRotate_val ⟨t, htC⟩).symm
    rw [h1, h2]
    obtain ⟨f, _, _, _, hfe⟩ := (deepRingEdges_mem_iff D hConn _ _).mp (C.edge_mem ⟨t, htC⟩)
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfe
    exact adjacent_of_face D f hab ha hb
  obtain ⟨coeff, hfill, _, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
  let edgeSet : Finset (Finset (Fin D.m)) :=
    (Finset.univ : Finset (Fin vs.length)).image fun t =>
      {vs[t.val]'t.isLt, vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
  let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
  have hintCycle : ∀ e : Edge D.center, cyc e ≠ 0 → e.val ⊆ D.interiorSites := fun e hne x hx =>
    ShellSites_subset_interior D (Finset.mem_filter.mp (hvs_ds x (List.mem_toFinset.mp (hcycSub e hne hx)))).1
  obtain ⟨hBnd0, hIntConst, hSh0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
  have hDeepConst : ∀ f1 ∈ deepFaces D, ∀ f2 ∈ deepFaces D, coeff f1 = coeff f2 := by
    have hDeepUntouched (v : Fin D.m) (hv : v ∈ DeepSites D) :
        ∀ e : Edge D.center, v ∈ e.val → cyc e = 0 := by
      intro e hve; by_contra hne
      have hvVs := List.mem_toFinset.mp (hcycSub e hne hve)
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp (hvs_ds v hvVs)).1 hv
    have hSameDeep (v1 v2 : Fin D.m) (hv1 : v1 ∈ DeepSites D) (hv2 : v2 ∈ DeepSites D) :
        ∀ f1 f2 : D.Face, v1 ∈ f1.val → v2 ∈ f2.val → coeff f1 = coeff f2 := by
      have hreach := hConn v1 hv1 v2 hv2
      induction hreach with
      | refl => intro f1 f2 h1 h2; exact hIntConst v1 (DeepSites_subset_interior D hv1) (hDeepUntouched v1 hv1) f1 f2 h1 h2
      | @tail b c _ hstep ih =>
        intro f1 f2 h1 h2
        have hbNb : b ∉ unitBoundaryCells D.center :=
          (mem_interiorSites_iff D b).mp (DeepSites_subset_interior D hstep.1)
        let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hbNb ⟨c, hstep.2.2⟩
        have hbf : b ∈ st.face.val.val := st.face.property
        have hcf : c ∈ st.face.val.val := by rw [st.complete_faces]; simp
        exact (ih hstep.1 f1 st.face.val h1 hbf).trans
          (hIntConst c (DeepSites_subset_interior D hstep.2.1) (hDeepUntouched c hstep.2.1) st.face.val f2 hcf h2)
    intro f1 hf1 f2 hf2
    obtain ⟨v1, hv1f, hv1D⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf1).2
    obtain ⟨v2, hv2f, hv2D⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf2).2
    exact hSameDeep v1 v2 hv1D hv2D f1 f2 hv1f hv2f
  have hDeepOne : ∀ f ∈ deepFaces D, coeff f = 1 := by
    let j0 : Fin C.length := ⟨0, by omega⟩
    let s0 := C.vertex j0
    have hs0DS : s0 ∈ deepShellSites D := (deepRingEdges_verts_deepShell D hConn (C.edge_mem j0)).1
    have hs0S : s0 ∈ ShellSites D := (Finset.mem_filter.mp hs0DS).1
    have hs0I : s0 ∈ D.interiorSites := ShellSites_subset_interior D hs0S
    have hs0Nb : s0 ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s0).mp hs0I
    let k0 := siteDegree D s0
    have hk04 : 4 ≤ k0 := interior_degree_ge_four D hs0I
    obtain ⟨u0, F0, hcyc0⟩ := exists_cycle (k := k0) D.normalizedCover hs0Nb rfl
    obtain ⟨iStart0, m0, hm01, hm0k, _, hIff0⟩ :=
      deep_neighbors_contiguous_around_deepShell D hConn hs0DS u0 F0 hcyc0
    have hF0_verts (i : Fin k0) : (F0 i).val.val = {s0, (u0 i).val, (u0 (finRotate k0 i)).val} := by
      rw [(hcyc0 i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hs0Nb (u0 i)).complete_faces, (hcyc0 i).1]
    have hstep0_dir (i : Fin k0) :
        directedEdges (positiveTriangle (F0 i).val) =
          {(s0, (u0 i).val), ((u0 i).val, (u0 (finRotate k0 i)).val), ((u0 (finRotate k0 i)).val, s0)} := by
      rw [(hcyc0 i).2, step_edges D.normalizedCover hs0Nb (u0 i), (hcyc0 i).1]
    have hu0_inj : Function.Injective (fun i : Fin k0 => (u0 i).val) := by
      intro i j hij
      have hF : F0 i = F0 j := by rw [(hcyc0 i).2, (hcyc0 j).2, Subtype.ext hij]
      exact F0.injective hF
    let st0 := deepRingEdges_star_data D hConn s0 hs0DS
    let sN := st0.sNext
    let sP := st0.sPrev
    have hout0 := st0.out_eq
    have hin0 := st0.in_eq
    have hsN_eq : C.vertex (finRotate C.length j0) = sN := by
      have hm : (s0, C.vertex (finRotate C.length j0)) ∈ outgoing (deepRingEdges D) s0 :=
        Finset.mem_filter.mpr ⟨C.edge_mem j0, rfl⟩
      rw [hout0, Finset.mem_singleton] at hm
      exact congrArg Prod.snd hm
    have hsP_eq : C.vertex ((finRotate C.length).symm j0) = sP := by
      have hmemE : (C.vertex ((finRotate C.length).symm j0), s0) ∈ deepRingEdges D := by
        have h := C.edge_mem ((finRotate C.length).symm j0)
        rwa [(finRotate C.length).apply_symm_apply j0] at h
      have hm : (C.vertex ((finRotate C.length).symm j0), s0) ∈ incoming (deepRingEdges D) s0 :=
        Finset.mem_filter.mpr ⟨hmemE, rfl⟩
      rw [hin0, Finset.mem_singleton] at hm
      exact congrArg Prod.fst hm
    let sh0 (t : ℕ) : Fin k0 := (finRotate k0)^[t] iStart0
    have hsh0_dist (t : ℕ) (ht : t < k0) : ((sh0 t).val + k0 - iStart0.val) % k0 = t :=
      cyclic_dist_rotate iStart0 t ht
    have hsh0_deep (t : ℕ) (ht : t < k0) : (u0 (sh0 t)).val ∈ DeepSites D ↔ t < m0 := by
      rw [hIff0 (sh0 t), hsh0_dist t ht]
    have hsh0_succ (t : ℕ) : finRotate k0 (sh0 t) = sh0 (t + 1) :=
      (Function.iterate_succ_apply' (finRotate k0) t iStart0).symm
    have hsN_u : (u0 (sh0 (k0 - 1))).val = sN := by
      have hrot : finRotate k0 (sh0 (k0 - 1)) = iStart0 := by
        rw [hsh0_succ, show k0 - 1 + 1 = k0 by omega]; exact finRotate_iterate_self iStart0
      have hD : (u0 iStart0).val ∈ DeepSites D := by
        have := (hsh0_deep 0 (by omega)).mpr hm01; simpa [sh0] using this
      have hND1 : s0 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hs0S
      have hND2 : (u0 (sh0 (k0 - 1))).val ∉ DeepSites D := by
        rw [hsh0_deep (k0 - 1) (by omega)]; omega
      have hfDss : (F0 (sh0 (k0 - 1))).val ∈ dssFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEq : (F0 (sh0 (k0 - 1))).val.val ∩ DeepSites D = {(u0 iStart0).val} := by
          rw [hF0_verts, hrot]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxD⟩
            · exact (hND1 hxD).elim
            · exact (hND2 hxD).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hD⟩
        rw [hEq, Finset.card_singleton]
      have hmem : (s0, (u0 (sh0 (k0 - 1))).val) ∈ outgoing (deepRingEdges D) s0 :=
        Finset.mem_filter.mpr ⟨(deepRingEdges_mem_iff D hConn _ _).mpr ⟨_, hfDss, hND1, hND2, by rw [hstep0_dir]; simp⟩, rfl⟩
      rw [hout0, Finset.mem_singleton] at hmem
      exact congrArg Prod.snd hmem
    have hsP_u : (u0 (sh0 m0)).val = sP := by
      have hrot : finRotate k0 (sh0 (m0 - 1)) = sh0 m0 := by
        rw [hsh0_succ, show m0 - 1 + 1 = m0 by omega]
      have hD : (u0 (sh0 (m0 - 1))).val ∈ DeepSites D := (hsh0_deep (m0 - 1) (by omega)).mpr (by omega)
      have hND1 : s0 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hs0S
      have hND2 : (u0 (sh0 m0)).val ∉ DeepSites D := by rw [hsh0_deep m0 hm0k]; omega
      have hfDss : (F0 (sh0 (m0 - 1))).val ∈ dssFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEq : (F0 (sh0 (m0 - 1))).val.val ∩ DeepSites D = {(u0 (sh0 (m0 - 1))).val} := by
          rw [hF0_verts, hrot]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxD⟩
            · exact (hND1 hxD).elim
            · rfl
            · exact (hND2 hxD).elim
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hD⟩
        rw [hEq, Finset.card_singleton]
      have hmem : ((u0 (sh0 m0)).val, s0) ∈ incoming (deepRingEdges D) s0 :=
        Finset.mem_filter.mpr ⟨(deepRingEdges_mem_iff D hConn _ _).mpr ⟨_, hfDss, hND2, hND1, by rw [hstep0_dir, hrot]; simp⟩, rfl⟩
      rw [hin0, Finset.mem_singleton] at hmem
      exact congrArg Prod.fst hmem
    have hrotSymVal : ((finRotate C.length).symm j0).val = C.length - 1 := by
      have h := finRotate_val ((finRotate C.length).symm j0)
      rw [(finRotate C.length).apply_symm_apply j0] at h
      have hlt := ((finRotate C.length).symm j0).isLt
      change 0 = (((finRotate C.length).symm j0).val + 1) % C.length at h
      by_cases hc : ((finRotate C.length).symm j0).val + 1 < C.length
      · rw [Nat.mod_eq_of_lt hc] at h; omega
      · omega
    have hvs0 : vs[0]'(by omega) = s0 := by simp [vs, s0, j0]
    have hvs1 : vs[1]'(by omega) = sN := by
      rw [← hsN_eq]; simp only [vs, List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext
      rw [finRotate_val]; exact (Nat.mod_eq_of_lt (by omega : 1 < C.length)).symm
    have hvsLast : vs[C.length - 1]'(by simp [vs]; omega) = sP := by
      rw [← hsP_eq]; simp only [vs, List.getElem_map, List.getElem_finRange]
      congr 1; exact Fin.ext hrotSymVal.symm
    have hs0_cyc_iff (t : ℕ) (htk : t < k0) :
        cyc (edgeOfAdjacent (u0 (sh0 t)).property) = 1 ↔ t = m0 ∨ t = k0 - 1 := by
      have hmem_iff : ({s0, (u0 (sh0 t)).val} : Finset (Fin D.m)) ∈ edgeSet ↔ t = m0 ∨ t = k0 - 1 := by
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hrEq⟩
          have hsIn : s0 ∈ ({vs[r.val]'r.isLt,
              vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
            rw [hrEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsIn
          rcases hsIn with h1 | h2
          · have hr0 : r.val = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := r) (a₂ := ⟨0, by omega⟩) (h1.symm.trans hvs0.symm))
            have h1mod : (r.val + 1) % vs.length = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
            have hvr : vs[r.val]'r.isLt = s0 := by rw [← hvs0]; congr 1
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = sN := by
              rw [← hvs1]; congr 1
            have hpair : ({s0, sN} : Finset (Fin D.m)) = {s0, (u0 (sh0 t)).val} := by
              rw [← hrEq, hvr, hvn]
            have hm : sN ∈ ({s0, (u0 (sh0 t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u0 (sh0 t)).val = (u0 (sh0 (k0 - 1))).val :=
              (hm.resolve_left (hsN_u ▸ (u0 (sh0 (k0 - 1))).property.1.symm)).symm.trans hsN_u.symm
            right
            have := congrArg (fun x : Fin k0 => (x.val + k0 - iStart0.val) % k0) (hu0_inj huEq)
            rwa [hsh0_dist t htk, hsh0_dist (k0 - 1) (by omega)] at this
          · have hrl : (r.val + 1) % vs.length = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := ⟨(r.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨0, by omega⟩) (h2.symm.trans hvs0.symm))
            have hrLast : r.val = C.length - 1 := by
              have hlt : r.val < C.length := by simpa [vs] using r.isLt
              by_cases hc : r.val + 1 < vs.length
              · rw [Nat.mod_eq_of_lt hc] at hrl; omega
              · simp [vs] at hc; omega
            have hvr : vs[r.val]'r.isLt = sP := by rw [← hvsLast]; congr 1
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s0 := by
              rw [← hvs0]; congr 1
            have hpair : ({sP, s0} : Finset (Fin D.m)) = {s0, (u0 (sh0 t)).val} := by
              rw [← hrEq, hvr, hvn]
            have hm : sP ∈ ({s0, (u0 (sh0 t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u0 (sh0 t)).val = (u0 (sh0 m0)).val :=
              (hm.resolve_left (hsP_u ▸ (u0 (sh0 m0)).property.1.symm)).symm.trans hsP_u.symm
            left
            have := congrArg (fun x : Fin k0 => (x.val + k0 - iStart0.val) % k0) (hu0_inj huEq)
            rwa [hsh0_dist t htk, hsh0_dist m0 hm0k] at this
        · rintro (rfl | rfl)
          · refine ⟨⟨C.length - 1, by simp [vs]; omega⟩, ?_⟩
            have h0 : (C.length - 1 + 1) % vs.length = 0 := by
              simp [vs, show C.length - 1 + 1 = C.length by omega]
            have hvn : vs[(C.length - 1 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s0 := by
              rw [← hvs0]; congr 1
            rw [hvsLast, hvn, hsP_u, Finset.pair_comm]
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hvn : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = sN := by
              rw [← hvs1]; congr 1
            rw [hvs0, hvn, hsN_u]
      dsimp only [cyc, edgeOfAdjacent]
      by_cases hm : ({s0, (u0 (sh0 t)).val} : Finset (Fin D.m)) ∈ edgeSet
      · simp [hm, hmem_iff.mp hm]
      · simp only [hm, ↓reduceIte, zero_ne_one, false_iff]
        intro hor; exact hm (hmem_iff.mpr hor)
    have hFdeep0 : (F0 (sh0 (m0 - 1))).val ∈ deepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj => ?_⟩
      exact Finset.disjoint_left.mp hdisj (by rw [hF0_verts]; simp)
        ((hsh0_deep (m0 - 1) (by omega)).mpr (by omega))
    obtain ⟨_, o, hoB, hadjO⟩ := (mem_ShellSites_iff D s0).mp hs0S
    have hu0_img : Finset.univ.image (fun i : Fin k0 => (u0 i).val) = neighbors D.center s0 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u0 i).property
      · rw [Finset.card_image_of_injective _ hu0_inj, Finset.card_univ, Fintype.card_fin]; exact le_rfl
    obtain ⟨jO, _, hjO⟩ := Finset.mem_image.mp (hu0_img.symm ▸ mem_neighbors.mpr hadjO)
    let rO := (jO.val + k0 - iStart0.val) % k0
    have hrOk : rO < k0 := Nat.mod_lt _ (by omega)
    have hshO : sh0 rO = jO := by
      apply Fin.ext; dsimp [sh0, rO]; rw [finRotate_iterate_val]
      have h1 := iStart0.isLt; have h2 := jO.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iStart0.val + (jO.val + k0 - iStart0.val) = jO.val + k0 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hrO_ge : m0 ≤ rO := by
      by_contra hlt
      exact Finset.disjoint_left.mp (disjoint_boundary_deep D) hoB
        (hjO ▸ hshO ▸ (hsh0_deep rO hrOk).mpr (Nat.lt_of_not_le hlt))
    have hrO_ne_m0 : rO ≠ m0 := by
      intro h; have : o = sP := hjO.symm.trans (by rw [← hshO, h, hsP_u])
      have hsP_S : sP ∈ ShellSites D := by
        rw [← hsP_eq]; exact (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem _)).1).1
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hoB (this ▸ hsP_S)
    have hrO_ne_k1 : rO ≠ k0 - 1 := by
      intro h; have : o = sN := hjO.symm.trans (by rw [← hshO, h, hsN_u])
      have hsN_S : sN ∈ ShellSites D := by
        rw [← hsN_eq]; exact (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem _)).1).1
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hoB (this ▸ hsN_S)
    have hArcVal : ∀ t, m0 ≤ t → t < k0 - 1 →
        coeff (F0 (sh0 t)).val = coeff (F0 (sh0 (m0 - 1))).val + 1 := by
      intro t
      induction t with
      | zero => intro h _; omega
      | succ r ih =>
        intro hr hlt
        have hneF : (F0 (sh0 r)).val ≠ (F0 (sh0 (r + 1))).val := by
          intro hEq
          exact finRotate_ne_self_of_two_le (by omega) (sh0 r)
            ((F0.injective (Subtype.ext hEq)).trans (hsh0_succ r).symm).symm
        have hadd := filling_pair_add D hfill hneF (e := edgeOfAdjacent (u0 (sh0 (r + 1))).property)
          (by change ({s0, (u0 (sh0 (r + 1))).val} : Finset (Fin D.m)) ⊆ (F0 (sh0 r)).val.val
              rw [hF0_verts, hsh0_succ]; simp [Finset.insert_subset_iff])
          (by change ({s0, (u0 (sh0 (r + 1))).val} : Finset (Fin D.m)) ⊆ (F0 (sh0 (r + 1))).val.val
              rw [hF0_verts]; simp [Finset.insert_subset_iff])
        change coeff (F0 (sh0 r)).val + coeff (F0 (sh0 (r + 1))).val =
          cyc (edgeOfAdjacent (u0 (sh0 (r + 1))).property) at hadd
        by_cases hrm : r + 1 = m0
        · have h1 : cyc (edgeOfAdjacent (u0 (sh0 (r + 1))).property) = 1 :=
            (hs0_cyc_iff (r + 1) (by omega)).mpr (Or.inl hrm)
          rw [h1] at hadd
          have hre : sh0 r = sh0 (m0 - 1) := by congr 1; omega
          rw [hre] at hadd
          have := congrArg (coeff (F0 (sh0 (m0 - 1))).val + ·) hadd
          have h2 : coeff (F0 (sh0 (m0 - 1))).val + coeff (F0 (sh0 (m0 - 1))).val = 0 :=
            CharTwo.add_self_eq_zero _
          rw [← add_assoc, h2, zero_add] at this
          exact this
        · have h0 : cyc (edgeOfAdjacent (u0 (sh0 (r + 1))).property) = 0 := by
            have hn1 : cyc (edgeOfAdjacent (u0 (sh0 (r + 1))).property) ≠ 1 := fun h => by
              rcases (hs0_cyc_iff (r + 1) (by omega)).mp h with h1 | h2 <;> omega
            dsimp only [cyc] at hn1 ⊢; split_ifs at hn1 ⊢ <;> first | rfl | contradiction
          rw [h0] at hadd
          have hEq : coeff (F0 (sh0 r)).val = coeff (F0 (sh0 (r + 1))).val := by
            have := congrArg (· + coeff (F0 (sh0 (r + 1))).val) hadd
            have h2 : coeff (F0 (sh0 (r + 1))).val + coeff (F0 (sh0 (r + 1))).val = 0 :=
              CharTwo.add_self_eq_zero _
            rw [add_assoc, h2, add_zero, zero_add] at this
            exact this
          rw [← hEq]; exact ih (by omega) (by omega)
    have hFO_zero : coeff (F0 (sh0 rO)).val = 0 :=
      hBnd0 _ o hoB (by rw [hF0_verts, hshO, hjO]; simp)
    have hFlipO := hArcVal rO hrO_ge (by omega)
    rw [hFO_zero] at hFlipO
    have hc0One : coeff (F0 (sh0 (m0 - 1))).val = 1 := by
      have := congrArg (· + 1) hFlipO
      have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
      rw [add_assoc, h2, add_zero, zero_add] at this
      exact this.symm
    intro f hf
    rw [hDeepConst f hf _ hFdeep0, hc0One]
  have hC_surj : Finset.univ.image C.vertex = deepShellSites D := by
    ext s
    constructor
    · intro hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      exact (deepRingEdges_verts_deepShell D hConn (C.edge_mem j)).1
    · intro hs
      by_contra hNotIn
      have hsNotVs : s ∉ vs := by
        intro hmem; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
        exact hNotIn (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      obtain ⟨v, hvD, hadj⟩ := (Finset.mem_filter.mp hs).2
      have hvNb : v ∉ unitBoundaryCells D.center :=
        (mem_interiorSites_iff D v).mp (DeepSites_subset_interior D hvD)
      let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hvNb ⟨s, hadj.symm⟩
      have hfDeep : st.face.val ∈ deepFaces D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj =>
          Finset.disjoint_left.mp hdisj st.face.property hvD⟩
      have hsf : s ∈ st.face.val.val := by rw [st.complete_faces]; simp
      have hc0 : coeff st.face.val = 0 :=
        hSh0 s (Finset.mem_filter.mp hs).1
          (fun e hse => by by_contra hne; exact hsNotVs (List.mem_toFinset.mp (hcycSub e hne hse)))
          st.face.val hsf
      have hc1 : coeff st.face.val = 1 := hDeepOne st.face.val hfDeep
      exact one_ne_zero (hc1.symm.trans hc0)
  have hC_ge4 : 4 ≤ C.length := by
    by_contra hlt
    have hC3 : C.length = 3 := by omega
    let v0 := C.vertex ⟨0, by omega⟩
    let v1 := C.vertex ⟨1, by omega⟩
    let v2 := C.vertex ⟨2, by omega⟩
    have hvslen3 : vs.length = 3 := by simp [vs, hC3]
    have hvs0' : vs[0]'(by omega) = v0 := by simp [vs, v0]
    have hvs1' : vs[1]'(by omega) = v1 := by simp [vs, v1]
    have hvs2' : vs[2]'(by omega) = v2 := by simp [vs, v2]
    have h01 : VoronoiAdjacent D.center v0 v1 := by
      have h := hvs_adj 0 (by omega)
      have hm : (0 + 1) % vs.length = 1 := by rw [hvslen3]
      have hvn : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v1 := by rw [← hvs1']; congr 1
      rwa [hvs0', hvn] at h
    have h12 : VoronoiAdjacent D.center v1 v2 := by
      have h := hvs_adj 1 (by omega)
      have hm : (1 + 1) % vs.length = 2 := by rw [hvslen3]
      have hvn : vs[(1 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v2 := by rw [← hvs2']; congr 1
      rwa [hvs1', hvn] at h
    have h20 : VoronoiAdjacent D.center v2 v0 := by
      have h := hvs_adj 2 (by omega)
      have hm : (2 + 1) % vs.length = 0 := by rw [hvslen3]
      have hvn : vs[(2 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v0 := by rw [← hvs0']; congr 1
      rwa [hvs2', hvn] at h
    obtain ⟨fTri, hfTriVal⟩ := three_cycle_is_face D h01 h12 h20
    have hTriEq : faceBoundary fTri = cyc := by
      funext e
      have hiff : touch fTri e ↔ e.val ∈ edgeSet := by
        rw [touch, hfTriVal]
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        have he0 : ({vs[0]'(by omega), vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset _) = {v0, v1} := by
          have hm : (0 + 1) % vs.length = 1 := by rw [hvslen3]
          have hvn : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v1 := by rw [← hvs1']; congr 1
          rw [hvs0', hvn]
        have he1 : ({vs[1]'(by omega), vs[(1 + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset _) = {v1, v2} := by
          have hm : (1 + 1) % vs.length = 2 := by rw [hvslen3]
          have hvn : vs[(1 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v2 := by rw [← hvs2']; congr 1
          rw [hvs1', hvn]
        have he2 : ({vs[2]'(by omega), vs[(2 + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset _) = {v2, v0} := by
          have hm : (2 + 1) % vs.length = 0 := by rw [hvslen3]
          have hvn : vs[(2 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v0 := by rw [← hvs0']; congr 1
          rw [hvs2', hvn]
        constructor
        · intro hsub
          have hs := hsub (by rw [e.val_eq]; simp : e.src ∈ e.val)
          have hd := hsub (by rw [e.val_eq]; simp : e.dst ∈ e.val)
          have hne := e.src_ne_dst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
          rcases hs with hs | hs | hs <;> rcases hd with hd | hd | hd
          · exact (hne (hs.trans hd.symm)).elim
          · exact ⟨⟨0, by omega⟩, he0.trans (by rw [e.val_eq, hs, hd])⟩
          · exact ⟨⟨2, by omega⟩, he2.trans (by rw [e.val_eq, hs, hd, Finset.pair_comm])⟩
          · exact ⟨⟨0, by omega⟩, he0.trans (by rw [e.val_eq, hs, hd, Finset.pair_comm])⟩
          · exact (hne (hs.trans hd.symm)).elim
          · exact ⟨⟨1, by omega⟩, he1.trans (by rw [e.val_eq, hs, hd])⟩
          · exact ⟨⟨2, by omega⟩, he2.trans (by rw [e.val_eq, hs, hd])⟩
          · exact ⟨⟨1, by omega⟩, he1.trans (by rw [e.val_eq, hs, hd, Finset.pair_comm])⟩
          · exact (hne (hs.trans hd.symm)).elim
        · rintro ⟨t, htEq⟩
          rw [← htEq]
          have ht3 : t.val < 3 := by omega
          rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h0 | h1 | h2
          · have hte1 : vs[t.val]'t.isLt = v0 := by rw [← hvs0']; congr 1
            have hte2 : vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v1 := by
              rw [← hvs1']; congr 1; rw [h0, hvslen3]
            rw [hte1, hte2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · have hte1 : vs[t.val]'t.isLt = v1 := by rw [← hvs1']; congr 1
            have hte2 : vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v2 := by
              rw [← hvs2']; congr 1; rw [h1, hvslen3]
            rw [hte1, hte2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · have hte1 : vs[t.val]'t.isLt = v2 := by rw [← hvs2']; congr 1
            have hte2 : vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = v0 := by
              rw [← hvs0']; congr 1; rw [h2, hvslen3]
            rw [hte1, hte2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      simp [faceBoundary, cyc, hiff]
    have hSingle : (∑ f : D.Face, (if f = fTri then (1 : ZMod 2) else 0) • faceBoundary f) = cyc := by
      simp [hTriEq]
    have hUniq := (existsUnique_actual_filling D.normalizedCover cyc
      (by rw [← hTriEq]; exact faceBoundary_closed D.normalizedCover fTri)).unique hfill hSingle
    obtain ⟨f0, hf0Dss, _, _, _⟩ := (deepRingEdges_mem_iff D hConn _ _).mp (C.edge_mem ⟨0, by omega⟩)
    have hf0Deep : f0 ∈ deepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdisj => ?_⟩
      have hc := (Finset.mem_filter.mp hf0Dss).2
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hc; omega
    have hf0_ne_tri : f0 ≠ fTri := by
      intro hEq
      obtain ⟨v, hvf, hvD⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf0Deep).2
      rw [hEq, hfTriVal] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl <;>
        exact Finset.disjoint_left.mp (disjoint_shell_deep D)
          (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem _)).1).1 hvD
    have h1 := hDeepOne f0 hf0Deep
    have h0 : coeff f0 = 0 := by rw [congrFun hUniq f0]; simp [hf0_ne_tri]
    exact one_ne_zero (h1.symm.trans h0)
  exact ⟨hC_surj, hC_ge4⟩

/-- Unconditional extraction of `DeepCoreRing D` from `DeepGraphConnected D`. -/
def extractDeepCoreRing (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) :
    DeepCoreRing D := by
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hC_surj : Finset.univ.image C.vertex = deepShellSites D := hCov.1
  have hC_ge4 : 4 ≤ C.length := hCov.2
  let st (j : Fin C.length) : DeepRingStarData D (C.vertex j) :=
    deepRingEdges_star_data D hConn (C.vertex j)
      (by rw [← hC_surj]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hsNext_eq (j : Fin C.length) : (st j).sNext = C.vertex (finRotate C.length j) := by
    have hm : (C.vertex j, C.vertex (finRotate C.length j)) ∈ outgoing (deepRingEdges D) (C.vertex j) :=
      Finset.mem_filter.mpr ⟨C.edge_mem j, rfl⟩
    rw [(st j).out_eq, Finset.mem_singleton] at hm
    exact (congrArg Prod.snd hm).symm
  have hsPrev_eq (j : Fin C.length) : (st (finRotate C.length j)).sPrev = C.vertex j := by
    have hm : (C.vertex j, C.vertex (finRotate C.length j)) ∈ incoming (deepRingEdges D) (C.vertex (finRotate C.length j)) :=
      Finset.mem_filter.mpr ⟨C.edge_mem j, rfl⟩
    rw [(st (finRotate C.length j)).in_eq, Finset.mem_singleton] at hm
    exact (congrArg Prod.fst hm).symm
  have hfOut_eq_fIn (j : Fin C.length) : (st j).fOut = (st (finRotate C.length j)).fIn := by
    have h1 := (st j).fOut_dir
    have h2 := (st (finRotate C.length j)).fIn_dir
    rw [hsNext_eq j] at h1
    rw [hsPrev_eq j] at h2
    exact directed_edge_unique D.normalizedCover _ _ (C.vertex j, C.vertex (finRotate C.length j)) h1 h2
  have hDeepChained (j : Fin C.length) : (st j).vR = (st (finRotate C.length j)).vL := by
    have hvR := (st j).vR_mem
    have hEq := congrArg Subtype.val (hfOut_eq_fIn j)
    rw [(st j).fOut_val, (st (finRotate C.length j)).fIn_val] at hEq
    have hm : (st j).vR ∈ ({(st (finRotate C.length j)).vL, (st (finRotate C.length j)).sPrev,
        C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exfalso; rw [hsPrev_eq j] at h
      exact Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem j)).1).1 (h ▸ hvR)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem (finRotate C.length j))).1).1 (h ▸ hvR)
  have hDdsPerm : ((List.finRange C.length).flatMap fun j => (st j).ddsF).Perm (ddsFaces D).toList := by
    have hndFlat : ((List.finRange C.length).flatMap fun j => (st j).ddsF).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => (st j).ddsF_nodup, ?_⟩
      refine (List.nodup_finRange C.length).pairwise_of_forall_ne fun j1 _ j2 _ hne => ?_
      intro f hf1 hf2
      have h1 := ((st j1).ddsF_iff f).mp hf1
      have h2 := ((st j2).ddsF_iff f).mp hf2
      have hcard2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hc1 : C.vertex j1 ∈ f.val \ DeepSites D := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2,
         Finset.disjoint_left.mp (disjoint_shell_deep D)
           (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem j1)).1).1⟩
      have hc2 : C.vertex j2 ∈ f.val \ DeepSites D := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2,
         Finset.disjoint_left.mp (disjoint_shell_deep D)
           (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem j2)).1).1⟩
      have hsub : ({C.vertex j1, C.vertex j2} : Finset (Fin D.m)) ⊆ f.val \ DeepSites D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcs : (f.val \ DeepSites D).card = 1 := by
        have := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
        have hfc := f.card; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (C.vertex_injective.ne hne), hcs] at hle; omega
    refine (List.perm_ext_iff_of_nodup hndFlat (Finset.nodup_toList _)).mpr fun f => ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList]
    constructor
    · rintro ⟨j, hf⟩
      exact (Finset.mem_inter.mp (((st j).ddsF_iff f).mp hf)).2
    · intro hfDds
      have hcard2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hfDds).2
      have hcs : (f.val \ DeepSites D).card = 1 := by
        have := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
        have hfc := f.card; omega
      obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hcs
      have hsM : s ∈ f.val \ DeepSites D := by rw [hsEq]; simp
      have hsf := (Finset.mem_sdiff.mp hsM).1
      have hsND := (Finset.mem_sdiff.mp hsM).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
      have hadj : VoronoiAdjacent D.center s v :=
        adjacent_of_face D f (fun h => hsND (by rw [h]; exact (Finset.mem_inter.mp hv).2))
          hsf (Finset.mem_inter.mp hv).1
      have hsI := deep_neighbor_mem_interior D (Finset.mem_inter.mp hv).2 hadj.symm
      have hsU : s ∈ ShellSites D ∪ DeepSites D := by rw [shell_union_deep_eq_interior D]; exact hsI
      have hsS : s ∈ ShellSites D := (Finset.mem_union.mp hsU).resolve_right hsND
      have hsDS : s ∈ deepShellSites D := Finset.mem_filter.mpr ⟨hsS, v, (Finset.mem_inter.mp hv).2, hadj⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hC_surj.symm ▸ hsDS)
      exact ⟨j, ((st j).ddsF_iff f).mpr
        (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩, hfDds⟩)⟩
  have hDssPerm : ((List.finRange C.length).map fun j => (st j).fOut).Perm (dssFaces D).toList := by
    have hinj : Function.Injective (fun j => (st j).fOut) := by
      intro j1 j2 hEq
      dsimp only at hEq
      have h1 := (st j1).fOut_dir
      have h2 := (st j2).fOut_dir
      rw [hsNext_eq j1] at h1
      rw [hsNext_eq j2, ← hEq] at h2
      have h3 : (C.vertex j1, C.vertex (finRotate C.length j1)) =
          (C.vertex j2, C.vertex (finRotate C.length j2)) := by
        have hdir : directedEdges (positiveTriangle (st j1).fOut) =
            {(C.vertex j1, C.vertex (finRotate C.length j1)),
             (C.vertex (finRotate C.length j1), (st j1).vR),
             ((st j1).vR, C.vertex j1)} := by
          have hv := (st j1).fOut_val
          rw [hsNext_eq j1] at hv
          let t := positiveTriangle (st j1).fOut
          have hvs : ({t.a, t.b, t.c} : Finset (Fin D.m)) =
              {(st j1).vR, C.vertex j1, C.vertex (finRotate C.length j1)} := by
            have := positiveTriangle_vertices (st j1).fOut; rw [hv] at this
            simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using this
          have hvm : (st j1).vR ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hvs]; simp
          have hvND1 : (st j1).vR ≠ C.vertex j1 := fun h =>
            Finset.disjoint_left.mp (disjoint_shell_deep D)
              (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem j1)).1).1
              (h ▸ (st j1).vR_mem)
          have hvND2 : (st j1).vR ≠ C.vertex (finRotate C.length j1) := fun h =>
            Finset.disjoint_left.mp (disjoint_shell_deep D)
              (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem (finRotate C.length j1))).1).1
              (h ▸ (st j1).vR_mem)
          change (C.vertex j1, C.vertex (finRotate C.length j1)) ∈ directedEdges t at h1
          simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 hvm ⊢
          rcases h1 with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
          · have htc : t.c = (st j1).vR := by
              rcases hvm with h | h | h
              · exact (hvND1 (h.trans ha.symm)).elim
              · exact (hvND2 (h.trans hb.symm)).elim
              · exact h.symm
            change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
            rw [← ha, ← hb, htc]
          · have hta : t.a = (st j1).vR := by
              rcases hvm with h | h | h
              · exact h.symm
              · exact (hvND1 (h.trans hb.symm)).elim
              · exact (hvND2 (h.trans hc.symm)).elim
            change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
            rw [hta, ← hb, ← hc]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · have htb : t.b = (st j1).vR := by
              rcases hvm with h | h | h
              · exact (hvND2 (h.trans ha.symm)).elim
              · exact h.symm
              · exact (hvND1 (h.trans hc.symm)).elim
            change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
            rw [← ha, htb, ← hc]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hdir] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
        · exact Prod.ext ha.symm hb.symm
        · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
            (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem (finRotate C.length j2))).1).1
            (hb ▸ (st j1).vR_mem)).elim
        · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
            (Finset.mem_filter.mp (deepRingEdges_verts_deepShell D hConn (C.edge_mem j2)).1).1
            (ha ▸ (st j1).vR_mem)).elim
      exact C.vertex_injective (congrArg Prod.fst h3)
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange C.length).map hinj) (Finset.nodup_toList _)).mpr fun f => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList]
    constructor
    · rintro ⟨j, rfl⟩; exact (st j).fOut_dss
    · intro hfDss
      have hcard1 : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfDss).2
      have hcs : (f.val \ DeepSites D).card = 2 := by
        have := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
        have hfc := f.card; omega
      obtain ⟨a, b, hab, hsd⟩ := Finset.card_eq_two.mp hcs
      have haM : a ∈ f.val \ DeepSites D := by rw [hsd]; simp
      have hbM : b ∈ f.val \ DeepSites D := by rw [hsd]; simp
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
        (positiveTriangle_valid D.normalizedCover f) a b).mpr
        ⟨hab, by rw [positiveTriangle_vertices]; exact (Finset.mem_sdiff.mp haM).1,
          by rw [positiveTriangle_vertices]; exact (Finset.mem_sdiff.mp hbM).1⟩ with hdir | hdir
      · have he : (a, b) ∈ deepRingEdges D :=
          (deepRingEdges_mem_iff D hConn a b).mpr ⟨f, hfDss, (Finset.mem_sdiff.mp haM).2, (Finset.mem_sdiff.mp hbM).2, hdir⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hC_surj.symm ▸ (deepRingEdges_verts_deepShell D hConn he).1)
        have hmb : (C.vertex j, b) ∈ outgoing (deepRingEdges D) (C.vertex j) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [(st j).out_eq, Finset.mem_singleton] at hmb
        have hbEq : b = (st j).sNext := congrArg Prod.snd hmb
        exact ⟨j, directed_edge_unique D.normalizedCover _ _ (C.vertex j, (st j).sNext)
          (st j).fOut_dir (hbEq ▸ hdir)⟩
      · have he : (b, a) ∈ deepRingEdges D :=
          (deepRingEdges_mem_iff D hConn b a).mpr ⟨f, hfDss, (Finset.mem_sdiff.mp hbM).2, (Finset.mem_sdiff.mp haM).2, hdir⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hC_surj.symm ▸ (deepRingEdges_verts_deepShell D hConn he).1)
        have hma : (C.vertex j, a) ∈ outgoing (deepRingEdges D) (C.vertex j) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [(st j).out_eq, Finset.mem_singleton] at hma
        have haEq : a = (st j).sNext := congrArg Prod.snd hma
        exact ⟨j, directed_edge_unique D.normalizedCover _ _ (C.vertex j, (st j).sNext)
          (st j).fOut_dir (haEq ▸ hdir)⟩
  exact
    { R := C.length
      hR4 := hC_ge4
      core := C.vertex
      core_inj := C.vertex_injective
      core_surj := hC_surj
      deepLeft := fun j => (st j).vL
      deepRight := fun j => (st j).vR
      deepLeft_mem := fun j => (st j).vL_mem
      deepRight_mem := fun j => (st j).vR_mem
      deep_chained := hDeepChained
      ddsChain := fun j => (st j).ddsF
      ddsVerts := fun j => (st j).ddsV
      ddsVerts_len := fun j => (st j).hLen
      ddsVerts_mem := fun j => (st j).ddsV_mem
      ddsVerts_head := fun j => (st j).ddsV_head
      ddsVerts_last := fun j => (st j).ddsV_last
      ddsChain_face_verts := fun j r hr => (st j).ddsF_verts r hr
      ddsChain_len_eq := fun j => (st j).ddsLen_eq
      dds_perm := hDdsPerm
      dssFace := fun j => (st j).fOut
      dssFace_verts := fun j => by rw [(st j).fOut_val, hsNext_eq j]
      dssFace_dir := fun j => by rw [← hsNext_eq j]; exact (st j).fOut_dir
      dss_perm := hDssPerm }

/-- The unique outer Delaunay face opposite `CR.dssFace j` across the core-ring
edge `(CR.core j, CR.core (finRotate CR.R j))`. -/
def DeepCoreRing.outerCoreFace {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) : D.Face :=
  (interior_edge_second_face_of_mem D (ShellSites_subset_interior D (CR.core_mem_shell j))
    (CR.dssFace j) (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)
    (CR.core_adj_next j).1).choose

theorem DeepCoreRing.outerCoreFace_spec {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    CR.outerCoreFace j ≠ CR.dssFace j ∧
    CR.core j ∈ (CR.outerCoreFace j).val ∧
    CR.core (finRotate CR.R j) ∈ (CR.outerCoreFace j).val ∧
    (CR.core (finRotate CR.R j), CR.core j) ∈ directedEdges (positiveTriangle (CR.outerCoreFace j)) := by
  have hsp := (interior_edge_second_face_of_mem D (ShellSites_subset_interior D (CR.core_mem_shell j))
    (CR.dssFace j) (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)
    (CR.core_adj_next j).1).choose_spec
  refine ⟨hsp.1, hsp.2.1, hsp.2.2, ?_⟩
  rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle (CR.outerCoreFace j))
    (positiveTriangle_valid D.normalizedCover (CR.outerCoreFace j))
    (CR.core j) (CR.core (finRotate CR.R j))).mpr
    ⟨(CR.core_adj_next j).1,
      by rw [positiveTriangle_vertices]; exact hsp.2.1,
      by rw [positiveTriangle_vertices]; exact hsp.2.2⟩ with h | h
  · exact (hsp.1 (directed_edge_unique D.normalizedCover _ _ _ h (CR.dssFace_dir j))).elim
  · exact h

/-- Third vertex of `CR.outerCoreFace j` (opposite the edge `(core j, core (j+1))`). -/
def DeepCoreRing.outerCoreApex {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) : Fin D.m :=
  (face_exists_third_label (CR.outerCoreFace j) (CR.core j) (CR.core (finRotate CR.R j))).choose

theorem DeepCoreRing.outerCoreApex_spec {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    CR.outerCoreApex j ∈ (CR.outerCoreFace j).val ∧
    CR.outerCoreApex j ≠ CR.core j ∧
    CR.outerCoreApex j ≠ CR.core (finRotate CR.R j) ∧
    (CR.outerCoreFace j).val = {CR.outerCoreApex j, CR.core (finRotate CR.R j), CR.core j} := by
  have h3 := (face_exists_third_label (CR.outerCoreFace j) (CR.core j)
    (CR.core (finRotate CR.R j))).choose_spec
  have hsp := CR.outerCoreFace_spec j
  refine ⟨h3.1, h3.2.1, h3.2.2, ?_⟩
  have hv := face_vertices_of_three D.normalizedCover (CR.outerCoreFace j)
    (CR.core_adj_next j).1 h3.2.1.symm h3.2.2.symm hsp.2.1 hsp.2.2.1 h3.1
  rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem DeepCoreRing.outerCoreApex_not_deep {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) (hConn : DeepGraphConnected D) (j : Fin CR.R) :
    CR.outerCoreApex j ∉ DeepSites D := by
  intro hD
  have hsp := CR.outerCoreFace_spec j
  have hap := CR.outerCoreApex_spec j
  have hnd1 : CR.core j ∉ DeepSites D :=
    Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j)
  have hnd2 : CR.core (finRotate CR.R j) ∉ DeepSites D :=
    Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _)
  have hfDss : CR.outerCoreFace j ∈ dssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : (CR.outerCoreFace j).val ∩ DeepSites D = {CR.outerCoreApex j} := by
      rw [hap.2.2.2]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · rfl
        · exact (hnd2 hxD).elim
        · exact (hnd1 hxD).elim
      · rintro rfl; exact ⟨Or.inl rfl, hD⟩
    rw [hEq, Finset.card_singleton]
  have hdssJ : CR.dssFace j ∈ dssFaces D :=
    Finset.mem_toList.mp (CR.dss_perm.subset (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  exact no_shared_dss_ss_edge D hConn hfDss hdssJ hsp.1 (CR.core_adj_next j).1 hnd1 hnd2
    ⟨hsp.2.1, hsp.2.2.1⟩ ⟨by rw [CR.dssFace_verts j]; simp, by rw [CR.dssFace_verts j]; simp⟩

/-! ### All-`d` Pure-Shell Planar Separation Around `DeepCoreRing` -/

/-- Two vertices `u, v ∈ deepShellSites D` are consecutive along `CR.core`. -/
def CoreConsecutive {D : RadialStrictVoronoiCover 30 radius} (CR : DeepCoreRing D)
    (u v : Fin D.m) : Prop :=
  ∃ j : Fin CR.R, ({u, v} : Finset (Fin D.m)) = {CR.core j, CR.core (finRotate CR.R j)}

theorem CoreConsecutive.symm {D : RadialStrictVoronoiCover 30 radius} {CR : DeepCoreRing D}
    {u v : Fin D.m} (h : CoreConsecutive CR u v) : CoreConsecutive CR v u := by
  obtain ⟨j, hj⟩ := h; exact ⟨j, by rwa [Finset.pair_comm]⟩

theorem core_step_unique_of_pair {D : RadialStrictVoronoiCover 30 radius} (CR : DeepCoreRing D)
    {j₁ j₂ : Fin CR.R}
    (hp : ({CR.core j₁, CR.core (finRotate CR.R j₁)} : Finset (Fin D.m)) =
          {CR.core j₂, CR.core (finRotate CR.R j₂)}) : j₁ = j₂ := by
  have h4 := CR.hR4
  have hm1 : CR.core j₁ ∈ ({CR.core j₂, CR.core (finRotate CR.R j₂)} : Finset (Fin D.m)) := by
    rw [← hp]; simp
  have hm2 : CR.core (finRotate CR.R j₁) ∈
      ({CR.core j₂, CR.core (finRotate CR.R j₂)} : Finset (Fin D.m)) := by
    rw [← hp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1
  · exact CR.core_inj h1
  · rcases hm2 with h2 | h2
    · exfalso
      have ha := CR.core_inj h1; have hb := CR.core_inj h2
      rw [ha] at hb
      exact finRotate_two_ne_self_of_three_le (by omega) j₂ hb
    · exfalso
      have ha := CR.core_inj h1
      have hb := (finRotate CR.R).injective (CR.core_inj h2)
      exact finRotate_ne_self_of_two_le (by omega) j₂ (ha.symm.trans hb)

theorem core_consecutive_clique_card_le_two {D : RadialStrictVoronoiCover 30 radius}
    (CR : DeepCoreRing D) {T : Finset (Fin D.m)} (hTsub : T ⊆ deepShellSites D)
    (hClique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → CoreConsecutive CR x y) :
    T.card ≤ 2 := by
  have h4 := CR.hR4
  by_contra hgt
  obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (show 3 ≤ T.card by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS3card
  have hxD : x ∈ deepShellSites D := hTsub (hS3sub (by simp))
  have hyD : y ∈ deepShellSites D := hTsub (hS3sub (by simp))
  have hzD : z ∈ deepShellSites D := hTsub (hS3sub (by simp))
  obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hxD)
  obtain ⟨iy, _, hiy⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hyD)
  obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hzD)
  have hcon_to_rot {a b : Fin CR.R} (hab : CoreConsecutive CR (CR.core a) (CR.core b)) :
      b = finRotate CR.R a ∨ a = finRotate CR.R b := by
    obtain ⟨j, hj⟩ := hab
    have ha : CR.core a ∈ ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)) := by rw [← hj]; simp
    have hb : CR.core b ∈ ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)) := by rw [← hj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exfalso
      have hpair : ({CR.core j} : Finset (Fin D.m)) = {CR.core j, CR.core (finRotate CR.R j)} := by
        rw [← hj, ha, hb]; simp
      have hm : CR.core (finRotate CR.R j) ∈ ({CR.core j} : Finset (Fin D.m)) := by rw [hpair]; simp
      exact finRotate_ne_self_of_two_le (by omega) j (CR.core_inj (Finset.mem_singleton.mp hm))
    · left; rw [CR.core_inj ha, CR.core_inj hb]
    · right; rw [CR.core_inj ha, CR.core_inj hb]
    · exfalso
      have hpair : ({CR.core (finRotate CR.R j)} : Finset (Fin D.m)) =
          {CR.core j, CR.core (finRotate CR.R j)} := by rw [← hj, ha, hb]; simp
      have hm : CR.core j ∈ ({CR.core (finRotate CR.R j)} : Finset (Fin D.m)) := by rw [hpair]; simp
      exact finRotate_ne_self_of_two_le (by omega) j (CR.core_inj (Finset.mem_singleton.mp hm)).symm
  have h01 := hcon_to_rot (hix.symm ▸ hiy.symm ▸ hClique x (hS3sub (by simp)) y (hS3sub (by simp)) hxy)
  have h12 := hcon_to_rot (hiy.symm ▸ hiz.symm ▸ hClique y (hS3sub (by simp)) z (hS3sub (by simp)) hyz)
  have h02 := hcon_to_rot (hix.symm ▸ hiz.symm ▸ hClique x (hS3sub (by simp)) z (hS3sub (by simp)) hxz)
  exact cycle_no_triangle (finRotate CR.R) (finRotate CR.R).injective
    (fun t => finRotate_three_ne_self_of_four_le h4 t)
    (fun h => hxy (hix.symm.trans (by rw [h]; exact hiy)))
    (fun h => hyz (hiy.symm.trans (by rw [h]; exact hiz)))
    (fun h => hxz (hix.symm.trans (by rw [h]; exact hiz)))
    h01 h12 h02

/-- **Unconditional All-`d` Pure-Shell Planar Separation**:
no simple path through `pureShellSites D` connects two non-consecutive vertices
of `CR.core`. -/
theorem no_pureShell_path_between_nonconsecutive_core
    {D : RadialStrictVoronoiCover 30 radius} (hConn : DeepGraphConnected D)
    (CR : DeepCoreRing D)
    (p : List (Fin D.m)) (hlen : 2 ≤ p.length) (hnodup : p.Nodup)
    (hStart : p[0]'(by omega) ∈ deepShellSites D)
    (hEnd : p[p.length - 1]'(by omega) ∈ deepShellSites D)
    (hInt : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < p.length),
      VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) :
    CoreConsecutive CR (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := by
  have h4 := CR.hR4
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hStart)
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hEnd)
  have hab : a ≠ b := by
    intro hEq
    have h0last : p[0]'(by omega) = p[p.length - 1]'(by omega) := ha.symm.trans (by rw [hEq]; exact hb)
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h0last)
    dsimp only at this; omega
  by_cases hcon : b = finRotate CR.R a ∨ a = finRotate CR.R b
  · rcases hcon with rfl | rfl
    · exact ⟨a, by rw [ha, hb]⟩
    · exact ⟨b, by rw [ha, hb, Finset.pair_comm]⟩
  · push Not at hcon
    exfalso
    -- Join `p` with a shortest simple deep path `q` from `deepRight b` to `deepRight a`
    obtain ⟨q, hqlen, hqnd, hq0, hqlast, hqmem, hqadj⟩ :=
      exists_simple_deep_path D hConn (CR.deepRight_mem b) (CR.deepRight_mem a)
    let vs : List (Fin D.m) := p ++ q
    have hvs_len : 3 ≤ vs.length := by simp [vs]; omega
    have hp_shell : ∀ x ∈ p, x ∈ ShellSites D := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : i = 0
      · subst h0; exact (Finset.mem_filter.mp hStart).1
      · by_cases hl : i = p.length - 1
        · subst hl; exact (Finset.mem_filter.mp hEnd).1
        · exact (Finset.mem_filter.mp (hInt i hi (by omega) (by omega))).1
    have hvs_nd : vs.Nodup :=
      List.nodup_append.mpr ⟨hnodup, hqnd, fun x hxp y hyq hxy =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell x hxp) (hxy ▸ hqmem y hyq)⟩
    have hvs_adj : ∀ t (ht : t < vs.length),
        VoronoiAdjacent D.center (vs[t]'ht) (vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro t ht
      have hlenSum : vs.length = p.length + q.length := List.length_append
      by_cases ht1 : t + 1 < p.length
      · have hm : (t + 1) % vs.length = t + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hAdj t ht1
      · by_cases ht2 : t < p.length
        · have htl : t = p.length - 1 := by omega
          have hm : (t + 1) % vs.length = p.length := by rw [show t + 1 = p.length by omega]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hm]
          rw [List.getElem_append_left ht2, List.getElem_append_right le_rfl]
          simp only [htl, Nat.sub_self, hq0, ← hb]
          exact CR.core_adj_deepRight b
        · by_cases ht3 : t + 1 < vs.length
          · have hm : (t + 1) % vs.length = t + 1 := Nat.mod_eq_of_lt ht3
            simp only [hm]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : t + 1 - p.length = (t - p.length) + 1 := by omega
            simp only [hidx]
            exact hqadj (t - p.length) (by omega)
          · have htl : t + 1 = vs.length := by omega
            have hm : (t + 1) % vs.length = 0 := by rw [htl, Nat.mod_self]
            simp only [hm]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            have hidx : t - p.length = q.length - 1 := by omega
            simp only [hidx, hqlast, ← ha]
            exact (CR.core_adj_deepRight a).symm
    obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun t =>
        {vs[t.val]'t.isLt, vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    have hintCycle : ∀ e : Edge D.center, cyc e ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hxVs := List.mem_toFinset.mp (hcycSub e hne hx)
      rcases List.mem_append.mp hxVs with hxp | hxq
      · exact ShellSites_subset_interior D (hp_shell x hxp)
      · exact DeepSites_subset_interior D (hqmem x hxq)
    obtain ⟨_, _, hSh0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    -- Inspect `CR.core a`'s full star `(u, F)`: `coeff (dssFace a) = 0` and `coeff (dssFace (prev a)) = 0`
    -- yet `dssFace a` and `dssFace (prev a)` lie on OPPOSITE sides of the two cycle rays `{deepRight a, p[1]}`.
    let s := CR.core a
    have hsDS : s ∈ deepShellSites D := CR.core_mem_deepShell a
    have hsS : s ∈ ShellSites D := CR.core_mem_shell a
    have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D hsS
    have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI
    let k := siteDegree D s
    have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
    obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hsNb rfl
    obtain ⟨iStart, m, hm1, hmk, _, hIff⟩ :=
      deep_neighbors_contiguous_around_deepShell D hConn hsDS u F hcyc
    have hF_verts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
      rw [(hcyc i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hsNb (u i)).complete_faces, (hcyc i).1]
    have hstep_dir (i : Fin k) :
        directedEdges (positiveTriangle (F i).val) =
          {(s, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, s)} := by
      rw [(hcyc i).2, step_edges D.normalizedCover hsNb (u i), (hcyc i).1]
    have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
      intro i j hij
      have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij]
      exact F.injective hF
    let sh (t : ℕ) : Fin k := (finRotate k)^[t] iStart
    have hsh_dist (t : ℕ) (ht : t < k) : ((sh t).val + k - iStart.val) % k = t :=
      cyclic_dist_rotate iStart t ht
    have hsh_deep (t : ℕ) (ht : t < k) : (u (sh t)).val ∈ DeepSites D ↔ t < m := by
      rw [hIff (sh t), hsh_dist t ht]
    have hsh_succ (t : ℕ) : finRotate k (sh t) = sh (t + 1) :=
      (Function.iterate_succ_apply' (finRotate k) t iStart).symm
    -- Identify `F (sh (k - 1)) = dssFace a` (so `u iStart = deepRight a`) and `F (sh (m - 1)) = dssFace (prev a)`
    have hF_dssA : (F (sh (k - 1))).val = CR.dssFace a ∧ (u iStart).val = CR.deepRight a := by
      let fA := CR.dssFace a
      have hsfA : s ∈ fA.val := by rw [CR.dssFace_verts a]; simp [s]
      let iA := F.symm ⟨fA, hsfA⟩
      have hiA : (F iA).val = fA := congrArg Subtype.val (F.apply_symm_apply ⟨fA, hsfA⟩)
      have hdirA : (s, CR.core (finRotate CR.R a)) ∈ directedEdges (positiveTriangle (F iA).val) := by
        rw [hiA]; exact CR.dssFace_dir a
      rw [hstep_dir iA] at hdirA
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdirA
      have huA : (u iA).val = CR.core (finRotate CR.R a) := by
        rcases hdirA with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h.symm
        · exact ((u iA).property.1 h1).elim
        · exact ((u (finRotate k iA)).property.1 h1).elim
      have huA_rot : (u (finRotate k iA)).val = CR.deepRight a := by
        have hm : (u (finRotate k iA)).val ∈ fA.val := by rw [← hiA, hF_verts iA]; simp
        rw [CR.dssFace_verts a] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exact ((u (finRotate k iA)).property.1 h.symm).elim
        · exfalso; rw [← huA] at h
          exact finRotate_ne_self_of_two_le (by omega) iA (hu_inj h)
      let rA := (iA.val + k - iStart.val) % k
      have hrAk : rA < k := Nat.mod_lt _ (by omega)
      have hshA : sh rA = iA := by
        apply Fin.ext; dsimp [sh, rA]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := iA.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (iA.val + k - iStart.val) = iA.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hrA_ge : m ≤ rA := by
        by_contra hlt
        exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _)
          (huA ▸ hshA ▸ (hsh_deep rA hrAk).mpr (Nat.lt_of_not_le hlt))
      have hrA_eq : rA = k - 1 := by
        by_contra hne
        have hD' : (u (sh (rA + 1))).val ∈ DeepSites D := by
          rw [← hsh_succ rA, hshA, huA_rot]; exact CR.deepRight_mem a
        have := (hsh_deep (rA + 1) (by omega)).mp hD'
        omega
      have hiA_eq : iA = sh (k - 1) := by rw [← hshA, hrA_eq]
      have hrot_eq : finRotate k iA = iStart := by
        rw [hiA_eq, hsh_succ, show k - 1 + 1 = k by omega]; exact finRotate_iterate_self iStart
      exact ⟨hiA_eq ▸ hiA, hrot_eq ▸ huA_rot⟩
    have hF_dssP : (F (sh (m - 1))).val = CR.dssFace ((finRotate CR.R).symm a) := by
      let aPrev := (finRotate CR.R).symm a
      let fP := CR.dssFace aPrev
      have hrotP : finRotate CR.R aPrev = a := (finRotate CR.R).apply_symm_apply a
      have hsfP : s ∈ fP.val := by rw [CR.dssFace_verts aPrev, hrotP]; simp [s]
      let iP := F.symm ⟨fP, hsfP⟩
      have hiP : (F iP).val = fP := congrArg Subtype.val (F.apply_symm_apply ⟨fP, hsfP⟩)
      have hdirP : (CR.core aPrev, s) ∈ directedEdges (positiveTriangle (F iP).val) := by
        rw [hiP]; simpa [s, hrotP] using CR.dssFace_dir aPrev
      rw [hstep_dir iP] at hdirP
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdirP
      have huP_rot : (u (finRotate k iP)).val = CR.core aPrev := by
        rcases hdirP with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ((u iP).property.1 h2).elim
        · exact ((u (finRotate k iP)).property.1 h2).elim
        · exact h1.symm
      have huP : (u iP).val = CR.deepRight aPrev := by
        have hm : (u iP).val ∈ fP.val := by rw [← hiP, hF_verts iP]; simp
        rw [CR.dssFace_verts aPrev, hrotP] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exfalso; rw [← huP_rot] at h
          exact finRotate_ne_self_of_two_le (by omega) iP (hu_inj h).symm
        · exact ((u iP).property.1 h.symm).elim
      let rP := (iP.val + k - iStart.val) % k
      have hrPk : rP < k := Nat.mod_lt _ (by omega)
      have hshP : sh rP = iP := by
        apply Fin.ext; dsimp [sh, rP]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := iP.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (iP.val + k - iStart.val) = iP.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hrP_lt : rP < m := (hsh_deep rP hrPk).mp (by rw [hshP, huP]; exact CR.deepRight_mem aPrev)
      have hrP_eq : rP = m - 1 := by
        by_contra hne
        have hD' : (u (finRotate k iP)).val ∈ DeepSites D := by
          rw [← hshP, hsh_succ rP]; exact (hsh_deep (rP + 1) (by omega)).mpr (by omega)
        exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell aPrev) (huP_rot ▸ hD')
      rw [← hrP_eq, hshP, hiP]
    -- Locate `p[1] = u (sh r1)` strictly between `m` and `k - 1` (`m ≤ r1 < k - 1`)
    have hp1Adj : VoronoiAdjacent D.center s (p[1]'(by omega)) := by
      simpa [s, ha] using hAdj 0 (by omega)
    have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center s := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property
      · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; exact le_rfl
    obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp (hu_img.symm ▸ mem_neighbors.mpr hp1Adj)
    let r1 := (j1.val + k - iStart.val) % k
    have hr1k : r1 < k := Nat.mod_lt _ (by omega)
    have hsh1 : sh r1 = j1 := by
      apply Fin.ext; dsimp [sh, r1]; rw [finRotate_iterate_val]
      have h1 := iStart.isLt; have h2 := j1.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iStart.val + (j1.val + k - iStart.val) = j1.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hr1_ge : m ≤ r1 := by
      by_contra hlt
      exact Finset.disjoint_left.mp (disjoint_shell_deep D)
        (hp_shell _ (List.getElem_mem (by omega))) (hj1 ▸ hsh1 ▸ (hsh_deep r1 hr1k).mpr (Nat.lt_of_not_le hlt))
    have hr1_lt : r1 < k - 1 := by
      by_contra hge
      have hr1eq : r1 = k - 1 := by omega
      have hEqN : p[1]'(by omega) = CR.core (finRotate CR.R a) := by
        have hdirA := CR.dssFace_dir a
        rw [← hF_dssA.1, hstep_dir (sh (k - 1))] at hdirA
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdirA
        have huK1 : (u (sh (k - 1))).val = CR.core (finRotate CR.R a) := by
          rcases hdirA with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h.symm
          · exact ((u (sh (k - 1))).property.1 h1).elim
          · exact ((u (finRotate k (sh (k - 1)))).property.1 h1).elim
        rw [← hj1, ← hsh1, hr1eq, huK1]
      by_cases hp2 : p.length = 2
      · have hp1 : p[p.length - 1]'(by omega) = p[1]'(by omega) := by congr 1; omega
        have : CR.core b = CR.core (finRotate CR.R a) := by
          rw [hb, hp1, hEqN]
        exact hcon.1 (CR.core_inj this)
      · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
          (CR.core_mem_deepShell _) (hEqN ▸ hInt 1 (by omega) (by omega) (by omega))
    -- Cycle edges incident to `s` are ONLY `sh 0` (`deepRight a`) and `sh r1` (`p[1]`)
    have hs_cyc_iff (t : ℕ) (htk : t < k) :
        cyc (edgeOfAdjacent (u (sh t)).property) = 1 ↔ t = 0 ∨ t = r1 := by
      have hmem_iff : ({s, (u (sh t)).val} : Finset (Fin D.m)) ∈ edgeSet ↔ t = 0 ∨ t = r1 := by
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hrEq⟩
          have hsIn : s ∈ ({vs[r.val]'r.isLt,
              vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
            rw [hrEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsIn
          have hvs0 : vs[0]'(by omega) = s := by
            rw [List.getElem_append_left (by omega)]; exact ha.symm
          rcases hsIn with h1 | h2
          · have hr0 : r.val = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := r) (a₂ := ⟨0, by omega⟩) (h1.symm.trans hvs0.symm))
            have h1mod : (r.val + 1) % vs.length = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
            have hvs1 : vs[1]'(by omega) = p[1]'(by omega) := List.getElem_append_left (by omega)
            have hvr : vs[r.val]'r.isLt = s := by rw [← hvs0]; congr 1
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = p[1]'(by omega) := by
              rw [← hvs1]; congr 1
            have hpair : ({s, p[1]'(by omega)} : Finset (Fin D.m)) = {s, (u (sh t)).val} := by
              rw [← hrEq, hvr, hvn]
            have hm : p[1]'(by omega) ∈ ({s, (u (sh t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u (sh t)).val = (u (sh r1)).val :=
              (hm.resolve_left hp1Adj.1.symm).symm.trans (hj1.symm.trans (by rw [hsh1]))
            right
            have := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) (hu_inj huEq)
            rwa [hsh_dist t htk, hsh_dist r1 hr1k] at this
          · have hrl : (r.val + 1) % vs.length = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := ⟨(r.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨0, by omega⟩) (h2.symm.trans hvs0.symm))
            have hrLast : r.val = vs.length - 1 := by
              have hlt := r.isLt
              by_cases hc : r.val + 1 < vs.length
              · rw [Nat.mod_eq_of_lt hc] at hrl; omega
              · omega
            have hvsL : vs[r.val]'r.isLt = CR.deepRight a := by
              have hlenSum : vs.length = p.length + q.length := List.length_append
              rw [List.getElem_append_right (by omega)]
              have hidx : r.val - p.length = q.length - 1 := by omega
              simp only [hidx]; exact hqlast
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              rw [← hvs0]; congr 1
            have hpair : ({CR.deepRight a, s} : Finset (Fin D.m)) = {s, (u (sh t)).val} := by
              rw [← hrEq, hvsL, hvn]
            have hm : CR.deepRight a ∈ ({s, (u (sh t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u (sh t)).val = (u (sh 0)).val :=
              (hm.resolve_left (CR.core_adj_deepRight a).1.symm).symm.trans hF_dssA.2.symm
            left
            have := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) (hu_inj huEq)
            rwa [hsh_dist t htk, hsh_dist 0 (by omega)] at this
        · rintro (rfl | rfl)
          · refine ⟨⟨vs.length - 1, by omega⟩, ?_⟩
            have h0 : (vs.length - 1 + 1) % vs.length = 0 := by rw [show vs.length - 1 + 1 = vs.length by omega, Nat.mod_self]
            have hvs0 : vs[0]'(by omega) = s := by rw [List.getElem_append_left (by omega)]; exact ha.symm
            have hvsL : vs[vs.length - 1]'(by omega) = CR.deepRight a := by
              have hlenSum : vs.length = p.length + q.length := List.length_append
              rw [List.getElem_append_right (by omega)]
              have hidx : vs.length - 1 - p.length = q.length - 1 := by omega
              simp only [hidx]; exact hqlast
            have hvn : vs[(vs.length - 1 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              rw [← hvs0]; congr 1
            rw [hvsL, hvn, Finset.pair_comm]; congr 1
            simpa [sh] using hF_dssA.2.symm
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hvs0 : vs[0]'(by omega) = s := by rw [List.getElem_append_left (by omega)]; exact ha.symm
            have hvs1 : vs[1]'(by omega) = p[1]'(by omega) := List.getElem_append_left (by omega)
            have hvn : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = p[1]'(by omega) := by
              rw [← hvs1]; congr 1
            rw [hvs0, hvn, ← hj1, hsh1]
      dsimp only [cyc, edgeOfAdjacent]
      by_cases hm : ({s, (u (sh t)).val} : Finset (Fin D.m)) ∈ edgeSet
      · simp [hm, hmem_iff.mp hm]
      · simp only [hm, ↓reduceIte, zero_ne_one, false_iff]
        intro hor; exact hm (hmem_iff.mpr hor)
    -- Step around `s`'s star from `sh 0` to `sh (k - 1)`: `coeff (F (sh (m - 1))) = coeff (F (sh 0))`
    -- while `coeff (F (sh (k - 1))) = coeff (F (sh 0)) + 1`.
    have hstep_c (r : ℕ) (hr : r + 1 < k) :
        coeff (F (sh r)).val + coeff (F (sh (r + 1))).val =
          if r + 1 = r1 then 1 else 0 := by
      have hneF : (F (sh r)).val ≠ (F (sh (r + 1))).val := by
        intro hEq
        exact finRotate_ne_self_of_two_le (by omega) (sh r)
          ((F.injective (Subtype.ext hEq)).trans (hsh_succ r).symm).symm
      have hadd := filling_pair_add D hfill hneF (e := edgeOfAdjacent (u (sh (r + 1))).property)
        (by change ({s, (u (sh (r + 1))).val} : Finset (Fin D.m)) ⊆ (F (sh r)).val.val
            rw [hF_verts, hsh_succ]; simp [Finset.insert_subset_iff])
        (by change ({s, (u (sh (r + 1))).val} : Finset (Fin D.m)) ⊆ (F (sh (r + 1))).val.val
            rw [hF_verts]; simp [Finset.insert_subset_iff])
      change coeff (F (sh r)).val + coeff (F (sh (r + 1))).val =
        cyc (edgeOfAdjacent (u (sh (r + 1))).property) at hadd
      rw [hadd]
      by_cases hrr : r + 1 = r1
      · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 1 := by simp [hrr]
        rw [hite]; exact (hs_cyc_iff (r + 1) hr).mpr (Or.inr hrr)
      · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 0 := by simp [hrr]
        rw [hite]
        have hn1 : cyc (edgeOfAdjacent (u (sh (r + 1))).property) ≠ 1 := fun h => by
          rcases (hs_cyc_iff (r + 1) hr).mp h with h0 | h2 <;> omega
        dsimp only [cyc] at hn1 ⊢; split_ifs at hn1 ⊢ <;> first | rfl | contradiction
    have hconst1 : ∀ t < r1, coeff (F (sh t)).val = coeff (F (sh 0)).val := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hst := hstep_c r (by omega)
        simp only [show r + 1 ≠ r1 by omega, ↓reduceIte] at hst
        have hEq : coeff (F (sh r)).val = coeff (F (sh (r + 1))).val := by
          have := congrArg (· + coeff (F (sh (r + 1))).val) hst
          have h2 : coeff (F (sh (r + 1))).val + coeff (F (sh (r + 1))).val = 0 := CharTwo.add_self_eq_zero _
          rw [add_assoc, h2, add_zero, zero_add] at this; exact this
        rw [← hEq, ih (by omega)]
    have hconst2 : ∀ t, r1 ≤ t → t < k → coeff (F (sh t)).val = coeff (F (sh 0)).val + 1 := by
      intro t; induction t with
      | zero => intro h _; omega
      | succ r ih =>
        intro hr hlt
        have hst := hstep_c r hlt
        by_cases hrr : r + 1 = r1
        · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 1 := by simp [hrr]
          rw [hite] at hst
          rw [hconst1 r (by omega)] at hst
          have := congrArg (coeff (F (sh 0)).val + ·) hst
          have h2 : coeff (F (sh 0)).val + coeff (F (sh 0)).val = 0 := CharTwo.add_self_eq_zero _
          rw [← add_assoc, h2, zero_add] at this; exact this
        · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 0 := by simp [hrr]
          rw [hite] at hst
          have hEq : coeff (F (sh r)).val = coeff (F (sh (r + 1))).val := by
            have := congrArg (· + coeff (F (sh (r + 1))).val) hst
            have h2 : coeff (F (sh (r + 1))).val + coeff (F (sh (r + 1))).val = 0 := CharTwo.add_self_eq_zero _
            rw [add_assoc, h2, add_zero, zero_add] at this; exact this
          rw [← hEq, ih (by omega) (by omega)]
    -- Both `core (next a)` and `core (prev a)` are untouched by `vs`.
    have hNotVs (c : Fin CR.R) (hca : c ≠ a) (hcb : c ≠ b) : CR.core c ∉ vs := by
      intro hmem
      rcases List.mem_append.mp hmem with hxp | hxq
      · obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hxp
        by_cases h0 : i = 0
        · subst h0; exact hca (CR.core_inj (hiEq.symm.trans ha.symm))
        · by_cases hl : i = p.length - 1
          · subst hl; exact hcb (CR.core_inj (hiEq.symm.trans hb.symm))
          · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
              (CR.core_mem_deepShell c) (hiEq ▸ hInt i hi (by omega) (by omega))
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell c) (hqmem _ hxq)
    have hZeroNext : coeff (CR.dssFace a) = 0 := by
      have hNot := hNotVs (finRotate CR.R a)
        (finRotate_ne_self_of_two_le (by omega) a) (fun h => hcon.1 h.symm)
      exact hSh0 _ (CR.core_mem_shell _)
        (fun e hwe => by by_contra hne; exact hNot (List.mem_toFinset.mp (hcycSub e hne hwe)))
        (CR.dssFace a) (by rw [CR.dssFace_verts a]; simp)
    have hZeroPrev : coeff (CR.dssFace ((finRotate CR.R).symm a)) = 0 := by
      have hNot := hNotVs ((finRotate CR.R).symm a)
        (fun h => finRotate_ne_self_of_two_le (by omega) ((finRotate CR.R).symm a)
          (((finRotate CR.R).apply_symm_apply a).trans h.symm))
        (fun h => hcon.2 (((finRotate CR.R).eq_symm_apply.mp h.symm).symm))
      exact hSh0 _ (CR.core_mem_shell _)
        (fun e hwe => by by_contra hne; exact hNot (List.mem_toFinset.mp (hcycSub e hne hwe)))
        (CR.dssFace ((finRotate CR.R).symm a)) (by rw [CR.dssFace_verts]; simp)
    have h1 : coeff (F (sh 0)).val = 0 := by
      rw [← hconst1 (m - 1) (by omega), hF_dssP, hZeroPrev]
    have h2 : coeff (F (sh 0)).val + 1 = 0 := by
      rw [← hconst2 (k - 1) (by omega) (by omega), hF_dssA.1, hZeroNext]
    rw [h1, zero_add] at h2
    exact one_ne_zero h2

/-- Any simple pure-shell path bridging step `j` (`{core j, core (j+1)}`) MUST
pass through `CR.outerCoreApex j`, forcing `CR.outerCoreApex j ∈ pureShellSites D`. -/
theorem pureShell_path_step_contains_outerCoreApex
    {D : RadialStrictVoronoiCover 30 radius} (hConn : DeepGraphConnected D)
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (p : List (Fin D.m)) (hlen : 3 ≤ p.length) (hnodup : p.Nodup)
    (hEnds : ({p[0]'(by omega), p[p.length - 1]'(by omega)} : Finset (Fin D.m)) =
      {CR.core j, CR.core (finRotate CR.R j)})
    (hInt : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < p.length),
      VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) :
    CR.outerCoreApex j ∈ p ∧ CR.outerCoreApex j ∈ pureShellSites D := by
  have h4 := CR.hR4
  have hneCore : CR.core j ≠ CR.core (finRotate CR.R j) := (CR.core_adj_next j).1
  -- Orient `p'` from `core j` to `core (finRotate CR.R j)`
  have hRev : ∃ (p' : List (Fin D.m)) (hp'len : p'.length = p.length), p'.Nodup ∧
      (∀ x, x ∈ p' ↔ x ∈ p) ∧
      p'[0]'(by omega) = CR.core j ∧
      p'[p'.length - 1]'(by omega) = CR.core (finRotate CR.R j) ∧
      (∀ i (hi : i < p'.length), 0 < i → i < p'.length - 1 → p'[i]'hi ∈ pureShellSites D) ∧
      (∀ i (hi : i + 1 < p'.length), VoronoiAdjacent D.center (p'[i]'(by omega)) (p'[i + 1]'hi)) := by
    have hm0 : p[0]'(by omega) ∈ ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)) := by
      rw [← hEnds]; simp
    have hml : p[p.length - 1]'(by omega) ∈ ({CR.core j, CR.core (finRotate CR.R j)} : Finset (Fin D.m)) := by
      rw [← hEnds]; simp
    have h0neL : p[0]'(by omega) ≠ p[p.length - 1]'(by omega) := by
      intro h; have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h); dsimp only at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hml
    rcases hm0 with h0 | h0 <;> rcases hml with hl | hl
    · exact (h0neL (h0.trans hl.symm)).elim
    · exact ⟨p, rfl, hnodup, fun _ => Iff.rfl, h0, hl, hInt, hAdj⟩
    · refine ⟨p.reverse, List.length_reverse, List.nodup_reverse.mpr hnodup,
        fun _ => List.mem_reverse, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_reverse]; simpa using hl
      · rw [List.getElem_reverse]; simp [h0]
      · intro i hi h0i hli
        rw [List.getElem_reverse]
        have hlenR : p.reverse.length = p.length := List.length_reverse
        exact hInt (p.length - 1 - i) (by omega) (by omega) (by omega)
      · intro i hi
        rw [List.getElem_reverse, List.getElem_reverse]
        have hlenR : p.reverse.length = p.length := List.length_reverse
        have hidx : p.length - 1 - i = (p.length - 1 - (i + 1)) + 1 := by omega
        simp only [hidx]
        exact (hAdj (p.length - 1 - (i + 1)) (by omega)).symm
    · exact (h0neL (h0.trans hl.symm)).elim
  obtain ⟨p', hp'len, hp'nd, hp'mem, hp'0, hp'last, hp'Int, hp'Adj⟩ := hRev
  have hMain : CR.outerCoreApex j ∈ p' := by
    by_contra hNotIn
    let vs : List (Fin D.m) := CR.deepRight j :: p'
    have hvs_len : 3 ≤ vs.length := by simp [vs]; omega
    have hp'_shell : ∀ x ∈ p', x ∈ ShellSites D := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : i = 0
      · subst h0; rw [hp'0]; exact CR.core_mem_shell j
      · by_cases hl : i = p'.length - 1
        · subst hl; rw [hp'last]; exact CR.core_mem_shell _
        · exact (Finset.mem_filter.mp (hp'Int i hi (by omega) (by omega))).1
    have hvs_nd : vs.Nodup := List.nodup_cons.mpr
      ⟨fun hm => Finset.disjoint_left.mp (disjoint_shell_deep D) (hp'_shell _ hm) (CR.deepRight_mem j), hp'nd⟩
    have hvs_adj : ∀ t (ht : t < vs.length),
        VoronoiAdjacent D.center (vs[t]'ht) (vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : (1 : ℕ) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, List.getElem_cons_zero, h1, List.getElem_cons_succ, hp'0]
        exact (CR.core_adj_deepRight j).symm
      · by_cases htl : t + 1 = vs.length
        · have h0 : (t + 1) % vs.length = 0 := by rw [htl, Nat.mod_self]
          simp only [vs, h0, List.getElem_cons_zero]
          cases t with
          | zero => omega
          | succ m =>
            simp only [vs, List.getElem_cons_succ]
            have hm : m = p'.length - 1 := by simp [vs] at htl; omega
            simpa [hm, hp'last] using CR.core_next_adj_deepRight j
        · have hlt : t + 1 < vs.length := by omega
          have hm : (t + 1) % vs.length = t + 1 := Nat.mod_eq_of_lt hlt
          simp only [hm]
          cases t with
          | zero => omega
          | succ m =>
            simp only [vs, List.getElem_cons_succ]
            exact hp'Adj m (by simp [vs] at hlt; omega)
    obtain ⟨coeff, hfill, _, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun t =>
        {vs[t.val]'t.isLt, vs[(t.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    have hintCycle : ∀ e : Edge D.center, cyc e ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hxVs := List.mem_toFinset.mp (hcycSub e hne hx)
      simp only [vs, List.mem_cons] at hxVs
      rcases hxVs with rfl | hxp
      · exact DeepSites_subset_interior D (CR.deepRight_mem j)
      · exact ShellSites_subset_interior D (hp'_shell x hxp)
    obtain ⟨hBnd0, _, hSh0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    -- Inspect `CR.core j`'s full star `(u, F)`: `F (sh (k - 2)) = CR.outerCoreFace j`.
    let s := CR.core j
    have hsDS : s ∈ deepShellSites D := CR.core_mem_deepShell j
    have hsS : s ∈ ShellSites D := CR.core_mem_shell j
    have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D hsS
    have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI
    let k := siteDegree D s
    have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
    obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hsNb rfl
    obtain ⟨iStart, m, hm1, hmk, _, hIff⟩ :=
      deep_neighbors_contiguous_around_deepShell D hConn hsDS u F hcyc
    have hF_verts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
      rw [(hcyc i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hsNb (u i)).complete_faces, (hcyc i).1]
    have hstep_dir (i : Fin k) :
        directedEdges (positiveTriangle (F i).val) =
          {(s, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, s)} := by
      rw [(hcyc i).2, step_edges D.normalizedCover hsNb (u i), (hcyc i).1]
    have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
      intro a b hab
      have hF : F a = F b := by rw [(hcyc a).2, (hcyc b).2, Subtype.ext hab]
      exact F.injective hF
    let sh (t : ℕ) : Fin k := (finRotate k)^[t] iStart
    have hsh_dist (t : ℕ) (ht : t < k) : ((sh t).val + k - iStart.val) % k = t :=
      cyclic_dist_rotate iStart t ht
    have hsh_deep (t : ℕ) (ht : t < k) : (u (sh t)).val ∈ DeepSites D ↔ t < m := by
      rw [hIff (sh t), hsh_dist t ht]
    have hsh_succ (t : ℕ) : finRotate k (sh t) = sh (t + 1) :=
      (Function.iterate_succ_apply' (finRotate k) t iStart).symm
    -- Identify `F (sh (k - 1)) = dssFace j`, `u (sh (k - 1)) = core (j+1)`, `u iStart = deepRight j`,
    -- `F (sh (k - 2)) = outerCoreFace j`, `u (sh (k - 2)) = outerCoreApex j`, and `F (sh (m - 1)) = dssFace (prev j)`.
    have hF_dssJ : (F (sh (k - 1))).val = CR.dssFace j ∧
        (u (sh (k - 1))).val = CR.core (finRotate CR.R j) ∧
        (u iStart).val = CR.deepRight j := by
      let fA := CR.dssFace j
      have hsfA : s ∈ fA.val := by rw [CR.dssFace_verts j]; simp [s]
      let iA := F.symm ⟨fA, hsfA⟩
      have hiA : (F iA).val = fA := congrArg Subtype.val (F.apply_symm_apply ⟨fA, hsfA⟩)
      have hdirA : (s, CR.core (finRotate CR.R j)) ∈ directedEdges (positiveTriangle (F iA).val) := by
        rw [hiA]; exact CR.dssFace_dir j
      rw [hstep_dir iA] at hdirA
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdirA
      have huA : (u iA).val = CR.core (finRotate CR.R j) := by
        rcases hdirA with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h.symm
        · exact ((u iA).property.1 h1).elim
        · exact ((u (finRotate k iA)).property.1 h1).elim
      have huA_rot : (u (finRotate k iA)).val = CR.deepRight j := by
        have hm : (u (finRotate k iA)).val ∈ fA.val := by rw [← hiA, hF_verts iA]; simp
        rw [CR.dssFace_verts j] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exact ((u (finRotate k iA)).property.1 h.symm).elim
        · exfalso; rw [← huA] at h
          exact finRotate_ne_self_of_two_le (by omega) iA (hu_inj h)
      let rA := (iA.val + k - iStart.val) % k
      have hrAk : rA < k := Nat.mod_lt _ (by omega)
      have hshA : sh rA = iA := by
        apply Fin.ext; dsimp [sh, rA]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := iA.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (iA.val + k - iStart.val) = iA.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hrA_ge : m ≤ rA := by
        by_contra hlt
        exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _)
          (huA ▸ hshA ▸ (hsh_deep rA hrAk).mpr (Nat.lt_of_not_le hlt))
      have hrA_eq : rA = k - 1 := by
        by_contra hne
        have hD' : (u (sh (rA + 1))).val ∈ DeepSites D := by
          rw [← hsh_succ rA, hshA, huA_rot]; exact CR.deepRight_mem j
        have := (hsh_deep (rA + 1) (by omega)).mp hD'
        omega
      have hiA_eq : iA = sh (k - 1) := by rw [← hshA, hrA_eq]
      have hrot_eq : finRotate k iA = iStart := by
        rw [hiA_eq, hsh_succ, show k - 1 + 1 = k by omega]; exact finRotate_iterate_self iStart
      exact ⟨hiA_eq ▸ hiA, hiA_eq ▸ huA, hrot_eq ▸ huA_rot⟩
    have hF_outer : (F (sh (k - 2))).val = CR.outerCoreFace j ∧
        (u (sh (k - 2))).val = CR.outerCoreApex j := by
      have hrot : finRotate k (sh (k - 2)) = sh (k - 1) := by
        rw [hsh_succ, show k - 2 + 1 = k - 1 by omega]
      have hdir : (CR.core (finRotate CR.R j), s) ∈ directedEdges (positiveTriangle (F (sh (k - 2))).val) := by
        rw [hstep_dir, hrot, hF_dssJ.2.1]; simp
      have hEq := directed_edge_unique D.normalizedCover _ _ (CR.core (finRotate CR.R j), s)
        hdir (CR.outerCoreFace_spec j).2.2.2
      have hv : (u (sh (k - 2))).val ∈ (CR.outerCoreFace j).val := by
        rw [← hEq, hF_verts]; simp
      have hap := CR.outerCoreApex_spec j
      rw [hap.2.2.2] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have huAp : (u (sh (k - 2))).val = CR.outerCoreApex j := by
        rcases hv with h | h | h
        · exact h
        · exfalso; rw [← hF_dssJ.2.1] at h
          have := finRotate_ne_self_of_two_le (by omega) (sh (k - 2))
          rw [hrot] at this; exact this (hu_inj h).symm
        · exact ((u (sh (k - 2))).property.1 h.symm).elim
      exact ⟨hEq, huAp⟩
    have hF_dssP : (F (sh (m - 1))).val = CR.dssFace ((finRotate CR.R).symm j) := by
      let jPrev := (finRotate CR.R).symm j
      let fP := CR.dssFace jPrev
      have hrotP : finRotate CR.R jPrev = j := (finRotate CR.R).apply_symm_apply j
      have hsfP : s ∈ fP.val := by rw [CR.dssFace_verts jPrev, hrotP]; simp [s]
      let iP := F.symm ⟨fP, hsfP⟩
      have hiP : (F iP).val = fP := congrArg Subtype.val (F.apply_symm_apply ⟨fP, hsfP⟩)
      have hdirP : (CR.core jPrev, s) ∈ directedEdges (positiveTriangle (F iP).val) := by
        rw [hiP]; simpa [s, hrotP] using CR.dssFace_dir jPrev
      rw [hstep_dir iP] at hdirP
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdirP
      have huP_rot : (u (finRotate k iP)).val = CR.core jPrev := by
        rcases hdirP with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ((u iP).property.1 h2).elim
        · exact ((u (finRotate k iP)).property.1 h2).elim
        · exact h1.symm
      have huP : (u iP).val = CR.deepRight jPrev := by
        have hm : (u iP).val ∈ fP.val := by rw [← hiP, hF_verts iP]; simp
        rw [CR.dssFace_verts jPrev, hrotP] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exfalso; rw [← huP_rot] at h
          exact finRotate_ne_self_of_two_le (by omega) iP (hu_inj h).symm
        · exact ((u iP).property.1 h.symm).elim
      let rP := (iP.val + k - iStart.val) % k
      have hrPk : rP < k := Nat.mod_lt _ (by omega)
      have hshP : sh rP = iP := by
        apply Fin.ext; dsimp [sh, rP]; rw [finRotate_iterate_val]
        have h1 := iStart.isLt; have h2 := iP.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show iStart.val + (iP.val + k - iStart.val) = iP.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hrP_lt : rP < m := (hsh_deep rP hrPk).mp (by rw [hshP, huP]; exact CR.deepRight_mem jPrev)
      have hrP_eq : rP = m - 1 := by
        by_contra hne
        have hD' : (u (finRotate k iP)).val ∈ DeepSites D := by
          rw [← hshP, hsh_succ rP]; exact (hsh_deep (rP + 1) (by omega)).mpr (by omega)
        exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell jPrev) (huP_rot ▸ hD')
      rw [← hrP_eq, hshP, hiP]
    -- Locate `p'[1] = u (sh r1)`: since `p'[1] ∈ pureShellSites D` and `p'[1] ≠ outerCoreApex j`,
    -- we have `m ≤ r1 < k - 2`.
    have hp1Adj : VoronoiAdjacent D.center s (p'[1]'(by omega)) := by
      simpa [s, hp'0] using hp'Adj 0 (by omega)
    have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center s := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property
      · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; exact le_rfl
    obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp (hu_img.symm ▸ mem_neighbors.mpr hp1Adj)
    let r1 := (j1.val + k - iStart.val) % k
    have hr1k : r1 < k := Nat.mod_lt _ (by omega)
    have hsh1 : sh r1 = j1 := by
      apply Fin.ext; dsimp [sh, r1]; rw [finRotate_iterate_val]
      have h1 := iStart.isLt; have h2 := j1.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iStart.val + (j1.val + k - iStart.val) = j1.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hp1Pure : p'[1]'(by omega) ∈ pureShellSites D := hp'Int 1 (by omega) (by omega) (by omega)
    have hr1_ge : m ≤ r1 := by
      by_contra hlt
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hp1Pure).1
        (hj1 ▸ hsh1 ▸ (hsh_deep r1 hr1k).mpr (Nat.lt_of_not_le hlt))
    have hr1_ne_k1 : r1 ≠ k - 1 := by
      intro h
      have hEq : p'[1]'(by omega) = CR.core (finRotate CR.R j) := by rw [← hj1, ← hsh1, h, hF_dssJ.2.1]
      exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (CR.core_mem_deepShell _) (hEq ▸ hp1Pure)
    have hr1_ne_k2 : r1 ≠ k - 2 := by
      intro h
      have hEq : CR.outerCoreApex j = p'[1]'(by omega) := by rw [← hF_outer.2, ← h, hsh1, hj1]
      exact hNotIn (hEq ▸ List.getElem_mem (by omega))
    have hr1_lt : r1 < k - 2 := by omega
    -- Cycle edges incident to `s` are ONLY `sh 0` (`deepRight j`) and `sh r1` (`p'[1]`)
    have hs_cyc_iff (t : ℕ) (htk : t < k) :
        cyc (edgeOfAdjacent (u (sh t)).property) = 1 ↔ t = 0 ∨ t = r1 := by
      have hmem_iff : ({s, (u (sh t)).val} : Finset (Fin D.m)) ∈ edgeSet ↔ t = 0 ∨ t = r1 := by
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hrEq⟩
          have hsIn : s ∈ ({vs[r.val]'r.isLt,
              vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
            rw [hrEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsIn
          have hvs1 : vs[1]'(by omega) = s := by simp [vs, hp'0, s]
          rcases hsIn with h1 | h2
          · have hr1' : r.val = 1 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := r) (a₂ := ⟨1, by omega⟩) (h1.symm.trans hvs1.symm))
            have h2mod : (r.val + 1) % vs.length = 2 := by rw [hr1']; exact Nat.mod_eq_of_lt (by omega)
            have hvs2 : vs[2]'(by omega) = p'[1]'(by omega) := by simp [vs]
            have hvr : vs[r.val]'r.isLt = s := by rw [← hvs1]; congr 1
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = p'[1]'(by omega) := by
              rw [← hvs2]; congr 1
            have hpair : ({s, p'[1]'(by omega)} : Finset (Fin D.m)) = {s, (u (sh t)).val} := by
              rw [← hrEq, hvr, hvn]
            have hm : p'[1]'(by omega) ∈ ({s, (u (sh t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u (sh t)).val = (u (sh r1)).val :=
              (hm.resolve_left hp1Adj.1.symm).symm.trans (hj1.symm.trans (by rw [hsh1]))
            right
            have := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) (hu_inj huEq)
            rwa [hsh_dist t htk, hsh_dist r1 hr1k] at this
          · have hr1' : (r.val + 1) % vs.length = 1 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := ⟨(r.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨1, by omega⟩) (h2.symm.trans hvs1.symm))
            have hr0 : r.val = 0 := by
              have hlt := r.isLt
              by_cases hc : r.val + 1 < vs.length
              · rw [Nat.mod_eq_of_lt hc] at hr1'; omega
              · have : r.val + 1 = vs.length := by omega
                rw [this, Nat.mod_self] at hr1'; omega
            have hvs0' : vs[0]'(by omega) = CR.deepRight j := rfl
            have hvr : vs[r.val]'r.isLt = CR.deepRight j := by rw [← hvs0']; congr 1
            have hvn : vs[(r.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              rw [← hvs1]; congr 1
            have hpair : ({CR.deepRight j, s} : Finset (Fin D.m)) = {s, (u (sh t)).val} := by
              rw [← hrEq, hvr, hvn]
            have hm : CR.deepRight j ∈ ({s, (u (sh t)).val} : Finset (Fin D.m)) := by rw [← hpair]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have huEq : (u (sh t)).val = (u (sh 0)).val :=
              (hm.resolve_left (CR.core_adj_deepRight j).1.symm).symm.trans hF_dssJ.2.2.symm
            left
            have := congrArg (fun x : Fin k => (x.val + k - iStart.val) % k) (hu_inj huEq)
            rwa [hsh_dist t htk, hsh_dist 0 (by omega)] at this
        · rintro (rfl | rfl)
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hvs0' : vs[0]'(by omega) = CR.deepRight j := rfl
            have hvs1' : vs[1]'(by omega) = s := by simp [vs, hp'0, s]
            have hvn : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = s := by
              rw [← hvs1']; congr 1
            rw [hvs0', hvn, Finset.pair_comm]; congr 1
            simpa [sh] using hF_dssJ.2.2.symm
          · refine ⟨⟨1, by omega⟩, ?_⟩
            have h2 : (1 + 1) % vs.length = 2 := Nat.mod_eq_of_lt (by omega)
            have hvs1' : vs[1]'(by omega) = s := by simp [vs, hp'0, s]
            have hvs2' : vs[2]'(by omega) = p'[1]'(by omega) := rfl
            have hvn : vs[(1 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = p'[1]'(by omega) := by
              rw [← hvs2']; congr 1
            rw [hvs1', hvn, ← hj1, hsh1]
      dsimp only [cyc, edgeOfAdjacent]
      by_cases hm : ({s, (u (sh t)).val} : Finset (Fin D.m)) ∈ edgeSet
      · simp [hm, hmem_iff.mp hm]
      · simp only [hm, ↓reduceIte, zero_ne_one, false_iff]
        intro hor; exact hm (hmem_iff.mpr hor)
    have hstep_c (r : ℕ) (hr : r + 1 < k) :
        coeff (F (sh r)).val + coeff (F (sh (r + 1))).val = if r + 1 = r1 then 1 else 0 := by
      have hneF : (F (sh r)).val ≠ (F (sh (r + 1))).val := by
        intro hEq
        exact finRotate_ne_self_of_two_le (by omega) (sh r)
          ((F.injective (Subtype.ext hEq)).trans (hsh_succ r).symm).symm
      have hadd := filling_pair_add D hfill hneF (e := edgeOfAdjacent (u (sh (r + 1))).property)
        (by change ({s, (u (sh (r + 1))).val} : Finset (Fin D.m)) ⊆ (F (sh r)).val.val
            rw [hF_verts, hsh_succ]; simp [Finset.insert_subset_iff])
        (by change ({s, (u (sh (r + 1))).val} : Finset (Fin D.m)) ⊆ (F (sh (r + 1))).val.val
            rw [hF_verts]; simp [Finset.insert_subset_iff])
      change coeff (F (sh r)).val + coeff (F (sh (r + 1))).val =
        cyc (edgeOfAdjacent (u (sh (r + 1))).property) at hadd
      rw [hadd]
      by_cases hrr : r + 1 = r1
      · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 1 := by simp [hrr]
        rw [hite]; exact (hs_cyc_iff (r + 1) hr).mpr (Or.inr hrr)
      · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 0 := by simp [hrr]
        rw [hite]
        have hn1 : cyc (edgeOfAdjacent (u (sh (r + 1))).property) ≠ 1 := fun h => by
          rcases (hs_cyc_iff (r + 1) hr).mp h with h0 | h2 <;> omega
        dsimp only [cyc] at hn1 ⊢; split_ifs at hn1 ⊢ <;> first | rfl | contradiction
    have hconst1 : ∀ t < r1, coeff (F (sh t)).val = coeff (F (sh 0)).val := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hst := hstep_c r (by omega)
        simp only [show r + 1 ≠ r1 by omega, ↓reduceIte] at hst
        have hEq : coeff (F (sh r)).val = coeff (F (sh (r + 1))).val := by
          have := congrArg (· + coeff (F (sh (r + 1))).val) hst
          have h2 : coeff (F (sh (r + 1))).val + coeff (F (sh (r + 1))).val = 0 := CharTwo.add_self_eq_zero _
          rw [add_assoc, h2, add_zero, zero_add] at this; exact this
        rw [← hEq, ih (by omega)]
    have hconst2 : ∀ t, r1 ≤ t → t < k → coeff (F (sh t)).val = coeff (F (sh 0)).val + 1 := by
      intro t; induction t with
      | zero => intro h _; omega
      | succ r ih =>
        intro hr hlt
        have hst := hstep_c r hlt
        by_cases hrr : r + 1 = r1
        · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 1 := by simp [hrr]
          rw [hite] at hst
          rw [hconst1 r (by omega)] at hst
          have := congrArg (coeff (F (sh 0)).val + ·) hst
          have h2 : coeff (F (sh 0)).val + coeff (F (sh 0)).val = 0 := CharTwo.add_self_eq_zero _
          rw [← add_assoc, h2, zero_add] at this; exact this
        · have hite : (if r + 1 = r1 then (1 : ZMod 2) else 0) = 0 := by simp [hrr]
          rw [hite] at hst
          have hEq : coeff (F (sh r)).val = coeff (F (sh (r + 1))).val := by
            have := congrArg (· + coeff (F (sh (r + 1))).val) hst
            have h2 : coeff (F (sh (r + 1))).val + coeff (F (sh (r + 1))).val = 0 := CharTwo.add_self_eq_zero _
            rw [add_assoc, h2, add_zero, zero_add] at this; exact this
          rw [← hEq, ih (by omega) (by omega)]
    -- `core (prev j) ∉ vs`, so `coeff (dssFace (prev j)) = 0`, forcing `coeff (outerCoreFace j) = 1`.
    have hPrevNotVs : CR.core ((finRotate CR.R).symm j) ∉ vs := by
      simp only [vs, List.mem_cons, not_or]
      refine ⟨fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) (h ▸ CR.deepRight_mem j), fun hm => ?_⟩
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hm
      by_cases h0 : i = 0
      · subst h0
        have := CR.core_inj (hiEq.symm.trans hp'0)
        exact finRotate_ne_self_of_two_le (by omega) ((finRotate CR.R).symm j)
          (((finRotate CR.R).apply_symm_apply j).trans this.symm)
      · by_cases hl : i = p'.length - 1
        · subst hl
          have := CR.core_inj (hiEq.symm.trans hp'last)
          have h2 : finRotate CR.R (finRotate CR.R ((finRotate CR.R).symm j)) = (finRotate CR.R).symm j := by
            rw [(finRotate CR.R).apply_symm_apply j]; exact this.symm
          exact finRotate_two_ne_self_of_three_le (by omega) ((finRotate CR.R).symm j) h2
        · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (CR.core_mem_deepShell _) (hiEq ▸ hp'Int i hi (by omega) (by omega))
    have hZeroPrev : coeff (CR.dssFace ((finRotate CR.R).symm j)) = 0 :=
      hSh0 _ (CR.core_mem_shell _)
        (fun e hwe => by by_contra hne; exact hPrevNotVs (List.mem_toFinset.mp (hcycSub e hne hwe)))
        (CR.dssFace ((finRotate CR.R).symm j)) (by rw [CR.dssFace_verts]; simp)
    have hOuterOne : coeff (CR.outerCoreFace j) = 1 := by
      rw [← hF_outer.1, hconst2 (k - 2) (by omega) (by omega), ← hconst1 (m - 1) (by omega),
        hF_dssP, hZeroPrev, zero_add]
    -- Yet `outerCoreApex j ∉ vs` and `outerCoreApex j ∉ DeepSites D`, forcing `coeff (outerCoreFace j) = 0`.
    have hApNotDeep := CR.outerCoreApex_not_deep hConn j
    have hApNotVs : CR.outerCoreApex j ∉ vs := by
      simp only [vs, List.mem_cons, not_or]
      exact ⟨fun h => hApNotDeep (h ▸ CR.deepRight_mem j), hNotIn⟩
    have hOuterZero : coeff (CR.outerCoreFace j) = 0 := by
      rcases site_trichotomy D (CR.outerCoreApex j) with hB | hS | hD
      · exact hBnd0 _ _ hB (CR.outerCoreApex_spec j).1
      · exact hSh0 _ hS
          (fun e hwe => by by_contra hne; exact hApNotVs (List.mem_toFinset.mp (hcycSub e hne hwe)))
          _ (CR.outerCoreApex_spec j).1
      · exact (hApNotDeep hD).elim
    exact one_ne_zero (hOuterOne.symm.trans hOuterZero)
  have hInP : CR.outerCoreApex j ∈ p := (hp'mem _).mp hMain
  obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hMain
  have hne0 : i ≠ 0 := fun h0 => by
    subst h0; exact (CR.outerCoreApex_spec j).2.1 (hiEq.symm.trans hp'0)
  have hneL : i ≠ p'.length - 1 := fun hl => by
    subst hl; exact (CR.outerCoreApex_spec j).2.2.1 (hiEq.symm.trans hp'last)
  exact ⟨hInP, hiEq ▸ hp'Int i hi (by omega) (by omega)⟩

/-- Outer core apices lying in `pureShellSites D` are pairwise distinct across `Fin CR.R`. -/
theorem outerCoreApex_distinct_on_pureShell {D : RadialStrictVoronoiCover 30 radius}
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D) {j₁ j₂ : Fin CR.R}
    (hp : CR.outerCoreApex j₁ ∈ pureShellSites D)
    (heq : CR.outerCoreApex j₁ = CR.outerCoreApex j₂) : j₁ = j₂ := by
  have h4 := CR.hR4
  set w := CR.outerCoreApex j₁
  have hsp1 := CR.outerCoreApex_spec j₁
  have hsp2 := CR.outerCoreApex_spec j₂
  have hf1 := CR.outerCoreFace_spec j₁
  have hf2 := CR.outerCoreFace_spec j₂
  let u1 := CR.core j₁; let v1 := CR.core (finRotate CR.R j₁)
  let u2 := CR.core j₂; let v2 := CR.core (finRotate CR.R j₂)
  let T : Finset (Fin D.m) := {u1, v1, u2, v2}
  have hTsub : T ⊆ deepShellSites D := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact CR.core_mem_deepShell _
  have hTadj (z : Fin D.m) (hz : z ∈ T) : VoronoiAdjacent D.center z w := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact adjacent_of_face D (CR.outerCoreFace j₁) hsp1.2.1.symm hf1.2.1 hsp1.1
    · exact adjacent_of_face D (CR.outerCoreFace j₁) hsp1.2.2.1.symm hf1.2.2.1 hsp1.1
    · exact adjacent_of_face D (CR.outerCoreFace j₂) (heq ▸ hsp2.2.1.symm) hf2.2.1 (heq ▸ hsp2.1)
    · exact adjacent_of_face D (CR.outerCoreFace j₂) (heq ▸ hsp2.2.2.1.symm) hf2.2.2.1 (heq ▸ hsp2.1)
  have hle2 := core_consecutive_clique_card_le_two CR hTsub fun x hx y hy hxy => by
    have hxw := hTadj x hx; have hwy := (hTadj y hy).symm
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp) hnd
      (hTsub hx) (hTsub hy)
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hp)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have h12 : u1 ≠ v1 := (CR.core_adj_next j₁).1
  have h34 : u2 ≠ v2 := (CR.core_adj_next j₂).1
  have hsub1 : ({u1, v1} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
  have hsub2 : ({u2, v2} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
  have hT1 : ({u1, v1} : Finset (Fin D.m)) = T :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair h12]; exact hle2)
  have hpair : ({u1, v1} : Finset (Fin D.m)) = {u2, v2} :=
    (Finset.eq_of_subset_of_card_le (hT1 ▸ hsub2) (by rw [Finset.card_pair h34, Finset.card_pair h12])).symm
  exact core_step_unique_of_pair CR hpair

/-! ## Section 2: Excised Core-Block Cover, 3-Way Face Partition & Outer-Fan Walk -/

/-- The surviving interior vertex set `DeepSites D ∪ E.survivingShell`. -/
def excisedInteriorSites {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  DeepSites D ∪ E.survivingShell

theorem excisedInteriorSites_eq_sdiff {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    excisedInteriorSites E = D.interiorSites \ E.excisedLeafSites := by
  unfold excisedInteriorSites K4ExcisedComplex.survivingShell
  rw [← shell_union_deep_eq_interior D]
  have hSub : E.excisedLeafSites ⊆ ShellSites D := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact E.leaves_subset_shell i hi
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hxD | ⟨hxS, hxNL⟩)
    · exact ⟨Or.inr hxD, fun hxL =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) (hSub hxL) hxD⟩
    · exact ⟨Or.inl hxS, hxNL⟩
  · rintro ⟨hxS | hxD, hxNL⟩
    · exact Or.inr ⟨hxS, hxNL⟩
    · exact Or.inl hxD

theorem excisedInteriorSites_subset_interior {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    excisedInteriorSites E ⊆ D.interiorSites := by
  rw [excisedInteriorSites_eq_sdiff]; exact Finset.sdiff_subset

theorem excisedInteriorSites_inter_shell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    excisedInteriorSites E ∩ shellSites D.center =
      E.survivingShell := by
  have hS : D.interiorSites ∩ shellSites D.center =
      ShellSites D := Finset.inter_eq_right.mpr (ShellSites_subset_interior D)
  ext x
  simp only [excisedInteriorSites, K4ExcisedComplex.survivingShell, Finset.mem_inter,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxD | ⟨hxS, hxNL⟩, hxSh⟩
    · exfalso
      have hxS : x ∈ ShellSites D := by
        rw [← hS]; exact Finset.mem_inter.mpr ⟨DeepSites_subset_interior D hxD, hxSh⟩
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) hxS hxD
    · exact ⟨hxS, hxNL⟩
  · rintro ⟨hxS, hxNL⟩
    have hxSh : x ∈ shellSites D.center := by
      rw [← hS] at hxS; exact (Finset.mem_inter.mp hxS).2
    exact ⟨Or.inr ⟨hxS, hxNL⟩, hxSh⟩

theorem excisedInteriorSites_card {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    (excisedInteriorSites E).card = deepCount D + E.survivingShell.card := by
  unfold excisedInteriorSites
  have hdisj : Disjoint (DeepSites D) E.survivingShell :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset (disjoint_shell_deep D).symm
  rw [Finset.card_union_of_disjoint hdisj, DeepSites_card]

theorem excisedLeafSites_subset_shell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    E.excisedLeafSites ⊆ ShellSites D := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact E.leaves_subset_shell i hi

theorem survivingShell_card_add_leaves {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    E.survivingShell.card + E.excisedLeafSites.card = shellCount D := by
  unfold K4ExcisedComplex.survivingShell
  rw [Finset.card_sdiff_add_card_eq_card (excisedLeafSites_subset_shell E), ShellSites_card]

/-- Optional surviving-shell parent site of an attached-leaf excision block. -/
def blockLeafParent {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Option (Fin D.m)
  | .leaf4 lf _ => some lf.p
  | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => some padV.1
  | _ => none

/-- Surviving pure-shell sites after leaf excision. -/
def survivingPureShell (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  pureShellSites D ∩ E.survivingShell

/-- Surviving single-pocket sites (isolated vertices in `survivingPureShell D E`). -/
def survivingSinglePocketSites (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  (survivingPureShell D E).filter fun v =>
    ∀ w ∈ survivingPureShell D E, ¬ VoronoiAdjacent D.center v w

/-- Surviving double-pocket edges (isolated edges in `survivingPureShell D E`). -/
def survivingDoublePocketEdges (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Finset (Fin D.m)) :=
  (voronoiEdges D.center).filter fun e =>
    ∃ u v : Fin D.m, u ∈ survivingPureShell D E ∧ v ∈ survivingPureShell D E ∧ u ≠ v ∧
      e = {u, v} ∧
      neighbors D.center u ∩ survivingPureShell D E = {v} ∧
      neighbors D.center v ∩ survivingPureShell D E = {u}

/-- Surviving double-pocket sites (endpoints of `survivingDoublePocketEdges D E`). -/
def survivingDoublePocketSites (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  (survivingDoublePocketEdges D E).biUnion id

def survivingSinglePocketCount (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : ℕ :=
  (survivingSinglePocketSites D E).card

def survivingDoublePocketCount (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : ℕ :=
  (survivingDoublePocketEdges D E).card

/-- Surviving-pocket specialization of `K4PocketGuardsAt`. -/
abbrev K4ExcisedPocketGuards (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (cert : K4SliceCert) : Prop :=
  K4PocketGuardsAt D cert (survivingSinglePocketCount D E) (survivingDoublePocketCount D E)

/-- Guarded additive-identity pocket reduction (zero `Nat.sub`). -/
inductive K4PocketReduction (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) : Prop where
  | noLeaf
      (hs : survivingSinglePocketCount D E = singlePocketCount D)
      (hd2 : survivingDoublePocketCount D E = doublePocketCount D)
  | ordinaryLeaf
      (hs : survivingSinglePocketCount D E + 1 = singlePocketCount D)
      (hd2 : survivingDoublePocketCount D E = doublePocketCount D)
      (hd2_zero : doublePocketCount D = 0)
  | embeddedLeaf
      (hs : survivingSinglePocketCount D E = singlePocketCount D + 1)
      (hd2_raw : doublePocketCount D = 1)
      (hd2_surv : survivingDoublePocketCount D E = 0)

/-- Physical face-incidence well-formedness for a `cut_mult = 4` ear-adjacent
leaf block (`K4ExcisionBlock.leaf4Cm4`); vacuously `True` on all other 5 block
variants (`.ordinary`, `.singleEar`, `.forwardQuad`, `.backwardQuad`, `.leaf4`). -/
def Leaf4Cm4WellFormed {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (i : Fin B0) : Prop :=
  match E.blocks i with
  | .leaf4Cm4 kStart _ leafSite _ padV _ _ _ _ _ excFaces =>
      let o0 := D.boundary.owner kStart
      let o1 := D.boundary.owner (ownerStep D 1 kStart)
      let o2 := D.boundary.owner (ownerStep D 2 kStart)
      let o3 := D.boundary.owner (ownerStep D 3 kStart)
      excFaces.card = 5 ∧
      leafSite ∈ pureShellSites D ∧
      padV.1 ∈ E.survivingShell ∧
      padV.2.1 = o0 ∧ padV.2.2 = o3 ∧
      incidentFaces D leafSite ⊆ excFaces ∧
      (∀ f ∈ excFaces, f.val ∩ BoundarySites D ⊆ {o0, o1, o2, o3}) ∧
      (∀ f ∈ excFaces, f.val ∩ E.survivingShell ⊆ {padV.1}) ∧
      (∀ f ∈ excFaces, Disjoint f.val (DeepSites D)) ∧
      (∀ s ∈ E.survivingShell, ¬ VoronoiAdjacent D.center o1 s ∧ ¬ VoronoiAdjacent D.center o2 s) ∧
      (∃ fStart fEnd : D.Face, fStart ∈ excFaces ∧ fEnd ∈ excFaces ∧
        fStart.val = {padV.1, o0, leafSite} ∧
        fEnd.val = {leafSite, o3, padV.1} ∧
        (padV.1, o0) ∈ directedEdges (positiveTriangle fStart) ∧
        (o3, padV.1) ∈ directedEdges (positiveTriangle fEnd) ∧
        ∀ f ∈ excFaces, padV.1 ∈ f.val → f = fStart ∨ f = fEnd)
  | _ => True

/-- Exact minimal geometric well-formedness contract for an excised complex
`E: K4ExcisedComplex D cert.B0` relative to `cert`:
- Every `OOO` ear/quad face has been excised (`no_surviving_ooo`).
- Any `.leaf4Cm4` block satisfies `Leaf4Cm4WellFormed`.
- Block counts match `(cert.e1, cert.e2, cert.a)`, with at most one excised
  leaf per surviving shell parent.
- The last 3 clauses are **vacuously true** whenever `cert.a = 0`. -/
structure K4ExcisedWellFormed (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0) : Prop where
  no_surviving_ooo : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D)
  leaf4Cm4_wf : ∀ i : Fin cert.B0, Leaf4Cm4WellFormed E i
  ear1_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true).card = cert.e1
  quad2_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card = cert.e2
  leaf_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = cert.a
  leaf_per_site_le_one : ∀ s ∈ E.survivingShell,
    (Finset.univ.filter fun i : Fin cert.B0 => blockLeafParent (E.blocks i) = some s).card ≤ 1
  a_pos_no_double_leaf : cert.a ≠ 0 →
    ∀ i : Fin cert.B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E
  a_pos_gThr_surv : cert.a ≠ 0 → 2 ≤ cert.gThrPrice →
    ∃ s ∈ E.survivingShell, cert.gThrPrice ≤ fanDegree D s

theorem leaf_per_site_le_one_of_leaf_count_le_one {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hLe : (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true).card ≤ 1) :
    ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun i : Fin B0 => blockLeafParent (E.blocks i) = some s).card ≤ 1 := by
  intro s _
  refine (Finset.card_le_card ?_).trans hLe
  intro i hi
  have hp := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp ⊢

/-- Simplified constructor of `K4ExcisedWellFormed` for any `cert.a = 0` excised
complex (all `.leaf4Cm4` and `a ≠ 0` clauses are discharged automatically). -/
theorem K4ExcisedWellFormed.ofA0 {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (ha0 : cert.a = 0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hE1 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isSingleEarBlock (E.blocks i) = true).card = cert.e1)
    (hE2 : (Finset.univ.filter fun i : Fin cert.B0 =>
      isQuadBlock (E.blocks i) = true).card = cert.e2)
    (hNoLeaf : (Finset.univ.filter fun i : Fin cert.B0 =>
      isLeafBlock (E.blocks i) = true).card = 0) :
    K4ExcisedWellFormed D cert E where
  no_surviving_ooo := hNoOOO
  leaf4Cm4_wf := fun i => by
    have hnot : isLeafBlock (E.blocks i) ≠ true := fun h => by
      have hm : i ∈ Finset.univ.filter fun j : Fin cert.B0 => isLeafBlock (E.blocks j) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      have hpos := Finset.card_pos.mpr ⟨i, hm⟩
      omega
    unfold Leaf4Cm4WellFormed
    cases hblk : E.blocks i <;> simp [isLeafBlock, hblk] at hnot ⊢
  ear1_count := hE1
  quad2_count := hE2
  leaf_count := hNoLeaf.trans ha0.symm
  leaf_per_site_le_one := leaf_per_site_le_one_of_leaf_count_le_one E (by omega)
  a_pos_no_double_leaf := fun h => (h ha0).elim
  a_pos_gThr_surv := fun h => (h ha0).elim

/-- Excised generalization of `CoreBlockCover`: the 2-connected root block
`originalBlock root` equals `excisedInteriorSites E = DeepSites D ∪ E.survivingShell`.
Covers both `a = 0` (`originalBlock root = D.interiorSites`) and `a = 1`
(where the excised degree-4 leaf has interior degree 1 and lies outside `originalBlock root`). -/
structure ExcisedCoreBlockCover (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) where
  root : InteriorVertex D.center
  root_deep : root.val ∈ DeepSites D
  block_eq : originalBlock root = excisedInteriorSites E

def ExcisedCoreBlockCover.ofCoreBlockCover {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} {E : K4ExcisedComplex D B0}
    (hCore : CoreBlockCover D) (hNoLeaf : E.excisedLeafSites = ∅) :
    ExcisedCoreBlockCover D E where
  root := hCore.root
  root_deep := hCore.root_deep
  block_eq := by
    rw [hCore.block_eq_interior, excisedInteriorSites_eq_sdiff, hNoLeaf, Finset.sdiff_empty]

/-! ### Basic Cyclic Excision-Block Invariants -/

theorem ownerStep_ne_of_lt_four {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    ownerStep D a k ≠ ownerStep D b k := by
  have h7 := seven_le_boundary D
  intro hEq
  rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
  exact hab ((boundaryShift_eq_iff D k (by omega) (by omega)).mp hEq)

theorem excisedBlock_start_mem_bndEdges {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) : blk.startIdx ∈ blk.excisedBndEdges := by
  cases blk <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]

theorem excisedComplex_startIdx_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    Function.Injective fun i : Fin B0 => (E.blocks i).startIdx := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hdisj := E.bnd_disjoint (Finset.mem_univ i) (Finset.mem_univ j) hne
  have hi := excisedBlock_start_mem_bndEdges (E.blocks i)
  have hj := excisedBlock_start_mem_bndEdges (E.blocks j)
  rw [hij] at hi
  exact Finset.disjoint_left.mp hdisj hi hj

theorem excisedBlock_bndEdges_eq_image {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) :
    blk.excisedBndEdges =
      Finset.univ.image fun t : Fin blk.stepLen => ownerStep D t.val blk.startIdx := by
  cases blk with
  | ordinary k =>
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro rfl; exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      have ht0 : t = 0 := by omega
      subst ht0; rfl
  | singleEar kEar _ =>
    have h1 : ownerStep D 1 (ownerPrev D kEar) = kEar := ownerNext_ownerPrev D kEar
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, h1⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h1
  | forwardQuad kEar _ =>
    have h1 : ownerStep D 1 (ownerPrev D kEar) = kEar := ownerNext_ownerPrev D kEar
    have h2 : ownerStep D 2 (ownerPrev D kEar) = D.boundary.next kEar := ownerStep_two_ownerPrev D kEar
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, h1⟩
      · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, h2⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  | backwardQuad kEar _ =>
    let k0 := ownerPrev D (ownerPrev D kEar)
    have h1 : ownerStep D 1 k0 = ownerPrev D kEar := ownerNext_ownerPrev D (ownerPrev D kEar)
    have h2 : ownerStep D 2 k0 = kEar := by
      change D.boundary.next (ownerStep D 1 k0) = kEar; rw [h1]; exact ownerNext_ownerPrev D kEar
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, h1⟩
      · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, h2⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  | leaf4 lf _ =>
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ _ =>
    ext x
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen,
      K4ExcisionBlock.startIdx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨t, ht⟩, _, rfl⟩
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem excisedBlock_stepLen_le_three {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) : 1 ≤ blk.stepLen ∧ blk.stepLen ≤ 3 := by
  cases blk <;> simp [K4ExcisionBlock.stepLen]

theorem excisedBlock_bndEdges_card {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) : blk.excisedBndEdges.card = blk.stepLen := by
  rw [excisedBlock_bndEdges_eq_image, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hle := (excisedBlock_stepLen_le_three blk).2
    by_contra hne
    exact ownerStep_ne_of_lt_four D blk.startIdx (by omega) (by omega)
      (fun h => hne (Fin.ext h)) hab

theorem excisedComplex_sum_stepLen {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    (∑ i : Fin B0, (E.blocks i).stepLen) = D.B := by
  have h1 : (∑ i : Fin B0, (E.blocks i).excisedBndEdges.card) =
      ((Finset.univ : Finset (Fin B0)).biUnion fun i => (E.blocks i).excisedBndEdges).card :=
    (Finset.card_biUnion E.bnd_disjoint).symm
  rw [E.bnd_cover, Finset.card_univ, Fintype.card_fin] at h1
  simpa [excisedBlock_bndEdges_card] using h1

theorem excisedComplex_three_le_B0 {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : 3 ≤ B0 := by
  have h7 := seven_le_boundary D
  have hsum := excisedComplex_sum_stepLen E
  have hle : (∑ i : Fin B0, (E.blocks i).stepLen) ≤ ∑ _i : Fin B0, 3 :=
    Finset.sum_le_sum fun i _ => (excisedBlock_stepLen_le_three (E.blocks i)).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

theorem excisedBlock_faces_card {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (hT : ResidualTarget D) (E : K4ExcisedComplex D B0) (i : Fin B0)
    (hCm4 : Leaf4Cm4WellFormed E i) :
    (E.blocks i).excisedFaces.card =
      ((E.blocks i).stepLen - 1) + 3 * (E.blocks i).excisedLeaves.card := by
  cases hblk : E.blocks i with
  | ordinary _ => simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves]
  | singleEar _ _ => simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves]
  | forwardQuad kEar hQ =>
    let W0 : GlobalDualWeights D :=
      { L := 0, p := fun _ => 0, lx := fun _ => 0, lx_antisymm := fun _ => by simp,
        le := fun _ => 0, le_antisymm := fun _ => by simp,
        phi1 := fun _ => 0, phi2 := fun _ => 0, wL := fun _ => 0, wR := fun _ => 0 }
    have hne := (forwardQuadCap_excision D hT.1 hQ W0 0 0).1
    simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves,
      Finset.card_pair hne]
  | backwardQuad kEar hQ =>
    let W0 : GlobalDualWeights D :=
      { L := 0, p := fun _ => 0, lx := fun _ => 0, lx_antisymm := fun _ => by simp,
        le := fun _ => 0, le_antisymm := fun _ => by simp,
        phi1 := fun _ => 0, phi2 := fun _ => 0, wL := fun _ => 0, wR := fun _ => 0 }
    have hne := (backwardQuadCap_excision D hT.1 hQ W0 0 0).1
    simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves,
      Finset.card_pair hne]
  | leaf4 lf _ =>
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := lf.faces_distinct
    simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves,
      Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ excFaces =>
    unfold Leaf4Cm4WellFormed at hCm4
    rw [hblk] at hCm4
    simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen, K4ExcisionBlock.excisedLeaves,
      hCm4.1]

theorem excisedComplex_excisedFaces_card {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (hT : ResidualTarget D) (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    E.excisedFaces.card + B0 = D.B + 3 * E.excisedLeafSites.card := by
  have hF : E.excisedFaces.card = ∑ i : Fin B0, (E.blocks i).excisedFaces.card :=
    Finset.card_biUnion E.faces_disjoint
  have hL : E.excisedLeafSites.card = ∑ i : Fin B0, (E.blocks i).excisedLeaves.card :=
    Finset.card_biUnion E.leaves_disjoint
  rw [hF, hL, Finset.sum_congr rfl fun i _ => excisedBlock_faces_card hT E i (hCm4 i),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hstep : (∑ i : Fin B0, ((E.blocks i).stepLen - 1)) + B0 =
      ∑ i : Fin B0, (E.blocks i).stepLen := by
    have h1 : (∑ i : Fin B0, ((E.blocks i).stepLen - 1)) + (∑ _i : Fin B0, (1 : ℕ)) =
        ∑ i : Fin B0, (E.blocks i).stepLen := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (excisedBlock_stepLen_le_three (E.blocks i)).1; omega
    simpa using h1
  have hsum := excisedComplex_sum_stepLen E
  omega

theorem excisedComplex_leaves_card_eq_leafBlocks {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) :
    E.excisedLeafSites.card =
      (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true).card := by
  rw [K4ExcisedComplex.excisedLeafSites, Finset.card_biUnion E.leaves_disjoint,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases E.blocks i <;> simp [K4ExcisionBlock.excisedLeaves, isLeafBlock]

theorem excisedComplex_leaf_mem_pureShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    E.excisedLeafSites ⊆ pureShellSites D := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  cases hblk : E.blocks i with
  | ordinary _ => simp [K4ExcisionBlock.excisedLeaves, hblk] at hi
  | singleEar _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk] at hi
  | forwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk] at hi
  | backwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk] at hi
  | leaf4 lf _ =>
    rw [hblk, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hi
    subst hi
    refine Finset.mem_filter.mpr ⟨lf.x_shell, fun v hvD hadj => ?_⟩
    have hvNb : v ∉ unitBoundaryCells D.center :=
      (mem_interiorSites_iff D v).mp (DeepSites_subset_interior D hvD)
    let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
      D.normalizedCover hvNb ⟨lf.x, hadj.symm⟩
    have hinc : st.face.val ∈ incidentFaces D lf.x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [st.complete_faces]; simp⟩
    rw [lf.hIncX] at hinc
    have hvf : v ∈ st.face.val.val := st.face.property
    have hpS : lf.p ∈ ShellSites D :=
      (mem_ShellSites_iff D lf.p).mpr ⟨lf.p_int, D.boundary.owner lf.k0,
        D.boundary.owner_boundary lf.k0, lf.adjacencies.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hinc
    rcases hinc with h | h | h | h
    · rw [h, lf.hf1_val] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpS hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hvD
    · rw [h, lf.hf2_val] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
    · rw [h, lf.hf3_val] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
    · rw [h, lf.hf4_val] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hvD
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpS hvD
  | leaf4Cm4 _ _ leafSite _ _ _ _ _ _ _ _ =>
    rw [hblk, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hi
    subst hi
    have hw := hCm4 i
    unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    exact hw.2.1

theorem deepShellSites_subset_survivingShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    deepShellSites D ⊆ E.survivingShell := by
  intro s hs
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hs).1, fun hL => ?_⟩
  exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hs
    (excisedComplex_leaf_mem_pureShell E hCm4 hL)

theorem blockLeafParent_mem_survivingShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {i : Fin B0} {p : Fin D.m} (hp : blockLeafParent (E.blocks i) = some p) :
    p ∈ E.survivingShell := by
  cases hblk : E.blocks i with
  | ordinary _ => simp [blockLeafParent, hblk] at hp
  | singleEar _ _ => simp [blockLeafParent, hblk] at hp
  | forwardQuad _ _ => simp [blockLeafParent, hblk] at hp
  | backwardQuad _ _ => simp [blockLeafParent, hblk] at hp
  | leaf4 lf _ =>
    simp only [blockLeafParent, hblk, Option.some.injEq] at hp
    subst hp
    have hpS : lf.p ∈ ShellSites D :=
      (mem_ShellSites_iff D lf.p).mpr ⟨lf.p_int, D.boundary.owner lf.k0,
        D.boundary.owner_boundary lf.k0, lf.adjacencies.1⟩
    refine Finset.mem_sdiff.mpr ⟨hpS, fun hL => ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hL
    have hij : i ≠ j := by
      intro h; subst h; rw [hblk, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hj
      exact lf.p_ne_x hj
    have hf1_i : lf.f1 ∈ (E.blocks i).excisedFaces := by
      rw [hblk, K4ExcisionBlock.excisedFaces]; simp
    have hf1_j : lf.f1 ∈ (E.blocks j).excisedFaces := by
      have hf1Inc : lf.f1 ∈ incidentFaces D lf.p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [lf.hf1_val]; simp⟩
      cases hblkj : E.blocks j with
      | ordinary _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | singleEar _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | forwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | backwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | leaf4 lf2 _ =>
        rw [hblkj, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hj
        rw [hj, lf2.hIncX] at hf1Inc
        simpa [K4ExcisionBlock.excisedFaces, hblkj] using hf1Inc
      | leaf4Cm4 _ _ ls _ _ _ _ _ _ _ excF =>
        rw [hblkj, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hj
        have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblkj] at hw
        rw [hj] at hf1Inc; exact hw.2.2.2.2.2.1 hf1Inc
    exact Finset.disjoint_left.mp (E.faces_disjoint (Finset.mem_univ i) (Finset.mem_univ j) hij)
      hf1_i hf1_j
  | leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ =>
    simp only [blockLeafParent, hblk, Option.some.injEq] at hp
    subst hp
    have hw := hCm4 i; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    exact hw.2.2.1

theorem excisedFace_boundary_subset {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (j : Fin B0) {f : D.Face} (hf : f ∈ (E.blocks j).excisedFaces)
    {t : Fin D.B} (ht : D.boundary.owner t ∈ f.val) :
    t ∈ (E.blocks j).excisedBndEdges ∨ t = (E.blocks (finRotate B0 j)).startIdx := by
  have hch := E.chained j
  cases hblk : E.blocks j with
  | ordinary _ => rw [hblk, K4ExcisionBlock.excisedFaces] at hf; simp at hf
  | singleEar kEar hEar =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hf
    rw [hf, rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h
    · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · right; rw [← hch, hblk]; exact (D.owner_injective h).trans (ownerStep_two_ownerPrev D kEar).symm
  | forwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h <;>
        exact Or.inl (by simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h])
    · rw [forwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · right; rw [← hch, hblk]
        have hstep3 : ownerStep D 3 (ownerPrev D kEar) = boundaryShift D kEar 2 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D kEar) = kEar from ownerNext_ownerPrev D kEar,
            ownerStep_eq_boundaryShift]
        exact (D.owner_injective h).trans hstep3.symm
  | backwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · right; rw [← hch, hblk]
        have hstep3 : ownerStep D 3 (ownerPrev D (ownerPrev D kEar)) = D.boundary.next kEar := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D (ownerPrev D kEar)) = ownerPrev D kEar from
              ownerNext_ownerPrev D _,
            ownerStep_two_ownerPrev]
        exact (D.owner_injective h).trans hstep3.symm
    · rw [← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
        backwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · right; rw [← hch, hblk]
        have hstep3 : ownerStep D 3 (ownerPrev D (ownerPrev D kEar)) = D.boundary.next kEar := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D (ownerPrev D kEar)) = ownerPrev D kEar from
              ownerNext_ownerPrev D _,
            ownerStep_two_ownerPrev]
        exact (D.owner_injective h).trans hstep3.symm
  | leaf4 lf _ =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    have hpNB : ∀ u : Fin D.B, D.boundary.owner u ≠ lf.p := fun u h =>
      (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary u)
    have hxNB : ∀ u : Fin D.B, D.boundary.owner u ≠ lf.x := fun u h =>
      (mem_interiorSites_iff D lf.x).mp (ShellSites_subset_interior D lf.x_shell)
        (h ▸ D.boundary.owner_boundary u)
    rcases hf with rfl | rfl | rfl | rfl
    · rw [lf.hf1_val] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact (hpNB t h).elim
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · exact (hxNB t h).elim
    · rw [lf.hf2_val] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact (hxNB t h).elim
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · rw [lf.hf3_val] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact (hxNB t h).elim
      · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
      · right; rw [← hch, hblk]; exact D.owner_injective h
    · rw [lf.hf4_val] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact (hxNB t h).elim
      · right; rw [← hch, hblk]; exact D.owner_injective h
      · exact (hpNB t h).elim
  | leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ excFaces =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hf
    have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    have hmem := hw.2.2.2.2.2.2.1 f hf (Finset.mem_inter.mpr ⟨ht, D.boundary.owner_boundary t⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · left; simp [K4ExcisionBlock.excisedBndEdges, D.owner_injective h]
    · right; rw [← hch, hblk]; exact D.owner_injective h

theorem excisedFace_not_subset_excisedInterior {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {f : D.Face} (hf : f ∈ E.excisedFaces) :
    ¬ f.val ⊆ excisedInteriorSites E := by
  intro hsub
  obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf
  have hnb (k : Fin D.B) : D.boundary.owner k ∉ excisedInteriorSites E := fun hm =>
    (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hm)
      (D.boundary.owner_boundary k)
  cases hblk : E.blocks j with
  | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk] at hfj
  | singleEar kEar hEar =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfj
    exact hnb kEar (hsub (hfj ▸ boundaryEdgeFace_mem_left D kEar))
  | forwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    rcases hfj with rfl | rfl
    · exact hnb kEar (hsub (boundaryEdgeFace_mem_left D kEar))
    · exact hnb (D.boundary.next kEar) (hsub (boundaryEdgeFace_mem_left D _))
  | backwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    rcases hfj with rfl | rfl
    · exact hnb kEar (hsub (boundaryEdgeFace_mem_left D kEar))
    · exact hnb (ownerPrev D (ownerPrev D kEar)) (hsub (boundaryEdgeFace_mem_left D _))
  | leaf4 lf _ =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfj
    rcases hfj with rfl | rfl | rfl | rfl
    · exact hnb lf.k0 (hsub (by rw [lf.hf1_val]; simp))
    · exact hnb lf.k0 (hsub (by rw [lf.hf2_val]; simp))
    · exact hnb (D.boundary.next lf.k0) (hsub (by rw [lf.hf3_val]; simp))
    · exact hnb (ownerStep D 2 lf.k0) (hsub (by rw [lf.hf4_val]; simp))
  | leaf4Cm4 _ _ _ _ padV _ _ _ _ _ excFaces =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    have hsub1 : f.val ⊆ {padV.1} := by
      intro x hx
      have hxQ := hsub hx
      rcases Finset.mem_union.mp hxQ with hxD | hxS
      · exact (Finset.disjoint_left.mp (hw.2.2.2.2.2.2.2.2.1 f hfj) hx hxD).elim
      · exact hw.2.2.2.2.2.2.2.1 f hfj (Finset.mem_inter.mpr ⟨hx, hxS⟩)
    have hle := Finset.card_le_card hsub1
    have hfc := f.card
    rw [Finset.card_singleton] at hle; omega

theorem excisedFace_survivingShell_card_le_one {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {f : D.Face} (hf : f ∈ E.excisedFaces) :
    (f.val ∩ E.survivingShell).card ≤ 1 := by
  obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf
  have hnb (k : Fin D.B) : D.boundary.owner k ∉ E.survivingShell := fun hm =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D)
      (D.boundary.owner_boundary k) (Finset.mem_sdiff.mp hm).1
  cases hblk : E.blocks j with
  | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk] at hfj
  | singleEar kEar hEar =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfj
    have hemp : f.val ∩ E.survivingShell = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      rw [hfj, rawOOOEars_face_val D hEar] at hx
      obtain ⟨hxF, hxS⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases hxF with rfl | rfl | rfl <;> exact hnb _ hxS
    rw [hemp]; simp
  | forwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    have hemp : f.val ∩ E.survivingShell = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨hxF, hxS⟩ := Finset.mem_inter.mp hx
      rcases hfj with rfl | rfl
      · rw [rawOOOEars_face_val D hQ.1] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl <;> exact hnb _ hxS
      · rw [forwardQuadCap_face_val D hQ] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl <;> exact hnb _ hxS
    rw [hemp]; simp
  | backwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    have hemp : f.val ∩ E.survivingShell = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨hxF, hxS⟩ := Finset.mem_inter.mp hx
      rcases hfj with rfl | rfl
      · rw [rawOOOEars_face_val D hQ.1] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl <;> exact hnb _ hxS
      · rw [← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
          backwardQuadCap_face_val D hQ] at hxF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl <;> exact hnb _ hxS
    rw [hemp]; simp
  | leaf4 lf _ =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    have hxNS : lf.x ∉ E.survivingShell := fun hm =>
      (Finset.mem_sdiff.mp hm).2
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [hblk, K4ExcisionBlock.excisedLeaves]; simp⟩)
    have hsub : f.val ∩ E.survivingShell ⊆ {lf.p} := by
      intro x hx
      obtain ⟨hxF, hxS⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfj
      rcases hfj with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · simp
        · exact (hnb _ hxS).elim
        · exact (hxNS hxS).elim
      · rw [lf.hf2_val] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact (hxNS hxS).elim
        · exact (hnb _ hxS).elim
        · exact (hnb _ hxS).elim
      · rw [lf.hf3_val] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact (hxNS hxS).elim
        · exact (hnb _ hxS).elim
        · exact (hnb _ hxS).elim
      · rw [lf.hf4_val] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact (hxNS hxS).elim
        · exact (hnb _ hxS).elim
        · simp
    exact (Finset.card_le_card hsub).trans (by simp)
  | leaf4Cm4 _ _ _ _ padV _ _ _ _ _ excFaces =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    exact (Finset.card_le_card (hw.2.2.2.2.2.2.2.1 f hfj)).trans (by simp)

/-! ### Excised Central Patch & Exact 3-Way Surviving Face Partition -/

/-- Canonical `CentralPatchBoundary.Data` on `excisedInteriorSites E`. -/
def extractExcisedPatchData (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E) :
    CentralPatchBoundary.Data D.center (excisedInteriorSites E) := by
  have hrootNotSh : hCoreE.root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hCoreE.root_deep
  have hdeepSub : deepSites D.center ⊆ originalBlock hCoreE.root := by
    rw [hCoreE.block_eq]; exact Finset.subset_union_left
  have hcard3 : 3 ≤ (originalBlock hCoreE.root).card := by
    rw [hCoreE.block_eq, excisedInteriorSites_card]
    let CR := extractDeepCoreRing D hT hConn
    have h4 : 4 ≤ (deepShellSites D).card := by
      rw [← CR.core_surj, Finset.card_image_of_injective _ CR.core_inj,
        Finset.card_univ, Fintype.card_fin]
      exact CR.hR4
    have hle := Finset.card_le_card (deepShellSites_subset_survivingShell E hCm4)
    omega
  exact hCoreE.block_eq ▸
    CentralPatchBoundary.of_normalizedCover D.normalizedCover hCoreE.root hrootNotSh hdeepSub hcard3

theorem excisedPatch_size_eq {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    P.size = E.survivingShell.card := by
  have h := P.size_eq_shell_card
  rwa [excisedInteriorSites_inter_shell E] at h

/-- Surviving central faces wholly contained in `excisedInteriorSites E`. -/
def patchCentralFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset D.Face :=
  Finset.univ.filter fun f : D.Face => f.val ⊆ excisedInteriorSites E

/-- Surviving `SSO` rim faces of the excised central patch `P`. -/
def patchSsoFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) : Finset D.Face :=
  Finset.univ.image P.outsideFace

theorem patchCentralFaces_subset_surviving {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    patchCentralFaces E ⊆ E.survivingFaces := by
  intro f hf
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, fun hExc => ?_⟩
  exact excisedFace_not_subset_excisedInterior E hCm4 hExc (Finset.mem_filter.mp hf).2

theorem patchOutsideFace_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    Function.Injective P.outsideFace := by
  intro i j hij
  have hpair : ({P.vertex i, P.vertex (finRotate P.size i)} : Finset (Fin D.m)) =
      {P.vertex j, P.vertex (finRotate P.size j)} := by
    have hv (x : Fin P.size) :
        (P.outsideFace x).val ∩ excisedInteriorSites E =
          {P.vertex x, P.vertex (finRotate P.size x)} := by
      rw [P.outside_vertices x]
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have hu1 : P.vertex x ∈ excisedInteriorSites E := (Finset.mem_inter.mp (P.vertex_mem x)).1
      have hu2 : P.vertex (finRotate P.size x) ∈ excisedInteriorSites E :=
        (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size x))).1
      have hu3 : P.support x ∉ excisedInteriorSites E := fun hm =>
        (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hm) (P.support_outer x)
      constructor
      · rintro ⟨rfl | rfl | rfl, huI⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hu3 huI).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hu1⟩
        · exact ⟨Or.inr (Or.inl rfl), hu2⟩
    rw [← hv i, ← hv j, hij]
  have hrim (x : Fin P.size) :
      (P.vertex x, P.vertex (finRotate P.size x)) ∈
        CentralPatchBoundary.rim D.center (excisedInteriorSites E) := by
    rw [P.rim_complete]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have heq := rim_order_of_edge_eq
    D.normalizedCover (hrim i) (hrim j) (Subtype.ext hpair)
  exact P.vertex.injective heq.1

theorem patchSsoFaces_card_eq {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    (patchSsoFaces P).card = E.survivingShell.card := by
  rw [patchSsoFaces, Finset.card_image_of_injective _ (patchOutsideFace_inj P),
    Finset.card_univ, Fintype.card_fin, excisedPatch_size_eq P]

theorem patchSsoFaces_subset_surviving {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    patchSsoFaces P ⊆ E.survivingFaces := by
  intro f hf
  obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hf
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hExc => ?_⟩
  have h1 : P.vertex idx ∈ E.survivingShell := by
    rw [← excisedInteriorSites_inter_shell E]; exact P.vertex_mem idx
  have h2 : P.vertex (finRotate P.size idx) ∈ E.survivingShell := by
    rw [← excisedInteriorSites_inter_shell E]; exact P.vertex_mem (finRotate P.size idx)
  have hne : P.vertex idx ≠ P.vertex (finRotate P.size idx) :=
    P.consecutive_ne D.normalizedCover idx
  have hsub : ({P.vertex idx, P.vertex (finRotate P.size idx)} : Finset (Fin D.m)) ⊆
      (P.outsideFace idx).val ∩ E.survivingShell := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨by rw [P.outside_vertices idx]; simp, h1⟩
    · exact Finset.mem_inter.mpr ⟨by rw [P.outside_vertices idx]; simp, h2⟩
  have hle := Finset.card_le_card hsub
  have hle1 := excisedFace_survivingShell_card_le_one E hCm4 hExc
  rw [Finset.card_pair hne] at hle; omega

theorem patchOutsideFace_directedEdges {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) (idx : Fin P.size) :
    directedEdges (positiveTriangle (P.outsideFace idx)) =
      {(P.vertex (finRotate P.size idx), P.vertex idx),
       (P.vertex idx, P.support idx),
       (P.support idx, P.vertex (finRotate P.size idx))} := by
  let f := P.outsideFace idx
  let t := positiveTriangle f
  have hed := P.outside_edge idx
  have hval := P.outside_vertices idx
  have hverts : ({t.a, t.b, t.c} : Finset (Fin D.m)) =
      {P.vertex idx, P.vertex (finRotate P.size idx), P.support idx} := by
    have hv := positiveTriangle_vertices f
    rw [hval] at hv
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hmemS : P.support idx ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hverts]; simp
  have hne1 : P.support idx ≠ P.vertex idx := fun h =>
    (mem_interiorSites_iff D _).mp
      (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem idx)).1)
      (h ▸ P.support_outer idx)
  have hne2 : P.support idx ≠ P.vertex (finRotate P.size idx) := fun h =>
    (mem_interiorSites_iff D _).mp
      (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1)
      (h ▸ P.support_outer idx)
  change (P.vertex (finRotate P.size idx), P.vertex idx) ∈ directedEdges t at hed
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hed hmemS ⊢
  rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : t.c = P.support idx := by
      rcases hmemS with h | h | h
      · exact (hne2 (h.trans h1.symm)).elim
      · exact (hne1 (h.trans h2.symm)).elim
      · exact h.symm
    change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
    rw [← h1, ← h2, h3]
  · have h3 : t.a = P.support idx := by
      rcases hmemS with h | h | h
      · exact h.symm
      · exact (hne2 (h.trans h1.symm)).elim
      · exact (hne1 (h.trans h2.symm)).elim
    change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
    rw [h3, ← h1, ← h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have h3 : t.b = P.support idx := by
      rcases hmemS with h | h | h
      · exact (hne1 (h.trans h2.symm)).elim
      · exact h.symm
      · exact (hne2 (h.trans h1.symm)).elim
    change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) = _
    rw [← h2, h3, ← h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem patchCentralFaces_card_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    (patchCentralFaces E).card + E.survivingShell.card + 2 =
      2 * (deepCount D + E.survivingShell.card) := by
  have hrootNotSh : hCoreE.root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hCoreE.root_deep
  have hdeepSub : deepSites D.center ⊆ originalBlock hCoreE.root := by
    rw [hCoreE.block_eq]; exact Finset.subset_union_left
  have hcard3 : 3 ≤ (originalBlock hCoreE.root).card := by
    rw [hCoreE.block_eq, excisedInteriorSites_card]
    let CR := extractDeepCoreRing D hT hConn
    have h4 : 4 ≤ (deepShellSites D).card := by
      rw [← CR.core_surj, Finset.card_image_of_injective _ CR.core_inj,
        Finset.card_univ, Fintype.card_fin]
      exact CR.hR4
    have hle := Finset.card_le_card (deepShellSites_subset_survivingShell E hCm4)
    omega
  let P' : CentralPatchBoundary.Data D.center (originalBlock hCoreE.root) :=
    hCoreE.block_eq.symm ▸ P
  have hfc := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count
    D.normalizedCover hCoreE.root hrootNotSh hdeepSub hcard3 P'
  have hP'sz : P'.size = E.survivingShell.card := by
    have h1 := P'.size_eq_shell_card
    have h2 : originalBlock hCoreE.root ∩ shellSites D.center =
        E.survivingShell := by
      rw [hCoreE.block_eq]; exact excisedInteriorSites_inter_shell E
    rwa [h2] at h1
  have hIntCard : (originalBlock hCoreE.root).card = deepCount D + E.survivingShell.card := by
    rw [hCoreE.block_eq]; exact excisedInteriorSites_card E
  have hFaceEq : (patchCentralFaces E).card =
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center
        (originalBlock hCoreE.root)).card := by
    rw [← DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_card D.center
      (originalBlock hCoreE.root)]
    let e : ↥(patchCentralFaces E) ≃
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.PatchFace D.center
          (originalBlock hCoreE.root) :=
      { toFun := fun f => ⟨f.val, hCoreE.block_eq.symm ▸ (Finset.mem_filter.mp f.property).2⟩
        invFun := fun f => ⟨f.val, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hCoreE.block_eq ▸ f.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe (patchCentralFaces E), Fintype.card_congr e]
  rw [hFaceEq, ← hIntCard, ← hP'sz]
  exact hfc

/-- Across any non-boundary Delaunay edge `(O_{k1}, O_{k2})` incident to a
boundary site `O_{k1}` (where `k2 ≠ ownerPrev k1` and `k2 ≠ next k1`), any
incident face `f1` has a unique second face `f2 ≠ f1` on the opposite side. -/
theorem nonboundary_chord_second_face {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k1 k2 : Fin D.B} (hkNe : k1 ≠ k2)
    (hNotPrev : k2 ≠ ownerPrev D k1) (hNotNext : k2 ≠ D.boundary.next k1)
    (f1 : D.Face) (h1 : D.boundary.owner k1 ∈ f1.val) (h2 : D.boundary.owner k2 ∈ f1.val) :
    ∃ f2 : D.Face, f2 ≠ f1 ∧ D.boundary.owner k1 ∈ f2.val ∧ D.boundary.owner k2 ∈ f2.val := by
  have hadj : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner k2) :=
    adjacent_of_face D f1 (D.owner_injective.ne hkNe) h1 h2
  let a : Neighbor D.center (D.boundary.owner k1) := ⟨D.boundary.owner k2, hadj⟩
  have hNotTie : ¬ BoundaryTie D.center (D.boundary.owner k1) a := by
    intro htie
    rcases (boundaryTie_iff D.boundary D.normalizedCover D.rho_half k1 a).mp htie
      with hP | hN
    · have hIdx : k2 = prev D.boundary k1 :=
        D.owner_injective (congrArg Subtype.val hP)
      have hpEq : prev D.boundary k1 = ownerPrev D k1 := by
        apply D.boundary.next_injective
        rw [next_prev, ownerNext_ownerPrev]
      exact hNotPrev (hIdx.trans hpEq)
    · exact hNotNext (D.owner_injective (congrArg Subtype.val hN))
  have hdeg2 : (Finset.univ.filter fun f : D.Face =>
      D.boundary.owner k1 ∈ f.val ∧ D.boundary.owner k2 ∈ f.val).card = 2 := by
    have h1 := link_degree_pair D.normalizedCover (D.boundary.owner k1) a
    have h2 := link_degree D.normalizedCover D.rho_half (D.boundary.owner k1) a
    have hite : (if BoundaryTie D.center (D.boundary.owner k1) a then 1 else 2) = 2 := by
      simp [hNotTie]
    rw [h1, hite] at h2
    exact h2
  obtain ⟨fa, hfa, fb, hfb, hfab⟩ := Finset.one_lt_card.mp (hdeg2 ▸ (by decide : 1 < 2))
  by_cases hfa1 : fa = f1
  · have hpair := (Finset.mem_filter.mp hfb).2
    exact ⟨fb, fun h => hfab (hfa1.trans h.symm), hpair.1, hpair.2⟩
  · have hpair := (Finset.mem_filter.mp hfa).2
    exact ⟨fa, hfa1, hpair.1, hpair.2⟩

/-- Helper: given a face `f` with vertices `{u, v, w}` and directed edge `(u, v)`,
its directed edges are `{(u, v), (v, w), (w, u)}`. -/
theorem directedEdges_of_val_and_edge {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {f : D.Face} {u v w : Fin D.m}
    (hwu : w ≠ u) (hwv : w ≠ v)
    (hval : f.val = {u, v, w})
    (hdir : (u, v) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(u, v), (v, w), (w, u)} := by
  let t := positiveTriangle f
  have hvs : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {u, v, w} := by
    have hv := positiveTriangle_vertices f; rw [hval] at hv
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hwm : w ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hvs]; simp
  change (u, v) ∈ directedEdges t at hdir
  change directedEdges t = _
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir hwm ⊢
  rcases hdir with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
  · have htc : t.c = w := by
      rcases hwm with h | h | h
      · exact (hwu (h.trans ha.symm)).elim
      · exact (hwv (h.trans hb.symm)).elim
      · exact h.symm
    rw [← ha, ← hb, htc]
  · have hta : t.a = w := by
      rcases hwm with h | h | h
      · exact h.symm
      · exact (hwu (h.trans hb.symm)).elim
      · exact (hwv (h.trans hc.symm)).elim
    rw [hta, ← hb, ← hc]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have htb : t.b = w := by
      rcases hwm with h | h | h
      · exact (hwv (h.trans ha.symm)).elim
      · exact h.symm
      · exact (hwu (h.trans hc.symm)).elim
    rw [← ha, htb, ← hc]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Helper: any face `f ∉ (E.blocks i).excisedFaces` carrying directed boundary
chord `(O_{start i}, O_{end i})` is a surviving `SOO` backing face with apex
`s ∈ E.survivingShell`. -/
theorem backingFace_surviving_and_apex {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (i : Fin B0) (f : D.Face) (hfNotI : f ∉ (E.blocks i).excisedFaces)
    (hdir : (D.boundary.owner (E.blocks i).startIdx,
             D.boundary.owner (E.blocks (finRotate B0 i)).startIdx) ∈
             directedEdges (positiveTriangle f)) :
    ∃ s : Fin D.m,
      f ∈ E.survivingFaces ∧
      s ∈ E.survivingShell ∧
      f.val = {D.boundary.owner (E.blocks i).startIdx,
               D.boundary.owner (E.blocks (finRotate B0 i)).startIdx, s} ∧
      directedEdges (positiveTriangle f) =
        {(D.boundary.owner (E.blocks i).startIdx,
          D.boundary.owner (E.blocks (finRotate B0 i)).startIdx),
         (D.boundary.owner (E.blocks (finRotate B0 i)).startIdx, s),
         (s, D.boundary.owner (E.blocks i).startIdx)} := by
  let kStart := (E.blocks i).startIdx
  let kEnd := (E.blocks (finRotate B0 i)).startIdx
  have hB03 : 3 ≤ B0 := excisedComplex_three_le_B0 E
  have hneSE : kStart ≠ kEnd := by
    have hstepBounds := excisedBlock_stepLen_le_three (E.blocks i)
    have hkEnd : kEnd = ownerStep D (E.blocks i).stepLen kStart := (E.chained i).symm
    rw [hkEnd]
    exact ownerStep_ne_of_lt_four D kStart (a := 0) (b := (E.blocks i).stepLen)
      (by omega) (by omega) (by omega)
  obtain ⟨_, _, hS_in, hE_in, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hdir
  have hfSurv : f ∈ E.survivingFaces := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, fun hExc => ?_⟩
    obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hExc
    by_cases hji : j = i
    · subst hji; exact hfNotI hfj
    · have hStartSub := excisedFace_boundary_subset E hCm4 j hfj hS_in
      have hStartNotJ : kStart ∉ (E.blocks j).excisedBndEdges :=
        Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji))
          (excisedBlock_start_mem_bndEdges (E.blocks i))
      have hiEqRot : i = finRotate B0 j :=
        excisedComplex_startIdx_inj E (hStartSub.resolve_left hStartNotJ)
      have hEndSub := excisedFace_boundary_subset E hCm4 j hfj hE_in
      have hRot2Ne : finRotate B0 i ≠ j := by
        rw [hiEqRot]; exact finRotate_two_ne_self_of_three_le hB03 j
      have hEndNotJ : kEnd ∉ (E.blocks j).excisedBndEdges :=
        Finset.disjoint_left.mp
          (E.bnd_disjoint (Finset.mem_univ (finRotate B0 i)) (Finset.mem_univ j) hRot2Ne)
          (excisedBlock_start_mem_bndEdges (E.blocks (finRotate B0 i)))
      have hEndEqStart : kEnd = kStart :=
        (hEndSub.resolve_left hEndNotJ).trans (congrArg (fun u => (E.blocks u).startIdx) hiEqRot.symm)
      exact hneSE hEndEqStart.symm
  obtain ⟨s, hsf, hsS, hsE⟩ :=
    face_exists_third_label f (D.boundary.owner kStart) (D.boundary.owner kEnd)
  have hfVal : f.val = {D.boundary.owner kStart, D.boundary.owner kEnd, s} :=
    face_vertices_of_three D.normalizedCover f (D.owner_injective.ne hneSE) hsS.symm hsE.symm
      hS_in hE_in hsf
  have hsNotB : s ∉ BoundarySites D := fun hsB =>
    hNoOOO f hfSurv (by
      rw [hfVal]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact D.boundary.owner_boundary _
      · exact D.boundary.owner_boundary _
      · exact hsB)
  have hsNotD : s ∉ DeepSites D := fun hsD => by
    have hadj : VoronoiAdjacent D.center s (D.boundary.owner kStart) :=
      adjacent_of_face D f hsS hsf hS_in
    have hsS' : s ∈ ShellSites D :=
      (mem_ShellSites_iff D s).mpr ⟨DeepSites_subset_interior D hsD, D.boundary.owner kStart,
        D.boundary.owner_boundary kStart, hadj⟩
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsS' hsD
  have hsShell : s ∈ ShellSites D := by
    rcases site_trichotomy D s with hB | hS | hD
    · exact (hsNotB hB).elim
    · exact hS
    · exact (hsNotD hD).elim
  have hsSurv : s ∈ E.survivingShell := by
    refine Finset.mem_sdiff.mpr ⟨hsShell, fun hL => ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hL
    have hfInc : f ∈ incidentFaces D s := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsf⟩
    have hfInJ : f ∈ (E.blocks j).excisedFaces := by
      cases hblkj : E.blocks j with
      | ordinary _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | singleEar _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | forwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | backwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblkj] at hj
      | leaf4 lf _ =>
        rw [hblkj, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hj
        rw [hj, lf.hIncX] at hfInc; simpa [K4ExcisionBlock.excisedFaces, hblkj] using hfInc
      | leaf4Cm4 _ _ ls _ _ _ _ _ _ _ excF =>
        rw [hblkj, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hj
        have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblkj] at hw
        rw [hj] at hfInc; exact hw.2.2.2.2.2.1 hfInc
    exact (Finset.mem_sdiff.mp hfSurv).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hfInJ⟩)
  exact ⟨s, hfSurv, hsSurv, hfVal, directedEdges_of_val_and_edge hsS hsE hfVal hdir⟩

theorem notPrevNext_of_step23 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (kStart : Fin D.B) (r : ℕ) (hr2 : 2 ≤ r) (hr3 : r ≤ 3) :
    ownerStep D r kStart ≠ ownerPrev D kStart ∧
    ownerStep D r kStart ≠ D.boundary.next kStart := by
  have h7 := seven_le_boundary D
  constructor
  · intro h
    have h1 := congrArg D.boundary.next h
    rw [ownerNext_ownerPrev] at h1
    have h2 : ownerStep D (r + 1) kStart = ownerStep D 0 kStart := by
      rw [← ownerStep_add]
      exact h1
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h2
    have := (boundaryShift_eq_iff D kStart (by omega) (by omega)).mp h2
    omega
  · exact ownerStep_ne_of_lt_four D kStart (a := r) (b := 1) (by omega) (by omega) (by omega)

/-- Every non-leaf block `i: Fin B0` has a unique surviving backing face
`f ∈ E.survivingFaces` with directed edge `(O_{start i}, O_{end i})` and
third vertex `s ∈ E.survivingShell`. -/
theorem nonLeaf_block_backingFace_exists {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (i : Fin B0) (hNL : isLeafBlock (E.blocks i) = false) :
    ∃ (f : D.Face) (s : Fin D.m),
      f ∈ E.survivingFaces ∧
      s ∈ E.survivingShell ∧
      f.val = {D.boundary.owner (E.blocks i).startIdx,
               D.boundary.owner (E.blocks (finRotate B0 i)).startIdx, s} ∧
      directedEdges (positiveTriangle f) =
        {(D.boundary.owner (E.blocks i).startIdx,
          D.boundary.owner (E.blocks (finRotate B0 i)).startIdx),
         (D.boundary.owner (E.blocks (finRotate B0 i)).startIdx, s),
         (s, D.boundary.owner (E.blocks i).startIdx)} := by
  let kStart := (E.blocks i).startIdx
  let kEnd := (E.blocks (finRotate B0 i)).startIdx
  have hkEnd : kEnd = ownerStep D (E.blocks i).stepLen kStart := (E.chained i).symm
  have hstepBounds := excisedBlock_stepLen_le_three (E.blocks i)
  have hneSE : kStart ≠ kEnd := by
    rw [hkEnd]
    exact ownerStep_ne_of_lt_four D kStart (a := 0) (b := (E.blocks i).stepLen)
      (by omega) (by omega) (by omega)
  cases hblk : E.blocks i with
  | ordinary k =>
    have hkS : kStart = k := by simp [kStart, hblk, K4ExcisionBlock.startIdx]
    have hkE : kEnd = D.boundary.next k := by rw [hkEnd, hkS, hblk]; rfl
    have hdir : (D.boundary.owner kStart, D.boundary.owner kEnd) ∈
        directedEdges (positiveTriangle (boundaryEdgeFace D k)) := by
      rw [hkS, hkE, boundaryEdgeFace_directedEdges D k]; simp
    obtain ⟨s, hs⟩ := backingFace_surviving_and_apex E hNoOOO hCm4 i (boundaryEdgeFace D k)
      (by simp [K4ExcisionBlock.excisedFaces, hblk]) hdir
    rw [hblk] at hs
    exact ⟨boundaryEdgeFace D k, s, hs⟩
  | singleEar kEar hEar =>
    have hkS : kStart = ownerPrev D kEar := by simp [kStart, hblk, K4ExcisionBlock.startIdx]
    have hkE : kEnd = D.boundary.next kEar := by
      rw [hkEnd, hkS, hblk]; exact ownerStep_two_ownerPrev D kEar
    have hfEarVal : (boundaryEdgeFace D kEar).val =
        {D.boundary.owner kStart, D.boundary.owner kEar, D.boundary.owner kEnd} := by
      rw [hkS, hkE, rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]
    have hfEarRev : (D.boundary.owner kEnd, D.boundary.owner kStart) ∈
        directedEdges (positiveTriangle (boundaryEdgeFace D kEar)) := by
      rw [hkS, hkE, (ear_face_structure D hEar).1]; simp
    have hnp := notPrevNext_of_step23 D kStart 2 le_rfl (by omega)
    have hstepEq : ownerStep D 2 kStart = kEnd := by rw [hkEnd, hblk]; rfl
    obtain ⟨f, hfNe, hfS, hfE⟩ := nonboundary_chord_second_face D hneSE
      (hstepEq ▸ hnp.1) (hstepEq ▸ hnp.2) (boundaryEdgeFace D kEar)
      (by rw [hfEarVal]; simp) (by rw [hfEarVal]; simp)
    have hdir : (D.boundary.owner kStart, D.boundary.owner kEnd) ∈ directedEdges (positiveTriangle f) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
        (positiveTriangle_valid D.normalizedCover f)
        (D.boundary.owner kStart) (D.boundary.owner kEnd)).mpr
        ⟨D.owner_injective.ne hneSE, by rw [positiveTriangle_vertices]; exact hfS,
          by rw [positiveTriangle_vertices]; exact hfE⟩ with h | h
      · exact h
      · exact (hfNe (directed_edge_unique D.normalizedCover f (boundaryEdgeFace D kEar) _ h hfEarRev)).elim
    obtain ⟨s, hs⟩ := backingFace_surviving_and_apex E hNoOOO hCm4 i f
      (by simp [K4ExcisionBlock.excisedFaces, hblk, hfNe]) hdir
    rw [hblk] at hs
    exact ⟨f, s, hs⟩
  | forwardQuad kEar hQ =>
    have hkS : kStart = ownerPrev D kEar := by simp [kStart, hblk, K4ExcisionBlock.startIdx]
    have hkE : kEnd = boundaryShift D kEar 2 := by
      rw [hkEnd, hkS, hblk]
      change ownerStep D 3 (ownerPrev D kEar) = boundaryShift D kEar 2
      rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
        show ownerStep D 1 (ownerPrev D kEar) = kEar from ownerNext_ownerPrev D kEar,
        ownerStep_eq_boundaryShift]
    let f2 := boundaryEdgeFace D (D.boundary.next kEar)
    have hf2Val : f2.val =
        {D.boundary.owner (D.boundary.next kEar), D.boundary.owner kEnd, D.boundary.owner kStart} := by
      rw [hkS, hkE, forwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hf2Dir : (D.boundary.owner (D.boundary.next kEar), D.boundary.owner kEnd) ∈
        directedEdges (positiveTriangle f2) := by
      have hn : D.boundary.next (D.boundary.next kEar) = kEnd := by
        rw [hkE, ← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
      rw [boundaryEdgeFace_directedEdges D (D.boundary.next kEar), hn]; simp
    have hneSN : D.boundary.owner kStart ≠ D.boundary.owner (D.boundary.next kEar) := by
      rw [hkS]; exact D.owner_injective.ne (by
        rw [← ownerStep_two_ownerPrev]
        exact ownerStep_ne_of_lt_four D _ (a := 0) (b := 2) (by omega) (by omega) (by omega))
    have hf2Rev : (D.boundary.owner kEnd, D.boundary.owner kStart) ∈ directedEdges (positiveTriangle f2) := by
      rw [directedEdges_of_val_and_edge hneSN (D.owner_injective.ne hneSE) hf2Val hf2Dir]; simp
    have hnp := notPrevNext_of_step23 D kStart 3 (by omega) le_rfl
    have hstepEq : ownerStep D 3 kStart = kEnd := by rw [hkEnd, hblk]; rfl
    obtain ⟨f, hfNe2, hfS, hfE⟩ := nonboundary_chord_second_face D hneSE
      (hstepEq ▸ hnp.1) (hstepEq ▸ hnp.2) f2
      (by rw [hf2Val]; simp) (by rw [hf2Val]; simp)
    have hfNe1 : f ≠ boundaryEdgeFace D kEar := by
      intro hEq
      rw [hEq, rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev] at hfE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfE
      have h0 : ownerStep D 0 kStart = ownerPrev D kEar := hkS
      have h1 : ownerStep D 1 kStart = kEar := by rw [hkS]; exact ownerNext_ownerPrev D kEar
      have h2 : ownerStep D 2 kStart = D.boundary.next kEar := by rw [hkS]; exact ownerStep_two_ownerPrev D kEar
      rcases hfE with h | h | h
      · exact ownerStep_ne_of_lt_four D kStart (a := 3) (b := 0) (by omega) (by omega) (by omega)
          (hstepEq.trans ((D.owner_injective h).trans h0.symm))
      · exact ownerStep_ne_of_lt_four D kStart (a := 3) (b := 1) (by omega) (by omega) (by omega)
          (hstepEq.trans ((D.owner_injective h).trans h1.symm))
      · exact ownerStep_ne_of_lt_four D kStart (a := 3) (b := 2) (by omega) (by omega) (by omega)
          (hstepEq.trans ((D.owner_injective h).trans h2.symm))
    have hdir : (D.boundary.owner kStart, D.boundary.owner kEnd) ∈ directedEdges (positiveTriangle f) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
        (positiveTriangle_valid D.normalizedCover f)
        (D.boundary.owner kStart) (D.boundary.owner kEnd)).mpr
        ⟨D.owner_injective.ne hneSE, by rw [positiveTriangle_vertices]; exact hfS,
          by rw [positiveTriangle_vertices]; exact hfE⟩ with h | h
      · exact h
      · exact (hfNe2 (directed_edge_unique D.normalizedCover f f2 _ h hf2Rev)).elim
    have hfNotI : f ∉ (E.blocks i).excisedFaces := by
      rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hfNe1 h
      · exact hfNe2 h
    obtain ⟨s, hs⟩ := backingFace_surviving_and_apex E hNoOOO hCm4 i f hfNotI hdir
    rw [hblk] at hs
    exact ⟨f, s, hs⟩
  | backwardQuad kEar hQ =>
    have hkS : kStart = ownerPrev D (ownerPrev D kEar) := by simp [kStart, hblk, K4ExcisionBlock.startIdx]
    have hkE : kEnd = D.boundary.next kEar := by
      rw [hkEnd, hkS, hblk]
      change ownerStep D 3 (ownerPrev D (ownerPrev D kEar)) = D.boundary.next kEar
      rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
        show ownerStep D 1 (ownerPrev D (ownerPrev D kEar)) = ownerPrev D kEar from
          ownerNext_ownerPrev D _,
        ownerStep_two_ownerPrev]
    let f2 := boundaryEdgeFace D kStart
    have hf2Val : f2.val =
        {D.boundary.owner kStart, D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEnd} := by
      dsimp only [f2]
      rw [hkS, hkE, ← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
        backwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev]
    have hf2Dir : (D.boundary.owner kStart, D.boundary.owner (ownerPrev D kEar)) ∈
        directedEdges (positiveTriangle f2) := by
      have hn : D.boundary.next kStart = ownerPrev D kEar := by rw [hkS]; exact ownerNext_ownerPrev D _
      rw [boundaryEdgeFace_directedEdges D kStart, hn]; simp
    have hneEP : D.boundary.owner kEnd ≠ D.boundary.owner (ownerPrev D kEar) := by
      rw [hkE]; exact D.owner_injective.ne (by
        rw [← ownerStep_two_ownerPrev]
        exact ownerStep_ne_of_lt_four D _ (a := 2) (b := 0) (by omega) (by omega) (by omega))
    have hf2Rev : (D.boundary.owner kEnd, D.boundary.owner kStart) ∈ directedEdges (positiveTriangle f2) := by
      rw [directedEdges_of_val_and_edge (D.owner_injective.ne hneSE.symm) hneEP hf2Val hf2Dir]; simp
    have hnp := notPrevNext_of_step23 D kStart 3 (by omega) le_rfl
    have hstepEq : ownerStep D 3 kStart = kEnd := by rw [hkEnd, hblk]; rfl
    obtain ⟨f, hfNe2, hfS, hfE⟩ := nonboundary_chord_second_face D hneSE
      (hstepEq ▸ hnp.1) (hstepEq ▸ hnp.2) f2
      (by rw [hf2Val]; simp) (by rw [hf2Val]; simp)
    have hfNe1 : f ≠ boundaryEdgeFace D kEar := by
      intro hEq
      rw [hEq, rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev] at hfS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
      have h1 : ownerStep D 1 kStart = ownerPrev D kEar := by rw [hkS]; exact ownerNext_ownerPrev D _
      have h2 : ownerStep D 2 kStart = kEar := by
        change D.boundary.next (ownerStep D 1 kStart) = kEar; rw [h1]; exact ownerNext_ownerPrev D kEar
      have h3 : ownerStep D 3 kStart = D.boundary.next kEar := by rw [hstepEq, hkE]
      rcases hfS with h | h | h
      · exact ownerStep_ne_of_lt_four D kStart (a := 0) (b := 1) (by omega) (by omega) (by omega)
          ((D.owner_injective h).trans h1.symm)
      · exact ownerStep_ne_of_lt_four D kStart (a := 0) (b := 2) (by omega) (by omega) (by omega)
          ((D.owner_injective h).trans h2.symm)
      · exact ownerStep_ne_of_lt_four D kStart (a := 0) (b := 3) (by omega) (by omega) (by omega)
          ((D.owner_injective h).trans h3.symm)
    have hdir : (D.boundary.owner kStart, D.boundary.owner kEnd) ∈ directedEdges (positiveTriangle f) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
        (positiveTriangle_valid D.normalizedCover f)
        (D.boundary.owner kStart) (D.boundary.owner kEnd)).mpr
        ⟨D.owner_injective.ne hneSE, by rw [positiveTriangle_vertices]; exact hfS,
          by rw [positiveTriangle_vertices]; exact hfE⟩ with h | h
      · exact h
      · exact (hfNe2 (directed_edge_unique D.normalizedCover f f2 _ h hf2Rev)).elim
    have hfNotI : f ∉ (E.blocks i).excisedFaces := by
      rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hfNe1 h
      · exact hfNe2 (by simpa [f2, hkS] using h)
    obtain ⟨s, hs⟩ := backingFace_surviving_and_apex E hNoOOO hCm4 i f hfNotI hdir
    rw [hblk] at hs
    exact ⟨f, s, hs⟩
  | leaf4 _ _ => simp [isLeafBlock, hblk] at hNL
  | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hblk] at hNL

/-- Canonical surviving backing face for a non-leaf excision block `i: Fin B0`. -/
def blockBackingFace {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (i : Fin B0) (hNL : isLeafBlock (E.blocks i) = false) : D.Face :=
  (nonLeaf_block_backingFace_exists E hNoOOO hCm4 i hNL).choose

/-- Canonical surviving-shell apex of `blockBackingFace`. -/
def blockBackingApex {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (i : Fin B0) (hNL : isLeafBlock (E.blocks i) = false) : Fin D.m :=
  (nonLeaf_block_backingFace_exists E hNoOOO hCm4 i hNL).choose_spec.choose

theorem blockBackingFace_spec {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (i : Fin B0) (hNL : isLeafBlock (E.blocks i) = false) :
    blockBackingFace E hNoOOO hCm4 i hNL ∈ E.survivingFaces ∧
    blockBackingApex E hNoOOO hCm4 i hNL ∈ E.survivingShell ∧
    (blockBackingFace E hNoOOO hCm4 i hNL).val =
      {D.boundary.owner (E.blocks i).startIdx,
       D.boundary.owner (E.blocks (finRotate B0 i)).startIdx,
       blockBackingApex E hNoOOO hCm4 i hNL} ∧
    directedEdges (positiveTriangle (blockBackingFace E hNoOOO hCm4 i hNL)) =
      {(D.boundary.owner (E.blocks i).startIdx,
        D.boundary.owner (E.blocks (finRotate B0 i)).startIdx),
       (D.boundary.owner (E.blocks (finRotate B0 i)).startIdx,
        blockBackingApex E hNoOOO hCm4 i hNL),
       (blockBackingApex E hNoOOO hCm4 i hNL,
        D.boundary.owner (E.blocks i).startIdx)} :=
  (nonLeaf_block_backingFace_exists E hNoOOO hCm4 i hNL).choose_spec.choose_spec

/-- The set of surviving `SOO` backing faces over all non-leaf blocks of `E`. -/
def backingFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) : Finset D.Face :=
  (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = false).attach.image
    fun x => blockBackingFace E hNoOOO hCm4 x.val
      (by exact (Finset.mem_filter.mp x.property).2)

theorem blockBackingFace_inj {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {i₁ i₂ : Fin B0} (h1 : isLeafBlock (E.blocks i₁) = false)
    (h2 : isLeafBlock (E.blocks i₂) = false)
    (hEq : blockBackingFace E hNoOOO hCm4 i₁ h1 = blockBackingFace E hNoOOO hCm4 i₂ h2) :
    i₁ = i₂ := by
  have hsp1 := blockBackingFace_spec E hNoOOO hCm4 i₁ h1
  have hsp2 := blockBackingFace_spec E hNoOOO hCm4 i₂ h2
  have hdir2 : (D.boundary.owner (E.blocks i₂).startIdx,
      D.boundary.owner (E.blocks (finRotate B0 i₂)).startIdx) ∈
      directedEdges (positiveTriangle (blockBackingFace E hNoOOO hCm4 i₁ h1)) := by
    rw [hEq, hsp2.2.2.2]; simp
  rw [hsp1.2.2.2] at hdir2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir2
  rcases hdir2 with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
  · exact excisedComplex_startIdx_inj E (D.owner_injective ha).symm
  · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
      (D.boundary.owner_boundary _) (hb ▸ (Finset.mem_sdiff.mp hsp1.2.1).1)).elim
  · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
      (D.boundary.owner_boundary _) (ha ▸ (Finset.mem_sdiff.mp hsp1.2.1).1)).elim

theorem backingFaces_card_eq {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    (backingFaces E hNoOOO hCm4).card + E.excisedLeafSites.card = B0 := by
  unfold backingFaces
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, excisedComplex_leaves_card_eq_leafBlocks E]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = false)
        (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion :
        (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = false) ∪
        (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases isLeafBlock (E.blocks i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  · intro x y hxy
    exact Subtype.ext (blockBackingFace_inj E hNoOOO hCm4 _ _ hxy)

/-- **Master Excised 3-Way Surviving Face Partition Theorem**:
every surviving Delaunay face `f ∈ E.survivingFaces` lies in exactly one of the
three pairwise-disjoint families `patchCentralFaces E` (`0` boundary vertices),
`patchSsoFaces P` (`1` boundary vertex), or `backingFaces E` (`2` boundary vertices). -/
theorem excised_surviving_face_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) :
    Disjoint (patchCentralFaces E) (patchSsoFaces P) ∧
    Disjoint (patchCentralFaces E) (backingFaces E hNoOOO hCm4) ∧
    Disjoint (patchSsoFaces P) (backingFaces E hNoOOO hCm4) ∧
    patchCentralFaces E ∪ patchSsoFaces P ∪ backingFaces E hNoOOO hCm4 = E.survivingFaces := by
  have hBnd0 (f : D.Face) (hf : f ∈ patchCentralFaces E) : (f.val ∩ BoundarySites D).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro v hv
    exact (mem_interiorSites_iff D v).mp
      (excisedInteriorSites_subset_interior E ((Finset.mem_filter.mp hf).2 (Finset.mem_inter.mp hv).1))
      (Finset.mem_inter.mp hv).2
  have hBnd1 (f : D.Face) (hf : f ∈ patchSsoFaces P) : (f.val ∩ BoundarySites D).card = 1 := by
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hf
    have heq : (P.outsideFace idx).val ∩ BoundarySites D = {P.support idx} := by
      rw [P.outside_vertices idx]; ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have h1 : P.vertex idx ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp
          (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem idx)).1)
      have h2 : P.vertex (finRotate P.size idx) ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp
          (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1)
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact (h1 hb).elim
        · exact (h2 hb).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), P.support_outer idx⟩
    rw [heq, Finset.card_singleton]
  have hBnd2 (f : D.Face) (hf : f ∈ backingFaces E hNoOOO hCm4) : (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    have hsp := blockBackingFace_spec E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2
    have hB03 := excisedComplex_three_le_B0 E
    have hne : D.boundary.owner (E.blocks x.val).startIdx ≠
        D.boundary.owner (E.blocks (finRotate B0 x.val)).startIdx :=
      D.owner_injective.ne (excisedComplex_startIdx_inj E |>.ne
        (finRotate_ne_self_of_two_le (by omega) x.val).symm)
    have hnotB : blockBackingApex E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2 ∉
        BoundarySites D :=
      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
    have heq : (blockBackingFace E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2).val ∩
        BoundarySites D =
        {D.boundary.owner (E.blocks x.val).startIdx,
         D.boundary.owner (E.blocks (finRotate B0 x.val)).startIdx} := by
      rw [hsp.2.2.1]; ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnotB hb).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
        · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
    rw [heq, Finset.card_pair hne]
  have hd1 : Disjoint (patchCentralFaces E) (patchSsoFaces P) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by have := hBnd0 f h1; have := hBnd1 f h2; omega
  have hd2 : Disjoint (patchCentralFaces E) (backingFaces E hNoOOO hCm4) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by have := hBnd0 f h1; have := hBnd2 f h2; omega
  have hd3 : Disjoint (patchSsoFaces P) (backingFaces E hNoOOO hCm4) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by have := hBnd1 f h1; have := hBnd2 f h2; omega
  have hSub : patchCentralFaces E ∪ patchSsoFaces P ∪ backingFaces E hNoOOO hCm4 ⊆ E.survivingFaces := by
    refine Finset.union_subset (Finset.union_subset
      (patchCentralFaces_subset_surviving E hCm4)
      (patchSsoFaces_subset_surviving E hCm4 P)) ?_
    intro f hf; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact (blockBackingFace_spec E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2).1
  refine ⟨hd1, hd2, hd3, Finset.eq_of_subset_of_card_le hSub ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1, patchSsoFaces_card_eq P]
  have hcf := patchCentralFaces_card_eq D hT hConn E hCm4 hCoreE P
  have hbk := backingFaces_card_eq E hNoOOO hCm4
  have hexc := excisedComplex_excisedFaces_card hT E hCm4
  have hsh := survivingShell_card_add_leaves E
  have hsurv : E.survivingFaces.card + E.excisedFaces.card = Fintype.card D.Face := by
    unfold K4ExcisedComplex.survivingFaces
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have heu := face_count_euler D
  have hdec := site_decomposition D
  have hFcard : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
  omega

/-! ### Section 2B: Internal Excised Boundary Exclusion & Excised Outer-Fan Walk -/

private theorem list_mem_zip_tail_iff {α : Type*} [DecidableEq α] (xs : List α) (p : Sym2 α) :
    p ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2)) ↔
      ∃ (i : ℕ) (hi : i + 1 < xs.length), s(xs[i]'(by omega), xs[i + 1]'hi) = p := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest2 =>
      simp only [List.tail_cons] at ih
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl | ⟨i, hi, heq⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        cases i with
        | zero => exact Or.inl heq.symm
        | succ i' => exact Or.inr ⟨i', by simpa using hi, heq⟩

private theorem list_nodup_zip_head_neighbor {α : Type*} [DecidableEq α]
    {a x1 y : α} {rest : List α}
    (hnd : (a :: x1 :: rest).Nodup)
    (hmem : s(a, y) ∈ ((a :: x1 :: rest).zip (x1 :: rest)).map (fun ab => s(ab.1, ab.2))) :
    y = x1 := by
  have hmem' : s(a, y) ∈ ((a :: x1 :: rest).zip (a :: x1 :: rest).tail).map (fun ab => s(ab.1, ab.2)) := hmem
  rw [list_mem_zip_tail_iff] at hmem'
  obtain ⟨i, hi, heq⟩ := hmem'
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.symm
    · exact ((List.nodup_cons.mp hnd).1 (by simp [h2])).elim
  | succ i' =>
    exfalso
    have hnot : a ∉ x1 :: rest := (List.nodup_cons.mp hnd).1
    simp only [List.getElem_cons_succ, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hnot (h1 ▸ List.getElem_mem (by simpa using Nat.lt_of_succ_lt hi))
    · exact hnot (h2 ▸ List.mem_cons_of_mem x1 (List.getElem_mem (by simpa using hi)))

private theorem path_len_two_of_adj_ends {α : Type*} [DecidableEq α]
    {xs : List α} {a b : α}
    (hnd : xs.Nodup) (hlen : 2 ≤ xs.length)
    (hhead : xs.head? = some a) (hlast : xs.getLast? = some b)
    (hadj : s(a, b) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2))) :
    xs = [a, b] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    rcases hhead with rfl
    have hx1 : b = x1 := list_nodup_zip_head_neighbor hnd hadj
    subst hx1
    cases rest with
    | nil => rfl
    | cons x2 rest2 =>
      exfalso
      have hne : (x2 :: rest2) ≠ [] := List.cons_ne_nil _ _
      have hmemLast : b ∈ x2 :: rest2 := by
        have hgl : (b :: x2 :: rest2).getLast (List.cons_ne_nil _ _) = b := by
          have h1 := List.getLast?_eq_some_getLast (l := x0 :: b :: x2 :: rest2) (List.cons_ne_nil _ _)
          rw [hlast, Option.some.injEq] at h1
          simpa using h1.symm
        rw [List.getLast_cons hne] at hgl
        rw [← hgl]; exact List.getLast_mem hne
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hmemLast

private theorem path_len_three_of_adj_mid {α : Type*} [DecidableEq α]
    {xs : List α} {a m b : α}
    (hnd : xs.Nodup) (hlen : 2 ≤ xs.length)
    (hhead : xs.head? = some a) (hlast : xs.getLast? = some b)
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hadj1 : s(a, m) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2)))
    (hadj2 : s(m, b) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2))) :
    xs = [a, m, b] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    rcases hhead with rfl
    have hx1 : m = x1 := list_nodup_zip_head_neighbor hnd hadj1
    subst hx1
    cases rest with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact (hmb hlast).elim
    | cons x2 rest2 =>
      have hnd1 : (m :: x2 :: rest2).Nodup := (List.nodup_cons.mp hnd).2
      have hmem2 : s(m, b) ∈ ((m :: x2 :: rest2).zip (x2 :: rest2)).map (fun ab => s(ab.1, ab.2)) := by
        rw [List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons] at hadj2
        rcases hadj2 with heq | htail
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hma h1
          · exact hab h2.symm
        · exact htail
      have hx2 : b = x2 := list_nodup_zip_head_neighbor hnd1 hmem2
      subst hx2
      cases rest2 with
      | nil => rfl
      | cons x3 rest3 =>
        exfalso
        have hne : (x3 :: rest3) ≠ [] := List.cons_ne_nil _ _
        have hmemLast : b ∈ x3 :: rest3 := by
          have h1 := List.getLast?_eq_some_getLast (l := x0 :: m :: b :: x3 :: rest3) (List.cons_ne_nil _ _)
          rw [hlast, Option.some.injEq] at h1
          have hgl : (x3 :: rest3).getLast hne = b := by simpa [hne] using h1.symm
          rw [← hgl]; exact List.getLast_mem hne
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd1).2).1 hmemLast

private theorem boundary_link_mem_zip_of_face {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) (xs : List (Neighbor D.center (D.boundary.owner k)))
    (hfaces : (Finset.univ.filter (fun f : D.Face => D.boundary.owner k ∈ f.val)).image Subtype.val =
      ((xs.zip xs.tail).map
        (fun ab => ({D.boundary.owner k, ab.1.val, ab.2.val} : Finset (Fin D.m)))).toFinset)
    {f : D.Face} {u v : Fin D.m}
    (hu : u ≠ D.boundary.owner k) (hv : v ≠ D.boundary.owner k)
    (hf : f.val = {D.boundary.owner k, u, v}) :
    s(u, v) ∈ ((xs.map Subtype.val).zip (xs.map Subtype.val).tail).map (fun ab => s(ab.1, ab.2)) := by
  have hmemL : f.val ∈ (Finset.univ.filter (fun g : D.Face => D.boundary.owner k ∈ g.val)).image Subtype.val :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rw [hf]; simp⟩, rfl⟩
  rw [hfaces, List.mem_toFinset, List.mem_map] at hmemL
  obtain ⟨⟨a, b⟩, habZ, habEq⟩ := hmemL
  rw [hf] at habEq
  have hpair : ({a.val, b.val} : Finset (Fin D.m)) = {u, v} := by
    have haNe : a.val ≠ D.boundary.owner k := a.property.1.symm
    have hbNe : b.val ≠ D.boundary.owner k := b.property.1.symm
    ext z
    have hz : z ∈ ({D.boundary.owner k, a.val, b.val} : Finset (Fin D.m)) ↔
        z ∈ ({D.boundary.owner k, u, v} : Finset (Fin D.m)) := by rw [habEq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    constructor
    · rintro (rfl | rfl)
      · exact (hz.mp (Or.inr (Or.inl rfl))).resolve_left haNe
      · exact (hz.mp (Or.inr (Or.inr rfl))).resolve_left hbNe
    · rintro (rfl | rfl)
      · exact (hz.mpr (Or.inr (Or.inl rfl))).resolve_left hu
      · exact (hz.mpr (Or.inr (Or.inr rfl))).resolve_left hv
  have hsym : s(a.val, b.val) = s(u, v) := by
    rw [Sym2.eq_iff]
    have ha := (Finset.ext_iff.mp hpair a.val).mp (by simp)
    have hb := (Finset.ext_iff.mp hpair b.val).mp (by simp)
    have huM := (Finset.ext_iff.mp hpair u).mpr (by simp)
    have hvM := (Finset.ext_iff.mp hpair v).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb huM hvM
    tauto
  rw [← hsym]
  have hmapZ : ∀ l : List (Neighbor D.center (D.boundary.owner k)),
      (l.map Subtype.val).zip (l.map Subtype.val).tail =
      (l.zip l.tail).map (fun ab => (ab.1.val, ab.2.val)) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y rest2 =>
        simp only [List.map_cons, List.tail_cons, List.zip_cons_cons] at ih ⊢
        congr 1
  rw [hmapZ xs, List.map_map]
  exact List.mem_map.mpr ⟨(a, b), habZ, rfl⟩

private theorem boundary_neighbors_subset_of_face2 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B)
    (hf : ∃ f : D.Face, f.val =
      {D.boundary.owner k, D.boundary.owner (D.boundary.next k), D.boundary.owner (ownerPrev D k)}) :
    ∀ w : Fin D.m, VoronoiAdjacent D.center (D.boundary.owner k) w →
      w = D.boundary.owner (D.boundary.next k) ∨ w = D.boundary.owner (ownerPrev D k) := by
  obtain ⟨xs, hnd, hlen, hhead, hlast, hfull, _, hfaces⟩ :=
    exists_ordered_boundary_link D.boundary D.normalizedCover D.rho_half k
  have hprevEq : prev D.boundary k = ownerPrev D k := by
    apply D.boundary.next_injective; rw [next_prev, ownerNext_ownerPrev]
  have hheadV : (xs.map Subtype.val).head? = some (D.boundary.owner (D.boundary.next k)) := by
    rw [List.head?_map, hhead]; rfl
  have hlastV : (xs.map Subtype.val).getLast? = some (D.boundary.owner (ownerPrev D k)) := by
    rw [List.getLast?_map, hlast]; simp [prevNeighbor, hprevEq]
  have hndV : (xs.map Subtype.val).Nodup := hnd.map Subtype.val_injective
  obtain ⟨f, hfVal⟩ := hf
  have hneN : D.boundary.owner (D.boundary.next k) ≠ D.boundary.owner k :=
    (nextNeighbor D.boundary D.normalizedCover D.rho_half k).property.1.symm
  have hneP : D.boundary.owner (ownerPrev D k) ≠ D.boundary.owner k := by
    rw [← hprevEq]; exact (prevNeighbor D.boundary D.normalizedCover D.rho_half k).property.1.symm
  have hadj := boundary_link_mem_zip_of_face D k xs hfaces hneN hneP hfVal
  have hxsEq := path_len_two_of_adj_ends hndV (by simpa using hlen) hheadV hlastV hadj
  intro w hw
  have hmem : w ∈ xs.map Subtype.val := List.mem_map.mpr ⟨⟨w, hw⟩, hfull ⟨w, hw⟩, rfl⟩
  rw [hxsEq] at hmem
  simpa using hmem

private theorem boundary_neighbors_subset_of_face3 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) (m : Fin D.m)
    (hmK : m ≠ D.boundary.owner k)
    (hmN : m ≠ D.boundary.owner (D.boundary.next k))
    (hmP : m ≠ D.boundary.owner (ownerPrev D k))
    (hf1 : ∃ f1 : D.Face, f1.val = {D.boundary.owner k, D.boundary.owner (D.boundary.next k), m})
    (hf2 : ∃ f2 : D.Face, f2.val = {D.boundary.owner k, m, D.boundary.owner (ownerPrev D k)}) :
    ∀ w : Fin D.m, VoronoiAdjacent D.center (D.boundary.owner k) w →
      w = D.boundary.owner (D.boundary.next k) ∨ w = m ∨ w = D.boundary.owner (ownerPrev D k) := by
  obtain ⟨xs, hnd, hlen, hhead, hlast, hfull, _, hfaces⟩ :=
    exists_ordered_boundary_link D.boundary D.normalizedCover D.rho_half k
  have hprevEq : prev D.boundary k = ownerPrev D k := by
    apply D.boundary.next_injective; rw [next_prev, ownerNext_ownerPrev]
  have hheadV : (xs.map Subtype.val).head? = some (D.boundary.owner (D.boundary.next k)) := by
    rw [List.head?_map, hhead]; rfl
  have hlastV : (xs.map Subtype.val).getLast? = some (D.boundary.owner (ownerPrev D k)) := by
    rw [List.getLast?_map, hlast]; simp [prevNeighbor, hprevEq]
  have hndV : (xs.map Subtype.val).Nodup := hnd.map Subtype.val_injective
  have hneN : D.boundary.owner (D.boundary.next k) ≠ D.boundary.owner k :=
    (nextNeighbor D.boundary D.normalizedCover D.rho_half k).property.1.symm
  have hneP : D.boundary.owner (ownerPrev D k) ≠ D.boundary.owner k := by
    rw [← hprevEq]; exact (prevNeighbor D.boundary D.normalizedCover D.rho_half k).property.1.symm
  have hneNP : D.boundary.owner (D.boundary.next k) ≠ D.boundary.owner (ownerPrev D k) := by
    intro h
    have h1 := D.owner_injective h
    have h2 : ownerStep D 2 (ownerPrev D k) = ownerStep D 0 (ownerPrev D k) := by
      rw [ownerStep_two_ownerPrev, h1]; rfl
    have h7 := seven_le_boundary D
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h2
    have := (boundaryShift_eq_iff D (ownerPrev D k) (by omega) (by omega)).mp h2
    omega
  obtain ⟨f1, hf1Val⟩ := hf1
  obtain ⟨f2, hf2Val⟩ := hf2
  have hadj1 := boundary_link_mem_zip_of_face D k xs hfaces hneN hmK hf1Val
  have hadj2 := boundary_link_mem_zip_of_face D k xs hfaces hmK hneP hf2Val
  have hxsEq := path_len_three_of_adj_mid hndV (by simpa using hlen) hheadV hlastV
    hmN hmP hneNP hadj1 hadj2
  intro w hw
  have hmem : w ∈ xs.map Subtype.val := List.mem_map.mpr ⟨⟨w, hw⟩, hfull ⟨w, hw⟩, rfl⟩
  rw [hxsEq] at hmem
  simpa using hmem

/-- No internal boundary owner `O_{start b + t}` (`1 ≤ t < stepLen`) of any
excised block `b: Fin B0` can be adjacent to any surviving shell site. -/
theorem internal_excised_boundary_no_surviving_shell {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (b : Fin B0) (t : ℕ) (ht1 : 1 ≤ t) (htL : t < (E.blocks b).stepLen)
    {s : Fin D.m} (hs : s ∈ E.survivingShell) :
    ¬ VoronoiAdjacent D.center (D.boundary.owner (ownerStep D t (E.blocks b).startIdx)) s := by
  have hsNotB : s ∉ BoundarySites D :=
    Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hs).1
  cases hblk : E.blocks b with
  | ordinary _ => simp [K4ExcisionBlock.stepLen, hblk] at htL; omega
  | singleEar kEar hEar =>
    simp only [K4ExcisionBlock.stepLen, hblk] at htL
    have htEq : t = 1 := by omega
    subst htEq
    have hk : ownerStep D 1 (K4ExcisionBlock.singleEar kEar hEar).startIdx = kEar :=
      ownerNext_ownerPrev D kEar
    rw [hk]
    intro hadj
    have hsub := boundary_neighbors_subset_of_face2 D kEar
      ⟨boundaryEdgeFace D kEar, by
        rw [rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
    rcases hsub with rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
  | forwardQuad kEar hQ =>
    simp only [K4ExcisionBlock.stepLen, hblk] at htL
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · have hk : ownerStep D 1 (K4ExcisionBlock.forwardQuad kEar hQ).startIdx = kEar :=
        ownerNext_ownerPrev D kEar
      rw [hk]; intro hadj
      have hsub := boundary_neighbors_subset_of_face2 D kEar
        ⟨boundaryEdgeFace D kEar, by
          rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
      rcases hsub with rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
    · have hk : ownerStep D 2 (K4ExcisionBlock.forwardQuad kEar hQ).startIdx = D.boundary.next kEar :=
        ownerStep_two_ownerPrev D kEar
      rw [hk]; intro hadj
      let k := D.boundary.next kEar
      have hprevK : ownerPrev D k = kEar := ownerPrev_ownerNext D kEar
      have hnextK : D.boundary.next k = boundaryShift D kEar 2 := by
        dsimp [k]; rw [← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
      have hmK : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner k :=
        D.owner_injective.ne (by
          dsimp [k]; rw [← ownerStep_two_ownerPrev]
          exact ownerStep_ne_of_lt_four D _ (a := 0) (b := 2) (by omega) (by omega) (by omega))
      have hmN : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner (D.boundary.next k) := by
        rw [hnextK]; apply D.owner_injective.ne
        have h3 : ownerStep D 3 (ownerPrev D kEar) = boundaryShift D kEar 2 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D kEar) = kEar from ownerNext_ownerPrev D kEar,
            ownerStep_eq_boundaryShift]
        rw [← h3]
        exact ownerStep_ne_of_lt_four D _ (a := 0) (b := 3) (by omega) (by omega) (by omega)
      have hmP : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner (ownerPrev D k) := by
        rw [hprevK]; apply D.owner_injective.ne
        intro hEq
        have h1 : ownerStep D 0 (ownerPrev D kEar) = ownerStep D 1 (ownerPrev D kEar) :=
          hEq.trans (ownerNext_ownerPrev D kEar).symm
        exact ownerStep_ne_of_lt_four D (ownerPrev D kEar) (a := 0) (b := 1)
          (by omega) (by omega) (by omega) h1
      have hsub := boundary_neighbors_subset_of_face3 D k (D.boundary.owner (ownerPrev D kEar))
        hmK hmN hmP
        ⟨boundaryEdgeFace D k, by
          rw [forwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, ← hnextK]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        ⟨boundaryEdgeFace D kEar, by
          rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev, hprevK]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
      rcases hsub with rfl | rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
  | backwardQuad kEar hQ =>
    simp only [K4ExcisionBlock.stepLen, hblk] at htL
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · have hk : ownerStep D 1 (K4ExcisionBlock.backwardQuad kEar hQ).startIdx = ownerPrev D kEar :=
        ownerNext_ownerPrev D (ownerPrev D kEar)
      rw [hk]; intro hadj
      let k := ownerPrev D kEar
      have hnextK : D.boundary.next k = kEar := ownerNext_ownerPrev D kEar
      have hmK : D.boundary.owner (D.boundary.next kEar) ≠ D.boundary.owner k :=
        D.owner_injective.ne (by
          rw [← ownerStep_two_ownerPrev]
          exact ownerStep_ne_of_lt_four D _ (a := 2) (b := 0) (by omega) (by omega) (by omega))
      have hmN : D.boundary.owner (D.boundary.next kEar) ≠ D.boundary.owner (D.boundary.next k) := by
        rw [hnextK]; apply D.owner_injective.ne
        exact ownerStep_ne_of_lt_four D kEar (a := 1) (b := 0) (by omega) (by omega) (by omega)
      have hmP : D.boundary.owner (D.boundary.next kEar) ≠ D.boundary.owner (ownerPrev D k) := by
        apply D.owner_injective.ne
        have h3 : ownerStep D 3 (ownerPrev D k) = D.boundary.next kEar := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D k) = k from ownerNext_ownerPrev D k,
            ownerStep_two_ownerPrev]
        rw [← h3]
        exact ownerStep_ne_of_lt_four D _ (a := 3) (b := 0) (by omega) (by omega) (by omega)
      have hsub := boundary_neighbors_subset_of_face3 D k (D.boundary.owner (D.boundary.next kEar))
        hmK hmN hmP
        ⟨boundaryEdgeFace D kEar, by
          rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev, hnextK]⟩
        ⟨boundaryEdgeFace D (ownerPrev D k), by
          dsimp [k]; rw [← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
            backwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
      rcases hsub with rfl | rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
    · have hk : ownerStep D 2 (K4ExcisionBlock.backwardQuad kEar hQ).startIdx = kEar := by
        change D.boundary.next (ownerStep D 1 (ownerPrev D (ownerPrev D kEar))) = kEar
        rw [show ownerStep D 1 (ownerPrev D (ownerPrev D kEar)) = ownerPrev D kEar from
          ownerNext_ownerPrev D _, ownerNext_ownerPrev]
      rw [hk]; intro hadj
      have hsub := boundary_neighbors_subset_of_face2 D kEar
        ⟨boundaryEdgeFace D kEar, by
          rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
      rcases hsub with rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
  | leaf4 lf pp =>
    simp only [K4ExcisionBlock.stepLen, hblk] at htL
    have htEq : t = 1 := by omega
    subst htEq
    have hk : ownerStep D 1 (K4ExcisionBlock.leaf4 lf pp).startIdx = D.boundary.next lf.k0 := rfl
    rw [hk]; intro hadj
    let k := D.boundary.next lf.k0
    have hprevK : ownerPrev D k = lf.k0 := ownerPrev_ownerNext D lf.k0
    have hnextK : D.boundary.next k = ownerStep D 2 lf.k0 := rfl
    have hxNB : ∀ u : Fin D.B, lf.x ≠ D.boundary.owner u := fun u h =>
      (mem_interiorSites_iff D lf.x).mp (ShellSites_subset_interior D lf.x_shell)
        (h ▸ D.boundary.owner_boundary u)
    have hsub := boundary_neighbors_subset_of_face3 D k lf.x (hxNB _) (hxNB _) (hxNB _)
      ⟨lf.f3, by
        rw [lf.hf3_val, hnextK]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      ⟨lf.f2, by
        rw [lf.hf2_val, hprevK]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ s hadj
    rcases hsub with rfl | rfl | rfl
    · exact hsNotB (D.boundary.owner_boundary _)
    · exact (Finset.mem_sdiff.mp hs).2
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by rw [hblk, K4ExcisionBlock.excisedLeaves]; simp⟩)
    · exact hsNotB (D.boundary.owner_boundary _)
  | leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ _ =>
    simp only [K4ExcisionBlock.stepLen, hblk] at htL
    have hw := hCm4 b; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · exact (hw.2.2.2.2.2.2.2.2.2.1 s hs).1
    · exact (hw.2.2.2.2.2.2.2.2.2.1 s hs).2

/-- Every excised-patch rim supporter `P.support idx` is the start owner of a
unique excision block `b: Fin B0`. -/
theorem exists_supBlkIdx {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) (idx : Fin P.size) :
    ∃ b : Fin B0, D.boundary.owner (E.blocks b).startIdx = P.support idx := by
  have hmemB : P.support idx ∈ BoundarySites D := P.support_outer idx
  obtain ⟨k, hkEq⟩ := (mem_BoundarySites_iff D (P.support idx)).mp hmemB
  have hkCov : k ∈ (Finset.univ : Finset (Fin B0)).biUnion fun b => (E.blocks b).excisedBndEdges := by
    rw [E.bnd_cover]; exact Finset.mem_univ k
  obtain ⟨b, _, hkb⟩ := Finset.mem_biUnion.mp hkCov
  rw [excisedBlock_bndEdges_eq_image] at hkb
  obtain ⟨⟨t, htL⟩, _, htEq⟩ := Finset.mem_image.mp hkb
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨b, by simpa [ownerStep] using (congrArg D.boundary.owner htEq).trans hkEq⟩
  · exfalso
    have hsSurv : P.vertex idx ∈ E.survivingShell := by
      rw [← excisedInteriorSites_inter_shell E]; exact P.vertex_mem idx
    have hadj : VoronoiAdjacent D.center (P.support idx) (P.vertex idx) :=
      adjacent_of_face D (P.outsideFace idx)
        (fun h => (mem_interiorSites_iff D _).mp
          (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem idx)).1)
          (h ▸ P.support_outer idx))
        (by rw [P.outside_vertices idx]; simp)
        (by rw [P.outside_vertices idx]; simp)
    rw [← hkEq, ← htEq] at hadj
    exact internal_excised_boundary_no_surviving_shell E hCm4 b t (by omega) htL hsSurv hadj

/-- Canonical block index `supBlkIdx` supporting the `idx`-th rim edge of `P`. -/
def supBlkIdx {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) (idx : Fin P.size) :
    Fin B0 :=
  (exists_supBlkIdx E hCm4 P idx).choose

theorem owner_supBlkIdx {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) (idx : Fin P.size) :
    D.boundary.owner (E.blocks (supBlkIdx E hCm4 P idx)).startIdx = P.support idx :=
  (exists_supBlkIdx E hCm4 P idx).choose_spec

theorem excisedFace_disjoint_deep {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {f : D.Face} (hf : f ∈ E.excisedFaces) :
    Disjoint f.val (DeepSites D) := by
  obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf
  have hnb (k : Fin D.B) : D.boundary.owner k ∉ DeepSites D :=
    Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary k)
  cases hblk : E.blocks j with
  | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk] at hfj
  | singleEar kEar hEar =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfj
    rw [Finset.disjoint_left]; intro x hx hxD
    rw [hfj, rawOOOEars_face_val D hEar] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hnb _ hxD
  | forwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    rw [Finset.disjoint_left]; intro x hx hxD
    rcases hfj with rfl | rfl
    · rw [rawOOOEars_face_val D hQ.1] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hnb _ hxD
    · rw [forwardQuadCap_face_val D hQ] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hnb _ hxD
  | backwardQuad kEar hQ =>
    rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfj
    rw [Finset.disjoint_left]; intro x hx hxD
    rcases hfj with rfl | rfl
    · rw [rawOOOEars_face_val D hQ.1] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hnb _ hxD
    · rw [← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
        backwardQuadCap_face_val D hQ] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hnb _ hxD
  | leaf4 lf _ =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfj
    have hpS : lf.p ∈ ShellSites D :=
      (mem_ShellSites_iff D lf.p).mpr ⟨lf.p_int, D.boundary.owner lf.k0,
        D.boundary.owner_boundary lf.k0, lf.adjacencies.1⟩
    rw [Finset.disjoint_left]; intro x hx hxD
    rcases hfj with rfl | rfl | rfl | rfl
    · rw [lf.hf1_val] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpS hxD
      · exact hnb _ hxD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hxD
    · rw [lf.hf2_val] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hxD
      · exact hnb _ hxD
      · exact hnb _ hxD
    · rw [lf.hf3_val] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hxD
      · exact hnb _ hxD
      · exact hnb _ hxD
    · rw [lf.hf4_val] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell hxD
      · exact hnb _ hxD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hpS hxD
  | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ excFaces =>
    rw [hblk, K4ExcisionBlock.excisedFaces] at hfj
    have hw := hCm4 j; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    exact hw.2.2.2.2.2.2.2.2.1 f hfj

theorem excisedFace_interior_card_le_one {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {f : D.Face} (hf : f ∈ E.excisedFaces) :
    (f.val ∩ excisedInteriorSites E).card ≤ 1 := by
  have hsub : f.val ∩ excisedInteriorSites E ⊆ f.val ∩ E.survivingShell := by
    intro x hx
    obtain ⟨hxF, hxI⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hxI with hxD | hxS
    · exact (Finset.disjoint_left.mp (excisedFace_disjoint_deep E hCm4 hf) hxF hxD).elim
    · exact Finset.mem_inter.mpr ⟨hxF, hxS⟩
  exact (Finset.card_le_card hsub).trans (excisedFace_survivingShell_card_le_one E hCm4 hf)

/-- Unified star-pair characterization of BOTH leaf block variants (`.leaf4` and
`.leaf4Cm4`) around their surviving-shell parent site `p`. -/
theorem leaf_block_star_pair {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (b : Fin B0) (hL : isLeafBlock (E.blocks b) = true) :
    ∃ (p x : Fin D.m) (fStart fEnd : D.Face),
      p ∈ E.survivingShell ∧
      x ∈ E.excisedLeafSites ∧
      blockLeafParent (E.blocks b) = some p ∧
      fStart ∈ (E.blocks b).excisedFaces ∧
      fEnd ∈ (E.blocks b).excisedFaces ∧
      directedEdges (positiveTriangle fStart) =
        {(p, D.boundary.owner (E.blocks b).startIdx),
         (D.boundary.owner (E.blocks b).startIdx, x),
         (x, p)} ∧
      directedEdges (positiveTriangle fEnd) =
        {(p, x),
         (x, D.boundary.owner (E.blocks (finRotate B0 b)).startIdx),
         (D.boundary.owner (E.blocks (finRotate B0 b)).startIdx, p)} ∧
      (∀ f ∈ (E.blocks b).excisedFaces, ∀ q ∈ E.survivingShell,
        q ∈ f.val → q = p ∧ (f = fStart ∨ f = fEnd)) := by
  have hch := E.chained b
  have hnb (k : Fin D.B) : D.boundary.owner k ∉ E.survivingShell := fun hm =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D)
      (D.boundary.owner_boundary k) (Finset.mem_sdiff.mp hm).1
  cases hblk : E.blocks b with
  | ordinary _ => simp [isLeafBlock, hblk] at hL
  | singleEar _ _ => simp [isLeafBlock, hblk] at hL
  | forwardQuad _ _ => simp [isLeafBlock, hblk] at hL
  | backwardQuad _ _ => simp [isLeafBlock, hblk] at hL
  | leaf4 lf _ =>
    have hpSurv : lf.p ∈ E.survivingShell :=
      blockLeafParent_mem_survivingShell E hCm4 (i := b) (by simp [blockLeafParent, hblk])
    have hxExc : lf.x ∈ E.excisedLeafSites :=
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by rw [hblk, K4ExcisionBlock.excisedLeaves]; simp⟩
    have hxNS : lf.x ∉ E.survivingShell := fun hm => (Finset.mem_sdiff.mp hm).2 hxExc
    have hsd := lf.sites_distinct
    have hkEnd : (E.blocks (finRotate B0 b)).startIdx = ownerStep D 2 lf.k0 := by
      rw [← hch, hblk]; rfl
    have hdir1 : directedEdges (positiveTriangle lf.f1) =
        {(lf.p, D.boundary.owner lf.k0), (D.boundary.owner lf.k0, lf.x), (lf.x, lf.p)} :=
      directedEdges_of_val_and_edge lf.p_ne_x.symm hsd.2.2.2.1 lf.hf1_val lf.hf1_dir
    have hdir4 : directedEdges (positiveTriangle lf.f4) =
        {(lf.p, lf.x), (lf.x, D.boundary.owner (ownerStep D 2 lf.k0)),
         (D.boundary.owner (ownerStep D 2 lf.k0), lf.p)} := by
      have h1 := directedEdges_of_val_and_edge hsd.2.2.2.2.2.1 lf.p_ne_x.symm
        (by rw [lf.hf4_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        lf.hf4_dir
      rw [h1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    refine ⟨lf.p, lf.x, lf.f1, lf.f4, hpSurv, hxExc, by simp [blockLeafParent],
      by simp [K4ExcisionBlock.excisedFaces], by simp [K4ExcisionBlock.excisedFaces],
      by simpa [K4ExcisionBlock.startIdx] using hdir1,
      by rw [hkEnd]; exact hdir4, ?_⟩
    intro f hf q hq hqf
    simp only [K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [lf.hf1_val] at hqf; simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
      rcases hqf with rfl | rfl | rfl
      · exact ⟨rfl, Or.inl rfl⟩
      · exact (hnb _ hq).elim
      · exact (hxNS hq).elim
    · rw [lf.hf2_val] at hqf; simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
      rcases hqf with rfl | rfl | rfl
      · exact (hxNS hq).elim
      · exact (hnb _ hq).elim
      · exact (hnb _ hq).elim
    · rw [lf.hf3_val] at hqf; simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
      rcases hqf with rfl | rfl | rfl
      · exact (hxNS hq).elim
      · exact (hnb _ hq).elim
      · exact (hnb _ hq).elim
    · rw [lf.hf4_val] at hqf; simp only [Finset.mem_insert, Finset.mem_singleton] at hqf
      rcases hqf with rfl | rfl | rfl
      · exact (hxNS hq).elim
      · exact (hnb _ hq).elim
      · exact ⟨rfl, Or.inr rfl⟩
  | leaf4Cm4 kStart _ leafSite _ padV _ _ _ _ _ excFaces =>
    have hw := hCm4 b; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
    obtain ⟨fStart, fEnd, hfS_in, hfE_in, hfS_val, hfE_val, hfS_dir, hfE_dir, hOnly⟩ :=
      hw.2.2.2.2.2.2.2.2.2.2
    have hxExc : leafSite ∈ E.excisedLeafSites :=
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by rw [hblk, K4ExcisionBlock.excisedLeaves]; simp⟩
    have hxS : leafSite ∈ ShellSites D := (Finset.mem_filter.mp hw.2.1).1
    have hpx : leafSite ≠ padV.1 := fun h => (Finset.mem_sdiff.mp hw.2.2.1).2 (h ▸ hxExc)
    have hxNB : ∀ u : Fin D.B, leafSite ≠ D.boundary.owner u := fun u h =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary u) (h ▸ hxS)
    have hkEnd : (E.blocks (finRotate B0 b)).startIdx = ownerStep D 3 kStart := by
      rw [← hch, hblk]; rfl
    have hdirS : directedEdges (positiveTriangle fStart) =
        {(padV.1, D.boundary.owner kStart), (D.boundary.owner kStart, leafSite), (leafSite, padV.1)} :=
      directedEdges_of_val_and_edge hpx (hxNB kStart) hfS_val hfS_dir
    have hdirE : directedEdges (positiveTriangle fEnd) =
        {(padV.1, leafSite), (leafSite, D.boundary.owner (ownerStep D 3 kStart)),
         (D.boundary.owner (ownerStep D 3 kStart), padV.1)} := by
      have h1 := directedEdges_of_val_and_edge (hxNB _) hpx
        (by rw [hfE_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        hfE_dir
      rw [h1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    refine ⟨padV.1, leafSite, fStart, fEnd, hw.2.2.1, hxExc, by simp [blockLeafParent],
      hfS_in, hfE_in, by simpa [K4ExcisionBlock.startIdx] using hdirS, by rw [hkEnd]; exact hdirE, ?_⟩
    intro f hf q hq hqf
    have hqp : q = padV.1 := Finset.mem_singleton.mp (hw.2.2.2.2.2.2.2.1 f hf (Finset.mem_inter.mpr ⟨hqf, hq⟩))
    subst hqp
    exact ⟨rfl, hOnly f hf hqf⟩

/-- Complete outer-fan data around a surviving shell vertex `s = P.vertex idx`
across all 6 `K4ExcisionBlock` variants. -/
structure ExcisedVertexFanData {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E)) (idx : Fin P.size) where
  fanFaces : List D.Face
  fanBnds : List (Fin B0)
  fanPads : List (Fin B0)
  bnds_eq_arc : fanBnds =
    (List.finRange fanBnds.length).map fun r =>
      (finRotate B0)^[r.val] (supBlkIdx E hCm4 P ((finRotate P.size).symm idx))
  bnds_end :
    (finRotate B0)^[fanBnds.length] (supBlkIdx E hCm4 P ((finRotate P.size).symm idx)) =
      supBlkIdx E hCm4 P idx
  bnds_nodup : fanBnds.Nodup
  faces_nodup : fanFaces.Nodup
  pads_nodup : fanPads.Nodup
  bnds_len_eq : fanBnds.length = fanFaces.length + fanPads.length
  mem_faces_iff : ∀ f : D.Face, f ∈ fanFaces ↔
    ∃ (b : Fin B0) (hNL : isLeafBlock (E.blocks b) = false),
      f = blockBackingFace E hNoOOO hCm4 b hNL ∧
      blockBackingApex E hNoOOO hCm4 b hNL = P.vertex idx
  mem_pads_iff : ∀ b : Fin B0, b ∈ fanPads ↔
    blockLeafParent (E.blocks b) = some (P.vertex idx)
  mem_bnds_iff : ∀ b : Fin B0, b ∈ fanBnds ↔
    (∃ hNL : isLeafBlock (E.blocks b) = false,
      blockBackingApex E hNoOOO hCm4 b hNL = P.vertex idx) ∨
    blockLeafParent (E.blocks b) = some (P.vertex idx)
  deg_eq :
    siteDegree D (P.vertex idx) =
      (neighbors D.center (P.vertex idx) ∩ excisedInteriorSites E).card +
        fanBnds.length + fanPads.length + 1
  fanDegree_le_faces : fanDegree D (P.vertex idx) ≤ fanFaces.length

/-- Outer-arc strong-induction step walking CCW from `t` (`0 ≤ t ≤ m`)
to `m = d01 - 1` around `s = P.vertex idx`. -/
theorem excised_outer_arc_walk {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (hPart : patchCentralFaces E ∪ patchSsoFaces P ∪ backingFaces E hNoOOO hCm4 = E.survivingFaces)
    (idx : Fin P.size)
    {deg : ℕ} (_hdeg4 : 4 ≤ deg)
    (v : Fin deg → Neighbor D.center (P.vertex idx))
    (hv_inj : Function.Injective v)
    (F : Fin deg ≃ {f : D.Face // P.vertex idx ∈ f.val})
    (hstep_dir : ∀ j : Fin deg,
      directedEdges (positiveTriangle (F j).val) =
        {(P.vertex idx, (v j).val),
         ((v j).val, (v (finRotate deg j)).val),
         ((v (finRotate deg j)).val, P.vertex idx)})
    (j0 j1 : Fin deg) (hFj1 : (F j1).val = P.outsideFace idx)
    (d01 : ℕ) (hd01_pos : 1 ≤ d01) (hd01_lt : d01 < deg)
    (hrot_j0_j1 : (finRotate deg)^[d01] j0 = j1)
    (hv_j1 : (v j1).val = D.boundary.owner (E.blocks (supBlkIdx E hCm4 P idx)).startIdx) :
    ∀ (rem : ℕ) (t : ℕ) (b : Fin B0),
      t + rem = d01 - 1 →
      (v ((finRotate deg)^[1 + t] j0)).val = D.boundary.owner (E.blocks b).startIdx →
      ∃ (fs : List D.Face) (bs : List (Fin B0)) (ps : List (Fin B0)),
        bs = (List.finRange bs.length).map (fun r => (finRotate B0)^[r.val] b) ∧
        (finRotate B0)^[bs.length] b = supBlkIdx E hCm4 P idx ∧
        bs.Nodup ∧ fs.Nodup ∧ ps.Nodup ∧
        bs.length + ps.length = rem ∧
        bs.length = fs.length + ps.length ∧
        (∀ f ∈ fs, ∃ (c : Fin B0) (hNL : isLeafBlock (E.blocks c) = false),
          c ∈ bs ∧ f = blockBackingFace E hNoOOO hCm4 c hNL ∧
          blockBackingApex E hNoOOO hCm4 c hNL = P.vertex idx) ∧
        (∀ c ∈ bs, ∀ hNL : isLeafBlock (E.blocks c) = false,
          blockBackingFace E hNoOOO hCm4 c hNL ∈ fs ∧
          blockBackingApex E hNoOOO hCm4 c hNL = P.vertex idx) ∧
        (∀ c ∈ ps, c ∈ bs ∧ blockLeafParent (E.blocks c) = some (P.vertex idx)) ∧
        (∀ c ∈ bs, isLeafBlock (E.blocks c) = true →
          c ∈ ps ∧ blockLeafParent (E.blocks c) = some (P.vertex idx)) ∧
        (∀ u < rem,
          (v ((finRotate deg)^[1 + t + u] j0)).val ∉ excisedInteriorSites E ∧
          ((F ((finRotate deg)^[1 + t + u] j0)).val ∈ fs ∨
           ∃ c ∈ ps, (F ((finRotate deg)^[1 + t + u] j0)).val ∈ (E.blocks c).excisedFaces)) ∧
        (∀ f ∈ fs, ∃ u < rem, (F ((finRotate deg)^[1 + t + u] j0)).val = f) ∧
        (∀ c ∈ bs, ∃ u < rem,
          (v ((finRotate deg)^[1 + t + u] j0)).val = D.boundary.owner (E.blocks c).startIdx) := by
  let s := P.vertex idx
  have hsSurv : s ∈ E.survivingShell := by rw [← excisedInteriorSites_inter_shell E]; exact P.vertex_mem idx
  have hsInt : s ∈ D.interiorSites := excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem idx)).1
  have hrot_val (k : ℕ) (x : Fin deg) : ((finRotate deg)^[k] x).val = (x.val + k) % deg := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt x.isLt]
    | succ m ih =>
      rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hrot_inj {k1 k2 : ℕ} (hk1 : k1 < deg) (hk2 : k2 < deg)
      (h : (finRotate deg)^[k1] j0 = (finRotate deg)^[k2] j0) : k1 = k2 := by
    have hv := congrArg Fin.val h
    rw [hrot_val, hrot_val] at hv
    have h0 := j0.isLt
    have hsub (x : ℕ) (hx : x < deg) :
        (j0.val + x) % deg = if j0.val + x < deg then j0.val + x else j0.val + x - deg := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show j0.val + x - deg < deg by omega),
          ← Nat.add_mod_right (j0.val + x - deg) deg,
          show j0.val + x - deg + deg = j0.val + x by omega]
    rw [hsub k1 hk1, hsub k2 hk2] at hv
    split_ifs at hv <;> omega
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro t b htr hvB
    cases rem with
    | zero =>
      have htEq : 1 + t = d01 := by omega
      rw [htEq, hrot_j0_j1, hv_j1] at hvB
      have hbEq : b = supBlkIdx E hCm4 P idx := excisedComplex_startIdx_inj E (D.owner_injective hvB.symm)
      exact ⟨[], [], [], rfl, hbEq, List.nodup_nil, List.nodup_nil, List.nodup_nil, rfl, rfl,
        fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by omega, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | succ rem' =>
      let jCur := (finRotate deg)^[1 + t] j0
      let fCur := (F jCur).val
      have hdirCur := hstep_dir jCur
      have hedIn : (s, D.boundary.owner (E.blocks b).startIdx) ∈ directedEdges (positiveTriangle fCur) := by
        rw [hdirCur, hvB]; simp [s]
      have hneJ1 : jCur ≠ j1 := fun h => by
        have := hrot_inj (by omega) hd01_lt (h.trans hrot_j0_j1.symm); omega
      have hnotIntB : D.boundary.owner (E.blocks b).startIdx ∉ excisedInteriorSites E := fun hm =>
        (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hm)
          (D.boundary.owner_boundary _)
      by_cases hfSurv : fCur ∈ E.survivingFaces
      · -- Surviving face: must be `blockBackingFace` of non-leaf block `b`.
        rw [← hPart] at hfSurv
        simp only [Finset.mem_union] at hfSurv
        rcases hfSurv with (hc | hsso) | hbk
        · exfalso
          obtain ⟨_, _, _, hoF, _, _, _, _⟩ := directed_edge_owners D.normalizedCover fCur hedIn
          exact hnotIntB ((Finset.mem_filter.mp hc).2 hoF)
        · exfalso
          obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
          rw [← huEq, patchOutsideFace_directedEdges P u] at hedIn
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
          rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hnotIntB (h2 ▸ (Finset.mem_inter.mp (P.vertex_mem u)).1)
          · have hui : u = idx := P.vertex.injective h1.symm
            rw [hui] at huEq
            exact hneJ1 (F.injective (Subtype.ext (huEq.symm.trans hFj1.symm)))
          · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ P.support_outer u)
        · obtain ⟨x, _, hxEq⟩ := Finset.mem_image.mp hbk
          have hxNL : isLeafBlock (E.blocks x.val) = false := (Finset.mem_filter.mp x.property).2
          have hsp := blockBackingFace_spec E hNoOOO hCm4 x.val hxNL
          rw [← hxEq, hsp.2.2.2] at hedIn
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
          have hxMatch : x.val = b ∧ blockBackingApex E hNoOOO hCm4 x.val hxNL = s := by
            rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact ((mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)).elim
            · exact ((mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)).elim
            · exact ⟨excisedComplex_startIdx_inj E (D.owner_injective h2.symm), h1.symm⟩
          have hxb : x.val = b := hxMatch.1
          have hbNL : isLeafBlock (E.blocks b) = false := hxb ▸ hxNL
          have hfEq : fCur = blockBackingFace E hNoOOO hCm4 b hbNL := by
            rw [← hxEq]; congr 1
          have hapEq : blockBackingApex E hNoOOO hCm4 b hbNL = s := by
            simpa [hxb] using hxMatch.2
          -- Next vertex `v (rot (1 + (t + 1)) j0)` is `O_{start (finRotate B0 b)}`
          have hvNext : (v ((finRotate deg)^[1 + (t + 1)] j0)).val =
              D.boundary.owner (E.blocks (finRotate B0 b)).startIdx := by
            have hrotS : finRotate deg jCur = (finRotate deg)^[1 + (t + 1)] j0 :=
              (Function.iterate_succ_apply' (finRotate deg) (1 + t) j0).symm
            have hmemE : (D.boundary.owner (E.blocks (finRotate B0 b)).startIdx, s) ∈
                directedEdges (positiveTriangle fCur) := by
              rw [hfEq, (blockBackingFace_spec E hNoOOO hCm4 b hbNL).2.2.2, hapEq]; simp
            rw [hdirCur, hrotS] at hmemE
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemE
            rcases hmemE with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ((mem_interiorSites_iff D s).mp hsInt
                (show s ∈ BoundarySites D by change P.vertex idx ∈ _; rw [← h1]; exact D.boundary.owner_boundary _)).elim
            · exact ((v _).property.1 h2).elim
            · exact h1.symm
          obtain ⟨fs, bs, ps, hbsArc, hbsEnd, hbsNd, hfsNd, hpsNd, hlenSum, hlenEq,
            hfsMem, hbsNL, hpsMem, hbsL, hVertFace, hfsStar, hbsStar⟩ :=
            ih rem' (by omega) (t + 1) (finRotate B0 b) (by omega) hvNext
          have hbNotMem : b ∉ bs := fun hmb => by
            obtain ⟨u, hu, huv⟩ := hbsStar b hmb
            have hEq := hrot_inj (k1 := 1 + (t + 1) + u) (k2 := 1 + t) (by omega) (by omega)
              (hv_inj (Subtype.ext (huv.trans hvB.symm)))
            omega
          have hfNotMem : fCur ∉ fs := fun hmf => by
            obtain ⟨u, hu, huf⟩ := hfsStar fCur hmf
            have hEq := hrot_inj (k1 := 1 + (t + 1) + u) (k2 := 1 + t) (by omega) (by omega)
              (F.injective (Subtype.ext huf))
            omega
          refine ⟨fCur :: fs, b :: bs, ps, ?_, ?_, List.nodup_cons.mpr ⟨hbNotMem, hbsNd⟩,
            List.nodup_cons.mpr ⟨hfNotMem, hfsNd⟩, hpsNd, by simp; omega, by simp [hlenEq]; omega,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
            congr 1
          · rw [List.length_cons, Function.iterate_succ_apply]; exact hbsEnd
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hft
            · exact ⟨b, hbNL, List.mem_cons_self, hfEq, hapEq⟩
            · obtain ⟨c, hcNL, hcb, hcf, hca⟩ := hfsMem f hft
              exact ⟨c, hcNL, List.mem_cons_of_mem _ hcb, hcf, hca⟩
          · intro c hc hcNL
            rcases List.mem_cons.mp hc with rfl | hct
            · exact ⟨hfEq ▸ List.mem_cons_self, hapEq⟩
            · obtain ⟨h1, h2⟩ := hbsNL c hct hcNL
              exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · intro c hc
            obtain ⟨h1, h2⟩ := hpsMem c hc
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · intro c hc hcL
            rcases List.mem_cons.mp hc with rfl | hct
            · rw [hbNL] at hcL; cases hcL
            · exact hbsL c hct hcL
          · intro u hu
            cases u with
            | zero =>
              refine ⟨by simpa [jCur] using (hvB ▸ hnotIntB), Or.inl List.mem_cons_self⟩
            | succ u' =>
              have hu'' : u' < rem' := by omega
              have hidxEq : 1 + t + (u' + 1) = 1 + (t + 1) + u' := by omega
              rw [hidxEq]
              obtain ⟨h1, h2 | ⟨c, hcP, hfc⟩⟩ := hVertFace u' hu''
              · exact ⟨h1, Or.inl (List.mem_cons_of_mem _ h2)⟩
              · exact ⟨h1, Or.inr ⟨c, hcP, hfc⟩⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hft
            · exact ⟨0, by omega, rfl⟩
            · obtain ⟨u', hu', huf⟩ := hfsStar f hft
              exact ⟨u' + 1, by omega, by rw [show 1 + t + (u' + 1) = 1 + (t + 1) + u' by omega]; exact huf⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hct
            · exact ⟨0, by omega, by simpa using hvB⟩
            · obtain ⟨u', hu', huv⟩ := hbsStar c hct
              exact ⟨u' + 1, by omega, by rw [show 1 + t + (u' + 1) = 1 + (t + 1) + u' by omega]; exact huv⟩
      · -- Excised face: must be `fStart` of leaf block `b`, stepping `+2` across `(fStart, fEnd)`.
        have hfExc : fCur ∈ E.excisedFaces := by
          by_contra hne; exact hfSurv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hne⟩)
        obtain ⟨b', _, hfb'⟩ := Finset.mem_biUnion.mp hfExc
        have hb'L : isLeafBlock (E.blocks b') = true := by
          by_contra hNL
          have hnoS : s ∉ fCur.val := by
            have hnb (k : Fin D.B) : D.boundary.owner k ≠ s := fun h =>
              Finset.disjoint_left.mp (disjoint_boundary_shell D)
                (D.boundary.owner_boundary k) (h ▸ (Finset.mem_sdiff.mp hsSurv).1)
            cases hblk' : E.blocks b' with
            | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk'] at hfb'
            | singleEar kEar hEar =>
              rw [hblk', K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfb'
              rw [hfb', rawOOOEars_face_val D hEar]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(hnb _).symm, (hnb _).symm, (hnb _).symm⟩
            | forwardQuad kEar hQ =>
              rw [hblk', K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb'
              rcases hfb' with h | h
              · rw [h, rawOOOEars_face_val D hQ.1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hnb _).symm, (hnb _).symm, (hnb _).symm⟩
              · rw [h, forwardQuadCap_face_val D hQ]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hnb _).symm, (hnb _).symm, (hnb _).symm⟩
            | backwardQuad kEar hQ =>
              rw [hblk', K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb'
              rcases hfb' with h | h
              · rw [h, rawOOOEars_face_val D hQ.1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hnb _).symm, (hnb _).symm, (hnb _).symm⟩
              · rw [h, ← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
                  backwardQuadCap_face_val D hQ]
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hnb _).symm, (hnb _).symm, (hnb _).symm⟩
            | leaf4 _ _ => simp [isLeafBlock, hblk'] at hNL
            | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hblk'] at hNL
          exact hnoS (F jCur).property
        obtain ⟨p, x, fStart, fEnd, hpSurv, hxExc, hPar, hfS_in, hfE_in, hdirS, hdirE, hOnly⟩ :=
          leaf_block_star_pair E hCm4 b' hb'L
        obtain ⟨hsEqP, hCor⟩ := hOnly fCur hfb' s hsSurv (F jCur).property
        subst p
        have hxNB : ∀ u : Fin D.B, x ≠ D.boundary.owner u := fun u h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary u)
            (h ▸ excisedLeafSites_subset_shell E hxExc)
        have hfIsStart : fCur = fStart := by
          rcases hCor with h | h
          · exact h
          · exfalso
            rw [h, hdirE] at hedIn
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
            rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxNB _ h2.symm
            · exact (Finset.mem_sdiff.mp hsSurv).2 (h1 ▸ hxExc)
            · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
        have hbEq : b' = b := by
          rw [hfIsStart, hdirS] at hedIn
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
          rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact excisedComplex_startIdx_inj E (D.owner_injective h2.symm)
          · exact ((mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)).elim
          · exact ((Finset.mem_sdiff.mp hsSurv).2 (h1 ▸ hxExc)).elim
        subst b'
        -- `v (rot (1 + (t + 1)) j0) = x`
        have hvMid : (v ((finRotate deg)^[1 + (t + 1)] j0)).val = x := by
          have hrotS : finRotate deg jCur = (finRotate deg)^[1 + (t + 1)] j0 :=
            (Function.iterate_succ_apply' (finRotate deg) (1 + t) j0).symm
          have hmemX : (x, s) ∈ directedEdges (positiveTriangle fCur) := by
            rw [hfIsStart, hdirS]; simp
          rw [hdirCur, hrotS] at hmemX
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemX
          rcases hmemX with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ((Finset.mem_sdiff.mp hsSurv).2
              (show s ∈ E.excisedLeafSites by change P.vertex idx ∈ _; rw [← h1]; exact hxExc)).elim
          · exact ((v _).property.1 h2).elim
          · exact h1.symm
        -- `rem'` cannot be `0`, since `x ≠ O_{start bEnd}`.
        have hrem'Pos : 1 ≤ rem' := by
          by_contra h0
          have hz : rem' = 0 := by omega
          have hEq1 : 1 + (t + 1) = d01 := by omega
          rw [hEq1, hrot_j0_j1, hv_j1] at hvMid
          exact hxNB _ hvMid.symm
        -- Next face `F (rot (1 + (t + 1)) j0)` carries `(s, x)`, hence equals `fEnd`.
        let jMid := (finRotate deg)^[1 + (t + 1)] j0
        have hfMidEq : (F jMid).val = fEnd := by
          have h1 : (s, x) ∈ directedEdges (positiveTriangle (F jMid).val) := by
            rw [hstep_dir jMid, hvMid]; simp [s]
          have h2 : (s, x) ∈ directedEdges (positiveTriangle fEnd) := by rw [hdirE]; simp
          exact directed_edge_unique D.normalizedCover (F jMid).val fEnd (s, x) h1 h2
        -- And `v (rot (1 + (t + 2)) j0) = O_{start (finRotate B0 b)}`.
        have hvNext : (v ((finRotate deg)^[1 + (t + 2)] j0)).val =
            D.boundary.owner (E.blocks (finRotate B0 b)).startIdx := by
          have hrotS : finRotate deg jMid = (finRotate deg)^[1 + (t + 2)] j0 :=
            (Function.iterate_succ_apply' (finRotate deg) (1 + (t + 1)) j0).symm
          have hmemE : (D.boundary.owner (E.blocks (finRotate B0 b)).startIdx, s) ∈
              directedEdges (positiveTriangle (F jMid).val) := by
            rw [hfMidEq, hdirE]; simp
          rw [hstep_dir jMid, hrotS] at hmemE
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemE
          rcases hmemE with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ((mem_interiorSites_iff D s).mp hsInt
              (show s ∈ BoundarySites D by change P.vertex idx ∈ _; rw [← h1]; exact D.boundary.owner_boundary _)).elim
          · exact ((v _).property.1 h2).elim
          · exact h1.symm
        obtain ⟨fs, bs, ps, hbsArc, hbsEnd, hbsNd, hfsNd, hpsNd, hlenSum, hlenEq,
          hfsMem, hbsNL, hpsMem, hbsL, hVertFace, hfsStar, hbsStar⟩ :=
          ih (rem' - 1) (by omega) (t + 2) (finRotate B0 b) (by omega) hvNext
        have hbNotMem : b ∉ bs := fun hmb => by
          obtain ⟨u, hu, huv⟩ := hbsStar b hmb
          have hEq := hrot_inj (k1 := 1 + (t + 2) + u) (k2 := 1 + t) (by omega) (by omega)
            (hv_inj (Subtype.ext (huv.trans hvB.symm)))
          omega
        have hbNotPs : b ∉ ps := fun hmp => hbNotMem (hpsMem b hmp).1
        have hxNotInt : x ∉ excisedInteriorSites E := by
          rw [excisedInteriorSites_eq_sdiff]; intro hm; exact (Finset.mem_sdiff.mp hm).2 hxExc
        refine ⟨fs, b :: bs, b :: ps, ?_, ?_, List.nodup_cons.mpr ⟨hbNotMem, hbsNd⟩, hfsNd,
          List.nodup_cons.mpr ⟨hbNotPs, hpsNd⟩, by simp; omega, by simp [hlenEq]; omega,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
          congr 1
        · rw [List.length_cons, Function.iterate_succ_apply]; exact hbsEnd
        · intro f hf
          obtain ⟨c, hcNL, hcb, hcf, hca⟩ := hfsMem f hf
          exact ⟨c, hcNL, List.mem_cons_of_mem _ hcb, hcf, hca⟩
        · intro c hc hcNL
          rcases List.mem_cons.mp hc with rfl | hct
          · rw [hb'L] at hcNL; cases hcNL
          · exact hbsNL c hct hcNL
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hct
          · exact ⟨List.mem_cons_self, hPar⟩
          · obtain ⟨h1, h2⟩ := hpsMem c hct
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · intro c hc hcL
          rcases List.mem_cons.mp hc with rfl | hct
          · exact ⟨List.mem_cons_self, hPar⟩
          · obtain ⟨h1, h2⟩ := hbsL c hct hcL
            exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · intro u hu
          cases u with
          | zero =>
            exact ⟨by rw [show 1 + t + 0 = 1 + t by omega, hvB]; exact hnotIntB,
              Or.inr ⟨b, List.mem_cons_self, by rw [show 1 + t + 0 = 1 + t by omega]; change fCur ∈ _; rw [hfIsStart]; exact hfS_in⟩⟩
          | succ u1 =>
            cases u1 with
            | zero =>
              have hEq1 : 1 + t + 1 = 1 + (t + 1) := by omega
              rw [hEq1]
              exact ⟨hvMid ▸ hxNotInt, Or.inr ⟨b, List.mem_cons_self, hfMidEq ▸ hfE_in⟩⟩
            | succ u2 =>
              have hEq2 : 1 + t + (u2 + 1 + 1) = 1 + (t + 2) + u2 := by omega
              rw [hEq2]
              obtain ⟨h1, h2 | ⟨c, hcP, hfc⟩⟩ := hVertFace u2 (by omega)
              · exact ⟨h1, Or.inl h2⟩
              · exact ⟨h1, Or.inr ⟨c, List.mem_cons_of_mem _ hcP, hfc⟩⟩
        · intro f hf
          obtain ⟨u', hu', huf⟩ := hfsStar f hf
          exact ⟨u' + 2, by omega, by rw [show 1 + t + (u' + 2) = 1 + (t + 2) + u' by omega]; exact huf⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hct
          · exact ⟨0, by omega, by simpa using hvB⟩
          · obtain ⟨u', hu', huv⟩ := hbsStar c hct
            exact ⟨u' + 2, by omega, by rw [show 1 + t + (u' + 2) = 1 + (t + 2) + u' by omega]; exact huv⟩

/-- **Master Excised Outer-Fan Structure Theorem**:
around every surviving shell vertex `s = P.vertex idx`, its outer boundary fan
across all 6 `K4ExcisionBlock` variants forms a single contiguous CCW arc
`fanBnds` from `supBlkIdx (idx - 1)` to `supBlkIdx idx`, splitting cleanly into
surviving backing faces `fanFaces` and attached-leaf pad blocks `fanPads`, with
exact excised degree identity and `fanDegree D s ≤ fanFaces.length`. -/
def excised_outer_fan_structure (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (idx : Fin P.size) :
    ExcisedVertexFanData E hNoOOO hCm4 P idx := by
  let s := P.vertex idx
  have hsIntE : s ∈ excisedInteriorSites E := (Finset.mem_inter.mp (P.vertex_mem idx)).1
  have hsInt : s ∈ D.interiorSites := excisedInteriorSites_subset_interior E hsIntE
  have hsSurv : s ∈ E.survivingShell := by rw [← excisedInteriorSites_inter_shell E]; exact P.vertex_mem idx
  have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsInt
  have hPart := (excised_surviving_face_partition D hT hConn E hNoOOO hCm4 hCoreE P).2.2.2
  let deg := siteDegree D s
  have hdeg4 : 4 ≤ deg := interior_degree_ge_four D hsInt
  have hdegPos : 0 < deg := by omega
  have hcycEx := exists_cycle D.normalizedCover hsNb (k := deg) rfl
  let v := hcycEx.choose
  let F := hcycEx.choose_spec.choose
  have hcyc := hcycEx.choose_spec.choose_spec
  have hv_inj : Function.Injective v := by
    intro x y hxy
    exact F.injective (by
      change hcycEx.choose_spec.choose x = hcycEx.choose_spec.choose y
      rw [(hcyc x).2, (hcyc y).2]
      exact congrArg (fun u => (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hsNb u).face) hxy)
  have hstep_dir (j : Fin deg) :
      directedEdges (positiveTriangle (F j).val) =
        {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} := by
    rw [(hcyc j).2, step_edges D.normalizedCover hsNb (v j), (hcyc j).1]
  let iPrev := (finRotate P.size).symm idx
  have hiPrev_rot : finRotate P.size iPrev = idx := (finRotate P.size).apply_symm_apply idx
  have hs_in_prev : s ∈ (P.outsideFace iPrev).val := by
    rw [P.outside_vertices iPrev, hiPrev_rot]; simp [s]
  let j0 : Fin deg := F.symm ⟨P.outsideFace iPrev, hs_in_prev⟩
  have hFj0 : (F j0).val = P.outsideFace iPrev :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hs_in_prev⟩)
  have hv_j0 : (v j0).val = P.vertex iPrev ∧
      (v (finRotate deg j0)).val = D.boundary.owner (E.blocks (supBlkIdx E hCm4 P iPrev)).startIdx := by
    have hdir := hstep_dir j0
    rw [hFj0, patchOutsideFace_directedEdges P iPrev, hiPrev_rot] at hdir
    have hmem1 : (s, P.vertex iPrev) ∈
        ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val),
          ((v (finRotate deg j0)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    have hmem2 : (P.support iPrev, s) ∈
        ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val),
          ((v (finRotate deg j0)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
    have h0 : (v j0).val = P.vertex iPrev := by
      rcases hmem1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j0).property.1 h1).elim
      · exact ((v _).property.1 h1).elim
    have h1 : (v (finRotate deg j0)).val = P.support iPrev := by
      rcases hmem2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ((mem_interiorSites_iff D s).mp hsInt (h1.symm ▸ P.support_outer iPrev)).elim
      · exact ((v _).property.1 h2).elim
      · exact h1.symm
    exact ⟨h0, h1.trans (owner_supBlkIdx E hCm4 P iPrev).symm⟩
  have hs_in_cur : s ∈ (P.outsideFace idx).val := by rw [P.outside_vertices idx]; simp [s]
  let j1 : Fin deg := F.symm ⟨P.outsideFace idx, hs_in_cur⟩
  have hFj1 : (F j1).val = P.outsideFace idx :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace idx, hs_in_cur⟩)
  have hv_j1 : (v j1).val = D.boundary.owner (E.blocks (supBlkIdx E hCm4 P idx)).startIdx ∧
      (v (finRotate deg j1)).val = P.vertex (finRotate P.size idx) := by
    have hdir := hstep_dir j1
    rw [hFj1, patchOutsideFace_directedEdges P idx] at hdir
    have hmem1 : (s, P.support idx) ∈
        ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val),
          ((v (finRotate deg j1)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    have hmem2 : (P.vertex (finRotate P.size idx), s) ∈
        ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val),
          ((v (finRotate deg j1)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
    have h0 : (v j1).val = P.support idx := by
      rcases hmem1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j1).property.1 h1).elim
      · exact ((v _).property.1 h1).elim
    have h1 : (v (finRotate deg j1)).val = P.vertex (finRotate P.size idx) := by
      rcases hmem2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (P.consecutive_ne D.normalizedCover idx h1.symm).elim
      · exact ((v _).property.1 h2).elim
      · exact h1.symm
    exact ⟨h0.trans (owner_supBlkIdx E hCm4 P idx).symm, h1⟩
  have hrot_val (k : ℕ) (x : Fin deg) : ((finRotate deg)^[k] x).val = (x.val + k) % deg := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt x.isLt]
    | succ m ih =>
      rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hrot_inj {k1 k2 : ℕ} (hk1 : k1 < deg) (hk2 : k2 < deg)
      (h : (finRotate deg)^[k1] j0 = (finRotate deg)^[k2] j0) : k1 = k2 := by
    have hv := congrArg Fin.val h
    rw [hrot_val, hrot_val] at hv
    have h0 := j0.isLt
    have hsub (x : ℕ) (hx : x < deg) :
        (j0.val + x) % deg = if j0.val + x < deg then j0.val + x else j0.val + x - deg := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show j0.val + x - deg < deg by omega),
          ← Nat.add_mod_right (j0.val + x - deg) deg,
          show j0.val + x - deg + deg = j0.val + x by omega]
    rw [hsub k1 hk1, hsub k2 hk2] at hv
    split_ifs at hv <;> omega
  have hj01 : j0 ≠ j1 := fun h => by
    have hF := congrArg (fun x => (F x).val) h
    rw [hFj0, hFj1] at hF
    have hiEq := patchOutsideFace_inj P hF
    have hrot_eq : finRotate P.size idx = idx :=
      (congrArg (finRotate P.size) hiEq.symm).trans hiPrev_rot
    exact P.consecutive_ne D.normalizedCover idx (congrArg P.vertex hrot_eq.symm)
  let d01 := (j1.val + deg - j0.val) % deg
  have hd01_lt : d01 < deg := Nat.mod_lt _ hdegPos
  have hrot_j0_j1 : (finRotate deg)^[d01] j0 = j1 := by
    apply Fin.ext; rw [hrot_val]
    have h0 := j0.isLt; have h1 := j1.isLt
    dsimp [d01]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j0.val + (j1.val + deg - j0.val) = j1.val + deg by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  have hd01_pos : 1 ≤ d01 := by
    by_contra h0; have hz : d01 = 0 := by omega
    rw [hz] at hrot_j0_j1; exact hj01 hrot_j0_j1
  have hWalkEx := excised_outer_arc_walk E hNoOOO hCm4 P hPart idx hdeg4 v hv_inj F hstep_dir j0 j1
    hFj1 d01 hd01_pos hd01_lt hrot_j0_j1 hv_j1.1 (d01 - 1) 0 (supBlkIdx E hCm4 P iPrev)
    (Nat.zero_add _) hv_j0.2
  let fs := hWalkEx.choose
  let bs := hWalkEx.choose_spec.choose
  let ps := hWalkEx.choose_spec.choose_spec.choose
  have hW := hWalkEx.choose_spec.choose_spec.choose_spec
  obtain ⟨hbsArc, hbsEnd, hbsNd, hfsNd, hpsNd, hlenSum, hlenEq,
    hfsMem, hbsNL, hpsMem, hbsL, hVertFace, hfsStar, hbsStar⟩ := hW
  -- Inner-arc walk from `d01 + 1` to `deg`: every vertex lies in `excisedInteriorSites E`,
  -- and every face lies in `patchCentralFaces E`.
  let remI := deg - 1 - d01
  have hInner : ∀ r ≤ remI,
      (v ((finRotate deg)^[d01 + 1 + r] j0)).val ∈ excisedInteriorSites E ∧
      (∀ hr : r < remI, (F ((finRotate deg)^[d01 + 1 + r] j0)).val ∈ patchCentralFaces E) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hv0 : (v ((finRotate deg)^[d01 + 1] j0)).val ∈ excisedInteriorSites E := by
        rw [show d01 + 1 = d01.succ by rfl, Function.iterate_succ_apply', hrot_j0_j1, hv_j1.2]
        exact (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size idx))).1
      refine ⟨hv0, fun hrem0 => ?_⟩
      let jCur := (finRotate deg)^[d01 + 1] j0
      have hdir := hstep_dir jCur
      have hne0 : jCur ≠ j0 := fun h => by
        have := hrot_inj (k1 := d01 + 1) (k2 := 0) (by omega) hdegPos h; omega
      have hfSurv : (F jCur).val ∈ E.survivingFaces := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hExc => ?_⟩
        have hsub2 : ({s, (v jCur).val} : Finset (Fin D.m)) ⊆
            (F jCur).val.val ∩ excisedInteriorSites E := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(F jCur).property, hsIntE⟩
          · obtain ⟨_, _, _, hvIn, _, _, _, _⟩ :=
              directed_edge_owners D.normalizedCover (F jCur).val (a := s) (b := (v jCur).val)
                (by rw [hdir]; simp)
            exact Finset.mem_inter.mpr ⟨hvIn, hv0⟩
        have hle := Finset.card_le_card hsub2
        have hle1 := excisedFace_interior_card_le_one E hCm4 hExc
        rw [Finset.card_pair (v jCur).property.1] at hle; omega
      rw [← hPart] at hfSurv
      simp only [Finset.mem_union] at hfSurv
      rcases hfSurv with (hc | hsso) | hbk
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        have hedIn : (s, (v jCur).val) ∈ directedEdges (positiveTriangle (P.outsideFace u)) := by
          rw [huEq, hdir]; simp
        rw [patchOutsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have huEqI : u = iPrev := (finRotate P.size).injective
            ((P.vertex.injective h1.symm).trans hiPrev_rot.symm)
          rw [huEqI] at huEq
          exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hv0)
            (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ P.support_outer u)
      · exfalso
        obtain ⟨x, _, hxEq⟩ := Finset.mem_image.mp hbk
        have hsp := blockBackingFace_spec E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2
        have hedIn : (s, (v jCur).val) ∈ directedEdges (positiveTriangle (F jCur).val) := by
          rw [hdir]; simp
        rw [← hxEq, hsp.2.2.2] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hv0)
            (h2 ▸ D.boundary.owner_boundary _)
    | succ r' ihR =>
      intro hr
      obtain ⟨hvPrev, hPrevF⟩ := ihR (by omega)
      have hPrevC := hPrevF (by omega)
      have hvNext : (v ((finRotate deg)^[d01 + 1 + (r' + 1)] j0)).val ∈ excisedInteriorSites E := by
        have hdir := hstep_dir ((finRotate deg)^[d01 + 1 + r'] j0)
        have hrotS : finRotate deg ((finRotate deg)^[d01 + 1 + r'] j0) =
            (finRotate deg)^[d01 + 1 + (r' + 1)] j0 :=
          (Function.iterate_succ_apply' (finRotate deg) (d01 + 1 + r') j0).symm
        rw [hrotS] at hdir
        obtain ⟨_, _, _, hvIn, _, _, _, _⟩ :=
          directed_edge_owners D.normalizedCover (F ((finRotate deg)^[d01 + 1 + r'] j0)).val
            (a := (v ((finRotate deg)^[d01 + 1 + r'] j0)).val)
            (b := (v ((finRotate deg)^[d01 + 1 + (r' + 1)] j0)).val)
            (by rw [hdir]; simp)
        exact (Finset.mem_filter.mp hPrevC).2 hvIn
      refine ⟨hvNext, fun hlt => ?_⟩
      let jCur := (finRotate deg)^[d01 + 1 + (r' + 1)] j0
      have hdir := hstep_dir jCur
      have hne0 : jCur ≠ j0 := fun h => by
        have := hrot_inj (k1 := d01 + 1 + (r' + 1)) (k2 := 0) (by omega) hdegPos h; omega
      have hfSurv : (F jCur).val ∈ E.survivingFaces := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hExc => ?_⟩
        have hsub2 : ({s, (v jCur).val} : Finset (Fin D.m)) ⊆
            (F jCur).val.val ∩ excisedInteriorSites E := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(F jCur).property, hsIntE⟩
          · obtain ⟨_, _, _, hvIn, _, _, _, _⟩ :=
              directed_edge_owners D.normalizedCover (F jCur).val (a := s) (b := (v jCur).val)
                (by rw [hdir]; simp)
            exact Finset.mem_inter.mpr ⟨hvIn, hvNext⟩
        have hle := Finset.card_le_card hsub2
        have hle1 := excisedFace_interior_card_le_one E hCm4 hExc
        rw [Finset.card_pair (v jCur).property.1] at hle; omega
      rw [← hPart] at hfSurv
      simp only [Finset.mem_union] at hfSurv
      rcases hfSurv with (hc | hsso) | hbk
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        have hedIn : (s, (v jCur).val) ∈ directedEdges (positiveTriangle (P.outsideFace u)) := by
          rw [huEq, hdir]; simp
        rw [patchOutsideFace_directedEdges P u] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have huEqI : u = iPrev := (finRotate P.size).injective
            ((P.vertex.injective h1.symm).trans hiPrev_rot.symm)
          rw [huEqI] at huEq
          exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hvNext)
            (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ P.support_outer u)
      · exfalso
        obtain ⟨x, _, hxEq⟩ := Finset.mem_image.mp hbk
        have hsp := blockBackingFace_spec E hNoOOO hCm4 x.val (Finset.mem_filter.mp x.property).2
        have hedIn : (s, (v jCur).val) ∈ directedEdges (positiveTriangle (F jCur).val) := by
          rw [hdir]; simp
        rw [← hxEq, hsp.2.2.2] at hedIn
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsInt (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hvNext)
            (h2 ▸ D.boundary.owner_boundary _)
  -- Classify ALL faces incident to `s` via the full star bijection `F`.
  have hFaceClass (f : D.Face) (hsf : s ∈ f.val) :
      f = P.outsideFace iPrev ∨ f = P.outsideFace idx ∨
      f ∈ fs ∨ f ∈ E.excisedFaces ∨ f ∈ patchCentralFaces E := by
    let j := F.symm ⟨f, hsf⟩
    have hFj : (F j).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hsf⟩)
    let k := (j.val + deg - j0.val) % deg
    have hkLt : k < deg := Nat.mod_lt _ hdegPos
    have hrotK : (finRotate deg)^[k] j0 = j := by
      apply Fin.ext; rw [hrot_val]
      have h0 := j0.isLt; have hjL := j.isLt
      dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j0.val + (j.val + deg - j0.val) = j.val + deg by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
    rw [← hFj, ← hrotK]
    by_cases hk0 : k = 0
    · rw [hk0]; exact Or.inl hFj0
    · by_cases hk1 : k < d01
      · have hvf := (hVertFace (k - 1) (by omega)).2
        rw [show 1 + 0 + (k - 1) = k by omega] at hvf
        rcases hvf with h1 | ⟨c, _, hfc⟩
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hfc⟩))))
      · by_cases hkEq : k = d01
        · rw [hkEq, hrot_j0_j1]; exact Or.inr (Or.inl hFj1)
        · have hC := (hInner (k - (d01 + 1)) (by omega)).2 (by omega)
          rw [show d01 + 1 + (k - (d01 + 1)) = k by omega] at hC
          exact Or.inr (Or.inr (Or.inr (Or.inr hC)))
  -- Exact membership iff's for `fs`, `ps`, `bs`.
  have hMemFaces : ∀ f : D.Face, f ∈ fs ↔
      ∃ (b : Fin B0) (hNL : isLeafBlock (E.blocks b) = false),
        f = blockBackingFace E hNoOOO hCm4 b hNL ∧
        blockBackingApex E hNoOOO hCm4 b hNL = s := by
    intro f
    constructor
    · intro hf
      obtain ⟨c, hcNL, _, hcf, hca⟩ := hfsMem f hf
      exact ⟨c, hcNL, hcf, hca⟩
    · rintro ⟨b, hNL, rfl, hap⟩
      have hsp := blockBackingFace_spec E hNoOOO hCm4 b hNL
      have hsf : s ∈ (blockBackingFace E hNoOOO hCm4 b hNL).val := by
        rw [hsp.2.2.1, hap]; simp
      have hBnd2 : ((blockBackingFace E hNoOOO hCm4 b hNL).val ∩ BoundarySites D).card = 2 := by
        have hB03 := excisedComplex_three_le_B0 E
        have hne : D.boundary.owner (E.blocks b).startIdx ≠
            D.boundary.owner (E.blocks (finRotate B0 b)).startIdx :=
          D.owner_injective.ne (excisedComplex_startIdx_inj E |>.ne
            (finRotate_ne_self_of_two_le (by omega) b).symm)
        have hnotB : s ∉ BoundarySites D :=
          Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsSurv).1
        have heq : (blockBackingFace E hNoOOO hCm4 b hNL).val ∩ BoundarySites D =
            {D.boundary.owner (E.blocks b).startIdx,
             D.boundary.owner (E.blocks (finRotate B0 b)).startIdx} := by
          rw [hsp.2.2.1, hap]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hb⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hnotB hb).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
            · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
        rw [heq, Finset.card_pair hne]
      rcases hFaceClass _ hsf with h1 | h2 | h3 | h4 | h5
      · exfalso
        have hsub : (P.outsideFace iPrev).val ∩ BoundarySites D ⊆ {P.support iPrev} := by
          rw [P.outside_vertices iPrev]; intro z hz
          obtain ⟨hzF, hzB⟩ := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
          rcases hzF with rfl | rfl | rfl
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · rfl
        have hle := (Finset.card_le_card hsub).trans (by simp : ({P.support iPrev} : Finset _).card ≤ 1)
        rw [← h1] at hle; omega
      · exfalso
        have hsub : (P.outsideFace idx).val ∩ BoundarySites D ⊆ {P.support idx} := by
          rw [P.outside_vertices idx]; intro z hz
          obtain ⟨hzF, hzB⟩ := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
          rcases hzF with rfl | rfl | rfl
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · rfl
        have hle := (Finset.card_le_card hsub).trans (by simp : ({P.support idx} : Finset _).card ≤ 1)
        rw [← h2] at hle; omega
      · exact h3
      · exact ((Finset.mem_sdiff.mp hsp.1).2 h4).elim
      · exfalso
        have h0 : ((blockBackingFace E hNoOOO hCm4 b hNL).val ∩ BoundarySites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact (mem_interiorSites_iff D z).mp
            (excisedInteriorSites_subset_interior E ((Finset.mem_filter.mp h5).2 (Finset.mem_inter.mp hz).1))
            (Finset.mem_inter.mp hz).2
        omega
  have hMemPads : ∀ b : Fin B0, b ∈ ps ↔ blockLeafParent (E.blocks b) = some s := by
    intro b
    constructor
    · intro hb; exact (hpsMem b hb).2
    · intro hPar
      have hbL : isLeafBlock (E.blocks b) = true := by
        cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hPar ⊢
      obtain ⟨p, x, fStart, _, _, _, hPar', hfS_in, _, hdirS, _, _⟩ :=
        leaf_block_star_pair E hCm4 b hbL
      have hps : p = s := Option.some.inj (hPar'.symm.trans hPar)
      subst hps
      have hsf : s ∈ fStart.val := by
        obtain ⟨_, _, h1, _, _, _, _, _⟩ :=
          directed_edge_owners D.normalizedCover fStart (a := s)
            (b := D.boundary.owner (E.blocks b).startIdx) (by rw [hdirS]; simp)
        exact h1
      let j := F.symm ⟨fStart, hsf⟩
      have hFj : (F j).val = fStart := congrArg Subtype.val (F.apply_symm_apply ⟨fStart, hsf⟩)
      let k := (j.val + deg - j0.val) % deg
      have hkLt : k < deg := Nat.mod_lt _ hdegPos
      have hrotK : (finRotate deg)^[k] j0 = j := by
        apply Fin.ext; rw [hrot_val]
        have h0 := j0.isLt; have hjL := j.isLt
        dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j0.val + (j.val + deg - j0.val) = j.val + deg by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
      have hfSExc : fStart ∈ E.excisedFaces := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hfS_in⟩
      have hkOuter : 1 ≤ k ∧ k < d01 := by
        by_contra hnot
        by_cases hk0 : k = 0
        · rw [hk0, Function.iterate_zero_apply] at hrotK
          have hEq : fStart = P.outsideFace iPrev := by rw [← hFj, ← hrotK, hFj0]
          have := patchSsoFaces_subset_surviving E hCm4 P (Finset.mem_image.mpr ⟨iPrev, Finset.mem_univ _, hEq.symm⟩)
          exact (Finset.mem_sdiff.mp this).2 hfSExc
        · by_cases hkEq : k = d01
          · rw [hkEq, hrot_j0_j1] at hrotK
            have hEq : fStart = P.outsideFace idx := by rw [← hFj, ← hrotK, hFj1]
            have := patchSsoFaces_subset_surviving E hCm4 P (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hEq.symm⟩)
            exact (Finset.mem_sdiff.mp this).2 hfSExc
          · have hC := (hInner (k - (d01 + 1)) (by omega)).2 (by omega)
            rw [show d01 + 1 + (k - (d01 + 1)) = k by omega, hrotK, hFj] at hC
            exact (Finset.mem_sdiff.mp (patchCentralFaces_subset_surviving E hCm4 hC)).2 hfSExc
      have hvf := (hVertFace (k - 1) (by omega)).2
      rw [show 1 + 0 + (k - 1) = k by omega, hrotK, hFj] at hvf
      rcases hvf with hInFs | ⟨c, hcPs, hfc⟩
      · exfalso
        obtain ⟨c, hcNL, _, hEq, _⟩ := hfsMem fStart hInFs
        exact (Finset.mem_sdiff.mp (hEq ▸ (blockBackingFace_spec E hNoOOO hCm4 c hcNL).1)).2 hfSExc
      · have hcb : c = b := by
          by_contra hne
          exact Finset.disjoint_left.mp (E.faces_disjoint (Finset.mem_univ c) (Finset.mem_univ b) hne)
            hfc hfS_in
        exact hcb ▸ hcPs
  have hMemBnds : ∀ b : Fin B0, b ∈ bs ↔
      (∃ hNL : isLeafBlock (E.blocks b) = false,
        blockBackingApex E hNoOOO hCm4 b hNL = s) ∨
      blockLeafParent (E.blocks b) = some s := by
    intro b
    constructor
    · intro hb
      by_cases hL : isLeafBlock (E.blocks b) = false
      · exact Or.inl ⟨hL, (hbsNL b hb hL).2⟩
      · exact Or.inr (hbsL b hb (Bool.eq_true_of_not_eq_false hL)).2
    · rintro (⟨hNL, hap⟩ | hPar)
      · have hfIn : blockBackingFace E hNoOOO hCm4 b hNL ∈ fs :=
          (hMemFaces _).mpr ⟨b, hNL, rfl, hap⟩
        obtain ⟨c, hcNL, hcb, hEq, _⟩ := hfsMem _ hfIn
        have hbc : b = c := blockBackingFace_inj E hNoOOO hCm4 hNL hcNL hEq
        exact hbc ▸ hcb
      · exact (hpsMem b ((hMemPads b).mpr hPar)).1
  -- Exact excised degree identity: `deg = (neighbors s ∩ excisedInteriorSites E).card + bs.length + ps.length + 1`.
  have hDegEq : siteDegree D s =
      (neighbors D.center s ∩ excisedInteriorSites E).card + bs.length + ps.length + 1 := by
    have hlenSum' : bs.length + ps.length = d01 - 1 := hlenSum
    have hd01_val : d01 = bs.length + ps.length + 1 := by omega
    have hcardInt : (neighbors D.center s ∩ excisedInteriorSites E).card = deg - d01 := by
      let S : Finset (Fin deg) := Finset.univ.filter fun j : Fin deg =>
        (v j).val ∈ excisedInteriorSites E
      have himg : neighbors D.center s ∩ excisedInteriorSites E = S.image (fun j => (v j).val) := by
        ext w
        simp only [Finset.mem_inter, mem_neighbors, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, hwI⟩
          have hsurj : Function.Surjective v := by
            have hcardV : Fintype.card (Fin deg) = Fintype.card (Neighbor D.center s) := by
              rw [Fintype.card_fin]
              simpa [deg, siteDegree, neighbors] using (Fintype.card_subtype (VoronoiAdjacent D.center s)).symm
            exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcardV)).mp hv_inj
          obtain ⟨j, hj⟩ := hsurj ⟨w, hadj⟩
          exact ⟨j, by rw [hj]; exact hwI, congrArg Subtype.val hj⟩
        · rintro ⟨j, hjI, rfl⟩
          exact ⟨(v j).property, hjI⟩
      rw [himg, Finset.card_image_of_injective _ (fun x y hxy => hv_inj (Subtype.ext hxy))]
      have hS_eq : S = (Finset.univ.filter fun k : Fin deg => k.val = 0 ∨ d01 + 1 ≤ k.val).image
          (fun k : Fin deg => (finRotate deg)^[k.val] j0) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        let k := (j.val + deg - j0.val) % deg
        have hkLt : k < deg := Nat.mod_lt _ hdegPos
        have hrotK : (finRotate deg)^[k] j0 = j := by
          apply Fin.ext; rw [hrot_val]
          have h0 := j0.isLt; have hjL := j.isLt
          dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j0.val + (j.val + deg - j0.val) = j.val + deg by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
        constructor
        · intro hvI
          refine ⟨⟨k, hkLt⟩, ?_, hrotK⟩
          dsimp only
          by_contra hnot
          have hkMid : 1 ≤ k ∧ k ≤ d01 := by omega
          by_cases hkEq : k = d01
          · rw [← hrotK, hkEq, hrot_j0_j1, hv_j1.1] at hvI
            exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hvI)
              (D.boundary.owner_boundary _)
          · have hvNot := (hVertFace (k - 1) (by omega)).1
            rw [show 1 + 0 + (k - 1) = k by omega, hrotK] at hvNot
            exact hvNot hvI
        · rintro ⟨k', hk', rfl⟩
          rcases hk' with h0 | hge
          · rw [h0]; simp only [Function.iterate_zero_apply, hv_j0.1]
            exact (Finset.mem_inter.mp (P.vertex_mem iPrev)).1
          · have hI := (hInner (k'.val - (d01 + 1)) (by omega)).1
            rwa [show d01 + 1 + (k'.val - (d01 + 1)) = k'.val by omega] at hI
      rw [hS_eq, Finset.card_image_of_injective _ (fun x y hxy => Fin.ext (hrot_inj x.isLt y.isLt hxy))]
      have hcardK : (Finset.univ.filter fun k : Fin deg => k.val = 0 ∨ d01 + 1 ≤ k.val).card =
          deg - d01 := by
        have hcompl : (Finset.univ.filter fun k : Fin deg => k.val = 0 ∨ d01 + 1 ≤ k.val).card +
            (Finset.univ.filter fun k : Fin deg => 1 ≤ k.val ∧ k.val ≤ d01).card = deg := by
          have hd : Disjoint
              (Finset.univ.filter fun k : Fin deg => k.val = 0 ∨ d01 + 1 ≤ k.val)
              (Finset.univ.filter fun k : Fin deg => 1 ≤ k.val ∧ k.val ≤ d01) := by
            rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
          have hu : (Finset.univ.filter fun k : Fin deg => k.val = 0 ∨ d01 + 1 ≤ k.val) ∪
              (Finset.univ.filter fun k : Fin deg => 1 ≤ k.val ∧ k.val ≤ d01) = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hmid : (Finset.univ.filter fun k : Fin deg => 1 ≤ k.val ∧ k.val ≤ d01).card = d01 := by
          have heq : (Finset.univ.filter fun k : Fin deg => 1 ≤ k.val ∧ k.val ≤ d01) =
              Finset.univ.image (fun r : Fin d01 => (⟨r.val + 1, by omega⟩ : Fin deg)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx; exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨r, rfl⟩; dsimp; omega
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        omega
      exact hcardK
    rw [hcardInt]
    change deg = deg - d01 + bs.length + ps.length + 1
    omega
  -- `fanDegree D s ≤ fs.length`: every `k ∈ shellBoundaryEdges D s` yields a distinct backing face in `fs`.
  have hFanLe : fanDegree D s ≤ fs.length := by
    have hImgSub : (shellBoundaryEdges D s).image (boundaryEdgeFace D) ⊆ fs.toFinset := by
      intro f hf
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hf
      have hap : boundaryEdgeApex D k = s := (Finset.mem_filter.mp hkS).2
      have hsf : s ∈ (boundaryEdgeFace D k).val := by rw [boundaryEdgeFace_val D k, hap]; simp
      have hBnd2 : ((boundaryEdgeFace D k).val ∩ BoundarySites D).card = 2 := by
        have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
          D.owner_injective.ne (ownerStep_ne_of_lt_four D k (a := 0) (b := 1) (by omega) (by omega) (by omega))
        have hnotB : s ∉ BoundarySites D :=
          Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsSurv).1
        have heq : (boundaryEdgeFace D k).val ∩ BoundarySites D =
            {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
          rw [boundaryEdgeFace_val D k, hap]; ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hb⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hnotB hb).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
            · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
        rw [heq, Finset.card_pair hne]
      have hfSurv : boundaryEdgeFace D k ∈ E.survivingFaces := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hExc => ?_⟩
        obtain ⟨b, _, hfb⟩ := Finset.mem_biUnion.mp hExc
        have hnotB (u : Fin D.B) : D.boundary.owner u ≠ s := fun h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary u) (h ▸ (Finset.mem_sdiff.mp hsSurv).1)
        cases hblk : E.blocks b with
        | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk] at hfb
        | singleEar kEar hEar =>
          rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfb
          rw [hfb, rawOOOEars_face_val D hEar] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h <;> exact hnotB _ h.symm
        | forwardQuad kEar hQ =>
          rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb
          rcases hfb with h | h
          · rw [h, rawOOOEars_face_val D hQ.1] at hsf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
            rcases hsf with h | h | h <;> exact hnotB _ h.symm
          · rw [h, forwardQuadCap_face_val D hQ] at hsf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
            rcases hsf with h | h | h <;> exact hnotB _ h.symm
        | backwardQuad kEar hQ =>
          rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb
          rcases hfb with h | h
          · rw [h, rawOOOEars_face_val D hQ.1] at hsf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
            rcases hsf with h | h | h <;> exact hnotB _ h.symm
          · rw [h, ← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
              backwardQuadCap_face_val D hQ] at hsf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
            rcases hsf with h | h | h <;> exact hnotB _ h.symm
        | leaf4 _ _ | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
          have hbL : isLeafBlock (E.blocks b) = true := by simp [isLeafBlock, hblk]
          obtain ⟨p, x, fStart, fEnd, _, hxExc, _, _, _, hdirS, hdirE, hOnly⟩ :=
            leaf_block_star_pair E hCm4 b hbL
          have hpx : p ≠ x := fun h => (Finset.mem_sdiff.mp hsSurv).2 ((hOnly _ hfb s hsSurv hsf).1 ▸ h ▸ hxExc)
          have hpNB : p ∉ BoundarySites D :=
            Finset.disjoint_left.mp (disjoint_boundary_shell D).symm
              ((Finset.mem_sdiff.mp ((hOnly _ hfb s hsSurv hsf).1 ▸ hsSurv)).1)
          have hxNB : x ∉ BoundarySites D :=
            Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (excisedLeafSites_subset_shell E hxExc)
          have hbothIn : p ∈ (boundaryEdgeFace D k).val ∧ x ∈ (boundaryEdgeFace D k).val := by
            rcases (hOnly _ hfb s hsSurv hsf).2 with h1 | h2
            · obtain ⟨_, _, hxIn, hpIn, _, _, _, _⟩ :=
                directed_edge_owners D.normalizedCover fStart (a := x) (b := p) (by rw [hdirS]; simp)
              exact ⟨h1 ▸ hpIn, h1 ▸ hxIn⟩
            · obtain ⟨_, _, hpIn, hxIn, _, _, _, _⟩ :=
                directed_edge_owners D.normalizedCover fEnd (a := p) (b := x) (by rw [hdirE]; simp)
              exact ⟨h2 ▸ hpIn, h2 ▸ hxIn⟩
          obtain ⟨w, hwf, hwp, hwx⟩ := face_exists_third_label (boundaryEdgeFace D k) p x
          have hfv := face_vertices_of_three D.normalizedCover (boundaryEdgeFace D k) hpx
            hwp.symm hwx.symm hbothIn.1 hbothIn.2 hwf
          have hsub : (boundaryEdgeFace D k).val ∩ BoundarySites D ⊆ {w} := by
            intro z hz; obtain ⟨hzF, hzB⟩ := Finset.mem_inter.mp hz
            rw [hfv] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
            rcases hzF with rfl | rfl | rfl
            · exact (hpNB hzB).elim
            · exact (hxNB hzB).elim
            · rfl
          have hle := (Finset.card_le_card hsub).trans (by simp : ({w} : Finset _).card ≤ 1)
          omega
      rw [← hPart] at hfSurv
      simp only [Finset.mem_union] at hfSurv
      rcases hfSurv with (hc | hsso) | hbk
      · exfalso
        have h0 : ((boundaryEdgeFace D k).val ∩ BoundarySites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact (mem_interiorSites_iff D z).mp
            (excisedInteriorSites_subset_interior E ((Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hz).1))
            (Finset.mem_inter.mp hz).2
        omega
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso
        have hsub : (P.outsideFace u).val ∩ BoundarySites D ⊆ {P.support u} := by
          rw [P.outside_vertices u]; intro z hz
          obtain ⟨hzF, hzB⟩ := Finset.mem_inter.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
          rcases hzF with rfl | rfl | rfl
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · exact ((mem_interiorSites_iff D _).mp
              (excisedInteriorSites_subset_interior E (Finset.mem_inter.mp (P.vertex_mem _)).1) hzB).elim
          · rfl
        have hle := (Finset.card_le_card hsub).trans (by simp : ({P.support u} : Finset _).card ≤ 1)
        rw [huEq] at hle; omega
      · obtain ⟨x, _, hxEq⟩ := Finset.mem_image.mp hbk
        have hxNL : isLeafBlock (E.blocks x.val) = false := (Finset.mem_filter.mp x.property).2
        have hsp := blockBackingFace_spec E hNoOOO hCm4 x.val hxNL
        have hapEq : blockBackingApex E hNoOOO hCm4 x.val hxNL = s := by
          rw [← hxEq, hsp.2.2.1] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h ▸ (Finset.mem_sdiff.mp hsSurv).1)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h ▸ (Finset.mem_sdiff.mp hsSurv).1)).elim
          · exact h.symm
        exact List.mem_toFinset.mpr ((hMemFaces _).mpr ⟨x.val, hxNL, hxEq.symm, hapEq⟩)
    have hInjB : Set.InjOn (boundaryEdgeFace D) (shellBoundaryEdges D s : Set (Fin D.B)) := by
      intro k1 hk1 k2 hk2 hEq
      have hap2 : boundaryEdgeApex D k2 = s := (Finset.mem_filter.mp hk2).2
      have hnotB : boundaryEdgeApex D k2 ∉ BoundarySites D := by
        rw [hap2]
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsSurv).1
      have hdir : (D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)) ∈
          directedEdges (positiveTriangle (boundaryEdgeFace D k2)) := by
        rw [← hEq, boundaryEdgeFace_directedEdges D k1]; simp
      rw [boundaryEdgeFace_directedEdges D k2] at hdir
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
      rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact D.owner_injective h1
      · exact (hnotB (h2 ▸ D.boundary.owner_boundary _)).elim
      · exact (hnotB (h1 ▸ D.boundary.owner_boundary _)).elim
    calc fanDegree D s = (shellBoundaryEdges D s).card := rfl
      _ = ((shellBoundaryEdges D s).image (boundaryEdgeFace D)).card :=
          (Finset.card_image_of_injOn hInjB).symm
      _ ≤ fs.toFinset.card := Finset.card_le_card hImgSub
      _ ≤ fs.length := List.toFinset_card_le fs
  exact
    { fanFaces := fs
      fanBnds := bs
      fanPads := ps
      bnds_eq_arc := hbsArc
      bnds_end := hbsEnd
      bnds_nodup := hbsNd
      faces_nodup := hfsNd
      pads_nodup := hpsNd
      bnds_len_eq := hlenEq
      mem_faces_iff := hMemFaces
      mem_pads_iff := hMemPads
      mem_bnds_iff := hMemBnds
      deg_eq := hDegEq
      fanDegree_le_faces := hFanLe }

/-! ### Global Cyclic Boundary-Block, Backing-Face, and Leaf-Pad Aggregation -/

/-- Canonical shell signature `K4ShellSig` extracted from a vertex's cyclic
boundary-block fan `fanBnds` (splitting at the unique leaf block when present). -/
def shellSigOfFan {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (xb : Nat) (fanBnds : List (Fin B0)) : K4ShellSig :=
  match fanBnds.findIdx? (fun b => isLeafBlock (E.blocks b)) with
  | none => { isLp := false, xb := xb, g := fanBnds.length, gL := 0, gR := 0 }
  | some gL => { isLp := true, xb := xb, g := 0, gL := gL, gR := fanBnds.length - 1 - gL }

theorem shellSigOfFan_xb {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (xb : Nat) (fanBnds : List (Fin B0)) :
    (shellSigOfFan E xb fanBnds).xb = xb := by
  unfold shellSigOfFan; cases fanBnds.findIdx? _ <;> rfl

private theorem list_findIdx?_some_spec {α : Type*} (p : α → Bool) (l : List α) {i : ℕ}
    (h : l.findIdx? p = some i) : ∃ hi : i < l.length, p (l[i]'hi) = true := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findIdx?_cons] at h
    cases hpx : p x with
    | true =>
      simp only [hpx, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨by simp, hpx⟩
    | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨hjl, hjp⟩ := ih hj
      exact ⟨by simpa using Nat.succ_lt_succ hjl, hjp⟩

theorem shellSigOfFan_spec {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (xb : Nat) (fanBnds fanPads : List (Fin B0))
    (hPadsIff : ∀ b, b ∈ fanPads ↔ b ∈ fanBnds ∧ isLeafBlock (E.blocks b) = true)
    (hPadsLe : fanPads.length ≤ 1) :
    (shellSigOfFan E xb fanBnds).fanBlocks = fanBnds.length ∧
    (shellSigOfFan E xb fanBnds).leafCount = fanPads.length ∧
    ((shellSigOfFan E xb fanBnds).isLp = true ↔ fanPads.length = 1) ∧
    (fanPads.length = 0 → (shellSigOfFan E xb fanBnds).isLp = false ∧
      (shellSigOfFan E xb fanBnds).g = fanBnds.length) := by
  unfold shellSigOfFan
  cases hfi : fanBnds.findIdx? (fun b => isLeafBlock (E.blocks b)) with
  | none =>
    have hnoL : ∀ b ∈ fanBnds, isLeafBlock (E.blocks b) = false := by
      intro b hb
      have h := List.findIdx?_eq_none_iff.mp hfi b hb
      simpa using h
    have hp0 : fanPads = [] := by
      cases fanPads with
      | nil => rfl
      | cons c cs =>
        have hc := (hPadsIff c).mp List.mem_cons_self
        rw [hnoL c hc.1] at hc; cases hc.2
    subst hp0
    simp [K4ShellSig.fanBlocks, K4ShellSig.leafCount]
  | some gL =>
    obtain ⟨hgLt, hgLTrue⟩ := list_findIdx?_some_spec (fun b => isLeafBlock (E.blocks b)) fanBnds hfi
    have hpPos : 0 < fanPads.length := by
      have hm : fanBnds[gL]'hgLt ∈ fanPads := (hPadsIff _).mpr ⟨List.getElem_mem hgLt, hgLTrue⟩
      exact List.length_pos_of_mem hm
    have hp1 : fanPads.length = 1 := by omega
    simp [K4ShellSig.fanBlocks, K4ShellSig.leafCount, hp1]
    omega

/-- Helper: concatenating contiguous `finRotate B0` arcs along a list of lengths
produces a single `finRotate B0` arc of total length `sum`. -/
theorem flatMap_finRotate_arcs {B0 : ℕ} {α : Type*} (l : List α)
    (len : α → ℕ) (start : α → Fin B0) (b0 : Fin B0)
    (hChain : ∀ i (hi : i < l.length),
      start (l[i]'hi) = (finRotate B0)^[((l.take i).map len).sum] b0) :
    (l.flatMap fun x => (List.finRange (len x)).map fun r => (finRotate B0)^[r.val] (start x)) =
      (List.finRange ((l.map len).sum)).map fun t => (finRotate B0)^[t.val] b0 := by
  induction l generalizing b0 with
  | nil => simp
  | cons a rest ih =>
    have ha0 : start a = b0 := by
      have h := hChain 0 (by simp)
      simpa using h
    rw [List.flatMap_cons, ha0, List.map_cons, List.sum_cons]
    have ih' := ih ((finRotate B0)^[len a] b0) (fun i hi => by
      have h := hChain (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at h
      rw [h, Nat.add_comm (len a), Function.iterate_add_apply])
    rw [ih']
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_append, List.length_map, List.length_finRange] at hk1 hk2
      rw [List.getElem_map, List.getElem_finRange]
      by_cases hka : k < len a
      · rw [List.getElem_append_left (by simp [hka]), List.getElem_map, List.getElem_finRange]
        simp only [Fin.val_cast]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp only [List.length_map, List.length_finRange, Fin.val_cast, ← Function.iterate_add_apply]
        congr 1; omega

/-- Global cyclic boundary-block, backing-face, and leaf-pad partition across all
`P.size` surviving shell vertices starting from any chosen anchor `idx0: Fin P.size`. -/
theorem excised_fan_global_agg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (idx0 : Fin P.size) :
    let rotP (t : Fin P.size) : Fin P.size := (finRotate P.size)^[t.val] idx0
    let fan (idx : Fin P.size) := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx
    let b0 := supBlkIdx E hCm4 P ((finRotate P.size).symm idx0)
    ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds) =
      (List.finRange B0).map (fun r => (finRotate B0)^[r.val] b0) ∧
    ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanFaces).Perm
      (backingFaces E hNoOOO hCm4).toList ∧
    ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanPads).Perm
      (Finset.univ.filter fun b : Fin B0 => isLeafBlock (E.blocks b) = true).toList := by
  intro rotP fan b0
  have hPpos : 0 < P.size := by
    have h1 := excisedPatch_size_eq P
    let CR := extractDeepCoreRing D hT hConn
    have h4 : 4 ≤ (deepShellSites D).card := by
      rw [← CR.core_surj, Finset.card_image_of_injective _ CR.core_inj, Finset.card_univ, Fintype.card_fin]
      exact CR.hR4
    have hle := Finset.card_le_card (deepShellSites_subset_survivingShell E hCm4)
    omega
  have hrotP_bij : Function.Bijective rotP := by
    have hinj : Function.Injective rotP := by
      intro x y hxy
      have hv := congrArg Fin.val hxy
      rw [finRotate_iterate_val, finRotate_iterate_val] at hv
      have h0 := idx0.isLt; have hx := x.isLt; have hy := y.isLt
      have hsub (z : ℕ) (hz : z < P.size) :
          (idx0.val + z) % P.size = if idx0.val + z < P.size then idx0.val + z else idx0.val + z - P.size := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [← Nat.mod_eq_of_lt (show idx0.val + z - P.size < P.size by omega),
            ← Nat.add_mod_right (idx0.val + z - P.size) P.size,
            show idx0.val + z - P.size + P.size = idx0.val + z by omega]
      rw [hsub x.val hx, hsub y.val hy] at hv
      exact Fin.ext (by split_ifs at hv <;> omega)
    exact (Finite.injective_iff_bijective).mp hinj
  -- 1. Every `b: Fin B0` belongs to `(fan (rotP t)).fanBnds` for a UNIQUE `t: Fin P.size`.
  have hBndsNodup : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (fan (rotP t)).bnds_nodup, ?_⟩
    refine (List.nodup_finRange P.size).pairwise_of_forall_ne fun t1 _ t2 _ hne => ?_
    intro b h1 h2
    have h1' := ((fan (rotP t1)).mem_bnds_iff b).mp h1
    have h2' := ((fan (rotP t2)).mem_bnds_iff b).mp h2
    have hvEq : P.vertex (rotP t1) = P.vertex (rotP t2) := by
      rcases h1' with ⟨hNL1, ha1⟩ | hp1 <;> rcases h2' with ⟨hNL2, ha2⟩ | hp2
      · exact ha1.symm.trans ha2
      · cases hblk : E.blocks b <;> simp [isLeafBlock, blockLeafParent, hblk] at hNL1 hp2
      · cases hblk : E.blocks b <;> simp [isLeafBlock, blockLeafParent, hblk] at hNL2 hp1
      · exact Option.some.inj (hp1.symm.trans hp2)
    exact hne (hrotP_bij.1 (P.vertex.injective hvEq))
  have hBndsCover : ∀ b : Fin B0, b ∈ ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds) := by
    intro b
    have hsEx : ∃ s ∈ E.survivingShell,
        (∃ hNL : isLeafBlock (E.blocks b) = false, blockBackingApex E hNoOOO hCm4 b hNL = s) ∨
        blockLeafParent (E.blocks b) = some s := by
      by_cases hL : isLeafBlock (E.blocks b) = false
      · exact ⟨blockBackingApex E hNoOOO hCm4 b hL,
          (blockBackingFace_spec E hNoOOO hCm4 b hL).2.1, Or.inl ⟨hL, rfl⟩⟩
      · have hLT : isLeafBlock (E.blocks b) = true := Bool.eq_true_of_not_eq_false hL
        obtain ⟨p, _, _, _, hpS, _, hPar, _, _, _, _, _⟩ := leaf_block_star_pair E hCm4 b hLT
        exact ⟨p, hpS, Or.inr hPar⟩
    obtain ⟨s, hsS, hsCond⟩ := hsEx
    have hsV : s ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image, excisedInteriorSites_inter_shell E]; exact hsS
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hsV
    obtain ⟨t, rfl⟩ := hrotP_bij.2 idx
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ((fan (rotP t)).mem_bnds_iff b).mpr hsCond⟩
  have hBndsLen : (((List.finRange P.size).map fun t => (fan (rotP t)).fanBnds.length).sum) = B0 := by
    have h1 : (((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds).length) = B0 := by
      have hp : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds).Perm
          (List.finRange B0) :=
        List.perm_ext_iff_of_nodup hBndsNodup (List.nodup_finRange B0) |>.mpr fun b => by
          simp [hBndsCover b]
      simpa using hp.length_eq
    simpa [List.length_flatMap] using h1
  -- Chain `supBlkIdx` along `rotP`.
  have hChain : ∀ i (hi : i < (List.finRange P.size).length),
      supBlkIdx E hCm4 P ((finRotate P.size).symm (rotP ((List.finRange P.size)[i]'hi))) =
      (finRotate B0)^[(((List.finRange P.size).take i).map fun t => (fan (rotP t)).fanBnds.length).sum] b0 := by
    intro i
    induction i with
    | zero =>
      intro _; simp [rotP, b0]
    | succ m ih =>
      intro hm
      have hm' : m < (List.finRange P.size).length := by omega
      have hprev := ih hm'
      have hStep : (finRotate P.size).symm (rotP ((List.finRange P.size)[m + 1]'hm)) =
          rotP ((List.finRange P.size)[m]'hm') := by
        simp only [List.getElem_finRange, rotP, Fin.val_cast]
        rw [Function.iterate_succ_apply']
        exact (finRotate P.size).symm_apply_apply _
      rw [hStep, ← (fan (rotP ((List.finRange P.size)[m]'hm'))).bnds_end, hprev]
      rw [List.take_succ_eq_append_getElem hm', List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Nat.add_comm, Function.iterate_add_apply]
  have hBndsEq : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds) =
      (List.finRange B0).map (fun r => (finRotate B0)^[r.val] b0) := by
    have hcongr : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds) =
        ((List.finRange P.size).flatMap fun t =>
          (List.finRange (fan (rotP t)).fanBnds.length).map fun r =>
            (finRotate B0)^[r.val] (supBlkIdx E hCm4 P ((finRotate P.size).symm (rotP t)))) := by
      congr 1; funext t; exact (fan (rotP t)).bnds_eq_arc
    rw [hcongr, flatMap_finRotate_arcs (List.finRange P.size)
      (fun t => (fan (rotP t)).fanBnds.length)
      (fun t => supBlkIdx E hCm4 P ((finRotate P.size).symm (rotP t))) b0 hChain, hBndsLen]
  -- 2. `fanFaces` permutes `(backingFaces E hNoOOO hCm4).toList`.
  have hFacesPerm : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanFaces).Perm
      (backingFaces E hNoOOO hCm4).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun f => ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun t _ => (fan (rotP t)).faces_nodup, ?_⟩
      refine (List.nodup_finRange P.size).pairwise_of_forall_ne fun t1 _ t2 _ hne => ?_
      intro f h1 h2
      obtain ⟨b1, hNL1, hEq1, ha1⟩ := ((fan (rotP t1)).mem_faces_iff f).mp h1
      obtain ⟨b2, hNL2, hEq2, ha2⟩ := ((fan (rotP t2)).mem_faces_iff f).mp h2
      have hb : b1 = b2 := blockBackingFace_inj E hNoOOO hCm4 hNL1 hNL2 (hEq1.symm.trans hEq2)
      subst hb
      exact hne (hrotP_bij.1 (P.vertex.injective (ha1.symm.trans ha2)))
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, backingFaces,
        Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨t, hf⟩
        obtain ⟨b, hNL, rfl, _⟩ := ((fan (rotP t)).mem_faces_iff f).mp hf
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hNL⟩, rfl⟩
      · rintro ⟨b, hbM, rfl⟩
        have hNL : isLeafBlock (E.blocks b) = false := (Finset.mem_filter.mp hbM).2
        have hsS := (blockBackingFace_spec E hNoOOO hCm4 b hNL).2.1
        have hsV : blockBackingApex E hNoOOO hCm4 b hNL ∈ Finset.univ.image P.vertex := by
          rw [P.vertex_image, excisedInteriorSites_inter_shell E]; exact hsS
        obtain ⟨idx, _, hidxEq⟩ := Finset.mem_image.mp hsV
        obtain ⟨t, rfl⟩ := hrotP_bij.2 idx
        exact ⟨t, ((fan (rotP t)).mem_faces_iff _).mpr ⟨b, hNL, rfl, hidxEq.symm⟩⟩
  -- 3. `fanPads` permutes leaf blocks.
  have hPadsPerm : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanPads).Perm
      (Finset.univ.filter fun b : Fin B0 => isLeafBlock (E.blocks b) = true).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun b => ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun t _ => (fan (rotP t)).pads_nodup, ?_⟩
      refine (List.nodup_finRange P.size).pairwise_of_forall_ne fun t1 _ t2 _ hne => ?_
      intro b h1 h2
      have hp1 := ((fan (rotP t1)).mem_pads_iff b).mp h1
      have hp2 := ((fan (rotP t2)).mem_pads_iff b).mp h2
      exact hne (hrotP_bij.1 (P.vertex.injective (Option.some.inj (hp1.symm.trans hp2))))
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ]
      constructor
      · rintro ⟨t, hb⟩
        have hPar := ((fan (rotP t)).mem_pads_iff b).mp hb
        cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hPar ⊢
      · intro hL
        obtain ⟨p, _, _, _, hpS, _, hPar, _, _, _, _, _⟩ := leaf_block_star_pair E hCm4 b hL
        have hsV : p ∈ Finset.univ.image P.vertex := by
          rw [P.vertex_image, excisedInteriorSites_inter_shell E]; exact hpS
        obtain ⟨idx, _, hidxEq⟩ := Finset.mem_image.mp hsV
        obtain ⟨t, rfl⟩ := hrotP_bij.2 idx
        exact ⟨t, ((fan (rotP t)).mem_pads_iff b).mpr (hidxEq ▸ hPar)⟩
  exact ⟨hBndsEq, hFacesPerm, hPadsPerm⟩

/-- Unconditional `K4ExcisedWellFormed` constructor for `cleanExcisedComplex D`
(`oooBoundaryEdges D = ∅`, `e1 = e2 = a = 0`, `B0 = D.B`). -/
theorem K4ExcisedWellFormed.ofClean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {cert : K4SliceCert} (hClean : oooBoundaryEdges D = ∅)
    (hB0 : cert.B0 = D.B) (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) (ha0 : cert.a = 0) :
    K4ExcisedWellFormed D cert (hB0.symm ▸ cleanExcisedComplex D) := by
  have hrootNotSh : hCore.root.val ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hCore.root_deep
  have hdeepSub : deepSites D.center ⊆ originalBlock hCore.root := by
    rw [hCore.block_eq_interior]; exact DeepSites_subset_interior D
  have hcard3 : 3 ≤ (originalBlock hCore.root).card := by
    rw [hCore.block_eq_interior]
    have h4 := interior_degree_ge_four D (DeepSites_subset_interior D hCore.root_deep)
    have hsub : neighbors D.center hCore.root.val ⊆ D.interiorSites := fun x hx =>
      deep_neighbor_mem_interior D hCore.root_deep (mem_neighbors.mp hx)
    have hcard := Finset.card_le_card hsub
    exact le_trans (by omega) hcard
  let P : CentralPatchBoundary.Data D.center D.interiorSites :=
    hCore.block_eq_interior ▸
      CentralPatchBoundary.of_normalizedCover D.normalizedCover hCore.root hrootNotSh hdeepSub hcard3
  have hPart := (clean_face_partition D hT hCore P hClean).2.2.2
  have hNoOOO : ∀ f : D.Face, ¬ (f.val ⊆ BoundarySites D) := by
    intro f hfSub
    have hfU : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by rw [hPart]; exact Finset.mem_univ f
    simp only [Finset.mem_union] at hfU
    rcases hfU with (hc | hsso) | hsoo
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [f.card]; omega : 0 < f.val.card)
      exact (mem_interiorSites_iff D v).mp ((Finset.mem_filter.mp hc).2 hv) (hfSub hv)
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hsso
      have hv : P.vertex idx ∈ (P.outsideFace idx).val := by rw [P.outside_vertices idx]; simp
      exact (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem idx)).1 (hfSub hv)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsoo
      have hap : boundaryEdgeApex D k ∈ (boundaryEdgeFace D k).val := by
        rw [boundaryEdgeFace_val D k]; simp
      have hkO : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfSub hap⟩
      rw [hClean] at hkO; exact Finset.notMem_empty k hkO
  have hAux : ∀ {B0 : ℕ} (hB : B0 = D.B) (E : K4ExcisedComplex D B0),
      E = hB.symm ▸ cleanExcisedComplex D →
      (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true).card = 0 ∧
      (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true).card = 0 ∧
      (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true).card = 0 := by
    intro B0 hB E hE
    subst hB; subst hE
    exact ⟨by simp [cleanExcisedComplex, isSingleEarBlock],
      by simp [cleanExcisedComplex, isQuadBlock],
      by simp [cleanExcisedComplex, isLeafBlock]⟩
  obtain ⟨h1, h2, h3⟩ := hAux hB0 (hB0.symm ▸ cleanExcisedComplex D) rfl
  exact K4ExcisedWellFormed.ofA0 ha0 (fun f _ => hNoOOO f)
    (h1.trans he1.symm) (h2.trans he2.symm) h3

/-! ## Section 3: Surviving Pocket Attachment & Unconditional `k4CorridorDecomp_of_excised` -/

/-- Every excised leaf `x ∈ E.excisedLeafSites` belongs to a unique leaf block `b`
and has ONLY ONE neighbor in `D.interiorSites`, namely `b`'s surviving-shell parent. -/
theorem excisedLeaf_unique_interior_neighbor {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {x : Fin D.m} (hx : x ∈ E.excisedLeafSites) :
    ∃ b : Fin B0, isLeafBlock (E.blocks b) = true ∧
      (E.blocks b).excisedLeaves = {x} ∧
      ∀ y ∈ D.interiorSites, VoronoiAdjacent D.center x y →
        blockLeafParent (E.blocks b) = some y := by
  obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx
  have hbL : isLeafBlock (E.blocks b) = true := by
    cases hblk : E.blocks b <;> simp [K4ExcisionBlock.excisedLeaves, isLeafBlock, hblk] at hxb ⊢
  have hleavesEq : (E.blocks b).excisedLeaves = {x} := by
    cases hblk : E.blocks b <;> simp [K4ExcisionBlock.excisedLeaves, hblk] at hxb ⊢
    · rw [hxb]
    · rw [hxb]
  obtain ⟨p, _, _, _, _, _, hPar, _, _, _, _, hOnly⟩ :=
    leaf_block_star_pair E hCm4 b hbL
  have hIncSub : incidentFaces D x ⊆ (E.blocks b).excisedFaces := by
    cases hblk : E.blocks b with
    | ordinary _ => simp [isLeafBlock, hblk] at hbL
    | singleEar _ _ => simp [isLeafBlock, hblk] at hbL
    | forwardQuad _ _ => simp [isLeafBlock, hblk] at hbL
    | backwardQuad _ _ => simp [isLeafBlock, hblk] at hbL
    | leaf4 lf _ =>
      rw [hblk, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hxb
      subst hxb; rw [lf.hIncX]; intro f hf; simpa [K4ExcisionBlock.excisedFaces, hblk] using hf
    | leaf4Cm4 _ _ ls _ _ _ _ _ _ _ excF =>
      rw [hblk, K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hxb
      subst hxb; have hw := hCm4 b; unfold Leaf4Cm4WellFormed at hw; rw [hblk] at hw
      simpa [K4ExcisionBlock.excisedFaces, hblk] using hw.2.2.2.2.2.1
  refine ⟨b, hbL, hleavesEq, fun y hyI hadj => ?_⟩
  have hxNb : x ∉ unitBoundaryCells D.center :=
    (mem_interiorSites_iff D x).mp (ShellSites_subset_interior D (excisedLeafSites_subset_shell E hx))
  let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
    D.normalizedCover hxNb ⟨y, hadj⟩
  have hfIncX : st.face.val ∈ incidentFaces D x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, st.face.property⟩
  have hfExcB : st.face.val ∈ (E.blocks b).excisedFaces := hIncSub hfIncX
  have hfExc : st.face.val ∈ E.excisedFaces := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hfExcB⟩
  have hyInF : y ∈ st.face.val.val := by rw [st.complete_faces]; simp
  have hyNotDeep : y ∉ DeepSites D := fun hyD =>
    Finset.disjoint_left.mp (excisedFace_disjoint_deep E hCm4 hfExc) hyInF hyD
  have hyShell : y ∈ ShellSites D := by
    rw [← shell_union_deep_eq_interior D] at hyI
    exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
  have hyNotLeaf : y ∉ E.excisedLeafSites := fun hyL => by
    obtain ⟨b', _, hyb'⟩ := Finset.mem_biUnion.mp hyL
    have hbb' : b ≠ b' := fun hEq => by
      subst hEq; rw [hleavesEq, Finset.mem_singleton] at hyb'; exact hadj.1 hyb'.symm
    have hfInB' : st.face.val ∈ (E.blocks b').excisedFaces := by
      have hfIncY : st.face.val ∈ incidentFaces D y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyInF⟩
      cases hblk' : E.blocks b' with
      | ordinary _ => simp [K4ExcisionBlock.excisedLeaves, hblk'] at hyb'
      | singleEar _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk'] at hyb'
      | forwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk'] at hyb'
      | backwardQuad _ _ => simp [K4ExcisionBlock.excisedLeaves, hblk'] at hyb'
      | leaf4 lf' _ =>
        rw [hblk', K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hyb'
        have hfIncX' : st.face.val ∈ incidentFaces D lf'.x := hyb' ▸ hfIncY
        rw [lf'.hIncX] at hfIncX'; simpa [K4ExcisionBlock.excisedFaces, hblk'] using hfIncX'
      | leaf4Cm4 _ _ ls' _ _ _ _ _ _ _ excF' =>
        rw [hblk', K4ExcisionBlock.excisedLeaves, Finset.mem_singleton] at hyb'
        have hw' := hCm4 b'; unfold Leaf4Cm4WellFormed at hw'; rw [hblk'] at hw'
        have hfIncX' : st.face.val ∈ incidentFaces D ls' := hyb' ▸ hfIncY
        simpa [K4ExcisionBlock.excisedFaces, hblk'] using hw'.2.2.2.2.2.1 hfIncX'
    exact Finset.disjoint_left.mp (E.faces_disjoint (Finset.mem_univ b) (Finset.mem_univ b') hbb')
      hfExcB hfInB'
  have hySurv : y ∈ E.survivingShell := Finset.mem_sdiff.mpr ⟨hyShell, hyNotLeaf⟩
  have hyp : y = p := (hOnly st.face.val hfExcB y hySurv hyInF).1
  rwa [hyp]

theorem outerCoreApex_not_excisedLeaf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    CR.outerCoreApex j ∉ E.excisedLeafSites := by
  intro hx
  obtain ⟨b, _, _, hUniq⟩ := excisedLeaf_unique_interior_neighbor E hCm4 hx
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  have h1 : VoronoiAdjacent D.center (CR.outerCoreApex j) (CR.core j) :=
    adjacent_of_face D (CR.outerCoreFace j) hsp.2.1 hsp.1 hfsp.2.1
  have h2 : VoronoiAdjacent D.center (CR.outerCoreApex j) (CR.core (finRotate CR.R j)) :=
    adjacent_of_face D (CR.outerCoreFace j) hsp.2.2.1 hsp.1 hfsp.2.2.1
  have hp1 := hUniq _ (ShellSites_subset_interior D (CR.core_mem_shell j)) h1
  have hp2 := hUniq _ (ShellSites_subset_interior D (CR.core_mem_shell (finRotate CR.R j))) h2
  have hEq := Option.some.inj (hp1.symm.trans hp2)
  have h4 := CR.hR4
  exact finRotate_ne_self_of_two_le (by omega) j (CR.core_inj hEq).symm

theorem outerCoreApex_not_deepShell {D : RadialStrictVoronoiCover 30 radius}
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D) (j : Fin CR.R) :
    CR.outerCoreApex j ∉ deepShellSites D := by
  intro hds
  obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp (CR.core_surj.symm ▸ hds)
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  have h4 := CR.hR4
  have hkj : k ≠ j := fun h => hsp.2.1 (hkEq.symm.trans (by rw [h]))
  have hkNext : k ≠ finRotate CR.R j := fun h => hsp.2.2.1 (hkEq.symm.trans (by rw [h]))
  have hadj1 : VoronoiAdjacent D.center (CR.core j) (CR.core k) :=
    hkEq ▸ adjacent_of_face D (CR.outerCoreFace j) hsp.2.1.symm hfsp.2.1 hsp.1
  have hadj2 : VoronoiAdjacent D.center (CR.core (finRotate CR.R j)) (CR.core k) :=
    hkEq ▸ adjacent_of_face D (CR.outerCoreFace j) hsp.2.2.1.symm hfsp.2.2.1 hsp.1
  have hcon1 : CoreConsecutive CR (CR.core j) (CR.core k) := by
    have h := no_pureShell_path_between_nonconsecutive_core hConn CR [CR.core j, CR.core k]
      (by simp) (List.nodup_cons.mpr ⟨by simp [hadj1.1], List.nodup_singleton _⟩)
      (CR.core_mem_deepShell j) (CR.core_mem_deepShell k)
      (fun i hi h0 hl => by simp at hi hl; omega)
      (fun i hi => by simp at hi; subst hi; exact hadj1)
    simpa using h
  have hcon2 : CoreConsecutive CR (CR.core (finRotate CR.R j)) (CR.core k) := by
    have h := no_pureShell_path_between_nonconsecutive_core hConn CR
      [CR.core (finRotate CR.R j), CR.core k]
      (by simp)
      (List.nodup_cons.mpr ⟨by rw [List.mem_singleton]; exact hadj2.1, List.nodup_singleton _⟩)
      (CR.core_mem_deepShell (finRotate CR.R j)) (CR.core_mem_deepShell k)
      (fun i hi h0 hl => by simp at hi hl; omega)
      (fun i hi => by simp at hi; subst hi; exact hadj2)
    simpa using h
  have hjk : j = finRotate CR.R k := by
    obtain ⟨t, ht⟩ := hcon1
    have hmem1 : CR.core j ∈ ({CR.core t, CR.core (finRotate CR.R t)} : Finset _) := by rw [← ht]; simp
    have hmem2 : CR.core k ∈ ({CR.core t, CR.core (finRotate CR.R t)} : Finset _) := by rw [← ht]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact (hkj (CR.core_inj (h2.trans h1.symm))).elim
    · exact (hkNext (by rw [CR.core_inj h2, ← CR.core_inj h1])).elim
    · rw [CR.core_inj h1, ← CR.core_inj h2]
    · exact (hkj (CR.core_inj (h2.trans h1.symm))).elim
  have hkNext2 : k = finRotate CR.R (finRotate CR.R j) := by
    obtain ⟨t, ht⟩ := hcon2
    have hmem1 : CR.core (finRotate CR.R j) ∈ ({CR.core t, CR.core (finRotate CR.R t)} : Finset _) := by rw [← ht]; simp
    have hmem2 : CR.core k ∈ ({CR.core t, CR.core (finRotate CR.R t)} : Finset _) := by rw [← ht]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact (hkNext (CR.core_inj (h2.trans h1.symm))).elim
    · rw [CR.core_inj h2, ← CR.core_inj h1]
    · exact (hkj ((CR.core_inj h2).trans ((finRotate CR.R).injective (CR.core_inj h1).symm))).elim
    · exact (hkNext (CR.core_inj (h2.trans h1.symm))).elim
  exact finRotate_three_ne_self_of_four_le h4 j (by rw [← hkNext2, ← hjk])

theorem outerCoreApex_boundary_or_survivingPureShell {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} (hConn : DeepGraphConnected D) (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) (CR : DeepCoreRing D) (j : Fin CR.R) :
    CR.outerCoreApex j ∈ BoundarySites D ∨ CR.outerCoreApex j ∈ survivingPureShell D E := by
  rcases site_trichotomy D (CR.outerCoreApex j) with hB | hS | hD
  · exact Or.inl hB
  · right
    rw [← (deepShellSites_union_pureShellSites D).1] at hS
    have hP : CR.outerCoreApex j ∈ pureShellSites D :=
      (Finset.mem_union.mp hS).resolve_left (outerCoreApex_not_deepShell hConn CR j)
    exact Finset.mem_inter.mpr ⟨hP, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hP).1, outerCoreApex_not_excisedLeaf E hCm4 CR j⟩⟩
  · exact (CR.outerCoreApex_not_deep hConn j hD).elim

theorem survivingPureShell_subset_pureShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : survivingPureShell D E ⊆ pureShellSites D :=
  Finset.inter_subset_left

theorem survivingShell_eq_deepShell_union_survivingPureShell {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    E.survivingShell = deepShellSites D ∪ survivingPureShell D E ∧
    Disjoint (deepShellSites D) (survivingPureShell D E) := by
  have hdisj : Disjoint (deepShellSites D) (survivingPureShell D E) :=
    Finset.disjoint_of_subset_right Finset.inter_subset_left (deepShellSites_union_pureShellSites D).2
  refine ⟨?_, hdisj⟩
  ext x
  simp only [Finset.mem_union, survivingPureShell, Finset.mem_inter]
  constructor
  · intro hx
    have hxS : x ∈ ShellSites D := (Finset.mem_sdiff.mp hx).1
    rw [← (deepShellSites_union_pureShellSites D).1] at hxS
    rcases Finset.mem_union.mp hxS with hD | hP
    · exact Or.inl hD
    · exact Or.inr ⟨hP, hx⟩
  · rintro (hD | ⟨_, hxS⟩)
    · exact deepShellSites_subset_survivingShell E hCm4 hD
    · exact hxS

theorem survivingPocketCounts_eq_of_noLeaf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hNoLeaf : E.excisedLeafSites = ∅) :
    E.survivingShell = ShellSites D ∧
    survivingPureShell D E = pureShellSites D ∧
    survivingSinglePocketCount D E = singlePocketCount D ∧
    survivingDoublePocketCount D E = doublePocketCount D := by
  have hSurv : E.survivingShell = ShellSites D := by
    unfold K4ExcisedComplex.survivingShell; rw [hNoLeaf, Finset.sdiff_empty]
  have hPure : survivingPureShell D E = pureShellSites D := by
    unfold survivingPureShell; rw [hSurv]
    exact Finset.inter_eq_left.mpr (fun x hx => (Finset.mem_filter.mp hx).1)
  have hS1 : survivingSinglePocketSites D E = singlePocketSites D := by
    unfold survivingSinglePocketSites singlePocketSites; rw [hPure]
  have hS2 : survivingDoublePocketEdges D E = doublePocketEdges D := by
    unfold survivingDoublePocketEdges doublePocketEdges; rw [hPure]
  exact ⟨hSurv, hPure, congrArg Finset.card hS1, congrArg Finset.card hS2⟩

theorem survivingPureShell_partition_of_maxDeg_le_one {D : RadialStrictVoronoiCover 30 radius}
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1) :
    survivingPureShell D E = survivingSinglePocketSites D E ∪ survivingDoublePocketSites D E ∧
    Disjoint (survivingSinglePocketSites D E) (survivingDoublePocketSites D E) := by
  have hdisj : Disjoint (survivingSinglePocketSites D E) (survivingDoublePocketSites D E) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hno := (Finset.mem_filter.mp hv1).2
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv2
    obtain ⟨heE, u, w, huP, hwP, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj := (pair_mem_voronoiEdges_iff D.center u w).mp heE
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact hno w hwP hadj
    · exact hno u huP hadj.symm
  refine ⟨?_, hdisj⟩
  ext v
  simp only [Finset.mem_union]
  constructor
  · intro hvP
    have hle := hNoP3 v hvP
    by_cases h0 : (neighbors D.center v ∩ survivingPureShell D E).card = 0
    · left
      refine Finset.mem_filter.mpr ⟨hvP, fun w hwP hadj => ?_⟩
      have hm : w ∈ neighbors D.center v ∩ survivingPureShell D E :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hwP⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty w hm
    · right
      have h1 : (neighbors D.center v ∩ survivingPureShell D E).card = 1 := by omega
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp h1
      have hwM : w ∈ neighbors D.center v ∩ survivingPureShell D E := by rw [hwEq]; simp
      have hadj : VoronoiAdjacent D.center v w := mem_neighbors.mp (Finset.mem_inter.mp hwM).1
      have hwP : w ∈ survivingPureShell D E := (Finset.mem_inter.mp hwM).2
      have hvInW : v ∈ neighbors D.center w ∩ survivingPureShell D E :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm, hvP⟩
      have hwEqV : neighbors D.center w ∩ survivingPureShell D E = {v} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvInW) (by simpa using hNoP3 w hwP)).symm
      refine Finset.mem_biUnion.mpr ⟨{v, w}, Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center v w).mpr hadj,
        v, w, hvP, hwP, hadj.1, rfl, hwEq, hwEqV⟩, by simp⟩
  · rintro (hv1 | hv2)
    · exact (Finset.mem_filter.mp hv1).1
    · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv2
      obtain ⟨_, u, w, huP, hwP, _, rfl, _, _⟩ := Finset.mem_filter.mp he
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl <;> assumption

/-- Excised generalization of `coreBlock_pureShell_component_two_ring_neighbors`:
under `ExcisedCoreBlockCover D E`, any nonempty `survivingPureShell`-closed
component `C ⊆ survivingPureShell D E` has at least two neighbors in
`deepShellSites D`. -/
theorem excisedCoreBlock_pureShell_component_two_core_neighbors
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    {C : Finset (Fin D.m)} (hCne : C.Nonempty) (hCsub : C ⊆ survivingPureShell D E)
    (hClosed : ∀ x ∈ C, ∀ y ∈ survivingPureShell D E, VoronoiAdjacent D.center x y → y ∈ C) :
    2 ≤ ((C.biUnion (neighbors D.center)) ∩ deepShellSites D).card := by
  let NSet := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  let C' : Finset (Fin D.m) := C ∪ (E.excisedLeafSites.filter fun x =>
    ∃ b : Fin B0, x ∈ (E.blocks b).excisedLeaves ∧ ∃ p ∈ C, blockLeafParent (E.blocks b) = some p)
  obtain ⟨w, hwC⟩ := hCne
  have hwSurv : w ∈ E.survivingShell := (Finset.mem_inter.mp (hCsub hwC)).2
  have hwI : w ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_sdiff.mp hwSurv).1
  have hwInBlock : ⟨w, hwI⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCoreE.root := by
    rw [← mem_originalBlock, hCoreE.block_eq]; exact Finset.mem_union_right _ hwSurv
  obtain ⟨hreach, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hwInBlock
  have hrootNotC' : hCoreE.root.val ∉ C' := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hCsub h1)).2).1 hCoreE.root_deep
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D)
        (excisedLeafSites_subset_shell E (Finset.mem_filter.mp h2).1) hCoreE.root_deep
  have hstep_to_N : ∀ (y z : InteriorVertex D.center),
      y.val ∉ C' → z.val ∈ C' → adj D.center y z → y.val ∈ NSet := by
    intro y z hyNot hzC' hadjYZ
    have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
    have hzI : z.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact z.property
    have hzC : z.val ∈ C := by
      rcases Finset.mem_union.mp hzC' with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨hzL, b, hzb, p, hpC, hPar⟩ := Finset.mem_filter.mp h2
        obtain ⟨b', _, hle', hUniq⟩ := excisedLeaf_unique_interior_neighbor E hCm4 hzL
        have hbb' : b = b' := by
          by_contra hne
          exact Finset.disjoint_left.mp (E.leaves_disjoint (Finset.mem_univ b) (Finset.mem_univ b') hne)
            hzb (by dsimp only; rw [hle']; simp)
        subst b'
        have hyEqP : y.val = p := Option.some.inj ((hUniq y.val hyI hadjYZ.symm).symm.trans hPar)
        exact hyNot (Finset.mem_union_left _ (hyEqP ▸ hpC))
    have hyNotLeaf : y.val ∉ E.excisedLeafSites := fun hyL => by
      obtain ⟨b, _, hle, hUniq⟩ := excisedLeaf_unique_interior_neighbor E hCm4 hyL
      have hParZ := hUniq z.val hzI hadjYZ
      exact hyNot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hyL, b, by rw [hle]; simp, z.val, hzC, hParZ⟩))
    have hzPure : z.val ∈ pureShellSites D := (Finset.mem_inter.mp (hCsub hzC)).1
    have hyNotDeep : y.val ∉ DeepSites D := fun hyD =>
      (Finset.mem_filter.mp hzPure).2 y.val hyD hadjYZ.symm
    have hyShell : y.val ∈ ShellSites D := by
      rw [← shell_union_deep_eq_interior D] at hyI
      exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
    have hySurv : y.val ∈ E.survivingShell := Finset.mem_sdiff.mpr ⟨hyShell, hyNotLeaf⟩
    have hyNotPure : y.val ∉ survivingPureShell D E := fun hyP =>
      hyNot (Finset.mem_union_left _ (hClosed z.val hzC y.val hyP hadjYZ.symm))
    have hyDS : y.val ∈ deepShellSites D := by
      rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hySurv
      exact (Finset.mem_union.mp hySurv).resolve_right hyNotPure
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨z.val, hzC, mem_neighbors.mpr hadjYZ.symm⟩, hyDS⟩
  change 2 ≤ NSet.card
  by_contra hlt2
  by_cases h0 : NSet.card = 0
  · have hEmpty : NSet = ∅ := Finset.card_eq_zero.mp h0
    have hnotC' : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (adj D.center) hCoreE.root x → x.val ∉ C' := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC'
      | tail _ hadj ih =>
        intro hzC'
        have := hstep_to_N _ _ ih hzC' hadj
        rw [hEmpty] at this; exact Finset.notMem_empty _ this
    exact hnotC' ⟨w, hwI⟩ hreach (Finset.mem_union_left _ hwC)
  · have h1 : NSet.card = 1 := by omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp h1
    have hsDS : s ∈ deepShellSites D :=
      (Finset.mem_inter.mp (show s ∈ NSet by rw [hsEq]; simp)).2
    have hsI : s ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
      rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_filter.mp hsDS).1
    let vs : InteriorVertex D.center := ⟨s, hsI⟩
    have hneRoot : vs ≠ hCoreE.root := fun hEq => by
      have hval : s = hCoreE.root.val := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hsDS).1
        (hval ▸ hCoreE.root_deep)
    have hneW : vs ≠ ⟨w, hwI⟩ := fun hEq => by
      have hval : s = w := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hsDS
        (hval ▸ (Finset.mem_inter.mp (hCsub hwC)).1)
    have hav := havoid vs hneRoot hneW
    have hnotC' : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) vs) hCoreE.root x →
        x.val ∉ C' := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC'
      | tail _ hedge ih =>
        intro hzC'
        have hyN := hstep_to_N _ _ ih hzC' hedge.2.2
        rw [hsEq, Finset.mem_singleton] at hyN
        exact hedge.1 (Subtype.ext hyN)
    exact hnotC' ⟨w, hwI⟩ hav.2.2 (Finset.mem_union_left _ hwC)

theorem excisedCoreBlock_doublePocket_each_has_core_neighbor
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hNoDoubleLeaf : ∀ b : Fin B0, ∀ p, blockLeafParent (E.blocks b) = some p →
      p ∉ survivingDoublePocketSites D E)
    {w1 w2 : Fin D.m} (hw1P : w1 ∈ survivingPureShell D E) (hw2P : w2 ∈ survivingPureShell D E)
    (hne : w1 ≠ w2) (hadj12 : VoronoiAdjacent D.center w1 w2)
    (hn1 : neighbors D.center w1 ∩ survivingPureShell D E = {w2})
    (hn2 : neighbors D.center w2 ∩ survivingPureShell D E = {w1}) :
    (neighbors D.center w1 ∩ deepShellSites D).Nonempty := by
  have hw1DP : w1 ∈ survivingDoublePocketSites D E :=
    Finset.mem_biUnion.mpr ⟨{w1, w2}, Finset.mem_filter.mpr
      ⟨(pair_mem_voronoiEdges_iff D.center w1 w2).mpr hadj12, w1, w2, hw1P, hw2P, hne, rfl, hn1, hn2⟩,
      by simp⟩
  have hw1Surv : w1 ∈ E.survivingShell := (Finset.mem_inter.mp hw1P).2
  have hw2Surv : w2 ∈ E.survivingShell := (Finset.mem_inter.mp hw2P).2
  have hw1I : w1 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_sdiff.mp hw1Surv).1
  have hw2I : w2 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_sdiff.mp hw2Surv).1
  have hw1Block : ⟨w1, hw1I⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCoreE.root := by
    rw [← mem_originalBlock, hCoreE.block_eq]; exact Finset.mem_union_right _ hw1Surv
  obtain ⟨_, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hw1Block
  have hneRoot : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ hCoreE.root := fun hEq => by
    have hval : w2 = hCoreE.root.val := congrArg Subtype.val hEq
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp hw2Surv).1
      (hval ▸ hCoreE.root_deep)
  have hne12 : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ ⟨w1, hw1I⟩ := fun hEq =>
    hne (congrArg Subtype.val hEq).symm
  have hav := havoid ⟨w2, hw2I⟩ hneRoot hne12
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hnotW1 : ∀ x : InteriorVertex D.center,
      Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) ⟨w2, hw2I⟩)
        hCoreE.root x → x.val ≠ w1 := by
    intro x hx
    induction hx with
    | refl =>
      exact fun hEq => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_sdiff.mp hw1Surv).1 (hEq ▸ hCoreE.root_deep)
    | @tail y z _ hedge ih =>
      intro hzW1
      have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
      have hyAdj : VoronoiAdjacent D.center w1 y.val := hzW1 ▸ hedge.2.2.symm
      have hyNotLeaf : y.val ∉ E.excisedLeafSites := fun hyL => by
        obtain ⟨b, _, _, hUniq⟩ := excisedLeaf_unique_interior_neighbor E hCm4 hyL
        have hPar := hUniq w1 (by rw [interiorSites_eq D]; exact hw1I) hyAdj.symm
        exact hNoDoubleLeaf b w1 hPar hw1DP
      have hyNotDeep : y.val ∉ DeepSites D := fun hyD =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp hw1P).1).2 y.val hyD hyAdj
      have hyShell : y.val ∈ ShellSites D := by
        rw [← shell_union_deep_eq_interior D] at hyI
        exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
      have hySurv : y.val ∈ E.survivingShell := Finset.mem_sdiff.mpr ⟨hyShell, hyNotLeaf⟩
      rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hySurv
      rcases Finset.mem_union.mp hySurv with hyDS | hyP
      · have hm : y.val ∈ neighbors D.center w1 ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyDS⟩
        rw [hEmpty] at hm; exact Finset.notMem_empty _ hm
      · have hm : y.val ∈ neighbors D.center w1 ∩ survivingPureShell D E :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyP⟩
        rw [hn1, Finset.mem_singleton] at hm
        exact hedge.1 (Subtype.ext hm)
  exact hnotW1 ⟨w1, hw1I⟩ hav.2.2 rfl

/-- Every `w ∈ survivingSinglePocketSites D E` attaches to a unique core-ring
step `j: Fin CR.R`, with `neighbors w ∩ excisedInteriorSites E = {CR.core j, CR.core (j+1)}`
and `outerCoreApex CR j = w`. -/
theorem surviving_singlePocket_attaches_to_unique_core_step
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (hConn : DeepGraphConnected D) (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) (hCoreE : ExcisedCoreBlockCover D E)
    (CR : DeepCoreRing D) {w : Fin D.m} (hw : w ∈ survivingSinglePocketSites D E) :
    ∃ j : Fin CR.R,
      neighbors D.center w ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)} ∧
      neighbors D.center w ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j)} ∧
      CR.outerCoreApex j = w := by
  have hwPS : w ∈ survivingPureShell D E := (Finset.mem_filter.mp hw).1
  have hwP : w ∈ pureShellSites D := (Finset.mem_inter.mp hwPS).1
  have hnoP : ∀ t ∈ survivingPureShell D E, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hw).2
  let NSet := neighbors D.center w ∩ deepShellSites D
  have hge2 : 2 ≤ NSet.card := by
    have h := excisedCoreBlock_pureShell_component_two_core_neighbors E hCm4 hCoreE
      (Finset.singleton_nonempty w) (Finset.singleton_subset_iff.mpr hwPS)
      (fun x hx y hy hadj => by rw [Finset.mem_singleton.mp hx] at hadj; exact (hnoP y hy hadj).elim)
    simpa [NSet] using h
  have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → CoreConsecutive CR x y := by
    intro x hx y hy hxy
    have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
    have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hy).1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp) hnd
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have hle2 : NSet.card ≤ 2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ NSet := by rw [hEqXY]; simp
  have hyE : y ∈ NSet := by rw [hEqXY]; simp
  obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
  have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
  have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hyE).1
  have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
  have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j [x, w, y] le_rfl hnd
    (by simpa using hj)
    (fun i hi h0 hl => by
      have hi1 : i = 1 := by simp at hi hl; omega
      subst hi1; exact hwP)
    (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have hapEq : CR.outerCoreApex j = w := by
    have hm := hpa.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
    · exact h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
  have hIntEq : neighbors D.center w ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j)} := by
    rw [← hEqXY.trans hj]
    ext z
    simp only [NSet, Finset.mem_inter, mem_neighbors, excisedInteriorSites, Finset.mem_union]
    constructor
    · rintro ⟨hadj, hzD | hzS⟩
      · exact ((Finset.mem_filter.mp hwP).2 z hzD hadj).elim
      · rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hzS
        exact ⟨hadj, (Finset.mem_union.mp hzS).resolve_right (fun hzPS => hnoP z hzPS hadj)⟩
    · rintro ⟨hadj, hzDS⟩
      exact ⟨hadj, Or.inr (deepShellSites_subset_survivingShell E hCm4 hzDS)⟩
  exact ⟨j, hEqXY.trans hj, hIntEq, hapEq⟩

/-- Every surviving double-pocket edge `{w1, w2} ∈ survivingDoublePocketEdges D E`
attaches to a unique core-ring step `j: Fin CR.R`, contains `b:= CR.outerCoreApex j`,
and its partner `a ∈ survivingPureShell D E` is adjacent to exactly ONE endpoint of
`(CR.core j, CR.core (j+1))` (`left2L` at `CR.core j` or `right2R` at `CR.core (j+1)`),
forming a second `SSS` face and exact excised-interior neighborhoods. -/
theorem surviving_doublePocket_attaches_to_unique_core_step
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (hConn : DeepGraphConnected D) (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) (hCoreE : ExcisedCoreBlockCover D E)
    (hNoDoubleLeaf : ∀ b : Fin B0, ∀ p, blockLeafParent (E.blocks b) = some p →
      p ∉ survivingDoublePocketSites D E)
    (CR : DeepCoreRing D) {e : Finset (Fin D.m)} (he : e ∈ survivingDoublePocketEdges D E) :
    ∃ j : Fin CR.R, ∃ a ∈ survivingPureShell D E,
      let b := CR.outerCoreApex j
      e = {a, b} ∧ a ≠ b ∧ VoronoiAdjacent D.center a b ∧
      b ∈ survivingPureShell D E ∧
      neighbors D.center b ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j), a} ∧
      ((neighbors D.center a ∩ deepShellSites D = {CR.core j} ∧
        neighbors D.center a ∩ excisedInteriorSites E = {CR.core j, b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core j, b, a}) ∨
       (neighbors D.center a ∩ deepShellSites D = {CR.core (finRotate CR.R j)} ∧
        neighbors D.center a ∩ excisedInteriorSites E = {CR.core (finRotate CR.R j), b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core (finRotate CR.R j), b, a})) := by
  obtain ⟨heEdge, w1, w2, hw1PS, hw2PS, hw12, rfl, hn1, hn2⟩ := Finset.mem_filter.mp he
  have hw1P : w1 ∈ pureShellSites D := (Finset.mem_inter.mp hw1PS).1
  have hw2P : w2 ∈ pureShellSites D := (Finset.mem_inter.mp hw2PS).1
  have hadj12 : VoronoiAdjacent D.center w1 w2 := (pair_mem_voronoiEdges_iff D.center w1 w2).mp heEdge
  let C : Finset (Fin D.m) := {w1, w2}
  let E1 := neighbors D.center w1 ∩ deepShellSites D
  let E2 := neighbors D.center w2 ∩ deepShellSites D
  let NSet := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  have hE_eq : NSet = E1 ∪ E2 := by ext x; simp [NSet, E1, E2, C]; tauto
  have hClosed : ∀ z ∈ C, ∀ y ∈ survivingPureShell D E, VoronoiAdjacent D.center z y → y ∈ C := by
    intro z hz y hy hadj
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with h1 | h2
    · have hm : y ∈ neighbors D.center w1 ∩ survivingPureShell D E :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h1 ▸ hadj), hy⟩
      rw [hn1, Finset.mem_singleton] at hm; exact Or.inr hm
    · have hm : y ∈ neighbors D.center w2 ∩ survivingPureShell D E :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h2 ▸ hadj), hy⟩
      rw [hn2, Finset.mem_singleton] at hm; exact Or.inl hm
  have hge2 : 2 ≤ NSet.card :=
    excisedCoreBlock_pureShell_component_two_core_neighbors E hCm4 hCoreE ⟨w1, by simp [C]⟩
      (by intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      hClosed
  have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → CoreConsecutive CR x y := by
    intro x hx y hy hxy
    rw [hE_eq] at hx hy
    have h3path (w : Fin D.m) (hwP : w ∈ pureShellSites D)
        (hxw : VoronoiAdjacent D.center x w) (hwy : VoronoiAdjacent D.center w y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : CoreConsecutive CR x y := by
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hwP)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    have h4path (u v : Fin D.m) (huP : u ∈ pureShellSites D) (hvP : v ∈ pureShellSites D)
        (huv : VoronoiAdjacent D.center u v)
        (hxu : VoronoiAdjacent D.center x u) (hvy : VoronoiAdjacent D.center v y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : CoreConsecutive CR x y := by
      have hxv : x ≠ v := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hxD (h ▸ hvP)
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hyD (h ▸ huP)
      have hnd : ([x, u, v, y] : List (Fin D.m)).Nodup := by simp [hxy, hxu.1, hxv, huv.1, huy, hvy.1]
      exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, u, v, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption)
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact h3path w1 hw1P (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
    · exact h4path w1 w2 hw1P hw2P hadj12 (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy2).2
    · exact h4path w2 w1 hw2P hw1P hadj12.symm (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1) (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy1).2
    · exact h3path w2 hw2P (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1) (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2
  have hle2 : NSet.card ≤ 2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ NSet := by rw [hEqXY]; simp
  have hyE : y ∈ NSet := by rw [hEqXY]; simp
  obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
  have hpath_xy : ∃ (p : List (Fin D.m)) (hplen : 3 ≤ p.length), p.Nodup ∧
      p[0]'(by omega) = x ∧ p[p.length - 1]'(by omega) = y ∧
      (∀ z ∈ p, z = x ∨ z = y ∨ z = w1 ∨ z = w2) ∧
      (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) ∧
      (∀ i (hi : i + 1 < p.length), VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) := by
    rw [hE_eq] at hxE hyE
    rcases Finset.mem_union.mp hxE with hx1 | hx2 <;> rcases Finset.mem_union.mp hyE with hy1 | hy2
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
      refine ⟨[x, w1, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hw1P,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
      have hx2' : x ≠ w2 := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hx1).2 (h ▸ hw2P)
      have h1y : w1 ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hy2).2 (h ▸ hw1P)
      refine ⟨[x, w1, w2, y], by simp, by simp [hxy, hxw.1, hx2', hadj12.1, h1y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
      have hx1' : x ≠ w1 := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hx2).2 (h ▸ hw1P)
      have h2y : w2 ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hy1).2 (h ▸ hw2P)
      refine ⟨[x, w2, w1, y], by simp, by simp [hxy, hxw.1, hx1', hadj12.1.symm, h2y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
                       · exact hxw
                       · exact hadj12.symm
                       · exact hwy⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
      refine ⟨[x, w2, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hw2P,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
  obtain ⟨p, hplen, hpnd, hp0, hpEnd, hpVerts, hpInt, hpAdj⟩ := hpath_xy
  have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j p hplen hpnd
    (by rw [hp0, hpEnd]; exact hj) hpInt hpAdj
  set b := CR.outerCoreApex j
  have hbIn : b ∈ ({w1, w2} : Finset (Fin D.m)) := by
    rcases hpVerts _ hpa.1 with h | h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
    · simp [b, h]
    · simp [b, h]
  have hE1_ne := excisedCoreBlock_doublePocket_each_has_core_neighbor E hCm4 hCoreE hNoDoubleLeaf
    hw1PS hw2PS hw12 hadj12 hn1 hn2
  have hE2_ne := excisedCoreBlock_doublePocket_each_has_core_neighbor E hCm4 hCoreE hNoDoubleLeaf
    hw2PS hw1PS hw12.symm hadj12.symm hn2 hn1
  have hE_uv : NSet = {CR.core j, CR.core (finRotate CR.R j)} := hEqXY.trans hj
  have hsubUV (z : Fin D.m) (hz : z = w1 ∨ z = w2) :
      neighbors D.center z ∩ deepShellSites D ⊆ {CR.core j, CR.core (finRotate CR.R j)} := by
    rw [← hE_uv, hE_eq]
    rcases hz with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hpair_a : ∃ a ∈ survivingPureShell D E, ({w1, w2} : Finset (Fin D.m)) = {a, b} ∧
      a ≠ b ∧ VoronoiAdjacent D.center a b ∧ b ∈ survivingPureShell D E ∧
      neighbors D.center a ∩ survivingPureShell D E = {b} ∧
      neighbors D.center b ∩ survivingPureShell D E = {a} ∧
      (neighbors D.center a ∩ deepShellSites D).Nonempty ∧
      neighbors D.center a ∩ deepShellSites D ⊆ {CR.core j, CR.core (finRotate CR.R j)} ∧
      neighbors D.center b ∩ deepShellSites D ⊆ {CR.core j, CR.core (finRotate CR.R j)} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbIn
    rcases hbIn with hb1 | hb2
    · exact ⟨w2, hw2PS, by rw [hb1, Finset.pair_comm], hw12.symm.trans_eq hb1.symm,
        hb1 ▸ hadj12.symm, hb1 ▸ hw1PS, hb1 ▸ hn2, hb1 ▸ hn1, hE2_ne,
        hsubUV w2 (Or.inr rfl), hb1 ▸ hsubUV w1 (Or.inl rfl)⟩
    · exact ⟨w1, hw1PS, by rw [hb2], hw12.trans_eq hb2.symm,
        hb2 ▸ hadj12, hb2 ▸ hw2PS, hb2 ▸ hn1, hb2 ▸ hn2, hE1_ne,
        hsubUV w1 (Or.inl rfl), hb2 ▸ hsubUV w2 (Or.inr rfl)⟩
  obtain ⟨a, haPS, hEqPair, hab, hadjAB, hbPS, hnaP, hnbP, hEaNe, hEaSub, hEbSub⟩ := hpair_a
  have haP : a ∈ pureShellSites D := (Finset.mem_inter.mp haPS).1
  have hbP : b ∈ pureShellSites D := (Finset.mem_inter.mp hbPS).1
  let uL := CR.core j
  let uR := CR.core (finRotate CR.R j)
  have h4 := CR.hR4
  have huv : uL ≠ uR := CR.core_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  have hnotBoth : ¬ (uL ∈ neighbors D.center a ∩ deepShellSites D ∧
      uR ∈ neighbors D.center a ∩ deepShellSites D) := by
    rintro ⟨huL, huR⟩
    obtain ⟨f3, hf3Val⟩ := three_cycle_is_face D (CR.core_adj_next j)
      (mem_neighbors.mp (Finset.mem_inter.mp huR).1).symm
      (mem_neighbors.mp (Finset.mem_inter.mp huL).1)
    have hne3Opp : f3 ≠ CR.outerCoreFace j := fun hEq => by
      have hm : a ∈ ({b, uR, uL} : Finset (Fin D.m)) := by
        rw [← hsp.2.2.2, ← hEq, hf3Val]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact hab h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huR).1).1 h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huL).1).1 h
    have hne3Dss : f3 ≠ CR.dssFace j := fun hEq => by
      have hm : a ∈ ({CR.deepRight j, uL, uR} : Finset (Fin D.m)) := by
        rw [← CR.dssFace_verts j, ← hEq, hf3Val]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp haP).1 (h ▸ CR.deepRight_mem j)
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huL).1).1 h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huR).1).1 h
    have hneDssOpp : CR.dssFace j ≠ CR.outerCoreFace j := hfsp.1.symm
    have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) huv
    have hmemP (f : D.Face) (h1 : uL ∈ f.val) (h2 : uR ∈ f.val) :
        f ∈ pairFaces D.center Finset.univ uL uR :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, h1, h2⟩
    have hsub3 : ({CR.dssFace j, CR.outerCoreFace j, f3} : Finset D.Face) ⊆
        pairFaces D.center Finset.univ uL uR := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hmemP _ (by rw [CR.dssFace_verts j]; simp [uL]) (by rw [CR.dssFace_verts j]; simp [uR])
      · exact hmemP _ hfsp.2.1 hfsp.2.2.1
      · exact hmemP _ (by rw [hf3Val]; simp [uL]) (by rw [hf3Val]; simp [uR])
    have hc3 : ({CR.dssFace j, CR.outerCoreFace j, f3} : Finset D.Face).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3Opp.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneDssOpp, hne3Dss.symm⟩
    have := (Finset.card_le_card hsub3).trans hle2
    omega
  have hEbInt : neighbors D.center b ∩ excisedInteriorSites E = {uL, uR, a} := by
    ext z
    simp only [Finset.mem_inter, mem_neighbors, excisedInteriorSites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, hzD | hzS⟩
      · exact ((Finset.mem_filter.mp hbP).2 z hzD hadj).elim
      · rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hzS
        rcases Finset.mem_union.mp hzS with hzDS | hzPS
        · have hm := hEbSub (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzDS⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hm : z ∈ neighbors D.center b ∩ survivingPureShell D E :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzPS⟩
          rw [hnbP, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨adjacent_of_face D (CR.outerCoreFace j) hsp.2.1 hsp.1 hfsp.2.1,
          Or.inr (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))⟩
      · exact ⟨adjacent_of_face D (CR.outerCoreFace j) hsp.2.2.1 hsp.1 hfsp.2.2.1,
          Or.inr (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))⟩
      · exact ⟨hadjAB.symm, Or.inr (Finset.mem_inter.mp haPS).2⟩
  obtain ⟨z0, hz0⟩ := hEaNe
  have hz0UV := hEaSub hz0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz0UV
  refine ⟨j, a, haPS, hEqPair, hab, hadjAB, hbPS, hEbInt, ?_⟩
  rcases hz0UV with hz0Eq | hz0Eq
  · rw [hz0Eq] at hz0
    left
    have heqL : neighbors D.center a ∩ deepShellSites D = {uL} := by
      ext t; simp only [Finset.mem_singleton]
      constructor
      · intro ht
        have htUV := hEaSub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
        exact htUV.resolve_right fun htR => hnotBoth ⟨hz0, by dsimp only [uR]; rwa [← htR]⟩
      · rintro rfl; exact hz0
    have heqInt : neighbors D.center a ∩ excisedInteriorSites E = {uL, b} := by
      ext z; simp only [Finset.mem_inter, mem_neighbors, excisedInteriorSites, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hzD | hzS⟩
        · exact ((Finset.mem_filter.mp haP).2 z hzD hadj).elim
        · rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hzS
          rcases Finset.mem_union.mp hzS with hzDS | hzPS
          · left; exact Finset.mem_singleton.mp (heqL ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzDS⟩)
          · right; exact Finset.mem_singleton.mp (hnaP ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzPS⟩)
      · rintro (rfl | rfl)
        · exact ⟨mem_neighbors.mp (Finset.mem_inter.mp hz0).1,
            Or.inr (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))⟩
        · exact ⟨hadjAB, Or.inr (Finset.mem_inter.mp hbPS).2⟩
    have hadjLb : VoronoiAdjacent D.center uL b :=
      adjacent_of_face D (CR.outerCoreFace j) hsp.2.1.symm hfsp.2.1 hsp.1
    obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjLb hadjAB.symm
      (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
    exact ⟨heqL, heqInt, f2, hf2⟩
  · rw [hz0Eq] at hz0
    right
    have heqR : neighbors D.center a ∩ deepShellSites D = {uR} := by
      ext t; simp only [Finset.mem_singleton]
      constructor
      · intro ht
        have htUV := hEaSub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
        exact htUV.resolve_left fun htL => hnotBoth ⟨by dsimp only [uL]; rwa [← htL], hz0⟩
      · rintro rfl; exact hz0
    have heqInt : neighbors D.center a ∩ excisedInteriorSites E = {uR, b} := by
      ext z; simp only [Finset.mem_inter, mem_neighbors, excisedInteriorSites, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hzD | hzS⟩
        · exact ((Finset.mem_filter.mp haP).2 z hzD hadj).elim
        · rw [(survivingShell_eq_deepShell_union_survivingPureShell E hCm4).1] at hzS
          rcases Finset.mem_union.mp hzS with hzDS | hzPS
          · left; exact Finset.mem_singleton.mp (heqR ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzDS⟩)
          · right; exact Finset.mem_singleton.mp (hnaP ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hzPS⟩)
      · rintro (rfl | rfl)
        · exact ⟨mem_neighbors.mp (Finset.mem_inter.mp hz0).1,
            Or.inr (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))⟩
        · exact ⟨hadjAB, Or.inr (Finset.mem_inter.mp hbPS).2⟩
    have hadjRb : VoronoiAdjacent D.center uR b :=
      adjacent_of_face D (CR.outerCoreFace j) hsp.2.2.1.symm hfsp.2.2.1 hsp.1
    obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjRb hadjAB.symm
      (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
    exact ⟨heqR, heqInt, f2, hf2⟩

theorem excised_mem_rim_of_patchCentral {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) {x y : Fin D.m}
    (hf : ∃ f ∈ patchCentralFaces E, (x, y) ∈ directedEdges (positiveTriangle f))
    (hnoRev : ∀ g ∈ patchCentralFaces E, (y, x) ∉ directedEdges (positiveTriangle g)) :
    (x, y) ∈ rim D.center (excisedInteriorSites E) := by
  unfold rim DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
  rw [Finset.mem_filter]
  constructor
  · rw [Finset.mem_biUnion]; obtain ⟨f, hfC, hfe⟩ := hf; exact ⟨f, hfC, hfe⟩
  · rw [Finset.mem_biUnion]; rintro ⟨g, hgC, hge⟩; exact hnoRev g hgC hge

theorem patch_next_of_rim {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    {idx : Fin P.size} {y : Fin D.m}
    (hrim : (P.vertex idx, y) ∈ rim D.center (excisedInteriorSites E)) :
    P.vertex (finRotate P.size idx) = y := by
  rw [P.rim_complete] at hrim
  obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hrim
  have h1 : P.vertex u = P.vertex idx := congrArg Prod.fst huEq
  have h2 : P.vertex (finRotate P.size u) = y := congrArg Prod.snd huEq
  rw [← P.vertex.injective h1]; exact h2

/-- No adjacent `(xb = 0, g = 0, isLp = false)` direct-SSO pair guard when
`cert.no00 = true`. Automatically discharged when `cert.no00 = false`, when
`zeroFanCount D ≤ 1`, or when `checkNo00Immune` passes on `D`. -/
def K4No00Guard (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert) : Prop :=
  cert.no00 = true →
    ∀ u v : Fin D.m, u ∈ zeroFanSites D → v ∈ zeroFanSites D → u ≠ v →
      VoronoiAdjacent D.center u v → deepDegree D u = 1 → deepDegree D v = 1 → False

theorem K4No00Guard.of_false {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    (h : cert.no00 = false) : K4No00Guard D cert :=
  fun ht => by rw [h] at ht; cases ht

theorem K4No00Guard.of_zeroFanCount_le_one {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (h : zeroFanCount D ≤ 1) : K4No00Guard D cert := by
  intro _ u v hu hv huv _ _ _
  have hsub : ({u, v} : Finset (Fin D.m)) ⊆ zeroFanSites D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair huv] at hle
  change (zeroFanSites D).card ≤ 1 at h
  omega

theorem K4No00Guard.of_checkNo00Immune {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert}
    (h : checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card)
      (maxFanDegree D) = true) : K4No00Guard D cert :=
  K4No00Guard.of_zeroFanCount_le_one (k4_no00_immunity_of_cover D h)

/-! ### Section 3B: Per-Step Corridor Extraction & `k4CorridorDecomp_of_excised` -/

/-- Inclusion of all deep faces inside `patchCentralFaces E`. -/
theorem deepFaces_subset_patchCentralFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) :
    deepFaces D ⊆ patchCentralFaces E := by
  intro f hf
  obtain ⟨v, hvf, hvD⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun u huf => ?_⟩
  by_cases huv : u = v
  · exact Finset.mem_union_left _ (huv ▸ hvD)
  · have hadj : VoronoiAdjacent D.center v u := adjacent_of_face D f (Ne.symm huv) hvf huf
    have huI : u ∈ D.interiorSites := deep_neighbor_mem_interior D hvD hadj
    rw [excisedInteriorSites_eq_sdiff]
    refine Finset.mem_sdiff.mpr ⟨huI, fun huL => ?_⟩
    exact (Finset.mem_filter.mp (excisedComplex_leaf_mem_pureShell E hCm4 huL)).2 v hvD hadj.symm

theorem deepFaces_eq_ddd_dds_dss {D : RadialStrictVoronoiCover 30 radius} :
    deepFaces D = dddFaces D ∪ ddsFaces D ∪ dssFaces D := by
  ext f
  simp only [deepFaces, dddFaces, ddsFaces, dssFaces, actualDelaunayFaces,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by rw [f.card])
  constructor
  · intro hnd
    have hpos : 0 < (f.val ∩ DeepSites D).card := by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
    omega
  · intro h
    have hpos : 0 < (f.val ∩ DeepSites D).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact Finset.not_disjoint_iff.mpr ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩

/-- Every surviving shell-only face `f ∈ patchCentralFaces E` (`Disjoint f.val (DeepSites D)`)
is either `CR.outerCoreFace j` (with `CR.outerCoreApex j ∈ survivingPureShell D E`) or
the second `SSS` face of a surviving double pocket `{a, b}` at some step `j: Fin CR.R`. -/
theorem patchCentral_nonDeep_face_classify {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (hConn : DeepGraphConnected D) (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i) (hCoreE : ExcisedCoreBlockCover D E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNoDoubleLeaf : ∀ b : Fin B0, ∀ p, blockLeafParent (E.blocks b) = some p →
      p ∉ survivingDoublePocketSites D E)
    (CR : DeepCoreRing D) {f : D.Face} (hfC : f ∈ patchCentralFaces E)
    (hfND : Disjoint f.val (DeepSites D)) :
    (∃ j : Fin CR.R, CR.outerCoreApex j ∈ survivingPureShell D E ∧ f = CR.outerCoreFace j) ∨
    (∃ j : Fin CR.R, ∃ a ∈ survivingPureShell D E,
      let b := CR.outerCoreApex j
      {a, b} ∈ survivingDoublePocketEdges D E ∧ b ∈ survivingPureShell D E ∧
      ((neighbors D.center a ∩ deepShellSites D = {CR.core j} ∧ f.val = {CR.core j, b, a}) ∨
       (neighbors D.center a ∩ deepShellSites D = {CR.core (finRotate CR.R j)} ∧
        f.val = {CR.core (finRotate CR.R j), b, a}))) := by
  have hfSurv : f.val ⊆ E.survivingShell := fun v hv =>
    (Finset.mem_union.mp ((Finset.mem_filter.mp hfC).2 hv)).resolve_left
      (fun hvD => Finset.disjoint_left.mp hfND hv hvD)
  have hpartS := survivingShell_eq_deepShell_union_survivingPureShell E hCm4
  have hcardSum : (f.val ∩ deepShellSites D).card + (f.val ∩ survivingPureShell D E).card = 3 := by
    have hd : Disjoint (f.val ∩ deepShellSites D) (f.val ∩ survivingPureShell D E) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hpartS.2)
    have hu : (f.val ∩ deepShellSites D) ∪ (f.val ∩ survivingPureShell D E) = f.val := by
      rw [← Finset.inter_union_distrib_left, ← hpartS.1, Finset.inter_eq_left.mpr hfSurv]
    rw [← Finset.card_union_of_disjoint hd, hu, f.card]
  have hleDS : (f.val ∩ deepShellSites D).card ≤ 2 :=
    core_consecutive_clique_card_le_two CR Finset.inter_subset_right fun x hx y hy hxy => by
      have hadj : VoronoiAdjacent D.center x y :=
        adjacent_of_face D f hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      have h := no_pureShell_path_between_nonconsecutive_core hConn CR [x, y] (by simp)
        (List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton _⟩)
        (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
        (fun i hi h0 hl => by simp at hi hl; omega)
        (fun i hi => by simp at hi; subst hi; exact hadj)
      simpa using h
  have hlePS : (f.val ∩ survivingPureShell D E).card ≤ 2 := by
    by_contra hgt
    have h3 : (f.val ∩ survivingPureShell D E).card = 3 := by omega
    have hsubP : f.val ⊆ survivingPureShell D E := by
      have hEq : f.val ∩ survivingPureShell D E = f.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card, h3])
      rw [← hEq]; exact Finset.inter_subset_right
    obtain ⟨u, v, w, huv, huw, hvw, hEq⟩ := Finset.card_eq_three.mp f.card
    have huP : u ∈ survivingPureShell D E := hsubP (by rw [hEq]; simp)
    have hvP : v ∈ survivingPureShell D E := hsubP (by rw [hEq]; simp)
    have hwP : w ∈ survivingPureShell D E := hsubP (by rw [hEq]; simp)
    have hsub2 : ({v, w} : Finset (Fin D.m)) ⊆ neighbors D.center u ∩ survivingPureShell D E := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D f huv (by rw [hEq]; simp) (by rw [hEq]; simp)), hvP⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D f huw (by rw [hEq]; simp) (by rw [hEq]; simp)), hwP⟩
    have hle := (Finset.card_le_card hsub2).trans (hNoP3 u huP)
    rw [Finset.card_pair hvw] at hle; omega
  rcases (show (f.val ∩ deepShellSites D).card = 2 ∨ (f.val ∩ deepShellSites D).card = 1 by omega)
    with h2 | h1
  · left
    obtain ⟨x, y, hxy, hEqDS⟩ := Finset.card_eq_two.mp h2
    have hxM : x ∈ f.val ∩ deepShellSites D := by rw [hEqDS]; simp
    have hyM : y ∈ f.val ∩ deepShellSites D := by rw [hEqDS]; simp
    have hadj : VoronoiAdjacent D.center x y :=
      adjacent_of_face D f hxy (Finset.mem_inter.mp hxM).1 (Finset.mem_inter.mp hyM).1
    have hcon : CoreConsecutive CR x y := by
      have h := no_pureShell_path_between_nonconsecutive_core hConn CR [x, y] (by simp)
        (List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton _⟩)
        (Finset.mem_inter.mp hxM).2 (Finset.mem_inter.mp hyM).2
        (fun i hi h0 hl => by simp at hi hl; omega)
        (fun i hi => by simp at hi; subst hi; exact hadj)
      simpa using h
    obtain ⟨j, hj⟩ := hcon
    have hcjIn : CR.core j ∈ f.val := by
      have hm : CR.core j ∈ ({x, y} : Finset _) := by rw [hj]; simp
      rw [← hEqDS] at hm; exact (Finset.mem_inter.mp hm).1
    have hcnIn : CR.core (finRotate CR.R j) ∈ f.val := by
      have hm : CR.core (finRotate CR.R j) ∈ ({x, y} : Finset _) := by rw [hj]; simp
      rw [← hEqDS] at hm; exact (Finset.mem_inter.mp hm).1
    have hneDss : f ≠ CR.dssFace j := fun hEq =>
      Finset.disjoint_left.mp hfND (hEq ▸ (by rw [CR.dssFace_verts j]; simp)) (CR.deepRight_mem j)
    have hfEq : f = CR.outerCoreFace j := by
      by_contra hneOut
      have h4 := CR.hR4
      have huv : CR.core j ≠ CR.core (finRotate CR.R j) :=
        CR.core_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
      have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) huv
      have hmemP (g : D.Face) (ha : CR.core j ∈ g.val) (hb : CR.core (finRotate CR.R j) ∈ g.val) :
          g ∈ pairFaces D.center Finset.univ (CR.core j) (CR.core (finRotate CR.R j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, Finset.subset_univ _⟩, ha, hb⟩
      have hsub3 : ({CR.dssFace j, CR.outerCoreFace j, f} : Finset D.Face) ⊆
          pairFaces D.center Finset.univ (CR.core j) (CR.core (finRotate CR.R j)) := by
        intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · exact hmemP _ (by rw [CR.dssFace_verts j]; simp) (by rw [CR.dssFace_verts j]; simp)
        · exact hmemP _ (CR.outerCoreFace_spec j).2.1 (CR.outerCoreFace_spec j).2.2.1
        · exact hmemP _ hcjIn hcnIn
      have hc3 : ({CR.dssFace j, CR.outerCoreFace j, f} : Finset D.Face).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hneOut)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(CR.outerCoreFace_spec j).1.symm, Ne.symm hneDss⟩
      have := (Finset.card_le_card hsub3).trans hle2
      omega
    have hapPS : CR.outerCoreApex j ∈ survivingPureShell D E := by
      have hapSurv : CR.outerCoreApex j ∈ E.survivingShell := hfSurv (hfEq ▸ (CR.outerCoreApex_spec j).1)
      rw [hpartS.1] at hapSurv
      exact (Finset.mem_union.mp hapSurv).resolve_left (outerCoreApex_not_deepShell hConn CR j)
    exact ⟨j, hapPS, hfEq⟩
  · right
    have hPS2 : (f.val ∩ survivingPureShell D E).card = 2 := by omega
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨w1, w2, hw12, hEqPS⟩ := Finset.card_eq_two.mp hPS2
    have huM : u ∈ f.val ∩ deepShellSites D := by rw [huEq]; simp
    have hw1M : w1 ∈ f.val ∩ survivingPureShell D E := by rw [hEqPS]; simp
    have hw2M : w2 ∈ f.val ∩ survivingPureShell D E := by rw [hEqPS]; simp
    have hadj12 : VoronoiAdjacent D.center w1 w2 :=
      adjacent_of_face D f hw12 (Finset.mem_inter.mp hw1M).1 (Finset.mem_inter.mp hw2M).1
    have hw1PS := (Finset.mem_inter.mp hw1M).2
    have hw2PS := (Finset.mem_inter.mp hw2M).2
    have hn1 : neighbors D.center w1 ∩ survivingPureShell D E = {w2} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj12, hw2PS⟩))
        (by simpa using hNoP3 w1 hw1PS)).symm
    have hn2 : neighbors D.center w2 ∩ survivingPureShell D E = {w1} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj12.symm, hw1PS⟩))
        (by simpa using hNoP3 w2 hw2PS)).symm
    have heDP : ({w1, w2} : Finset (Fin D.m)) ∈ survivingDoublePocketEdges D E :=
      Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center w1 w2).mpr hadj12,
        w1, w2, hw1PS, hw2PS, hw12, rfl, hn1, hn2⟩
    obtain ⟨j, a, haPS, hPairEq, hab, _, hbPS, _, hOr⟩ :=
      surviving_doublePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE hNoDoubleLeaf CR heDP
    set b := CR.outerCoreApex j
    have haInF : a ∈ f.val := by
      have hm : a ∈ ({w1, w2} : Finset _) := by rw [hPairEq]; simp
      rw [← hEqPS] at hm; exact (Finset.mem_inter.mp hm).1
    have hbInF : b ∈ f.val := by
      have hm : b ∈ ({w1, w2} : Finset _) := by rw [hPairEq]; simp
      rw [← hEqPS] at hm; exact (Finset.mem_inter.mp hm).1
    have huNeA : u ≠ a := fun h => Finset.disjoint_left.mp hpartS.2 (Finset.mem_inter.mp huM).2 (h ▸ haPS)
    have huNeB : u ≠ b := fun h => Finset.disjoint_left.mp hpartS.2 (Finset.mem_inter.mp huM).2 (h ▸ hbPS)
    have hadjAU : VoronoiAdjacent D.center a u :=
      adjacent_of_face D f huNeA.symm haInF (Finset.mem_inter.mp huM).1
    have huInEa : u ∈ neighbors D.center a ∩ deepShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjAU, (Finset.mem_inter.mp huM).2⟩
    have hfVal : f.val = {u, b, a} :=
      face_vertices_of_three D.normalizedCover f huNeB huNeA hab.symm
        (Finset.mem_inter.mp huM).1 hbInF haInF
    refine ⟨j, a, haPS, hPairEq ▸ heDP, hbPS, ?_⟩
    rcases hOr with ⟨hEaL, _, _⟩ | ⟨hEaR, _, _⟩
    · have huEqL : u = CR.core j := Finset.mem_singleton.mp (hEaL ▸ huInEa)
      exact Or.inl ⟨hEaL, huEqL ▸ hfVal⟩
    · have huEqR : u = CR.core (finRotate CR.R j) := Finset.mem_singleton.mp (hEaR ▸ huInEa)
      exact Or.inr ⟨hEaR, huEqR ▸ hfVal⟩

/-- Complete per-core-step corridor data synchronized with `P: CentralPatchBoundary.Data`
and `fan:= excised_outer_fan_structure`. -/
structure ExcisedCoreStepData (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R) where
  idxCore : Fin P.size
  idxCore_eq : P.vertex idxCore = CR.core j
  step : K4CorridorStep D B0
  stepAdv : ℕ
  stepAdv_pos : 1 ≤ stepAdv
  stepAdv_eq : stepAdv = 1 + step.shellSites.length
  idxNext_eq : P.vertex ((finRotate P.size)^[stepAdv] idxCore) = CR.core (finRotate CR.R j)
  shellSites_perm :
    (CR.core j :: step.shellSites).Perm
      ((List.finRange stepAdv).map fun r => P.vertex ((finRotate P.size)^[r.val] idxCore))
  fanBnds_eq :
    (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxCore).fanBnds ++
      step.fanBnds =
    (List.finRange stepAdv).flatMap fun r =>
      (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P
        ((finRotate P.size)^[r.val] idxCore)).fanBnds
  fanPads_eq :
    (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxCore).fanPads ++
      step.fanPads =
    (List.finRange stepAdv).flatMap fun r =>
      (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P
        ((finRotate P.size)^[r.val] idxCore)).fanPads
  sssFaces : List D.Face
  sssFaces_nodup : sssFaces.Nodup
  ssoFaces : List D.Face
  ssoFaces_eq : ssoFaces =
    (List.finRange stepAdv).map fun r => P.outsideFace ((finRotate P.size)^[r.val] idxCore)
  stepFanFaces : List D.Face
  stepFanFaces_eq :
    (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxCore).fanFaces ++
      stepFanFaces =
    (List.finRange stepAdv).flatMap fun r =>
      (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P
        ((finRotate P.size)^[r.val] idxCore)).fanFaces
  nonDss_eq : step.nonDssFaces = sssFaces ++ ssoFaces ++ stepFanFaces
  isSingle_iff : step.isSinglePocket = true ↔ CR.outerCoreApex j ∈ survivingSinglePocketSites D E
  isDouble_iff : step.isDoublePocket = true ↔ CR.outerCoreApex j ∈ survivingDoublePocketSites D E
  single_shell_spec : ∀ tip tipSig fSss fL fR fF fB fP,
    step = .singlePocket tip tipSig fSss fL fR fF fB fP →
      tip = CR.outerCoreApex j ∧ tip ∈ survivingSinglePocketSites D E ∧
      fB.length = tipSig.fanBlocks ∧ fP.length = tipSig.leafCount ∧
      fF.length = tipSig.fanBlocks - tipSig.leafCount ∧
      ((∀ b : Fin B0, isLeafBlock (E.blocks b) = false) → tipSig.isLp = false) ∧
      sssFaces = [CR.outerCoreFace j]
  double_shell_spec : ∀ orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB,
    step = .doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB →
      sM = CR.outerCoreApex j ∧ {sT, sM} ∈ survivingDoublePocketEdges D E ∧
      fB.length = gT + gM ∧ fF.length = gT + gM ∧
      f1 = CR.outerCoreFace j ∧
      ((orient = .left2L ∧ neighbors D.center sT ∩ deepShellSites D = {CR.core j} ∧
        f2.val = {CR.core j, sM, sT}) ∨
       (orient = .right2R ∧ neighbors D.center sT ∩ deepShellSites D = {CR.core (finRotate CR.R j)} ∧
        f2.val = {CR.core (finRotate CR.R j), sM, sT})) ∧
      sssFaces = [f1, f2]
  direct_sss_empty : step.isDirectSSO = true → sssFaces = []
  fan_bounds_ok : ∀ s ∈ CR.core j :: step.shellSites,
    ∀ (idx : Fin P.size), P.vertex idx = s →
      let g := (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanBnds.length
      (s = CR.core j ∧ g = (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxCore).fanBnds.length) ∨
      (∃ tipSig fSss fL fR fF fB fP, step = .singlePocket s tipSig fSss fL fR fF fB fP ∧ g = tipSig.fanBlocks) ∨
      (∃ orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB,
        step = .doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB ∧
        ((s = sT ∧ g = gT) ∨ (s = sM ∧ g = gM)))

/-- Unique index of a surviving shell vertex in `P`. -/
def patchIdxOf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    {s : Fin D.m} (hs : s ∈ E.survivingShell) : Fin P.size :=
  (Finset.mem_image.mp (show s ∈ Finset.univ.image P.vertex by
    rw [P.vertex_image, excisedInteriorSites_inter_shell E]; exact hs)).choose

theorem patchVertex_patchIdxOf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    {E : K4ExcisedComplex D B0}
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    {s : Fin D.m} (hs : s ∈ E.survivingShell) :
    P.vertex (patchIdxOf P hs) = s := by
  unfold patchIdxOf
  exact (Finset.mem_image.mp (show s ∈ Finset.univ.image P.vertex by
    rw [P.vertex_image, excisedInteriorSites_inter_shell E]; exact hs)).choose_spec.2

/-- Construct `ExcisedCoreStepData` for a direct-`SSO` core step (`outerCoreApex ∈ BoundarySites`). -/
def excisedCoreStep_of_directSSO (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (hBnd : CR.outerCoreApex j ∈ BoundarySites D) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j := by
  let idxCore := patchIdxOf P (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hIdxEq : P.vertex idxCore = CR.core j := patchVertex_patchIdxOf P _
  have hdssM : CR.dssFace j ∈ dssFaces D :=
    Finset.mem_toList.mp (CR.dss_perm.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have hdssC : CR.dssFace j ∈ patchCentralFaces E :=
    deepFaces_subset_patchCentralFaces E hCm4
      (by rw [deepFaces_eq_ddd_dds_dss]; exact Finset.mem_union_right _ hdssM)
  have hRim : (CR.core j, CR.core (finRotate CR.R j)) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨CR.dssFace j, hdssC, CR.dssFace_dir j⟩ ?_
    intro g hgC hRev
    have hgEq : g = CR.outerCoreFace j :=
      directed_edge_unique D.normalizedCover g (CR.outerCoreFace j) _ hRev (CR.outerCoreFace_spec j).2.2.2
    have hapIn : CR.outerCoreApex j ∈ excisedInteriorSites E :=
      (Finset.mem_filter.mp hgC).2 (hgEq ▸ (CR.outerCoreApex_spec j).1)
    exact (mem_interiorSites_iff D _).mp (excisedInteriorSites_subset_interior E hapIn) hBnd
  have hNext : P.vertex (finRotate P.size idxCore) = CR.core (finRotate CR.R j) :=
    patch_next_of_rim P (hIdxEq.symm ▸ hRim)
  have hNotP : CR.outerCoreApex j ∉ survivingPureShell D E := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) hBnd (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
  exact
    { idxCore := idxCore
      idxCore_eq := hIdxEq
      step := .directSSO (P.outsideFace idxCore)
      stepAdv := 1
      stepAdv_pos := le_rfl
      stepAdv_eq := rfl
      idxNext_eq := by simpa using hNext
      shellSites_perm := by simp [K4CorridorStep.shellSites, hIdxEq]
      fanBnds_eq := by
        rw [K4CorridorStep.fanBnds, List.append_nil, List.finRange_succ, List.finRange_zero]
        simp
      fanPads_eq := by
        rw [K4CorridorStep.fanPads, List.append_nil, List.finRange_succ, List.finRange_zero]
        simp
      sssFaces := []
      sssFaces_nodup := List.nodup_nil
      ssoFaces := [P.outsideFace idxCore]
      ssoFaces_eq := by rw [List.finRange_succ, List.finRange_zero]; simp
      stepFanFaces := []
      stepFanFaces_eq := by
        rw [List.append_nil, List.finRange_succ, List.finRange_zero]
        simp
      nonDss_eq := rfl
      isSingle_iff := by
        simp only [K4CorridorStep.isSinglePocket, Bool.false_eq_true, false_iff]
        intro h; exact hNotP (Finset.mem_filter.mp h).1
      isDouble_iff := by
        simp only [K4CorridorStep.isDoublePocket, Bool.false_eq_true, false_iff]
        intro h
        obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp h
        obtain ⟨_, u, w, huP, hwP, _, rfl, _, _⟩ := Finset.mem_filter.mp he
        simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hNotP (h1 ▸ huP)
        · exact hNotP (h2 ▸ hwP)
      single_shell_spec := by intro _ _ _ _ _ _ _ _ h; cases h
      double_shell_spec := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
      direct_sss_empty := fun _ => rfl
      fan_bounds_ok := fun s hs idx hidx => by
        simp only [K4CorridorStep.shellSites, List.mem_singleton] at hs
        subst hs
        have hEq : idx = idxCore := P.vertex.injective (hidx.trans hIdxEq.symm)
        exact Or.inl ⟨rfl, by rw [hEq]⟩ }

/-- Construct `ExcisedCoreStepData` for a surviving single-pocket core step. -/
def excisedCoreStep_of_singlePocket (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hLeafLe1 : ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some s).card ≤ 1)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j := by
  let tip := CR.outerCoreApex j
  have htipPS : tip ∈ survivingPureShell D E := (Finset.mem_filter.mp hSingle).1
  have htipSurv : tip ∈ E.survivingShell := (Finset.mem_inter.mp htipPS).2
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  have hAttach := surviving_singlePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE CR hSingle
  have hjEq : hAttach.choose = j :=
    outerCoreApex_distinct_on_pureShell hConn CR
      (by rw [hAttach.choose_spec.2.2]; exact (Finset.mem_inter.mp htipPS).1)
      hAttach.choose_spec.2.2
  have hTipInt : neighbors D.center tip ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j)} := by
    have h0 := hAttach.choose_spec.2.1
    rw [hjEq] at h0; exact h0
  let fSss := CR.outerCoreFace j
  have hfSssC : fSss ∈ patchCentralFaces E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hsp.2.2.2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_right _ htipSurv
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hfSssDir : directedEdges (positiveTriangle fSss) =
      {(CR.core (finRotate CR.R j), CR.core j), (CR.core j, tip), (tip, CR.core (finRotate CR.R j))} :=
    directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
      (by rw [hsp.2.2.2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hfsp.2.2.2
  have hNoOtherC (u v : Fin D.m) (hu : u ∈ ({CR.core j, CR.core (finRotate CR.R j)} : Finset _))
      (hv : v = tip) (g : D.Face) (hgC : g ∈ patchCentralFaces E)
      (h1 : u ∈ g.val) (h2 : v ∈ g.val) : g = fSss := by
    subst hv
    have huv : u ≠ tip := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hsp.2.1.symm
      · exact hsp.2.2.1.symm
    obtain ⟨w, hwg, hwu, hwt⟩ := face_exists_third_label g u tip
    have hwIn : w ∈ neighbors D.center tip ∩ excisedInteriorSites E :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwt.symm h2 hwg),
        (Finset.mem_filter.mp hgC).2 hwg⟩
    rw [hTipInt, Finset.mem_insert, Finset.mem_singleton] at hwIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply Subtype.ext
    rw [face_vertices_of_three D.normalizedCover g huv hwu.symm hwt.symm h1 h2 hwg, hsp.2.2.2]
    rcases hu with rfl | rfl <;> rcases hwIn with rfl | rfl
    · exact (hwu rfl).elim
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact (hwu rfl).elim
  have hRim1 : (CR.core j, tip) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨fSss, hfSssC, by rw [hfSssDir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, htIn, huIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    have hgEq := hNoOtherC (CR.core j) tip (by simp) rfl g hgC huIn htIn
    rw [hgEq, hfSssDir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hsp.2.2.1 h1
    · exact hsp.2.1 h1
    · exact (CR.core_adj_next j).1 h2
  have hRim2 : (tip, CR.core (finRotate CR.R j)) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨fSss, hfSssC, by rw [hfSssDir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, huIn, htIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    have hgEq := hNoOtherC (CR.core (finRotate CR.R j)) tip (by simp) rfl g hgC huIn htIn
    rw [hgEq, hfSssDir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hsp.2.1 h2
    · exact (CR.core_adj_next j).1 h1.symm
    · exact hsp.2.2.1 h1.symm
  let idxCore := patchIdxOf P (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hIdxEq : P.vertex idxCore = CR.core j := patchVertex_patchIdxOf P _
  let idxTip := finRotate P.size idxCore
  have hTipEq : P.vertex idxTip = tip := patch_next_of_rim P (hIdxEq.symm ▸ hRim1)
  have hNextEq : P.vertex (finRotate P.size idxTip) = CR.core (finRotate CR.R j) :=
    patch_next_of_rim P (hTipEq.symm ▸ hRim2)
  let fTip := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxTip
  let tipSig := shellSigOfFan E 0 fTip.fanBnds
  have hPadsIff : ∀ b, b ∈ fTip.fanPads ↔ b ∈ fTip.fanBnds ∧ isLeafBlock (E.blocks b) = true := by
    intro b; rw [fTip.mem_pads_iff, fTip.mem_bnds_iff]
    constructor
    · intro hPar
      refine ⟨Or.inr hPar, ?_⟩
      cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hPar ⊢
    · rintro ⟨⟨hNL, _⟩ | hPar, hL⟩
      · rw [hNL] at hL; cases hL
      · exact hPar
  have hPadsLe1 : fTip.fanPads.length ≤ 1 := by
    have hcard : fTip.fanPads.toFinset.card ≤ 1 := by
      have hsub : fTip.fanPads.toFinset ⊆
          Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some tip := by
        intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          hTipEq ▸ (fTip.mem_pads_iff b).mp (List.mem_toFinset.mp hb)⟩
      exact (Finset.card_le_card hsub).trans (hLeafLe1 tip htipSurv)
    rwa [List.toFinset_card_of_nodup fTip.pads_nodup] at hcard
  have hSigSpec := shellSigOfFan_spec E 0 fTip.fanBnds fTip.fanPads hPadsIff hPadsLe1
  have hNotDbl : tip ∉ survivingDoublePocketSites D E := by
    intro hD
    obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hD
    obtain ⟨heE, u, w, huP, hwP, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj := (pair_mem_voronoiEdges_iff D.center u w).mp heE
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact (Finset.mem_filter.mp hSingle).2 w hwP (by rw [show CR.outerCoreApex j = u from h1]; exact hadj)
    · exact (Finset.mem_filter.mp hSingle).2 u huP (by rw [show CR.outerCoreApex j = w from h2]; exact hadj.symm)
  exact
    { idxCore := idxCore
      idxCore_eq := hIdxEq
      step := .singlePocket tip tipSig fSss (P.outsideFace idxCore) (P.outsideFace idxTip)
        fTip.fanFaces fTip.fanBnds fTip.fanPads
      stepAdv := 2
      stepAdv_pos := by omega
      stepAdv_eq := rfl
      idxNext_eq := by simpa [idxTip] using hNextEq
      shellSites_perm := by
        have hEq : CR.core j :: [tip] =
            (List.finRange 2).map (fun r => P.vertex ((finRotate P.size)^[r.val] idxCore)) := by
          rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
          simp only [List.map_cons, List.map_nil, Fin.val_zero, Function.iterate_zero_apply,
            Fin.val_succ, hIdxEq]
          exact congrArg (CR.core j :: ·) (congrArg (· :: []) hTipEq.symm)
        exact hEq ▸ List.Perm.refl _
      fanBnds_eq := by
        rw [K4CorridorStep.fanBnds, List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [fTip, idxTip]
      fanPads_eq := by
        rw [K4CorridorStep.fanPads, List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [fTip, idxTip]
      sssFaces := [fSss]
      sssFaces_nodup := List.nodup_singleton _
      ssoFaces := [P.outsideFace idxCore, P.outsideFace idxTip]
      ssoFaces_eq := by
        rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [idxTip]
      stepFanFaces := fTip.fanFaces
      stepFanFaces_eq := by
        rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp [fTip, idxTip]
      nonDss_eq := rfl
      isSingle_iff := by simp [K4CorridorStep.isSinglePocket, hSingle]
      isDouble_iff := iff_of_false (by simp [K4CorridorStep.isDoublePocket]) hNotDbl
      single_shell_spec := by
        intro t' sig' fS' fL' fR' fF' fB' fP' hEq
        cases hEq
        refine ⟨rfl, hSingle, hSigSpec.1.symm, hSigSpec.2.1.symm, ?_, ?_, rfl⟩
        · rw [hSigSpec.1, hSigSpec.2.1, fTip.bnds_len_eq]; omega
        · intro hAllNL
          have hp0 : fTip.fanPads.length = 0 := by
            cases hp : fTip.fanPads with
            | nil => rfl
            | cons c _ =>
              have hc := (hPadsIff c).mp (hp ▸ List.mem_cons_self)
              rw [hAllNL c] at hc; cases hc.2
          exact (hSigSpec.2.2.2 hp0).1
      double_shell_spec := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
      direct_sss_empty := by simp [K4CorridorStep.isDirectSSO]
      fan_bounds_ok := fun s hs idx hidx => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · have hEq : idx = idxCore := P.vertex.injective (hidx.trans hIdxEq.symm)
          exact Or.inl ⟨rfl, by rw [hEq]⟩
        · rcases List.mem_singleton.mp hs' with rfl
          have hEq : idx = idxTip := P.vertex.injective (hidx.trans hTipEq.symm)
          exact Or.inr (Or.inl ⟨tipSig, fSss, P.outsideFace idxCore, P.outsideFace idxTip,
            fTip.fanFaces, fTip.fanBnds, fTip.fanPads, rfl, by rw [hEq]; exact hSigSpec.1.symm⟩) }

theorem directed_edge_mem_or_rev_of_face {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} (f : D.Face) {u v : Fin D.m}
    (huv : u ≠ v) (hu : u ∈ f.val) (hv : v ∈ f.val) :
    (u, v) ∈ directedEdges (positiveTriangle f) ∨
    (v, u) ∈ directedEdges (positiveTriangle f) := by
  let t := positiveTriangle f
  have hvs : ({t.a, t.b, t.c} : Finset (Fin D.m)) = f.val := by
    have h := positiveTriangle_vertices f
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using h
  have hu' : u ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := hvs ▸ hu
  have hv' : v ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := hvs ▸ hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
  change (u, v) ∈ directedEdges t ∨ (v, u) ∈ directedEdges t
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
  all_goals first | exact (huv rfl).elim | tauto

theorem finRange_three_map {α : Type} {n : ℕ} (f : Fin n → α) (x : Fin n) :
    (List.finRange 3).map (fun r => f ((finRotate n)^[r.val] x)) =
      [f x, f (finRotate n x), f (finRotate n (finRotate n x))] := by
  rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
    Function.iterate_zero_apply, Function.iterate_succ_apply']

theorem finRange_three_flatMap {α : Type} {n : ℕ} (f : Fin n → List α) (x : Fin n) :
    (List.finRange 3).flatMap (fun r => f ((finRotate n)^[r.val] x)) =
      f x ++ (f (finRotate n x) ++ f (finRotate n (finRotate n x))) := by
  rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply, Function.iterate_succ_apply']

theorem finset_triple_12 {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} :=
  Finset.insert_comm a b {c}

theorem finset_triple_23 {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} :=
  congrArg (insert a) (Finset.pair_comm b c)

theorem finset_triple_rotL {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} :=
  (Finset.insert_comm a b {c}).trans (congrArg (insert b) (Finset.pair_comm a c))

theorem finset_triple_rotR {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} :=
  (congrArg (insert a) (Finset.pair_comm b c)).trans (Finset.insert_comm a c {b})

/-- Left-oriented (`.left2L`) surviving double-pocket core step helper. -/
def excisedCoreStep_of_doublePocket_left2L (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (hDouble : CR.outerCoreApex j ∈ survivingDoublePocketSites D E)
    (a : Fin D.m) (haSurv : a ∈ E.survivingShell) (hbSurv : CR.outerCoreApex j ∈ E.survivingShell)
    (hab : a ≠ CR.outerCoreApex j) (haNeCj : a ≠ CR.core j) (haNeCn : a ≠ CR.core (finRotate CR.R j))
    (heDPab : ({a, CR.outerCoreApex j} : Finset (Fin D.m)) ∈ survivingDoublePocketEdges D E)
    (haInDP : a ∈ survivingDoublePocketSites D E)
    (hNotSingle : CR.outerCoreApex j ∉ survivingSinglePocketSites D E)
    (hbInt : neighbors D.center (CR.outerCoreApex j) ∩ excisedInteriorSites E =
      {CR.core j, CR.core (finRotate CR.R j), a})
    (hL : neighbors D.center a ∩ deepShellSites D = {CR.core j})
    (haInt : neighbors D.center a ∩ excisedInteriorSites E = {CR.core j, CR.outerCoreApex j})
    (f2 : D.Face) (hf2Val : f2.val = {CR.core j, CR.outerCoreApex j, a}) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j := by
  let b := CR.outerCoreApex j
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  let f1 := CR.outerCoreFace j
  have hf1C : f1 ∈ patchCentralFaces E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hsp.2.2.2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_right _ hbSurv
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hf1Dir : directedEdges (positiveTriangle f1) =
      {(CR.core (finRotate CR.R j), CR.core j), (CR.core j, b), (b, CR.core (finRotate CR.R j))} :=
    directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
      (hsp.2.2.2.trans (finset_triple_rotL _ _ _))
      hfsp.2.2.2
  have hf2C : f2 ∈ patchCentralFaces E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hf2Val] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
    · exact Finset.mem_union_right _ hbSurv
    · exact Finset.mem_union_right _ haSurv
  have hf1NeF2 : f1 ≠ f2 := by
    intro hEq
    have ha1 : a ∈ f1.val := hEq ▸ (by rw [hf2Val]; simp)
    rw [hsp.2.2.2] at ha1; simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with h | h | h
    · exact hab h
    · exact haNeCn h
    · exact haNeCj h
  have hf2DirBase : (b, CR.core j) ∈ directedEdges (positiveTriangle f2) := by
    rcases directed_edge_mem_or_rev_of_face f2 hsp.2.1.symm
        (by rw [hf2Val]; simp) (by rw [hf2Val]; simp) with hsame | hrev
    · exact (hf1NeF2 (directed_edge_unique D.normalizedCover f1 f2 (CR.core j, b)
        (by rw [hf1Dir]; simp) hsame)).elim
    · exact hrev
  have hf2Dir : directedEdges (positiveTriangle f2) =
      {(b, CR.core j), (CR.core j, a), (a, b)} :=
    directedEdges_of_val_and_edge hab haNeCj
      (hf2Val.trans (finset_triple_12 _ _ _))
      hf2DirBase
  have hOnlyF2 (u : Fin D.m) (hu : u ∈ ({CR.core j, b} : Finset _)) (g : D.Face)
      (hgC : g ∈ patchCentralFaces E) (h1 : u ∈ g.val) (h2 : a ∈ g.val) : g = f2 := by
    have hua : u ≠ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact haNeCj.symm
      · exact hab.symm
    obtain ⟨w, hwg, hwu, hwa⟩ := face_exists_third_label g u a
    have hwIn : w ∈ neighbors D.center a ∩ excisedInteriorSites E :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwa.symm h2 hwg),
        (Finset.mem_filter.mp hgC).2 hwg⟩
    rw [haInt, Finset.mem_insert, Finset.mem_singleton] at hwIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply Subtype.ext
    rw [face_vertices_of_three D.normalizedCover g hua hwu.symm hwa.symm h1 h2 hwg, hf2Val]
    rcases hu with rfl | rfl <;> rcases hwIn with rfl | rfl
    · exact (hwu rfl).elim
    · exact finset_triple_23 _ _ _
    · exact finset_triple_rotR _ _ _
    · exact (hwu rfl).elim
  have hRim1 : (CR.core j, a) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f2, hf2C, by rw [hf2Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, haIn, hcIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    rw [hOnlyF2 (CR.core j) (by simp) g hgC hcIn haIn, hf2Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1
    · exact haNeCj h1
    · exact hsp.2.1 h2.symm
  have hRim2 : (a, b) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f2, hf2C, by rw [hf2Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, hbIn, haIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    rw [hOnlyF2 b (by simp) g hgC hbIn haIn, hf2Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact haNeCj h2
    · exact hsp.2.1 h1
    · exact hab h1.symm
  have hRim3 : (b, CR.core (finRotate CR.R j)) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f1, hf1C, by rw [hf1Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, hcnIn, hbIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    obtain ⟨w, hwg, hwcn, hwb⟩ := face_exists_third_label g (CR.core (finRotate CR.R j)) b
    have hwIn : w ∈ neighbors D.center b ∩ excisedInteriorSites E :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwb.symm hbIn hwg),
        (Finset.mem_filter.mp hgC).2 hwg⟩
    rw [hbInt] at hwIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwIn
    have hgEq : g = f1 := by
      rcases hwIn with rfl | rfl | hwa'
      · apply Subtype.ext
        rw [face_vertices_of_three D.normalizedCover g hsp.2.2.1.symm hwcn.symm hwb.symm hcnIn hbIn hwg,
          hsp.2.2.2]
        exact finset_triple_12 _ _ _
      · exact (hwcn rfl).elim
      · exfalso
        rw [hwa'] at hwg hwcn
        have hcnInA : CR.core (finRotate CR.R j) ∈ neighbors D.center a ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwcn hwg hcnIn),
            CR.core_mem_deepShell _⟩
        rw [hL, Finset.mem_singleton] at hcnInA
        exact (CR.core_adj_next j).1 hcnInA.symm
    rw [hgEq, hf1Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hsp.2.1 h2
    · exact (CR.core_adj_next j).1 h1.symm
    · exact hsp.2.2.1 h1.symm
  let idxCore := patchIdxOf P (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hIdxEq : P.vertex idxCore = CR.core j := patchVertex_patchIdxOf P _
  let idxA := finRotate P.size idxCore
  let idxB := finRotate P.size idxA
  have hAEq : P.vertex idxA = a := patch_next_of_rim P (hIdxEq.symm ▸ hRim1)
  have hBEq : P.vertex idxB = b := patch_next_of_rim P (hAEq.symm ▸ hRim2)
  have hNextEq : P.vertex (finRotate P.size idxB) = CR.core (finRotate CR.R j) :=
    patch_next_of_rim P (hBEq.symm ▸ hRim3)
  let fanA := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxA
  let fanB := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxB
  have hNoPads : ∀ (idx : Fin P.size), P.vertex idx ∈ survivingDoublePocketSites D E →
      (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads = [] := by
    intro idx hDP
    cases hp : (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads with
    | nil => rfl
    | cons blk _ =>
      have hpar := ((excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).mem_pads_iff blk).mp
        (hp ▸ List.mem_cons_self)
      exact (hNoDoubleLeaf blk (P.vertex idx) hpar hDP).elim
  have hPadsA : fanA.fanPads = [] := hNoPads idxA (hAEq.symm ▸ haInDP)
  have hPadsB : fanB.fanPads = [] := hNoPads idxB (hBEq.symm ▸ hDouble)
  have hgT : 1 ≤ fanA.fanBnds.length := by
    have hdeg := fanA.deg_eq
    rw [hAEq, haInt, Finset.card_pair hsp.2.1.symm, hPadsA, List.length_nil] at hdeg
    have h4 : 4 ≤ siteDegree D a :=
      interior_degree_ge_four D (ShellSites_subset_interior D (Finset.mem_sdiff.mp haSurv).1)
    omega
  have hLenFA : fanA.fanFaces.length = fanA.fanBnds.length := by
    have := fanA.bnds_len_eq; rw [hPadsA, List.length_nil] at this; omega
  have hLenFB : fanB.fanFaces.length = fanB.fanBnds.length := by
    have := fanB.bnds_len_eq; rw [hPadsB, List.length_nil] at this; omega
  exact
    { idxCore := idxCore
      idxCore_eq := hIdxEq
      step := .doublePocket .left2L a b fanA.fanBnds.length fanB.fanBnds.length hgT
        f1 f2 (P.outsideFace idxCore) (P.outsideFace idxA) (P.outsideFace idxB)
        (fanA.fanFaces ++ fanB.fanFaces) (fanA.fanBnds ++ fanB.fanBnds)
      stepAdv := 3
      stepAdv_pos := by omega
      stepAdv_eq := rfl
      idxNext_eq := by
        change P.vertex ((finRotate P.size) ((finRotate P.size) ((finRotate P.size) idxCore))) = _
        exact hNextEq
      shellSites_perm := by
        rw [K4CorridorStep.shellSites, finRange_three_map P.vertex idxCore, hIdxEq]
        rw [show P.vertex (finRotate P.size idxCore) = a from hAEq,
          show P.vertex (finRotate P.size (finRotate P.size idxCore)) = b from hBEq]
      fanBnds_eq := by
        rw [K4CorridorStep.fanBnds,
          finRange_three_flatMap (fun idx =>
            (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanBnds) idxCore]
      fanPads_eq := by
        rw [K4CorridorStep.fanPads, List.append_nil,
          finRange_three_flatMap (fun idx =>
            (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads) idxCore]
        rw [show (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P (finRotate P.size idxCore)).fanPads = [] from hPadsA,
          show (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P (finRotate P.size (finRotate P.size idxCore))).fanPads = [] from hPadsB,
          List.append_nil, List.append_nil]
      sssFaces := [f1, f2]
      sssFaces_nodup := List.nodup_cons.mpr ⟨by rw [List.mem_singleton]; exact hf1NeF2, List.nodup_singleton _⟩
      ssoFaces := [P.outsideFace idxCore, P.outsideFace idxA, P.outsideFace idxB]
      ssoFaces_eq := by rw [finRange_three_map P.outsideFace idxCore]
      stepFanFaces := fanA.fanFaces ++ fanB.fanFaces
      stepFanFaces_eq := by
        rw [finRange_three_flatMap (fun idx =>
          (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanFaces) idxCore]
      nonDss_eq := rfl
      isSingle_iff := iff_of_false (by simp [K4CorridorStep.isSinglePocket]) hNotSingle
      isDouble_iff := by simp [K4CorridorStep.isDoublePocket, hDouble]
      single_shell_spec := by intro _ _ _ _ _ _ _ _ h; cases h
      double_shell_spec := by
        intro o' sT' sM' gT' gM' hgT' f1' f2' s1' s2' s3' fF' fB' hEq
        cases hEq
        exact ⟨rfl, heDPab, by simp, by simp [hLenFA, hLenFB], rfl, Or.inl ⟨rfl, hL, hf2Val⟩, rfl⟩
      direct_sss_empty := by simp [K4CorridorStep.isDirectSSO]
      fan_bounds_ok := fun s hs idx hidx => by
        rcases List.mem_cons.mp hs with hsC | hs1
        · have hEq : idx = idxCore := P.vertex.injective (hidx.trans (hsC.trans hIdxEq.symm))
          exact Or.inl ⟨hsC, by rw [hEq]⟩
        · rcases List.mem_cons.mp hs1 with hsA | hs2
          · have hEq : idx = idxA := P.vertex.injective (hidx.trans (hsA.trans hAEq.symm))
            exact Or.inr (Or.inr ⟨.left2L, a, b, fanA.fanBnds.length, fanB.fanBnds.length, hgT,
              f1, f2, P.outsideFace idxCore, P.outsideFace idxA, P.outsideFace idxB,
              fanA.fanFaces ++ fanB.fanFaces, fanA.fanBnds ++ fanB.fanBnds, rfl,
              Or.inl ⟨hsA, by rw [hEq]⟩⟩)
          · have hsB : s = b := List.mem_singleton.mp hs2
            have hEq : idx = idxB := P.vertex.injective (hidx.trans (hsB.trans hBEq.symm))
            exact Or.inr (Or.inr ⟨.left2L, a, b, fanA.fanBnds.length, fanB.fanBnds.length, hgT,
              f1, f2, P.outsideFace idxCore, P.outsideFace idxA, P.outsideFace idxB,
              fanA.fanFaces ++ fanB.fanFaces, fanA.fanBnds ++ fanB.fanBnds, rfl,
              Or.inr ⟨hsB, by rw [hEq]⟩⟩) }

/-- Right-oriented (`.right2R`) surviving double-pocket core step helper. -/
def excisedCoreStep_of_doublePocket_right2R (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (hDouble : CR.outerCoreApex j ∈ survivingDoublePocketSites D E)
    (a : Fin D.m) (haSurv : a ∈ E.survivingShell) (hbSurv : CR.outerCoreApex j ∈ E.survivingShell)
    (hab : a ≠ CR.outerCoreApex j) (haNeCj : a ≠ CR.core j) (haNeCn : a ≠ CR.core (finRotate CR.R j))
    (heDPab : ({a, CR.outerCoreApex j} : Finset (Fin D.m)) ∈ survivingDoublePocketEdges D E)
    (haInDP : a ∈ survivingDoublePocketSites D E)
    (hNotSingle : CR.outerCoreApex j ∉ survivingSinglePocketSites D E)
    (hbInt : neighbors D.center (CR.outerCoreApex j) ∩ excisedInteriorSites E =
      {CR.core j, CR.core (finRotate CR.R j), a})
    (hR : neighbors D.center a ∩ deepShellSites D = {CR.core (finRotate CR.R j)})
    (haInt : neighbors D.center a ∩ excisedInteriorSites E = {CR.core (finRotate CR.R j), CR.outerCoreApex j})
    (f2 : D.Face) (hf2Val : f2.val = {CR.core (finRotate CR.R j), CR.outerCoreApex j, a}) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j := by
  let b := CR.outerCoreApex j
  have hsp := CR.outerCoreApex_spec j
  have hfsp := CR.outerCoreFace_spec j
  let f1 := CR.outerCoreFace j
  have hf1C : f1 ∈ patchCentralFaces E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hsp.2.2.2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_right _ hbSurv
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hf1Dir : directedEdges (positiveTriangle f1) =
      {(CR.core (finRotate CR.R j), CR.core j), (CR.core j, b), (b, CR.core (finRotate CR.R j))} :=
    directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
      (hsp.2.2.2.trans (finset_triple_rotL _ _ _))
      hfsp.2.2.2
  have hf2C : f2 ∈ patchCentralFaces E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hf2Val] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
    · exact Finset.mem_union_right _ hbSurv
    · exact Finset.mem_union_right _ haSurv
  have hf1NeF2 : f1 ≠ f2 := by
    intro hEq
    have ha1 : a ∈ f1.val := hEq ▸ (by rw [hf2Val]; simp)
    rw [hsp.2.2.2] at ha1; simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with h | h | h
    · exact hab h
    · exact haNeCn h
    · exact haNeCj h
  have hf2DirBase : (CR.core (finRotate CR.R j), b) ∈ directedEdges (positiveTriangle f2) := by
    rcases directed_edge_mem_or_rev_of_face f2 hsp.2.2.1
        (by rw [hf2Val]; simp) (by rw [hf2Val]; simp) with hsame | hrev
    · exact (hf1NeF2 (directed_edge_unique D.normalizedCover f1 f2 (b, CR.core (finRotate CR.R j))
        (by rw [hf1Dir]; simp) hsame)).elim
    · exact hrev
  have hf2Dir : directedEdges (positiveTriangle f2) =
      {(CR.core (finRotate CR.R j), b), (b, a), (a, CR.core (finRotate CR.R j))} :=
    directedEdges_of_val_and_edge haNeCn hab hf2Val hf2DirBase
  have hOnlyF2 (u : Fin D.m) (hu : u ∈ ({CR.core (finRotate CR.R j), b} : Finset _)) (g : D.Face)
      (hgC : g ∈ patchCentralFaces E) (h1 : u ∈ g.val) (h2 : a ∈ g.val) : g = f2 := by
    have hua : u ≠ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact haNeCn.symm
      · exact hab.symm
    obtain ⟨w, hwg, hwu, hwa⟩ := face_exists_third_label g u a
    have hwIn : w ∈ neighbors D.center a ∩ excisedInteriorSites E :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwa.symm h2 hwg),
        (Finset.mem_filter.mp hgC).2 hwg⟩
    rw [haInt, Finset.mem_insert, Finset.mem_singleton] at hwIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply Subtype.ext
    rw [face_vertices_of_three D.normalizedCover g hua hwu.symm hwa.symm h1 h2 hwg, hf2Val]
    rcases hu with rfl | rfl <;> rcases hwIn with rfl | rfl
    · exact (hwu rfl).elim
    · exact finset_triple_23 _ _ _
    · exact finset_triple_rotR _ _ _
    · exact (hwu rfl).elim
  have hRim1 : (CR.core j, b) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f1, hf1C, by rw [hf1Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, hbIn, hcjIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    obtain ⟨w, hwg, hwcj, hwb⟩ := face_exists_third_label g (CR.core j) b
    have hwIn : w ∈ neighbors D.center b ∩ excisedInteriorSites E :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwb.symm hbIn hwg),
        (Finset.mem_filter.mp hgC).2 hwg⟩
    rw [hbInt] at hwIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwIn
    have hgEq : g = f1 := by
      rcases hwIn with rfl | rfl | hwa'
      · exact (hwcj rfl).elim
      · apply Subtype.ext
        rw [face_vertices_of_three D.normalizedCover g hsp.2.1.symm hwcj.symm hwb.symm hcjIn hbIn hwg,
          hsp.2.2.2]
        exact finset_triple_rotL _ _ _
      · exfalso
        rw [hwa'] at hwg hwcj
        have hcjInA : CR.core j ∈ neighbors D.center a ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D g hwcj hwg hcjIn),
            CR.core_mem_deepShell j⟩
        rw [hR, Finset.mem_singleton] at hcjInA
        exact (CR.core_adj_next j).1 hcjInA
    rw [hgEq, hf1Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hsp.2.2.1 h1
    · exact hsp.2.1 h1
    · exact (CR.core_adj_next j).1 h2
  have hRim2 : (b, a) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f2, hf2C, by rw [hf2Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, haIn, hbIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    rw [hOnlyF2 b (by simp) g hgC hbIn haIn, hf2Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact haNeCn h1
    · exact hab h1
    · exact hsp.2.2.1 h2
  have hRim3 : (a, CR.core (finRotate CR.R j)) ∈ rim D.center (excisedInteriorSites E) := by
    refine excised_mem_rim_of_patchCentral E ⟨f2, hf2C, by rw [hf2Dir]; simp⟩ ?_
    intro g hgC hRev
    obtain ⟨_, _, hcnIn, haIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hRev
    rw [hOnlyF2 (CR.core (finRotate CR.R j)) (by simp) g hgC hcnIn haIn, hf2Dir] at hRev
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hRev
    rcases hRev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hsp.2.2.1 h1.symm
    · exact haNeCn h1.symm
  let idxCore := patchIdxOf P (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
  have hIdxEq : P.vertex idxCore = CR.core j := patchVertex_patchIdxOf P _
  let idxB := finRotate P.size idxCore
  let idxA := finRotate P.size idxB
  have hBEq : P.vertex idxB = b := patch_next_of_rim P (hIdxEq.symm ▸ hRim1)
  have hAEq : P.vertex idxA = a := patch_next_of_rim P (hBEq.symm ▸ hRim2)
  have hNextEq : P.vertex (finRotate P.size idxA) = CR.core (finRotate CR.R j) :=
    patch_next_of_rim P (hAEq.symm ▸ hRim3)
  let fanB := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxB
  let fanA := excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idxA
  have hNoPads : ∀ (idx : Fin P.size), P.vertex idx ∈ survivingDoublePocketSites D E →
      (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads = [] := by
    intro idx hDP
    cases hp : (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads with
    | nil => rfl
    | cons blk _ =>
      have hpar := ((excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).mem_pads_iff blk).mp
        (hp ▸ List.mem_cons_self)
      exact (hNoDoubleLeaf blk (P.vertex idx) hpar hDP).elim
  have hPadsA : fanA.fanPads = [] := hNoPads idxA (hAEq.symm ▸ haInDP)
  have hPadsB : fanB.fanPads = [] := hNoPads idxB (hBEq.symm ▸ hDouble)
  have hgT : 1 ≤ fanA.fanBnds.length := by
    have hdeg := fanA.deg_eq
    rw [hAEq, haInt, Finset.card_pair hsp.2.2.1.symm, hPadsA, List.length_nil] at hdeg
    have h4 : 4 ≤ siteDegree D a :=
      interior_degree_ge_four D (ShellSites_subset_interior D (Finset.mem_sdiff.mp haSurv).1)
    omega
  have hLenFA : fanA.fanFaces.length = fanA.fanBnds.length := by
    have := fanA.bnds_len_eq; rw [hPadsA, List.length_nil] at this; omega
  have hLenFB : fanB.fanFaces.length = fanB.fanBnds.length := by
    have := fanB.bnds_len_eq; rw [hPadsB, List.length_nil] at this; omega
  exact
    { idxCore := idxCore
      idxCore_eq := hIdxEq
      step := .doublePocket .right2R a b fanA.fanBnds.length fanB.fanBnds.length hgT
        f1 f2 (P.outsideFace idxCore) (P.outsideFace idxB) (P.outsideFace idxA)
        (fanB.fanFaces ++ fanA.fanFaces) (fanB.fanBnds ++ fanA.fanBnds)
      stepAdv := 3
      stepAdv_pos := by omega
      stepAdv_eq := rfl
      idxNext_eq := by
        change P.vertex ((finRotate P.size) ((finRotate P.size) ((finRotate P.size) idxCore))) = _
        exact hNextEq
      shellSites_perm := by
        rw [K4CorridorStep.shellSites, finRange_three_map P.vertex idxCore, hIdxEq]
        rw [show P.vertex (finRotate P.size idxCore) = b from hBEq,
          show P.vertex (finRotate P.size (finRotate P.size idxCore)) = a from hAEq]
        exact List.Perm.cons _ (List.Perm.swap _ _ _)
      fanBnds_eq := by
        rw [K4CorridorStep.fanBnds,
          finRange_three_flatMap (fun idx =>
            (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanBnds) idxCore]
      fanPads_eq := by
        rw [K4CorridorStep.fanPads, List.append_nil,
          finRange_three_flatMap (fun idx =>
            (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanPads) idxCore]
        rw [show (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P (finRotate P.size idxCore)).fanPads = [] from hPadsB,
          show (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P (finRotate P.size (finRotate P.size idxCore))).fanPads = [] from hPadsA,
          List.append_nil, List.append_nil]
      sssFaces := [f1, f2]
      sssFaces_nodup := List.nodup_cons.mpr ⟨by rw [List.mem_singleton]; exact hf1NeF2, List.nodup_singleton _⟩
      ssoFaces := [P.outsideFace idxCore, P.outsideFace idxB, P.outsideFace idxA]
      ssoFaces_eq := by rw [finRange_three_map P.outsideFace idxCore]
      stepFanFaces := fanB.fanFaces ++ fanA.fanFaces
      stepFanFaces_eq := by
        rw [finRange_three_flatMap (fun idx =>
          (excised_outer_fan_structure D hT hConn E hNoOOO hCm4 hCoreE P idx).fanFaces) idxCore]
      nonDss_eq := rfl
      isSingle_iff := iff_of_false (by simp [K4CorridorStep.isSinglePocket]) hNotSingle
      isDouble_iff := by simp [K4CorridorStep.isDoublePocket, hDouble]
      single_shell_spec := by intro _ _ _ _ _ _ _ _ h; cases h
      double_shell_spec := by
        intro o' sT' sM' gT' gM' hgT' f1' f2' s1' s2' s3' fF' fB' hEq
        cases hEq
        exact ⟨rfl, heDPab, by simp [Nat.add_comm], by simp [hLenFA, hLenFB, Nat.add_comm],
          rfl, Or.inr ⟨rfl, hR, hf2Val⟩, rfl⟩
      direct_sss_empty := by simp [K4CorridorStep.isDirectSSO]
      fan_bounds_ok := fun s hs idx hidx => by
        rcases List.mem_cons.mp hs with hsC | hs1
        · have hEq : idx = idxCore := P.vertex.injective (hidx.trans (hsC.trans hIdxEq.symm))
          exact Or.inl ⟨hsC, by rw [hEq]⟩
        · rcases List.mem_cons.mp hs1 with hsA | hs2
          · have hEq : idx = idxA := P.vertex.injective (hidx.trans (hsA.trans hAEq.symm))
            exact Or.inr (Or.inr ⟨.right2R, a, b, fanA.fanBnds.length, fanB.fanBnds.length, hgT,
              f1, f2, P.outsideFace idxCore, P.outsideFace idxB, P.outsideFace idxA,
              fanB.fanFaces ++ fanA.fanFaces, fanB.fanBnds ++ fanA.fanBnds, rfl,
              Or.inl ⟨hsA, by rw [hEq]⟩⟩)
          · have hsB : s = b := List.mem_singleton.mp hs2
            have hEq : idx = idxB := P.vertex.injective (hidx.trans (hsB.trans hBEq.symm))
            exact Or.inr (Or.inr ⟨.right2R, a, b, fanA.fanBnds.length, fanB.fanBnds.length, hgT,
              f1, f2, P.outsideFace idxCore, P.outsideFace idxB, P.outsideFace idxA,
              fanB.fanFaces ++ fanA.fanFaces, fanB.fanBnds ++ fanA.fanBnds, rfl,
              Or.inr ⟨hsB, by rw [hEq]⟩⟩) }

/-- Construct `ExcisedCoreStepData` for a surviving double-pocket core step
(`.left2L` or `.right2R`, with `1 ≤ gT` proved automatically from `fanA.deg_eq`). -/
def excisedCoreStep_of_doublePocket (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R)
    (hDouble : CR.outerCoreApex j ∈ survivingDoublePocketSites D E) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j := by
  let b := CR.outerCoreApex j
  have hExA : ∃ a ∈ survivingPureShell D E,
      a ≠ b ∧ VoronoiAdjacent D.center a b ∧ b ∈ survivingPureShell D E ∧
      ({a, b} : Finset (Fin D.m)) ∈ survivingDoublePocketEdges D E ∧
      neighbors D.center b ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j), a} ∧
      ((neighbors D.center a ∩ deepShellSites D = {CR.core j} ∧
        neighbors D.center a ∩ excisedInteriorSites E = {CR.core j, b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core j, b, a}) ∨
       (neighbors D.center a ∩ deepShellSites D = {CR.core (finRotate CR.R j)} ∧
        neighbors D.center a ∩ excisedInteriorSites E = {CR.core (finRotate CR.R j), b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core (finRotate CR.R j), b, a})) := by
    obtain ⟨e, heDP, hbInE⟩ := Finset.mem_biUnion.mp hDouble
    obtain ⟨j', a, haPS, heEq, hab', hadjAB', hb'PS, hb'Int, hOr'⟩ :=
      surviving_doublePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE hNoDoubleLeaf CR heDP
    have hsp := CR.outerCoreApex_spec j
    have hfsp := CR.outerCoreFace_spec j
    have hbEqB' : CR.outerCoreApex j' = b := by
      have hm : b ∈ ({a, CR.outerCoreApex j'} : Finset _) := heEq ▸ hbInE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hba | hbb'
      · exfalso
        have hsub2 : ({CR.core j, CR.core (finRotate CR.R j)} : Finset _) ⊆
            neighbors D.center a ∩ deepShellSites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hba ▸ adjacent_of_face D (CR.outerCoreFace j)
              hsp.2.1 hsp.1 hfsp.2.1), CR.core_mem_deepShell j⟩
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hba ▸ adjacent_of_face D (CR.outerCoreFace j)
              hsp.2.2.1 hsp.1 hfsp.2.2.1), CR.core_mem_deepShell _⟩
        have hge2 : 2 ≤ (neighbors D.center a ∩ deepShellSites D).card := by
          have := Finset.card_le_card hsub2
          rwa [Finset.card_pair (CR.core_adj_next j).1] at this
        rcases hOr' with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> (rw [h1, Finset.card_singleton] at hge2; omega)
      · exact hbb'.symm
    have hjEq : j' = j :=
      outerCoreApex_distinct_on_pureShell hConn CR (Finset.mem_inter.mp hb'PS).1 hbEqB'
    subst hjEq
    exact ⟨a, haPS, hab', hadjAB', hb'PS, heEq ▸ heDP, hb'Int, hOr'⟩
  let a := hExA.choose
  have haPS : a ∈ survivingPureShell D E := hExA.choose_spec.1
  have hab : a ≠ b := hExA.choose_spec.2.1
  have hadjAB : VoronoiAdjacent D.center a b := hExA.choose_spec.2.2.1
  have hbPS : b ∈ survivingPureShell D E := hExA.choose_spec.2.2.2.1
  have heDPab : ({a, b} : Finset (Fin D.m)) ∈ survivingDoublePocketEdges D E := hExA.choose_spec.2.2.2.2.1
  have hbInt : neighbors D.center b ∩ excisedInteriorSites E = {CR.core j, CR.core (finRotate CR.R j), a} :=
    hExA.choose_spec.2.2.2.2.2.1
  have hOr := hExA.choose_spec.2.2.2.2.2.2
  have haSurv : a ∈ E.survivingShell := (Finset.mem_inter.mp haPS).2
  have hbSurv : b ∈ E.survivingShell := (Finset.mem_inter.mp hbPS).2
  have haInDP : a ∈ survivingDoublePocketSites D E :=
    Finset.mem_biUnion.mpr ⟨{a, b}, heDPab, by simp⟩
  have hpartS := survivingShell_eq_deepShell_union_survivingPureShell E hCm4
  have haNeCj : a ≠ CR.core j := fun h =>
    Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j) (h ▸ haPS)
  have haNeCn : a ≠ CR.core (finRotate CR.R j) := fun h =>
    Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell _) (h ▸ haPS)
  have hNotSingle : b ∉ survivingSinglePocketSites D E := fun hS =>
    (Finset.mem_filter.mp hS).2 a haPS hadjAB.symm
  by_cases hL : neighbors D.center a ∩ deepShellSites D = {CR.core j}
  · have hLfull : neighbors D.center a ∩ excisedInteriorSites E = {CR.core j, b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core j, b, a} := by
      rcases hOr with ⟨_, h2, h3⟩ | ⟨hR, _, _⟩
      · exact ⟨h2, h3⟩
      · exfalso
        have hEq : ({CR.core j} : Finset _) = {CR.core (finRotate CR.R j)} := hL.symm.trans hR
        exact (CR.core_adj_next j).1 (Finset.singleton_injective hEq)
    exact excisedCoreStep_of_doublePocket_left2L D hT hConn E hNoOOO hCm4 hCoreE hNoDoubleLeaf
      P CR j hDouble a haSurv hbSurv hab haNeCj haNeCn heDPab haInDP hNotSingle
      hbInt hL hLfull.1 hLfull.2.choose hLfull.2.choose_spec
  · have hRfull : neighbors D.center a ∩ deepShellSites D = {CR.core (finRotate CR.R j)} ∧
        neighbors D.center a ∩ excisedInteriorSites E = {CR.core (finRotate CR.R j), b} ∧
        ∃ f2 : D.Face, f2.val = {CR.core (finRotate CR.R j), b, a} :=
      hOr.resolve_left (fun h => hL h.1)
    exact excisedCoreStep_of_doublePocket_right2R D hT hConn E hNoOOO hCm4 hCoreE hNoDoubleLeaf
      P CR j hDouble a haSurv hbSurv hab haNeCj haNeCn heDPab haInDP hNotSingle
      hbInt hRfull.1 hRfull.2.1 hRfull.2.2.choose hRfull.2.2.choose_spec

/-- Unified per-step corridor dispatcher across direct-`SSO`, single-pocket, and
double-pocket steps at every `j: Fin CR.R`. -/
def extractExcisedCoreStep (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hLeafLe1 : ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some s).card ≤ 1)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) (j : Fin CR.R) :
    ExcisedCoreStepData D hT hConn E hNoOOO hCm4 hCoreE P CR j :=
  if hBnd : CR.outerCoreApex j ∈ BoundarySites D then
    excisedCoreStep_of_directSSO D hT hConn E hNoOOO hCm4 hCoreE P CR j hBnd
  else
    let hPS : CR.outerCoreApex j ∈ survivingPureShell D E :=
      (outerCoreApex_boundary_or_survivingPureShell hConn E hCm4 CR j).resolve_left hBnd
    if hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E then
      excisedCoreStep_of_singlePocket D hT hConn E hNoOOO hCm4 hCoreE hLeafLe1 P CR j hSingle
    else
      let hDouble : CR.outerCoreApex j ∈ survivingDoublePocketSites D E :=
        (Finset.mem_union.mp ((survivingPureShell_partition_of_maxDeg_le_one E hNoP3).1 ▸ hPS)).resolve_left hSingle
      excisedCoreStep_of_doublePocket D hT hConn E hNoOOO hCm4 hCoreE hNoDoubleLeaf P CR j hDouble

/-- Global cyclic shell-index & surviving-shell permutation across all `CR.R`
corridor steps. -/
theorem excisedCoreStep_global_shell_and_idxs
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hLeafLe1 : ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some s).card ≤ 1)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) :
    let st := extractExcisedCoreStep D hT hConn E hNoOOO hCm4 hCoreE hLeafLe1 hNoP3 hNoDoubleLeaf P CR
    let idx0 := (st ⟨0, by have := CR.hR4; omega⟩).idxCore
    ((List.finRange CR.R).flatMap fun j =>
      (List.finRange (st j).stepAdv).map fun r => (finRotate P.size)^[r.val] (st j).idxCore) =
      (List.finRange P.size).map (fun t => (finRotate P.size)^[t.val] idx0) ∧
    ((List.finRange CR.R).flatMap fun j => CR.core j :: (st j).step.shellSites).Perm
      E.survivingShell.toList := by
  intro st idx0
  have hR4 := CR.hR4
  have hPpos : 0 < P.size := by
    have hne : E.survivingShell.Nonempty :=
      ⟨CR.core ⟨0, by omega⟩, deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _)⟩
    have hc : P.size = E.survivingShell.card := by
      have hi := congrArg Finset.card P.vertex_image
      rw [Finset.card_image_of_injective _ P.vertex.injective, Finset.card_fin,
        excisedInteriorSites_inter_shell E] at hi
      exact hi
    rw [hc]; exact Finset.card_pos.mpr hne
  have hstep_rot (j : Fin CR.R) :
      (finRotate P.size)^[(st j).stepAdv] (st j).idxCore = (st (finRotate CR.R j)).idxCore :=
    P.vertex.injective ((st j).idxNext_eq.trans (st (finRotate CR.R j)).idxCore_eq.symm)
  have hChain : ∀ i (hi : i < CR.R),
      (st ⟨i, hi⟩).idxCore =
        (finRotate P.size)^[(((List.finRange CR.R).take i).map fun j => (st j).stepAdv).sum] idx0 := by
    intro i hi
    induction i with
    | zero => simp [idx0]
    | succ k ih =>
      have hk : k < CR.R := by omega
      have hfin : finRotate CR.R ⟨k, hk⟩ = ⟨k + 1, hi⟩ := by
        apply Fin.ext
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        simp [Nat.mod_eq_of_lt hi]
      have htake : (List.finRange CR.R).take (k + 1) =
          (List.finRange CR.R).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.add_comm _ (st ⟨k, hk⟩).stepAdv, Function.iterate_add_apply, ← ih hk,
        hstep_rot ⟨k, hk⟩, hfin]
  set S := ((List.finRange CR.R).map fun j => (st j).stepAdv).sum
  have hEndRot : (finRotate P.size)^[S] idx0 = idx0 := by
    have hLast : CR.R - 1 < CR.R := by omega
    have hfin : finRotate CR.R ⟨CR.R - 1, hLast⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have : CR.R - 1 + 1 = CR.R := by omega
      simp [this]
    have htake : (List.finRange CR.R).take (CR.R - 1) ++ [⟨CR.R - 1, hLast⟩] = List.finRange CR.R := by
      have h1 := List.take_succ_eq_append_getElem (l := List.finRange CR.R) (i := CR.R - 1) (by simp; omega)
      have h2 : CR.R - 1 + 1 = CR.R := by omega
      rw [h2, List.take_of_length_le (by simp)] at h1
      simpa using h1.symm
    have hS : S = (((List.finRange CR.R).take (CR.R - 1)).map fun j => (st j).stepAdv).sum +
        (st ⟨CR.R - 1, hLast⟩).stepAdv := by
      conv_lhs => rw [show S = ((List.finRange CR.R).map fun j => (st j).stepAdv).sum from rfl, ← htake]
      simp
    rw [hS, Nat.add_comm, Function.iterate_add_apply, ← hChain (CR.R - 1) hLast,
      hstep_rot ⟨CR.R - 1, hLast⟩, hfin]
  have hFlat := flatMap_finRotate_arcs (List.finRange CR.R)
    (fun j => (st j).stepAdv) (fun j => (st j).idxCore) idx0 (fun i hi => by
      have hi' : i < CR.R := by simpa using hi
      rw [List.getElem_finRange]
      simpa using hChain i hi')
  -- Prove `allShells` is `Nodup` and contained in `E.survivingShell`.
  set allShells := (List.finRange CR.R).flatMap fun j => CR.core j :: (st j).step.shellSites
  have hpartS := survivingShell_eq_deepShell_union_survivingPureShell E hCm4
  have hpartP := survivingPureShell_partition_of_maxDeg_le_one E hNoP3
  have hStepShell_mem : ∀ j : Fin CR.R, ∀ s ∈ (st j).step.shellSites,
      s ∈ survivingPureShell D E ∧
      ((s = CR.outerCoreApex j ∧ s ∈ survivingSinglePocketSites D E) ∨
       (s = CR.outerCoreApex j ∧ s ∈ survivingDoublePocketSites D E) ∨
       (neighbors D.center s ∩ survivingPureShell D E = {CR.outerCoreApex j} ∧
        (neighbors D.center s ∩ deepShellSites D).card = 1 ∧
        s ∈ survivingDoublePocketSites D E)) := by
    intro j s hs
    cases hst : (st j).step with
    | directSSO _ => rw [hst] at hs; simp [K4CorridorStep.shellSites] at hs
    | singlePocket tip tipSig fSss fL fR fF fB fP =>
      rw [hst] at hs; simp only [K4CorridorStep.shellSites, List.mem_singleton] at hs
      subst hs
      obtain ⟨htipEq, htipS, _⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
      exact ⟨(Finset.mem_filter.mp htipS).1, Or.inl ⟨htipEq, htipS⟩⟩
    | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
      rw [hst] at hs
      obtain ⟨hsMEq, heDP, _, _, _, hOr, _⟩ := (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
      obtain ⟨_, u, w, huP, hwP, huw, hPairEq, hnu, hnw⟩ := Finset.mem_filter.mp heDP
      have hmemT : sT ∈ ({u, w} : Finset _) := by rw [← hPairEq]; simp
      have hmemM : sM ∈ ({u, w} : Finset _) := by rw [← hPairEq]; simp
      have hsTPS : sT ∈ survivingPureShell D E := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
        rcases hmemT with rfl | rfl <;> assumption
      have hsMPS : sM ∈ survivingPureShell D E := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemM
        rcases hmemM with rfl | rfl <;> assumption
      rcases List.mem_cons.mp hs with rfl | hs'
      · refine ⟨hsTPS, Or.inr (Or.inr ⟨?_, ?_, Finset.mem_biUnion.mpr ⟨{s, sM}, heDP, by simp⟩⟩)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
          rcases hmemT with rfl | rfl
          · have hweq : w = sM := by
              have h1 : w ∈ ({s, sM} : Finset _) := by rw [hPairEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              exact h1.resolve_left huw.symm
            rw [hnu, hweq, hsMEq]
          · have hueq : u = sM := by
              have h1 : u ∈ ({s, sM} : Finset _) := by rw [hPairEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              exact h1.resolve_left huw
            rw [hnw, hueq, hsMEq]
        · rcases hOr with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h1]
      · rcases List.mem_singleton.mp hs' with rfl
        exact ⟨hsMPS, Or.inr (Or.inl ⟨hsMEq, Finset.mem_biUnion.mpr ⟨{sT, s}, heDP, by simp⟩⟩)⟩
  have hApex_card_ge2 (j : Fin CR.R) : 2 ≤ (neighbors D.center (CR.outerCoreApex j) ∩ deepShellSites D).card := by
    have hsp := CR.outerCoreApex_spec j; have hfsp := CR.outerCoreFace_spec j
    have hsub : ({CR.core j, CR.core (finRotate CR.R j)} : Finset _) ⊆
        neighbors D.center (CR.outerCoreApex j) ∩ deepShellSites D := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j)
          hsp.2.1 hsp.1 hfsp.2.1), CR.core_mem_deepShell j⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j)
          hsp.2.2.1 hsp.1 hfsp.2.2.1), CR.core_mem_deepShell _⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair (CR.core_adj_next j).1] at this
  have hStepShell_nodup (j : Fin CR.R) : (CR.core j :: (st j).step.shellSites).Nodup := by
    have hNotCore : CR.core j ∉ (st j).step.shellSites := fun h =>
      Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j) (hStepShell_mem j _ h).1
    refine List.nodup_cons.mpr ⟨hNotCore, ?_⟩
    cases hst : (st j).step with
    | directSSO _ => simp [K4CorridorStep.shellSites]
    | singlePocket _ _ _ _ _ _ _ _ => simp [K4CorridorStep.shellSites]
    | doublePocket _ sT sM _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, heDP, _⟩ := (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
      obtain ⟨_, u, w, _, _, huw, hPairEq, _, _⟩ := Finset.mem_filter.mp heDP
      have hne : sT ≠ sM := by
        intro hEq; subst hEq
        have hc := congrArg Finset.card hPairEq
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huw] at hc
        omega
      simp [K4CorridorStep.shellSites, hne]
  have hAllShellsNodup : allShells.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => hStepShell_nodup j, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange CR.R)
    intro j1 j2 _ _ hne s hs1 hs2
    rcases List.mem_cons.mp hs1 with rfl | hs1' <;> rcases List.mem_cons.mp hs2 with hEq | hs2'
    · exact hne (CR.core_inj hEq)
    · exact Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j1) (hStepShell_mem j2 _ hs2').1
    · exact Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j2) (hEq ▸ (hStepShell_mem j1 _ hs1').1)
    · obtain ⟨hsPS, h1⟩ := hStepShell_mem j1 s hs1'
      obtain ⟨_, h2⟩ := hStepShell_mem j2 s hs2'
      rcases h1 with ⟨ha1, hS1⟩ | ⟨ha1, hD1⟩ | ⟨hn1, hc1, hD1⟩ <;>
        rcases h2 with ⟨ha2, hS2⟩ | ⟨ha2, hD2⟩ | ⟨hn2, hc2, hD2⟩
      · exact hne (outerCoreApex_distinct_on_pureShell hConn CR
          (ha1 ▸ (Finset.mem_inter.mp hsPS).1) (ha1.symm.trans ha2))
      · exact Finset.disjoint_left.mp hpartP.2 hS1 hD2
      · exact Finset.disjoint_left.mp hpartP.2 hS1 hD2
      · exact Finset.disjoint_left.mp hpartP.2 hS2 hD1
      · exact hne (outerCoreApex_distinct_on_pureShell hConn CR
          (ha1 ▸ (Finset.mem_inter.mp hsPS).1) (ha1.symm.trans ha2))
      · have := hApex_card_ge2 j1; rw [← ha1, hc2] at this; omega
      · exact Finset.disjoint_left.mp hpartP.2 hS2 hD1
      · have := hApex_card_ge2 j2; rw [← ha2, hc1] at this; omega
      · have hapEq : CR.outerCoreApex j1 = CR.outerCoreApex j2 :=
          Finset.singleton_injective (hn1.symm.trans hn2)
        have hapPS1 : CR.outerCoreApex j1 ∈ survivingPureShell D E := by
          have hm : CR.outerCoreApex j1 ∈ neighbors D.center s ∩ survivingPureShell D E := by rw [hn1]; simp
          exact (Finset.mem_inter.mp hm).2
        exact hne (outerCoreApex_distinct_on_pureShell hConn CR
          (Finset.mem_inter.mp hapPS1).1 hapEq)
  have hShellPermMap : allShells.Perm
      (((List.finRange S).map fun t => (finRotate P.size)^[t.val] idx0).map P.vertex) := by
    rw [← hFlat, List.map_flatMap]
    suffices ∀ l : List (Fin CR.R),
        (l.flatMap fun j => CR.core j :: (st j).step.shellSites).Perm
        (l.flatMap fun j => ((List.finRange (st j).stepAdv).map fun r => (finRotate P.size)^[r.val] (st j).idxCore).map P.vertex) from
      this (List.finRange CR.R)
    intro l
    induction l with
    | nil => exact List.Perm.refl _
    | cons j rest ih =>
      simp only [List.flatMap_cons]
      refine List.Perm.append ?_ ih
      rw [List.map_map]
      exact (st j).shellSites_perm
  have hSpos : 0 < S := by
    have h0 : (st ⟨0, by omega⟩).stepAdv ≤ S :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
    have := (st ⟨0, by omega⟩).stepAdv_pos; omega
  have hSleP : S ≤ P.size := by
    have hlen : allShells.length = S := by
      have h1 := hShellPermMap.length_eq; simpa using h1
    have hsub : allShells.toFinset ⊆ E.survivingShell := by
      intro s hs
      have hm := hShellPermMap.mem_iff.mp (List.mem_toFinset.mp hs)
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm
      rw [← excisedInteriorSites_inter_shell E, ← P.vertex_image]
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hAllShellsNodup, hlen] at hc
    have hPcard : E.survivingShell.card = P.size := by
      rw [← excisedInteriorSites_inter_shell E, ← P.vertex_image,
        Finset.card_image_of_injective _ P.vertex.injective, Finset.card_fin]
    omega
  have hSeqP : S = P.size := by
    by_contra hne
    have hlt : S < P.size := by omega
    have hval := congrArg Fin.val hEndRot
    rw [finRotate_iterate_val idx0 S] at hval
    have hmod : (idx0.val + S) % P.size ≠ idx0.val := by
      have hi := idx0.isLt
      by_cases hsum : idx0.val + S < P.size
      · rw [Nat.mod_eq_of_lt hsum]; omega
      · have h2 : idx0.val + S - P.size < P.size := by omega
        have h3 : (idx0.val + S) % P.size = idx0.val + S - P.size := by
          conv_lhs => rw [show idx0.val + S = (idx0.val + S - P.size) + P.size by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [h3]; omega
    exact hmod hval
  have hIdxsEq : ((List.finRange CR.R).flatMap fun j =>
      (List.finRange (st j).stepAdv).map fun r => (finRotate P.size)^[r.val] (st j).idxCore) =
      (List.finRange P.size).map (fun t => (finRotate P.size)^[t.val] idx0) := by
    rw [hFlat]
    change (List.finRange S).map (fun t => (finRotate P.size)^[t.val] idx0) = _
    rw [hSeqP]
  refine ⟨hIdxsEq, ?_⟩
  rw [hSeqP] at hShellPermMap
  refine hShellPermMap.trans ?_
  have hNodupMap : (((List.finRange P.size).map fun t => (finRotate P.size)^[t.val] idx0).map P.vertex).Nodup :=
    hShellPermMap.nodup_iff.mp hAllShellsNodup
  refine (List.perm_ext_iff_of_nodup hNodupMap (Finset.nodup_toList _)).mpr fun s => ?_
  rw [Finset.mem_toList, ← excisedInteriorSites_inter_shell E, ← P.vertex_image, Finset.mem_image]
  constructor
  · intro hs
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨idx, Finset.mem_univ _, rfl⟩
  · rintro ⟨idx, _, rfl⟩
    refine List.mem_map.mpr ⟨idx, List.mem_map.mpr ?_, rfl⟩
    let d : ℕ := (idx.val + P.size - idx0.val) % P.size
    refine ⟨⟨d, Nat.mod_lt _ hPpos⟩, List.mem_finRange _, ?_⟩
    apply Fin.ext
    rw [finRotate_iterate_val idx0 d]
    have hi := idx.isLt; have hi0 := idx0.isLt
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : idx0.val + (idx.val + P.size - idx0.val) = idx.val + P.size := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Global `SSS`-face permutation matching `patchCentralFaces E \ deepFaces D`. -/
theorem excisedCoreStep_sssFaces_perm
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hLeafLe1 : ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some s).card ≤ 1)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) :
    let st := extractExcisedCoreStep D hT hConn E hNoOOO hCm4 hCoreE hLeafLe1 hNoP3 hNoDoubleLeaf P CR
    ((List.finRange CR.R).flatMap fun j => (st j).sssFaces).Perm
      (patchCentralFaces E \ deepFaces D).toList := by
  intro st
  have hpartS := survivingShell_eq_deepShell_union_survivingPureShell E hCm4
  have hApex_card_ge2 (j : Fin CR.R) : 2 ≤ (neighbors D.center (CR.outerCoreApex j) ∩ deepShellSites D).card := by
    have hsp := CR.outerCoreApex_spec j; have hfsp := CR.outerCoreFace_spec j
    have hsub : ({CR.core j, CR.core (finRotate CR.R j)} : Finset _) ⊆
        neighbors D.center (CR.outerCoreApex j) ∩ deepShellSites D := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j)
          hsp.2.1 hsp.1 hfsp.2.1), CR.core_mem_deepShell j⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D (CR.outerCoreFace j)
          hsp.2.2.1 hsp.1 hfsp.2.2.1), CR.core_mem_deepShell _⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair (CR.core_adj_next j).1] at this
  have hMemInfo : ∀ j : Fin CR.R, ∀ f ∈ (st j).sssFaces,
      f ∈ patchCentralFaces E \ deepFaces D ∧
      CR.outerCoreApex j ∈ survivingPureShell D E ∧
      ((f.val ∩ survivingPureShell D E = {CR.outerCoreApex j}) ∨
       (∃ sT ∈ survivingPureShell D E, sT ≠ CR.outerCoreApex j ∧
         (neighbors D.center sT ∩ deepShellSites D).card = 1 ∧
         f.val ∩ survivingPureShell D E = {sT, CR.outerCoreApex j})) := by
    intro j f hf
    have hsp := CR.outerCoreApex_spec j
    cases hst : (st j).step with
    | directSSO _ =>
      rw [(st j).direct_sss_empty (by rw [hst]; rfl)] at hf; cases hf
    | singlePocket tip tipSig fSss fL fR fF fB fP =>
      obtain ⟨htipEq, htipS, _, _, _, _, hsssEq⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
      rw [hsssEq, List.mem_singleton] at hf; subst hf
      have hapPS : CR.outerCoreApex j ∈ survivingPureShell D E := htipEq ▸ (Finset.mem_filter.mp htipS).1
      have hC : CR.outerCoreFace j ∈ patchCentralFaces E := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        rw [hsp.2.2.2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp hapPS).2
        · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
        · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
      have hND : CR.outerCoreFace j ∉ deepFaces D := by
        intro hD; obtain ⟨v, hvF, hvD⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hD).2
        rw [hsp.2.2.2] at hvF; simp only [Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | rfl | rfl
        · exact CR.outerCoreApex_not_deep hConn j hvD
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) hvD
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) hvD
      have hInter : (CR.outerCoreFace j).val ∩ survivingPureShell D E = {CR.outerCoreApex j} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_singleton, hsp.2.2.2, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | rfl | rfl, hvP⟩
          · rfl
          · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell _) hvP).elim
          · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j) hvP).elim
        · rintro rfl; exact ⟨Or.inl rfl, hapPS⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hC, hND⟩, hapPS, Or.inl hInter⟩
    | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
      obtain ⟨hsMEq, heDP, _, _, hf1Eq, hOr, hsssEq⟩ :=
        (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
      obtain ⟨_, u, w, huP, hwP, huw, hPairEq, _, _⟩ := Finset.mem_filter.mp heDP
      have hsTPS : sT ∈ survivingPureShell D E := by
        have hm : sT ∈ ({u, w} : Finset _) := by rw [← hPairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
      have hsMPS : sM ∈ survivingPureShell D E := by
        have hm : sM ∈ ({u, w} : Finset _) := by rw [← hPairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
      have hapPS : CR.outerCoreApex j ∈ survivingPureShell D E := hsMEq ▸ hsMPS
      have hsTneM : sT ≠ CR.outerCoreApex j := by
        intro hEq; rw [← hsMEq] at hEq; subst hEq
        have hc := congrArg Finset.card hPairEq
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huw] at hc; omega
      rw [hsssEq] at hf
      rcases List.mem_cons.mp hf with rfl | hf2'
      · rw [hf1Eq]
        have hC : CR.outerCoreFace j ∈ patchCentralFaces E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
          rw [hsp.2.2.2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hapPS).2
          · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
          · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
        have hND : CR.outerCoreFace j ∉ deepFaces D := by
          intro hD; obtain ⟨v, hvF, hvD⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hD).2
          rw [hsp.2.2.2] at hvF; simp only [Finset.mem_insert, Finset.mem_singleton] at hvF
          rcases hvF with rfl | rfl | rfl
          · exact CR.outerCoreApex_not_deep hConn j hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) hvD
        have hInter : (CR.outerCoreFace j).val ∩ survivingPureShell D E = {CR.outerCoreApex j} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_singleton, hsp.2.2.2, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | rfl, hvP⟩
            · rfl
            · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell _) hvP).elim
            · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j) hvP).elim
          · rintro rfl; exact ⟨Or.inl rfl, hapPS⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨hC, hND⟩, hapPS, Or.inl hInter⟩
      · rcases List.mem_singleton.mp hf2' with rfl
        have hC : f ∈ patchCentralFaces E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
          rcases hOr with ⟨_, _, hf2v⟩ | ⟨_, _, hf2v⟩ <;>
            (rw [hf2v] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv;
             rcases hv with rfl | rfl | rfl)
          · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell j))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hsMPS).2
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hsTPS).2
          · exact Finset.mem_union_right _ (deepShellSites_subset_survivingShell E hCm4 (CR.core_mem_deepShell _))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hsMPS).2
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hsTPS).2
        have hND : f ∉ deepFaces D := by
          intro hD; obtain ⟨v, hvF, hvD⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hD).2
          rcases hOr with ⟨_, _, hf2v⟩ | ⟨_, _, hf2v⟩ <;>
            (rw [hf2v] at hvF; simp only [Finset.mem_insert, Finset.mem_singleton] at hvF;
             rcases hvF with rfl | rfl | rfl)
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsMPS).2).1 hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsTPS).2).1 hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsMPS).2).1 hvD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsTPS).2).1 hvD
        have hInter : f.val ∩ survivingPureShell D E = {sT, CR.outerCoreApex j} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          rcases hOr with ⟨_, _, hf2v⟩ | ⟨_, _, hf2v⟩ <;> rw [hf2v]
          · constructor
            · rintro ⟨hv, hvP⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell j) hvP).elim
              · exact Or.inr hsMEq
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨by simp, hsTPS⟩
              · exact ⟨by rw [← hsMEq]; simp, hapPS⟩
          · constructor
            · rintro ⟨hv, hvP⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact (Finset.disjoint_left.mp hpartS.2 (CR.core_mem_deepShell _) hvP).elim
              · exact Or.inr hsMEq
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨by simp, hsTPS⟩
              · exact ⟨by rw [← hsMEq]; simp, hapPS⟩
        have hc1 : (neighbors D.center sT ∩ deepShellSites D).card = 1 := by
          rcases hOr with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h1]
        exact ⟨Finset.mem_sdiff.mpr ⟨hC, hND⟩, hapPS, Or.inr ⟨sT, hsTPS, hsTneM, hc1, hInter⟩⟩
  have hNodup : ((List.finRange CR.R).flatMap fun j => (st j).sssFaces).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => (st j).sssFaces_nodup, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange CR.R)
    intro j1 j2 _ _ hne f hf1 hf2
    obtain ⟨_, hap1, hI1⟩ := hMemInfo j1 f hf1
    obtain ⟨_, hap2, hI2⟩ := hMemInfo j2 f hf2
    rcases hI1 with h1 | ⟨t1, _, ht1ne, hc1, h1⟩ <;> rcases hI2 with h2 | ⟨t2, _, ht2ne, hc2, h2⟩
    · exact hne (outerCoreApex_distinct_on_pureShell hConn CR
        (Finset.mem_inter.mp hap1).1 (Finset.singleton_injective (h1.symm.trans h2)))
    · have hc := congrArg Finset.card (h1.symm.trans h2)
      rw [Finset.card_singleton, Finset.card_pair ht2ne] at hc; omega
    · have hc := congrArg Finset.card (h1.symm.trans h2)
      rw [Finset.card_singleton, Finset.card_pair ht1ne] at hc; omega
    · have hEq : ({t1, CR.outerCoreApex j1} : Finset _) = {t2, CR.outerCoreApex j2} := h1.symm.trans h2
      have hm : CR.outerCoreApex j1 ∈ ({t2, CR.outerCoreApex j2} : Finset _) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hbad | hapEq
      · have := hApex_card_ge2 j1; rw [hbad, hc2] at this; omega
      · exact hne (outerCoreApex_distinct_on_pureShell hConn CR (Finset.mem_inter.mp hap1).1 hapEq)
  refine (List.perm_ext_iff_of_nodup hNodup (Finset.nodup_toList _)).mpr fun f => ?_
  rw [List.mem_flatMap, Finset.mem_toList]
  constructor
  · rintro ⟨j, _, hf⟩; exact (hMemInfo j f hf).1
  · intro hf
    obtain ⟨hfC, hfNotD⟩ := Finset.mem_sdiff.mp hf
    have hfND : Disjoint f.val (DeepSites D) := by
      by_contra hnd; exact hfNotD (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnd⟩)
    rcases patchCentral_nonDeep_face_classify hConn E hCm4 hCoreE hNoP3 hNoDoubleLeaf CR hfC hfND with
      ⟨j, hapPS, rfl⟩ | ⟨j, a, haPS, heDP, hapPS, hOr⟩
    · refine ⟨j, List.mem_finRange j, ?_⟩
      cases hst : (st j).step with
      | directSSO _ =>
        have hNotS : CR.outerCoreApex j ∉ survivingSinglePocketSites D E := by
          rw [← (st j).isSingle_iff, hst]; simp [K4CorridorStep.isSinglePocket]
        have hNotD : CR.outerCoreApex j ∉ survivingDoublePocketSites D E := by
          rw [← (st j).isDouble_iff, hst]; simp [K4CorridorStep.isDoublePocket]
        have hu := Finset.mem_union.mp ((survivingPureShell_partition_of_maxDeg_le_one E hNoP3).1 ▸ hapPS)
        exact (hu.elim hNotS hNotD).elim
      | singlePocket tip tipSig fSss fL fR fF fB fP =>
        obtain ⟨_, _, _, _, _, _, hsss⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
        rw [hsss]; exact List.mem_cons_self
      | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
        obtain ⟨_, _, _, _, hf1, _, hsss⟩ := (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
        rw [hsss, hf1]; exact List.mem_cons_self
    · refine ⟨j, List.mem_finRange j, ?_⟩
      have hDbl : CR.outerCoreApex j ∈ survivingDoublePocketSites D E :=
        Finset.mem_biUnion.mpr ⟨{a, CR.outerCoreApex j}, heDP, by simp⟩
      have hIsD : (st j).step.isDoublePocket = true := (st j).isDouble_iff.mpr hDbl
      cases hst : (st j).step with
      | directSSO _ => rw [hst] at hIsD; simp [K4CorridorStep.isDoublePocket] at hIsD
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hIsD; simp [K4CorridorStep.isDoublePocket] at hIsD
      | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
        obtain ⟨hsMEq, heDP', _, _, _, hOr', hsss⟩ :=
          (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
        -- `a = sT` because both are adjacent to `b = CR.outerCoreApex j` in `survivingPureShell`
        obtain ⟨heEdge, u1, w1, hu1, hw1, hne1, hEq1, hnu1, hnw1⟩ := Finset.mem_filter.mp heDP
        obtain ⟨heEdge', u2, w2, hu2, hw2, hne2, hEq2, _, _⟩ := Finset.mem_filter.mp heDP'
        have haEqT : a = sT := by
          have hb1 : CR.outerCoreApex j ∈ ({u1, w1} : Finset _) := by rw [← hEq1]; simp
          have hadjB1 : VoronoiAdjacent D.center (CR.outerCoreApex j) a := by
            have h := (pair_mem_voronoiEdges_iff D.center u1 w1).mp (hEq1 ▸ heEdge)
            have hneA : a ≠ CR.outerCoreApex j := by
              intro heq; subst heq; have hc := congrArg Finset.card hEq1
              rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hne1] at hc; omega
            have hm1 : a ∈ ({u1, w1} : Finset _) := by rw [← hEq1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 hm1
            rcases hb1 with rfl | rfl <;> rcases hm1 with rfl | rfl
            · exact (hneA rfl).elim
            · exact h
            · exact h.symm
            · exact (hneA rfl).elim
          have hadjB2 : VoronoiAdjacent D.center (CR.outerCoreApex j) sT := by
            have h := (pair_mem_voronoiEdges_iff D.center u2 w2).mp (hEq2 ▸ heEdge')
            have hneT : sT ≠ CR.outerCoreApex j := by
              intro heq; rw [← hsMEq] at heq; subst heq; have hc := congrArg Finset.card hEq2
              rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hne2] at hc; omega
            have hm1 : sT ∈ ({u2, w2} : Finset _) := by rw [← hEq2]; simp
            have hm2 : CR.outerCoreApex j ∈ ({u2, w2} : Finset _) := by rw [← hEq2, hsMEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm2 with rfl | rfl <;> rcases hm1 with rfl | rfl
            · exact (hneT rfl).elim
            · exact h
            · exact h.symm
            · exact (hneT rfl).elim
          have hsTPS : sT ∈ survivingPureShell D E := by
            have hm : sT ∈ ({u2, w2} : Finset _) := by rw [← hEq2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
          have hsub : ({a, sT} : Finset _) ⊆ neighbors D.center (CR.outerCoreApex j) ∩ survivingPureShell D E := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjB1, haPS⟩
            · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjB2, hsTPS⟩
          by_contra hne
          have := (Finset.card_le_card hsub).trans (hNoP3 (CR.outerCoreApex j) hapPS)
          rw [Finset.card_pair hne] at this; omega
        have hfEq : f = f2 := by
          apply Subtype.ext
          rcases hOr with ⟨hEaL, hfL⟩ | ⟨hEaR, hfR⟩ <;> rcases hOr' with ⟨_, hEtL, hf2L⟩ | ⟨_, hEtR, hf2R⟩
          · rw [hfL, hf2L, hsMEq, haEqT]
          · exfalso
            have hEq : ({CR.core j} : Finset _) = {CR.core (finRotate CR.R j)} :=
              hEaL.symm.trans (haEqT ▸ hEtR)
            exact (CR.core_adj_next j).1 (Finset.singleton_injective hEq)
          · exfalso
            have hEq : ({CR.core (finRotate CR.R j)} : Finset _) = {CR.core j} :=
              hEaR.symm.trans (haEqT ▸ hEtL)
            exact (CR.core_adj_next j).1 (Finset.singleton_injective hEq).symm
          · rw [hfR, hf2R, hsMEq, haEqT]
        rw [hsss, hfEq]; simp

/-- Exact single-pocket and double-pocket corridor step counts matching
`survivingSinglePocketCount D E` and `survivingDoublePocketCount D E`. -/
theorem excisedCoreStep_pocket_counts
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hLeafLe1 : ∀ s ∈ E.survivingShell,
      (Finset.univ.filter fun b : Fin B0 => blockLeafParent (E.blocks b) = some s).card ≤ 1)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNoDoubleLeaf : ∀ i : Fin B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E)
    (P : CentralPatchBoundary.Data D.center (excisedInteriorSites E))
    (CR : DeepCoreRing D) :
    let st := extractExcisedCoreStep D hT hConn E hNoOOO hCm4 hCoreE hLeafLe1 hNoP3 hNoDoubleLeaf P CR
    ((List.finRange CR.R).filter fun j => (st j).step.isSinglePocket).length =
      survivingSinglePocketCount D E ∧
    ((List.finRange CR.R).filter fun j => (st j).step.isDoublePocket).length =
      survivingDoublePocketCount D E := by
  intro st
  have hFilterCard (p : Fin CR.R → Bool) :
      ((List.finRange CR.R).filter p).length = (Finset.univ.filter fun j : Fin CR.R => p j = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange CR.R).filter p)]
    congr 1; ext j; simp
  constructor
  · rw [hFilterCard, survivingSinglePocketCount]
    refine Finset.card_bij (fun j _ => CR.outerCoreApex j) ?_ ?_ ?_
    · intro j hj; exact (st j).isSingle_iff.mp (Finset.mem_filter.mp hj).2
    · intro j1 hj1 j2 hj2 hEq
      have hS1 := (st j1).isSingle_iff.mp (Finset.mem_filter.mp hj1).2
      exact outerCoreApex_distinct_on_pureShell hConn CR
        (Finset.mem_inter.mp (Finset.mem_filter.mp hS1).1).1 hEq
    · intro s hs
      obtain ⟨j, _, _, hjEq⟩ := surviving_singlePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE CR hs
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (st j).isSingle_iff.mpr (hjEq.symm ▸ hs)⟩, hjEq⟩
  · rw [hFilterCard, survivingDoublePocketCount]
    let eOf : Fin CR.R → Finset (Fin D.m) := fun j =>
      if h : CR.outerCoreApex j ∈ survivingDoublePocketSites D E then
        (Finset.mem_biUnion.mp h).choose
      else ∅
    refine Finset.card_bij (fun j _ => eOf j) ?_ ?_ ?_
    · intro j hj
      have hD := (st j).isDouble_iff.mp (Finset.mem_filter.mp hj).2
      simp only [eOf, hD, ↓reduceDIte]
      exact (Finset.mem_biUnion.mp hD).choose_spec.1
    · intro j1 hj1 j2 hj2 hEq
      have hD1 := (st j1).isDouble_iff.mp (Finset.mem_filter.mp hj1).2
      have hD2 := (st j2).isDouble_iff.mp (Finset.mem_filter.mp hj2).2
      have he1 : eOf j1 ∈ survivingDoublePocketEdges D E := by
        simp only [eOf, hD1, ↓reduceDIte]; exact (Finset.mem_biUnion.mp hD1).choose_spec.1
      have hm1 : CR.outerCoreApex j1 ∈ eOf j1 := by
        simp only [eOf, hD1, ↓reduceDIte]; exact (Finset.mem_biUnion.mp hD1).choose_spec.2
      have hm2 : CR.outerCoreApex j2 ∈ eOf j1 := by
        rw [hEq]; simp only [eOf, hD2, ↓reduceDIte]; exact (Finset.mem_biUnion.mp hD2).choose_spec.2
      obtain ⟨j', a, haPS, heEq, _, _, hb'PS, _, hOr⟩ :=
        surviving_doublePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE hNoDoubleLeaf CR he1
      have hNotA : ∀ j : Fin CR.R, CR.outerCoreApex j ≠ a := by
        intro j hja
        have hsp := CR.outerCoreApex_spec j; have hfsp := CR.outerCoreFace_spec j
        have hsub : ({CR.core j, CR.core (finRotate CR.R j)} : Finset _) ⊆
            neighbors D.center a ∩ deepShellSites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hja ▸ adjacent_of_face D (CR.outerCoreFace j)
              hsp.2.1 hsp.1 hfsp.2.1), CR.core_mem_deepShell j⟩
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hja ▸ adjacent_of_face D (CR.outerCoreFace j)
              hsp.2.2.1 hsp.1 hfsp.2.2.1), CR.core_mem_deepShell _⟩
        have hge2 := Finset.card_le_card hsub
        rw [Finset.card_pair (CR.core_adj_next j).1] at hge2
        rcases hOr with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> (rw [h1, Finset.card_singleton] at hge2; omega)
      rw [heEq, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have h1 := hm1.resolve_left (hNotA j1)
      have h2 := hm2.resolve_left (hNotA j2)
      exact outerCoreApex_distinct_on_pureShell hConn CR
        (h1 ▸ (Finset.mem_inter.mp hb'PS).1) (h1.trans h2.symm)
    · intro e he
      obtain ⟨j, a, _, heEq, _, _, hbPS, _, _⟩ :=
        surviving_doublePocket_attaches_to_unique_core_step hConn E hCm4 hCoreE hNoDoubleLeaf CR he
      have hD : CR.outerCoreApex j ∈ survivingDoublePocketSites D E :=
        Finset.mem_biUnion.mpr ⟨e, he, by rw [heEq]; simp⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (st j).isDouble_iff.mpr hD⟩, ?_⟩
      simp only [eOf, hD, ↓reduceDIte]
      set e' := (Finset.mem_biUnion.mp hD).choose
      have he' : e' ∈ survivingDoublePocketEdges D E := (Finset.mem_biUnion.mp hD).choose_spec.1
      have hbm' : CR.outerCoreApex j ∈ e' := (Finset.mem_biUnion.mp hD).choose_spec.2
      obtain ⟨heE, u1, w1, hu1, hw1, hne1, hEq1, hnu1, hnw1⟩ := Finset.mem_filter.mp he
      obtain ⟨heE', u2, w2, hu2, hw2, hne2, hEq2, hnu2, hnw2⟩ := Finset.mem_filter.mp he'
      have hOther (e0 : Finset (Fin D.m)) (he0 : e0 ∈ survivingDoublePocketEdges D E)
          (hbm0 : CR.outerCoreApex j ∈ e0) :
          e0 = insert (CR.outerCoreApex j) (neighbors D.center (CR.outerCoreApex j) ∩ survivingPureShell D E) := by
        obtain ⟨_, u0, w0, _, _, _, hEq0, hnu0, hnw0⟩ := Finset.mem_filter.mp he0
        rw [hEq0] at hbm0 ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbm0
        rcases hbm0 with rfl | rfl
        · rw [hnu0]
        · rw [hnw0, Finset.pair_comm]
      exact (hOther e' he' hbm').trans (hOther e he (by rw [heEq]; simp)).symm

/-- Exact outer-fan face-list length invariants carried by a corridor
decomposition extracted from `(D, E)`. -/
structure K4CorridorFaceLengths (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (CD : K4CorridorDecomp D cert E) : Prop where
  core_faces_len : ∀ j : Fin CD.R,
    (CD.coreFanFaces j).length = (CD.core_sig j).fanBlocks - (CD.core_sig j).leafCount
  step_faces_len : ∀ j : Fin CD.R, match CD.step j with
    | .directSSO _ => True
    | .singlePocket _ tipSig _ _ _ fF _ _ =>
        fF.length = tipSig.fanBlocks - tipSig.leafCount
    | .doublePocket _ _ _ gT gM _ _ _ _ _ _ fF _ =>
        fF.length = gT + gM

/-- Corridor decomposition bundled with its exact outer-fan face-length invariants,
accepting the generalized effective-fan `gThr_witness` from `K4PocketGuardsAt`. -/
def k4CorridorDecomp_of_excised_withLengths_gThr
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    { CD : K4CorridorDecomp D cert E // K4CorridorFaceLengths D cert E CD } := by
  have hG := checkK4Slice_full_guards hchk
  have hNoDoubleLeaf : ∀ i : Fin cert.B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E := by
    by_cases ha0 : cert.a = 0
    · intro i p hp
      have h0 : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
        hWF.leaf_count.trans ha0
      have hiF : isLeafBlock (E.blocks i) = false := by
        cases hL : isLeafBlock (E.blocks i) with
        | false => rfl
        | true =>
          have hm : i ∈ Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩
          rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty i hm).elim
      cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp hiF
    · exact hWF.a_pos_no_double_leaf ha0
  let CR := extractDeepCoreRing D hT hConn
  let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let fan (idx : Fin P.size) :=
    excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
  let st := extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
    hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
  have hR4 := CR.hR4
  let idx0 := (st ⟨0, by omega⟩).idxCore
  let rotP (t : Fin P.size) : Fin P.size := (finRotate P.size)^[t.val] idx0
  let b0 := supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm idx0)
  have hGlob := excisedCoreStep_global_shell_and_idxs D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
  have hAgg := excised_fan_global_agg D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE P idx0
  have hSssPerm := excisedCoreStep_sssFaces_perm D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
  have hPockets := excisedCoreStep_pocket_counts D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
  let coreSig (j : Fin CR.R) : K4ShellSig :=
    shellSigOfFan E (min (CR.ddsChain j).length 2) (fan (st j).idxCore).fanBnds
  have hCoreSigSpec (j : Fin CR.R) :
      (coreSig j).fanBlocks = (fan (st j).idxCore).fanBnds.length ∧
      (coreSig j).leafCount = (fan (st j).idxCore).fanPads.length ∧
      ((coreSig j).isLp = true ↔ (fan (st j).idxCore).fanPads.length = 1) ∧
      ((fan (st j).idxCore).fanPads.length = 0 →
        (coreSig j).isLp = false ∧ (coreSig j).g = (fan (st j).idxCore).fanBnds.length) := by
    refine shellSigOfFan_spec E (min (CR.ddsChain j).length 2)
      (fan (st j).idxCore).fanBnds (fan (st j).idxCore).fanPads ?_ ?_
    · intro b; rw [(fan (st j).idxCore).mem_pads_iff, (fan (st j).idxCore).mem_bnds_iff]
      constructor
      · intro hp; refine ⟨Or.inr hp, ?_⟩
        cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hp ⊢
      · rintro ⟨⟨hNL, _⟩ | hp, hL⟩
        · rw [hNL] at hL; cases hL
        · exact hp
    · have hcard : (fan (st j).idxCore).fanPads.toFinset.card ≤ 1 := by
        have hsub : (fan (st j).idxCore).fanPads.toFinset ⊆
            Finset.univ.filter fun b : Fin cert.B0 => blockLeafParent (E.blocks b) = some (CR.core j) := by
          intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            (st j).idxCore_eq ▸ ((fan (st j).idxCore).mem_pads_iff b).mp (List.mem_toFinset.mp hb)⟩
        exact (Finset.card_le_card hsub).trans
          (hWF.leaf_per_site_le_one (CR.core j)
            (deepShellSites_subset_survivingShell E hWF.leaf4Cm4_wf (CR.core_mem_deepShell j)))
      rwa [List.toFinset_card_of_nodup (fan (st j).idxCore).pads_nodup] at hcard
  have hAllNL_of_a0 (ha0 : cert.a = 0) : ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := by
    intro b
    have h0 : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 0 :=
      hWF.leaf_count.trans ha0
    cases hL : isLeafBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hm : b ∈ Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hL⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty b hm).elim
  have hNoLeaf_of_a0 (ha0 : cert.a = 0) : E.excisedLeafSites = ∅ := by
    have hcard := excisedComplex_leaves_card_eq_leafBlocks E
    rw [hWF.leaf_count, ha0] at hcard
    exact Finset.card_eq_zero.mp hcard
  have hDddSubCentral : dddFaces D ⊆ patchCentralFaces E :=
    Finset.Subset.trans (by rw [deepFaces_eq_ddd_dds_dss]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      (deepFaces_subset_patchCentralFaces E hWF.leaf4Cm4_wf)
  have hPart := excised_surviving_face_partition D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
  have hDddSurv : dddFaces D ⊆ E.survivingFaces :=
    hDddSubCentral.trans (by rw [← hPart.2.2.2]; exact Finset.subset_union_left.trans Finset.subset_union_left)
  have hFlatMapAssoc {α β γ : Type} (l : List α) (g : α → List β) (f : β → List γ) :
      (l.flatMap g).flatMap f = l.flatMap fun x => (g x).flatMap f := by
    induction l with
    | nil => rfl
    | cons a rest ih => simp [List.flatMap_cons, ih]
  have hFlatMapStep {α : Type} (f : Fin P.size → List α) :
      ((List.finRange CR.R).flatMap fun j =>
        (List.finRange (st j).stepAdv).flatMap fun r => f ((finRotate P.size)^[r.val] (st j).idxCore)) =
      (List.finRange P.size).flatMap fun t => f (rotP t) := by
    have h1 : (((List.finRange CR.R).flatMap fun j =>
        (List.finRange (st j).stepAdv).map fun r => (finRotate P.size)^[r.val] (st j).idxCore).flatMap f) =
        (((List.finRange P.size).map rotP).flatMap f) :=
      congrArg (fun l => l.flatMap f) hGlob.1
    rw [hFlatMapAssoc (List.finRange CR.R) _ f, List.flatMap_map] at h1
    simpa only [List.flatMap_map] using h1
  -- Helper: `ssoList.Perm (patchSsoFaces P).toList`
  have hSsoPerm : ((List.finRange CR.R).flatMap fun j => (st j).ssoFaces).Perm (patchSsoFaces P).toList := by
    have hEq : ((List.finRange CR.R).flatMap fun j => (st j).ssoFaces) =
        (List.finRange P.size).map fun t => P.outsideFace (rotP t) := by
      have h1 : (((List.finRange CR.R).flatMap fun j =>
          (List.finRange (st j).stepAdv).map fun r => (finRotate P.size)^[r.val] (st j).idxCore).map P.outsideFace) =
          (((List.finRange P.size).map rotP).map P.outsideFace) :=
        congrArg (fun l => l.map P.outsideFace) hGlob.1
      rw [List.map_flatMap, List.map_map] at h1
      refine (List.flatMap_congr fun j _ => ?_).trans h1
      rw [(st j).ssoFaces_eq, List.map_map]; rfl
    rw [hEq]
    have hrotInj : Function.Injective rotP := by
      intro t1 t2 hEq'
      have hv := congrArg Fin.val hEq'
      simp only [rotP, finRotate_iterate_val] at hv
      have h1 := t1.isLt; have h2 := t2.isLt; have hi0 := idx0.isLt
      have hmod : (idx0.val + t1.val) % P.size = (idx0.val + t2.val) % P.size := hv
      apply Fin.ext
      by_cases c1 : idx0.val + t1.val < P.size <;> by_cases c2 : idx0.val + t2.val < P.size
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · rw [Nat.mod_eq_of_lt c1, show (idx0.val + t2.val) % P.size = idx0.val + t2.val - P.size by
          conv_lhs => rw [show idx0.val + t2.val = (idx0.val + t2.val - P.size) + P.size by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
      · rw [Nat.mod_eq_of_lt c2, show (idx0.val + t1.val) % P.size = idx0.val + t1.val - P.size by
          conv_lhs => rw [show idx0.val + t1.val = (idx0.val + t1.val - P.size) + P.size by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
      · rw [show (idx0.val + t1.val) % P.size = idx0.val + t1.val - P.size by
          conv_lhs => rw [show idx0.val + t1.val = (idx0.val + t1.val - P.size) + P.size by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
          show (idx0.val + t2.val) % P.size = idx0.val + t2.val - P.size by
          conv_lhs => rw [show idx0.val + t2.val = (idx0.val + t2.val - P.size) + P.size by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod; omega
    have hNd : ((List.finRange P.size).map fun t => P.outsideFace (rotP t)).Nodup :=
      (List.nodup_finRange P.size).map (fun _ _ h => hrotInj (patchOutsideFace_inj P h))
    refine (List.perm_ext_iff_of_nodup hNd (Finset.nodup_toList _)).mpr fun f => ?_
    rw [Finset.mem_toList, patchSsoFaces, Finset.mem_image]
    constructor
    · intro hf; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rotP t, Finset.mem_univ _, rfl⟩
    · rintro ⟨idx, _, rfl⟩
      have hPpos : 0 < P.size := Fin.pos idx
      let d : ℕ := (idx.val + P.size - idx0.val) % P.size
      refine List.mem_map.mpr ⟨⟨d, Nat.mod_lt _ hPpos⟩, List.mem_finRange _, ?_⟩
      congr 1; apply Fin.ext
      simp only [rotP, finRotate_iterate_val]
      have hi := idx.isLt; have hi0 := idx0.isLt
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : idx0.val + (idx.val + P.size - idx0.val) = idx.val + P.size := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hToListUnion {α : Type} [DecidableEq α] {s t : Finset α} (hd : Disjoint s t) :
      (s.toList ++ t.toList).Perm (s ∪ t).toList := by
    have hnd : (s.toList ++ t.toList).Nodup :=
      List.nodup_append.mpr ⟨Finset.nodup_toList s, Finset.nodup_toList t,
        fun x hx1 y hx2 hxy => Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx1)
          (hxy ▸ Finset.mem_toList.mp hx2)⟩
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x => ?_
    simp [Finset.mem_union]
  -- Assemble `faces_perm` by splitting each step's faces into 5 disjoint sets.
  have hFacesPerm :
      ((List.finRange CR.R).flatMap fun j =>
        (fan (st j).idxCore).fanFaces ++ CR.ddsChain j ++ (CR.dssFace j :: (st j).step.nonDssFaces)).Perm
      (E.survivingFaces \ dddFaces D).toList := by
    have hSplit :
        ((List.finRange CR.R).flatMap fun j =>
          (fan (st j).idxCore).fanFaces ++ CR.ddsChain j ++ (CR.dssFace j :: (st j).step.nonDssFaces)).Perm
        (((List.finRange CR.R).flatMap CR.ddsChain) ++
         ((List.finRange CR.R).map CR.dssFace) ++
         ((List.finRange CR.R).flatMap fun j => (st j).sssFaces) ++
         ((List.finRange CR.R).flatMap fun j => (st j).ssoFaces) ++
         ((List.finRange CR.R).flatMap fun j => (fan (st j).idxCore).fanFaces ++ (st j).stepFanFaces)) := by
      suffices ∀ l : List (Fin CR.R),
          (l.flatMap fun j =>
            (fan (st j).idxCore).fanFaces ++ CR.ddsChain j ++ (CR.dssFace j :: (st j).step.nonDssFaces)).Perm
          ((l.flatMap CR.ddsChain) ++ (l.map CR.dssFace) ++
           (l.flatMap fun j => (st j).sssFaces) ++ (l.flatMap fun j => (st j).ssoFaces) ++
           (l.flatMap fun j => (fan (st j).idxCore).fanFaces ++ (st j).stepFanFaces)) from
        this (List.finRange CR.R)
      intro l
      induction l with
      | nil => simp
      | cons j rest ih =>
        simp only [List.flatMap_cons, List.map_cons, (st j).nonDss_eq]
        have hstep :
            ((fan (st j).idxCore).fanFaces ++ CR.ddsChain j ++
              (CR.dssFace j :: ((st j).sssFaces ++ (st j).ssoFaces ++ (st j).stepFanFaces))).Perm
            (CR.ddsChain j ++ [CR.dssFace j] ++ (st j).sssFaces ++ (st j).ssoFaces ++
              ((fan (st j).idxCore).fanFaces ++ (st j).stepFanFaces)) := by
          rw [List.perm_iff_count]; intro f
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
        refine (hstep.append ih).trans ?_
        rw [List.perm_iff_count]; intro f
        simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have hFanPerm :
        ((List.finRange CR.R).flatMap fun j => (fan (st j).idxCore).fanFaces ++ (st j).stepFanFaces).Perm
        (backingFaces E hWF.no_surviving_ooo hWF.leaf4Cm4_wf).toList := by
      have hEq : ((List.finRange CR.R).flatMap fun j => (fan (st j).idxCore).fanFaces ++ (st j).stepFanFaces) =
          (List.finRange P.size).flatMap fun t => (fan (rotP t)).fanFaces := by
        rw [← hFlatMapStep (fun idx => (fan idx).fanFaces)]
        exact List.flatMap_congr fun j _ => (st j).stepFanFaces_eq
      rw [hEq]; exact hAgg.2.1
    have h5 := (((CR.dds_perm.append CR.dss_perm).append hSssPerm).append hSsoPerm).append hFanPerm
    refine (hSplit.trans h5).trans ?_
    have hDisjDdsDss : Disjoint (ddsFaces D) (dssFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hDeepSdiff : ddsFaces D ∪ dssFaces D = deepFaces D \ dddFaces D := by
      ext f
      simp only [Finset.mem_union, Finset.mem_sdiff, deepFaces_eq_ddd_dds_dss,
        dddFaces, ddsFaces, dssFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hDeepSubC := deepFaces_subset_patchCentralFaces E hWF.leaf4Cm4_wf
    have hDisjDeepRest : Disjoint (deepFaces D \ dddFaces D) (patchCentralFaces E \ deepFaces D) :=
      Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hCentralSdiff : (deepFaces D \ dddFaces D) ∪ (patchCentralFaces E \ deepFaces D) =
        patchCentralFaces E \ dddFaces D := by
      ext f; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hDeepSubC h1, h2⟩
        · exact ⟨h1, fun h3 => h2 (by rw [deepFaces_eq_ddd_dds_dss]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h3))⟩
      · rintro ⟨h1, h2⟩
        by_cases hD : f ∈ deepFaces D
        · exact Or.inl ⟨hD, h2⟩
        · exact Or.inr ⟨h1, hD⟩
    have hU1 : ((ddsFaces D).toList ++ (dssFaces D).toList).Perm (deepFaces D \ dddFaces D).toList := by
      rw [← hDeepSdiff]; exact hToListUnion hDisjDdsDss
    have hU2 : ((deepFaces D \ dddFaces D).toList ++ (patchCentralFaces E \ deepFaces D).toList).Perm
        (patchCentralFaces E \ dddFaces D).toList := by
      rw [← hCentralSdiff]; exact hToListUnion hDisjDeepRest
    have hU3 : ((patchCentralFaces E \ dddFaces D).toList ++ (patchSsoFaces P).toList).Perm
        ((patchCentralFaces E \ dddFaces D) ∪ patchSsoFaces P).toList :=
      hToListUnion (hPart.1.mono_left Finset.sdiff_subset)
    have hU4 : (((patchCentralFaces E \ dddFaces D) ∪ patchSsoFaces P).toList ++
        (backingFaces E hWF.no_surviving_ooo hWF.leaf4Cm4_wf).toList).Perm
        (((patchCentralFaces E \ dddFaces D) ∪ patchSsoFaces P) ∪
          backingFaces E hWF.no_surviving_ooo hWF.leaf4Cm4_wf).toList :=
      hToListUnion
        (Finset.disjoint_union_left.mpr ⟨hPart.2.1.mono_left Finset.sdiff_subset, hPart.2.2.1⟩)
    have hFinEq : ((patchCentralFaces E \ dddFaces D) ∪ patchSsoFaces P) ∪
        backingFaces E hWF.no_surviving_ooo hWF.leaf4Cm4_wf = E.survivingFaces \ dddFaces D := by
      rw [← hPart.2.2.2]
      ext f; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((⟨h1, hnd⟩ | h2) | h3)
        · exact ⟨Or.inl (Or.inl h1), hnd⟩
        · exact ⟨Or.inl (Or.inr h2), fun hd => Finset.disjoint_left.mp hPart.1 (hDddSubCentral hd) h2⟩
        · exact ⟨Or.inr h3, fun hd => Finset.disjoint_left.mp hPart.2.1 (hDddSubCentral hd) h3⟩
      · rintro ⟨(h1 | h2) | h3, hnd⟩
        · exact Or.inl (Or.inl ⟨h1, hnd⟩)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    rw [← hFinEq]
    exact ((((hU1.append_right _).trans hU2).append_right _).trans hU3).append_right _ |>.trans hU4
  exact
    ⟨{ R := CR.R
       hR_pos := by omega
       core := CR.core
       core_surv := fun j => deepShellSites_subset_survivingShell E hWF.leaf4Cm4_wf (CR.core_mem_deepShell j)
       core_sig := coreSig
       deepLeft := CR.deepLeft
       deepRight := CR.deepRight
       deepLeft_mem := CR.deepLeft_mem
       deepRight_mem := CR.deepRight_mem
       deep_chained := CR.deep_chained
       ddsChain := CR.ddsChain
       ddsVerts := CR.ddsVerts
       ddsVerts_len := CR.ddsVerts_len
       ddsVerts_mem := CR.ddsVerts_mem
       ddsVerts_head := CR.ddsVerts_head
       ddsVerts_last := CR.ddsVerts_last
       ddsChain_face_verts := CR.ddsChain_face_verts
       core_xb_eq := fun j => shellSigOfFan_xb E _ _
       dds_perm := CR.dds_perm
       dssFace := CR.dssFace
       dssFace_verts := CR.dssFace_verts
       dss_perm := CR.dss_perm
       coreFanFaces := fun j => (fan (st j).idxCore).fanFaces
       coreFanBnds := fun j => (fan (st j).idxCore).fanBnds
       coreFanPads := fun j => (fan (st j).idxCore).fanPads
       coreFanBnds_len := fun j => (hCoreSigSpec j).1.symm
       coreFanPads_len := fun j => (hCoreSigSpec j).2.1.symm
       step := fun j => (st j).step
       step_len_ok := fun j => by
         cases hst : (st j).step with
         | directSSO _ => trivial
         | singlePocket tip tipSig fSss fL fR fF fB fP =>
           obtain ⟨_, _, hb, hp, _, hNL, _⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
           exact ⟨hb, hp, fun ha0 => hNL (hAllNL_of_a0 ha0)⟩
         | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
           obtain ⟨_, _, hb, _⟩ := (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
           exact hb
       core_lp_guard := fun ha0 j => by
         have hp0 : (fan (st j).idxCore).fanPads.length = 0 := by
           cases hp : (fan (st j).idxCore).fanPads with
           | nil => rfl
           | cons blk _ =>
             have hpar := ((fan (st j).idxCore).mem_pads_iff blk).mp (hp ▸ List.mem_cons_self)
             have hNL := hAllNL_of_a0 ha0 blk
             cases hblk : E.blocks blk <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
         exact ((hCoreSigSpec j).2.2.2 hp0).1
       ddd_surv := hDddSurv
       shell_perm := hGlob.2
       sCount := survivingSinglePocketCount D E
       c2Count := survivingDoublePocketCount D E
       singlePocket_count_eq := hPockets.1
       doublePocket_count_eq := hPockets.2
       faces_perm := hFacesPerm
       bnds_start := b0
       bnds_cyclic := by
         have hEq : ((List.finRange CR.R).flatMap fun j =>
             (fan (st j).idxCore).fanBnds ++ (st j).step.fanBnds) =
             (List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds := by
           rw [← hFlatMapStep (fun idx => (fan idx).fanBnds)]
           exact List.flatMap_congr fun j _ => (st j).fanBnds_eq
         rw [hEq]; exact hAgg.1
       pads_perm := by
         have hEq : ((List.finRange CR.R).flatMap fun j =>
             (fan (st j).idxCore).fanPads ++ (st j).step.fanPads) =
             (List.finRange P.size).flatMap fun t => (fan (rotP t)).fanPads := by
           rw [← hFlatMapStep (fun idx => (fan idx).fanPads)]
           exact List.flatMap_congr fun j _ => (st j).fanPads_eq
         rw [hEq]; exact hAgg.2.2
       ear1_blocks_count := hWF.ear1_count
       quad2_blocks_count := hWF.quad2_count
       leaf_blocks_count := hWF.leaf_count
       deep_euler := by
         have hde := deep_euler_of_connected D hT hConn
         by_cases hd1 : cert.d = 1
         · exact Or.inl hd1
         · right
           have hd2 : 2 ≤ deepCount D := by have := hG.d_pos; rw [hMatch.d_eq]; omega
           exact ⟨hde.1, hde.2 hd2⟩
       no00_guard := fun hno00 j _ ⟨hLp1, hLp2, hXb1, hXb2, hg1, hg2⟩ => by
         have hfd0 (k : Fin CR.R) (hlp : (coreSig k).isLp = false) (hg0 : (coreSig k).g = 0) :
             CR.core k ∈ zeroFanSites D := by
           have hp0 : (fan (st k).idxCore).fanPads.length = 0 := by
             by_contra hne
             have hle1 : (fan (st k).idxCore).fanPads.length ≤ 1 := by
               have hc : (fan (st k).idxCore).fanPads.toFinset.card ≤ 1 := by
                 have hsub : (fan (st k).idxCore).fanPads.toFinset ⊆
                     Finset.univ.filter fun b : Fin cert.B0 => blockLeafParent (E.blocks b) = some (CR.core k) := by
                   intro b hb
                   exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
                     (st k).idxCore_eq ▸ ((fan (st k).idxCore).mem_pads_iff b).mp (List.mem_toFinset.mp hb)⟩
                 exact (Finset.card_le_card hsub).trans
                   (hWF.leaf_per_site_le_one (CR.core k)
                     (deepShellSites_subset_survivingShell E hWF.leaf4Cm4_wf (CR.core_mem_deepShell k)))
               rwa [List.toFinset_card_of_nodup (fan (st k).idxCore).pads_nodup] at hc
             have h1 : (fan (st k).idxCore).fanPads.length = 1 := by omega
             have hT := (hCoreSigSpec k).2.2.1.mpr h1
             rw [hlp] at hT; cases hT
           have hb0 : (fan (st k).idxCore).fanBnds.length = 0 := by
             rw [← ((hCoreSigSpec k).2.2.2 hp0).2]; exact hg0
           have hf0 : (fan (st k).idxCore).fanFaces.length = 0 := by
             have := (fan (st k).idxCore).bnds_len_eq; omega
           have hfd := (fan (st k).idxCore).fanDegree_le_faces
           rw [(st k).idxCore_eq, hf0] at hfd
           exact Finset.mem_filter.mpr ⟨CR.core_mem_shell k, by omega⟩
         have hdd1 (k : Fin CR.R) (hxb0 : (coreSig k).xb = 0) : deepDegree D (CR.core k) = 1 := by
           have hxbEq : (coreSig k).xb = min (CR.ddsChain k).length 2 := shellSigOfFan_xb E _ _
           rw [hxbEq] at hxb0
           have hc0 : (CR.ddsChain k).length = 0 := by omega
           have := CR.ddsChain_len_eq k; omega
         exact hNo00 hno00 (CR.core j) (CR.core (finRotate CR.R j))
           (hfd0 j hLp1 hg1) (hfd0 (finRotate CR.R j) hLp2 hg2)
           (CR.core_adj_next j).1 (CR.core_adj_next j) (hdd1 j hXb1) (hdd1 (finRotate CR.R j) hXb2)
       gThr_surv := fun hgPos => by
         have hExIdx : ∃ idx : Fin P.size, cert.gThrPrice ≤ (fan idx).fanBnds.length := by
           by_cases hg1 : cert.gThrPrice = 1
           · rw [hg1]
             by_contra hAll0
             push Not at hAll0
             have hNil : ∀ t : Fin P.size, (fan (rotP t)).fanBnds = [] := fun t =>
               List.eq_nil_of_length_eq_zero (by have := hAll0 (rotP t); omega)
             have hEmpty : ((List.finRange P.size).flatMap fun t => (fan (rotP t)).fanBnds) = [] :=
               List.flatMap_eq_nil_iff.mpr fun t _ => hNil t
             have hLen := congrArg List.length hAgg.1
             rw [hEmpty, List.length_nil, List.length_map, List.length_finRange] at hLen
             have h3 := excisedComplex_three_le_B0 E
             omega
           · have hg2 : 2 ≤ cert.gThrPrice := by omega
             by_cases ha0 : cert.a = 0
             · have hNoLeaf := hNoLeaf_of_a0 ha0
               rcases hGThr hgPos with ⟨s, hsS, hfd⟩ | ⟨_, s, hsS, hdeg⟩
               · have hsSurv : s ∈ E.survivingShell :=
                   (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).1.symm ▸ hsS
                 let idx := patchIdxOf P hsSurv
                 have hvf : P.vertex idx = s := patchVertex_patchIdxOf P hsSurv
                 have h1 := (fan idx).fanDegree_le_faces
                 have h2 := (fan idx).bnds_len_eq
                 rw [hvf] at h1
                 exact ⟨idx, by omega⟩
               · have hsSurv : s ∈ E.survivingShell :=
                   (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).1.symm ▸ hsS
                 let idx := patchIdxOf P hsSurv
                 have hvf : P.vertex idx = s := patchVertex_patchIdxOf P hsSurv
                 have hExcEq : excisedInteriorSites E = D.interiorSites := by
                   rw [excisedInteriorSites_eq_sdiff, hNoLeaf, Finset.sdiff_empty]
                 have hPads0 : (fan idx).fanPads.length = 0 := by
                   cases hp : (fan idx).fanPads with
                   | nil => rfl
                   | cons blk _ =>
                     have hpar := ((fan idx).mem_pads_iff blk).mp (hp ▸ List.mem_cons_self)
                     have hNL := hAllNL_of_a0 ha0 blk
                     cases hblk : E.blocks blk <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
                 have hDegEq := (fan idx).deg_eq
                 rw [hvf, hExcEq, hPads0] at hDegEq
                 exact ⟨idx, by omega⟩
             · obtain ⟨s, hsSurv, hfd⟩ := hWF.a_pos_gThr_surv ha0 hg2
               let idx := patchIdxOf P hsSurv
               have hvf : P.vertex idx = s := patchVertex_patchIdxOf P hsSurv
               have h1 := (fan idx).fanDegree_le_faces
               have h2 := (fan idx).bnds_len_eq
               rw [hvf] at h1
               exact ⟨idx, by omega⟩
         obtain ⟨idx, hle⟩ := hExIdx
         set s := P.vertex idx
         have hsSurv : s ∈ E.survivingShell := by
           rw [← excisedInteriorSites_inter_shell E, ← P.vertex_image]
           exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
         have hsMem : s ∈ (List.finRange CR.R).flatMap fun j => CR.core j :: (st j).step.shellSites :=
           hGlob.2.mem_iff.mpr (Finset.mem_toList.mpr hsSurv)
         obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hsMem
         refine ⟨j, ?_⟩
         rcases (st j).fan_bounds_ok s hsj idx rfl with
           ⟨_, hgEq⟩ | ⟨tipSig, fSss, fL, fR, fF, fB, fP, hst, hgEq⟩ |
           ⟨orient, sT, sM, gT, gM, hgT, f1, f2, s1, s2, s3, fF, fB, hst, hOrG⟩
         · left; rw [(hCoreSigSpec j).1, ← hgEq]; exact hle
         · right; rw [hst]; simp only [K4CorridorStep.triggersG, decide_eq_true_eq]
           exact ⟨hgPos, by rw [← hgEq]; exact hle⟩
         · right; rw [hst]; simp only [K4CorridorStep.triggersG, decide_eq_true_eq]
           refine ⟨hgPos, ?_⟩
           rcases hOrG with ⟨_, hgEq⟩ | ⟨_, hgEq⟩
           · exact Or.inl (by rw [← hgEq]; exact hle)
           · exact Or.inr (by rw [← hgEq]; exact hle) },
     { core_faces_len := fun j => by
         dsimp only
         have hb := (fan (st j).idxCore).bnds_len_eq
         have h1 := (hCoreSigSpec j).1
         have h2 := (hCoreSigSpec j).2.1
         omega
       step_faces_len := fun j => by
         dsimp only
         cases hst : (st j).step with
         | directSSO _ => trivial
         | singlePocket tip tipSig fSss fL fR fF fB fP =>
           exact ((st j).single_shell_spec _ _ _ _ _ _ _ _ hst).2.2.2.2.1
         | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
           exact ((st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst).2.2.2.1 }⟩

/-- Backward-compatible wrapper around `k4CorridorDecomp_of_excised_withLengths_gThr`
for callers holding raw `K4PocketAndFanGuards D cert`. -/
def k4CorridorDecomp_of_excised_withLengths
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    { CD : K4CorridorDecomp D cert E // K4CorridorFaceLengths D cert E CD } :=
  k4CorridorDecomp_of_excised_withLengths_gThr D hT hchk hMatch E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF hNoP3 hNo00

/-- **Unconditional Cyclic Corridor Decomposition (`k4CorridorDecomp_of_excised`)**:
extracts a complete `K4AutomatonSpec.K4CorridorDecomp D cert E` directly from
raw `D`, `hT`, `hchk`, `hMatch`, `E`, `hGuards`, `hConn`, `hCoreE`, `hWF`,
`hNoP3`, and `hNo00`. -/
def k4CorridorDecomp_of_excised
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    K4CorridorDecomp D cert E :=
  (k4CorridorDecomp_of_excised_withLengths D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00).val

/-- Exact outer-fan face-list length invariants for `k4CorridorDecomp_of_excised`. -/
theorem k4CorridorDecomp_of_excised_faceLengths
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    K4CorridorFaceLengths D cert E
      (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00) :=
  (k4CorridorDecomp_of_excised_withLengths D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00).property

/-- Exact surviving pocket-count projections of `k4CorridorDecomp_of_excised`. -/
theorem k4CorridorDecomp_of_excised_counts
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00).sCount =
      survivingSinglePocketCount D E ∧
    (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00).c2Count =
      survivingDoublePocketCount D E := by
  dsimp only [k4CorridorDecomp_of_excised, k4CorridorDecomp_of_excised_withLengths,
    k4CorridorDecomp_of_excised_withLengths_gThr]
  exact ⟨rfl, rfl⟩

/-- Branch-1 (`noLeaf`) bridge from raw `K4PocketAndFanGuards` to
`K4ExcisedPocketGuards` via `K4PocketReduction.noLeaf`. -/
theorem k4ExcisedPocketGuards_of_noLeaf
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {B0 : ℕ} {E : K4ExcisedComplex D B0}
    (hMatch : MatchesK4Family D cert)
    (hGuards : K4PocketAndFanGuards D cert)
    (hNoLeaf : E.excisedLeafSites = ∅)
    (ha0 : cert.a = 0) :
    K4ExcisedPocketGuards D E cert := by
  have h := survivingPocketCounts_eq_of_noLeaf E hNoLeaf
  exact (hGuards.toAt hMatch ha0).castCounts h.2.2.1 h.2.2.2

/-- Specialization of `k4CorridorDecomp_of_excised` to any `cert.a = 0` excised
complex (takes raw `CoreBlockCover D` instead of `ExcisedCoreBlockCover`, and
discharges all `a ≠ 0` / leaf-cut obligations automatically!). -/
def k4CorridorDecomp_of_excised_a0
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (ha0 : cert.a = 0)
    (E : K4ExcisedComplex D cert.B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hE1 : (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true).card = cert.e1)
    (hE2 : (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card = cert.e2)
    (hLeaf0 : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCore : CoreBlockCover D)
    (hNoP3 : ∀ v ∈ pureShellSites D, (neighbors D.center v ∩ pureShellSites D).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    K4CorridorDecomp D cert E := by
  have hWF : K4ExcisedWellFormed D cert E :=
    K4ExcisedWellFormed.ofA0 ha0 hNoOOO hE1 hE2 hLeaf0
  have hNoLeaf : E.excisedLeafSites = ∅ := by
    have hcard := excisedComplex_leaves_card_eq_leafBlocks E
    rw [hLeaf0] at hcard; exact Finset.card_eq_zero.mp hcard
  have hPureEq : survivingPureShell D E = pureShellSites D :=
    (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).2.1
  exact k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn
    (ExcisedCoreBlockCover.ofCoreBlockCover (E := E) hCore hNoLeaf)
    hWF (hPureEq.symm ▸ hNoP3) hNo00

theorem cleanExcisedComplex_excisedLeafSites_empty
    (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ} (hB0 : B0 = D.B) :
    (hB0.symm ▸ cleanExcisedComplex D : K4ExcisedComplex D B0).excisedLeafSites = ∅ := by
  subst hB0
  ext x
  simp [cleanExcisedComplex, K4ExcisedComplex.excisedLeafSites, K4ExcisionBlock.excisedLeaves]

/-- Specialization of `k4CorridorDecomp_of_excised` to the clean boundary regime
(`oooBoundaryEdges D = ∅`, `e1 = e2 = a = 0`, `B0 = D.B`). -/
def k4CorridorDecomp_of_clean
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (hClean : oooBoundaryEdges D = ∅)
    (hB0 : cert.B0 = D.B) (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) (ha0 : cert.a = 0)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCore : CoreBlockCover D)
    (hNoP3 : ∀ v ∈ pureShellSites D, (neighbors D.center v ∩ pureShellSites D).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    K4CorridorDecomp D cert (hB0.symm ▸ cleanExcisedComplex D) := by
  let E : K4ExcisedComplex D cert.B0 := hB0.symm ▸ cleanExcisedComplex D
  have hWF : K4ExcisedWellFormed D cert E :=
    K4ExcisedWellFormed.ofClean D hT hCore hClean hB0 he1 he2 ha0
  have hNoLeaf : E.excisedLeafSites = ∅ := cleanExcisedComplex_excisedLeafSites_empty D hB0
  have hPureEq : survivingPureShell D E = pureShellSites D :=
    (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).2.1
  exact k4CorridorDecomp_of_excised D hT hchk hMatch E
    hGuards hConn (ExcisedCoreBlockCover.ofCoreBlockCover (E := E) hCore hNoLeaf)
    hWF (hPureEq.symm ▸ hNoP3) hNo00

/-! ## Section 4: Finite Fan Bounds, Certified K2 Slot Alignment & Master K4 Exclusion -/

/-! ### 4A. Unconditional Finite Fan-Block Bounds on `K4CorridorDecomp` -/

private theorem list_length_le_flatMap_length {α β : Type} {l : List α} {f : α → List β}
    {x : α} (hx : x ∈ l) : (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · have := ih hrest; omega

/-- Total outer-fan boundary block sum across all core sites and corridor steps
equals `cert.B0`. -/
theorem k4CorridorDecomp_total_fanBlocks_eq_B0
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) :
    ((List.finRange CD.R).map fun j =>
      (CD.core_sig j).fanBlocks + (CD.step j).fanBnds.length).sum = cert.B0 := by
  have hlen := congrArg List.length CD.bnds_cyclic
  rw [List.length_flatMap, List.length_map, List.length_finRange] at hlen
  refine (congrArg List.sum ?_).trans hlen
  refine List.map_congr_left fun j _ => ?_
  rw [List.length_append, CD.coreFanBnds_len j]

/-- Unconditional finite outer-fan upper bounds `(core_sig j).fanBlocks ≤ cert.B0`,
`tipSig.fanBlocks ≤ cert.B0`, and `gT + gM ≤ cert.B0` directly from `CD.bnds_cyclic`. -/
theorem k4CorridorDecomp_fanBlocks_le_B0
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) :
    (∀ j : Fin CD.R, (CD.core_sig j).fanBlocks + (CD.step j).fanBnds.length ≤ cert.B0) ∧
    (∀ j : Fin CD.R, (CD.core_sig j).fanBlocks ≤ cert.B0) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .directSSO _ => True
      | .singlePocket _ tipSig .. => tipSig.fanBlocks ≤ cert.B0
      | .doublePocket _ _ _ gT gM .. => gT + gM ≤ cert.B0) := by
  have hstepLe : ∀ j : Fin CD.R,
      (CD.core_sig j).fanBlocks + (CD.step j).fanBnds.length ≤ cert.B0 := by
    intro j
    have h1 := list_length_le_flatMap_length
      (f := fun k : Fin CD.R => CD.coreFanBnds k ++ (CD.step k).fanBnds) (List.mem_finRange j)
    rw [CD.bnds_cyclic, List.length_map, List.length_finRange,
      List.length_append, CD.coreFanBnds_len j] at h1
    exact h1
  refine ⟨hstepLe, fun j => by have := hstepLe j; omega, fun j => ?_⟩
  have hok := CD.step_len_ok j
  have hle := hstepLe j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket tip tipSig fSss fL fR fF fB fP =>
    rw [hst] at hok hle
    simp only [K4CorridorStep.fanBnds] at hle
    omega
  | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
    rw [hst] at hok hle
    simp only [K4CorridorStep.fanBnds] at hle
    omega

/-! ### 4B. Association-List Lookup & Sorted `DDD` Triple-Uniqueness Helpers -/

/-- Pure linear lookup on an association list `List (α × Nat)`. -/
def lookupZip {α : Type} [DecidableEq α] (k : α) : List (α × Nat) → Option Nat
  | [] => none
  | (a, v) :: rest => if k = a then some v else lookupZip k rest

theorem mem_left_of_mem_zip {α β : Type} {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : (a, b) ∈ l1.zip l2) : a ∈ l1 := by
  induction l1 generalizing l2 with
  | nil => simp at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

theorem mem_zip_getElem {α β : Type} (l1 : List α) (l2 : List β)
    (hlen : l1.length = l2.length) (r : Nat) (hr : r < l1.length) :
    (l1[r]'hr, l2[r]'(hlen ▸ hr)) ∈ l1.zip l2 := by
  induction l1 generalizing l2 r with
  | nil => simp at hr
  | cons a xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b ys =>
      cases r with
      | zero => simp
      | succ k =>
        simp only [List.zip_cons_cons, List.getElem_cons_succ]
        exact List.mem_cons_of_mem _ (ih ys (by simpa using hlen) k (by simpa using hr))

theorem lookupZip_mem_of_nodup {α : Type} [DecidableEq α] {ks : List α} {vs : List Nat}
    (hnd : ks.Nodup) (hlen : ks.length = vs.length) {k : α} {v : Nat}
    (hmem : (k, v) ∈ ks.zip vs) :
    lookupZip k (ks.zip vs) = some v := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a ks' ih =>
    cases vs with
    | nil => simp at hlen
    | cons w vs' =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [List.zip_cons_cons, lookupZip]
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · simp
      · have hne : k ≠ a := fun hEq => hnd.1 (hEq ▸ mem_left_of_mem_zip hrest)
        simp only [hne, ↓reduceIte]
        exact ih hnd.2 (by simpa using hlen) hrest

theorem lookupZip_sublist_map_eq {α : Type} [DecidableEq α]
    {allKs subKs : List α} {allVs subVs : List Nat}
    (hnd : allKs.Nodup) (hallLen : allKs.length = allVs.length)
    (hsubLen : subKs.length = subVs.length)
    (hsub : ∀ p ∈ subKs.zip subVs, p ∈ allKs.zip allVs) :
    subKs.map (fun k => (lookupZip k (allKs.zip allVs)).getD 0) = subVs := by
  induction subKs generalizing subVs with
  | nil => cases subVs <;> simp_all
  | cons k ks ih =>
    cases subVs with
    | nil => simp at hsubLen
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (by simpa using hsubLen) (fun p hp => hsub p (by simp [hp]))⟩
      rw [lookupZip_mem_of_nodup hnd hallLen (hsub (k, v) (by simp))]
      rfl

theorem zip_append_of_len_eq {α β : Type} {a1 a2 : List α} {b1 b2 : List β}
    (h : a1.length = b1.length) :
    (a1 ++ a2).zip (b1 ++ b2) = a1.zip b1 ++ a2.zip b2 := by
  induction a1 generalizing b1 with
  | nil => cases b1 <;> simp_all
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, List.zip_cons_cons, List.cons.injEq, true_and]
      exact ih (by simpa using h)

theorem zip_flatMap_of_len_eq {α β γ : Type} (l : List α)
    (f : α → List β) (g : α → List γ)
    (hlen : ∀ x ∈ l, (f x).length = (g x).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun x => (f x).zip (g x) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [zip_append_of_len_eq (hlen a List.mem_cons_self),
      ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]

/-- Any two sorted labelings of a 3-element vertex set produce identical sorted
`τ`-indices. -/
theorem ddd_sorted_tau_unique {α : Type} [DecidableEq α] (τ : α → Nat)
    {v0 v1 v2 w0 w1 w2 : α}
    (hv01 : v0 ≠ v1) (hv12 : v1 ≠ v2) (hv20 : v2 ≠ v0)
    (hset : ({v0, v1, v2} : Finset α) = {w0, w1, w2})
    (hv : τ v0 ≤ τ v1 ∧ τ v1 ≤ τ v2) (hw : τ w0 ≤ τ w1 ∧ τ w1 ≤ τ w2) :
    τ v0 = τ w0 ∧ τ v1 = τ w1 ∧ τ v2 = τ w2 := by
  have hmem (x : α) (hx : x ∈ ({v0, v1, v2} : Finset α)) : x = w0 ∨ x = w1 ∨ x = w2 := by
    rw [hset] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have h0 := hmem v0 (by simp)
  have h1 := hmem v1 (by simp)
  have h2 := hmem v2 (by simp)
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  all_goals first
    | exact (hv01 rfl).elim | exact (hv12 rfl).elim | exact (hv20 rfl).elim
    | omega

/-! ### 4C. Schema-Driven Slot Indexing, Deep-Core Tuple & K2 Compatibility -/

/-- Exact slot-list length compatibility between schema `S` and corridor
decomposition `CD` (pure combinatorial property of `S`'s `a1Slots`, `a3EarSlots`,
and `a3Ear2Slots`). -/
structure K4SchemaSlotLengths (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema)
    (CD : K4CorridorDecomp D cert E) : Prop where
  a1_len : ∀ j : Fin CD.R,
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let (fIdxs, bIdxs, pIdxs) := S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR
    fIdxs.length = (CD.coreFanFaces j).length ∧
    bIdxs.length = (CD.coreFanBnds j).length ∧
    pIdxs.length = (CD.coreFanPads j).length
  step_len : ∀ j : Fin CD.R,
    let s1 := CD.core_sig j
    let s2 := CD.core_sig (finRotate CD.R j)
    let tau := P.tauOf (CD.deepRight j)
    let pL := cutPairAt E (CD.stepStartPos j)
    let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    match CD.step j with
    | .directSSO _ => True
    | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs, pIdxs) := S.a3EarSlots s1 s2 tau tipSig ck pL pR
        fIdxs.length = (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).length ∧
        bIdxs.length = fanB.length ∧
        pIdxs.length = fanP.length
    | .doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs) := S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR
        fIdxs.length = (CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).length ∧
        bIdxs.length = fanB.length

/-- Exact rational shell angle-price alignment between `P.pShell` and `S` on
every core-ring site and pocket site of `CD`. -/
structure K4PShellAligned (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema)
    (CD : K4CorridorDecomp D cert E) : Prop where
  pShell_core_eq : ∀ j : Fin CD.R,
    P.pShell (CD.core j) = (S.pShellNum (CD.core_sig j) : ℝ) / (cert.den : ℝ)
  pShell_step_eq : ∀ j : Fin CD.R, match CD.step j with
    | .directSSO _ => True
    | .singlePocket tip tipSig .. =>
        P.pShell tip = (S.pTipNum tipSig : ℝ) / (cert.den : ℝ)
    | .doublePocket orient sT sM gT gM .. =>
        P.pShell sT + P.pShell sM = (S.pEar2Num orient gT gM : ℝ) / (cert.den : ℝ)

def schemaCoreFaceVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  let pL := cutPairAt E (CD.coreStartPos j)
  let pR := cutPairAt E (CD.stepStartPos j)
  (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1

def schemaDdsFaceVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  (List.finRange (CD.ddsChain j).length).map fun r =>
    let stage : Nat :=
      if (CD.ddsChain j).length = 1 then 0
      else if r.val = 0 then 1
      else if r.val + 1 = (CD.ddsChain j).length then 3
      else 2
    let ta := P.tauOf ((CD.ddsVerts j)[r.val]'(by rw [CD.ddsVerts_len j]; omega))
    let tb := P.tauOf ((CD.ddsVerts j)[r.val + 1]'(by rw [CD.ddsVerts_len j]; omega))
    S.ddsSlot (CD.core_sig j) stage ta tb

def schemaStepFaceVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  match CD.step j with
  | .directSSO _ =>
      let (fDss, fSsoS) := S.a3Slots s1 s2 tau
      [fDss, fSsoS]
  | .singlePocket _ tipSig _ _ _ _ fanB _ =>
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      (S.a3EarSlots s1 s2 tau tipSig ck pL pR).1
  | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1

def schemaAllNonDddFaceKeys {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) : List D.Face :=
  (List.finRange CD.R).flatMap fun j =>
    CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces)

def schemaAllNonDddFaceVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) : List Nat :=
  (List.finRange CD.R).flatMap fun j =>
    schemaCoreFaceVals CD S j ++ schemaDdsFaceVals CD P S j ++ schemaStepFaceVals CD P S j

/-- Canonical schema-driven face-slot index map on `D.Face`: assigns sorted
`S.dddSlot` on `dddFaces D` and exact corridor-step lookup on every non-`DDD`
surviving face. -/
def schemaFaceIdxOf {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (f : D.Face) : Nat :=
  if hf : f ∈ dddFaces D then
    let h := dddFace_sorted_tau_triple P hf
    let v0 := h.choose
    let v1 := h.choose_spec.choose
    let v2 := h.choose_spec.choose_spec.choose
    S.dddSlot (P.tauOf v0) (P.tauOf v1) (P.tauOf v2)
  else
    (lookupZip f ((schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S))).getD 0

def schemaCoreBndVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  let pL := cutPairAt E (CD.coreStartPos j)
  let pR := cutPairAt E (CD.stepStartPos j)
  (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.1

def schemaStepBndVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  match CD.step j with
  | .directSSO _ => []
  | .singlePocket _ tipSig _ _ _ _ fanB _ =>
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.1
  | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2

def schemaAllBndKeys {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) : List (Fin cert.B0) :=
  (List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds

def schemaAllBndVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) : List Nat :=
  (List.finRange CD.R).flatMap fun j => schemaCoreBndVals CD S j ++ schemaStepBndVals CD P S j

/-- Canonical schema-driven boundary-slot index map on `Fin cert.B0`. -/
def schemaBndIdxOf {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (i : Fin cert.B0) : Nat :=
  (lookupZip i ((schemaAllBndKeys CD).zip (schemaAllBndVals CD P S))).getD 0

def schemaCorePadVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  let pL := cutPairAt E (CD.coreStartPos j)
  let pR := cutPairAt E (CD.stepStartPos j)
  (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.2

def schemaStepPadVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (j : Fin CD.R) : List Nat :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  match CD.step j with
  | .directSSO _ => []
  | .singlePocket _ tipSig _ _ _ _ fanB _ =>
      let ck := fanB.map fun i => blockCutKind (E.blocks i)
      (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.2
  | .doublePocket .. => []

def schemaAllPadKeys {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) : List (Fin cert.B0) :=
  (List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads

def schemaAllPadVals {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) : List Nat :=
  (List.finRange CD.R).flatMap fun j => schemaCorePadVals CD S j ++ schemaStepPadVals CD P S j

/-- Canonical schema-driven virtual-pad slot index map on `Fin cert.B0`. -/
def schemaPadIdxOf {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (P : K4DualPriceData D cert) (S : K4AutomatonSchema) (i : Fin cert.B0) : Nat :=
  (lookupZip i ((schemaAllPadKeys CD).zip (schemaAllPadVals CD P S))).getD 0

/-- Canonical integer deep-core tuple derived from `CD.deep_euler` whenever
`cert.useIntCore = true` (and `none` otherwise). -/
def coreTupleOptOf
    (D : RadialStrictVoronoiCover 30 radius) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4) : Option IntCoreTuple :=
  if hIC : cert.useIntCore = true then
    let hG := checkK4Slice_full_guards hchk
    let hdNe1 : cert.d ≠ 1 := fun hd1 => by
      have := (hG.d1_guard hd1).2.2.1; rw [hIC] at this; cases this
    let hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 := by
      have h1 := hG.d_pos; have h4 := hIntCoreD hIC; rw [hMatch.d_eq]; omega
    let hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card :=
      (CD.deep_euler.resolve_left hdNe1).1
    some (coreTupleOfEuler D hd hEuler)
  else
    none

/-- Canonical integer deep-core tuple derived directly from `DeepGraphConnected D`
(independent of `CD`!). -/
def coreTupleOptOfConnected
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (hConn : DeepGraphConnected D)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4) : Option IntCoreTuple :=
  if hIC : cert.useIntCore = true then
    let hG := checkK4Slice_full_guards hchk
    let hdNe1 : cert.d ≠ 1 := fun hd1 => by
      have := (hG.d1_guard hd1).2.2.1; rw [hIC] at this; cases this
    let hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 := by
      have h1 := hG.d_pos; have h4 := hIntCoreD hIC; rw [hMatch.d_eq]; omega
    let hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card :=
      (deep_euler_of_connected D hT hConn).1
    some (coreTupleOfEuler D hd hEuler)
  else
    none

theorem coreTupleOptOf_eq_connected
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hConn : DeepGraphConnected D)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4) :
    coreTupleOptOf D hchk hMatch CD hIntCoreD =
      coreTupleOptOfConnected D hT hchk hMatch hConn hIntCoreD := by
  unfold coreTupleOptOf coreTupleOptOfConnected
  by_cases hIC : cert.useIntCore = true <;> simp [hIC]

/-- Physical K2-box-oracle spec compatibility bundle at the canonical schema
indices `(schemaFaceIdxOf CD P S, schemaBndIdxOf CD P S, schemaPadIdxOf CD P S)`,
matching the exact inputs of `Oracles.OracleAdapter.k4CertifiedSlotOracle_of_cover`. -/
structure K4SchemaK2Compat (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E) where
  faceIdx_lt : ∀ f ∈ E.survivingFaces, schemaFaceIdxOf CD P S f < cert.faceBounds.size
  faceAlign : ∀ f ∈ E.survivingFaces,
    FaceVertexAlignment D (buildK4GlobalDualWeights D cert P) f
      (O.faceSpec (schemaFaceIdxOf CD P S f))
  bndIdx_lt : ∀ i : Fin cert.B0, schemaBndIdxOf CD P S i < cert.bndBounds.size
  bndCompat : ∀ i : Fin cert.B0,
    BlockBoundarySpecCompat (E.blocks i) (O.bndSpec (schemaBndIdxOf CD P S i))
  bndAlign : ∀ i : Fin cert.B0,
    BoundaryWeightAlignment D (buildK4GlobalDualWeights D cert P)
      (E.blocks i).startIdx (E.blocks i).stepLen
      (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i)
      (O.bndSpec (schemaBndIdxOf CD P S i))
  padIdx_lt : ∀ i ∈ excisedLeafPadBlocks E, schemaPadIdxOf CD P S i < cert.padBounds.size
  padMatch : ∀ i ∈ excisedLeafPadBlocks E,
    blockPadParamsOpt (E.blocks i) = some (O.padParams (schemaPadIdxOf CD P S i))

/-! ### 4D. `k4CertifiedSlotOracle_of_schema` & `k4OracleSlotAlignment_of_certifiedK2` -/

/-- Canonical `K4CertifiedSlotOracle` produced by instantiating
`Oracles.OracleAdapter.k4CertifiedSlotOracle_of_cover` at the schema-driven slot maps. -/
def k4CertifiedSlotOracle_of_schema
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E)
    (hK2 : K4SchemaK2Compat D E P O S CD) :
    K4CertifiedSlotOracle D cert E P :=
  k4CertifiedSlotOracle_of_cover D hT E P O
    (schemaFaceIdxOf CD P S) hK2.faceIdx_lt hK2.faceAlign
    (schemaBndIdxOf CD P S) hK2.bndIdx_lt hK2.bndCompat hK2.bndAlign
    (schemaPadIdxOf CD P S) hK2.padIdx_lt hK2.padMatch

/-- **Unconditional Certified K2 Slot Alignment (`k4OracleSlotAlignment_of_certifiedK2`)**:
connects `Oracles.OracleAdapter.k4CertifiedSlotOracle_of_cover` (from
`CertifiedK2BoxOracle`) directly to
`K4AutomatonSpec.K4OracleSlotAlignment D cert E P O S CD`. -/
def k4OracleSlotAlignment_of_certifiedK2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S CD)
    (hPShell : K4PShellAligned D cert E P S CD)
    (hK2 : K4SchemaK2Compat D E P O S CD) :
    K4OracleSlotAlignment D cert E P
      (k4CertifiedSlotOracle_of_schema D hT E P O S CD hK2) S CD := by
  -- 1. Non-DDD face zip structure and Nodup
  have hFaceKeysNd : (schemaAllNonDddFaceKeys CD).Nodup :=
    CD.faces_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hCoreFaceLen (j : Fin CD.R) :
      (CD.coreFanFaces j).length = (schemaCoreFaceVals CD S j).length :=
    (hSchemaLen.a1_len j).1.symm
  have hDdsFaceLen (j : Fin CD.R) :
      (CD.ddsChain j).length = (schemaDdsFaceVals CD P S j).length := by
    simp [schemaDdsFaceVals]
  have hStepFaceLen (j : Fin CD.R) :
      (CD.dssFace j :: (CD.step j).nonDssFaces).length = (schemaStepFaceVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO fSso =>
      simp [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst]
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at hs
      simpa [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst] using hs.1.symm
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      rw [hst] at hs
      simpa [schemaStepFaceVals, K4CorridorStep.nonDssFaces, hst] using hs.1.symm
  have hPerStepFaceLen (j : Fin CD.R) :
      (CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces)).length =
      (schemaCoreFaceVals CD S j ++ schemaDdsFaceVals CD P S j ++ schemaStepFaceVals CD P S j).length := by
    simp only [List.length_append, hCoreFaceLen j, hDdsFaceLen j, hStepFaceLen j]
  have hAllFaceLen :
      (schemaAllNonDddFaceKeys CD).length = (schemaAllNonDddFaceVals CD P S).length := by
    simp only [schemaAllNonDddFaceKeys, schemaAllNonDddFaceVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepFaceLen j)
  have hFaceZipEq :
      (schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanFaces j).zip (schemaCoreFaceVals CD S j) ++
        (CD.ddsChain j).zip (schemaDdsFaceVals CD P S j) ++
        (CD.dssFace j :: (CD.step j).nonDssFaces).zip (schemaStepFaceVals CD P S j) := by
    rw [schemaAllNonDddFaceKeys, schemaAllNonDddFaceVals,
      zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepFaceLen j)]
    refine List.flatMap_congr fun j _ => ?_
    rw [zip_append_of_len_eq (by simp only [List.length_append, hCoreFaceLen j, hDdsFaceLen j]),
      zip_append_of_len_eq (hCoreFaceLen j)]
  have hNotDdd_of_mem_all {f : D.Face} (hf : f ∈ schemaAllNonDddFaceKeys CD) :
      f ∉ dddFaces D :=
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (CD.faces_perm.mem_iff.mp hf))).2
  -- 2. Boundary-block zip structure and Nodup
  have hBndKeysNd : (schemaAllBndKeys CD).Nodup := by
    change ((List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds).Nodup
    rw [CD.bnds_cyclic]
    exact (finRotate_map_finRange_perm CD.bnds_start).nodup_iff.mpr (Finset.nodup_toList _)
  have hCoreBndLen (j : Fin CD.R) :
      (CD.coreFanBnds j).length = (schemaCoreBndVals CD S j).length :=
    (hSchemaLen.a1_len j).2.1.symm
  have hStepBndLen (j : Fin CD.R) :
      ((CD.step j).fanBnds).length = (schemaStepBndVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO _ => simp [schemaStepBndVals, K4CorridorStep.fanBnds, hst]
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at hs
      simpa [schemaStepBndVals, K4CorridorStep.fanBnds, hst] using hs.2.1.symm
    | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      rw [hst] at hs
      simpa [schemaStepBndVals, K4CorridorStep.fanBnds, hst] using hs.2.symm
  have hPerStepBndLen (j : Fin CD.R) :
      (CD.coreFanBnds j ++ (CD.step j).fanBnds).length =
      (schemaCoreBndVals CD S j ++ schemaStepBndVals CD P S j).length := by
    simp only [List.length_append, hCoreBndLen j, hStepBndLen j]
  have hAllBndLen :
      (schemaAllBndKeys CD).length = (schemaAllBndVals CD P S).length := by
    simp only [schemaAllBndKeys, schemaAllBndVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepBndLen j)
  have hBndZipEq :
      (schemaAllBndKeys CD).zip (schemaAllBndVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanBnds j).zip (schemaCoreBndVals CD S j) ++
        ((CD.step j).fanBnds).zip (schemaStepBndVals CD P S j) := by
    rw [schemaAllBndKeys, schemaAllBndVals,
      zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepBndLen j)]
    exact List.flatMap_congr fun j _ => zip_append_of_len_eq (hCoreBndLen j)
  -- 3. Virtual-pad zip structure and Nodup
  have hPadKeysNd : (schemaAllPadKeys CD).Nodup :=
    CD.pads_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hCorePadLen (j : Fin CD.R) :
      (CD.coreFanPads j).length = (schemaCorePadVals CD S j).length :=
    (hSchemaLen.a1_len j).2.2.symm
  have hStepPadLen (j : Fin CD.R) :
      ((CD.step j).fanPads).length = (schemaStepPadVals CD P S j).length := by
    have hs := hSchemaLen.step_len j
    cases hst : CD.step j with
    | directSSO _ => simp [schemaStepPadVals, K4CorridorStep.fanPads, hst]
    | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      rw [hst] at hs
      simpa [schemaStepPadVals, K4CorridorStep.fanPads, hst] using hs.2.2.symm
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [schemaStepPadVals, K4CorridorStep.fanPads, hst]
  have hPerStepPadLen (j : Fin CD.R) :
      (CD.coreFanPads j ++ (CD.step j).fanPads).length =
      (schemaCorePadVals CD S j ++ schemaStepPadVals CD P S j).length := by
    simp only [List.length_append, hCorePadLen j, hStepPadLen j]
  have hAllPadLen :
      (schemaAllPadKeys CD).length = (schemaAllPadVals CD P S).length := by
    simp only [schemaAllPadKeys, schemaAllPadVals, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => hPerStepPadLen j)
  have hPadZipEq :
      (schemaAllPadKeys CD).zip (schemaAllPadVals CD P S) =
      (List.finRange CD.R).flatMap fun j =>
        (CD.coreFanPads j).zip (schemaCorePadVals CD S j) ++
        ((CD.step j).fanPads).zip (schemaStepPadVals CD P S j) := by
    rw [schemaAllPadKeys, schemaAllPadVals,
      zip_flatMap_of_len_eq _ _ _ (fun j _ => hPerStepPadLen j)]
    exact List.flatMap_congr fun j _ => zip_append_of_len_eq (hCorePadLen j)
  -- 4. Step-level face/bnd/pad map equalities
  have hStepFacesEq (j : Fin CD.R) :
      (CD.dssFace j :: (CD.step j).nonDssFaces).map (schemaFaceIdxOf CD P S) =
        schemaStepFaceVals CD P S j := by
    have hMapEq :
        (CD.dssFace j :: (CD.step j).nonDssFaces).map (schemaFaceIdxOf CD P S) =
        (CD.dssFace j :: (CD.step j).nonDssFaces).map
          (fun k => (lookupZip k ((schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S))).getD 0) := by
      refine List.map_congr_left fun f hf => ?_
      have hnd : f ∉ dddFaces D := hNotDdd_of_mem_all <|
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_append_right _ hf⟩
      simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
    rw [hMapEq]
    refine lookupZip_sublist_map_eq hFaceKeysNd hAllFaceLen (hStepFaceLen j) fun p hp => ?_
    rw [hFaceZipEq]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
  have hStepBndsEq (j : Fin CD.R) :
      ((CD.step j).fanBnds).map (schemaBndIdxOf CD P S) = schemaStepBndVals CD P S j := by
    refine lookupZip_sublist_map_eq hBndKeysNd hAllBndLen (hStepBndLen j) fun p hp => ?_
    rw [hBndZipEq]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
  have hStepPadsEq (j : Fin CD.R) :
      ((CD.step j).fanPads).map (schemaPadIdxOf CD P S) = schemaStepPadVals CD P S j := by
    refine lookupZip_sublist_map_eq hPadKeysNd hAllPadLen (hStepPadLen j) fun p hp => ?_
    rw [hPadZipEq]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_right _ hp⟩
  exact
    { coreAlign :=
        { ddd_slot_eq := fun f hf v0 v1 v2 _ _ _ hfV h01 h12 => by
            change schemaFaceIdxOf CD P S f = _
            simp only [schemaFaceIdxOf, hf, ↓reduceDIte]
            set h := dddFace_sorted_tau_triple P hf
            set w0 := h.choose
            set w1 := h.choose_spec.choose
            set w2 := h.choose_spec.choose_spec.choose
            have hspec := h.choose_spec.choose_spec.choose_spec
            obtain ⟨hw01, hw12, hw20, _, _, _, hfW, ht01, ht12⟩ := hspec
            obtain ⟨e0, e1, e2⟩ := ddd_sorted_tau_unique P.tauOf
              hw01 hw12 hw20 (hfW.symm.trans hfV) ⟨ht01, ht12⟩ ⟨h01, h12⟩
            exact congr (congr (congrArg S.dddSlot e0) e1) e2
          coreTupleOpt := coreTupleOptOf D hchk hMatch CD hIntCoreD
          coreTuple_spec := fun hIC => by
            unfold coreTupleOptOf
            simp only [hIC, ↓reduceDIte]
            exact ⟨_, rfl, coreTupleOfEuler_dddFaces D _ _⟩ }
      padBlocks_eq := by
        change excisedLeafPadBlocks E = _
        ext i
        simp only [excisedLeafPadBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
        cases E.blocks i <;> rfl
      pShell_core_eq := hPShell.pShell_core_eq
      pShell_step_eq := hPShell.pShell_step_eq
      a1_slots_eq := fun j => by
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · change (CD.coreFanFaces j).map (schemaFaceIdxOf CD P S) = schemaCoreFaceVals CD S j
          have hMapEq :
              (CD.coreFanFaces j).map (schemaFaceIdxOf CD P S) =
              (CD.coreFanFaces j).map
                (fun k => (lookupZip k ((schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S))).getD 0) := by
            refine List.map_congr_left fun f hf => ?_
            have hnd : f ∉ dddFaces D := hNotDdd_of_mem_all <|
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                List.mem_append_left _ (List.mem_append_left _ hf)⟩
            simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
          rw [hMapEq]
          refine lookupZip_sublist_map_eq hFaceKeysNd hAllFaceLen (hCoreFaceLen j) fun p hp => ?_
          rw [hFaceZipEq]
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_append_left _ (List.mem_append_left _ hp)⟩
        · change (CD.coreFanBnds j).map (schemaBndIdxOf CD P S) = schemaCoreBndVals CD S j
          refine lookupZip_sublist_map_eq hBndKeysNd hAllBndLen (hCoreBndLen j) fun p hp => ?_
          rw [hBndZipEq]
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_left _ hp⟩
        · change (CD.coreFanPads j).map (schemaPadIdxOf CD P S) = schemaCorePadVals CD S j
          refine lookupZip_sublist_map_eq hPadKeysNd hAllPadLen (hCorePadLen j) fun p hp => ?_
          rw [hPadZipEq]
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_append_left _ hp⟩
      dds_slots_eq := fun j r hr => by
        dsimp only
        change schemaFaceIdxOf CD P S ((CD.ddsChain j)[r]'hr) = _
        have hmemDds : (CD.ddsChain j)[r]'hr ∈ CD.ddsChain j := List.getElem_mem hr
        have hnd : (CD.ddsChain j)[r]'hr ∉ dddFaces D := hNotDdd_of_mem_all <|
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_append_left _ (List.mem_append_right _ hmemDds)⟩
        simp only [schemaFaceIdxOf, hnd, ↓reduceDIte]
        have hpairMem :
            ((CD.ddsChain j)[r]'hr, (schemaDdsFaceVals CD P S j)[r]'((hDdsFaceLen j) ▸ hr)) ∈
            (schemaAllNonDddFaceKeys CD).zip (schemaAllNonDddFaceVals CD P S) := by
          rw [hFaceZipEq]
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_append_left _ (List.mem_append_right _
              (mem_zip_getElem (CD.ddsChain j) (schemaDdsFaceVals CD P S j) (hDdsFaceLen j) r hr))⟩
        rw [lookupZip_mem_of_nodup hFaceKeysNd hAllFaceLen hpairMem, Option.getD_some]
        simp [schemaDdsFaceVals]
      step_slots_eq := fun j => by
        dsimp only
        have hF := hStepFacesEq j
        have hB := hStepBndsEq j
        have hP := hStepPadsEq j
        cases hst : CD.step j with
        | directSSO fSso =>
          rw [hst] at hF
          simp only [K4CorridorStep.nonDssFaces, schemaStepFaceVals, hst,
            List.map_cons, List.map_nil, List.cons.injEq, and_true] at hF
          exact hF
        | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
          rw [hst] at hF hB hP
          simp only [K4CorridorStep.nonDssFaces, K4CorridorStep.fanBnds, K4CorridorStep.fanPads,
            schemaStepFaceVals, schemaStepBndVals, schemaStepPadVals, hst] at hF hB hP
          exact ⟨hF, hB, hP⟩
        | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
          rw [hst] at hF hB
          simp only [K4CorridorStep.nonDssFaces, K4CorridorStep.fanBnds,
            schemaStepFaceVals, schemaStepBndVals, hst] at hF hB
          exact ⟨hF, hB⟩ }

theorem k4OracleSlotAlignment_of_certifiedK2_coreTuple
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S CD)
    (hPShell : K4PShellAligned D cert E P S CD)
    (hK2 : K4SchemaK2Compat D E P O S CD) :
    (k4OracleSlotAlignment_of_certifiedK2 D hT hchk hMatch E P O S CD
      hIntCoreD hSchemaLen hPShell hK2).coreAlign.coreTupleOpt =
    coreTupleOptOf D hchk hMatch CD hIntCoreD :=
  rfl

/-! ### 4E. Master K4 Exclusion Exports (`k4_cover_excluded_of_excised_and_k2` & Specializations) -/

/-- **Master K4 Exclusion Theorem (General Excised Complex + Certified K2 Box Oracle)**:
combines `k4CorridorDecomp_of_excised`, `k4OracleSlotAlignment_of_certifiedK2`,
and `K4AutomatonSpec.k4_cover_excluded_of_excised_complete` to exclude any
prepared 30-disk Voronoi competitor `D` matching `cert`. -/
theorem k4_cover_excluded_of_excised_and_k2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hGuards : K4PocketAndFanGuards D cert)
    (hGuardsAt : K4ExcisedPocketGuards D E cert)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hNotExcl : ∀ ct, coreTupleOptOfConnected D hT hchk hMatch hConn hIntCoreD = some ct →
      ct ∉ cert.exclCoreTuples)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S
      (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00))
    (hPShell : K4PShellAligned D cert E P S
      (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00))
    (hK2 : K4SchemaK2Compat D E P O S
      (k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00)) :
    False := by
  let CD := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
  have hCounts := k4CorridorDecomp_of_excised_counts D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
  let hAlign := k4OracleSlotAlignment_of_certifiedK2 D hT hchk hMatch E P O S CD
    hIntCoreD hSchemaLen hPShell hK2
  refine k4_cover_excluded_of_excised_complete D hT hchk hMatch E P hBal
    (k4CertifiedSlotOracle_of_schema D hT E P O S CD hK2) S hComplete CD
    (hGuardsAt.castCounts hCounts.1 hCounts.2) hAlign ?_
  intro ct hct
  rw [k4OracleSlotAlignment_of_certifiedK2_coreTuple,
    coreTupleOptOf_eq_connected D hT hchk hMatch CD hConn hIntCoreD] at hct
  exact hNotExcl ct hct

/-- **Master K4 Exclusion Theorem (`cert.a = 0` Specialization)**:
takes raw `CoreBlockCover D` and `hNoP3` on `pureShellSites D`, automatically
discharging all leaf-excision obligations. -/
theorem k4_cover_excluded_of_excised_a0_and_k2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (ha0 : cert.a = 0)
    (E : K4ExcisedComplex D cert.B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hE1 : (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true).card = cert.e1)
    (hE2 : (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card = cert.e2)
    (hLeaf0 : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCore : CoreBlockCover D)
    (hNoP3 : ∀ v ∈ pureShellSites D, (neighbors D.center v ∩ pureShellSites D).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hNotExcl : ∀ ct, coreTupleOptOfConnected D hT hchk hMatch hConn hIntCoreD = some ct →
      ct ∉ cert.exclCoreTuples)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S
      (k4CorridorDecomp_of_excised_a0 D hT hchk hMatch ha0 E hNoOOO hE1 hE2 hLeaf0
        hGuards hConn hCore hNoP3 hNo00))
    (hPShell : K4PShellAligned D cert E P S
      (k4CorridorDecomp_of_excised_a0 D hT hchk hMatch ha0 E hNoOOO hE1 hE2 hLeaf0
        hGuards hConn hCore hNoP3 hNo00))
    (hK2 : K4SchemaK2Compat D E P O S
      (k4CorridorDecomp_of_excised_a0 D hT hchk hMatch ha0 E hNoOOO hE1 hE2 hLeaf0
        hGuards hConn hCore hNoP3 hNo00)) :
    False := by
  let CD := k4CorridorDecomp_of_excised_a0 D hT hchk hMatch ha0 E hNoOOO hE1 hE2 hLeaf0
    hGuards hConn hCore hNoP3 hNo00
  have hNoLeaf : E.excisedLeafSites = ∅ := by
    have hcard := excisedComplex_leaves_card_eq_leafBlocks E
    rw [hLeaf0] at hcard; exact Finset.card_eq_zero.mp hcard
  have hPureEq : survivingPureShell D E = pureShellSites D :=
    (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).2.1
  have hCounts := k4CorridorDecomp_of_excised_counts D hT hchk hMatch E hGuards hConn
    (ExcisedCoreBlockCover.ofCoreBlockCover (E := E) hCore hNoLeaf)
    (K4ExcisedWellFormed.ofA0 ha0 hNoOOO hE1 hE2 hLeaf0) (hPureEq.symm ▸ hNoP3) hNo00
  have hGuardsAt := (k4ExcisedPocketGuards_of_noLeaf hMatch hGuards hNoLeaf ha0).castCounts
    hCounts.1 hCounts.2
  let hAlign := k4OracleSlotAlignment_of_certifiedK2 D hT hchk hMatch E P O S CD
    hIntCoreD hSchemaLen hPShell hK2
  refine k4_cover_excluded_of_excised_complete D hT hchk hMatch E P hBal
    (k4CertifiedSlotOracle_of_schema D hT E P O S CD hK2) S hComplete CD hGuardsAt hAlign ?_
  intro ct hct
  rw [k4OracleSlotAlignment_of_certifiedK2_coreTuple,
    coreTupleOptOf_eq_connected D hT hchk hMatch CD hConn hIntCoreD] at hct
  exact hNotExcl ct hct

/-- **Master K4 Exclusion Theorem (Directly From Checked `DomainBox` + Certified K2 Box Oracle)**:
unconditionally derives `MatchesK4Family` and `K4PocketAndFanGuards` from
`checkK4SliceMatchesBox cert box = true` and `extractDomainPoint D ∈ box`
(Branch 1 `cert.a = 0`, bridged via `K4PocketReduction.noLeaf`). -/
theorem k4_cover_excluded_of_box_and_k2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (ha0 : cert.a = 0)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hC2Price : cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hNotExcl : ∀ ct, coreTupleOptOfConnected D hT hchk
        (matchesK4Family_of_domainBox D hT hchk hBox hMem).1 hConn hIntCoreD = some ct →
      ct ∉ cert.exclCoreTuples)
    (hSchemaLen : K4SchemaSlotLengths D cert E P S
      (k4CorridorDecomp_of_excised D hT hchk
        (matchesK4Family_of_domainBox D hT hchk hBox hMem).1 E
        (k4PocketAndFanGuards_of_domainBox D hT hchk hBox hMem hC2Price)
        hConn hCoreE hWF hNoP3 hNo00))
    (hPShell : K4PShellAligned D cert E P S
      (k4CorridorDecomp_of_excised D hT hchk
        (matchesK4Family_of_domainBox D hT hchk hBox hMem).1 E
        (k4PocketAndFanGuards_of_domainBox D hT hchk hBox hMem hC2Price)
        hConn hCoreE hWF hNoP3 hNo00))
    (hK2 : K4SchemaK2Compat D E P O S
      (k4CorridorDecomp_of_excised D hT hchk
        (matchesK4Family_of_domainBox D hT hchk hBox hMem).1 E
        (k4PocketAndFanGuards_of_domainBox D hT hchk hBox hMem hC2Price)
        hConn hCoreE hWF hNoP3 hNo00)) :
    False := by
  have hMatch := (matchesK4Family_of_domainBox D hT hchk hBox hMem).1
  have hGuards := k4PocketAndFanGuards_of_domainBox D hT hchk hBox hMem hC2Price
  let CD := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
  have hNoLeaf : E.excisedLeafSites = ∅ := by
    have hcard := excisedComplex_leaves_card_eq_leafBlocks E
    rw [hWF.leaf_count, ha0] at hcard; exact Finset.card_eq_zero.mp hcard
  have hSurv := survivingPocketCounts_eq_of_noLeaf E hNoLeaf
  have hCounts := k4CorridorDecomp_of_excised_counts D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
  let hAlign := k4OracleSlotAlignment_of_certifiedK2 D hT hchk hMatch E P O S CD
    hIntCoreD hSchemaLen hPShell hK2
  refine k4_cover_excluded_of_box_complete D hT hchk hBox hMem hC2Price E P hBal
    (k4CertifiedSlotOracle_of_schema D hT E P O S CD hK2) S hComplete CD
    (hCounts.1.trans hSurv.2.2.1) (hCounts.2.trans hSurv.2.2.2) hAlign ?_
  intro ct hct
  rw [k4OracleSlotAlignment_of_certifiedK2_coreTuple,
    coreTupleOptOf_eq_connected D hT hchk hMatch CD hConn hIntCoreD] at hct
  exact hNotExcl ct hct

theorem cleanExcisedComplex_cast_balance
    (D : RadialStrictVoronoiCover 30 radius) {B0 : ℕ} (hB0 : B0 = D.B)
    {cert : K4SliceCert} (P : K4DualPriceData D cert) :
    ∀ i : Fin B0,
      ((hB0.symm ▸ cleanExcisedComplex D : K4ExcisedComplex D B0).blocks i).ZeroFootprintBalance
        (buildK4GlobalDualWeights D cert P) := by
  subst hB0
  exact cleanExcisedComplex_balance D P

/-- **Master K4 Exclusion Theorem (Clean-Boundary Regime + Certified K2 Box Oracle)**:
unconditionally builds `cleanExcisedComplex`, proves its zero-footprint balance,
extracts the corridor decomposition, aligns the certified K2 box oracle, and
concludes `False`. -/
theorem k4_cover_excluded_of_clean_and_k2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (hClean : oooBoundaryEdges D = ∅)
    (hB0 : cert.B0 = D.B) (he1 : cert.e1 = 0) (he2 : cert.e2 = 0) (ha0 : cert.a = 0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hGuards : K4PocketAndFanGuards D cert)
    (hConn : DeepGraphConnected D)
    (hCore : CoreBlockCover D)
    (hNoP3 : ∀ v ∈ pureShellSites D, (neighbors D.center v ∩ pureShellSites D).card ≤ 1)
    (hNo00 : K4No00Guard D cert)
    (hIntCoreD : cert.useIntCore = true → cert.d ≤ 4)
    (hNotExcl : ∀ ct, coreTupleOptOfConnected D hT hchk hMatch hConn hIntCoreD = some ct →
      ct ∉ cert.exclCoreTuples)
    (hSchemaLen : K4SchemaSlotLengths D cert (hB0.symm ▸ cleanExcisedComplex D) P S
      (k4CorridorDecomp_of_clean D hT hchk hMatch hClean hB0 he1 he2 ha0
        hGuards hConn hCore hNoP3 hNo00))
    (hPShell : K4PShellAligned D cert (hB0.symm ▸ cleanExcisedComplex D) P S
      (k4CorridorDecomp_of_clean D hT hchk hMatch hClean hB0 he1 he2 ha0
        hGuards hConn hCore hNoP3 hNo00))
    (hK2 : K4SchemaK2Compat D (hB0.symm ▸ cleanExcisedComplex D) P O S
      (k4CorridorDecomp_of_clean D hT hchk hMatch hClean hB0 he1 he2 ha0
        hGuards hConn hCore hNoP3 hNo00)) :
    False := by
  let E : K4ExcisedComplex D cert.B0 := hB0.symm ▸ cleanExcisedComplex D
  let CD := k4CorridorDecomp_of_clean D hT hchk hMatch hClean hB0 he1 he2 ha0
    hGuards hConn hCore hNoP3 hNo00
  have hNoLeaf : E.excisedLeafSites = ∅ := cleanExcisedComplex_excisedLeafSites_empty D hB0
  have hPureEq : survivingPureShell D E = pureShellSites D :=
    (survivingPocketCounts_eq_of_noLeaf E hNoLeaf).2.1
  have hCounts := k4CorridorDecomp_of_excised_counts D hT hchk hMatch E hGuards hConn
    (ExcisedCoreBlockCover.ofCoreBlockCover (E := E) hCore hNoLeaf)
    (K4ExcisedWellFormed.ofClean D hT hCore hClean hB0 he1 he2 ha0) (hPureEq.symm ▸ hNoP3) hNo00
  have hGuardsAt := (k4ExcisedPocketGuards_of_noLeaf hMatch hGuards hNoLeaf ha0).castCounts
    hCounts.1 hCounts.2
  let hAlign := k4OracleSlotAlignment_of_certifiedK2 D hT hchk hMatch E P O S CD
    hIntCoreD hSchemaLen hPShell hK2
  refine k4_cover_excluded_of_excised_complete D hT hchk hMatch E P
    (cleanExcisedComplex_cast_balance D hB0 P)
    (k4CertifiedSlotOracle_of_schema D hT E P O S CD hK2) S hComplete CD hGuardsAt hAlign ?_
  intro ct hct
  rw [k4OracleSlotAlignment_of_certifiedK2_coreTuple,
    coreTupleOptOf_eq_connected D hT hchk hMatch CD hConn hIntCoreD] at hct
  exact hNotExcl ct hct

end
end DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
