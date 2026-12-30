module

public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
import Mathlib.Tactic

@[expose] public section

/-!
Geometric sector layout extraction and physical binding synthesis for adjacent
two-deep (`d = 2`) strict 30-disk Voronoi competitors
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`, `RegimeD2 D`,
`bridge: TwoDeepBridge D`):

1. **Unconditional `ZMod 2` Cycle-Filling Planar Separation**:
   - Proves `interior_cycle_filling_no_untouched_shell` directly from
     `VoronoiCycleFilling.existsUnique_actual_filling`,
     `VoronoiBoundaryLink.exists_ordered_boundary_link`, and
     `VoronoiFullStar.exists_cycle`: any even `ZMod 2` cycle of interior Voronoi
     edges has unique face filling vanishing on every face touching
     `BoundarySites D` and on every face incident to any shell site untouched by
     the cycle.
   - Deduces unconditionally on any `TwoDeepSectorData D bridge` that `core0`
     and `core1` are chordless, `¬ VoronoiAdjacent pX pY`, no edge connects
     `internalCore0` to `internalCore1`, and no simple path through
     `pureShellSites D` connects non-consecutive vertices of the deep-shell cycle.
   - Proves unconditionally that `DeepSites D ∪ deepShellSites D ⊆ originalBlock root`
     for the origin-serving deep site `root`.

2. **Exact Step Opposite-Face & `C2`/`C4`/`C6` Pure-Shell Pocket Decomposition**:
   - Proves unconditionally that every sector step's opposite face apex lies in
     `BoundarySites D ∪ pureShellSites D` and every pure-shell pocket component
     attaching to a step edge must contain that step's opposite face apex.
   - Extracts the exact per-step geometry (`C2`, `C4`, `C6 diag`) directly from
     `D`, partitions `pureShellSites D`, `sssFaces D`, and `ssoFaces P` cleanly
     across sectors `0` and `1`, and proves exact rim ordering along
     `CentralPatchBoundary.Data`.

3. **Outer-Boundary `e_1 ∈ {0, 1}` Classification & `physicalD2SectorLayout_of_cover`**:
   - Proves exact `oooBoundaryEdges`, `oooFaces`, `sooFaces`, and cut-chord
     backing face `fBack` (`sCut ∈ ShellSites D`) structure for `e_1 ∈ {0, 1}`,
     auto-discharging `B = 15` and `B = 16` (`singleEarCount ≤ 1`).
   - Constructs `PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge)`
     directly from raw `D`, proves exact active outer-fan contiguity, selects
     an orientation-preserving canonical bridge (`bridge` or `bridge.swapBoth`),
     and proves canonical bucket membership in `enumerateD2Buckets`.

4. **Physical Sector Trace, `Eq8`/`gam` Coordinates & Automaton/Oracle Bridge**:
   - Extracts `D2PhysicalSectorTrace` directly from raw `D` (step sequence,
     port fans, cut location, active-boundary `k`-step `Eq8`/`gam` coordinates,
     Delaunay opposite-angle slacks, and exact global telescoping partition).
   - Isolates the minimal combinatorial/oracle hooks
     `D2GeneratedTransitionsContain` and `D2OracleMatchesPhysical` and exports
     `d2PhysicalBinding_of_generated_cert`,
     `d2_adjacent_excluded_of_generated_bundles`, and
     `d2_adjacent_excluded_of_generated_complement_bundles`.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem deep_neighbor_mem_interior
   site_decomposition face_count_euler)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledPolarGap scaledFaceArea scaledSectorArea
   lemma_B1_radial_band lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree sinHalfSq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec checkFaceTree autoCheckFace)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy site_partition_card
   exists_origin_deep_site
   boundaryShift boundaryShift_zero boundaryPrev boundaryNext_prev boundaryPrev_next
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell isOOOBoundaryEdge oooBoundaryEdges
   shellBoundaryEdges fanDegree maxFanDegree fanDegree_le_maxFanDegree
   fanDegree_sum_add_ooo_eq_B
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   rawOOOEars_face_val forwardQuadCap_face_val backwardQuadCap_face_val
   earOwnedEdges earOwnedEdges_card earOwnedEdges_subset_ooo
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount
   deepFaces nonDeepFaces RegimeD2)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext
   GlobalDualWeights dualFaceWeight dualBoundaryWeight faceVertexAngle
   dualFaceWeight_eq_physicalFaceWeight dualBoundaryWeight_eq_boundaryEdgeWeight
   global_telescoping_conservation global_telescoping_zero_of_balanced
   global_telescoping_nonneg)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2Eq8Row D2GamEntry D2BlockKind D2NodeFlux D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2BucketDP D2BundleCert
   blockEarDelta evalD2TransWeight evalD2FanWeight checkD2Bundle
   checkD2BundlePartition checkD2Eq8Row D2OracleValid IsSubseq
   D2BucketRealization d2_bucket_partition_excluded)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces
   PhysicalFaceSlot PhysicalBoundarySlot D2PhysicalOracleCert
   TwoDeepBridge MatchesD2Bucket D2Realization checkD2FamilyComplement
   d2_physical_family_excluded d2_physical_family_complement_excluded)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (TwoDeepSectorData enumerateD2Buckets enumerateD2Buckets_sound
   enumerateD2Buckets_complete D2CutRegion PhysicalD2SectorLayout
   delaunay_opposite_angle_sum_le_pi delaunay_cut_nonneg
   boundary_arc_sinHalfSq_eq boundary_arc_span_bounds
   d2_bridge_midpoint_eq78_nonneg
   evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt
   D2PhysicalBinding real_decomposition_of_cut_slacks
   d2BucketRealization_of_cover d2Realization_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (boundaryPrev_eq_ownerPrev ownerStep_two_ownerPrev
   ear_face_structure ear_excision_geometric_identities
   dualCutBoundaryWeight dualCutBoundaryWeight_eq_boundaryEdgeWeight
   excisedPsiCoeff excised_ear_telescoping_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   centralFaces centralFaces_card_eq ssoFaces outsideFace_injective ssoFaces_card_eq
   sooFacesClean boundaryEdgeFace_injective_of_clean sooFacesClean_card_eq
   clean_face_partition supIdx owner_supIdx outsideFace_directedEdges
   boundaryEdgeFace_directedEdges clean_outer_fan_structure
   b15_no_oo_chord b15_oooBoundaryEdges_empty b16_ooo_classified
   b16_oooBoundaryEdges_empty_of_no_ears)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outerEdges outer_edge_face)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary existsUnique_actual_filling)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
  (nextNeighbor prevNeighbor exists_ordered_boundary_link)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex adj adj_symm originalBlock mem_originalBlock
   originalBlock_subset origin_mem deep_bypass block_deep_neighbors)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
  (faces rim Data)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (pair_card_le_two pairFaces)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (shellSites deepSites)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Unconditional `ZMod 2` Cycle-Filling Planar Separation on `D` -/

/-- Every actual Delaunay face of `D` has cardinality `3`. -/
theorem face_val_card_three {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) : f.val.card = 3 := by
  have hv := positiveTriangle_valid D.normalizedCover f
  have hvs := positiveTriangle_vertices f
  let t := positiveTriangle f
  have heq : f.val = {t.a, t.b, t.c} := hvs.symm
  rw [heq, Finset.card_insert_of_notMem, Finset.card_pair hv.2.1.1]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hv.1.1, hv.2.2.1.symm⟩

/-- Exact evaluation of a `ZMod 2` face filling `∑ f, coeff f • faceBoundary f = cycle`
at any edge `e` of `D`: the sum of `coeff f` over all faces containing `e` equals `cycle e`. -/
theorem filling_eval_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle) (e : Edge D.center) :
    (∑ f ∈ Finset.univ.filter (fun f : D.Face => touch f e), coeff f) = cycle e := by
  have hev := congrFun hfill e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceBoundary, mul_ite, mul_one,
    mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero] at hev
  exact hev

/-- At any edge `e` shared by two distinct faces `f1 ≠ f2`, the `ZMod 2` filling
satisfies `coeff f1 + coeff f2 = cycle e`. -/
theorem filling_pair_add {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    {e : Edge D.center} {f1 f2 : D.Face} (hne : f1 ≠ f2)
    (h1 : touch f1 e) (h2 : touch f2 e) :
    coeff f1 + coeff f2 = cycle e := by
  have hle2 : (Finset.univ.filter (fun f : D.Face => touch f e)).card ≤ 2 := by
    have hp := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) e.src_ne_dst
    have hsub : Finset.univ.filter (fun f : D.Face => touch f e) ⊆
        pairFaces D.center Finset.univ e.src e.dst := by
      intro f hf
      have ht := (touch_iff f e).mp (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, ht.1, ht.2⟩
    exact (Finset.card_le_card hsub).trans hp
  have hsub2 : ({f1, f2} : Finset D.Face) ⊆ Finset.univ.filter (fun f : D.Face => touch f e) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have heq : Finset.univ.filter (fun f : D.Face => touch f e) = {f1, f2} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne]; exact hle2)).symm
  have hev := filling_eval_edge D hfill e
  rw [heq, Finset.sum_pair hne] at hev
  exact hev

/-- At any outer boundary edge `e = {O_k, O_{k+1}}`, `boundaryEdgeFace D k` is the
unique touching face, so `coeff (boundaryEdgeFace D k) = cycle e`. -/
theorem filling_outer_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    (k : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (D.boundary.next k))) :
    coeff (boundaryEdgeFace D k) = cycle (edgeOfAdjacent hadj) := by
  have heq : Finset.univ.filter (fun f : D.Face => touch f (edgeOfAdjacent hadj)) =
      {boundaryEdgeFace D k} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, touch,
      edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact boundaryEdgeFace_unique D k h1 h2
    · rintro rfl; exact ⟨boundaryEdgeFace_mem_left D k, boundaryEdgeFace_mem_right D k⟩
  have hev := filling_eval_edge D hfill (edgeOfAdjacent hadj)
  rw [heq, Finset.sum_singleton] at hev
  exact hev

/-- In `ZMod 2`, `x + y = 0 → x = y`. -/
private theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h2 : x + y + y = y := by rw [h, zero_add]
  have hy : y + y = 0 := CharTwo.add_self_eq_zero y
  rw [add_assoc, hy, add_zero] at h2
  exact h2

/-- **Unconditional Planar Separation via `ZMod 2` Cycle Filling**:
for ANY `ZMod 2` face filling `∑ f, coeff f • faceBoundary f = cycle` whose
support `cycle` consists strictly of interior edges (`cycle e ≠ 0 → e.val ⊆ D.interiorSites`):
1. Every face `f` touching `BoundarySites D` satisfies `coeff f = 0`.
2. Every interior vertex `v ∈ D.interiorSites` untouched by `cycle` (`∀ e, v ∈ e.val → cycle e = 0`)
   has constant `coeff` across all faces incident to `v`.
3. Every shell site `z ∈ ShellSites D` untouched by `cycle` satisfies `coeff f = 0`
   for EVERY face `f` containing `z`. -/
theorem interior_cycle_filling_no_untouched_shell {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    (hintCycle : ∀ e : Edge D.center, cycle e ≠ 0 → e.val ⊆ D.interiorSites) :
    (∀ f : D.Face, ∀ o ∈ BoundarySites D, o ∈ f.val → coeff f = 0) ∧
    (∀ v ∈ D.interiorSites, (∀ e : Edge D.center, v ∈ e.val → cycle e = 0) →
      ∀ f1 f2 : D.Face, v ∈ f1.val → v ∈ f2.val → coeff f1 = coeff f2) ∧
    (∀ z ∈ ShellSites D, (∀ e : Edge D.center, z ∈ e.val → cycle e = 0) →
      ∀ f : D.Face, z ∈ f.val → coeff f = 0) := by
  have hzero_of_not_int (e : Edge D.center) {u : Fin D.m} (hu : u ∈ e.val)
      (hni : u ∉ D.interiorSites) : cycle e = 0 := by
    by_contra hne
    exact hni (hintCycle e hne hu)
  -- Part 1: every face touching any boundary owner `o = owner k` has `coeff = 0`
  have hPart1 : ∀ f : D.Face, ∀ o ∈ BoundarySites D, o ∈ f.val → coeff f = 0 := by
    intro f o ho hof
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp ho
    obtain ⟨xs, hnodup, hlen, hhead, _, _, _, hfaces⟩ :=
      exists_ordered_boundary_link D.boundary D.normalizedCover D.rho_half k
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hadjOuter : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (D.boundary.next k)) :=
      ⟨D.boundary.neighbor_labels_ne (by omega) k, D.boundary.switch k,
        (D.boundary.switch_cells k).1, (D.boundary.switch_cells k).2⟩
    have hf0_zero : coeff (boundaryEdgeFace D k) = 0 := by
      rw [filling_outer_edge D hfill k hadjOuter]
      apply hzero_of_not_int (edgeOfAdjacent hadjOuter) (u := D.boundary.owner k)
      · simp [edgeOfAdjacent]
      · exact fun hi => (mem_interiorSites_iff D _).mp hi (D.boundary.owner_boundary k)
    -- Every consecutive pair `(xs[i], xs[i+1])` gives an actual face `{o, xs[i], xs[i+1]}`
    have hpair_face : ∀ p ∈ xs.zip xs.tail,
        ∃ g : D.Face, g.val = {D.boundary.owner k, p.1.val, p.2.val} := by
      intro p hp
      have hmem : ({D.boundary.owner k, p.1.val, p.2.val} : Finset (Fin D.m)) ∈
          ((xs.zip xs.tail).map
            (fun ab => ({D.boundary.owner k, ab.1.val, ab.2.val} : Finset (Fin D.m)))).toFinset := by
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [← hfaces] at hmem
      obtain ⟨g, _, hgv⟩ := Finset.mem_image.mp hmem
      exact ⟨g, hgv⟩
    -- Induction on `i < xs.length - 1`: the `i`-th face `{o, xs[i], xs[i+1]}` has `coeff = 0`
    have hstep_zero : ∀ i (hi : i + 1 < xs.length),
        ∀ g : D.Face, g.val = {D.boundary.owner k, (xs[i]'(by omega)).val, (xs[i + 1]'hi).val} →
          coeff g = 0 := by
      intro i
      induction i with
      | zero =>
        intro hi g hg
        have h0 : xs[0]'(by omega) = nextNeighbor D.boundary D.normalizedCover D.rho_half k := by
          have := List.head?_eq_getElem? (l := xs)
          rw [hhead, List.getElem?_eq_getElem (by omega)] at this
          exact (Option.some.inj this).symm
        have h1 : D.boundary.owner k ∈ g.val := by rw [hg]; simp
        have h2 : D.boundary.owner (D.boundary.next k) ∈ g.val := by
          rw [hg, h0]; simp [nextNeighbor]
        have heq : g = boundaryEdgeFace D k := boundaryEdgeFace_unique D k h1 h2
        rw [heq]; exact hf0_zero
      | succ j ih =>
        intro hi g hg
        have hprevMem : (xs[j]'(by omega), xs[j + 1]'(by omega)) ∈ xs.zip xs.tail := by
          rw [List.mem_iff_getElem]
          refine ⟨j, ?_, ?_⟩
          · simp; omega
          · simp
        obtain ⟨gPrev, hgPrev⟩ := hpair_face _ hprevMem
        have hgPrev0 : coeff gPrev = 0 := ih (by omega) gPrev hgPrev
        have hne_g : gPrev ≠ g := by
          intro hEq
          have hmem : (xs[j + 2]'hi).val ∈ ({D.boundary.owner k, (xs[j]'(by omega)).val,
              (xs[j + 1]'(by omega)).val} : Finset (Fin D.m)) := by
            rw [← hgPrev, hEq, hg]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact (xs[j + 2]'hi).property.1 h1.symm
          · have hsub : xs[j + 2]'hi = xs[j]'(by omega) := Subtype.ext h2
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have := congrArg Fin.val (hinj (a₁ := ⟨j + 2, hi⟩) (a₂ := ⟨j, by omega⟩) hsub)
            dsimp only at this; omega
          · have hsub : xs[j + 2]'hi = xs[j + 1]'(by omega) := Subtype.ext h3
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have := congrArg Fin.val (hinj (a₁ := ⟨j + 2, hi⟩) (a₂ := ⟨j + 1, by omega⟩) hsub)
            dsimp only at this; omega
        let eMid : Edge D.center := edgeOfAdjacent (xs[j + 1]'(by omega)).property
        have ht1 : touch gPrev eMid := by
          dsimp only [eMid]; rw [touch, edgeOfAdjacent, hgPrev]
          simp [Finset.insert_subset_iff]
        have ht2 : touch g eMid := by
          dsimp only [eMid]; rw [touch, edgeOfAdjacent, hg]
          simp [Finset.insert_subset_iff]
        have hadd := filling_pair_add D hfill hne_g ht1 ht2
        have hce0 : cycle eMid = 0 :=
          hzero_of_not_int eMid (u := D.boundary.owner k) (by simp [eMid, edgeOfAdjacent])
            (fun hI => (mem_interiorSites_iff D _).mp hI (D.boundary.owner_boundary k))
        rw [hgPrev0, zero_add, hce0] at hadd
        exact hadd
    -- Now `f` appears in `hfaces`, hence at some index `i < xs.length - 1`
    have hfIn : f.val ∈ ((xs.zip xs.tail).map
        (fun ab => ({D.boundary.owner k, ab.1.val, ab.2.val} : Finset (Fin D.m)))).toFinset := by
      rw [← hfaces]
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hof⟩, rfl⟩
    rw [List.mem_toFinset] at hfIn
    obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hfIn
    obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.mp hpMem
    have hi1 : i + 1 < xs.length := by simp at hiLt; omega
    have hp1 : p.1 = xs[i]'(by omega) := by
      have := congrArg Prod.fst hiEq; simpa using this.symm
    have hp2 : p.2 = xs[i + 1]'hi1 := by
      have := congrArg Prod.snd hiEq; simpa using this.symm
    exact hstep_zero i hi1 f (hpEq.symm.trans (by rw [hp1, hp2]))
  -- Part 2: untouched interior vertex has constant `coeff` across its full cyclic star
  have hPart2 : ∀ v ∈ D.interiorSites, (∀ e : Edge D.center, v ∈ e.val → cycle e = 0) →
      ∀ f1 f2 : D.Face, v ∈ f1.val → v ∈ f2.val → coeff f1 = coeff f2 := by
    intro v hvI hzeroV f1 f2 hf1 hf2
    have hvNb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hvI
    let k := siteDegree D v
    have hk4 : 4 ≤ k := interior_degree_ge_four D hvI
    obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hvNb rfl
    have hF_step : ∀ i : Fin k, coeff (F i).val = coeff (F (finRotate k i)).val := by
      intro i
      have hneF : (F i).val ≠ (F (finRotate k i)).val := by
        intro hEq
        have hrot := F.injective (Subtype.ext hEq)
        have hv := congrArg Fin.val hrot
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
        have hi := i.isLt
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hv; omega
      let eSh : Edge D.center := edgeOfAdjacent (u (finRotate k i)).property
      have ht1 : touch (F i).val eSh := by
        dsimp only [eSh]
        rw [touch, edgeOfAdjacent, (hcyc i).2,
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hvNb (u i)).complete_faces,
          (hcyc i).1]
        simp [Finset.insert_subset_iff]
      have ht2 : touch (F (finRotate k i)).val eSh := by
        dsimp only [eSh]
        rw [touch, edgeOfAdjacent, (hcyc (finRotate k i)).2,
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hvNb (u (finRotate k i))).complete_faces,
          (hcyc (finRotate k i)).1]
        simp [Finset.insert_subset_iff]
      have hadd := filling_pair_add D hfill hneF ht1 ht2
      rw [hzeroV eSh (by simp [eSh, edgeOfAdjacent])] at hadd
      exact zmod2_eq_of_add_eq_zero hadd
    have hconst : ∀ t (ht : t < k), coeff (F ⟨t, ht⟩).val = coeff (F ⟨0, by omega⟩).val := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hrot : finRotate k ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
          apply Fin.ext
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          exact Nat.mod_eq_of_lt hj
        rw [← hrot, ← hF_step ⟨j, by omega⟩]
        exact ih (by omega)
    let i1 := F.symm ⟨f1, hf1⟩
    let i2 := F.symm ⟨f2, hf2⟩
    have h1 : (F i1).val = f1 := congrArg Subtype.val (F.apply_symm_apply ⟨f1, hf1⟩)
    have h2 : (F i2).val = f2 := congrArg Subtype.val (F.apply_symm_apply ⟨f2, hf2⟩)
    rw [← h1, ← h2]
    have hc1 := hconst i1.val i1.isLt
    have hc2 := hconst i2.val i2.isLt
    exact hc1.trans hc2.symm
  -- Part 3: untouched shell site has `coeff = 0` on all incident faces
  have hPart3 : ∀ z ∈ ShellSites D, (∀ e : Edge D.center, z ∈ e.val → cycle e = 0) →
      ∀ f : D.Face, z ∈ f.val → coeff f = 0 := by
    intro z hzS hzeroZ f hzf
    obtain ⟨hzI, o, hoB, hadj⟩ := (mem_ShellSites_iff D z).mp hzS
    obtain ⟨f0, hf0z, hf0o⟩ : ∃ f0 : D.Face, z ∈ f0.val ∧ o ∈ f0.val := by
      have hvNb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hzI
      let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hvNb ⟨o, hadj⟩
      refine ⟨st.face.val, st.face.property, ?_⟩
      rw [st.complete_faces]; simp
    have heq := hPart2 z hzI hzeroZ f f0 hzf hf0z
    rw [heq]
    exact hPart1 f0 o hoB hf0o
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Construct a closed `ZMod 2` cycle `cycle: Edge D.center → ZMod 2` from any
simple cycle `vs: List (Fin D.m)` (`3 ≤ vs.length`, `vs.Nodup`) whose cyclic
consecutive pairs are Voronoi-adjacent. -/
theorem exists_filling_of_simple_cycle {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vs : List (Fin D.m)) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hadj : ∀ i (hi : i < vs.length),
      VoronoiAdjacent D.center (vs[i]'hi) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))) :
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun i =>
        {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cycle : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    ∃ coeff : D.Face → ZMod 2,
      (∑ f : D.Face, coeff f • faceBoundary f) = cycle ∧
      (∀ i : Fin vs.length,
        cycle (edgeOfAdjacent (hadj i.val i.isLt)) = 1) ∧
      (∀ e : Edge D.center, cycle e ≠ 0 → e.val ⊆ vs.toFinset) := by
  intro edgeSet cycle
  have hcyc_closed :
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence
        (Edge.src (c := D.center)) Edge.dst).mulVecLin cycle = 0 := by
    funext v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      VoronoiCycleFilling.incidence_entry]
    -- Rewrite sum as `(Finset.univ.filter fun e: Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet).card`
    have hsum_eq :
        (∑ e : Edge D.center, (if v ∈ e.val then (1 : ZMod 2) else 0) * cycle e) =
        ((Finset.univ.filter fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet).card : ZMod 2) := by
      have hterm (e : Edge D.center) :
          (if v ∈ e.val then (1 : ZMod 2) else 0) * cycle e =
            if v ∈ e.val ∧ e.val ∈ edgeSet then (1 : ZMod 2) else 0 := by
        dsimp only [cycle]
        by_cases h1 : v ∈ e.val <;> by_cases h2 : e.val ∈ edgeSet <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
      simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hv : v ∈ vs
    · obtain ⟨k, hkLt, hkEq⟩ := List.mem_iff_getElem.mp hv
      let kPrev : Fin vs.length := ⟨(k + vs.length - 1) % vs.length, Nat.mod_lt _ (by omega)⟩
      let kCur : Fin vs.length := ⟨k, hkLt⟩
      let e1 : Edge D.center := edgeOfAdjacent (hadj kPrev.val kPrev.isLt)
      let e2 : Edge D.center := edgeOfAdjacent (hadj kCur.val kCur.isLt)
      have hnextPrev : (kPrev.val + 1) % vs.length = k := by
        dsimp only [kPrev]
        rw [Nat.mod_add_mod, show k + vs.length - 1 + 1 = k + vs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
      have hne_prev_next : kPrev.val ≠ (k + 1) % vs.length := by
        dsimp only [kPrev]
        by_cases h0 : k = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hl : k + 1 < vs.length
          · rw [show k + vs.length - 1 = (k - 1) + vs.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]; omega
          · have hkl : k + 1 = vs.length := by omega
            rw [hkl, Nat.mod_self, show k + vs.length - 1 = (k - 1) + vs.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have he1_ne_e2 : e1 ≠ e2 := by
        intro hEq
        have hval := congrArg Subtype.val hEq
        dsimp only [e1, e2, edgeOfAdjacent] at hval
        have hmem : vs[kPrev.val]'kPrev.isLt ∈
            ({vs[kCur.val]'kCur.isLt, vs[(kCur.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} :
              Finset (Fin D.m)) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hA | hB
        · have hinj := List.nodup_iff_injective_getElem.mp hnodup
          have hidx := congrArg Fin.val (hinj (a₁ := kPrev) (a₂ := kCur) hA)
          have h1 : kPrev.val = k := hidx
          have h2 : (kPrev.val + 1) % vs.length = kPrev.val := hnextPrev.trans h1.symm
          have hlt := kPrev.isLt
          by_cases hc : kPrev.val + 1 < vs.length
          · rw [Nat.mod_eq_of_lt hc] at h2; omega
          · have : kPrev.val + 1 = vs.length := by omega
            rw [this, Nat.mod_self] at h2; omega
        · have hinj := List.nodup_iff_injective_getElem.mp hnodup
          have hidx := congrArg Fin.val (hinj (a₁ := kPrev)
            (a₂ := ⟨(kCur.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) hB)
          exact hne_prev_next hidx
      have hfilt_eq : Finset.univ.filter (fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet) =
          {e1, e2} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, edgeSet, Finset.mem_image]
        constructor
        · rintro ⟨hve, i, hiEq⟩
          rw [← hiEq] at hve
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with h1 | h2
          · right
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hik : i.val = k := congrArg Fin.val (hinj (a₁ := i) (a₂ := kCur)
              (h1.symm.trans hkEq.symm))
            apply Subtype.ext
            rw [← hiEq]
            dsimp only [e2, edgeOfAdjacent, kCur]
            simp only [hik]
          · left
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hik : (i.val + 1) % vs.length = k := congrArg Fin.val
              (hinj (a₁ := ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := kCur)
                (h2.symm.trans hkEq.symm))
            have hiPrev : i.val = kPrev.val := by
              have hiLt := i.isLt
              dsimp only [kPrev]
              by_cases h0 : k = 0
              · rw [h0] at hik ⊢
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
                by_cases hc : i.val + 1 < vs.length
                · rw [Nat.mod_eq_of_lt hc] at hik; omega
                · omega
              · rw [show k + vs.length - 1 = (k - 1) + vs.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                by_cases hc : i.val + 1 < vs.length
                · rw [Nat.mod_eq_of_lt hc] at hik; omega
                · have : i.val + 1 = vs.length := by omega
                  rw [this, Nat.mod_self] at hik; omega
            apply Subtype.ext
            rw [← hiEq]
            dsimp only [e1, edgeOfAdjacent]
            simp only [hiPrev]
        · rintro (rfl | rfl)
          · refine ⟨?_, kPrev, rfl⟩
            dsimp only [e1, edgeOfAdjacent]
            rw [Finset.mem_insert, Finset.mem_singleton]
            right; rw [← hkEq]; congr 1; exact hnextPrev.symm
          · refine ⟨?_, kCur, rfl⟩
            dsimp only [e2, edgeOfAdjacent, kCur]
            rw [Finset.mem_insert, Finset.mem_singleton]
            left; exact hkEq.symm
      rw [hfilt_eq, Finset.card_pair he1_ne_e2]
      decide
    · have hempty : Finset.univ.filter (fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ ⟨hve, hmem⟩
        obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hmem
        rw [← hiEq, Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact hv (List.getElem_mem _)
        · exact hv (List.getElem_mem _)
      rw [hempty, Finset.card_empty]
      rfl
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cycle hcyc_closed
  refine ⟨coeff, hfill, ?_, ?_⟩
  · intro i
    dsimp only [cycle]
    have hmem : (edgeOfAdjacent (hadj i.val i.isLt)).val ∈ edgeSet :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp [hmem]
  · intro e hne
    dsimp only [cycle] at hne
    have hmem : e.val ∈ edgeSet := by
      by_contra hnot; simp [hnot] at hne
    obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hmem
    rw [← hiEq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl <;> exact List.getElem_mem _

/-! ### Unconditional Chordlessness & Sector Separation on `TwoDeepSectorData D bridge` -/

/-- Around `d0`, the shell chain `core0: Fin (a0 + 1) → Fin D.m` is strictly chordless. -/
theorem core0_chordless {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (i j : Fin (S.a0 + 1)) :
    VoronoiAdjacent D.center (S.core0 i) (S.core0 j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · intro hadj
    obtain ⟨f, hf⟩ := three_cycle_is_face D (S.core0_adj_d0 i) hadj (S.core0_adj_d0 j).symm
    have hnot_d1 : bridge.d1 ∉ f.val := by
      rw [hf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨bridge.d0_ne_d1.symm,
        fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell i) (h ▸ bridge.d1_mem_deep),
        fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell j) (h ▸ bridge.d1_mem_deep)⟩
    have hfSec : f ∈ bridge.sector0Faces := by
      simp only [TwoDeepBridge.sector0Faces, Finset.mem_sdiff, incidentFaces, actualDelaunayFaces,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨by rw [hf]; simp, ?_, ?_⟩
      · rintro rfl; exact hnot_d1 (by rw [bridge.fX_val]; simp)
      · rintro rfl; exact hnot_d1 (by rw [bridge.fY_val]; simp)
    rw [← S.dss0_image] at hfSec
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hfSec
    have hval := S.dss0_val r
    rw [hf] at hval
    have hi_mem : S.core0 i ∈ ({bridge.d0, S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by
      rw [← hval]; simp
    have hj_mem : S.core0 j ∈ ({bridge.d0, S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by
      rw [← hval]; simp
    have hne0_i : S.core0 i ≠ bridge.d0 := (S.core0_adj_d0 i).1.symm
    have hne0_j : S.core0 j ≠ bridge.d0 := (S.core0_adj_d0 j).1.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
    have hi' := hi_mem.resolve_left hne0_i
    have hj' := hj_mem.resolve_left hne0_j
    have hij : i ≠ j := fun h => hadj.1 (congrArg S.core0 h)
    rcases hi' with hi1 | hi2 <;> rcases hj' with hj1 | hj2
    · exact (hij (S.core0_inj (hi1.trans hj1.symm))).elim
    · left
      have h1 := congrArg Fin.val (S.core0_inj hi1)
      have h2 := congrArg Fin.val (S.core0_inj hj2)
      simp at h1 h2; omega
    · right
      have h1 := congrArg Fin.val (S.core0_inj hi2)
      have h2 := congrArg Fin.val (S.core0_inj hj1)
      simp at h1 h2; omega
    · exact (hij (S.core0_inj (hi2.trans hj2.symm))).elim
  · rintro (h | h)
    · let r : Fin S.a0 := ⟨i.val, by have := j.isLt; omega⟩
      have hi_eq : i = r.castSucc := Fin.ext rfl
      have hj_eq : j = r.succ := Fin.ext (by simp [r, h])
      rw [hi_eq, hj_eq]
      have hne : S.core0 r.castSucc ≠ S.core0 r.succ :=
        S.core0_inj.ne (by intro hEq; have := congrArg Fin.val hEq; simp at this)
      exact adjacent_of_face D (S.dss0 r) hne (by rw [S.dss0_val r]; simp) (by rw [S.dss0_val r]; simp)
    · let r : Fin S.a0 := ⟨j.val, by have := i.isLt; omega⟩
      have hj_eq : j = r.castSucc := Fin.ext rfl
      have hi_eq : i = r.succ := Fin.ext (by simp [r, h])
      rw [hi_eq, hj_eq]
      have hne : S.core0 r.succ ≠ S.core0 r.castSucc :=
        S.core0_inj.ne (by intro hEq; have := congrArg Fin.val hEq; simp at this)
      exact adjacent_of_face D (S.dss0 r) hne (by rw [S.dss0_val r]; simp) (by rw [S.dss0_val r]; simp)

/-- Around `d1`, the shell chain `core1: Fin (a1 + 1) → Fin D.m` is strictly chordless. -/
theorem core1_chordless {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (i j : Fin (S.a1 + 1)) :
    VoronoiAdjacent D.center (S.core1 i) (S.core1 j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  core0_chordless S.swapBoth i j

/-- Unconditionally on any adjacent two-deep cover, the two port sites `pX` and `pY`
are NOT Voronoi-adjacent (since `a0 ≥ 2`). -/
theorem pX_not_adj_pY {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    ¬ VoronoiAdjacent D.center bridge.pX bridge.pY := by
  intro hadj
  rw [← S.core0_start, ← S.core0_end] at hadj
  have h := (core0_chordless S 0 ⟨S.a0, Nat.lt_succ_self S.a0⟩).mp hadj
  have := S.a0_ge_two
  simp at h; omega

/-- Helper: walking along `S.dss0` around `d0`, if a `ZMod 2` face filling `coeff`
vanishes on no edges incident to `d0` except `{d0, core0 r0}` and `{d0, core0 r1}` (or `{d0, d1}`),
then `coeff` is constant on each uninterrupted interval of `dss0`. -/
private theorem dss0_coeff_step {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle) :
    (∀ r : Fin S.a0,
      ∀ hr : r.val + 1 < S.a0,
      cycle (edgeOfAdjacent (S.core0_adj_d0 r.succ)) = 0 →
      coeff (S.dss0 r) = coeff (S.dss0 ⟨r.val + 1, hr⟩)) ∧
    (cycle (edgeOfAdjacent (S.core0_adj_d0 0)) = 0 →
      coeff bridge.fX = coeff (S.dss0 ⟨0, by have := S.a0_ge_two; omega⟩)) ∧
    (cycle (edgeOfAdjacent (S.core0_adj_d0 ⟨S.a0, Nat.lt_succ_self S.a0⟩)) = 0 →
      coeff (S.dss0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩) = coeff bridge.fY) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hcy0
    have hne : S.dss0 r ≠ S.dss0 ⟨r.val + 1, hr⟩ :=
      S.dss0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have ht1 : touch (S.dss0 r) (edgeOfAdjacent (S.core0_adj_d0 r.succ)) := by
      rw [touch, edgeOfAdjacent, S.dss0_val r]; simp [Finset.insert_subset_iff]
    have ht2 : touch (S.dss0 ⟨r.val + 1, hr⟩) (edgeOfAdjacent (S.core0_adj_d0 r.succ)) := by
      rw [touch, edgeOfAdjacent, S.dss0_val ⟨r.val + 1, hr⟩]
      have heq : (⟨r.val + 1, hr⟩ : Fin S.a0).castSucc = r.succ := Fin.ext rfl
      rw [heq]; simp [Finset.insert_subset_iff]
    have hadd := filling_pair_add D hfill hne ht1 ht2
    rw [hcy0] at hadd
    exact zmod2_eq_of_add_eq_zero hadd
  · intro hcy0
    let r0 : Fin S.a0 := ⟨0, by have := S.a0_ge_two; omega⟩
    have hne : bridge.fX ≠ S.dss0 r0 := by
      intro hEq
      have hmem : S.dss0 r0 ∈ bridge.sector0Faces := by
        rw [← S.dss0_image]; exact Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩
      rw [← hEq, TwoDeepBridge.sector0Faces, Finset.mem_sdiff] at hmem
      exact hmem.2 (by simp)
    have ht1 : touch bridge.fX (edgeOfAdjacent (S.core0_adj_d0 0)) := by
      simp only [touch, edgeOfAdjacent, S.core0_start, bridge.fX_val,
        Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
    have ht2 : touch (S.dss0 r0) (edgeOfAdjacent (S.core0_adj_d0 0)) := by
      rw [touch, edgeOfAdjacent, S.dss0_val r0]
      have h0 : r0.castSucc = (0 : Fin (S.a0 + 1)) := Fin.ext rfl
      rw [h0]; simp [Finset.insert_subset_iff]
    have hadd := filling_pair_add D hfill hne ht1 ht2
    rw [hcy0] at hadd
    exact zmod2_eq_of_add_eq_zero hadd
  · intro hcy0
    let rLast : Fin S.a0 := ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩
    have hne : S.dss0 rLast ≠ bridge.fY := by
      intro hEq
      have hmem : S.dss0 rLast ∈ bridge.sector0Faces := by
        rw [← S.dss0_image]; exact Finset.mem_image.mpr ⟨rLast, Finset.mem_univ _, rfl⟩
      rw [hEq, TwoDeepBridge.sector0Faces, Finset.mem_sdiff] at hmem
      exact hmem.2 (by simp)
    have ht1 : touch (S.dss0 rLast) (edgeOfAdjacent (S.core0_adj_d0 ⟨S.a0, Nat.lt_succ_self S.a0⟩)) := by
      rw [touch, edgeOfAdjacent, S.dss0_val rLast]
      have hL : rLast.succ = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by have := S.a0_ge_two; simp [rLast]; omega)
      rw [hL]; simp [Finset.insert_subset_iff]
    have ht2 : touch bridge.fY (edgeOfAdjacent (S.core0_adj_d0 ⟨S.a0, Nat.lt_succ_self S.a0⟩)) := by
      simp only [touch, edgeOfAdjacent, S.core0_end, bridge.fY_val,
        Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
    have hadd := filling_pair_add D hfill hne ht1 ht2
    rw [hcy0] at hadd
    exact zmod2_eq_of_add_eq_zero hadd

/-- Two distinct vertices `u, v ∈ deepShellSites D` are consecutive along the
deep-shell cycle (`core0` or `core1`). -/
def CoreConsecutive {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (u v : Fin D.m) : Prop :=
  (∃ r : Fin S.a0, ({u, v} : Finset (Fin D.m)) = {S.core0 r.castSucc, S.core0 r.succ}) ∨
  (∃ r : Fin S.a1, ({u, v} : Finset (Fin D.m)) = {S.core1 r.castSucc, S.core1 r.succ})

theorem CoreConsecutive.symm {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {u v : Fin D.m}
    (h : CoreConsecutive S u v) : CoreConsecutive S v u := by
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, by rwa [Finset.pair_comm]⟩
  · exact Or.inr ⟨r, by rwa [Finset.pair_comm]⟩

theorem CoreConsecutive.swapBoth_iff {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {u v : Fin D.m} :
    CoreConsecutive S.swapBoth u v ↔ CoreConsecutive S u v := by
  unfold CoreConsecutive TwoDeepSectorData.swapBoth
  exact Or.comm

/-- Helper: no simple path through `pureShellSites D` connects two non-consecutive
vertices `core0 i0` and `core0 i1` (`i0 < i1`) on sector `0`. -/
private theorem no_pureShell_path_core0 {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge)
    (p : List (Fin D.m)) (hplen : 2 ≤ p.length) (hpnd : p.Nodup)
    (hpint : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D)
    (hpadj : ∀ i (hi : i + 1 < p.length),
      VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi))
    (i0 i1 : Fin (S.a0 + 1))
    (hi0 : S.core0 i0 = p[0]'(by omega))
    (hi1 : S.core0 i1 = p[p.length - 1]'(by omega))
    (hlt : i0.val < i1.val) :
    CoreConsecutive S (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := by
  by_cases hcon : i0.val + 1 = i1.val
  · left
    refine ⟨⟨i0.val, by have := i1.isLt; omega⟩, ?_⟩
    have h0 : (⟨i0.val, by have := i1.isLt; omega⟩ : Fin S.a0).castSucc = i0 := Fin.ext rfl
    have h1 : (⟨i0.val, by have := i1.isLt; omega⟩ : Fin S.a0).succ = i1 := Fin.ext (by simp [hcon])
    rw [h0, h1, hi0, hi1]
  · exfalso
    let vs : List (Fin D.m) := bridge.d0 :: p
    have hvs_len : 3 ≤ vs.length := by simp [vs]; omega
    have hp_shell : ∀ x ∈ p, x ∈ ShellSites D := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : k = 0
      · subst h0; rw [← hi0]; exact S.core0_shell i0
      · by_cases hl : k = p.length - 1
        · subst hl; rw [← hi1]; exact S.core0_shell i1
        · exact (Finset.mem_filter.mp (hpint k hk (by omega) (by omega))).1
    have hd0_not_p : bridge.d0 ∉ p := fun hm =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hm) bridge.d0_mem_deep
    have hvs_nd : vs.Nodup := List.nodup_cons.mpr ⟨hd0_not_p, hpnd⟩
    have hvs_adj : ∀ k (hk : k < vs.length),
        VoronoiAdjacent D.center (vs[k]'hk) (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk
      cases k with
      | zero =>
        have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, List.getElem_cons_zero, h1, List.getElem_cons_succ]
        rw [← hi0]; exact S.core0_adj_d0 i0
      | succ m =>
        have hm : m < p.length := by simp [vs] at hk; omega
        by_cases hlast : m + 1 = p.length
        · have hmod : (m + 1 + 1) % vs.length = 0 := by
            have : m + 1 + 1 = vs.length := by simp [vs]; omega
            rw [this, Nat.mod_self]
          simp only [vs, hmod, List.getElem_cons_succ, List.getElem_cons_zero]
          have hmEq : m = p.length - 1 := by omega
          have : p[m]'hm = p[p.length - 1]'(by omega) := by congr 1
          rw [this, ← hi1]
          exact (S.core0_adj_d0 i1).symm
        · have hmod : (m + 1 + 1) % vs.length = m + 2 :=
            Nat.mod_eq_of_lt (by simp [vs]; omega)
          simp only [vs, hmod, List.getElem_cons_succ]
          exact hpadj m (by omega)
    obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
    have hintCycle : ∀ e : Edge D.center,
        (if e.val ∈ (Finset.univ : Finset (Fin vs.length)).image (fun i =>
            {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
          then (1 : ZMod 2) else 0) ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hmem := List.mem_toFinset.mp (hcycSub e hne hx)
      rcases List.mem_cons.mp hmem with rfl | hxp
      · exact DeepSites_subset_interior D bridge.d0_mem_deep
      · exact ShellSites_subset_interior D (hp_shell x hxp)
    have hsep := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    let mid : Fin (S.a0 + 1) := ⟨i0.val + 1, by have := i1.isLt; omega⟩
    have hmid_not_vs : S.core0 mid ∉ vs := by
      intro hm
      rcases List.mem_cons.mp hm with hEq | hmp
      · exact (S.core0_adj_d0 mid).1 hEq.symm
      · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmp
        by_cases h0 : k = 0
        · subst h0
          have := S.core0_inj (hi0.trans hkEq)
          have := congrArg Fin.val this; simp [mid] at this
        · by_cases hl : k = p.length - 1
          · subst hl
            have := S.core0_inj (hi1.trans hkEq)
            have := congrArg Fin.val this; simp [mid] at this; omega
          · have hpure := hpint k hk (by omega) (by omega)
            rw [hkEq] at hpure
            have hdeepSh : S.core0 mid ∈ deepShellSites D :=
              Finset.mem_filter.mpr ⟨S.core0_shell mid, bridge.d0, bridge.d0_mem_deep,
                (S.core0_adj_d0 mid).symm⟩
            exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hdeepSh hpure
    have hmid_zero : ∀ e : Edge D.center, S.core0 mid ∈ e.val →
        (if e.val ∈ (Finset.univ : Finset (Fin vs.length)).image (fun i =>
            {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
          then (1 : ZMod 2) else 0) = 0 := by
      intro e hme
      by_contra hne
      exact hmid_not_vs (List.mem_toFinset.mp (hcycSub e hne hme))
    let rMid : Fin S.a0 := ⟨i0.val, by have := i1.isLt; omega⟩
    have hc_dssMid : coeff (S.dss0 rMid) = 0 := by
      apply hsep.2.2 (S.core0 mid) (S.core0_shell mid) hmid_zero
      rw [S.dss0_val rMid]
      have : rMid.succ = mid := Fin.ext rfl
      rw [this]; simp
    have he0_one : (if (edgeOfAdjacent (S.core0_adj_d0 i0)).val ∈
        (Finset.univ : Finset (Fin vs.length)).image (fun i =>
          {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
        then (1 : ZMod 2) else 0) = 1 := by
      have h1 := hcyc1 ⟨0, by omega⟩
      have heq : (edgeOfAdjacent (hvs_adj 0 (by omega))).val =
          (edgeOfAdjacent (S.core0_adj_d0 i0)).val := by
        have hmod : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [edgeOfAdjacent, vs, List.getElem_cons_zero, hmod, List.getElem_cons_succ, ← hi0]
      simpa [heq] using h1
    have hnot_lt_i0 (t : Fin (S.a0 + 1)) (ht : t.val < i0.val) : S.core0 t ∉ vs := by
      intro hm
      rcases List.mem_cons.mp hm with hEq | hmp
      · exact (S.core0_adj_d0 t).1 hEq.symm
      · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmp
        by_cases h0 : k = 0
        · subst h0
          have := congrArg Fin.val (S.core0_inj (hi0.trans hkEq)); omega
        · by_cases hl : k = p.length - 1
          · subst hl
            have := congrArg Fin.val (S.core0_inj (hi1.trans hkEq)); omega
          · have hpure := hpint k hk (by omega) (by omega)
            rw [hkEq] at hpure
            exact Finset.disjoint_left.mp S.shellSites_eq_union.2
              (Finset.mem_filter.mpr ⟨S.core0_shell t, bridge.d0, bridge.d0_mem_deep,
                (S.core0_adj_d0 t).symm⟩) hpure
    by_cases hi0_pos : 0 < i0.val
    · let rPrev : Fin S.a0 := ⟨i0.val - 1, by have := i0.isLt; omega⟩
      have hprev_zero : coeff (S.dss0 rPrev) = 0 := by
        apply hsep.2.2 (S.core0 rPrev.castSucc) (S.core0_shell rPrev.castSucc)
        · intro e hme; by_contra hne
          exact hnot_lt_i0 rPrev.castSucc (show i0.val - 1 < i0.val by omega)
            (List.mem_toFinset.mp (hcycSub e hne hme))
        · rw [S.dss0_val rPrev]; simp
      have hneF : S.dss0 rPrev ≠ S.dss0 rMid :=
        S.dss0_inj.ne (by intro h; have := congrArg Fin.val h; simp [rPrev, rMid] at this; omega)
      have ht1 : touch (S.dss0 rPrev) (edgeOfAdjacent (S.core0_adj_d0 i0)) := by
        rw [touch, edgeOfAdjacent, S.dss0_val rPrev]
        have : rPrev.succ = i0 := Fin.ext (by simp [rPrev]; omega)
        rw [this]; simp [Finset.insert_subset_iff]
      have ht2 : touch (S.dss0 rMid) (edgeOfAdjacent (S.core0_adj_d0 i0)) := by
        rw [touch, edgeOfAdjacent, S.dss0_val rMid]
        have : rMid.castSucc = i0 := Fin.ext rfl
        rw [this]; simp [Finset.insert_subset_iff]
      have hadd := filling_pair_add D hfill hneF ht1 ht2
      rw [hprev_zero, hc_dssMid, zero_add, he0_one] at hadd
      exact zero_ne_one hadd
    · have hi0_eq0 : i0 = 0 := Fin.ext (show i0.val = 0 by omega)
      have hneF : bridge.fX ≠ S.dss0 rMid := by
        intro hEq
        have hmem : S.dss0 rMid ∈ bridge.sector0Faces := by
          rw [← S.dss0_image]; exact Finset.mem_image.mpr ⟨rMid, Finset.mem_univ _, rfl⟩
        rw [← hEq, TwoDeepBridge.sector0Faces, Finset.mem_sdiff] at hmem
        exact hmem.2 (by simp)
      have ht1 : touch bridge.fX (edgeOfAdjacent (S.core0_adj_d0 i0)) := by
        subst hi0_eq0
        simp only [touch, edgeOfAdjacent, S.core0_start, bridge.fX_val,
          Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
      have ht2 : touch (S.dss0 rMid) (edgeOfAdjacent (S.core0_adj_d0 i0)) := by
        rw [touch, edgeOfAdjacent, S.dss0_val rMid]
        have : rMid.castSucc = i0 := Fin.ext rfl
        rw [this]; simp [Finset.insert_subset_iff]
      have hadd := filling_pair_add D hfill hneF ht1 ht2
      rw [hc_dssMid, add_zero, he0_one] at hadd
      have hd1_not_vs : bridge.d1 ∉ vs := by
        intro hm
        rcases List.mem_cons.mp hm with hEq | hmp
        · exact bridge.d0_ne_d1 hEq.symm
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hmp) bridge.d1_mem_deep
      have hd1_zero : ∀ e : Edge D.center, bridge.d1 ∈ e.val →
          (if e.val ∈ (Finset.univ : Finset (Fin vs.length)).image (fun i =>
              {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
            then (1 : ZMod 2) else 0) = 0 := by
        intro e hme; by_contra hne
        exact hd1_not_vs (List.mem_toFinset.mp (hcycSub e hne hme))
      let r10 : Fin S.a1 := ⟨0, by have := S.a1_ge_two; omega⟩
      have hc_dss1 : coeff (S.dss1 r10) = 1 := by
        have heq := hsep.2.1 bridge.d1 (DeepSites_subset_interior D bridge.d1_mem_deep) hd1_zero
          bridge.fX (S.dss1 r10) (by rw [bridge.fX_val]; simp) (by rw [S.dss1_val r10]; simp)
        exact heq.symm.trans hadd
      have hc1_not_vs : S.core1 r10.succ ∉ vs := by
        intro hm
        have hmemIC1 : S.core1 r10.succ ∈ S.internalCore1 :=
          Finset.mem_image.mpr ⟨r10.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [r10]; exact S.a1_ge_two⟩, rfl⟩
        rcases List.mem_cons.mp hm with hEq | hmp
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D)
            (S.core1_shell r10.succ) (hEq.symm ▸ bridge.d0_mem_deep)
        · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmp
          by_cases h0 : k = 0
          · subst h0
            have hEq0 : S.core1 r10.succ = S.core0 i0 := hkEq.symm.trans hi0.symm
            rw [hi0_eq0, S.core0_start] at hEq0
            exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp)
              (hEq0 ▸ hmemIC1)
          · by_cases hl : k = p.length - 1
            · subst hl
              have hEq1 : S.core1 r10.succ = S.core0 i1 := hkEq.symm.trans hi1.symm
              by_cases h1end : i1.val = S.a0
              · have : i1 = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext h1end
                rw [this, S.core0_end] at hEq1
                exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp)
                  (hEq1 ▸ hmemIC1)
              · have hmemIC0 : S.core0 i1 ∈ S.internalCore0 :=
                  Finset.mem_image.mpr ⟨i1, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by have := i1.isLt; omega⟩, rfl⟩
                exact Finset.disjoint_left.mp S.internalCore0_disjoint_internalCore1
                  hmemIC0 (hEq1 ▸ hmemIC1)
            · have hpure := hpint k hk (by omega) (by omega)
              rw [hkEq] at hpure
              exact Finset.disjoint_left.mp S.shellSites_eq_union.2
                (Finset.mem_filter.mpr ⟨S.core1_shell r10.succ, bridge.d1, bridge.d1_mem_deep,
                  (S.core1_adj_d1 r10.succ).symm⟩) hpure
      have hc1_zero : coeff (S.dss1 r10) = 0 := by
        apply hsep.2.2 (S.core1 r10.succ) (S.core1_shell r10.succ)
        · intro e hme; by_contra hne
          exact hc1_not_vs (List.mem_toFinset.mp (hcycSub e hne hme))
        · rw [S.dss1_val r10]; simp
      rw [hc1_zero] at hc_dss1
      exact zero_ne_one hc_dss1

/-- **Unconditional Planar Sector-Separation Theorem on Raw `D`**:
NO simple path `u = w_0 — w_1 — ... — w_t = v` (`t ≥ 1`) with endpoints
`u, v ∈ deepShellSites D` (`u ≠ v`) and internal vertices in `pureShellSites D`
can connect two non-consecutive vertices of the deep-shell cycle (`core0` / `core1`). -/
theorem no_pureShell_path_between_nonconsecutive_core {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge)
    (path : List (Fin D.m)) (hlen : 2 ≤ path.length) (hnodup : path.Nodup)
    (hStart : path[0]'(by omega) ∈ deepShellSites D)
    (hEnd : path[path.length - 1]'(by omega) ∈ deepShellSites D)
    (hInt : ∀ i (hi : i < path.length), 0 < i → i < path.length - 1 →
      path[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < path.length),
      VoronoiAdjacent D.center (path[i]'(by omega)) (path[i + 1]'hi)) :
    CoreConsecutive S (path[0]'(by omega)) (path[path.length - 1]'(by omega)) := by
  let u := path[0]'(by omega)
  let v := path[path.length - 1]'(by omega)
  have huv : u ≠ v := by
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨path.length - 1, by omega⟩) hEq)
    dsimp only at this; omega
  have hmem_core0_or_1 (x : Fin D.m) (hx : x ∈ deepShellSites D) :
      (∃ i : Fin (S.a0 + 1), S.core0 i = x) ∨
      (∃ j : Fin (S.a1 + 1), 1 ≤ j.val ∧ j.val < S.a1 ∧ S.core1 j = x) := by
    rw [S.deepShellSites_eq_union] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((rfl | rfl) | hx0) | hx1
    · exact Or.inl ⟨0, S.core0_start⟩
    · exact Or.inl ⟨⟨S.a0, Nat.lt_succ_self S.a0⟩, S.core0_end⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx0; exact Or.inl ⟨i, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
      have hjb := (Finset.mem_filter.mp hj).2
      exact Or.inr ⟨j, hjb.1, hjb.2, rfl⟩
  have hCrossSector :
      ∀ (p : List (Fin D.m)) (hplen : 2 ≤ p.length), p.Nodup →
        (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) →
        (∀ i (hi : i + 1 < p.length),
          VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) →
        p[0]'(by omega) ∈ S.internalCore0 →
        p[p.length - 1]'(by omega) ∈ S.internalCore1 → False := by
    intro p hplen hpnd hpint hpadj hu0 hv1
    obtain ⟨i0, _, hi0Eq⟩ := Finset.mem_image.mp hu0
    obtain ⟨i1, _, hi1Eq⟩ := Finset.mem_image.mp hv1
    have hp_shell : ∀ x ∈ p, x ∈ ShellSites D := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : k = 0
      · subst h0; exact S.internalCore0_subset_shell hu0
      · by_cases hl : k = p.length - 1
        · subst hl; exact S.internalCore1_subset_shell hv1
        · exact (Finset.mem_filter.mp (hpint k hk (by omega) (by omega))).1
    let vs : List (Fin D.m) := bridge.d0 :: (p ++ [bridge.d1])
    have hvs_len : 4 ≤ vs.length := by simp [vs]; omega
    have hd0_not_p : bridge.d0 ∉ p := fun hm =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hm) bridge.d0_mem_deep
    have hd1_not_p : bridge.d1 ∉ p := fun hm =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hm) bridge.d1_mem_deep
    have hvs_nd : vs.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, ?_⟩⟩
      · simp [hd0_not_p, bridge.d0_ne_d1]
      · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
        intro hEq; exact hd1_not_p (hEq ▸ hx)
    have hvs_adj : ∀ k (hk : k < vs.length),
        VoronoiAdjacent D.center (vs[k]'hk) (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk
      cases k with
      | zero =>
        have h1 : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, List.getElem_cons_zero, h1, List.getElem_cons_succ,
          List.getElem_append_left (show 0 < p.length by omega)]
        rw [← hi0Eq]; exact S.core0_adj_d0 i0
      | succ m =>
        have hm : m < p.length + 1 := by simp [vs] at hk; omega
        by_cases hmp : m < p.length
        · by_cases hlast : m + 1 = p.length
          · have hmod : (m + 1 + 1) % vs.length = p.length + 1 := by
              rw [hlast]; exact Nat.mod_eq_of_lt (by simp [vs])
            simp only [vs, hmod, List.getElem_cons_succ,
              List.getElem_append_left hmp,
              List.getElem_append_right (le_refl p.length), Nat.sub_self, List.getElem_singleton]
            have hmEq : m = p.length - 1 := by omega
            have : p[m]'hmp = p[p.length - 1]'(by omega) := by congr 1
            rw [this, ← hi1Eq]; exact (S.core1_adj_d1 i1).symm
          · have hmod : (m + 1 + 1) % vs.length = m + 2 :=
              Nat.mod_eq_of_lt (by simp [vs]; omega)
            simp only [vs, hmod, List.getElem_cons_succ,
              List.getElem_append_left hmp,
              List.getElem_append_left (show m + 1 < p.length by omega)]
            exact hpadj m (by omega)
        · have hmEq : m = p.length := by omega
          have hmod : (m + 1 + 1) % vs.length = 0 := by
            have : m + 1 + 1 = vs.length := by simp [vs]; omega
            rw [this, Nat.mod_self]
          simp only [vs, hmod, List.getElem_cons_succ, List.getElem_cons_zero,
            List.getElem_append_right (by omega : p.length ≤ m)]
          have hsub : m - p.length = 0 := by omega
          simp only [hsub, List.getElem_singleton]
          exact bridge.deep_adj.symm
    obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ :=
      exists_filling_of_simple_cycle D vs (by omega) hvs_nd hvs_adj
    have hintCycle : ∀ e : Edge D.center,
        (if e.val ∈ (Finset.univ : Finset (Fin vs.length)).image (fun i =>
            {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
          then (1 : ZMod 2) else 0) ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hmem := List.mem_toFinset.mp (hcycSub e hne hx)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact DeepSites_subset_interior D bridge.d0_mem_deep
      · rcases List.mem_append.mp hrest with hxp | hxd1
        · exact ShellSites_subset_interior D (hp_shell x hxp)
        · rw [List.mem_singleton.mp hxd1]; exact DeepSites_subset_interior D bridge.d1_mem_deep
    have hsep := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    have hport_not_vs (z : Fin D.m) (hzP : z ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m))) :
        z ∉ vs := by
      have hzSh : z ∈ ShellSites D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · exact bridge.pX_shell
        · exact bridge.pY_shell
      intro hm
      rcases List.mem_cons.mp hm with hEq | hrest
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hzSh (hEq.symm ▸ bridge.d0_mem_deep)
      · rcases List.mem_append.mp hrest with hxp | hxd1
        · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hxp
          by_cases h0 : k = 0
          · subst h0
            exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 hzP (hkEq ▸ hu0)
          · by_cases hl : k = p.length - 1
            · subst hl
              exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 hzP (hkEq ▸ hv1)
            · have hpure := hpint k hk (by omega) (by omega)
              rw [hkEq] at hpure
              have hdeepSh : z ∈ deepShellSites D := by
                rw [S.deepShellSites_eq_union]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ hzP)
              exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hdeepSh hpure
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hzSh
            (List.mem_singleton.mp hxd1 ▸ bridge.d1_mem_deep)
    have hfX_zero : coeff bridge.fX = 0 := by
      apply hsep.2.2 bridge.pX bridge.pX_shell
      · intro e hme; by_contra hne
        exact hport_not_vs bridge.pX (by simp) (List.mem_toFinset.mp (hcycSub e hne hme))
      · rw [bridge.fX_val]; simp
    have hfY_zero : coeff bridge.fY = 0 := by
      apply hsep.2.2 bridge.pY bridge.pY_shell
      · intro e hme; by_contra hne
        exact hport_not_vs bridge.pY (by simp) (List.mem_toFinset.mp (hcycSub e hne hme))
      · rw [bridge.fY_val]; simp
    have hdd_one : (if (edgeOfAdjacent bridge.deep_adj).val ∈
        (Finset.univ : Finset (Fin vs.length)).image (fun i =>
          {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
        then (1 : ZMod 2) else 0) = 1 := by
      have hlast : p.length + 1 < vs.length := by simp [vs]
      have h1 := hcyc1 ⟨p.length + 1, hlast⟩
      have heq : (edgeOfAdjacent (hvs_adj (p.length + 1) hlast)).val =
          (edgeOfAdjacent bridge.deep_adj).val := by
        have hmod : (p.length + 1 + 1) % vs.length = 0 := by
          have : p.length + 1 + 1 = vs.length := by simp [vs]
          rw [this, Nat.mod_self]
        simp only [edgeOfAdjacent, vs, hmod, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getElem_append_right (le_refl p.length), Nat.sub_self]
        exact Finset.pair_comm _ _
      simpa [heq] using h1
    have hadd := filling_pair_add D hfill (e := edgeOfAdjacent bridge.deep_adj) bridge.fX_ne_fY
      (by simp only [touch, edgeOfAdjacent, bridge.fX_val, Finset.insert_subset_iff,
            Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self])
      (by simp only [touch, edgeOfAdjacent, bridge.fY_val, Finset.insert_subset_iff,
            Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self])
    rw [hfX_zero, hfY_zero, add_zero, hdd_one] at hadd
    exact zero_ne_one hadd
  have hrev_props :
      ∀ (p : List (Fin D.m)) (hplen : 2 ≤ p.length), p.Nodup →
        (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) →
        (∀ i (hi : i + 1 < p.length),
          VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) →
        2 ≤ p.reverse.length ∧ p.reverse.Nodup ∧
        p.reverse[0]'(by simp; omega) = p[p.length - 1]'(by omega) ∧
        p.reverse[p.reverse.length - 1]'(by simp; omega) = p[0]'(by omega) ∧
        (∀ i (hi : i < p.reverse.length), 0 < i → i < p.reverse.length - 1 →
          p.reverse[i]'hi ∈ pureShellSites D) ∧
        (∀ i (hi : i + 1 < p.reverse.length),
          VoronoiAdjacent D.center (p.reverse[i]'(by omega)) (p.reverse[i + 1]'hi)) := by
    intro p hplen hpnd hpint hpadj
    refine ⟨by simp; omega, List.nodup_reverse.mpr hpnd,
      by simp [List.getElem_reverse],
      by simp [List.getElem_reverse],
      fun i hi hi0 hil => ?_, fun i hi => ?_⟩
    · rw [List.getElem_reverse]
      have hlenR : p.reverse.length = p.length := List.length_reverse
      exact hpint (p.length - 1 - i) (by omega) (by omega) (by omega)
    · rw [List.getElem_reverse, List.getElem_reverse]
      have hlenR : p.reverse.length = p.length := List.length_reverse
      have hj : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
      have h := hpadj (p.length - 1 - (i + 1)) (by omega)
      have h' : p[p.length - 1 - (i + 1) + 1]'(by omega) = p[p.length - 1 - i]'(by omega) := by
        congr 1
      rw [h'] at h
      exact h.symm
  -- Symmetric helper for two endpoints on `core1` using `S.swapBoth`:
  have hSameCore1 :
      ∀ (p : List (Fin D.m)) (hplen : 2 ≤ p.length), p.Nodup →
        (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) →
        (∀ i (hi : i + 1 < p.length),
          VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) →
        ∀ (j0 j1 : Fin (S.a1 + 1)),
          S.core1 j0 = p[0]'(by omega) →
          S.core1 j1 = p[p.length - 1]'(by omega) →
          j0.val < j1.val →
          CoreConsecutive S (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := by
    intro p hplen hpnd hpint hpadj j0 j1 hj0 hj1 hlt
    exact CoreConsecutive.swapBoth_iff.mp
      (no_pureShell_path_core0 S.swapBoth p hplen hpnd hpint hpadj j0 j1 hj0 hj1 hlt)
  rcases hmem_core0_or_1 u hStart with ⟨i0, hi0⟩ | ⟨j0, hj0a, hj0b, hj0⟩ <;>
  rcases hmem_core0_or_1 v hEnd with ⟨i1, hi1⟩ | ⟨j1, hj1a, hj1b, hj1⟩
  · by_cases hlt : i0.val < i1.val
    · exact no_pureShell_path_core0 S path hlen hnodup hInt hAdj i0 i1 hi0 hi1 hlt
    · have hgt : i1.val < i0.val := by
        have hne : i0 ≠ i1 := fun h => huv (hi0.symm.trans (by rw [h]; exact hi1))
        omega
      obtain ⟨hlR, hndR, hsR, heR, hiR, haR⟩ := hrev_props path hlen hnodup hInt hAdj
      have hres := no_pureShell_path_core0 S path.reverse hlR hndR hiR haR i1 i0
        (hi1.trans hsR.symm) (hi0.trans heR.symm) hgt
      rw [hsR, heR] at hres
      exact hres.symm
  · have hvIC1 : v ∈ S.internalCore1 :=
      Finset.mem_image.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1a, hj1b⟩, hj1⟩
    by_cases h0 : i0.val = 0
    · have huC1 : S.core1 ⟨S.a1, Nat.lt_succ_self S.a1⟩ = u := by
        rw [S.core1_end, ← S.core0_start, ← show i0 = 0 from Fin.ext h0, hi0]
      obtain ⟨hlR, hndR, hsR, heR, hiR, haR⟩ := hrev_props path hlen hnodup hInt hAdj
      have hres := hSameCore1 path.reverse hlR hndR hiR haR j1 ⟨S.a1, Nat.lt_succ_self S.a1⟩
        (hj1.trans hsR.symm) (huC1.trans heR.symm) hj1b
      rw [hsR, heR] at hres
      exact hres.symm
    · by_cases ha : i0.val = S.a0
      · have huC1 : S.core1 0 = u := by
          rw [S.core1_start, ← S.core0_end,
            ← show i0 = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext ha, hi0]
        exact hSameCore1 path hlen hnodup hInt hAdj 0 j1 huC1 hj1 (show 0 < j1.val by omega)
      · have huIC0 : u ∈ S.internalCore0 :=
          Finset.mem_image.mpr ⟨i0, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := i0.isLt; omega⟩, hi0⟩
        exact (hCrossSector path hlen hnodup hInt hAdj huIC0 hvIC1).elim
  · have huIC1 : u ∈ S.internalCore1 :=
      Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0a, hj0b⟩, hj0⟩
    by_cases h0 : i1.val = 0
    · have hvC1 : S.core1 ⟨S.a1, Nat.lt_succ_self S.a1⟩ = v := by
        rw [S.core1_end, ← S.core0_start, ← show i1 = 0 from Fin.ext h0, hi1]
      exact hSameCore1 path hlen hnodup hInt hAdj j0 ⟨S.a1, Nat.lt_succ_self S.a1⟩ hj0 hvC1 hj0b
    · by_cases ha : i1.val = S.a0
      · have hvC1 : S.core1 0 = v := by
          rw [S.core1_start, ← S.core0_end,
            ← show i1 = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext ha, hi1]
        obtain ⟨hlR, hndR, hsR, heR, hiR, haR⟩ := hrev_props path hlen hnodup hInt hAdj
        have hres := hSameCore1 path.reverse hlR hndR hiR haR 0 j0
          (hvC1.trans hsR.symm) (hj0.trans heR.symm) (show 0 < j0.val by omega)
        rw [hsR, heR] at hres
        exact hres.symm
      · have hvIC0 : v ∈ S.internalCore0 :=
          Finset.mem_image.mpr ⟨i1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := i1.isLt; omega⟩, hi1⟩
        obtain ⟨hlR, hndR, hsR, heR, hiR, haR⟩ := hrev_props path hlen hnodup hInt hAdj
        exact (hCrossSector path.reverse hlR hndR hiR haR (hsR ▸ hvIC0) (heR ▸ huIC1)).elim
  · by_cases hlt : j0.val < j1.val
    · exact hSameCore1 path hlen hnodup hInt hAdj j0 j1 hj0 hj1 hlt
    · have hgt : j1.val < j0.val := by
        have hne : j0 ≠ j1 := fun h => huv (hj0.symm.trans (by rw [h]; exact hj1))
        omega
      obtain ⟨hlR, hndR, hsR, heR, hiR, haR⟩ := hrev_props path hlen hnodup hInt hAdj
      have hres := hSameCore1 path.reverse hlR hndR hiR haR j1 j0
        (hj1.trans hsR.symm) (hj0.trans heR.symm) hgt
      rw [hsR, heR] at hres
      exact hres.symm

/-- **Unconditional Deep-Shell Edge Classification**: any Voronoi edge between two
vertices of `deepShellSites D` MUST be a consecutive step edge along `core0` or `core1`. -/
theorem deepShell_adj_iff_coreConsecutive {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) {u v : Fin D.m}
    (hu : u ∈ deepShellSites D) (hv : v ∈ deepShellSites D) :
    VoronoiAdjacent D.center u v ↔ CoreConsecutive S u v := by
  constructor
  · intro hadj
    have hnd : ([u, v] : List (Fin D.m)).Nodup := by simp [hadj.1]
    exact no_pureShell_path_between_nonconsecutive_core S [u, v] le_rfl hnd hu hv
      (fun i hi h0 hl => by simp at hi hl; omega)
      (fun i hi => by
        simp at hi
        have : i = 0 := by omega
        subst this; exact hadj)
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · have hne : S.core0 r.castSucc ≠ S.core0 r.succ :=
        S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hadj := adjacent_of_face D (S.dss0 r) hne
        (by rw [S.dss0_val r]; simp) (by rw [S.dss0_val r]; simp)
      have huM : u ∈ ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
      have hvM : v ∈ ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
      have huv : u ≠ v := by
        intro hEq; subst hEq
        have hc := congrArg Finset.card hr
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hne] at hc
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at huM hvM
      rcases huM with rfl | rfl <;> rcases hvM with rfl | rfl
      · exact (huv rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv rfl).elim
    · have hne : S.core1 r.castSucc ≠ S.core1 r.succ :=
        S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hadj := adjacent_of_face D (S.dss1 r) hne
        (by rw [S.dss1_val r]; simp) (by rw [S.dss1_val r]; simp)
      have huM : u ∈ ({S.core1 r.castSucc, S.core1 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
      have hvM : v ∈ ({S.core1 r.castSucc, S.core1 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
      have huv : u ≠ v := by
        intro hEq; subst hEq
        have hc := congrArg Finset.card hr
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hne] at hc
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at huM hvM
      rcases huM with rfl | rfl <;> rcases hvM with rfl | rfl
      · exact (huv rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv rfl).elim

/-- **Unconditional Cross-Sector Separation**: no Voronoi edge connects any site of
`internalCore0` to any site of `internalCore1`. -/
theorem no_edge_internalCore0_internalCore1 {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) {u v : Fin D.m}
    (hu : u ∈ S.internalCore0) (hv : v ∈ S.internalCore1) :
    ¬ VoronoiAdjacent D.center u v := by
  intro hadj
  have huD : u ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hu]
  have hvD : v ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hv]
  have hcon := (deepShell_adj_iff_coreConsecutive S huD hvD).mp hadj
  rcases hcon with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hvM : v ∈ ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
    have hvC0 : v ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore0 := by
      have hsub (i : Fin (S.a0 + 1)) :
          S.core0 i ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore0 := by
        by_cases h0 : i.val = 0
        · rw [show i = 0 from Fin.ext h0, S.core0_start]; simp
        · by_cases ha : i.val = S.a0
          · rw [show i = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext ha, S.core0_end]; simp
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩, rfl⟩)
      rcases hvM with rfl | rfl <;> exact hsub _
    exact Finset.disjoint_left.mp
      (Finset.disjoint_union_left.mpr ⟨S.ports_disjoint_internalCore1,
        S.internalCore0_disjoint_internalCore1⟩) hvC0 hv
  · have huM : u ∈ ({S.core1 r.castSucc, S.core1 r.succ} : Finset (Fin D.m)) := by rw [← hr]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at huM
    have huC1 : u ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore1 := by
      have hsub (i : Fin (S.a1 + 1)) :
          S.core1 i ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore1 := by
        by_cases h0 : i.val = 0
        · rw [show i = 0 from Fin.ext h0, S.core1_start]; simp
        · by_cases ha : i.val = S.a1
          · rw [show i = ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext ha, S.core1_end]; simp
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩, rfl⟩)
      rcases huM with rfl | rfl <;> exact hsub _
    exact Finset.disjoint_left.mp
      (Finset.disjoint_union_left.mpr ⟨S.ports_disjoint_internalCore0,
        S.internalCore0_disjoint_internalCore1.symm⟩) huC1 hu

/-- **Unconditional Deep + Deep-Shell Containment in `originalBlock root`**:
for any adjacent two-deep cover `D` and any deep root `root ∈ DeepSites D`,
the ENTIRE deep core and deep-shell ring `DeepSites D ∪ deepShellSites D`
unconditionally lies inside `originalBlock root`. -/
theorem deepShell_and_deep_in_originalBlock {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (bridge : TwoDeepBridge D)
    (root : InteriorVertex D.center) (hrootD : root.val ∈ DeepSites D) :
    DeepSites D ∪ deepShellSites D ⊆ originalBlock root := by
  have hbypass := deep_bypass D.normalizedCover
  have hnotSh (v : Fin D.m) (hv : v ∈ DeepSites D) : v ∉ shellSites D.center :=
    Finset.disjoint_left.mp (disjoint_shell_deep D).symm hv
  have hbothDeep : bridge.d0 ∈ originalBlock root ∧ bridge.d1 ∈ originalBlock root := by
    have hmem := hrootD
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · have hd0 : bridge.d0 ∈ originalBlock root := h0 ▸ origin_mem root
      exact ⟨hd0, block_deep_neighbors root hbypass hd0
        (hnotSh bridge.d0 bridge.d0_mem_deep) bridge.deep_adj⟩
    · have hd1 : bridge.d1 ∈ originalBlock root := h1 ▸ origin_mem root
      exact ⟨block_deep_neighbors root hbypass hd1
        (hnotSh bridge.d1 bridge.d1_mem_deep) bridge.deep_adj.symm, hd1⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxD | hxDS
  · rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with rfl | rfl
    · exact hbothDeep.1
    · exact hbothDeep.2
  · obtain ⟨_, v, hvD, hadj⟩ := Finset.mem_filter.mp hxDS
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hvD
    rcases hvD with rfl | rfl
    · exact block_deep_neighbors root hbypass hbothDeep.1
        (hnotSh bridge.d0 bridge.d0_mem_deep) hadj.symm
    · exact block_deep_neighbors root hbypass hbothDeep.2
        (hnotSh bridge.d1 bridge.d1_mem_deep) hadj.symm

/-- **Unconditional `CoreBlockCover D` Whenever `pureShellSites D = ∅`**:
when an adjacent two-deep cover has no pure-shell pockets (`pureShellSites D = ∅`),
its entire interior `D.interiorSites = DeepSites D ∪ deepShellSites D` equals
`originalBlock root` with zero extra hypotheses. -/
def coreBlockCover_of_pureShell_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (bridge : TwoDeepBridge D)
    (hEmpty : pureShellSites D = ∅) : CoreBlockCover D := by
  have hex := exists_origin_deep_site D hT
  let v0 := hex.choose
  have hv0D : v0 ∈ DeepSites D := hex.choose_spec.1
  have hv0I : v0 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact DeepSites_subset_interior D hv0D
  let root : InteriorVertex D.center := ⟨v0, hv0I⟩
  refine ⟨root, hv0D, Finset.Subset.antisymm ?_ ?_⟩
  · have hsub := originalBlock_subset root
    rwa [← interiorSites_eq D] at hsub
  · have hS := TwoDeepSectorData.ofBridge D bridge
    have hun := hS.shellSites_eq_union.1
    rw [← hS.deepShellSites_eq_union, hEmpty, Finset.union_empty] at hun
    have hint : D.interiorSites = DeepSites D ∪ deepShellSites D := by
      rw [← shell_union_deep_eq_interior D, hun, Finset.union_comm]
    rw [hint]
    exact deepShell_and_deep_in_originalBlock D bridge root hv0D

/-! ## Section 2: Step Opposite Faces & Exact `C2`/`C4`/`C6` Pure-Shell Pocket Extraction -/

/-- Canonical CCW cyclic indexing of `deepShellSites D` of length `L = a0 + a1 ≥ 4`:
`0..a0-1` traverses `core0` from `pX` toward `pY`, and `a0..a0+a1-1` traverses
`core1` from `pY` back toward `pX`. -/
def deepShellCycle {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    Fin (S.a0 + S.a1) → Fin D.m := fun i =>
  if h : i.val < S.a0 then S.core0 ⟨i.val, by omega⟩
  else S.core1 ⟨i.val - S.a0, by have := i.isLt; omega⟩

theorem deepShellCycle_mem_deepShell {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (i : Fin (S.a0 + S.a1)) :
    deepShellCycle S i ∈ deepShellSites D := by
  unfold deepShellCycle
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep,
      (S.core0_adj_d0 _).symm⟩
  · exact Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep,
      (S.core1_adj_d1 _).symm⟩

theorem deepShellCycle_inj {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    Function.Injective (deepShellCycle S) := by
  intro i j hij
  unfold deepShellCycle at hij
  split_ifs at hij with hi hj
  · have hEq := congrArg Fin.val (S.core0_inj hij)
    exact Fin.ext hEq
  · exfalso
    have hport := S.common_deep_neighbor_eq_port (S.core0_adj_d0 ⟨i.val, by omega⟩)
      (hij ▸ S.core1_adj_d1 ⟨j.val - S.a0, by have := j.isLt; omega⟩)
    rcases hport with hpX | hpY
    · have hi0 := congrArg Fin.val (S.core0_inj (hpX.trans S.core0_start.symm))
      have hjEnd := congrArg Fin.val (S.core1_inj ((hij.symm.trans hpX).trans S.core1_end.symm))
      have := j.isLt; simp at hjEnd; omega
    · have hiEnd := congrArg Fin.val (S.core0_inj (hpY.trans S.core0_end.symm))
      simp at hiEnd; omega
  · exfalso
    have hport := S.common_deep_neighbor_eq_port
      (hij.symm ▸ S.core0_adj_d0 ⟨j.val, by omega⟩)
      (S.core1_adj_d1 ⟨i.val - S.a0, by have := i.isLt; omega⟩)
    rcases hport with hpX | hpY
    · have hiEnd := congrArg Fin.val (S.core1_inj (hpX.trans S.core1_end.symm))
      have := i.isLt; simp at hiEnd; omega
    · have hjEnd := congrArg Fin.val (S.core0_inj ((hij.symm.trans hpY).trans S.core0_end.symm))
      simp at hjEnd; omega
  · have hEq := congrArg Fin.val (S.core1_inj hij)
    dsimp only at hEq
    exact Fin.ext (by omega)

theorem deepShellCycle_surj {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    Finset.univ.image (deepShellCycle S) = deepShellSites D := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact deepShellCycle_mem_deepShell S i
  · rw [Finset.card_image_of_injective _ (deepShellCycle_inj S), Finset.card_univ,
      Fintype.card_fin, S.deepShellSites_card_eq]

theorem deepShellCycle_step0 {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a0) :
    let i : Fin (S.a0 + S.a1) := ⟨r.val, by have := r.isLt; omega⟩
    deepShellCycle S i = S.core0 r.castSucc ∧
    deepShellCycle S (finRotate (S.a0 + S.a1) i) = S.core0 r.succ := by
  intro i
  have h1 : deepShellCycle S i = S.core0 r.castSucc := by
    unfold deepShellCycle; simp only [i, r.isLt, ↓reduceDIte]; rfl
  have hrotVal : (finRotate (S.a0 + S.a1) i).val = r.val + 1 := by
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have := r.isLt; have := S.a1_ge_two
    exact Nat.mod_eq_of_lt (by dsimp [i]; omega)
  have h2 : deepShellCycle S (finRotate (S.a0 + S.a1) i) = S.core0 r.succ := by
    unfold deepShellCycle
    by_cases hlt : r.val + 1 < S.a0
    · simp only [hrotVal, hlt, ↓reduceDIte]; rfl
    · have heq : r.val + 1 = S.a0 := by have := r.isLt; omega
      simp only [hrotVal, heq, lt_self_iff_false, ↓reduceDIte, Nat.sub_self]
      have hEnd : r.succ = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by simp [heq])
      change S.core1 0 = S.core0 r.succ
      rw [hEnd, S.core1_start, S.core0_end]
  exact ⟨h1, h2⟩

theorem deepShellCycle_step1 {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a1) :
    let i : Fin (S.a0 + S.a1) := ⟨S.a0 + r.val, by have := r.isLt; omega⟩
    deepShellCycle S i = S.core1 r.castSucc ∧
    deepShellCycle S (finRotate (S.a0 + S.a1) i) = S.core1 r.succ := by
  intro i
  have h1 : deepShellCycle S i = S.core1 r.castSucc := by
    unfold deepShellCycle
    have hnot : ¬ (S.a0 + r.val < S.a0) := by omega
    simp only [i, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
  have h2 : deepShellCycle S (finRotate (S.a0 + S.a1) i) = S.core1 r.succ := by
    unfold deepShellCycle
    by_cases hlt : r.val + 1 < S.a1
    · have hrotVal : (finRotate (S.a0 + S.a1) i).val = S.a0 + r.val + 1 := by
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        exact Nat.mod_eq_of_lt (by dsimp [i]; omega)
      have hnot : ¬ (S.a0 + r.val + 1 < S.a0) := by omega
      simp only [hrotVal, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega
    · have heq : r.val + 1 = S.a1 := by have := r.isLt; omega
      have hrotVal : (finRotate (S.a0 + S.a1) i).val = 0 := by
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        have : i.val + 1 = S.a0 + S.a1 := by dsimp [i]; omega
        rw [this, Nat.mod_self]
      have h0lt : 0 < S.a0 := by have := S.a0_ge_two; omega
      simp only [hrotVal, h0lt, ↓reduceDIte]
      have h0 : (⟨0, by omega⟩ : Fin (S.a0 + 1)) = 0 := Fin.ext rfl
      have hEnd : r.succ = ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by simp [heq])
      rw [h0, hEnd, S.core0_start, S.core1_end]
  exact ⟨h1, h2⟩

theorem coreConsecutive_cycle_iff {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (i j : Fin (S.a0 + S.a1)) :
    CoreConsecutive S (deepShellCycle S i) (deepShellCycle S j) ↔
      finRotate (S.a0 + S.a1) i = j ∨ finRotate (S.a0 + S.a1) j = i := by
  let L := S.a0 + S.a1
  have hL4 : 4 ≤ L := by have := S.a0_ge_two; have := S.a1_ge_two; omega
  constructor
  · intro hcon
    have hpair_eq (k : Fin L)
        (hp : ({deepShellCycle S i, deepShellCycle S j} : Finset (Fin D.m)) =
              {deepShellCycle S k, deepShellCycle S (finRotate L k)}) :
        finRotate L i = j ∨ finRotate L j = i := by
      have hne_k : k ≠ finRotate L k := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
        have hk := k.isLt
        by_cases hc : k.val + 1 < L
        · rw [Nat.mod_eq_of_lt hc] at hv; omega
        · have : k.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hne_ij : i ≠ j := by
        intro hEq; subst hEq
        have hc := congrArg Finset.card hp
        rw [Finset.pair_eq_singleton, Finset.card_singleton,
          Finset.card_pair ((deepShellCycle_inj S).ne hne_k)] at hc
        omega
      have hiM : deepShellCycle S i ∈
          ({deepShellCycle S k, deepShellCycle S (finRotate L k)} : Finset (Fin D.m)) := by
        rw [← hp]; simp
      have hjM : deepShellCycle S j ∈
          ({deepShellCycle S k, deepShellCycle S (finRotate L k)} : Finset (Fin D.m)) := by
        rw [← hp]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiM hjM
      rcases hiM with h1 | h1 <;> rcases hjM with h2 | h2
      · exact (hne_ij ((deepShellCycle_inj S h1).trans (deepShellCycle_inj S h2).symm)).elim
      · left; rw [deepShellCycle_inj S h1, ← deepShellCycle_inj S h2]
      · right; rw [deepShellCycle_inj S h2, ← deepShellCycle_inj S h1]
      · exact (hne_ij ((deepShellCycle_inj S h1).trans (deepShellCycle_inj S h2).symm)).elim
    rcases hcon with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨h1, h2⟩ := deepShellCycle_step0 S r
      exact hpair_eq ⟨r.val, by have := r.isLt; omega⟩ (hr.trans (by rw [← h1, ← h2]))
    · obtain ⟨h1, h2⟩ := deepShellCycle_step1 S r
      exact hpair_eq ⟨S.a0 + r.val, by have := r.isLt; omega⟩ (hr.trans (by rw [← h1, ← h2]))
  · rintro (rfl | rfl)
    · by_cases hlt : i.val < S.a0
      · left
        let r : Fin S.a0 := ⟨i.val, hlt⟩
        obtain ⟨h1, h2⟩ := deepShellCycle_step0 S r
        exact ⟨r, by rw [← h1, ← h2]⟩
      · right
        let r : Fin S.a1 := ⟨i.val - S.a0, by have := i.isLt; omega⟩
        obtain ⟨h1, h2⟩ := deepShellCycle_step1 S r
        have hiEq : (⟨S.a0 + r.val, by have := r.isLt; omega⟩ : Fin (S.a0 + S.a1)) = i :=
          Fin.ext (by simp [r]; omega)
        rw [hiEq] at h1 h2
        exact ⟨r, by rw [← h1, ← h2]⟩
    · apply CoreConsecutive.symm
      by_cases hlt : j.val < S.a0
      · left
        let r : Fin S.a0 := ⟨j.val, hlt⟩
        obtain ⟨h1, h2⟩ := deepShellCycle_step0 S r
        exact ⟨r, by rw [← h1, ← h2]⟩
      · right
        let r : Fin S.a1 := ⟨j.val - S.a0, by have := j.isLt; omega⟩
        obtain ⟨h1, h2⟩ := deepShellCycle_step1 S r
        have hjEq : (⟨S.a0 + r.val, by have := r.isLt; omega⟩ : Fin (S.a0 + S.a1)) = j :=
          Fin.ext (by simp [r]; omega)
        rw [hjEq] at h1 h2
        exact ⟨r, by rw [← h1, ← h2]⟩

/-- Any subset of `deepShellSites D` whose distinct elements are pairwise `CoreConsecutive S`
has cardinality at most `2` (since the deep-shell cycle has length `a0 + a1 ≥ 4`, triangle-free). -/
theorem coreConsecutive_clique_card_le_two {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) {T : Finset (Fin D.m)}
    (hSub : T ⊆ deepShellSites D)
    (hClique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → CoreConsecutive S x y) :
    T.card ≤ 2 := by
  let L := S.a0 + S.a1
  have hL4 : 4 ≤ L := by have := S.a0_ge_two; have := S.a1_ge_two; omega
  have hnot_tri (a b c : Fin L) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (h1 : finRotate L a = b ∨ finRotate L b = a)
      (h2 : finRotate L b = c ∨ finRotate L c = b)
      (h3 : finRotate L a = c ∨ finRotate L c = a) : False := by
    have hrot2 (x : Fin L) : finRotate L (finRotate L x) ≠ x := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          Nat.mod_add_mod] at hv
      have hx := x.isLt
      by_cases hc : x.val + 2 < L
      · rw [Nat.mod_eq_of_lt hc] at hv; omega
      · rw [show x.val + 1 + 1 = (x.val + 2 - L) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hrot3 (x : Fin L) : finRotate L (finRotate L (finRotate L x)) ≠ x := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
      have hmod3 : (((x.val + 1) % L + 1) % L + 1) % L = (x.val + 3) % L := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod3] at hv
      have hx := x.isLt
      by_cases hc : x.val + 3 < L
      · rw [Nat.mod_eq_of_lt hc] at hv; omega
      · rw [show x.val + 3 = (x.val + 3 - L) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact hbc (h1.symm.trans h3)
    · exact hrot3 a (by rw [h1, h2, h3])
    · exact hac ((finRotate L).injective (h1.trans h2.symm))
    · exact hac ((finRotate L).injective (h1.trans h2.symm))
    · exact hac (h1.symm.trans h2)
    · exact hac (h1.symm.trans h2)
    · exact hrot3 c (by rw [h2, h1, h3])
    · exact hbc ((finRotate L).injective (h1.trans h3.symm))
  by_contra hgt
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨x, hx, T1, hT1sub, hxNot, hT1card⟩ : ∃ x ∈ T, ∃ T1 ⊆ T, x ∉ T1 ∧ 2 ≤ T1.card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    refine ⟨x, hx, T.erase x, Finset.erase_subset _ _, Finset.notMem_erase _ _, ?_⟩
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy1, z, hz1, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < T1.card)
  have hy : y ∈ T := hT1sub hy1
  have hz : z ∈ T := hT1sub hz1
  have hxy : x ≠ y := fun h => hxNot (h ▸ hy1)
  have hxz : x ≠ z := fun h => hxNot (h ▸ hz1)
  have hmemC (u : Fin D.m) (hu : u ∈ T) : ∃ i : Fin L, deepShellCycle S i = u := by
    have := hSub hu
    rw [← deepShellCycle_surj S] at this
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  obtain ⟨ix, rfl⟩ := hmemC x hx
  obtain ⟨iy, rfl⟩ := hmemC y hy
  obtain ⟨iz, rfl⟩ := hmemC z hz
  exact hnot_tri ix iy iz (fun h => hxy (congrArg _ h)) (fun h => hyz (congrArg _ h))
    (fun h => hxz (congrArg _ h))
    ((coreConsecutive_cycle_iff S ix iy).mp (hClique _ hx _ hy hxy))
    ((coreConsecutive_cycle_iff S iy iz).mp (hClique _ hy _ hz hyz))
    ((coreConsecutive_cycle_iff S ix iz).mp (hClique _ hx _ hz hxz))

/-! ### Step Opposite Faces, Apices, & Pure-Shell Path Containment -/

/-- The unique Delaunay face opposite `S.dss0 r` across the step edge
`{S.core0 r.castSucc, S.core0 r.succ}`. -/
def sector0OppFace {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a0) : D.Face :=
  (S.sector0_step_opposite_nonDeep r).choose

/-- The apex of `sector0OppFace S r` opposite `{S.core0 r.castSucc, S.core0 r.succ}`. -/
def sector0OppApex {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a0) : Fin D.m :=
  (S.sector0_step_opposite_nonDeep r).choose_spec.2.choose

theorem sector0OppFace_spec {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a0) :
    sector0OppFace S r ∈ nonDeepFaces D ∧
    sector0OppApex S r ∈ BoundarySites D ∪ ShellSites D ∧
    sector0OppFace S r ≠ S.dss0 r ∧
    (sector0OppFace S r).val = {S.core0 r.castSucc, S.core0 r.succ, sector0OppApex S r} := by
  have h1 := (S.sector0_step_opposite_nonDeep r).choose_spec
  have h2 := h1.2.choose_spec
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩

/-- The unique Delaunay face opposite `S.dss1 r` across the step edge
`{S.core1 r.castSucc, S.core1 r.succ}`. -/
def sector1OppFace {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a1) : D.Face :=
  (S.sector1_step_opposite_nonDeep r).choose

/-- The apex of `sector1OppFace S r` opposite `{S.core1 r.castSucc, S.core1 r.succ}`. -/
def sector1OppApex {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a1) : Fin D.m :=
  (S.sector1_step_opposite_nonDeep r).choose_spec.2.choose

theorem sector1OppFace_spec {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (r : Fin S.a1) :
    sector1OppFace S r ∈ nonDeepFaces D ∧
    sector1OppApex S r ∈ BoundarySites D ∪ ShellSites D ∧
    sector1OppFace S r ≠ S.dss1 r ∧
    (sector1OppFace S r).val = {S.core1 r.castSucc, S.core1 r.succ, sector1OppApex S r} := by
  have h1 := (S.sector1_step_opposite_nonDeep r).choose_spec
  have h2 := h1.2.choose_spec
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩

/-- **Unconditional Step Apex Dichotomy**: for every step `r: Fin S.a0`,
`sector0OppApex S r` lies STRICTLY in `BoundarySites D` (`C2`) OR `pureShellSites D` (`C4`/`C6`)
— it can NEVER lie in `deepShellSites D`. -/
theorem sector0OppApex_mem_boundary_or_pureShell {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a0) :
    sector0OppApex S r ∈ BoundarySites D ∨ sector0OppApex S r ∈ pureShellSites D := by
  obtain ⟨_, hBS, _, hval⟩ := sector0OppFace_spec S r
  rcases Finset.mem_union.mp hBS with hB | hSh
  · exact Or.inl hB
  · right
    have hun := S.shellSites_eq_union.1
    rw [← S.deepShellSites_eq_union] at hun
    rw [hun] at hSh
    refine (Finset.mem_union.mp hSh).resolve_left fun hwD => ?_
    let u := S.core0 r.castSucc
    let v := S.core0 r.succ
    let w := sector0OppApex S r
    have hcard3 : ({u, v, w} : Finset (Fin D.m)).card = 3 := by
      rw [← hval]; exact face_val_card_three D (sector0OppFace S r)
    have huv : u ≠ v := S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have huw : u ≠ w := by
      intro hEq; rw [hEq, Finset.insert_eq_of_mem (by simp)] at hcard3
      have := Finset.card_le_two (a := v) (b := w); omega
    have hvw : v ≠ w := by
      intro hEq; rw [hEq, show ({u, w, w} : Finset (Fin D.m)) = {u, w} by ext x; simp] at hcard3
      rw [Finset.card_pair huw] at hcard3; omega
    have huD : u ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
    have hvD : v ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
    have hTsub : ({u, v, w} : Finset (Fin D.m)) ⊆ deepShellSites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcl := coreConsecutive_clique_card_le_two S hTsub fun x hx y hy hxy =>
      (deepShell_adj_iff_coreConsecutive S (hTsub hx) (hTsub hy)).mp
        (adjacent_of_face D (sector0OppFace S r) hxy (by rw [hval]; exact hx) (by rw [hval]; exact hy))
    omega

theorem sector1OppApex_mem_boundary_or_pureShell {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a1) :
    sector1OppApex S r ∈ BoundarySites D ∨ sector1OppApex S r ∈ pureShellSites D := by
  obtain ⟨_, hBS, _, hval⟩ := sector1OppFace_spec S r
  rcases Finset.mem_union.mp hBS with hB | hSh
  · exact Or.inl hB
  · right
    have hun := S.shellSites_eq_union.1
    rw [← S.deepShellSites_eq_union] at hun
    rw [hun] at hSh
    refine (Finset.mem_union.mp hSh).resolve_left fun hwD => ?_
    let u := S.core1 r.castSucc
    let v := S.core1 r.succ
    let w := sector1OppApex S r
    have hcard3 : ({u, v, w} : Finset (Fin D.m)).card = 3 := by
      rw [← hval]; exact face_val_card_three D (sector1OppFace S r)
    have huv : u ≠ v := S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have huw : u ≠ w := by
      intro hEq; rw [hEq, Finset.insert_eq_of_mem (by simp)] at hcard3
      have := Finset.card_le_two (a := v) (b := w); omega
    have hvw : v ≠ w := by
      intro hEq; rw [hEq, show ({u, w, w} : Finset (Fin D.m)) = {u, w} by ext x; simp] at hcard3
      rw [Finset.card_pair huw] at hcard3; omega
    have huD : u ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩
    have hvD : v ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩
    have hTsub : ({u, v, w} : Finset (Fin D.m)) ⊆ deepShellSites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcl := coreConsecutive_clique_card_le_two S hTsub fun x hx y hy hxy =>
      (deepShell_adj_iff_coreConsecutive S (hTsub hx) (hTsub hy)).mp
        (adjacent_of_face D (sector1OppFace S r) hxy (by rw [hval]; exact hx) (by rw [hval]; exact hy))
    omega

/-- **Unconditional Pure-Shell Path Pocket Theorem**:
ANY simple path `u = w_0 — w_1 — ... — w_t = v` (`t ≥ 2`, internal vertices in
`pureShellSites D`) bridging step `r` of sector `0` (`{u, v} = {core0 r.castSucc, core0 r.succ}`)
MUST pass through `sector0OppApex S r` (which therefore lies in `pureShellSites D`). -/
theorem pureShell_path_step0_contains_oppApex {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a0)
    (path : List (Fin D.m)) (hlen : 3 ≤ path.length) (hnodup : path.Nodup)
    (hEnds : ({path[0]'(by omega), path[path.length - 1]'(by omega)} : Finset (Fin D.m)) =
      {S.core0 r.castSucc, S.core0 r.succ})
    (hInt : ∀ i (hi : i < path.length), 0 < i → i < path.length - 1 →
      path[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < path.length),
      VoronoiAdjacent D.center (path[i]'(by omega)) (path[i + 1]'hi)) :
    sector0OppApex S r ∈ path ∧ sector0OppApex S r ∈ pureShellSites D := by
  let u := S.core0 r.castSucc
  let v := S.core0 r.succ
  have huv : u ≠ v := S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
  have hpath_shell : ∀ x ∈ path, x ∈ ShellSites D := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : k = 0
    · subst h0
      have hm : path[0]'(by omega) ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hEnds]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> rw [h]
      · exact S.core0_shell r.castSucc
      · exact S.core0_shell r.succ
    · by_cases hl : k = path.length - 1
      · subst hl
        have hm : path[path.length - 1]'(by omega) ∈ ({u, v} : Finset (Fin D.m)) := by
          rw [← hEnds]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h]
        · exact S.core0_shell r.castSucc
        · exact S.core0_shell r.succ
      · exact (Finset.mem_filter.mp (hInt k hk (by omega) (by omega))).1
  have hadj_ends : VoronoiAdjacent D.center (path[path.length - 1]'(by omega)) (path[0]'(by omega)) := by
    have hne : path[path.length - 1]'(by omega) ≠ path[0]'(by omega) := by
      intro hEq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have := congrArg Fin.val (hinj (a₁ := ⟨path.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq)
      dsimp only at this; omega
    have hm1 : path[path.length - 1]'(by omega) ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hEnds]; simp
    have hm2 : path[0]'(by omega) ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hEnds]; simp
    exact adjacent_of_face D (S.dss0 r) hne
      (by rw [S.dss0_val r]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 ⊢; tauto)
      (by rw [S.dss0_val r]; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢; tauto)
  have hcyc_adj : ∀ k (hk : k < path.length),
      VoronoiAdjacent D.center (path[k]'hk) (path[(k + 1) % path.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk
    by_cases hlast : k + 1 = path.length
    · have hmod : (k + 1) % path.length = 0 := by rw [hlast, Nat.mod_self]
      have hkEq : k = path.length - 1 := by omega
      simp only [hmod]
      have hget : path[k]'hk = path[path.length - 1]'(by omega) := by congr 1
      rw [hget]; exact hadj_ends
    · have hmod : (k + 1) % path.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      exact hAdj k (by omega)
  obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ := exists_filling_of_simple_cycle D path hlen hnodup hcyc_adj
  have hintCycle : ∀ e : Edge D.center,
      (if e.val ∈ (Finset.univ : Finset (Fin path.length)).image (fun i =>
          {path[i.val]'i.isLt, path[(i.val + 1) % path.length]'(Nat.mod_lt _ (by omega))})
        then (1 : ZMod 2) else 0) ≠ 0 → e.val ⊆ D.interiorSites := by
    intro e hne x hx
    exact ShellSites_subset_interior D (hpath_shell x (List.mem_toFinset.mp (hcycSub e hne hx)))
  have hsep := interior_cycle_filling_no_untouched_shell D hfill hintCycle
  -- `d0`, `d1`, and `S.core1 ⟨1, _⟩ ∈ internalCore1` are ALL outside `path`.
  have hnot_deep (d : Fin D.m) (hd : d ∈ DeepSites D) : d ∉ path := fun hm =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (hpath_shell d hm) hd
  let j1 : Fin (S.a1 + 1) := ⟨1, by have := S.a1_ge_two; omega⟩
  have hj1_ic1 : S.core1 j1 ∈ S.internalCore1 :=
    Finset.mem_image.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j1]; exact S.a1_ge_two⟩, rfl⟩
  have hj1_not_path : S.core1 j1 ∉ path := by
    intro hm
    obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hm
    have hC0_mem (x : Fin D.m) (hx : x ∈ ({u, v} : Finset (Fin D.m))) :
        x ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore0 := by
      have hsub (i : Fin (S.a0 + 1)) :
          S.core0 i ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) ∪ S.internalCore0 := by
        by_cases h0 : i.val = 0
        · rw [show i = 0 from Fin.ext h0, S.core0_start]; simp
        · by_cases ha : i.val = S.a0
          · rw [show i = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext ha, S.core0_end]; simp
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hsub _
    by_cases h0 : k = 0
    · subst h0
      have hm0 : S.core1 j1 ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hEnds, ← hkEq]; simp
      exact Finset.disjoint_left.mp
        (Finset.disjoint_union_left.mpr ⟨S.ports_disjoint_internalCore1,
          S.internalCore0_disjoint_internalCore1⟩) (hC0_mem _ hm0) hj1_ic1
    · by_cases hl : k = path.length - 1
      · subst hl
        have hml : S.core1 j1 ∈ ({u, v} : Finset (Fin D.m)) := by rw [← hEnds, ← hkEq]; simp
        exact Finset.disjoint_left.mp
          (Finset.disjoint_union_left.mpr ⟨S.ports_disjoint_internalCore1,
            S.internalCore0_disjoint_internalCore1⟩) (hC0_mem _ hml) hj1_ic1
      · have hpure := hInt k hk (by omega) (by omega)
        rw [hkEq] at hpure
        exact Finset.disjoint_left.mp S.shellSites_eq_union.2
          (Finset.mem_filter.mpr ⟨S.core1_shell j1, bridge.d1, bridge.d1_mem_deep,
            (S.core1_adj_d1 j1).symm⟩) hpure
  let r10 : Fin S.a1 := ⟨0, by have := S.a1_ge_two; omega⟩
  have hc_dss1 : coeff (S.dss1 r10) = 0 := by
    apply hsep.2.2 (S.core1 j1) (S.core1_shell j1)
    · intro e hme; by_contra hne
      exact hj1_not_path (List.mem_toFinset.mp (hcycSub e hne hme))
    · rw [S.dss1_val r10]; have : r10.succ = j1 := Fin.ext rfl; rw [this]; simp
  have hc_fX : coeff bridge.fX = 0 := by
    have heq := hsep.2.1 bridge.d1 (DeepSites_subset_interior D bridge.d1_mem_deep)
      (fun e hme => by
        by_contra hne; exact hnot_deep bridge.d1 bridge.d1_mem_deep (List.mem_toFinset.mp (hcycSub e hne hme)))
      bridge.fX (S.dss1 r10) (by rw [bridge.fX_val]; simp) (by rw [S.dss1_val r10]; simp)
    exact heq.trans hc_dss1
  have hc_dss0 : coeff (S.dss0 r) = 0 := by
    have heq := hsep.2.1 bridge.d0 (DeepSites_subset_interior D bridge.d0_mem_deep)
      (fun e hme => by
        by_contra hne; exact hnot_deep bridge.d0 bridge.d0_mem_deep (List.mem_toFinset.mp (hcycSub e hne hme)))
      (S.dss0 r) bridge.fX (by rw [S.dss0_val r]; simp) (by rw [bridge.fX_val]; simp)
    exact heq.trans hc_fX
  -- Edge `{u, v}` is the closing edge `(path[len-1], path[0])`, so `cycle {u, v} = 1`.
  have huv_one : (if (edgeOfAdjacent hadj_ends).val ∈
      (Finset.univ : Finset (Fin path.length)).image (fun i =>
        {path[i.val]'i.isLt, path[(i.val + 1) % path.length]'(Nat.mod_lt _ (by omega))})
      then (1 : ZMod 2) else 0) = 1 := by
    have h1 := hcyc1 ⟨path.length - 1, by omega⟩
    have heq : (edgeOfAdjacent (hcyc_adj (path.length - 1) (by omega))).val =
        (edgeOfAdjacent hadj_ends).val := by
      have hmod : (path.length - 1 + 1) % path.length = 0 := by
        rw [show path.length - 1 + 1 = path.length by omega, Nat.mod_self]
      simp only [edgeOfAdjacent, hmod]
    simpa [heq] using h1
  obtain ⟨_, _, hneOpp, hvalOpp⟩ := sector0OppFace_spec S r
  have ht1 : touch (S.dss0 r) (edgeOfAdjacent hadj_ends) := by
    have hsub : ({path[path.length - 1]'(by omega), path[0]'(by omega)} : Finset (Fin D.m)) ⊆ (S.dss0 r).val := by
      rw [Finset.pair_comm, hEnds, S.dss0_val r]; simp
    exact hsub
  have ht2 : touch (sector0OppFace S r) (edgeOfAdjacent hadj_ends) := by
    have hsub : ({path[path.length - 1]'(by omega), path[0]'(by omega)} : Finset (Fin D.m)) ⊆ (sector0OppFace S r).val := by
      rw [Finset.pair_comm, hEnds, hvalOpp]; simp [Finset.insert_subset_iff]
    exact hsub
  have hadd := filling_pair_add D hfill (e := edgeOfAdjacent hadj_ends) hneOpp.symm ht1 ht2
  rw [hc_dss0, zero_add, huv_one] at hadd
  -- Therefore `sector0OppApex S r` CANNOT be in `BoundarySites D` and MUST lie in `path`.
  have hwPure : sector0OppApex S r ∈ pureShellSites D := by
    refine (sector0OppApex_mem_boundary_or_pureShell S r).resolve_left fun hwB => ?_
    have hc0 := hsep.1 (sector0OppFace S r) (sector0OppApex S r) hwB (by rw [hvalOpp]; simp)
    rw [hc0] at hadd; exact zero_ne_one hadd
  have hwInPath : sector0OppApex S r ∈ path := by
    by_contra hnot
    have hc0 := hsep.2.2 (sector0OppApex S r) (Finset.mem_filter.mp hwPure).1
      (fun e hme => by by_contra hne; exact hnot (List.mem_toFinset.mp (hcycSub e hne hme)))
      (sector0OppFace S r) (by rw [hvalOpp]; simp)
    rw [hc0] at hadd; exact zero_ne_one hadd
  exact ⟨hwInPath, hwPure⟩

/-- Symmetric pure-shell path pocket theorem for sector `1`. -/
theorem pureShell_path_step1_contains_oppApex {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a1)
    (path : List (Fin D.m)) (hlen : 3 ≤ path.length) (hnodup : path.Nodup)
    (hEnds : ({path[0]'(by omega), path[path.length - 1]'(by omega)} : Finset (Fin D.m)) =
      {S.core1 r.castSucc, S.core1 r.succ})
    (hInt : ∀ i (hi : i < path.length), 0 < i → i < path.length - 1 →
      path[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < path.length),
      VoronoiAdjacent D.center (path[i]'(by omega)) (path[i + 1]'hi)) :
    sector1OppApex S r ∈ path ∧ sector1OppApex S r ∈ pureShellSites D := by
  have hsw := pureShell_path_step0_contains_oppApex S.swapBoth r path hlen hnodup hEnds hInt hAdj
  -- Identify `sector0OppFace S.swapBoth r = sector1OppFace S r` and their apices
  have hfaceEq : sector0OppFace S.swapBoth r = sector1OppFace S r := by
    obtain ⟨_, _, hne0, hval0⟩ := sector0OppFace_spec S.swapBoth r
    obtain ⟨_, _, hne1, hval1⟩ := sector1OppFace_spec S r
    have hneUV : S.core1 r.castSucc ≠ S.core1 r.succ :=
      S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) hneUV
    have hmemP (f : D.Face) (h1 : S.core1 r.castSucc ∈ f.val) (h2 : S.core1 r.succ ∈ f.val) :
        f ∈ pairFaces D.center Finset.univ (S.core1 r.castSucc) (S.core1 r.succ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, h1, h2⟩
    have hmDss := hmemP (S.dss1 r) (by rw [S.dss1_val r]; simp) (by rw [S.dss1_val r]; simp)
    have hm0 := hmemP (sector0OppFace S.swapBoth r) (by rw [hval0]; simp [TwoDeepSectorData.swapBoth])
      (by rw [hval0]; simp [TwoDeepSectorData.swapBoth])
    have hm1 := hmemP (sector1OppFace S r) (by rw [hval1]; simp) (by rw [hval1]; simp)
    by_contra hne01
    have hsub3 : ({S.dss1 r, sector0OppFace S.swapBoth r, sector1OppFace S r} : Finset D.Face) ⊆
        pairFaces D.center Finset.univ (S.core1 r.castSucc) (S.core1 r.succ) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    have hc3 : ({S.dss1 r, sector0OppFace S.swapBoth r, sector1OppFace S r} : Finset D.Face).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne01]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne0.symm, hne1.symm⟩
    have := (Finset.card_le_card hsub3).trans hle2
    omega
  have hapexEq : sector0OppApex S.swapBoth r = sector1OppApex S r := by
    obtain ⟨_, _, _, hval0⟩ := sector0OppFace_spec S.swapBoth r
    obtain ⟨_, _, _, hval1⟩ := sector1OppFace_spec S r
    rw [hfaceEq] at hval0
    have hEq := hval0.symm.trans hval1
    have hmem : sector0OppApex S.swapBoth r ∈
        ({S.core1 r.castSucc, S.core1 r.succ, sector1OppApex S r} : Finset (Fin D.m)) := by
      rw [← hEq]; simp
    have hne1 : sector0OppApex S.swapBoth r ≠ S.core1 r.castSucc := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
        (h ▸ hsw.2)
    have hne2 : sector0OppApex S.swapBoth r ≠ S.core1 r.succ := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
        (h ▸ hsw.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact (hmem.resolve_left hne1).resolve_left hne2
  rwa [← hapexEq]

/-! ### 2-Connectedness Pure-Shell Component Bridge & Exact `C2`/`C4`/`C6` Step Geometry -/

/-- Under `CoreBlockCover D`, ANY nonempty connected component `C ⊆ pureShellSites D`
closed under `pureShellSites`-adjacency has AT LEAST TWO neighbors in `deepShellSites D`. -/
theorem coreBlock_pureShell_component_two_core_neighbors
    {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    {C : Finset (Fin D.m)} (hCne : C.Nonempty) (hCsub : C ⊆ pureShellSites D)
    (hClosed : ∀ x ∈ C, ∀ y ∈ pureShellSites D, VoronoiAdjacent D.center x y → y ∈ C) :
    2 ≤ ((C.biUnion (neighbors D.center)) ∩ deepShellSites D).card := by
  let E := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  obtain ⟨w, hwC⟩ := hCne
  have hwI : w ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]
    exact ShellSites_subset_interior D (Finset.mem_filter.mp (hCsub hwC)).1
  have hwInBlock : ⟨w, hwI⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCore.root := by
    rw [← mem_originalBlock, hCore.block_eq_interior, interiorSites_eq D]
    exact hwI
  obtain ⟨hreach, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hwInBlock
  have hrootNotC : hCore.root.val ∉ C := fun hm =>
    Finset.disjoint_left.mp (disjoint_shell_deep D)
      (Finset.mem_filter.mp (hCsub hm)).1 hCore.root_deep
  have hstep_to_E : ∀ (y z : InteriorVertex D.center),
      y.val ∉ C → z.val ∈ C → adj D.center y z → y.val ∈ E := by
    intro y z hyNot hzC hadjYZ
    have hzPure := hCsub hzC
    have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
    have hyNotDeep : y.val ∉ DeepSites D := fun hyD =>
      (Finset.mem_filter.mp hzPure).2 y.val hyD hadjYZ.symm
    have hyShell : y.val ∈ ShellSites D := by
      rw [← shell_union_deep_eq_interior D] at hyI
      exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
    have hyNotPure : y.val ∉ pureShellSites D := fun hyP =>
      hyNot (hClosed z.val hzC y.val hyP hadjYZ.symm)
    have hyDeepShell : y.val ∈ deepShellSites D := by
      have hun := S.shellSites_eq_union.1
      rw [← S.deepShellSites_eq_union] at hun
      rw [hun] at hyShell
      exact (Finset.mem_union.mp hyShell).resolve_right hyNotPure
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨z.val, hzC, mem_neighbors.mpr hadjYZ.symm⟩, hyDeepShell⟩
  change 2 ≤ E.card
  by_contra hlt2
  have hle1 : E.card ≤ 1 := by omega
  by_cases h0 : E.card = 0
  · have hEempty : E = ∅ := Finset.card_eq_zero.mp h0
    have hnotC : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (adj D.center) hCore.root x → x.val ∉ C := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC
      | tail _ hadj ih =>
        intro hzC
        have := hstep_to_E _ _ ih hzC hadj
        rw [hEempty] at this
        exact Finset.notMem_empty _ this
    exact hnotC ⟨w, hwI⟩ hreach hwC
  · have h1 : E.card = 1 := by omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp h1
    have hsMem : s ∈ E := by rw [hsEq]; simp
    have hsDS : s ∈ deepShellSites D := (Finset.mem_inter.mp hsMem).2
    have hsI : s ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
      rw [← interiorSites_eq D]
      exact ShellSites_subset_interior D (Finset.mem_filter.mp hsDS).1
    let vs : InteriorVertex D.center := ⟨s, hsI⟩
    have hneRoot : vs ≠ hCore.root := fun hEq => by
      have hsEqR : s = hCore.root.val := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hsDS).1
        (hsEqR ▸ hCore.root_deep)
    have hneW : vs ≠ ⟨w, hwI⟩ := fun hEq => by
      have hsEqW : s = w := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hsDS (hsEqW ▸ hCsub hwC)
    have hav := havoid vs hneRoot hneW
    have hnotC : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) vs) hCore.root x →
        x.val ∉ C := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC
      | tail _ hedge ih =>
        intro hzC
        have hyE := hstep_to_E _ _ ih hzC hedge.2.2
        rw [hsEq, Finset.mem_singleton] at hyE
        exact hedge.1 (Subtype.ext hyE)
    exact hnotC ⟨w, hwI⟩ hav.2.2 hwC

/-- Under `CoreBlockCover D`, every vertex `w1` of a double pocket
`{w1, w2} ∈ doublePocketEdges D` has at least one neighbor in `deepShellSites D`. -/
theorem coreBlock_doublePocket_each_has_core_neighbor
    {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    {w1 w2 : Fin D.m} (hw1P : w1 ∈ pureShellSites D) (hw2P : w2 ∈ pureShellSites D)
    (hne : w1 ≠ w2) (hn1 : neighbors D.center w1 ∩ pureShellSites D = {w2}) :
    (neighbors D.center w1 ∩ deepShellSites D).Nonempty := by
  have hw1I : w1 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_filter.mp hw1P).1
  have hw2I : w2 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_filter.mp hw2P).1
  have hw1Block : ⟨w1, hw1I⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCore.root := by
    rw [← mem_originalBlock, hCore.block_eq_interior, interiorSites_eq D]; exact hw1I
  obtain ⟨_, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hw1Block
  have hneRoot : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ hCore.root := fun hEq => by
    have hw2R : w2 = hCore.root.val := congrArg Subtype.val hEq
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hw2P).1
      (hw2R ▸ hCore.root_deep)
  have hne12 : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ ⟨w1, hw1I⟩ := fun hEq =>
    hne (congrArg Subtype.val hEq).symm
  have hav := havoid ⟨w2, hw2I⟩ hneRoot hne12
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hnotW1 : ∀ x : InteriorVertex D.center,
      Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) ⟨w2, hw2I⟩)
        hCore.root x → x.val ≠ w1 := by
    intro x hx
    induction hx with
    | refl =>
      exact fun hEq => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_filter.mp hw1P).1 (hEq ▸ hCore.root_deep)
    | @tail y z _ hedge ih =>
      intro hzW1
      have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
      have hyAdj : VoronoiAdjacent D.center w1 y.val := hzW1 ▸ hedge.2.2.symm
      have hyNotDeep : y.val ∉ DeepSites D := fun hyD => (Finset.mem_filter.mp hw1P).2 y.val hyD hyAdj
      have hyShell : y.val ∈ ShellSites D := by
        rw [← shell_union_deep_eq_interior D] at hyI
        exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
      have hun := S.shellSites_eq_union.1
      rw [← S.deepShellSites_eq_union] at hun
      rw [hun] at hyShell
      rcases Finset.mem_union.mp hyShell with hyDS | hyP
      · have hm : y.val ∈ neighbors D.center w1 ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyDS⟩
        rw [hEmpty] at hm; exact Finset.notMem_empty _ hm
      · have hm : y.val ∈ neighbors D.center w1 ∩ pureShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyP⟩
        rw [hn1, Finset.mem_singleton] at hm
        exact hedge.1 (Subtype.ext hm)
  exact hnotW1 ⟨w1, hw1I⟩ hav.2.2 rfl

/-- Helper: every pair of consecutive deep-shell vertices `{u, v}` belongs to a
UNIQUE step index `Fin S.a0 ⊕ Fin S.a1`. -/
theorem step_index_unique_of_pair {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    (∀ r1 r2 : Fin S.a0,
      ({S.core0 r1.castSucc, S.core0 r1.succ} : Finset (Fin D.m)) =
      {S.core0 r2.castSucc, S.core0 r2.succ} → r1 = r2) ∧
    (∀ r1 r2 : Fin S.a1,
      ({S.core1 r1.castSucc, S.core1 r1.succ} : Finset (Fin D.m)) =
      {S.core1 r2.castSucc, S.core1 r2.succ} → r1 = r2) ∧
    (∀ (r0 : Fin S.a0) (r1 : Fin S.a1),
      ({S.core0 r0.castSucc, S.core0 r0.succ} : Finset (Fin D.m)) ≠
      {S.core1 r1.castSucc, S.core1 r1.succ}) := by
  let L := S.a0 + S.a1
  have hL4 : 4 ≤ L := by have := S.a0_ge_two; have := S.a1_ge_two; omega
  have hrot2 (x : Fin L) : finRotate L (finRotate L x) ≠ x := by
    intro hEq
    have hv := congrArg Fin.val hEq
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_add_mod] at hv
    have hx := x.isLt
    by_cases hc : x.val + 2 < L
    · rw [Nat.mod_eq_of_lt hc] at hv; omega
    · rw [show x.val + 1 + 1 = (x.val + 2 - L) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hcyc_uniq (a b : Fin L)
      (hp : ({deepShellCycle S a, deepShellCycle S (finRotate L a)} : Finset (Fin D.m)) =
            {deepShellCycle S b, deepShellCycle S (finRotate L b)}) : a = b := by
    have hm1 : deepShellCycle S a ∈
        ({deepShellCycle S b, deepShellCycle S (finRotate L b)} : Finset (Fin D.m)) := by
      rw [← hp]; simp
    have hm2 : deepShellCycle S (finRotate L a) ∈
        ({deepShellCycle S b, deepShellCycle S (finRotate L b)} : Finset (Fin D.m)) := by
      rw [← hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact deepShellCycle_inj S h1
    · rcases hm2 with h2 | h2
      · exfalso
        have ha := deepShellCycle_inj S h1
        have hb := deepShellCycle_inj S h2
        rw [ha] at hb
        exact hrot2 b hb
      · exfalso
        have ha := deepShellCycle_inj S h1
        have hb := (finRotate L).injective (deepShellCycle_inj S h2)
        have hrot1 : finRotate L b = b := ha.symm.trans hb
        exact hrot2 b (by rw [hrot1, hrot1])
  refine ⟨?_, ?_, ?_⟩
  · intro r1 r2 hEq
    obtain ⟨a1, b1⟩ := deepShellCycle_step0 S r1
    obtain ⟨a2, b2⟩ := deepShellCycle_step0 S r2
    have := congrArg Fin.val (hcyc_uniq ⟨r1.val, by have := r1.isLt; omega⟩
      ⟨r2.val, by have := r2.isLt; omega⟩ (by rw [a1, b1, a2, b2]; exact hEq))
    exact Fin.ext this
  · intro r1 r2 hEq
    obtain ⟨a1, b1⟩ := deepShellCycle_step1 S r1
    obtain ⟨a2, b2⟩ := deepShellCycle_step1 S r2
    have hval : S.a0 + r1.val = S.a0 + r2.val := congrArg Fin.val (hcyc_uniq
      ⟨S.a0 + r1.val, by have := r1.isLt; omega⟩
      ⟨S.a0 + r2.val, by have := r2.isLt; omega⟩ (by rw [a1, b1, a2, b2]; exact hEq))
    exact Fin.ext (by omega)
  · intro r0 r1 hEq
    obtain ⟨a0, b0⟩ := deepShellCycle_step0 S r0
    obtain ⟨a1, b1⟩ := deepShellCycle_step1 S r1
    have hval : r0.val = S.a0 + r1.val := congrArg Fin.val (hcyc_uniq
      ⟨r0.val, by have := r0.isLt; omega⟩
      ⟨S.a0 + r1.val, by have := r1.isLt; omega⟩ (by rw [a0, b0, a1, b1]; exact hEq))
    have := r0.isLt; omega

/-- Helper: every `w ∈ singlePocketSites D` attaches to a UNIQUE sector step
(`Fin S.a0 ⊕ Fin S.a1`) and equals that step's opposite apex. -/
theorem singlePocket_attaches_to_unique_step
    {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    {w : Fin D.m} (hw : w ∈ singlePocketSites D) :
    (∃ r : Fin S.a0, neighbors D.center w ∩ deepShellSites D = {S.core0 r.castSucc, S.core0 r.succ} ∧
      sector0OppApex S r = w) ∨
    (∃ r : Fin S.a1, neighbors D.center w ∩ deepShellSites D = {S.core1 r.castSucc, S.core1 r.succ} ∧
      sector1OppApex S r = w) := by
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1
  have hnoP : ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hw).2
  let E := neighbors D.center w ∩ deepShellSites D
  have hClosed : ∀ x ∈ ({w} : Finset (Fin D.m)), ∀ y ∈ pureShellSites D,
      VoronoiAdjacent D.center x y → y ∈ ({w} : Finset (Fin D.m)) := by
    intro x hx y hy hadj
    rw [Finset.mem_singleton.mp hx] at hadj
    exact (hnoP y hy hadj).elim
  have hge2 : 2 ≤ E.card := by
    have h := coreBlock_pureShell_component_two_core_neighbors S hCore (Finset.singleton_nonempty w)
      (Finset.singleton_subset_iff.mpr hwP) hClosed
    simpa [E] using h
  have hClique : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → CoreConsecutive S x y := by
    intro x hx y hy hxy
    have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
    have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hy).1
    have hwx : w ≠ x := hxw.1.symm
    have hwyNe : w ≠ y := hwy.1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by
      simp [hxy, hwx.symm, hwyNe]
    exact no_pureShell_path_between_nonconsecutive_core S [x, w, y] (by simp) hnd
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      (fun i hi h0 hl => by
        simp at hi hl
        have : i = 1 := by omega
        subst this; exact hwP)
      (fun i hi => by
        simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hxw
        · exact hwy)
  have hle2 : E.card ≤ 2 := coreConsecutive_clique_card_le_two S Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ E := by rw [hEqXY]; simp
  have hyE : y ∈ E := by rw [hEqXY]; simp
  have hcon := hClique x hxE y hyE hxy
  have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
  have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hyE).1
  have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
  rcases hcon with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    have hpa := pureShell_path_step0_contains_oppApex S r [x, w, y] le_rfl hnd
      (by simpa using hr)
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
      (fun i hi => by
        simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hxw
        · exact hwy)
    have hapEq : sector0OppApex S r = w := by
      have hm := hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hxE).2
          (h ▸ hpa.2)).elim
      · exact h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hyE).2
          (h ▸ hpa.2)).elim
    exact ⟨r, hEqXY.trans hr, hapEq⟩
  · right
    have hpa := pureShell_path_step1_contains_oppApex S r [x, w, y] le_rfl hnd
      (by simpa using hr)
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
      (fun i hi => by
        simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hxw
        · exact hwy)
    have hapEq : sector1OppApex S r = w := by
      have hm := hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hxE).2
          (h ▸ hpa.2)).elim
      · exact h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hyE).2
          (h ▸ hpa.2)).elim
    exact ⟨r, hEqXY.trans hr, hapEq⟩

/-- Helper: every double pocket edge `{w1, w2} ∈ doublePocketEdges D` attaches to a
UNIQUE sector step (`Fin S.a0 ⊕ Fin S.a1`), contains that step's opposite apex `w`,
and its second vertex `w'` is adjacent to exactly ONE endpoint of the step edge
(`diag = false` at left endpoint, `diag = true` at right endpoint), forming a
second `SSS` face `{endpoint, w, w'}`. -/
theorem doublePocket_attaches_to_unique_step
    {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    {e : Finset (Fin D.m)} (he : e ∈ doublePocketEdges D) :
    (∃ r : Fin S.a0, ∃ w' ∈ pureShellSites D,
      e = {sector0OppApex S r, w'} ∧ sector0OppApex S r ≠ w' ∧
      VoronoiAdjacent D.center (sector0OppApex S r) w' ∧
      ((neighbors D.center w' ∩ deepShellSites D = {S.core0 r.castSucc} ∧
        ∃ f2 : D.Face, f2.val = {S.core0 r.castSucc, sector0OppApex S r, w'}) ∨
       (neighbors D.center w' ∩ deepShellSites D = {S.core0 r.succ} ∧
        ∃ f2 : D.Face, f2.val = {S.core0 r.succ, sector0OppApex S r, w'}))) ∨
    (∃ r : Fin S.a1, ∃ w' ∈ pureShellSites D,
      e = {sector1OppApex S r, w'} ∧ sector1OppApex S r ≠ w' ∧
      VoronoiAdjacent D.center (sector1OppApex S r) w' ∧
      ((neighbors D.center w' ∩ deepShellSites D = {S.core1 r.castSucc} ∧
        ∃ f2 : D.Face, f2.val = {S.core1 r.castSucc, sector1OppApex S r, w'}) ∨
       (neighbors D.center w' ∩ deepShellSites D = {S.core1 r.succ} ∧
        ∃ f2 : D.Face, f2.val = {S.core1 r.succ, sector1OppApex S r, w'}))) := by
  obtain ⟨heEdge, w1, w2, hw1P, hw2P, hw12, rfl, hn1, hn2⟩ := Finset.mem_filter.mp he
  have hadj12 : VoronoiAdjacent D.center w1 w2 := (pair_mem_voronoiEdges_iff D.center w1 w2).mp heEdge
  let C : Finset (Fin D.m) := {w1, w2}
  let E1 := neighbors D.center w1 ∩ deepShellSites D
  let E2 := neighbors D.center w2 ∩ deepShellSites D
  let E := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  have hE_eq : E = E1 ∪ E2 := by
    ext x; simp [E, E1, E2, C]; tauto
  have hClosed : ∀ z ∈ C, ∀ y ∈ pureShellSites D, VoronoiAdjacent D.center z y → y ∈ C := by
    intro z hz y hy hadj
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with hz1 | hz2
    · rw [hz1] at hadj
      have hm : y ∈ neighbors D.center w1 ∩ pureShellSites D :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hy⟩
      rw [hn1, Finset.mem_singleton] at hm; exact Or.inr hm
    · rw [hz2] at hadj
      have hm : y ∈ neighbors D.center w2 ∩ pureShellSites D :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hy⟩
      rw [hn2, Finset.mem_singleton] at hm; exact Or.inl hm
  have hge2 : 2 ≤ E.card :=
    coreBlock_pureShell_component_two_core_neighbors S hCore ⟨w1, by simp [C]⟩
      (by intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      hClosed
  have hClique : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → CoreConsecutive S x y := by
    intro x hx y hy hxy
    rw [hE_eq] at hx hy
    have h3path (w : Fin D.m) (hwP : w ∈ pureShellSites D)
        (hxw : VoronoiAdjacent D.center x w) (hwy : VoronoiAdjacent D.center w y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) :
        CoreConsecutive S x y := by
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact no_pureShell_path_between_nonconsecutive_core S [x, w, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hwP)
        (fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact hxw
          · exact hwy)
    have h4path (a b : Fin D.m) (haP : a ∈ pureShellSites D) (hbP : b ∈ pureShellSites D)
        (hab : VoronoiAdjacent D.center a b)
        (hxa : VoronoiAdjacent D.center x a) (hby : VoronoiAdjacent D.center b y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) :
        CoreConsecutive S x y := by
      have hxb : x ≠ b := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hxD (h ▸ hbP)
      have hay : a ≠ y := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hyD (h ▸ haP)
      have hnd : ([x, a, b, y] : List (Fin D.m)).Nodup := by
        simp [hxy, hxa.1, hxb, hab.1, hay, hby.1]
      exact no_pureShell_path_between_nonconsecutive_core S [x, a, b, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by
          simp at hi hl
          rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · exact haP
          · exact hbP)
        (fun i hi => by
          simp at hi
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact hxa
          · exact hab
          · exact hby)
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact h3path w1 hw1P (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1)
        (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
    · exact h4path w1 w2 hw1P hw2P hadj12 (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1)
        (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy2).2
    · exact h4path w2 w1 hw2P hw1P hadj12.symm (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1)
        (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy1).2
    · exact h3path w2 hw2P (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1)
        (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2
  have hle2 : E.card ≤ 2 := coreConsecutive_clique_card_le_two S Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ E := by rw [hEqXY]; simp
  have hyE : y ∈ E := by rw [hEqXY]; simp
  have hcon := hClique x hxE y hyE hxy
  -- Build a pure-shell path between `x` and `y` inside `{w1, w2}`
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
        fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact hxw
          · exact hwy⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
      have hx2' : x ≠ w2 := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_inter.mp hx1).2 (h ▸ hw2P)
      have h1y : w1 ≠ y := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_inter.mp hy2).2 (h ▸ hw1P)
      refine ⟨[x, w1, w2, y], by simp, by simp [hxy, hxw.1, hx2', hadj12.1, h1y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · exact hw1P
          · exact hw2P,
        fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact hxw
          · exact hadj12
          · exact hwy⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
      have hx1' : x ≠ w1 := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_inter.mp hx2).2 (h ▸ hw1P)
      have h2y : w2 ≠ y := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_inter.mp hy1).2 (h ▸ hw2P)
      refine ⟨[x, w2, w1, y], by simp, by simp [hxy, hxw.1, hx1', hadj12.1.symm, h2y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · exact hw2P
          · exact hw1P,
        fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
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
        fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact hxw
          · exact hwy⟩
  obtain ⟨p, hplen, hpnd, hp0, hpEnd, hpVerts, hpInt, hpAdj⟩ := hpath_xy
  have hE1_ne := coreBlock_doublePocket_each_has_core_neighbor S hCore hw1P hw2P hw12 hn1
  have hE2_ne := coreBlock_doublePocket_each_has_core_neighbor S hCore hw2P hw1P hw12.symm hn2
  -- Helper: given a step `{u, v}` with faces `fDss ≠ fOpp` (`fOpp = {u, v, w}`) and `w ∈ {w1, w2}`,
  -- the other vertex `w'` cannot be adjacent to BOTH `u` and `v` (else 3 faces on `{u, v}`),
  -- hence `N_core(w')` is `{u}` or `{v}` and `{u/v, w, w'}` is a Delaunay face.
  have hClassify : ∀ (u v : Fin D.m) (fDss fOpp : D.Face) (w : Fin D.m),
      u ≠ v → fDss ≠ fOpp →
      (∀ z ∈ pureShellSites D, z ∉ fDss.val) →
      fDss.val ∩ ({u, v} : Finset (Fin D.m)) = {u, v} →
      fOpp.val = {u, v, w} →
      E = {u, v} →
      w ∈ ({w1, w2} : Finset (Fin D.m)) →
      ∃ w' ∈ pureShellSites D,
        ({w1, w2} : Finset (Fin D.m)) = {w, w'} ∧ w ≠ w' ∧
        VoronoiAdjacent D.center w w' ∧
        ((neighbors D.center w' ∩ deepShellSites D = {u} ∧
          ∃ f2 : D.Face, f2.val = {u, w, w'}) ∨
         (neighbors D.center w' ∩ deepShellSites D = {v} ∧
          ∃ f2 : D.Face, f2.val = {v, w, w'})) := by
    intro u v fDss fOpp w huv hneF hDssNoPure hDssUV hOppVal hEuv hwIn
    have hsubUV (z : Fin D.m) (hz : z = w1 ∨ z = w2) :
        neighbors D.center z ∩ deepShellSites D ⊆ {u, v} := by
      rw [← hEuv, hE_eq]
      rcases hz with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hpair_other : ∃ w' ∈ pureShellSites D, ({w1, w2} : Finset (Fin D.m)) = {w, w'} ∧
        w ≠ w' ∧ VoronoiAdjacent D.center w w' ∧
        (neighbors D.center w' ∩ deepShellSites D).Nonempty ∧
        neighbors D.center w' ∩ deepShellSites D ⊆ {u, v} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwIn
      rcases hwIn with rfl | rfl
      · exact ⟨w2, hw2P, rfl, hw12, hadj12, hE2_ne, hsubUV w2 (Or.inr rfl)⟩
      · exact ⟨w1, hw1P, Finset.pair_comm _ _, hw12.symm, hadj12.symm, hE1_ne, hsubUV w1 (Or.inl rfl)⟩
    obtain ⟨w', hw'P, hEqPair, hww', hadjWW', hEw'Ne, hEw'Sub⟩ := hpair_other
    -- `w'` CANNOT be adjacent to both `u` and `v`.
    have hnotBoth : ¬ (u ∈ neighbors D.center w' ∩ deepShellSites D ∧
        v ∈ neighbors D.center w' ∩ deepShellSites D) := by
      rintro ⟨hu', hv'⟩
      have hadjUV : VoronoiAdjacent D.center u v :=
        adjacent_of_face D fOpp huv (by rw [hOppVal]; simp) (by rw [hOppVal]; simp)
      obtain ⟨f3, hf3Val⟩ := three_cycle_is_face D hadjUV
        (mem_neighbors.mp (Finset.mem_inter.mp hv').1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hu').1)
      have hne3Opp : f3 ≠ fOpp := by
        intro hEq
        have hm : w' ∈ ({u, v, w} : Finset (Fin D.m)) := by rw [← hOppVal, ← hEq, hf3Val]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact (mem_neighbors.mp (Finset.mem_inter.mp hu').1).1 rfl
        · exact (mem_neighbors.mp (Finset.mem_inter.mp hv').1).1 rfl
        · exact hww' rfl
      have hne3Dss : f3 ≠ fDss := fun hEq =>
        hDssNoPure w' hw'P (by rw [← hEq, hf3Val]; simp)
      have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) huv
      have hmemP (f : D.Face) (h1 : u ∈ f.val) (h2 : v ∈ f.val) :
          f ∈ pairFaces D.center Finset.univ u v :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, h1, h2⟩
      have huDss : u ∈ fDss.val := (Finset.mem_inter.mp (by rw [hDssUV]; simp : u ∈ fDss.val ∩ {u, v})).1
      have hvDss : v ∈ fDss.val := (Finset.mem_inter.mp (by rw [hDssUV]; simp : v ∈ fDss.val ∩ {u, v})).1
      have hsub3 : ({fDss, fOpp, f3} : Finset D.Face) ⊆ pairFaces D.center Finset.univ u v := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with hf | hf | hf
        · rw [hf]; exact hmemP fDss huDss hvDss
        · rw [hf]; exact hmemP fOpp (by rw [hOppVal]; simp) (by rw [hOppVal]; simp)
        · rw [hf]; exact hmemP f3 (by rw [hf3Val]; simp) (by rw [hf3Val]; simp)
      have hc3 : ({fDss, fOpp, f3} : Finset D.Face).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne3Opp.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hneF, hne3Dss.symm⟩
      have := (Finset.card_le_card hsub3).trans hle2
      omega
    obtain ⟨z0, hz0⟩ := hEw'Ne
    have hz0UV := hEw'Sub hz0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz0UV
    refine ⟨w', hw'P, hEqPair, hww', hadjWW', ?_⟩
    rcases hz0UV with hz0Eq | hz0Eq
    · rw [hz0Eq] at hz0
      left
      have heqU : neighbors D.center w' ∩ deepShellSites D = {u} := by
        ext t
        simp only [Finset.mem_singleton]
        constructor
        · intro ht
          have htUV := hEw'Sub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
          exact htUV.resolve_right fun htv => hnotBoth ⟨hz0, htv ▸ ht⟩
        · rintro rfl; exact hz0
      have hadjUW : VoronoiAdjacent D.center u w := by
        have huw : u ≠ w := by
          intro hEq; rw [hEq, Finset.insert_eq_of_mem (by simp)] at hOppVal
          have hc := face_val_card_three D fOpp
          rw [hOppVal] at hc
          have := Finset.card_le_two (a := v) (b := w); omega
        exact adjacent_of_face D fOpp huw (by rw [hOppVal]; simp) (by rw [hOppVal]; simp)
      obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjUW hadjWW'
        (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
      exact ⟨heqU, f2, hf2⟩
    · rw [hz0Eq] at hz0
      right
      have heqV : neighbors D.center w' ∩ deepShellSites D = {v} := by
        ext t
        simp only [Finset.mem_singleton]
        constructor
        · intro ht
          have htUV := hEw'Sub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
          exact htUV.resolve_left fun htu => hnotBoth ⟨htu ▸ ht, hz0⟩
        · rintro rfl; exact hz0
      have hadjVW : VoronoiAdjacent D.center v w := by
        have hvw : v ≠ w := by
          intro hEq
          have hc := face_val_card_three D fOpp
          rw [hOppVal, hEq, show ({u, w, w} : Finset (Fin D.m)) = {u, w} by ext t; simp] at hc
          have := Finset.card_le_two (a := u) (b := w); omega
        exact adjacent_of_face D fOpp hvw (by rw [hOppVal]; simp) (by rw [hOppVal]; simp)
      obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjVW hadjWW'
        (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
      exact ⟨heqV, f2, hf2⟩
  rcases hcon with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    have hpa := pureShell_path_step0_contains_oppApex S r p hplen hpnd
      (by rw [hp0, hpEnd]; exact hr) hpInt hpAdj
    have hwIn : sector0OppApex S r ∈ ({w1, w2} : Finset (Fin D.m)) := by
      rcases hpVerts _ hpa.1 with h | h | h | h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
      · simp [h]
      · simp [h]
    obtain ⟨_, _, hneOpp, hvalOpp⟩ := sector0OppFace_spec S r
    have huv : S.core0 r.castSucc ≠ S.core0 r.succ :=
      S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hDssUV : (S.dss0 r).val ∩ {S.core0 r.castSucc, S.core0 r.succ} =
        {S.core0 r.castSucc, S.core0 r.succ} := by
      rw [Finset.inter_eq_right, S.dss0_val r]; simp
    have hDssNoPure : ∀ z ∈ pureShellSites D, z ∉ (S.dss0 r).val := by
      intro z hz hm
      rw [S.dss0_val r, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hz).1 bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp S.shellSites_eq_union.2
          (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩) hz
      · exact Finset.disjoint_left.mp S.shellSites_eq_union.2
          (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩) hz
    obtain ⟨w', hw'P, hEqPair, hww', hadjWW', hside⟩ :=
      hClassify _ _ (S.dss0 r) (sector0OppFace S r) (sector0OppApex S r)
        huv hneOpp.symm hDssNoPure hDssUV hvalOpp (hEqXY.trans hr) hwIn
    exact ⟨r, w', hw'P, hEqPair, hww', hadjWW', hside⟩
  · right
    have hpa := pureShell_path_step1_contains_oppApex S r p hplen hpnd
      (by rw [hp0, hpEnd]; exact hr) hpInt hpAdj
    have hwIn : sector1OppApex S r ∈ ({w1, w2} : Finset (Fin D.m)) := by
      rcases hpVerts _ hpa.1 with h | h | h | h
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
      · simp [h]
      · simp [h]
    obtain ⟨_, _, hneOpp, hvalOpp⟩ := sector1OppFace_spec S r
    have huv : S.core1 r.castSucc ≠ S.core1 r.succ :=
      S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hDssUV : (S.dss1 r).val ∩ {S.core1 r.castSucc, S.core1 r.succ} =
        {S.core1 r.castSucc, S.core1 r.succ} := by
      rw [Finset.inter_eq_right, S.dss1_val r]; simp
    have hDssNoPure : ∀ z ∈ pureShellSites D, z ∉ (S.dss1 r).val := by
      intro z hz hm
      rw [S.dss1_val r, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hz).1 bridge.d1_mem_deep
      · exact Finset.disjoint_left.mp S.shellSites_eq_union.2
          (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩) hz
      · exact Finset.disjoint_left.mp S.shellSites_eq_union.2
          (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩) hz
    obtain ⟨w', hw'P, hEqPair, hww', hadjWW', hside⟩ :=
      hClassify _ _ (S.dss1 r) (sector1OppFace S r) (sector1OppApex S r)
        huv hneOpp.symm hDssNoPure hDssUV hvalOpp (hEqXY.trans hr) hwIn
    exact ⟨r, w', hw'P, hEqPair, hww', hadjWW', hside⟩

/-! ### Exact `D2StepGeometry` Extraction, Pocket Partition & `centralFaces D` Decomposition -/

/-- Step opposite apices lying in `pureShellSites D` are pairwise distinct across
all `a0 + a1` steps of both sectors. -/
theorem oppApex_distinct_on_pureShell {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) :
    (∀ r1 r2 : Fin S.a0, sector0OppApex S r1 ∈ pureShellSites D →
      sector0OppApex S r1 = sector0OppApex S r2 → r1 = r2) ∧
    (∀ r1 r2 : Fin S.a1, sector1OppApex S r1 ∈ pureShellSites D →
      sector1OppApex S r1 = sector1OppApex S r2 → r1 = r2) ∧
    (∀ (r0 : Fin S.a0) (r1 : Fin S.a1), sector0OppApex S r0 ∈ pureShellSites D →
      sector0OppApex S r0 ≠ sector1OppApex S r1) := by
  have hPairOfPure (w : Fin D.m) (hwP : w ∈ pureShellSites D)
      (u1 v1 u2 v2 : Fin D.m) (hu1 : u1 ∈ deepShellSites D) (hv1 : v1 ∈ deepShellSites D)
      (hu2 : u2 ∈ deepShellSites D) (hv2 : v2 ∈ deepShellSites D)
      (h12 : u1 ≠ v1) (h34 : u2 ≠ v2)
      (hadj1 : VoronoiAdjacent D.center u1 w) (hadj2 : VoronoiAdjacent D.center v1 w)
      (hadj3 : VoronoiAdjacent D.center u2 w) (hadj4 : VoronoiAdjacent D.center v2 w) :
      ({u1, v1} : Finset (Fin D.m)) = {u2, v2} := by
    let T : Finset (Fin D.m) := {u1, v1, u2, v2}
    have hTsub : T ⊆ deepShellSites D := by
      intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hTadj (z : Fin D.m) (hz : z ∈ T) : VoronoiAdjacent D.center z w := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcl := coreConsecutive_clique_card_le_two S hTsub fun x hx y hy hxy => by
      have hxw := hTadj x hx
      have hwy := (hTadj y hy).symm
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact no_pureShell_path_between_nonconsecutive_core S [x, w, y] (by simp) hnd
        (hTsub hx) (hTsub hy)
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hwP)
        (fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact hxw
          · exact hwy)
    have hsub1 : ({u1, v1} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
    have hsub2 : ({u2, v2} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
    have hT1 : ({u1, v1} : Finset (Fin D.m)) = T :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair h12]; exact hcl)
    have h2sub1 : ({u2, v2} : Finset (Fin D.m)) ⊆ {u1, v1} := hT1 ▸ hsub2
    exact (Finset.eq_of_subset_of_card_le h2sub1 (by rw [Finset.card_pair h34, Finset.card_pair h12])).symm
  have hadj0 (r : Fin S.a0) (hwP : sector0OppApex S r ∈ pureShellSites D) :
      VoronoiAdjacent D.center (S.core0 r.castSucc) (sector0OppApex S r) ∧
      VoronoiAdjacent D.center (S.core0 r.succ) (sector0OppApex S r) := by
    obtain ⟨_, _, _, hval⟩ := sector0OppFace_spec S r
    have hne1 : S.core0 r.castSucc ≠ sector0OppApex S r := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
        (h ▸ hwP)
    have hne2 : S.core0 r.succ ≠ sector0OppApex S r := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
        (h ▸ hwP)
    exact ⟨adjacent_of_face D (sector0OppFace S r) hne1 (by rw [hval]; simp) (by rw [hval]; simp),
      adjacent_of_face D (sector0OppFace S r) hne2 (by rw [hval]; simp) (by rw [hval]; simp)⟩
  have hadj1 (r : Fin S.a1) (hwP : sector1OppApex S r ∈ pureShellSites D) :
      VoronoiAdjacent D.center (S.core1 r.castSucc) (sector1OppApex S r) ∧
      VoronoiAdjacent D.center (S.core1 r.succ) (sector1OppApex S r) := by
    obtain ⟨_, _, _, hval⟩ := sector1OppFace_spec S r
    have hne1 : S.core1 r.castSucc ≠ sector1OppApex S r := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
        (h ▸ hwP)
    have hne2 : S.core1 r.succ ≠ sector1OppApex S r := fun h =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
        (h ▸ hwP)
    exact ⟨adjacent_of_face D (sector1OppFace S r) hne1 (by rw [hval]; simp) (by rw [hval]; simp),
      adjacent_of_face D (sector1OppFace S r) hne2 (by rw [hval]; simp) (by rw [hval]; simp)⟩
  have hc0DS (i : Fin (S.a0 + 1)) : S.core0 i ∈ deepShellSites D :=
    Finset.mem_filter.mpr ⟨S.core0_shell i, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 i).symm⟩
  have hc1DS (i : Fin (S.a1 + 1)) : S.core1 i ∈ deepShellSites D :=
    Finset.mem_filter.mpr ⟨S.core1_shell i, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 i).symm⟩
  have huniq := step_index_unique_of_pair S
  refine ⟨?_, ?_, ?_⟩
  · intro r1 r2 hwP hEq
    have h1 := hadj0 r1 hwP
    have h2 := hadj0 r2 (hEq ▸ hwP)
    have hpair := hPairOfPure (sector0OppApex S r1) hwP _ _ _ _ (hc0DS _) (hc0DS _) (hc0DS _) (hc0DS _)
      (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      h1.1 h1.2 (hEq ▸ h2.1) (hEq ▸ h2.2)
    exact huniq.1 r1 r2 hpair
  · intro r1 r2 hwP hEq
    have h1 := hadj1 r1 hwP
    have h2 := hadj1 r2 (hEq ▸ hwP)
    have hpair := hPairOfPure (sector1OppApex S r1) hwP _ _ _ _ (hc1DS _) (hc1DS _) (hc1DS _) (hc1DS _)
      (S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      (S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      h1.1 h1.2 (hEq ▸ h2.1) (hEq ▸ h2.2)
    exact huniq.2.1 r1 r2 hpair
  · intro r0 r1 hwP hEq
    have h1 := hadj0 r0 hwP
    have h2 := hadj1 r1 (hEq ▸ hwP)
    have hpair := hPairOfPure (sector0OppApex S r0) hwP _ _ _ _ (hc0DS _) (hc0DS _) (hc1DS _) (hc1DS _)
      (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      (S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
      h1.1 h1.2 (hEq ▸ h2.1) (hEq ▸ h2.2)
    exact huniq.2.2 r0 r1 hpair

/-- Exact per-step geometric realization of one sector step `(u, v)` with deep
face `fDss`: classifies it into `C2`, `C4`, or `C6 diag` and packages its
exact pure-shell pocket vertices and `SSS` faces directly on `D`. -/
structure D2StepGeometry {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (u v : Fin D.m) (fDss : D.Face) where
  kind : D2BlockKind
  oppFace : D.Face
  oppApex : Fin D.m
  oppFace_ne : oppFace ≠ fDss
  oppFace_val : oppFace.val = {u, v, oppApex}
  pocketSites : Finset (Fin D.m)
  pocketSites_sub : pocketSites ⊆ pureShellSites D
  pocketSites_card : pocketSites.card = blockEarDelta kind
  sssFaces : Finset D.Face
  sssFaces_sub : sssFaces ⊆ centralFaces D
  sssFaces_nonDeep : ∀ f ∈ sssFaces, f ∈ nonDeepFaces D
  sssFaces_card : sssFaces.card = blockEarDelta kind
  sssFaces_pure_inter : ∀ f ∈ sssFaces,
    (f.val ∩ pureShellSites D).Nonempty ∧ f.val ∩ pureShellSites D ⊆ pocketSites
  c2_spec : kind = .c2 → oppApex ∈ BoundarySites D ∧ pocketSites = ∅ ∧ sssFaces = ∅
  c4_spec : kind = .c4 → oppApex ∈ singlePocketSites D ∧ pocketSites = {oppApex} ∧ sssFaces = {oppFace}
  c6_spec : ∀ diag : Bool, kind = .c6 diag →
    ∃ w' ∈ pureShellSites D, ∃ f2 : D.Face,
      oppApex ≠ w' ∧ ({oppApex, w'} : Finset (Fin D.m)) ∈ doublePocketEdges D ∧
      pocketSites = {oppApex, w'} ∧
      f2 ≠ oppFace ∧ sssFaces = {oppFace, f2} ∧
      (diag = false → neighbors D.center w' ∩ deepShellSites D = {u} ∧ f2.val = {u, oppApex, w'}) ∧
      (diag = true → neighbors D.center w' ∩ deepShellSites D = {v} ∧ f2.val = {v, oppApex, w'})

/-- Under `singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`,
every pure-shell site belongs either to `singlePocketSites D` or to a unique
edge of `doublePocketEdges D`. -/
theorem pureShell_eq_single_union_double {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    singlePocketSites D ∪ (doublePocketEdges D).biUnion id = pureShellSites D ∧
    Disjoint (singlePocketSites D) ((doublePocketEdges D).biUnion id) ∧
    (↑(doublePocketEdges D) : Set (Finset (Fin D.m))).PairwiseDisjoint id := by
  have hdisj_edges :
      (↑(doublePocketEdges D) : Set (Finset (Fin D.m))).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨_, s₁, s₂, _, _, _, rfl, hn₁, hn₂⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, t₁, t₂, _, _, _, rfl, hm₁, hm₂⟩ := Finset.mem_filter.mp he₂
    change Disjoint ({s₁, s₂} : Finset (Fin D.m)) {t₁, t₂}
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · exact hne (by rw [Finset.singleton_injective (hn₁.symm.trans hm₁)])
    · exact hne (by rw [Finset.singleton_injective (hn₁.symm.trans hm₂), Finset.pair_comm])
    · exact hne (by rw [Finset.singleton_injective (hn₂.symm.trans hm₁), Finset.pair_comm])
    · exact hne (by rw [Finset.singleton_injective (hn₂.symm.trans hm₂)])
  let dblVerts : Finset (Fin D.m) := (doublePocketEdges D).biUnion id
  have hdbl_card : dblVerts.card = 2 * doublePocketCount D := by
    rw [Finset.card_biUnion hdisj_edges]
    calc
      (∑ e ∈ doublePocketEdges D, e.card) = ∑ _e ∈ doublePocketEdges D, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            exact ((mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1
      _ = 2 * doublePocketCount D := by simp [doublePocketCount, Nat.mul_comm]
  have hdbl_sub : dblVerts ⊆ pureShellSites D := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, s₁, s₂, hs₁, hs₂, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl <;> assumption
  have hdisj_sd : Disjoint (singlePocketSites D) dblVerts := by
    rw [Finset.disjoint_left]
    intro x hxs hxd
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hxd
    obtain ⟨heEdge, s₁, s₂, hs₁, hs₂, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj : VoronoiAdjacent D.center s₁ s₂ :=
      (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp heEdge
    have hno := (Finset.mem_filter.mp hxs).2
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact hno s₂ hs₂ hadj
    · exact hno s₁ hs₁ hadj.symm
  have hunion_sub : singlePocketSites D ∪ dblVerts ⊆ pureShellSites D :=
    Finset.union_subset (Finset.filter_subset _ _) hdbl_sub
  have hunion_eq : singlePocketSites D ∪ dblVerts = pureShellSites D :=
    Finset.eq_of_subset_of_card_le hunion_sub (by
      rw [Finset.card_union_of_disjoint hdisj_sd, hdbl_card]; exact hPockets.ge)
  exact ⟨hunion_eq, hdisj_sd, hdisj_edges⟩

/-- Helper: extract the exact `D2StepGeometry` for sector `0` step `r: Fin S.a0`. -/
def extractStepGeo0 {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (r : Fin S.a0) :
    D2StepGeometry D (S.core0 r.castSucc) (S.core0 r.succ) (S.dss0 r) := by
  let u := S.core0 r.castSucc
  let v := S.core0 r.succ
  let fOpp := sector0OppFace S r
  let w := sector0OppApex S r
  have hspec := sector0OppFace_spec S r
  have huv : u ≠ v := S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
  have huDS : u ∈ deepShellSites D :=
    Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
  have hvDS : v ∈ deepShellSites D :=
    Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
  have hOppSubInt (hwP : w ∈ pureShellSites D) : fOpp ∈ centralFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rw [hspec.2.2.2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ShellSites_subset_interior D (S.core0_shell _)
    · exact ShellSites_subset_interior D (S.core0_shell _)
    · exact ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1
  have hOppPureInter (hwP : w ∈ pureShellSites D) : fOpp.val ∩ pureShellSites D = {w} := by
    ext x
    dsimp only [fOpp, u, v, w]
    rw [Finset.mem_inter, hspec.2.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hxP⟩
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS hxP).elim
      · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS hxP).elim
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hwP⟩
  by_cases hwB : w ∈ BoundarySites D
  · exact {
      kind := .c2
      oppFace := fOpp
      oppApex := w
      oppFace_ne := hspec.2.2.1
      oppFace_val := hspec.2.2.2
      pocketSites := ∅
      pocketSites_sub := Finset.empty_subset _
      pocketSites_card := rfl
      sssFaces := ∅
      sssFaces_sub := Finset.empty_subset _
      sssFaces_nonDeep := fun _ h => (Finset.notMem_empty _ h).elim
      sssFaces_card := rfl
      sssFaces_pure_inter := fun _ h => (Finset.notMem_empty _ h).elim
      c2_spec := fun _ => ⟨hwB, rfl, rfl⟩
      c4_spec := fun h => by cases h
      c6_spec := fun _ h => by cases h
    }
  · have hwP : w ∈ pureShellSites D := (sector0OppApex_mem_boundary_or_pureShell S r).resolve_left hwB
    have hsplit := pureShell_eq_single_union_double D hPockets
    by_cases hwS : w ∈ singlePocketSites D
    · exact {
        kind := .c4
        oppFace := fOpp
        oppApex := w
        oppFace_ne := hspec.2.2.1
        oppFace_val := hspec.2.2.2
        pocketSites := {w}
        pocketSites_sub := Finset.singleton_subset_iff.mpr hwP
        pocketSites_card := by simp [blockEarDelta]
        sssFaces := {fOpp}
        sssFaces_sub := Finset.singleton_subset_iff.mpr (hOppSubInt hwP)
        sssFaces_nonDeep := fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hspec.1
        sssFaces_card := by simp [blockEarDelta]
        sssFaces_pure_inter := fun f hf => by
          rw [Finset.mem_singleton.mp hf, hOppPureInter hwP]
          exact ⟨Finset.singleton_nonempty w, Finset.Subset.refl _⟩
        c2_spec := fun h => by cases h
        c4_spec := fun _ => ⟨hwS, rfl, rfl⟩
        c6_spec := fun _ h => by cases h
      }
    · have hwDbl : w ∈ (doublePocketEdges D).biUnion id := by
        have hm := hwP
        rw [← hsplit.1] at hm
        exact (Finset.mem_union.mp hm).resolve_left hwS
      -- Extract the unique double-pocket partner `w'` and second `SSS` face `f2`
      have hC6_ex : ∃ (diag : Bool) (w' : Fin D.m) (f2 : D.Face),
          w' ∈ pureShellSites D ∧ w ≠ w' ∧ ({w, w'} : Finset (Fin D.m)) ∈ doublePocketEdges D ∧
          f2 ≠ fOpp ∧
          (diag = false → neighbors D.center w' ∩ deepShellSites D = {u} ∧ f2.val = {u, w, w'}) ∧
          (diag = true → neighbors D.center w' ∩ deepShellSites D = {v} ∧ f2.val = {v, w, w'}) := by
        obtain ⟨e, heDbl, hwe⟩ := Finset.mem_biUnion.mp hwDbl
        have hNw_ge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
          have hwu : w ≠ u := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hwP)
          have hwv : w ≠ v := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hwP)
          have hsub : ({u, v} : Finset (Fin D.m)) ⊆ neighbors D.center w ∩ deepShellSites D := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
                (adjacent_of_face D fOpp hwu (by dsimp only [fOpp, w]; rw [hspec.2.2.2]; simp)
                  (by dsimp only [fOpp, u]; rw [hspec.2.2.2]; simp)), huDS⟩
            · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
                (adjacent_of_face D fOpp hwv (by dsimp only [fOpp, w]; rw [hspec.2.2.2]; simp)
                  (by dsimp only [fOpp, v]; rw [hspec.2.2.2]; simp)), hvDS⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair huv] at hc
        have hdist := oppApex_distinct_on_pureShell S
        have hdp := doublePocket_attaches_to_unique_step S hCore heDbl
        rcases hdp with ⟨r', w', hw'P, heEq, hneAp, _, hside⟩ | ⟨r', w', hw'P, heEq, hneAp, _, hside⟩
        · have hwEq : w = sector0OppApex S r' := by
            rw [heEq, id_eq, Finset.mem_insert, Finset.mem_singleton] at hwe
            refine hwe.resolve_right fun hEqW' => ?_
            rw [hEqW'] at hNw_ge2
            rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, Finset.card_singleton] at hNw_ge2 <;> omega
          have hrEq : r = r' := hdist.1 r r' hwP hwEq
          subst hrEq
          have hneF2 (f2 : D.Face) (hw'In : w' ∈ f2.val) : f2 ≠ fOpp := by
            intro hEq
            have hm : w' ∈ ({u, v, w} : Finset (Fin D.m)) := by
              dsimp only [u, v, w]; rw [← hspec.2.2.2]; subst hEq; exact hw'In
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS hw'P
            · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS hw'P
            · exact hneAp rfl
          rcases hside with ⟨hN, f2, hf2⟩ | ⟨hN, f2, hf2⟩
          · refine ⟨false, w', f2, hw'P, hneAp, heEq ▸ heDbl, hneF2 f2 (by rw [hf2]; simp),
              ⟨fun _ => ⟨hN, hf2⟩, fun h => by cases h⟩⟩
          · refine ⟨true, w', f2, hw'P, hneAp, heEq ▸ heDbl, hneF2 f2 (by rw [hf2]; simp),
              ⟨fun h => (by cases h), fun _ => ⟨hN, hf2⟩⟩⟩
        · exfalso
          have hwEq : w = sector1OppApex S r' := by
            rw [heEq, id_eq, Finset.mem_insert, Finset.mem_singleton] at hwe
            refine hwe.resolve_right fun hEqW' => ?_
            rw [hEqW'] at hNw_ge2
            rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, Finset.card_singleton] at hNw_ge2 <;> omega
          exact hdist.2.2 r r' hwP hwEq
      let diag := hC6_ex.choose
      let w' := hC6_ex.choose_spec.choose
      let f2 := hC6_ex.choose_spec.choose_spec.choose
      have hC6 := hC6_ex.choose_spec.choose_spec.choose_spec
      have hf2Val : f2.val = {u, w, w'} ∨ f2.val = {v, w, w'} := by
        cases hdg : diag with
        | false => exact Or.inl (hC6.2.2.2.2.1 hdg).2
        | true => exact Or.inr (hC6.2.2.2.2.2 hdg).2
      have hf2Central : f2 ∈ centralFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rcases hf2Val with h | h <;> rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        · rcases hx with rfl | rfl | rfl
          · exact ShellSites_subset_interior D (S.core0_shell _)
          · exact ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1
          · exact ShellSites_subset_interior D (Finset.mem_filter.mp hC6.1).1
        · rcases hx with rfl | rfl | rfl
          · exact ShellSites_subset_interior D (S.core0_shell _)
          · exact ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1
          · exact ShellSites_subset_interior D (Finset.mem_filter.mp hC6.1).1
      have hf2NonDeep : f2 ∈ nonDeepFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx hxd => ?_⟩
        rcases hf2Val with h | h <;> rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        · rcases hx with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) hxd
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hwP).1 hxd
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hC6.1).1 hxd
        · rcases hx with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) hxd
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hwP).1 hxd
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hC6.1).1 hxd
      have hf2PureInter : f2.val ∩ pureShellSites D = {w, w'} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        rcases hf2Val with h | h <;> rw [h] <;> simp only [Finset.mem_insert, Finset.mem_singleton]
        · constructor
          · rintro ⟨rfl | rfl | rfl, hxP⟩
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS hxP).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwP⟩
            · exact ⟨Or.inr (Or.inr rfl), hC6.1⟩
        · constructor
          · rintro ⟨rfl | rfl | rfl, hxP⟩
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS hxP).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwP⟩
            · exact ⟨Or.inr (Or.inr rfl), hC6.1⟩
      exact {
        kind := .c6 diag
        oppFace := fOpp
        oppApex := w
        oppFace_ne := hspec.2.2.1
        oppFace_val := hspec.2.2.2
        pocketSites := {w, w'}
        pocketSites_sub := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hwP; exact hC6.1]
        pocketSites_card := by rw [Finset.card_pair hC6.2.1]; rfl
        sssFaces := {fOpp, f2}
        sssFaces_sub := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl <;> [exact hOppSubInt hwP; exact hf2Central]
        sssFaces_nonDeep := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl <;> [exact hspec.1; exact hf2NonDeep]
        sssFaces_card := by rw [Finset.card_pair hC6.2.2.2.1.symm]; rfl
        sssFaces_pure_inter := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · rw [hOppPureInter hwP]; exact ⟨Finset.singleton_nonempty w, by simp⟩
          · rw [hf2PureInter]; exact ⟨⟨w, by simp⟩, Finset.Subset.refl _⟩
        c2_spec := fun h => by cases h
        c4_spec := fun h => by cases h
        c6_spec := fun d hd => by
          have hdEq : diag = d := by injection hd
          subst hdEq
          exact ⟨w', hC6.1, f2, hC6.2.1, hC6.2.2.1, rfl, hC6.2.2.2.1, rfl, hC6.2.2.2.2.1, hC6.2.2.2.2.2⟩
      }

/-- Symmetric `D2StepGeometry` extraction for sector `1` step `r: Fin S.a1`,
defined cleanly via `extractStepGeo0 S.swapBoth`. -/
def extractStepGeo1 {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (r : Fin S.a1) :
    D2StepGeometry D (S.core1 r.castSucc) (S.core1 r.succ) (S.dss1 r) :=
  extractStepGeo0 S.swapBoth hCore hPockets r

theorem extractStepGeo0_oppApex {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (r : Fin S.a0) :
    (extractStepGeo0 S hCore hPockets r).oppApex = sector0OppApex S r := by
  unfold extractStepGeo0
  dsimp only
  split_ifs <;> rfl

/-- Helper: `sector0OppFace S.swapBoth r = sector1OppFace S r` and equal apices. -/
private theorem swapBoth_oppApex_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a1) :
    sector0OppFace S.swapBoth r = sector1OppFace S r ∧
    sector0OppApex S.swapBoth r = sector1OppApex S r := by
  obtain ⟨_, _, hne0, hval0⟩ := sector0OppFace_spec S.swapBoth r
  obtain ⟨_, _, hne1, hval1⟩ := sector1OppFace_spec S r
  have hneUV : S.core1 r.castSucc ≠ S.core1 r.succ :=
    S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
  have hfaceEq : sector0OppFace S.swapBoth r = sector1OppFace S r := by
    have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) hneUV
    have hmemP (f : D.Face) (h1 : S.core1 r.castSucc ∈ f.val) (h2 : S.core1 r.succ ∈ f.val) :
        f ∈ pairFaces D.center Finset.univ (S.core1 r.castSucc) (S.core1 r.succ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, h1, h2⟩
    by_contra hne01
    have hsub3 : ({S.dss1 r, sector0OppFace S.swapBoth r, sector1OppFace S r} : Finset D.Face) ⊆
        pairFaces D.center Finset.univ (S.core1 r.castSucc) (S.core1 r.succ) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf | hf <;> rw [hf]
      · exact hmemP _ (by rw [S.dss1_val r]; simp) (by rw [S.dss1_val r]; simp)
      · exact hmemP _ (by rw [hval0]; simp [TwoDeepSectorData.swapBoth])
          (by rw [hval0]; simp [TwoDeepSectorData.swapBoth])
      · exact hmemP _ (by rw [hval1]; simp) (by rw [hval1]; simp)
    have hc3 : ({S.dss1 r, sector0OppFace S.swapBoth r, sector1OppFace S r} : Finset D.Face).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne01]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne0.symm, hne1.symm⟩
    have := (Finset.card_le_card hsub3).trans hle2
    omega
  have hapexEq : sector0OppApex S.swapBoth r = sector1OppApex S r := by
    rw [hfaceEq] at hval0
    have hval0' : (sector1OppFace S r).val =
        {S.core1 r.castSucc, S.core1 r.succ, sector0OppApex S.swapBoth r} := hval0
    have hEq := hval0'.symm.trans hval1
    have hcard3 : ({S.core1 r.castSucc, S.core1 r.succ, sector0OppApex S.swapBoth r} : Finset (Fin D.m)).card = 3 := by
      rw [← hval0']; exact face_val_card_three D (sector1OppFace S r)
    have hne1' : sector0OppApex S.swapBoth r ≠ S.core1 r.castSucc := by
      intro h; rw [h, Finset.insert_eq_of_mem (by simp)] at hcard3
      have := Finset.card_le_two (a := S.core1 r.succ) (b := S.core1 r.castSucc); omega
    have hne2' : sector0OppApex S.swapBoth r ≠ S.core1 r.succ := by
      intro h
      rw [h, show ({S.core1 r.castSucc, S.core1 r.succ, S.core1 r.succ} : Finset (Fin D.m)) =
        {S.core1 r.castSucc, S.core1 r.succ} by ext x; simp] at hcard3
      rw [Finset.card_pair hneUV] at hcard3; omega
    have hmem : sector0OppApex S.swapBoth r ∈
        ({S.core1 r.castSucc, S.core1 r.succ, sector1OppApex S r} : Finset (Fin D.m)) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact (hmem.resolve_left hne1').resolve_left hne2'
  exact ⟨hfaceEq, hapexEq⟩

/-- **Exact Pure-Shell Pocket Partition & `centralFaces D` Decomposition Theorem**:
the extracted per-step geometries `extractStepGeo0` and `extractStepGeo1`
partition `pureShellSites D` pairwise disjointly across all `a0 + a1` steps
with exact ear-count conservation and exact central face decomposition
`centralFaces D = {fX, fY} ⊔ sector0Faces ⊔ sector1Faces ⊔ sssFaces0 ⊔ sssFaces1`. -/
theorem stepGeo_partition_and_centralFaces
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D)
    (hReg : RegimeD2 D) {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    let geo0 := extractStepGeo0 S hCore hPockets
    let geo1 := extractStepGeo1 S hCore hPockets
    let pockets0 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo0 r).pocketSites)
    let pockets1 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo1 r).pocketSites)
    let sss0 : Finset D.Face := Finset.univ.biUnion (fun r => (geo0 r).sssFaces)
    let sss1 : Finset D.Face := Finset.univ.biUnion (fun r => (geo1 r).sssFaces)
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a0))) (fun r => (geo0 r).pocketSites)) ∧
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a1))) (fun r => (geo1 r).pocketSites)) ∧
    Disjoint pockets0 pockets1 ∧
    pockets0 ∪ pockets1 = pureShellSites D ∧
    ((List.finRange S.a0).map fun r => blockEarDelta (geo0 r).kind).sum = pockets0.card ∧
    ((List.finRange S.a1).map fun r => blockEarDelta (geo1 r).kind).sum = pockets1.card ∧
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a0))) (fun r => (geo0 r).sssFaces)) ∧
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a1))) (fun r => (geo1 r).sssFaces)) ∧
    Disjoint sss0 sss1 ∧
    centralFaces D =
      ({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces ∪
        sss0 ∪ sss1 := by
  intro geo0 geo1 pockets0 pockets1 sss0 sss1
  have hsplit := pureShell_eq_single_union_double D hPockets
  have hdist := oppApex_distinct_on_pureShell S
  -- Key uniqueness: any `z ∈ (geo0 r).pocketSites` uniquely determines `r` (and excludes `geo1`).
  have hPocketElem_char0 (r : Fin S.a0) (z : Fin D.m) (hz : z ∈ (geo0 r).pocketSites) :
      (z ∈ singlePocketSites D ∧ sector0OppApex S r = z) ∨
      (∃ e ∈ doublePocketEdges D, z ∈ e ∧ sector0OppApex S r ∈ e) := by
    have hEqAp : (geo0 r).oppApex = sector0OppApex S r := extractStepGeo0_oppApex S hCore hPockets r
    cases hk : (geo0 r).kind with
    | c2 =>
      have h2 := (geo0 r).c2_spec hk; rw [h2.2.1] at hz; exact (Finset.notMem_empty _ hz).elim
    | c4 =>
      have h4 := (geo0 r).c4_spec hk
      rw [h4.2.1, Finset.mem_singleton] at hz; subst hz
      exact Or.inl ⟨h4.1, hEqAp.symm⟩
    | c6 d =>
      obtain ⟨w', _, _, _, heDbl, hpEq, _⟩ := (geo0 r).c6_spec d hk
      rw [hpEq] at hz
      exact Or.inr ⟨{(geo0 r).oppApex, w'}, heDbl, hz, by rw [← hEqAp]; simp⟩
  have hPocketElem_char1 (r : Fin S.a1) (z : Fin D.m) (hz : z ∈ (geo1 r).pocketSites) :
      (z ∈ singlePocketSites D ∧ sector1OppApex S r = z) ∨
      (∃ e ∈ doublePocketEdges D, z ∈ e ∧ sector1OppApex S r ∈ e) := by
    have hEqAp : (geo1 r).oppApex = sector1OppApex S r :=
      (extractStepGeo0_oppApex S.swapBoth hCore hPockets r).trans (swapBoth_oppApex_eq S r).2
    cases hk : (geo1 r).kind with
    | c2 =>
      have h2 := (geo1 r).c2_spec hk; rw [h2.2.1] at hz; exact (Finset.notMem_empty _ hz).elim
    | c4 =>
      have h4 := (geo1 r).c4_spec hk
      rw [h4.2.1, Finset.mem_singleton] at hz; subst hz
      exact Or.inl ⟨h4.1, hEqAp.symm⟩
    | c6 d =>
      obtain ⟨w', _, _, _, heDbl, hpEq, _⟩ := (geo1 r).c6_spec d hk
      rw [hpEq] at hz
      exact Or.inr ⟨{(geo1 r).oppApex, w'}, heDbl, hz, by rw [← hEqAp]; simp⟩
  -- Helper: no double-pocket edge contains two distinct opposite apices.
  have hDbl_unique_apex {e : Finset (Fin D.m)} (he : e ∈ doublePocketEdges D) :
      (∀ r1 r2 : Fin S.a0, sector0OppApex S r1 ∈ e → sector0OppApex S r2 ∈ e → r1 = r2) ∧
      (∀ r1 r2 : Fin S.a1, sector1OppApex S r1 ∈ e → sector1OppApex S r2 ∈ e → r1 = r2) ∧
      (∀ (r0 : Fin S.a0) (r1 : Fin S.a1), sector0OppApex S r0 ∈ e → sector1OppApex S r1 ∈ e → False) := by
    have hdp := doublePocket_attaches_to_unique_step S hCore he
    -- Any step opposite apex in `e` has `≥ 2` core neighbors, hence CANNOT be `w'` (which has `1`).
    have h0_ge2 (r : Fin S.a0) (hwP : sector0OppApex S r ∈ pureShellSites D) :
        2 ≤ (neighbors D.center (sector0OppApex S r) ∩ deepShellSites D).card := by
      obtain ⟨_, _, _, hval⟩ := sector0OppFace_spec S r
      have huv : S.core0 r.castSucc ≠ S.core0 r.succ :=
        S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have huDS : S.core0 r.castSucc ∈ deepShellSites D :=
        Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
      have hvDS : S.core0 r.succ ∈ deepShellSites D :=
        Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩
      have hwu : sector0OppApex S r ≠ S.core0 r.castSucc := fun h =>
        Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hwP)
      have hwv : sector0OppApex S r ≠ S.core0 r.succ := fun h =>
        Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hwP)
      have hsub : ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) ⊆
          neighbors D.center (sector0OppApex S r) ∩ deepShellSites D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
            (adjacent_of_face D (sector0OppFace S r) hwu (by rw [hval]; simp) (by rw [hval]; simp)), huDS⟩
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
            (adjacent_of_face D (sector0OppFace S r) hwv (by rw [hval]; simp) (by rw [hval]; simp)), hvDS⟩
      have hc := Finset.card_le_card hsub; rwa [Finset.card_pair huv] at hc
    have h1_ge2 (r : Fin S.a1) (hwP : sector1OppApex S r ∈ pureShellSites D) :
        2 ≤ (neighbors D.center (sector1OppApex S r) ∩ deepShellSites D).card := by
      obtain ⟨_, _, _, hval⟩ := sector1OppFace_spec S r
      have huv : S.core1 r.castSucc ≠ S.core1 r.succ :=
        S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have huDS : S.core1 r.castSucc ∈ deepShellSites D :=
        Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩
      have hvDS : S.core1 r.succ ∈ deepShellSites D :=
        Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩
      have hwu : sector1OppApex S r ≠ S.core1 r.castSucc := fun h =>
        Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hwP)
      have hwv : sector1OppApex S r ≠ S.core1 r.succ := fun h =>
        Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hwP)
      have hsub : ({S.core1 r.castSucc, S.core1 r.succ} : Finset (Fin D.m)) ⊆
          neighbors D.center (sector1OppApex S r) ∩ deepShellSites D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
            (adjacent_of_face D (sector1OppFace S r) hwu (by rw [hval]; simp) (by rw [hval]; simp)), huDS⟩
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr
            (adjacent_of_face D (sector1OppFace S r) hwv (by rw [hval]; simp) (by rw [hval]; simp)), hvDS⟩
      have hc := Finset.card_le_card hsub; rwa [Finset.card_pair huv] at hc
    have heSubPure : e ⊆ pureShellSites D := by
      obtain ⟨_, s1, s2, hs1, hs2, _, rfl, _, _⟩ := Finset.mem_filter.mp he
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rcases hdp with ⟨rStar, w', _, heEq, _, _, hside⟩ | ⟨rStar, w', _, heEq, _, _, hside⟩
    · have hw'Card : (neighbors D.center w' ∩ deepShellSites D).card = 1 := by
        rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, Finset.card_singleton]
      have h0_eq (r : Fin S.a0) (hm : sector0OppApex S r ∈ e) : r = rStar := by
        have hwP : sector0OppApex S r ∈ pureShellSites D := heSubPure hm
        rw [heEq, Finset.mem_insert, Finset.mem_singleton] at hm
        have hEq := hm.resolve_right fun h => by
          have := h0_ge2 r hwP; rw [h, hw'Card] at this; omega
        exact hdist.1 r rStar hwP hEq
      have h1_no (r : Fin S.a1) (hm : sector1OppApex S r ∈ e) : False := by
        have hwP : sector1OppApex S r ∈ pureShellSites D := heSubPure hm
        rw [heEq, Finset.mem_insert, Finset.mem_singleton] at hm
        have hEq := hm.resolve_right fun h => by
          have := h1_ge2 r hwP; rw [h, hw'Card] at this; omega
        exact hdist.2.2 rStar r (hEq ▸ hwP) hEq.symm
      exact ⟨fun r1 r2 h1 h2 => (h0_eq r1 h1).trans (h0_eq r2 h2).symm,
        fun r1 _ h1 _ => (h1_no r1 h1).elim,
        fun _ r1 _ h1 => h1_no r1 h1⟩
    · have hw'Card : (neighbors D.center w' ∩ deepShellSites D).card = 1 := by
        rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, Finset.card_singleton]
      have h1_eq (r : Fin S.a1) (hm : sector1OppApex S r ∈ e) : r = rStar := by
        have hwP : sector1OppApex S r ∈ pureShellSites D := heSubPure hm
        rw [heEq, Finset.mem_insert, Finset.mem_singleton] at hm
        have hEq := hm.resolve_right fun h => by
          have := h1_ge2 r hwP; rw [h, hw'Card] at this; omega
        exact hdist.2.1 r rStar hwP hEq
      have h0_no (r : Fin S.a0) (hm : sector0OppApex S r ∈ e) : False := by
        have hwP : sector0OppApex S r ∈ pureShellSites D := heSubPure hm
        rw [heEq, Finset.mem_insert, Finset.mem_singleton] at hm
        have hEq := hm.resolve_right fun h => by
          have := h0_ge2 r hwP; rw [h, hw'Card] at this; omega
        exact hdist.2.2 r rStar hwP hEq
      exact ⟨fun r1 _ h1 _ => (h0_no r1 h1).elim,
        fun r1 r2 h1 h2 => (h1_eq r1 h1).trans (h1_eq r2 h2).symm,
        fun r0 _ h0 _ => h0_no r0 h0⟩
  -- Deduce pairwise disjointness of `pocketSites`
  have hEdgeEq {e1 e2 : Finset (Fin D.m)} (h1 : e1 ∈ doublePocketEdges D)
      (h2 : e2 ∈ doublePocketEdges D) {z : Fin D.m} (hz1 : z ∈ e1) (hz2 : z ∈ e2) : e1 = e2 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hsplit.2.2 h1 h2 hne) hz1 hz2
  have hPw0 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a0)))
      (fun r => (geo0 r).pocketSites) := by
    intro r1 _ r2 _ hne
    change Disjoint (geo0 r1).pocketSites (geo0 r2).pocketSites
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases hPocketElem_char0 r1 z hz1 with ⟨hS1, hA1⟩ | ⟨e1, he1, hze1, hAe1⟩ <;>
    rcases hPocketElem_char0 r2 z hz2 with ⟨_, hA2⟩ | ⟨e2, he2, hze2, hAe2⟩
    · exact hne (hdist.1 r1 r2 (hA1 ▸ (Finset.mem_filter.mp hS1).1) (hA1.trans hA2.symm))
    · exact Finset.disjoint_left.mp hsplit.2.1 hS1 (Finset.mem_biUnion.mpr ⟨e2, he2, hze2⟩)
    · exact Finset.disjoint_left.mp hsplit.2.1 (by assumption) (Finset.mem_biUnion.mpr ⟨e1, he1, hze1⟩)
    · have heq := hEdgeEq he1 he2 hze1 hze2
      subst heq
      exact hne ((hDbl_unique_apex he1).1 r1 r2 hAe1 hAe2)
  have hPw1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a1)))
      (fun r => (geo1 r).pocketSites) := by
    intro r1 _ r2 _ hne
    change Disjoint (geo1 r1).pocketSites (geo1 r2).pocketSites
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases hPocketElem_char1 r1 z hz1 with ⟨hS1, hA1⟩ | ⟨e1, he1, hze1, hAe1⟩ <;>
    rcases hPocketElem_char1 r2 z hz2 with ⟨_, hA2⟩ | ⟨e2, he2, hze2, hAe2⟩
    · exact hne (hdist.2.1 r1 r2 (hA1 ▸ (Finset.mem_filter.mp hS1).1) (hA1.trans hA2.symm))
    · exact Finset.disjoint_left.mp hsplit.2.1 hS1 (Finset.mem_biUnion.mpr ⟨e2, he2, hze2⟩)
    · exact Finset.disjoint_left.mp hsplit.2.1 (by assumption) (Finset.mem_biUnion.mpr ⟨e1, he1, hze1⟩)
    · have heq := hEdgeEq he1 he2 hze1 hze2
      subst heq
      exact hne ((hDbl_unique_apex he1).2.1 r1 r2 hAe1 hAe2)
  have hDisj01 : Disjoint pockets0 pockets1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    obtain ⟨r0, _, hzr0⟩ := Finset.mem_biUnion.mp hz0
    obtain ⟨r1, _, hzr1⟩ := Finset.mem_biUnion.mp hz1
    rcases hPocketElem_char0 r0 z hzr0 with ⟨hS0, hA0⟩ | ⟨e0, he0, hze0, hAe0⟩ <;>
    rcases hPocketElem_char1 r1 z hzr1 with ⟨_, hA1⟩ | ⟨e1, he1, hze1, hAe1⟩
    · exact hdist.2.2 r0 r1 (hA0 ▸ (Finset.mem_filter.mp hS0).1) (hA0.trans hA1.symm)
    · exact Finset.disjoint_left.mp hsplit.2.1 hS0 (Finset.mem_biUnion.mpr ⟨e1, he1, hze1⟩)
    · exact Finset.disjoint_left.mp hsplit.2.1 (by assumption) (Finset.mem_biUnion.mpr ⟨e0, he0, hze0⟩)
    · have heq := hEdgeEq he0 he1 hze0 hze1
      subst heq
      exact (hDbl_unique_apex he0).2.2 r0 r1 hAe0 hAe1
  -- Cover `pockets0 ∪ pockets1 = pureShellSites D`
  have hCover : pockets0 ∪ pockets1 = pureShellSites D := by
    refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.union_subset ?_ ?_
      · intro z hz; obtain ⟨r, _, hzr⟩ := Finset.mem_biUnion.mp hz; exact (geo0 r).pocketSites_sub hzr
      · intro z hz; obtain ⟨r, _, hzr⟩ := Finset.mem_biUnion.mp hz; exact (geo1 r).pocketSites_sub hzr
    · intro z hzP
      rw [← hsplit.1] at hzP
      rcases Finset.mem_union.mp hzP with hzS | hzDbl
      · rcases singlePocket_attaches_to_unique_step S hCore hzS with ⟨r, _, hAp⟩ | ⟨r, _, hAp⟩
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩
          have hApEq : (geo0 r).oppApex = z := (extractStepGeo0_oppApex S hCore hPockets r).trans hAp
          cases hk : (geo0 r).kind with
          | c2 =>
            exfalso
            exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
              ((geo0 r).c2_spec hk).1 (hApEq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hzS).1).1)
          | c4 => rw [((geo0 r).c4_spec hk).2.1, hApEq]; simp
          | c6 d =>
            obtain ⟨_, _, _, _, _, hpEq, _⟩ := (geo0 r).c6_spec d hk
            rw [hpEq, hApEq]; simp
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩
          have hApEq : (geo1 r).oppApex = z :=
            ((extractStepGeo0_oppApex S.swapBoth hCore hPockets r).trans (swapBoth_oppApex_eq S r).2).trans hAp
          cases hk : (geo1 r).kind with
          | c2 =>
            exfalso
            exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
              ((geo1 r).c2_spec hk).1 (hApEq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hzS).1).1)
          | c4 => rw [((geo1 r).c4_spec hk).2.1, hApEq]; simp
          | c6 d =>
            obtain ⟨_, _, _, _, _, hpEq, _⟩ := (geo1 r).c6_spec d hk
            rw [hpEq, hApEq]; simp
      · obtain ⟨e, heDbl, hze⟩ := Finset.mem_biUnion.mp hzDbl
        rcases doublePocket_attaches_to_unique_step S hCore heDbl with
          ⟨r, w', _, heEq, _, _, _⟩ | ⟨r, w', _, heEq, _, _, _⟩
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩
          have hApEq : (geo0 r).oppApex = sector0OppApex S r := extractStepGeo0_oppApex S hCore hPockets r
          have hApInDbl : (geo0 r).oppApex ∈ (doublePocketEdges D).biUnion id :=
            Finset.mem_biUnion.mpr ⟨e, heDbl, by rw [heEq, hApEq]; simp⟩
          cases hk : (geo0 r).kind with
          | c2 =>
            exfalso
            exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
              ((geo0 r).c2_spec hk).1
              (Finset.mem_filter.mp (hsplit.1 ▸ Finset.mem_union_right _ hApInDbl)).1
          | c4 =>
            exfalso
            exact Finset.disjoint_left.mp hsplit.2.1 ((geo0 r).c4_spec hk).1 hApInDbl
          | c6 d =>
            obtain ⟨w2, _, _, _, he2, hpEq, _⟩ := (geo0 r).c6_spec d hk
            have heSame : ({(geo0 r).oppApex, w2} : Finset (Fin D.m)) = e :=
              hEdgeEq he2 heDbl (z := (geo0 r).oppApex) (by simp) (by rw [heEq, hApEq]; simp)
            rw [hpEq, heSame]; exact hze
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩
          have hApEq : (geo1 r).oppApex = sector1OppApex S r :=
            (extractStepGeo0_oppApex S.swapBoth hCore hPockets r).trans (swapBoth_oppApex_eq S r).2
          have hApInDbl : (geo1 r).oppApex ∈ (doublePocketEdges D).biUnion id :=
            Finset.mem_biUnion.mpr ⟨e, heDbl, by rw [heEq, hApEq]; simp⟩
          cases hk : (geo1 r).kind with
          | c2 =>
            exfalso
            exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
              ((geo1 r).c2_spec hk).1
              (Finset.mem_filter.mp (hsplit.1 ▸ Finset.mem_union_right _ hApInDbl)).1
          | c4 =>
            exfalso
            exact Finset.disjoint_left.mp hsplit.2.1 ((geo1 r).c4_spec hk).1 hApInDbl
          | c6 d =>
            obtain ⟨w2, _, _, _, he2, hpEq, _⟩ := (geo1 r).c6_spec d hk
            have heSame : ({(geo1 r).oppApex, w2} : Finset (Fin D.m)) = e :=
              hEdgeEq he2 heDbl (z := (geo1 r).oppApex) (by simp) (by rw [heEq, hApEq]; simp)
            rw [hpEq, heSame]; exact hze
  -- Ear sum conservation
  have hEars0 : ((List.finRange S.a0).map fun r => blockEarDelta (geo0 r).kind).sum = pockets0.card := by
    rw [Finset.card_biUnion hPw0]
    have hsum : (∑ r : Fin S.a0, (geo0 r).pocketSites.card) =
        ∑ r : Fin S.a0, blockEarDelta (geo0 r).kind :=
      Finset.sum_congr rfl fun r _ => (geo0 r).pocketSites_card
    rw [hsum, ← Fin.sum_univ_def]
  have hEars1 : ((List.finRange S.a1).map fun r => blockEarDelta (geo1 r).kind).sum = pockets1.card := by
    rw [Finset.card_biUnion hPw1]
    have hsum : (∑ r : Fin S.a1, (geo1 r).pocketSites.card) =
        ∑ r : Fin S.a1, blockEarDelta (geo1 r).kind :=
      Finset.sum_congr rfl fun r _ => (geo1 r).pocketSites_card
    rw [hsum, ← Fin.sum_univ_def]
  -- Pairwise disjointness of `sssFaces` via `sssFaces_pure_inter`
  have hPwSss0 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a0)))
      (fun r => (geo0 r).sssFaces) := by
    intro r1 _ r2 _ hne
    change Disjoint (geo0 r1).sssFaces (geo0 r2).sssFaces
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨⟨z, hz⟩, hsub1⟩ := (geo0 r1).sssFaces_pure_inter f hf1
    have hsub2 := ((geo0 r2).sssFaces_pure_inter f hf2).2
    exact Finset.disjoint_left.mp (hPw0 (Finset.mem_univ r1) (Finset.mem_univ r2) hne)
      (hsub1 hz) (hsub2 hz)
  have hPwSss1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.a1)))
      (fun r => (geo1 r).sssFaces) := by
    intro r1 _ r2 _ hne
    change Disjoint (geo1 r1).sssFaces (geo1 r2).sssFaces
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨⟨z, hz⟩, hsub1⟩ := (geo1 r1).sssFaces_pure_inter f hf1
    have hsub2 := ((geo1 r2).sssFaces_pure_inter f hf2).2
    exact Finset.disjoint_left.mp (hPw1 (Finset.mem_univ r1) (Finset.mem_univ r2) hne)
      (hsub1 hz) (hsub2 hz)
  have hDisjSss01 : Disjoint sss0 sss1 := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    obtain ⟨r0, _, hfr0⟩ := Finset.mem_biUnion.mp hf0
    obtain ⟨r1, _, hfr1⟩ := Finset.mem_biUnion.mp hf1
    obtain ⟨⟨z, hz⟩, hsub0⟩ := (geo0 r0).sssFaces_pure_inter f hfr0
    have hsub1 := ((geo1 r1).sssFaces_pure_inter f hfr1).2
    exact Finset.disjoint_left.mp hDisj01
      (Finset.mem_biUnion.mpr ⟨r0, Finset.mem_univ _, hsub0 hz⟩)
      (Finset.mem_biUnion.mpr ⟨r1, Finset.mem_univ _, hsub1 hz⟩)
  -- Exact `centralFaces D` decomposition via Euler count (`centralFaces_card_eq`).
  have hCentralEq : centralFaces D =
      ({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces ∪
        sss0 ∪ sss1 := by
    let P := extractCentralPatchData D hT hCore
    have hcfCard := centralFaces_card_eq D hT hCore P
    rw [hReg.2.1] at hcfCard
    have hsss0Card : sss0.card = pockets0.card := by
      rw [Finset.card_biUnion hPwSss0, Finset.card_biUnion hPw0]
      exact Finset.sum_congr rfl fun r _ => by rw [(geo0 r).sssFaces_card, (geo0 r).pocketSites_card]
    have hsss1Card : sss1.card = pockets1.card := by
      rw [Finset.card_biUnion hPwSss1, Finset.card_biUnion hPw1]
      exact Finset.sum_congr rfl fun r _ => by rw [(geo1 r).sssFaces_card, (geo1 r).pocketSites_card]
    have hsubCentral :
        ({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces ∪
          sss0 ∪ sss1 ⊆ centralFaces D := by
      intro f hf
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ((((rfl | rfl) | hs0) | hs1) | hss0) | hss1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rw [bridge.fX_val, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact DeepSites_subset_interior D bridge.d0_mem_deep
        · exact DeepSites_subset_interior D bridge.d1_mem_deep
        · exact ShellSites_subset_interior D bridge.pX_shell
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rw [bridge.fY_val, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact DeepSites_subset_interior D bridge.d0_mem_deep
        · exact DeepSites_subset_interior D bridge.d1_mem_deep
        · exact ShellSites_subset_interior D bridge.pY_shell
      · rw [← S.dss0_image] at hs0
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rw [S.dss0_val r, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact DeepSites_subset_interior D bridge.d0_mem_deep
        · exact ShellSites_subset_interior D (S.core0_shell _)
        · exact ShellSites_subset_interior D (S.core0_shell _)
      · rw [← S.dss1_image] at hs1
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rw [S.dss1_val r, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact DeepSites_subset_interior D bridge.d1_mem_deep
        · exact ShellSites_subset_interior D (S.core1_shell _)
        · exact ShellSites_subset_interior D (S.core1_shell _)
      · obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hss0; exact (geo0 r).sssFaces_sub hfr
      · obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hss1; exact (geo1 r).sssFaces_sub hfr
    have hdisj_ports_s0 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector0Faces := by
      rw [Finset.disjoint_left]; intro f hf h0
      exact (Finset.mem_sdiff.mp h0).2 hf
    have hdisj_ports_s1 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector1Faces := by
      rw [Finset.disjoint_left]; intro f hf h1
      exact (Finset.mem_sdiff.mp h1).2 hf
    have hdisj_s0_s1 : Disjoint bridge.sector0Faces bridge.sector1Faces := by
      rw [Finset.disjoint_left]; intro f h0 h1
      rw [← S.dss0_image] at h0; rw [← S.dss1_image] at h1
      obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨r1, _, hEq⟩ := Finset.mem_image.mp h1
      have hd1 : bridge.d1 ∈ (S.dss0 r0).val := by rw [← hEq, S.dss1_val r1]; simp
      rw [S.dss0_val r0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with h | h | h
      · exact bridge.d0_ne_d1 h.symm
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
    have hdeep_disj_sss (Ssss : Finset D.Face) (hnd : ∀ f ∈ Ssss, f ∈ nonDeepFaces D) :
        Disjoint (({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces) Ssss := by
      rw [Finset.disjoint_left]
      intro f hfD hfS
      have hdis := (Finset.mem_filter.mp (hnd f hfS)).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hfD
      rcases hfD with ((rfl | rfl) | h0) | h1
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fX_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fY_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2 bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 bridge.d1_mem_deep
    have hnd0 : ∀ f ∈ sss0, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo0 r).sssFaces_nonDeep f hfr
    have hnd1 : ∀ f ∈ sss1, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo1 r).sssFaces_nonDeep f hfr
    have hcardLHS :
        (({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces ∪
          sss0 ∪ sss1).card = (centralFaces D).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdeep_disj_sss sss1 hnd1, hDisjSss01⟩),
          Finset.card_union_of_disjoint (hdeep_disj_sss sss0 hnd0),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ports_s1, hdisj_s0_s1⟩),
          Finset.card_union_of_disjoint hdisj_ports_s0,
          Finset.card_pair bridge.fX_ne_fY,
          ← S.dss0_image, Finset.card_image_of_injective _ S.dss0_inj, Finset.card_univ, Fintype.card_fin,
          ← S.dss1_image, Finset.card_image_of_injective _ S.dss1_inj, Finset.card_univ, Fintype.card_fin,
          hsss0Card, hsss1Card]
      have hcovCard : pockets0.card + pockets1.card = (pureShellSites D).card := by
        rw [← Finset.card_union_of_disjoint hDisj01, hCover]
      have hshCard := S.shellCount_eq_core_add_pure
      omega
    exact (Finset.eq_of_subset_of_card_le hsubCentral hcardLHS.ge).symm
  exact ⟨hPw0, hPw1, hDisj01, hCover, hEars0, hEars1, hPwSss0, hPwSss1, hDisjSss01, hCentralEq⟩

/-! ## Section 3: Outer-Boundary `e_1 ∈ {0, 1}` Classification & `physicalD2SectorLayout_of_cover` -/

/-- Minimal elementary outer-boundary regime predicate on raw `D` for `e_1 ∈ {0, 1}`:
- `e1Flag = false`: zero `OOO` boundary edges (`oooBoundaryEdges D = ∅`),
- `e1Flag = true`: a single excised `OOO` ear `kEar` owning all `OOO` boundary edges
  (`isSingleEar D kEar ∧ oooBoundaryEdges D = {boundaryPrev D kEar, kEar}`). -/
def D2OuterBoundaryRegime {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (e1Flag : Bool) : Prop :=
  match e1Flag with
  | false => oooBoundaryEdges D = ∅
  | true => ∃ kEar : Fin D.B, isSingleEar D kEar ∧
      oooBoundaryEdges D = {boundaryPrev D kEar, kEar}

/-- Unconditional `B = 15` outer-boundary regime (`e1 = 0`). -/
theorem d2OuterBoundaryRegime_of_B15 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 15) :
    D2OuterBoundaryRegime D false :=
  b15_oooBoundaryEdges_empty D hT hB

/-- Unconditional `B = 16, e1 = 0` outer-boundary regime. -/
theorem d2OuterBoundaryRegime_of_B16_e0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) (he1 : singleEarCount D = 0) :
    D2OuterBoundaryRegime D false :=
  b16_oooBoundaryEdges_empty_of_no_ears D hT hB he1

/-- Unconditional `B = 16, e1 = 1` outer-boundary regime directly from
`Frontend.SkeletonForward.b16_ooo_classified`. -/
theorem d2OuterBoundaryRegime_of_B16_e1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) (he1 : singleEarCount D = 1) :
    D2OuterBoundaryRegime D true := by
  obtain ⟨hq0, _, hall⟩ := b16_ooo_classified D hT hB
  obtain ⟨kEar, hkEq⟩ := Finset.card_eq_one.mp he1
  have hkMem : kEar ∈ singleEarIndices D := by rw [hkEq]; simp
  have hkSingle : isSingleEar D kEar := (Finset.mem_filter.mp hkMem).2
  have hrawEq : rawOOOEars D = {kEar} := by
    rw [← hkEq]
    ext j
    simp only [rawOOOEars, singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
    constructor
    · intro hraw
      refine ⟨hraw, fun hq => ?_⟩
      have hpos : 0 < quadCapCount D :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq⟩⟩
      omega
    · exact fun h => h.1
  refine ⟨kEar, hkSingle, Finset.Subset.antisymm ?_ ?_⟩
  · intro j hj
    have hmem : j = kEar ∨ D.boundary.next j = kEar := by
      rcases hall j hj with h1 | h2
      · left
        have : j ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [hrawEq, Finset.mem_singleton] at this; exact this
      · right
        have : D.boundary.next j ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        rw [hrawEq, Finset.mem_singleton] at this; exact this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with rfl | hnext
    · exact Or.inr rfl
    · left
      apply D.boundary.next_injective
      rw [boundaryNext_prev D kEar]; exact hnext
  · have hsub := earOwnedEdges_subset_ooo D hkSingle.1
    have hown : earOwnedEdges D kEar = {boundaryPrev D kEar, kEar} := by
      unfold earOwnedEdges
      have hnf : ¬ isForwardQuadCap D kEar := fun h => hkSingle.2 (Or.inl h)
      have hnb : ¬ isBackwardQuadCap D kEar := fun h => hkSingle.2 (Or.inr h)
      simp [hnf, hnb]
    rwa [hown] at hsub

/-- Exact outer-boundary invariant counts under `D2OuterBoundaryRegime D e1Flag`. -/
theorem d2OuterBoundaryRegime_counts {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {e1Flag : Bool}
    (hBnd : D2OuterBoundaryRegime D e1Flag) :
    (oooBoundaryEdges D).card = (if e1Flag then 2 else 0) ∧
    singleEarCount D = (if e1Flag then 1 else 0) ∧
    quadCapCount D = 0 := by
  have hle := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ear_cap_edges_le_ooo D
  cases e1Flag with
  | false =>
    change oooBoundaryEdges D = ∅ at hBnd
    rw [hBnd, Finset.card_empty] at hle ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  | true =>
    obtain ⟨kEar, hkSingle, hoooEq⟩ := hBnd
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hne : boundaryPrev D kEar ≠ kEar := by
      intro hEq
      have hn : D.boundary.next kEar = kEar := by
        conv_lhs => rw [← hEq]; exact boundaryNext_prev D kEar
      exact D.boundary.neighbor_labels_ne (by omega) kEar (congrArg D.boundary.owner hn).symm
    have hcard2 : (oooBoundaryEdges D).card = 2 := by rw [hoooEq, Finset.card_pair hne]
    have hge1 : 1 ≤ singleEarCount D :=
      Finset.card_pos.mpr ⟨kEar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkSingle⟩⟩
    rw [hcard2] at hle
    simp only [↓reduceIte]
    exact ⟨hcard2, by omega, by omega⟩

/-- Complete geometric structure of the single excised `OOO` ear (`e1 = 1`) and
its opposite cut-chord backing face `fBack` on raw `D`. -/
structure SingleEarCutData (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites) where
  kEar : Fin D.B
  isSingle : isSingleEar D kEar
  ooo_eq : oooBoundaryEdges D = {boundaryPrev D kEar, kEar}
  kPrev : Fin D.B
  kNext : Fin D.B
  kPrev_eq : kPrev = ownerPrev D kEar
  kNext_eq : kNext = D.boundary.next kEar
  fEar : D.Face
  fEar_eq : fEar = boundaryEdgeFace D kEar
  fBack : D.Face
  fBack_ne_fEar : fBack ≠ fEar
  sCut : Fin D.m
  sCut_shell : sCut ∈ ShellSites D
  fBack_val : fBack.val = {D.boundary.owner kPrev, D.boundary.owner kNext, sCut}
  fBack_dir : directedEdges (positiveTriangle fBack) =
    {(D.boundary.owner kPrev, D.boundary.owner kNext),
     (D.boundary.owner kNext, sCut),
     (sCut, D.boundary.owner kPrev)}
  ordBnd : Finset (Fin D.B)
  ordBnd_eq : ordBnd = ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev
  ordSOO : Finset D.Face
  ordSOO_eq : ordSOO = ordBnd.image (boundaryEdgeFace D)
  ordSOO_inj : Set.InjOn (boundaryEdgeFace D) ordBnd
  face_partition_univ :
    centralFaces D ∪ ssoFaces P ∪ ordSOO ∪ {fEar} ∪ {fBack} = Finset.univ
  disj_central_sso : Disjoint (centralFaces D) (ssoFaces P)
  disj_central_ord : Disjoint (centralFaces D) ordSOO
  disj_sso_ord : Disjoint (ssoFaces P) ordSOO
  fEar_not_in_three : fEar ∉ centralFaces D ∪ ssoFaces P ∪ ordSOO
  fBack_not_in_four : fBack ∉ centralFaces D ∪ ssoFaces P ∪ ordSOO ∪ {fEar}

/-- **Unconditional Single-Ear (`e1 = 1`) Backing-Face & 5-Way Face-Partition Extractor**:
directly from `CoreBlockCover D` and `D2OuterBoundaryRegime D true` (with no extra
assumptions on long `OO` chords!), extracts `fBack`, proves the exact 5-way face
partition by Euler count, and proves `sCut ∈ ShellSites D` by twin-face orientation. -/
def extractSingleEarCutData (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites)
    (hBnd : D2OuterBoundaryRegime D true) :
    SingleEarCutData D P := by
  let kEar := hBnd.choose
  have hkSingle : isSingleEar D kEar := hBnd.choose_spec.1
  have hoooEq : oooBoundaryEdges D = {boundaryPrev D kEar, kEar} := hBnd.choose_spec.2
  let kPrev := ownerPrev D kEar
  let kNext := D.boundary.next kEar
  have hkPrevEq : boundaryPrev D kEar = kPrev := boundaryPrev_eq_ownerPrev D kEar
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := seven_le_boundary D
  have hnextPrev : D.boundary.next kPrev = kEar := ownerNext_ownerPrev D kEar
  have hnext2 : D.boundary.next (D.boundary.next kPrev) = kNext := by rw [hnextPrev]
  have h12 : kPrev ≠ kEar := by
    intro h; exact D.boundary.neighbor_labels_ne (by omega) kPrev
      (congrArg D.boundary.owner (hnextPrev.trans h.symm)).symm
  have h23 : kEar ≠ kNext := fun h =>
    D.boundary.neighbor_labels_ne (by omega) kEar (congrArg D.boundary.owner h)
  have h13 : kPrev ≠ kNext := by
    intro h
    have h2 : ownerStep D 2 kPrev = kPrev := (ownerStep_two_ownerPrev D kEar).trans h.symm
    have hsh : boundaryShift D kPrev 2 = boundaryShift D kPrev 0 := by
      rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift,
        h2, boundaryShift_zero]
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kPrev (by omega) (by omega)).mp hsh
    omega
  -- Existence of `fBack` via `OriginalOwnerEar.exists_faces`
  let fEar := boundaryEdgeFace D kEar
  have hfEarVal : fEar.val = {D.boundary.owner kPrev, D.boundary.owner kEar, D.boundary.owner kNext} := by
    rw [rawOOOEars_face_val D hkSingle.1, hkPrevEq]
  have hchord : VoronoiAdjacent D.center
      (D.boundary.owner (D.boundary.next (D.boundary.next kPrev))) (D.boundary.owner kPrev) := by
    rw [hnext2]
    exact adjacent_of_face D fEar (D.owner_injective.ne h13.symm)
      (by rw [hfEarVal]; simp) (by rw [hfEarVal]; simp)
  have hexF := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces
    D.boundary D.normalizedCover D.rho_half D.normalizedCover D.prepared.private_points
    (by omega) kPrev hchord
  let fBack : D.Face := hexF.choose_spec.choose
  have hfEar_eq_ex : hexF.choose = fEar := by
    have hval := hexF.choose_spec.choose_spec.2.1
    apply boundaryEdgeFace_unique D kEar
    · rw [hval, hnextPrev]; simp
    · rw [hval, hnext2]; change D.boundary.owner kNext ∈ _; simp
  have hfBack_ne : fBack ≠ fEar := by
    rw [← hfEar_eq_ex]; exact hexF.choose_spec.choose_spec.1.symm
  have hfBack_edge : (D.boundary.owner kPrev, D.boundary.owner kNext) ∈
      directedEdges (positiveTriangle fBack) := by
    have h : (D.boundary.owner kPrev, D.boundary.owner (D.boundary.next (D.boundary.next kPrev))) ∈
        directedEdges (positiveTriangle fBack) := hexF.choose_spec.choose_spec.2.2
    rwa [hnext2] at h
  -- Ordinary boundary edges `ordBnd` and `ordSOO`
  let ordBnd : Finset (Fin D.B) := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev
  let ordSOO : Finset D.Face := ordBnd.image (boundaryEdgeFace D)
  have hordApexSh (k : Fin D.B) (hk : k ∈ ordBnd) : boundaryEdgeApex D k ∈ ShellSites D := by
    rcases boundaryEdgeApex_mem_boundary_or_shell D k with hB | hS
    · exfalso
      have hm : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hB⟩
      rw [hoooEq, hkPrevEq, Finset.mem_insert, Finset.mem_singleton] at hm
      have hneP : k ≠ kPrev := (Finset.mem_erase.mp hk).1
      have hneE : k ≠ kEar := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rcases hm with rfl | rfl <;> contradiction
    · exact hS
  have hordBndInter (k : Fin D.B) (hk : k ∈ ordBnd) :
      (boundaryEdgeFace D k).val ∩ BoundarySites D =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
    rw [boundaryEdgeFace_val D k]
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    have hnot : boundaryEdgeApex D k ∉ BoundarySites D :=
      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (hordApexSh k hk)
    constructor
    · rintro ⟨rfl | rfl | rfl, hu⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot hu).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
      · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
  have hordInj : Set.InjOn (boundaryEdgeFace D) ordBnd := by
    intro k1 hk1 k2 hk2 hEq
    have hpair : ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} : Finset (Fin D.m)) =
        {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} := by
      rw [← hordBndInter k1 hk1, ← hordBndInter k2 hk2, hEq]
    have hm1 : D.boundary.owner k1 ∈
        ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    have hm2 : D.boundary.owner (D.boundary.next k1) ∈
        ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact D.owner_injective h1
    · rcases hm2 with h2 | h2
      · exfalso
        have h1' := D.owner_injective h1
        have h2' := D.owner_injective h2
        have hcyc : ownerStep D 2 k2 = k2 := by
          change D.boundary.next (D.boundary.next k2) = k2; rw [← h1', h2']
        have hsh : boundaryShift D k2 2 = boundaryShift D k2 0 := by
          rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift,
            hcyc, boundaryShift_zero]
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k2 (by omega) (by omega)).mp hsh
        omega
      · exact D.boundary.next_injective (D.owner_injective h2)
  have hordCard : ordSOO.card = D.B - 2 := by
    rw [Finset.card_image_of_injOn hordInj]
    have hkPrevIn : kPrev ∈ (Finset.univ : Finset (Fin D.B)).erase kEar :=
      Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hkPrevIn, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  -- Boundary-vertex counts cleanly separate `centralFaces` (0), `ssoFaces` (1), `ordSOO` (2), `fEar` (3)
  have hBndC_central (f : D.Face) (hf : f ∈ centralFaces D) : (f.val ∩ BoundarySites D).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact (mem_interiorSites_iff D v).mp ((Finset.mem_filter.mp hf).2 (Finset.mem_inter.mp hv).1)
      (Finset.mem_inter.mp hv).2
  have hBndC_sso (f : D.Face) (hf : f ∈ ssoFaces P) : (f.val ∩ BoundarySites D).card = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    have heq : (P.outsideFace i).val ∩ BoundarySites D = {P.support i} := by
      rw [P.outside_vertices i]
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have h1 : P.vertex i ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem i)).1
      have h2 : P.vertex (finRotate P.size i) ∉ BoundarySites D :=
        (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem _)).1
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact (h1 hb).elim
        · exact (h2 hb).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), P.support_outer i⟩
    rw [heq, Finset.card_singleton]
  have hBndC_ord (f : D.Face) (hf : f ∈ ordSOO) : (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    rw [hordBndInter k hk, Finset.card_pair (D.boundary.neighbor_labels_ne (by omega) k)]
  have hBndC_fEar : (fEar.val ∩ BoundarySites D).card = 3 := by
    have heq : fEar.val ∩ BoundarySites D = fEar.val :=
      Finset.inter_eq_left.mpr fun x hx => by
        rw [hfEarVal, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    rw [heq]; exact face_val_card_three D fEar
  have hd_cs : Disjoint (centralFaces D) (ssoFaces P) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndC_central f h1; have c2 := hBndC_sso f h2; omega
  have hd_co : Disjoint (centralFaces D) ordSOO :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndC_central f h1; have c2 := hBndC_ord f h2; omega
  have hd_so : Disjoint (ssoFaces P) ordSOO :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have c1 := hBndC_sso f h1; have c2 := hBndC_ord f h2; omega
  have hfEar_not3 : fEar ∉ centralFaces D ∪ ssoFaces P ∪ ordSOO := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨fun h => by have := hBndC_central fEar h; omega,
             fun h => by have := hBndC_sso fEar h; omega⟩,
            fun h => by have := hBndC_ord fEar h; omega⟩
  -- Extract `sCut` and prove `fBack ∉ centralFaces ∪ ssoFaces ∪ ordSOO ∪ {fEar}`
  have hbo := directed_edge_owners D.normalizedCover fBack hfBack_edge
  let sCut := hbo.choose
  have hsCutSpec := hbo.choose_spec
  have hfBackVal : fBack.val = {D.boundary.owner kPrev, D.boundary.owner kNext, sCut} :=
    face_vertices_of_three D.normalizedCover fBack (D.owner_injective.ne h13)
      hsCutSpec.2.2.2.2.2.1 hsCutSpec.2.2.2.2.1
      hsCutSpec.2.1 hsCutSpec.2.2.1 hsCutSpec.1
  have hfBackBnd_ge2 : 2 ≤ (fBack.val ∩ BoundarySites D).card := by
    have hsub : ({D.boundary.owner kPrev, D.boundary.owner kNext} : Finset (Fin D.m)) ⊆
        fBack.val ∩ BoundarySites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hsCutSpec.2.1, D.boundary.owner_boundary _⟩
      · exact Finset.mem_inter.mpr ⟨hsCutSpec.2.2.1, D.boundary.owner_boundary _⟩
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair (D.owner_injective.ne h13)] at hc
  have hfBack_not4 : fBack ∉ centralFaces D ∪ ssoFaces P ∪ ordSOO ∪ {fEar} := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨⟨⟨fun h => by have := hBndC_central fBack h; omega,
              fun h => by have := hBndC_sso fBack h; omega⟩, ?_⟩, hfBack_ne⟩
    intro hOrd
    obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hOrd
    have hsub : ({D.boundary.owner kPrev, D.boundary.owner kNext} : Finset (Fin D.m)) ⊆
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
      rw [← hordBndInter k hk, hkEq]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hsCutSpec.2.1, D.boundary.owner_boundary _⟩
      · exact Finset.mem_inter.mpr ⟨hsCutSpec.2.2.1, D.boundary.owner_boundary _⟩
    have hEqPair := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair (D.owner_injective.ne h13),
              Finset.card_pair (D.boundary.neighbor_labels_ne (by omega) k)])
    have hm1 : D.boundary.owner kPrev ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
      rw [← hEqPair]; simp
    have hm2 : D.boundary.owner kNext ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
      rw [← hEqPair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact h13 ((D.owner_injective h1).trans (D.owner_injective h2).symm)
    · have hkP : k = kPrev := (D.owner_injective h1).symm
      have hneP : k ≠ kPrev := (Finset.mem_erase.mp hk).1
      exact hneP hkP
    · have hkN : k = kNext := (D.owner_injective h2).symm
      have h3 : ownerStep D 3 kPrev = kPrev := by
        change D.boundary.next (D.boundary.next (D.boundary.next kPrev)) = kPrev
        rw [hnext2, ← hkN]; exact (D.owner_injective h1).symm
      have hsh : boundaryShift D kPrev 3 = boundaryShift D kPrev 0 := by
        rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift,
          h3, boundaryShift_zero]
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D kPrev (by omega) (by omega)).mp hsh
      omega
    · exact h13 ((D.owner_injective h1).trans (D.owner_injective h2).symm)
  -- Exact 5-way Euler partition.
  have hUniv : centralFaces D ∪ ssoFaces P ∪ ordSOO ∪ {fEar} ∪ {fBack} = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hfBack_not4),
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hfEar_not3),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_co, hd_so⟩),
        Finset.card_union_of_disjoint hd_cs,
        ssoFaces_card_eq P, hordCard, Finset.card_singleton, Finset.card_singleton]
    have hcf := centralFaces_card_eq D hT hCore P
    have heu := face_count_euler D
    have hdec := site_decomposition D
    have hFcard : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
    omega
  -- Exact directed edges of `fBack`
  have hfBackDir : directedEdges (positiveTriangle fBack) =
      {(D.boundary.owner kPrev, D.boundary.owner kNext),
       (D.boundary.owner kNext, sCut),
       (sCut, D.boundary.owner kPrev)} := by
    let t := positiveTriangle fBack
    have hverts : ({t.a, t.b, t.c} : Finset (Fin D.m)) =
        {D.boundary.owner kPrev, D.boundary.owner kNext, sCut} := by
      have hv := positiveTriangle_vertices fBack; rw [hfBackVal] at hv
      simpa [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
    have hmemS : sCut ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hverts]; simp
    have hed := hfBack_edge
    have hnePS : D.boundary.owner kPrev ≠ sCut := hsCutSpec.2.2.2.2.2.1
    have hneNS : D.boundary.owner kNext ≠ sCut := hsCutSpec.2.2.2.2.1
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hed hmemS ⊢
    rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : t.c = sCut := by
        rcases hmemS with h | h | h
        · exact (hnePS (h1.trans h.symm)).elim
        · exact (hneNS (h2.trans h.symm)).elim
        · exact h.symm
      rw [h1, h2, h3]
    · have h3 : t.a = sCut := by
        rcases hmemS with h | h | h
        · exact h.symm
        · exact (hnePS (h1.trans h.symm)).elim
        · exact (hneNS (h2.trans h.symm)).elim
      rw [h1, h2, h3]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · have h3 : t.b = sCut := by
        rcases hmemS with h | h | h
        · exact (hneNS (h2.trans h.symm)).elim
        · exact h.symm
        · exact (hnePS (h1.trans h.symm)).elim
      rw [h1, h2, h3]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  -- Prove `sCut ∈ ShellSites D` unconditionally from the 5-way partition.
  have hsCutShell : sCut ∈ ShellSites D := by
    rcases site_trichotomy D sCut with hB | hS | hD
    · exfalso
      obtain ⟨j, hjEq⟩ := (mem_BoundarySites_iff D sCut).mp hB
      have hdirNS : (D.boundary.owner kNext, D.boundary.owner j) ∈
          directedEdges (positiveTriangle fBack) := by rw [hfBackDir, hjEq]; simp
      have hnotOuter : (D.boundary.owner kNext, D.boundary.owner j) ∉ outerEdges D.boundary := by
        intro hm
        obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hm
        have h1 := D.owner_injective (congrArg Prod.fst hidx)
        have h2 := D.owner_injective (congrArg Prod.snd hidx)
        subst h1
        have hfEq : fBack = boundaryEdgeFace D kNext :=
          boundaryEdgeFace_unique D kNext hsCutSpec.2.2.1 (by rw [h2, hjEq]; exact hsCutSpec.1)
        have hkNextOOO : kNext ∈ oooBoundaryEdges D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          unfold isOOOBoundaryEdge
          have hap := boundaryEdgeApex_spec D kNext
          have hmem : boundaryEdgeApex D kNext ∈ fBack.val := hfEq ▸ hap.1
          rw [hfBackVal, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h <;> rw [h]
          · exact D.boundary.owner_boundary _
          · exact D.boundary.owner_boundary _
          · exact hB
        rw [hoooEq, hkPrevEq, Finset.mem_insert, Finset.mem_singleton] at hkNextOOO
        rcases hkNextOOO with h | h
        · exact h13 h.symm
        · exact h23 h.symm
      -- Therefore `(owner j, owner kNext)` MUST belong to some face `g`.
      have hexTwin : ∃ g : D.Face, (D.boundary.owner j, D.boundary.owner kNext) ∈
          directedEdges (positiveTriangle g) := by
        by_contra hno
        push Not at hno
        apply hnotOuter
        rw [← DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer
          D.boundary D.normalizedCover D.rho_half]
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨fBack, Finset.mem_univ _, hdirNS⟩,
          fun hm => by obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hm; exact hno g hg⟩
      obtain ⟨g, hgDir⟩ := hexTwin
      have hgo := directed_edge_owners D.normalizedCover g hgDir
      have hg_mem : g ∈ centralFaces D ∪ ssoFaces P ∪ ordSOO ∪ {fEar} ∪ {fBack} := by
        rw [hUniv]; exact Finset.mem_univ _
      have hg_bnd_ge2 : 2 ≤ (g.val ∩ BoundarySites D).card := by
        have hneJK : D.boundary.owner j ≠ D.boundary.owner kNext := hgo.choose_spec.2.2.2.1
        have hsub : ({D.boundary.owner j, D.boundary.owner kNext} : Finset (Fin D.m)) ⊆
            g.val ∩ BoundarySites D := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hgo.choose_spec.2.1, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨hgo.choose_spec.2.2.1, D.boundary.owner_boundary _⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hneJK] at hc
      simp only [Finset.mem_union, Finset.mem_singleton] at hg_mem
      rcases hg_mem with (((hC | hSso) | hOrd) | rfl) | rfl
      · have := hBndC_central g hC; omega
      · have := hBndC_sso g hSso; omega
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hOrd
        rw [boundaryEdgeFace_directedEdges D k] at hgDir
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hgDir
        rcases hgDir with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have hjK : j = k := D.owner_injective h1
          have hkNext_eq : kNext = D.boundary.next k := D.owner_injective h2
          have hkEar : k = kEar := D.boundary.next_injective hkNext_eq.symm
          have hneE : k ≠ kEar := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          exact hneE hkEar
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary kNext) (h2 ▸ hordApexSh k hk)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary j) (h1 ▸ hordApexSh k hk)
      · have hjIn : D.boundary.owner j ∈ fEar.val := hgo.choose_spec.2.1
        rw [hfEarVal, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hjIn
        rcases hjIn with h | h | h
        · exact hsCutSpec.2.2.2.2.2.1 (h.symm.trans hjEq)
        · have hfEq : fBack = fEar := by
            apply Subtype.ext; rw [hfBackVal, hfEarVal, ← hjEq, h]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
          exact hfBack_ne hfEq
        · exact hsCutSpec.2.2.2.2.1 (h.symm.trans hjEq)
      · rw [hfBackDir, hjEq] at hgDir
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hgDir
        rcases hgDir with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hsCutSpec.2.2.2.2.2.1 h1.symm
        · exact hsCutSpec.2.2.2.2.1 h1.symm
        · exact D.owner_injective.ne h13.symm h2
    · exact hS
    · exfalso
      have hadj : VoronoiAdjacent D.center sCut (D.boundary.owner kPrev) :=
        adjacent_of_face D fBack hsCutSpec.2.2.2.2.2.1.symm hsCutSpec.1 hsCutSpec.2.1
      have hI := deep_neighbor_mem_interior D hD hadj
      exact (mem_interiorSites_iff D _).mp hI (D.boundary.owner_boundary kPrev)
  exact {
    kEar := kEar
    isSingle := hkSingle
    ooo_eq := hoooEq
    kPrev := kPrev
    kNext := kNext
    kPrev_eq := rfl
    kNext_eq := rfl
    fEar := fEar
    fEar_eq := rfl
    fBack := fBack
    fBack_ne_fEar := hfBack_ne
    sCut := sCut
    sCut_shell := hsCutShell
    fBack_val := hfBackVal
    fBack_dir := hfBackDir
    ordBnd := ordBnd
    ordBnd_eq := rfl
    ordSOO := ordSOO
    ordSOO_eq := rfl
    ordSOO_inj := hordInj
    face_partition_univ := hUniv
    disj_central_sso := hd_cs
    disj_central_ord := hd_co
    disj_sso_ord := hd_so
    fEar_not_in_three := hfEar_not3
    fBack_not_in_four := hfBack_not4
  }

/-- Canonical classification of `sCut ∈ ShellSites D` into one of the four
`D2CutRegion`s (`portX`, `portY`, `sec0`, `sec1`). -/
def classifyCutRegion {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (pockets0 : Finset (Fin D.m)) (sCut : Fin D.m) :
    D2CutRegion :=
  if sCut = bridge.pX then .portX
  else if sCut = bridge.pY then .portY
  else if sCut ∈ S.internalCore0 ∪ pockets0 then .sec0
  else .sec1

/-- **Direct Raw-`D` Constructor of `PhysicalD2SectorLayout`**:
constructs EVERY field of `PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge)`
directly from raw `D`, `ResidualTarget D`, `RegimeD2 D`, `TwoDeepBridge D`, and the
three minimal elementary graph-regime invariants:
1. `hCore: CoreBlockCover D` (auto-proved unconditionally when `pureShellSites D = ∅`),
2. `hPockets: singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`
   (no `c3+` pure-shell pocket; auto-true when `pureShellSites D = ∅`),
3. `hBnd: D2OuterBoundaryRegime D e1Flag` (auto-proved unconditionally at `D.B = 15`
   and at `D.B = 16` with `singleEarCount D ≤ 1`). -/
def physicalD2SectorLayout_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge) := by
  let S := TwoDeepSectorData.ofBridge D bridge
  let geo0 := extractStepGeo0 S hCore hPockets
  let geo1 := extractStepGeo1 S hCore hPockets
  let pockets0 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo0 r).pocketSites)
  let pockets1 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo1 r).pocketSites)
  have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hcnts := d2OuterBoundaryRegime_counts D hBnd
  let cutReg : Option D2CutRegion :=
    match he1 : e1Flag with
    | false => none
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cutD := extractSingleEarCutData D hT hCore P (he1 ▸ hBnd)
      some (classifyCutRegion S pockets0 cutD.sCut)
  exact {
    pockets0 := pockets0
    pockets1 := pockets1
    pockets_disj := hpart.2.2.1
    pockets_union := hpart.2.2.2.1
    blockKind0 := fun r => (geo0 r).kind
    blockKind1 := fun r => (geo1 r).kind
    ears0_eq := hpart.2.2.2.2.1
    ears1_eq := hpart.2.2.2.2.2.1
    e1Flag := e1Flag
    cutRegion := cutReg
    cut_iff := by
      cases e1Flag <;> simp [cutReg]
    ooo_card := hcnts.1
  }

theorem physicalD2SectorLayout_of_cover_e1Flag (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    (physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd).e1Flag = e1Flag := rfl

/-- **Zero-Extra-Hypothesis `B = 15`, Pure-Ring (`pureShellSites D = ∅`) Layout Constructor**:
discharges `CoreBlockCover D`, `hPockets`, and `D2OuterBoundaryRegime D false`
100% unconditionally directly from raw `D`. -/
def physicalD2SectorLayout_of_pureRing_B15 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D)
    (hB : D.B = 15) (hPureEmpty : pureShellSites D = ∅) :
    PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge) :=
  physicalD2SectorLayout_of_cover D hT hReg bridge
    (coreBlockCover_of_pureShell_empty D hT bridge hPureEmpty)
    (by
      have hp := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pocket_counts_le_shell D).1
      rw [hPureEmpty, Finset.card_empty] at hp ⊢
      omega)
    (d2OuterBoundaryRegime_of_B15 D hT hB)

/-- **`B = 15` Layout Constructor** (auto-discharging `D2OuterBoundaryRegime D false`). -/
def physicalD2SectorLayout_of_B15 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB : D.B = 15) :
    PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge) :=
  physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets
    (d2OuterBoundaryRegime_of_B15 D hT hB)

/-- **`B = 16` (`singleEarCount D ≤ 1`) Layout Constructor** (auto-discharging
`D2OuterBoundaryRegime D (decide (singleEarCount D = 1))`). -/
def physicalD2SectorLayout_of_B16 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB : D.B = 16) (he1 : singleEarCount D ≤ 1) :
    PhysicalD2SectorLayout D bridge (TwoDeepSectorData.ofBridge D bridge) :=
  physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets (e1Flag := decide (singleEarCount D = 1))
    (by
      by_cases h1 : singleEarCount D = 1
      · simp only [h1, decide_true]; exact d2OuterBoundaryRegime_of_B16_e1 D hT hB h1
      · have h0 : singleEarCount D = 0 := by omega
        simp only [h1, decide_false]; exact d2OuterBoundaryRegime_of_B16_e0 D hT hB h0)

/-! ### Orientation-Preserving Canonical Bridge Selection & `enumerateD2Buckets` Membership -/

/-- Either a bucket `b` OR its 180°-rotated `b.mirrorSwap` is ALREADY canonical
(`TwoDeepSectorDP.D2Bucket.isCanonical = true`) — no planar reflection is needed. -/
theorem d2Bucket_isCanonical_or_mirrorSwap (b : D2Bucket) :
    b.isCanonical = true ∨ b.mirrorSwap.isCanonical = true := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  unfold D2Bucket.isCanonical D2Bucket.mirrorSwap
  by_cases ha : a0 < a1
  · left
    have hle : a0 ≤ a1 := Nat.le_of_lt ha
    have hne : (a0 == a1) = false := beq_false_of_ne (Nat.ne_of_lt ha)
    simp [hle, hne]
  · by_cases ha' : a1 < a0
    · right
      have hle : a1 ≤ a0 := Nat.le_of_lt ha'
      have hne : (a1 == a0) = false := beq_false_of_ne (Nat.ne_of_lt ha')
      simp [hle, hne]
    · have hae : a0 = a1 := by omega
      subst hae
      by_cases hg : gX < gY
      · left
        have hle : gX ≤ gY := Nat.le_of_lt hg
        have hne : (gX == gY) = false := beq_false_of_ne (Nat.ne_of_lt hg)
        simp [hle, hne]
      · by_cases hg' : gY < gX
        · right
          have hle : gY ≤ gX := Nat.le_of_lt hg'
          have hne : (gY == gX) = false := beq_false_of_ne (Nat.ne_of_lt hg')
          simp [hle, hne]
        · have hge : gX = gY := by omega
          subst hge
          by_cases hl : L0 ≤ L1
          · left; simp [hl]
          · right; simp [Nat.le_of_not_le hl]

/-- If `b.isCanonical = true`, then `b.canonicalize = b`. -/
theorem d2Bucket_canonicalize_of_isCanonical {b : D2Bucket} (hc : b.isCanonical = true) :
    b.canonicalize = b := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  unfold D2Bucket.isCanonical at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨ha, hg⟩, hl⟩
  have ha' : a0 ≤ a1 := decide_eq_true_eq.mp ha
  unfold D2Bucket.canonicalize
  simp only [ha', ↓reduceIte]
  by_cases hae : a0 = a1
  · subst hae
    have hg' : gX ≤ gY := by
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hg; exact hg
    have hng : ¬ (gY < gX) := by omega
    simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hng, ↓reduceIte]
    by_cases hge : gX = gY
    · subst hge
      have hl' : L0 ≤ L1 := by
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hl; exact hl
      have hnl : ¬ (L1 < L0) := by omega
      simp [hnl]
    · have hne : (gX == gY) = false := beq_false_of_ne hge
      simp [hne]
  · have hne : (a0 == a1) = false := beq_false_of_ne hae
    simp [hne]

/-- Swap `PhysicalD2SectorLayout` cleanly across the orientation-preserving
180° involution `bridge.swapBoth` (`S.swapBoth`), yielding exact `toBucket.mirrorSwap`. -/
def swapBothLayout {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge}
    (L : PhysicalD2SectorLayout D bridge S) :
    PhysicalD2SectorLayout D bridge.swapBoth S.swapBoth where
  pockets0 := L.pockets1
  pockets1 := L.pockets0
  pockets_disj := L.pockets_disj.symm
  pockets_union := by rw [Finset.union_comm]; exact L.pockets_union
  blockKind0 := L.blockKind1
  blockKind1 := L.blockKind0
  ears0_eq := L.ears1_eq
  ears1_eq := L.ears0_eq
  e1Flag := L.e1Flag
  cutRegion := L.cutRegion.map fun
    | .sec0 => .sec1
    | .sec1 => .sec0
    | .portX => .portY
    | .portY => .portX
  cut_iff := by
    rw [L.cut_iff]
    cases L.cutRegion <;> simp
  ooo_card := L.ooo_card

theorem swapBothLayout_toBucket {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge}
    (L : PhysicalD2SectorLayout D bridge S) :
    (swapBothLayout L).toBucket = L.toBucket.mirrorSwap := by
  have hc0 : S.swapBoth.internalCore0 = S.internalCore1 := rfl
  have hc1 : S.swapBoth.internalCore1 = S.internalCore0 := rfl
  have hreg (r : D2CutRegion) :
      ((swapBothLayout L).cutRegion = some r) ↔
        match r with
        | .sec0 => L.cutRegion = some .sec1
        | .sec1 => L.cutRegion = some .sec0
        | .portX => L.cutRegion = some .portY
        | .portY => L.cutRegion = some .portX := by
    cases hr : L.cutRegion with
    | none => cases r <;> simp [swapBothLayout, hr]
    | some v => cases v <;> cases r <;> simp [swapBothLayout, hr]
  have h1 : (if (swapBothLayout L).cutRegion = some .sec0 then 1 else 0) =
      (if L.cutRegion = some .sec1 then 1 else 0) := by
    by_cases h : L.cutRegion = some .sec1 <;> simp [hreg .sec0, h]
  have h2 : (if (swapBothLayout L).cutRegion = some .sec1 then 1 else 0) =
      (if L.cutRegion = some .sec0 then 1 else 0) := by
    by_cases h : L.cutRegion = some .sec0 <;> simp [hreg .sec1, h]
  have h3 : (if (swapBothLayout L).cutRegion = some .portX then 1 else 0) =
      (if L.cutRegion = some .portY then 1 else 0) := by
    by_cases h : L.cutRegion = some .portY <;> simp [hreg .portX, h]
  have h4 : (if (swapBothLayout L).cutRegion = some .portY then 1 else 0) =
      (if L.cutRegion = some .portX then 1 else 0) := by
    by_cases h : L.cutRegion = some .portX <;> simp [hreg .portY, h]
  unfold PhysicalD2SectorLayout.toBucket D2Bucket.mirrorSwap
    PhysicalD2SectorLayout.L0 PhysicalD2SectorLayout.L1
    PhysicalD2SectorLayout.gXEff PhysicalD2SectorLayout.gYEff
  congr 1
  · change (∑ s ∈ S.swapBoth.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) +
      (if (swapBothLayout L).cutRegion = some .sec0 then 1 else 0) = _
    rw [hc0, h1]
  · change (∑ s ∈ S.swapBoth.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) +
      (if (swapBothLayout L).cutRegion = some .sec1 then 1 else 0) = _
    rw [hc1, h2]
  · rw [h3]; rfl
  · rw [h4]; rfl

/-- **Orientation-Preserving Canonical Bridge & Layout Extraction on Raw `D`**:
selects either `(bridge, L)` or `(bridge.swapBoth, swapBothLayout L)` (a 180° orientation-preserving
rotation on the Exact same `D`, with no reflection!) such that the extracted bucket
is ALREADY canonical (`L'.toBucket.isCanonical = true`, hence `L'.toBucket.canonicalize = L'.toBucket`). -/
theorem canonicalOrientedBridge_and_layout (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    ∃ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge')
      (L' : PhysicalD2SectorLayout D bridge' S'),
      (bridge' = bridge ∨ bridge' = bridge.swapBoth) ∧
      L'.e1Flag = e1Flag ∧
      L'.toBucket.isCanonical = true ∧
      L'.toBucket.canonicalize = L'.toBucket := by
  let S := TwoDeepSectorData.ofBridge D bridge
  let L := physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd
  rcases d2Bucket_isCanonical_or_mirrorSwap L.toBucket with h1 | h2
  · exact ⟨bridge, S, L, Or.inl rfl, rfl, h1, d2Bucket_canonicalize_of_isCanonical h1⟩
  · have h2' : (swapBothLayout L).toBucket.isCanonical = true := by
      rw [swapBothLayout_toBucket L]; exact h2
    exact ⟨bridge.swapBoth, S.swapBoth, swapBothLayout L, Or.inr rfl, rfl, h2',
      d2Bucket_canonicalize_of_isCanonical h2'⟩

/-- **Direct Canonical Bucket Membership in `enumerateD2Buckets` from Raw `D`**:
transfers `PhysicalD2SectorLayout.canonicalBucket_mem_enumerateD2Buckets` directly
onto `physicalD2SectorLayout_of_cover` with exact effective fan bounds. -/
theorem canonicalLayout_bucket_mem_enumerateD2Buckets
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2)
    (hPairMem :
      let L := physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd
      (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip)
    (hC4 : allowC4 = false → singlePocketCount D = 0)
    (hC6 : allowC6 = false → doublePocketCount D = 0)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip)) :
    let L := physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd
    ∃ bkts : Array D2Bucket,
      enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
        (if e1Flag then 1 else 0) 1 = some bkts ∧
      L.toBucket.canonicalize ∈ bkts.toList := by
  dsimp only
  let L := physicalD2SectorLayout_of_cover D hT hReg bridge hCore hPockets hBnd
  let S := TwoDeepSectorData.ofBridge D bridge
  have he1L : L.e1Flag = e1Flag := rfl
  have hXDS : bridge.pX ∈ deepShellSites D := by
    rw [S.deepShellSites_eq_union]; simp
  have hYDS : bridge.pY ∈ deepShellSites D := by
    rw [S.deepShellSites_eq_union]; simp
  have hgX : L.gXEff ≤ gMaxCore := by
    have h1 := hgMaxCore bridge.pX hXDS
    have hcut : (if L.cutRegion = some .portX then 1 else 0) ≤ if e1Flag then 1 else 0 := by
      cases he1 : e1Flag with
      | true => simp only [↓reduceIte]; split_ifs <;> omega
      | false =>
        have hnone : L.cutRegion ≠ some .portX := fun h => by
          have := he1L.symm.trans (L.cut_iff.mpr (by rw [h]; rfl))
          rw [he1] at this; cases this
        simp [hnone]
    unfold PhysicalD2SectorLayout.gXEff; omega
  have hgY : L.gYEff ≤ gMaxCore := by
    have h1 := hgMaxCore bridge.pY hYDS
    have hcut : (if L.cutRegion = some .portY then 1 else 0) ≤ if e1Flag then 1 else 0 := by
      cases he1 : e1Flag with
      | true => simp only [↓reduceIte]; split_ifs <;> omega
      | false =>
        have hnone : L.cutRegion ≠ some .portY := fun h => by
          have := he1L.symm.trans (L.cut_iff.mpr (by rw [h]; rfl))
          rw [he1] at this; cases this
        simp [hnone]
    unfold PhysicalD2SectorLayout.gYEff; omega
  have hAllow0 : ∀ r : Fin S.a0, match L.blockKind0 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true := by
    intro r
    let g := extractStepGeo0 S hCore hPockets r
    change match g.kind with | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      cases hc4 : allowC4 with
      | true => rfl
      | false =>
        have h0 := hC4 hc4
        have hpos : 0 < singlePocketCount D := Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩
        omega
    | c6 d =>
      cases hc6 : allowC6 with
      | true => rfl
      | false =>
        have h0 := hC6 hc6
        obtain ⟨w', _, _, _, heDbl, _⟩ := g.c6_spec d hk
        have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, heDbl⟩
        omega
  have hAllow1 : ∀ r : Fin S.a1, match L.blockKind1 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true := by
    intro r
    let g := extractStepGeo1 S hCore hPockets r
    change match g.kind with | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      cases hc4 : allowC4 with
      | true => rfl
      | false =>
        have h0 := hC4 hc4
        have hpos : 0 < singlePocketCount D := Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩
        omega
    | c6 d =>
      cases hc6 : allowC6 with
      | true => rfl
      | false =>
        have h0 := hC6 hc6
        obtain ⟨w', _, _, _, heDbl, _⟩ := g.c6_spec d hk
        have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, heDbl⟩
        omega
  -- Helper: bound `L0` and `L1` by `(a - 1) * gMaxCore + pockets.card * gMaxTip`.
  -- Note: if `cutRegion = some .sec0`, then `sCut ∈ S.internalCore0 ∪ L.pockets0` is the
  -- UNIQUE site receiving `+1` (which is already absorbed into `fanDegree D sCut + 1 ≤ gMax`).
  have hL0Hi : L.L0 ≤ (S.a0 - 1) * gMaxCore + L.pockets0.card * gMaxTip := by
    unfold PhysicalD2SectorLayout.L0
    by_cases hcut0 : L.cutRegion = some .sec0
    · -- `e1Flag = true`, so `cutD.sCut ∈ S.internalCore0 ∪ L.pockets0`.
      have he1T : e1Flag = true := he1L.symm.trans (L.cut_iff.mpr (by rw [hcut0]; rfl))
      have hne_both : (S.internalCore0 ∪ L.pockets0).Nonempty := by
        have hnotEmpty : S.internalCore0.Nonempty := by
          have hc := S.internalCore0_card
          have := S.a0_ge_two
          exact Finset.card_pos.mp (by omega)
        exact hnotEmpty.mono Finset.subset_union_left
      -- Actually `S.internalCore0` is ALWAYS nonempty (`a0 ≥ 2`), pick any `s0 ∈ S.internalCore0`.
      obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (show 0 < S.internalCore0.card by
        rw [S.internalCore0_card]; have := S.a0_ge_two; omega)
      have hsumIC0 : (∑ s ∈ S.internalCore0, fanDegree D s) + 1 ≤ S.internalCore0.card * gMaxCore := by
        have hsplitS := (Finset.add_sum_erase S.internalCore0 (fanDegree D) hs0).symm
        have h1 : fanDegree D s0 + 1 ≤ gMaxCore := by
          have := hgMaxCore s0 (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs0))
          simpa [he1T] using this
        have hrest : (∑ s ∈ S.internalCore0.erase s0, fanDegree D s) ≤
            (S.internalCore0.erase s0).card * gMaxCore := by
          calc
            _ ≤ ∑ _s ∈ S.internalCore0.erase s0, gMaxCore :=
              Finset.sum_le_sum fun s hs => by
                have hsM := Finset.mem_of_mem_erase hs
                have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hsM))
                omega
            _ = (S.internalCore0.erase s0).card * gMaxCore := by simp
        have hcardE : (S.internalCore0.erase s0).card + 1 = S.internalCore0.card :=
          Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨s0, hs0⟩) |> fun h => by
            rw [Finset.card_erase_of_mem hs0]; exact h
        rw [hsplitS]; nlinarith
      have hsumP0 : (∑ s ∈ L.pockets0, fanDegree D s) ≤ L.pockets0.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets0, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets0.card * gMaxTip := by simp
      rw [S.internalCore0_card] at hsumIC0
      simp only [hcut0, ↓reduceIte]
      change (∑ s ∈ S.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) + 1 ≤ _
      omega
    · simp only [hcut0, ↓reduceIte, Nat.add_zero]
      have hsumIC0 : (∑ s ∈ S.internalCore0, fanDegree D s) ≤ (S.a0 - 1) * gMaxCore := by
        rw [← S.internalCore0_card]
        calc
          _ ≤ ∑ _s ∈ S.internalCore0, gMaxCore :=
            Finset.sum_le_sum fun s hs => by
              have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs))
              omega
          _ = S.internalCore0.card * gMaxCore := by simp
      have hsumP0 : (∑ s ∈ L.pockets0, fanDegree D s) ≤ L.pockets0.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets0, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets0.card * gMaxTip := by simp
      change (∑ s ∈ S.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) ≤ _
      omega
  have hL1Hi : L.L1 ≤ (S.a1 - 1) * gMaxCore + L.pockets1.card * gMaxTip := by
    unfold PhysicalD2SectorLayout.L1
    by_cases hcut1 : L.cutRegion = some .sec1
    · have he1T : e1Flag = true := he1L.symm.trans (L.cut_iff.mpr (by rw [hcut1]; rfl))
      obtain ⟨s1, hs1⟩ := Finset.card_pos.mp (show 0 < S.internalCore1.card by
        rw [S.internalCore1_card]; have := S.a1_ge_two; omega)
      have hsumIC1 : (∑ s ∈ S.internalCore1, fanDegree D s) + 1 ≤ S.internalCore1.card * gMaxCore := by
        have hsplitS := (Finset.add_sum_erase S.internalCore1 (fanDegree D) hs1).symm
        have h1 : fanDegree D s1 + 1 ≤ gMaxCore := by
          have := hgMaxCore s1 (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs1)
          simpa [he1T] using this
        have hrest : (∑ s ∈ S.internalCore1.erase s1, fanDegree D s) ≤
            (S.internalCore1.erase s1).card * gMaxCore := by
          calc
            _ ≤ ∑ _s ∈ S.internalCore1.erase s1, gMaxCore :=
              Finset.sum_le_sum fun s hs => by
                have hsM := Finset.mem_of_mem_erase hs
                have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hsM)
                omega
            _ = (S.internalCore1.erase s1).card * gMaxCore := by simp
        have hcardE : (S.internalCore1.erase s1).card + 1 = S.internalCore1.card :=
          Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨s1, hs1⟩) |> fun h => by
            rw [Finset.card_erase_of_mem hs1]; exact h
        rw [hsplitS]; nlinarith
      have hsumP1 : (∑ s ∈ L.pockets1, fanDegree D s) ≤ L.pockets1.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets1, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets1.card * gMaxTip := by simp
      rw [S.internalCore1_card] at hsumIC1
      simp only [hcut1, ↓reduceIte]
      change (∑ s ∈ S.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) + 1 ≤ _
      omega
    · simp only [hcut1, ↓reduceIte, Nat.add_zero]
      have hsumIC1 : (∑ s ∈ S.internalCore1, fanDegree D s) ≤ (S.a1 - 1) * gMaxCore := by
        rw [← S.internalCore1_card]
        calc
          _ ≤ ∑ _s ∈ S.internalCore1, gMaxCore :=
            Finset.sum_le_sum fun s hs => by
              have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs)
              omega
          _ = S.internalCore1.card * gMaxCore := by simp
      have hsumP1 : (∑ s ∈ L.pockets1, fanDegree D s) ≤ L.pockets1.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets1, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets1.card * gMaxTip := by simp
      change (∑ s ∈ S.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) ≤ _
      omega
  simpa only [he1L] using L.canonicalBucket_mem_enumerateD2Buckets hReg hPairsLe hPairMem
    hgX hgY hAllow0 hAllow1 hL0Hi hL1Hi hMinMax

/-! ## Section 4: Physical Sector Trace, Exact Telescoping Partition & Continuous Cuts -/

/-- Exact fiber partition of ordinary outer boundary edges by their shell apex:
- when `e1Flag = false`: `Finset.univ = (ShellSites D).biUnion (shellBoundaryEdges D)`,
- when `e1Flag = true`: `cutD.ordBnd = (ShellSites D).biUnion (shellBoundaryEdges D)`,
with `shellBoundaryEdges D` pairwise disjoint across `ShellSites D`. -/
theorem shellBoundaryEdges_partition {D : RadialStrictVoronoiCover 30 radius}
    {P : Data D.center D.interiorSites} :
    (Set.PairwiseDisjoint (↑(ShellSites D) : Set (Fin D.m)) (shellBoundaryEdges D)) ∧
    (oooBoundaryEdges D = ∅ →
      (ShellSites D).biUnion (shellBoundaryEdges D) = Finset.univ) ∧
    (∀ cutD : SingleEarCutData D P,
      (ShellSites D).biUnion (shellBoundaryEdges D) = cutD.ordBnd) := by
  have hPw : Set.PairwiseDisjoint (↑(ShellSites D) : Set (Fin D.m)) (shellBoundaryEdges D) := by
    intro s1 _ s2 _ hne
    change Disjoint (shellBoundaryEdges D s1) (shellBoundaryEdges D s2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : boundaryEdgeApex D k = s1 := (Finset.mem_filter.mp hk1).2
    have h2 : boundaryEdgeApex D k = s2 := (Finset.mem_filter.mp hk2).2
    exact hne (h1.symm.trans h2)
  refine ⟨hPw, ?_, ?_⟩
  · intro hClean
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, shellBoundaryEdges,
      Finset.mem_filter, true_and]
    refine ⟨boundaryEdgeApex D k, ?_, rfl⟩
    rcases boundaryEdgeApex_mem_boundary_or_shell D k with hB | hS
    · exfalso
      have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      rw [hClean] at hk; exact Finset.notMem_empty _ hk
    · exact hS
  · intro cutD
    ext k
    simp only [Finset.mem_biUnion, shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, hEq⟩
      rw [cutD.ordBnd_eq, Finset.mem_erase, Finset.mem_erase]
      have hkNotOOO : k ∉ oooBoundaryEdges D := by
        intro hm
        have hB : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hm).2
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (hEq ▸ hs)
      rw [cutD.ooo_eq, boundaryPrev_eq_ownerPrev, ← cutD.kPrev_eq,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hkNotOOO
      exact ⟨hkNotOOO.1, hkNotOOO.2, Finset.mem_univ _⟩
    · intro hkOrd
      refine ⟨boundaryEdgeApex D k, ?_, rfl⟩
      rcases boundaryEdgeApex_mem_boundary_or_shell D k with hB | hS
      · exfalso
        have hkOOO : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
        rw [cutD.ooo_eq, boundaryPrev_eq_ownerPrev, ← cutD.kPrev_eq,
          Finset.mem_insert, Finset.mem_singleton] at hkOOO
        rw [cutD.ordBnd_eq, Finset.mem_erase, Finset.mem_erase] at hkOrd
        rcases hkOOO with rfl | rfl
        · exact hkOrd.1 rfl
        · exact hkOrd.2.1 rfl
      · exact hS

/-- Exact `dualFaceWeight` sum over all `SOO` ordinary faces equals the shell-grouped sum
`∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s, dualFaceWeight W (boundaryEdgeFace D k)`. -/
theorem sum_sooFaces_by_shell (D : RadialStrictVoronoiCover 30 radius)
    (W : GlobalDualWeights D) {P : Data D.center D.interiorSites} :
    (oooBoundaryEdges D = ∅ →
      (∑ f ∈ sooFacesClean D, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
      ∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight W (boundaryEdgeFace D k) + dualBoundaryWeight W k)) ∧
    (∀ cutD : SingleEarCutData D P,
      (∑ f ∈ cutD.ordSOO, dualFaceWeight W f) + (∑ k ∈ cutD.ordBnd, dualBoundaryWeight W k) =
      ∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight W (boundaryEdgeFace D k) + dualBoundaryWeight W k)) := by
  have hpart := shellBoundaryEdges_partition (D := D) (P := P)
  constructor
  · intro hClean
    rw [sooFacesClean, Finset.sum_image (fun a _ b _ h => boundaryEdgeFace_injective_of_clean D hClean h),
      ← Finset.sum_add_distrib, ← hpart.2.1 hClean, Finset.sum_biUnion hpart.1]
  · intro cutD
    rw [cutD.ordSOO_eq, Finset.sum_image cutD.ordSOO_inj, ← Finset.sum_add_distrib,
      ← hpart.2.2 cutD, Finset.sum_biUnion hpart.1]

/-- **Exact Global Physical Telescoping Partition Theorem on Raw `D`** (`e1 = 0` and `e1 = 1`):
decomposes the global telescoping LHS of `D2PhysicalBinding.real_decomposition`
exactly (with `=`, zero omitted faces, zero omitted boundary edges, zero double-counting)
into `{fX, fY}` + sector 0 (`DSS + SSS`) + sector 1 (`DSS + SSS`) + `ssoFaces P` +
shell-grouped ordinary `(SOO, BND)` pairs + (for `e1 = 1`, when `W.wL = 0 ∧ W.wR = 0`)
the single excised cut-chord pair `(fBack, cutChord)`. -/
theorem d2_physical_telescoping_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (W : GlobalDualWeights D) :
    let S := TwoDeepSectorData.ofBridge D bridge
    let P := extractCentralPatchData D hT hCore
    let geo0 := extractStepGeo0 S hCore hPockets
    let geo1 := extractStepGeo1 S hCore hPockets
    let coreAndShellSum : ℝ :=
      (dualFaceWeight W bridge.fX + dualFaceWeight W bridge.fY) +
      (∑ r : Fin S.a0, (dualFaceWeight W (S.dss0 r) +
        ∑ f ∈ (geo0 r).sssFaces, dualFaceWeight W f)) +
      (∑ r : Fin S.a1, (dualFaceWeight W (S.dss1 r) +
        ∑ f ∈ (geo1 r).sssFaces, dualFaceWeight W f)) +
      (∑ f ∈ ssoFaces P, dualFaceWeight W f) +
      (∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight W (boundaryEdgeFace D k) + dualBoundaryWeight W k))
    (oooBoundaryEdges D = ∅ →
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
        coreAndShellSum) ∧
    (∀ cutD : SingleEarCutData D P,
      (∀ k : Fin D.B, W.wL k = 0) → (∀ k : Fin D.B, W.wR k = 0) →
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
        coreAndShellSum +
          (dualFaceWeight W cutD.fBack + dualCutBoundaryWeight W cutD.kPrev 0 0)) := by
  intro S P geo0 geo1 coreAndShellSum
  have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  -- First compute `∑ f ∈ centralFaces D, dualFaceWeight W f`
  have hCentralSum : (∑ f ∈ centralFaces D, dualFaceWeight W f) =
      (dualFaceWeight W bridge.fX + dualFaceWeight W bridge.fY) +
      (∑ r : Fin S.a0, (dualFaceWeight W (S.dss0 r) +
        ∑ f ∈ (geo0 r).sssFaces, dualFaceWeight W f)) +
      (∑ r : Fin S.a1, (dualFaceWeight W (S.dss1 r) +
        ∑ f ∈ (geo1 r).sssFaces, dualFaceWeight W f)) := by
    let sss0 : Finset D.Face := Finset.univ.biUnion (fun r => (geo0 r).sssFaces)
    let sss1 : Finset D.Face := Finset.univ.biUnion (fun r => (geo1 r).sssFaces)
    have hdisj_ports_s0 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector0Faces :=
      Finset.disjoint_left.mpr fun f hf h0 => (Finset.mem_sdiff.mp h0).2 hf
    have hdisj_ports_s1 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector1Faces :=
      Finset.disjoint_left.mpr fun f hf h1 => (Finset.mem_sdiff.mp h1).2 hf
    have hdisj_s0_s1 : Disjoint bridge.sector0Faces bridge.sector1Faces := by
      rw [Finset.disjoint_left]; intro f h0 h1
      rw [← S.dss0_image] at h0; rw [← S.dss1_image] at h1
      obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨r1, _, hEq⟩ := Finset.mem_image.mp h1
      have hd1 : bridge.d1 ∈ (S.dss0 r0).val := by rw [← hEq, S.dss1_val r1]; simp
      rw [S.dss0_val r0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with h | h | h
      · exact bridge.d0_ne_d1 h.symm
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
    have hdeep_disj_sss (Ssss : Finset D.Face) (hnd : ∀ f ∈ Ssss, f ∈ nonDeepFaces D) :
        Disjoint (({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces) Ssss := by
      rw [Finset.disjoint_left]
      intro f hfD hfS
      have hdis := (Finset.mem_filter.mp (hnd f hfS)).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hfD
      rcases hfD with ((rfl | rfl) | h0) | h1
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fX_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fY_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2 bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 bridge.d1_mem_deep
    have hnd0 : ∀ f ∈ sss0, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo0 r).sssFaces_nonDeep f hfr
    have hnd1 : ∀ f ∈ sss1, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo1 r).sssFaces_nonDeep f hfr
    rw [hpart.2.2.2.2.2.2.2.2.2,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdeep_disj_sss sss1 hnd1, hpart.2.2.2.2.2.2.2.2.1⟩),
      Finset.sum_union (hdeep_disj_sss sss0 hnd0),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ports_s1, hdisj_s0_s1⟩),
      Finset.sum_union hdisj_ports_s0,
      Finset.sum_pair bridge.fX_ne_fY,
      ← S.dss0_image, Finset.sum_image (fun a _ b _ h => S.dss0_inj h),
      ← S.dss1_image, Finset.sum_image (fun a _ b _ h => S.dss1_inj h),
      Finset.sum_biUnion hpart.2.2.2.2.2.2.1,
      Finset.sum_biUnion hpart.2.2.2.2.2.2.2.1,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hsoo := sum_sooFaces_by_shell D W (P := P)
  constructor
  · intro hClean
    have hfp := clean_face_partition D hT hCore P hClean
    have hFaceAll : (∑ f : D.Face, dualFaceWeight W f) =
        (∑ f ∈ centralFaces D, dualFaceWeight W f) +
        (∑ f ∈ ssoFaces P, dualFaceWeight W f) +
        (∑ f ∈ sooFacesClean D, dualFaceWeight W f) := by
      rw [← hfp.2.2.2,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hfp.2.1, hfp.2.2.1⟩),
        Finset.sum_union hfp.1]
    have hso := hsoo.1 hClean
    dsimp only [coreAndShellSum]
    linarith [hFaceAll, hCentralSum, hso]
  · intro cutD hwL0 hwR0
    -- Both full telescoping sum and excised-ear telescoping sum equal `2π(W.L + ∑_{v ∈ D.interiorSites} W.p v)`.
    have hFullEq : (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
        2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
      have h := global_telescoping_conservation D hT.1 W
      have hpsi0 : (∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
          (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hwL0 k, hwR0 (ownerPrev D k)]; ring
      linarith
    have hExcEq : (∑ f ∈ (Finset.univ : Finset D.Face).erase cutD.fEar, dualFaceWeight W f) +
        (∑ k ∈ cutD.ordBnd, dualBoundaryWeight W k) +
        dualCutBoundaryWeight W cutD.kPrev 0 0 =
        2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
      have h := excised_ear_telescoping_conservation D hT.1 cutD.isSingle.1 W 0 0
      dsimp only at h
      rw [← cutD.kPrev_eq, ← cutD.fEar_eq, ← cutD.ordBnd_eq] at h
      have hpsi0 : (∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase cutD.kEar,
          excisedPsiCoeff W cutD.kEar 0 0 k *
            (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        unfold excisedPsiCoeff
        split_ifs <;> simp [hwL0, hwR0]
      linarith
    have hEraseEq : (Finset.univ : Finset D.Face).erase cutD.fEar =
        centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fBack} := by
      ext f
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hne
        have hm : f ∈ centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fEar} ∪ {cutD.fBack} := by
          rw [cutD.face_partition_univ]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_singleton] at hm
        rcases hm with ((((h1 | h2) | h3) | h4) | h5)
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inr h3)
        · exact (hne h4).elim
        · exact Or.inr h5
      · rintro (((h1 | h2) | h3) | rfl)
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_right _ h3)
        · exact cutD.fBack_ne_fEar
    have hfBackNot3 : cutD.fBack ∉ centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO := fun hm =>
      cutD.fBack_not_in_four (Finset.mem_union_left _ hm)
    have hFaceExc : (∑ f ∈ (Finset.univ : Finset D.Face).erase cutD.fEar, dualFaceWeight W f) =
        (∑ f ∈ centralFaces D, dualFaceWeight W f) +
        (∑ f ∈ ssoFaces P, dualFaceWeight W f) +
        (∑ f ∈ cutD.ordSOO, dualFaceWeight W f) +
        dualFaceWeight W cutD.fBack := by
      rw [hEraseEq,
        Finset.sum_union (Finset.disjoint_singleton_right.mpr hfBackNot3),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨cutD.disj_central_ord, cutD.disj_sso_ord⟩),
        Finset.sum_union cutD.disj_central_sso,
        Finset.sum_singleton]
    have hso := hsoo.2 cutD
    dsimp only [coreAndShellSum]
    linarith [hFullEq, hExcEq, hFaceExc, hCentralSum, hso]

/-- **Unconditional Physical `Eq. (7)-(8)` Bridge-Midpoint Cut Directly from `D` + Arc Bounds**:
automatically discharges `hdLo` and `hdHi` from `boundary_arc_span_bounds` so ANY
certified `D2Eq8Row` enclosing `[2π - (D.B - kSteps) * 2 α_0, kSteps * 2 α_0]` yields
the nonnegative 4-segment Apollonius bridge-midpoint cut on `D`. -/
theorem d2_physical_eq78_cut_nonneg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (bridge : TwoDeepBridge D)
    {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true)
    (kStart : Fin D.B) {kSteps : ℕ} (hkLe : kSteps ≤ D.B) (hSwap : Bool)
    {wa100 wb100 wc100 wd100 : Nat}
    (hwa : 0 < wa100) (hwb : 0 < wb100) (hwc : 0 < wc100) (hwd : 0 < wd100)
    (hsum100 : wa100 + wb100 + wc100 + wd100 = 100)
    {gam : ℝ} (hgam : 0 ≤ gam)
    (hRowLo : (row.dLoRaw : ℝ) / (S : ℝ) ≤
      2 * Real.pi - ((D.B - kSteps : ℕ) : ℝ) * (2 * alphaMax Q0))
    (hRowHi : (kSteps : ℝ) * (2 * alphaMax Q0) ≤ (row.dHiRaw : ℝ) / (S : ℝ)) :
    let kEnd := ownerStep D kSteps kStart
    let kX := if hSwap then kEnd else kStart
    let kY := if hSwap then kStart else kEnd
    let qX := scaledCenter D (D.boundary.owner kX)
    let qY := scaledCenter D (D.boundary.owner kY)
    let pX := scaledCenter D bridge.pX
    let pY := scaledCenter D bridge.pY
    let d0 := scaledCenter D bridge.d0
    let d1 := scaledCenter D bridge.d1
    let sX := scaledNormRadius D (D.boundary.owner kX)
    let sY := scaledNormRadius D (D.boundary.owner kY)
    let δArc := ∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart)
    let wa := (wa100 : ℝ) / 100
    let wb := (wb100 : ℝ) / 100
    let wc := (wc100 : ℝ) / 100
    let wd := (wd100 : ℝ) / 100
    let Ak := (row.aNum : ℝ) / (eqDen : ℝ)
    let B0k := (row.b0Num : ℝ) / (eqDen : ℝ)
    let ck := (row.cNum : ℝ) / (eqDen : ℝ)
    0 ≤ gam * (
      (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
      (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
      (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) -
      4 * M0 ^ 2 * (Ak * δArc + B0k) -
      4 * M0 * ck * ((sX - M0) + (sY - M0))) := by
  have hspan := boundary_arc_span_bounds D hT.1 kStart hkLe
  exact d2_bridge_midpoint_eq78_nonneg D hT.1 bridge hRow kStart kSteps hSwap
    hwa hwb hwc hwd hsum100 hgam (hRowLo.trans hspan.1) (hspan.2.trans hRowHi)

/-- **Unconditional Step Delaunay Opposite-Angle Cut on `D`**:
across EVERY step edge `(core0 r.castSucc, core0 r.succ)` shared by `S.dss0 r`
and `sector0OppFace S r`, the opposite-angle Delaunay cut is `≥ 0` for any `lam ≥ 0`. -/
theorem d2_step0_delaunay_cut_nonneg {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a0) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ lam * (Real.pi - faceVertexAngle (S.dss0 r) bridge.d0 -
      faceVertexAngle (sector0OppFace S r) (sector0OppApex S r)) := by
  obtain ⟨_, _, hneOpp, hvalOpp⟩ := sector0OppFace_spec S r
  have h1dir : (S.core0 r.castSucc, S.core0 r.succ) ∈ directedEdges (positiveTriangle (S.dss0 r)) :=
    S.dss0_edge r
  have h2dir : (S.core0 r.succ, S.core0 r.castSucc) ∈
      directedEdges (positiveTriangle (sector0OppFace S r)) := by
    have hmem : ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) ⊆ (sector0OppFace S r).val := by
      rw [hvalOpp]; simp
    have hneUV : S.core0 r.castSucc ≠ S.core0 r.succ :=
      S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
    have hdirOr := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle (sector0OppFace S r))
      (positiveTriangle_valid D.normalizedCover (sector0OppFace S r))
      (S.core0 r.castSucc) (S.core0 r.succ)).mpr
      ⟨hneUV, by rw [positiveTriangle_vertices, hvalOpp]; simp,
        by rw [positiveTriangle_vertices, hvalOpp]; simp⟩
    exact hdirOr.resolve_left fun hsame =>
      hneOpp (directed_edge_unique D.normalizedCover (sector0OppFace S r) (S.dss0 r) _ hsame h1dir)
  have hf1Val : (S.dss0 r).val = {S.core0 r.castSucc, S.core0 r.succ, bridge.d0} := by
    rw [S.dss0_val r]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hf2Val : (sector0OppFace S r).val = {S.core0 r.succ, S.core0 r.castSucc, sector0OppApex S r} := by
    rw [hvalOpp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  exact delaunay_cut_nonneg D hlam h1dir h2dir hf1Val hf2Val

theorem d2_step1_delaunay_cut_nonneg {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) (r : Fin S.a1) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ lam * (Real.pi - faceVertexAngle (S.dss1 r) bridge.d1 -
      faceVertexAngle (sector1OppFace S r) (sector1OppApex S r)) := by
  have h := d2_step0_delaunay_cut_nonneg S.swapBoth r hlam
  obtain ⟨hfEq, haEq⟩ := swapBoth_oppApex_eq S r
  rw [hfEq, haEq] at h
  exact h

/-! ### Pure-`D` Combinatorial Sector Step Signatures & `D2PhysicalSectorTrace` -/

/-- Pure combinatorial signature of one physical sector step extracted directly
from raw `D` (matching the canonical `d = 2` sector automaton). -/
structure D2StepSignature where
  sector : Bool
  stepIdx : Nat
  isLast : Bool
  kind : D2BlockKind
  gCoreRight : Nat
  gTip1 : Nat
  gTip2 : Nat
  hasCutHere : Bool
  deriving DecidableEq, Repr

/-- Complete physical sector trace extracted directly from raw `D`, `bridge`,
and `S: TwoDeepSectorData D bridge`: packages ALL pure-`D` geometric objects
needed to instantiate `D2PhysicalBinding` (step geometries, central patch,
optional `SingleEarCutData`, layout, effective fan degrees, step signatures,
and exact conservation equations). -/
structure D2PhysicalSectorTrace (D : RadialStrictVoronoiCover 30 radius)
    (bridge : TwoDeepBridge D) (S : TwoDeepSectorData D bridge) (e1Flag : Bool) where
  P : Data D.center D.interiorSites
  geo0 : (r : Fin S.a0) → D2StepGeometry D (S.core0 r.castSucc) (S.core0 r.succ) (S.dss0 r)
  geo1 : (r : Fin S.a1) → D2StepGeometry D (S.core1 r.castSucc) (S.core1 r.succ) (S.dss1 r)
  layout : PhysicalD2SectorLayout D bridge S
  layout_e1 : layout.e1Flag = e1Flag
  cutData : Option (SingleEarCutData D P)
  cutData_iff : e1Flag = true ↔ cutData.isSome = true
  cut_sCut_region : ∀ cd : SingleEarCutData D P, cutData = some cd →
    layout.cutRegion = some (classifyCutRegion S layout.pockets0 cd.sCut)
  effFan : Fin D.m → Nat
  effFan_def : ∀ s, effFan s = fanDegree D s +
    cutData.elim 0 (fun cd => if s = cd.sCut then 1 else 0)
  sec0Sigs : List D2StepSignature
  sec1Sigs : List D2StepSignature
  sec0Sigs_len : sec0Sigs.length = S.a0
  sec1Sigs_len : sec1Sigs.length = S.a1
  sec0Sigs_kind : ∀ (r : Fin S.a0), (sec0Sigs[r.val]'(by rw [sec0Sigs_len]; exact r.isLt)).kind = layout.blockKind0 r
  sec1Sigs_kind : ∀ (r : Fin S.a1), (sec1Sigs[r.val]'(by rw [sec1Sigs_len]; exact r.isLt)).kind = layout.blockKind1 r
  ears0_sum : (sec0Sigs.map fun sig => blockEarDelta sig.kind).sum = layout.pockets0.card
  ears1_sum : (sec1Sigs.map fun sig => blockEarDelta sig.kind).sum = layout.pockets1.card
  ears_total_eq : (sec0Sigs.map fun sig => blockEarDelta sig.kind).sum +
      (sec1Sigs.map fun sig => blockEarDelta sig.kind).sum = (pureShellSites D).card
  outer_sum_eq : layout.L0 + layout.L1 + layout.gXEff + layout.gYEff = D.B - if e1Flag then 1 else 0

/-- Build one step's `D2StepSignature` from its `D2StepGeometry`, effective fan map,
and optional cut-chord site `sCut`. -/
def mkStepSig {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {u v : Fin D.m} {fDss : D.Face}
    (sector : Bool) (stepIdx aLen : Nat) (geo : D2StepGeometry D u v fDss)
    (effFan : Fin D.m → Nat) (optSCut : Option (Fin D.m)) : D2StepSignature :=
  let isLast := decide (stepIdx + 1 = aLen)
  let gCoreR := if isLast then 0 else effFan v
  let gT1 := match geo.kind with | .c2 => 0 | _ => effFan geo.oppApex
  let gT2 := match geo.kind with
    | .c6 _ => (∑ z ∈ geo.pocketSites.erase geo.oppApex, effFan z)
    | _ => 0
  let hasCut := match optSCut with
    | none => false
    | some sc => decide ((isLast = false ∧ sc = v) ∨ sc ∈ geo.pocketSites)
  ⟨sector, stepIdx, isLast, geo.kind, gCoreR, gT1, gT2, hasCut⟩

/-- General `PhysicalD2SectorLayout` constructor for ANY `S: TwoDeepSectorData D bridge`
(including `S.swapBoth`). -/
def physicalD2SectorLayout_of_data (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    PhysicalD2SectorLayout D bridge S := by
  let geo0 := extractStepGeo0 S hCore hPockets
  let geo1 := extractStepGeo1 S hCore hPockets
  let pockets0 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo0 r).pocketSites)
  let pockets1 : Finset (Fin D.m) := Finset.univ.biUnion (fun r => (geo1 r).pocketSites)
  have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hcnts := d2OuterBoundaryRegime_counts D hBnd
  let cutReg : Option D2CutRegion :=
    match he1 : e1Flag with
    | false => none
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cutD := extractSingleEarCutData D hT hCore P (he1 ▸ hBnd)
      some (classifyCutRegion S pockets0 cutD.sCut)
  exact {
    pockets0 := pockets0
    pockets1 := pockets1
    pockets_disj := hpart.2.2.1
    pockets_union := hpart.2.2.2.1
    blockKind0 := fun r => (geo0 r).kind
    blockKind1 := fun r => (geo1 r).kind
    ears0_eq := hpart.2.2.2.2.1
    ears1_eq := hpart.2.2.2.2.2.1
    e1Flag := e1Flag
    cutRegion := cutReg
    cut_iff := by cases e1Flag <;> simp [cutReg]
    ooo_card := hcnts.1
  }

/-- **Unconditional Raw-`D` Constructor of `D2PhysicalSectorTrace`** for ANY
`S: TwoDeepSectorData D bridge` (including both `TwoDeepSectorData.ofBridge D bridge`
and `(TwoDeepSectorData.ofBridge D bridge).swapBoth`). -/
def extractD2PhysicalSectorTrace_of_data (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    D2PhysicalSectorTrace D bridge S e1Flag := by
  let P := extractCentralPatchData D hT hCore
  let geo0 := extractStepGeo0 S hCore hPockets
  let geo1 := extractStepGeo1 S hCore hPockets
  let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  let cutD : Option (SingleEarCutData D P) :=
    match he1 : e1Flag with
    | false => none
    | true => some (extractSingleEarCutData D hT hCore P (he1 ▸ hBnd))
  let optSCut : Option (Fin D.m) := cutD.map SingleEarCutData.sCut
  let effFan : Fin D.m → Nat := fun s => fanDegree D s +
    cutD.elim 0 (fun cd => if s = cd.sCut then 1 else 0)
  let sigs0 : List D2StepSignature :=
    (List.finRange S.a0).map fun r => mkStepSig false r.val S.a0 (geo0 r) effFan optSCut
  let sigs1 : List D2StepSignature :=
    (List.finRange S.a1).map fun r => mkStepSig true r.val S.a1 (geo1 r) effFan optSCut
  have hlen0 : sigs0.length = S.a0 := by simp [sigs0]
  have hlen1 : sigs1.length = S.a1 := by simp [sigs1]
  have hk0 : ∀ r : Fin S.a0, (sigs0[r.val]'(by rw [hlen0]; exact r.isLt)).kind = L.blockKind0 r := by
    intro r
    simp only [sigs0, List.getElem_map, mkStepSig, L, physicalD2SectorLayout_of_data]
    generalize hq : (List.finRange S.a0)[r.val]'(by simp) = q
    have hqr : q = r := by rw [← hq]; simp
    subst hqr; rfl
  have hk1 : ∀ r : Fin S.a1, (sigs1[r.val]'(by rw [hlen1]; exact r.isLt)).kind = L.blockKind1 r := by
    intro r
    simp only [sigs1, List.getElem_map, mkStepSig, L, physicalD2SectorLayout_of_data]
    generalize hq : (List.finRange S.a1)[r.val]'(by simp) = q
    have hqr : q = r := by rw [← hq]; simp
    subst hqr; rfl
  have he0 : (sigs0.map fun sig => blockEarDelta sig.kind).sum = L.pockets0.card := by
    have hmap : sigs0.map (fun sig => blockEarDelta sig.kind) =
        (List.finRange S.a0).map (fun r => blockEarDelta (L.blockKind0 r)) := by
      simp [sigs0, List.map_map, Function.comp_def, mkStepSig, L, physicalD2SectorLayout_of_data, geo0]
    rw [hmap]; exact L.ears0_eq
  have he1s : (sigs1.map fun sig => blockEarDelta sig.kind).sum = L.pockets1.card := by
    have hmap : sigs1.map (fun sig => blockEarDelta sig.kind) =
        (List.finRange S.a1).map (fun r => blockEarDelta (L.blockKind1 r)) := by
      simp [sigs1, List.map_map, Function.comp_def, mkStepSig, L, physicalD2SectorLayout_of_data, geo1]
    rw [hmap]; exact L.ears1_eq
  exact {
    P := P
    geo0 := geo0
    geo1 := geo1
    layout := L
    layout_e1 := rfl
    cutData := cutD
    cutData_iff := by cases e1Flag <;> simp [cutD]
    cut_sCut_region := by
      intro cd hcd
      cases he1 : e1Flag with
      | false => subst he1; simp [cutD] at hcd
      | true =>
        subst he1
        have hEqCd : extractSingleEarCutData D hT hCore P hBnd = cd := by
          simpa [cutD] using hcd
        subst hEqCd
        rfl
    effFan := effFan
    effFan_def := fun _ => rfl
    sec0Sigs := sigs0
    sec1Sigs := sigs1
    sec0Sigs_len := hlen0
    sec1Sigs_len := hlen1
    sec0Sigs_kind := hk0
    sec1Sigs_kind := hk1
    ears0_sum := he0
    ears1_sum := he1s
    ears_total_eq := by
      rw [he0, he1s, ← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union]
    outer_sum_eq := L.outer_sum_eq_B0
  }

/-- Specialization of `extractD2PhysicalSectorTrace_of_data` to `TwoDeepSectorData.ofBridge D bridge`. -/
def extractD2PhysicalSectorTrace (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    D2PhysicalSectorTrace D bridge (TwoDeepSectorData.ofBridge D bridge) e1Flag :=
  extractD2PhysicalSectorTrace_of_data D hT hReg (TwoDeepSectorData.ofBridge D bridge) hCore hPockets hBnd

/-- Swapping `S` to `S.swapBoth` yields the exact 180°-rotated bucket `L.toBucket.mirrorSwap`. -/
theorem physicalD2SectorLayout_of_data_swapBoth_toBucket
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    let Lsw := physicalD2SectorLayout_of_data D hT hReg S.swapBoth hCore hPockets hBnd
    Lsw.pockets0 = L.pockets1 ∧
    Lsw.pockets1 = L.pockets0 ∧
    Lsw.toBucket = L.toBucket.mirrorSwap := by
  intro L Lsw
  -- Key: `S.swapBoth.swapBoth = S` definitionally, so `extractStepGeo0 S.swapBoth = extractStepGeo1 S`
  -- and `extractStepGeo1 S.swapBoth = extractStepGeo0 S`.
  have hP0 : Lsw.pockets0 = L.pockets1 := rfl
  have hP1 : Lsw.pockets1 = L.pockets0 := by
    have hsw : S.swapBoth.swapBoth = S := by cases S; rfl
    change Finset.univ.biUnion (fun r => (extractStepGeo0 S.swapBoth.swapBoth hCore hPockets r).pocketSites) = _
    rw [hsw]; rfl
  have hRegEq : Lsw.cutRegion = (swapBothLayout L).cutRegion := by
    cases he1 : e1Flag with
    | false => subst he1; rfl
    | true =>
      subst he1
      let P := extractCentralPatchData D hT hCore
      let sCut := (extractSingleEarCutData D hT hCore P hBnd).sCut
      have hsCutSh : sCut ∈ ShellSites D := (extractSingleEarCutData D hT hCore P hBnd).sCut_shell
      change some (classifyCutRegion S.swapBoth Lsw.pockets0 sCut) =
        some (match classifyCutRegion S L.pockets0 sCut with
          | .sec0 => .sec1 | .sec1 => .sec0 | .portX => .portY | .portY => .portX)
      congr 1
      unfold classifyCutRegion
      have hneXY := bridge.pX_ne_pY
      by_cases hx : sCut = bridge.pX
      · simp [TwoDeepBridge.swapBoth, hx, hneXY]
      · by_cases hy : sCut = bridge.pY
        · simp [TwoDeepBridge.swapBoth, hy, hneXY.symm]
        · have hnxSw : sCut ≠ bridge.swapBoth.pX := hy
          have hnySw : sCut ≠ bridge.swapBoth.pY := hx
          simp only [hnxSw, hnySw, hx, hy, ↓reduceIte]
          have hdisj : Disjoint (S.internalCore0 ∪ L.pockets0) (S.internalCore1 ∪ L.pockets1) := by
            refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
                ⟨S.internalCore0_disjoint_internalCore1, ?_⟩,
              Finset.disjoint_union_right.mpr ⟨?_, L.pockets_disj⟩⟩
            · rw [Finset.disjoint_left]; intro z hz0 hzP1
              have hzDS : z ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hz0]
              have hzP : z ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hzP1
              exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hzDS hzP
            · rw [Finset.disjoint_left]; intro z hzP0 hz1
              have hzDS : z ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hz1]
              have hzP : z ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hzP0
              exact Finset.disjoint_left.mp S.shellSites_eq_union.2 hzDS hzP
          have hmemEither : sCut ∈ (S.internalCore0 ∪ L.pockets0) ∨
              sCut ∈ (S.internalCore1 ∪ L.pockets1) := by
            have hsh := S.shellSites_eq_union.1
            rw [← L.pockets_union] at hsh
            rw [hsh] at hsCutSh
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsCutSh
            rcases hsCutSh with (((h1 | h2) | h3) | h4) | (h5 | h6)
            · exact (hx h1).elim
            · exact (hy h2).elim
            · exact Or.inl (Finset.mem_union_left _ h3)
            · exact Or.inr (Finset.mem_union_left _ h4)
            · exact Or.inl (Finset.mem_union_right _ h5)
            · exact Or.inr (Finset.mem_union_right _ h6)
          have hSswIC0 : S.swapBoth.internalCore0 = S.internalCore1 := rfl
          have hiff : sCut ∈ S.swapBoth.internalCore0 ∪ Lsw.pockets0 ↔
              sCut ∈ S.internalCore1 ∪ L.pockets1 := by rw [hSswIC0, hP0]
          by_cases hm0 : sCut ∈ S.internalCore0 ∪ L.pockets0
          · have hnotSw : sCut ∉ S.swapBoth.internalCore0 ∪ Lsw.pockets0 := fun h =>
              Finset.disjoint_left.mp hdisj hm0 (hiff.mp h)
            simp [hm0, hnotSw]
          · have hmSw : sCut ∈ S.swapBoth.internalCore0 ∪ Lsw.pockets0 :=
              hiff.mpr (hmemEither.resolve_left hm0)
            simp [hm0, hmSw]
  refine ⟨hP0, hP1, ?_⟩
  rw [← swapBothLayout_toBucket L]
  unfold PhysicalD2SectorLayout.toBucket PhysicalD2SectorLayout.L0 PhysicalD2SectorLayout.L1
    PhysicalD2SectorLayout.gXEff PhysicalD2SectorLayout.gYEff
  congr 1
  · change _ + (∑ s ∈ Lsw.pockets0, fanDegree D s) + _ = _ + (∑ s ∈ L.pockets1, fanDegree D s) + _
    rw [hP0, hRegEq]
  · change _ + (∑ s ∈ Lsw.pockets1, fanDegree D s) + _ = _ + (∑ s ∈ L.pockets0, fanDegree D s) + _
    rw [hP1, hRegEq]
  · rw [hRegEq]
  · rw [hRegEq]

/-! ## Section 5: Minimal Automaton & K2 Oracle Hooks, `d2PhysicalBinding_of_generated_cert`,
and Generated-Bundle Exclusion Theorems -/

/-- **Minimal Combinatorial Automaton Completeness Hook (`D2GeneratedTransitionsContain`)**:
asserts ONLY that a generated bucket DP record `bktDP` inside `cert: D2BundleCert`
contains the legal combinatorial transitions matching `trace`'s extracted physical
step sequence (`sec0Sigs`, `sec1Sigs`), endpoint fans, compatible join `jn`, and
(when `cert.e1Flag = true`) a cut placement matching `trace.layout.cutRegion`.
Zero geometric proofs are requested here — those are already proved in Sections 1–4. -/
structure D2GeneratedTransitionsContain {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    (cert : D2BundleCert) (bktDP : D2BucketDP)
    (trace : D2PhysicalSectorTrace D bridge S e1Flag) where
  e1_match : cert.e1Flag = e1Flag
  eTot_match : (pureShellSites D).card = bktDP.eTot
  jn : D2JoinSpec
  jn_mem : jn ∈ bktDP.joins.toList
  sec0Path : List D2SectorTrans
  sec1Path : List D2SectorTrans
  sec0_sub : IsSubseq sec0Path bktDP.sec0Trans.toList
  sec1_sub : IsSubseq sec1Path bktDP.sec1Trans.toList
  sec0_len : sec0Path.length = S.a0
  sec1_len : sec1Path.length = S.a1
  sec0_kinds : ∀ r : Fin S.a0,
    (sec0Path[r.val]'(by rw [sec0_len]; exact r.isLt)).blockKind = trace.layout.blockKind0 r
  sec1_kinds : ∀ r : Fin S.a1,
    (sec1Path[r.val]'(by rw [sec1_len]; exact r.isLt)).blockKind = trace.layout.blockKind1 r
  sec0_walk :
    sec0Path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
      some jn.end0
  sec1_walk :
    sec1Path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
      some jn.end1
  h3_active :
    3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true
  cutLoc : Option D2CutPlacement
  cut_valid :
    match cert.e1Flag, cutLoc with
    | false, none => True
    | true, some (.sec0 idx c) =>
        ∃ hidx : idx < sec0Path.length,
          c ∈ sec0Path[idx].cutOpts.toList ∧
          c.ordFaceIdx ∈ sec0Path[idx].faceIdxs.toList ∧
          c.ordBndIdx ∈ sec0Path[idx].bndIdxs.toList
    | true, some (.sec1 idx c) =>
        ∃ hidx : idx < sec1Path.length,
          c ∈ sec1Path[idx].cutOpts.toList ∧
          c.ordFaceIdx ∈ sec1Path[idx].faceIdxs.toList ∧
          c.ordBndIdx ∈ sec1Path[idx].bndIdxs.toList
    | true, some (.portX c) =>
        let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
        c ∈ fanX.cutOpts.toList ∧ c.ordFaceIdx ∈ fanX.faceIdxs.toList ∧ c.ordBndIdx ∈ fanX.bndIdxs.toList
    | true, some (.portY c) =>
        let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
        c ∈ fanY.cutOpts.toList ∧ c.ordFaceIdx ∈ fanY.faceIdxs.toList ∧ c.ordBndIdx ∈ fanY.bndIdxs.toList
    | _, _ => False

/-- **Minimal K2 Oracle & Dual-Weight Soundness Hook (`D2OracleMatchesPhysical`)**:
asserts ONLY that:
1. `W: GlobalDualWeights D` is a balanced dual weight assignment (`hpsi`),
2. `oracleCert: D2PhysicalOracleCert D cert` backs `cert.faceBounds`, `cert.bndOrdBounds`,
   and `cert.bndCutBounds` via `FaceAndRadialOracle` / `BoundaryOracle`, and
3. the partitioned physical atom sum (plus nonnegative Delaunay & Eq. (7)-(8)
   slacks `delaunaySlack ≥ 0`, `eq78Slack ≥ 0`) is bounded above by the exact
   real evaluation of `auto`'s base + sector-0 + sector-1 + port-`X`/`Y` records. -/
structure D2OracleMatchesPhysical (D : RadialStrictVoronoiCover 30 radius)
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    (cert : D2BundleCert) (bktDP : D2BucketDP)
    (trace : D2PhysicalSectorTrace D bridge S e1Flag)
    (auto : D2GeneratedTransitionsContain cert bktDP trace) where
  W : GlobalDualWeights D
  hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0
  oracleCert : D2PhysicalOracleCert D cert
  delaunaySlack : ℝ
  eq78Slack : ℝ
  delaunaySlack_nonneg : 0 ≤ delaunaySlack
  eq78Slack_nonneg : 0 ≤ eq78Slack
  partition_atom_le :
    let sec0Steps := attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)
    let sec1Steps := attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)
    let fanXCut := D2CutPlacement.optPortX auto.cutLoc
    let fanYCut := D2CutPlacement.optPortY auto.cutLoc
    let fanX := bktDP.fansX.getD auto.jn.fanXIdx ⟨#[], #[], #[], #[]⟩
    let fanY := bktDP.fansY.getD auto.jn.fanYIdx ⟨#[], #[], #[], #[]⟩
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
      delaunaySlack + eq78Slack ≤
    (bktDP.baseFaceIdxs.toList.map oracleCert.faceVal).sum +
      (if bktDP.basePiAngleNum == 0 then 0
       else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
      (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
      (sec0Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
      (sec1Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
      evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanX fanXCut +
      evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanY fanYCut

/-- **Zero-Psi Excised-Complex Constructor for `D2OracleMatchesPhysical`** (handles
BOTH `e1 = 0` AND `e1 = 1` uniformly!):
takes the exact partitioned physical atom sum from `d2_physical_telescoping_partition`
(with `W.wL = 0, W.wR = 0`, and for `e1 = 1` the excised complex with `fBack` and
`dualCutBoundaryWeight W kPrev 0 0` instead of `fEar` and its two outer edges) and
automatically constructs `D2OracleMatchesPhysical`. -/
def d2OracleMatchesPhysical_of_partitioned_atoms
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (auto : D2GeneratedTransitionsContain cert bktDP
      (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd))
    (W : GlobalDualWeights D)
    (hwL0 : ∀ k : Fin D.B, W.wL k = 0) (hwR0 : ∀ k : Fin D.B, W.wR k = 0)
    (oracleCert : D2PhysicalOracleCert D cert)
    (delaunaySlack eq78Slack : ℝ)
    (hDel : 0 ≤ delaunaySlack) (hEq78 : 0 ≤ eq78Slack)
    (hAtomLe :
      let S0 := TwoDeepSectorData.ofBridge D bridge
      let trace := extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd
      let sec0Steps := attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)
      let sec1Steps := attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)
      let fanXCut := D2CutPlacement.optPortX auto.cutLoc
      let fanYCut := D2CutPlacement.optPortY auto.cutLoc
      let fanX := bktDP.fansX.getD auto.jn.fanXIdx ⟨#[], #[], #[], #[]⟩
      let fanY := bktDP.fansY.getD auto.jn.fanYIdx ⟨#[], #[], #[], #[]⟩
      let coreAndShellSum : ℝ :=
        (dualFaceWeight W bridge.fX + dualFaceWeight W bridge.fY) +
        (∑ r : Fin S0.a0, (dualFaceWeight W (S0.dss0 r) +
          ∑ f ∈ (trace.geo0 r).sssFaces, dualFaceWeight W f)) +
        (∑ r : Fin S0.a1, (dualFaceWeight W (S0.dss1 r) +
          ∑ f ∈ (trace.geo1 r).sssFaces, dualFaceWeight W f)) +
        (∑ f ∈ ssoFaces trace.P, dualFaceWeight W f) +
        (∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
          (dualFaceWeight W (boundaryEdgeFace D k) + dualBoundaryWeight W k))
      let cutTerm : ℝ :=
        trace.cutData.elim 0
          (fun cd => dualFaceWeight W cd.fBack + dualCutBoundaryWeight W cd.kPrev 0 0)
      coreAndShellSum + cutTerm -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
        delaunaySlack + eq78Slack ≤
      (bktDP.baseFaceIdxs.toList.map oracleCert.faceVal).sum +
        (if bktDP.basePiAngleNum == 0 then 0
         else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
        (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
        (sec0Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
        (sec1Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
        evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanX fanXCut +
        evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanY fanYCut) :
    D2OracleMatchesPhysical D cert bktDP
      (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd) auto where
  W := W
  hpsi := fun k => by rw [hwL0 k, hwR0 (ownerPrev D k)]; norm_num
  oracleCert := oracleCert
  delaunaySlack := delaunaySlack
  eq78Slack := eq78Slack
  delaunaySlack_nonneg := hDel
  eq78Slack_nonneg := hEq78
  partition_atom_le := by
    have htel := d2_physical_telescoping_partition D hT hReg bridge hCore hPockets W
    cases e1Flag with
    | false =>
      have hClean : oooBoundaryEdges D = ∅ := hBnd
      have hEq := htel.1 hClean
      dsimp only at hEq hAtomLe ⊢
      have hCut0 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).cutData.elim (0 : ℝ)
          (fun cd => dualFaceWeight W cd.fBack + dualCutBoundaryWeight W cd.kPrev 0 0) = 0 := rfl
      have hP : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).P =
          extractCentralPatchData D hT hCore := rfl
      have hg0 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).geo0 =
          extractStepGeo0 (TwoDeepSectorData.ofBridge D bridge) hCore hPockets := rfl
      have hg1 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).geo1 =
          extractStepGeo1 (TwoDeepSectorData.ofBridge D bridge) hCore hPockets := rfl
      rw [hCut0, hP, hg0, hg1] at hAtomLe
      linarith
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cd := extractSingleEarCutData D hT hCore P hBnd
      have hEq := htel.2 cd hwL0 hwR0
      dsimp only at hEq hAtomLe ⊢
      have hCut1 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).cutData.elim (0 : ℝ)
          (fun cd' => dualFaceWeight W cd'.fBack + dualCutBoundaryWeight W cd'.kPrev 0 0) =
          dualFaceWeight W cd.fBack + dualCutBoundaryWeight W cd.kPrev 0 0 := rfl
      have hP : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).P = P := rfl
      have hg0 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).geo0 =
          extractStepGeo0 (TwoDeepSectorData.ofBridge D bridge) hCore hPockets := rfl
      have hg1 : (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).geo1 =
          extractStepGeo1 (TwoDeepSectorData.ofBridge D bridge) hCore hPockets := rfl
      rw [hCut1, hP, hg0, hg1] at hAtomLe
      linarith

/-- **Direct Constructor of `D2PhysicalBinding` from Generated Automaton & K2 Oracle Hooks**:
automatically discharges `ears_total` from `trace.layout.ears0_eq`, `trace.layout.ears1_eq`,
and `auto.sec0_kinds`/`auto.sec1_kinds`, and `real_decomposition` via
`real_decomposition_of_cut_slacks`. -/
def d2PhysicalBinding_of_generated_cert {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (trace : D2PhysicalSectorTrace D bridge S e1Flag)
    (auto : D2GeneratedTransitionsContain cert bktDP trace)
    (hOracle : D2OracleMatchesPhysical D cert bktDP trace auto) :
    D2PhysicalBinding D cert bktDP bridge where
  W := hOracle.W
  hpsi := hOracle.hpsi
  oracleCert := hOracle.oracleCert
  jn := auto.jn
  jn_mem := auto.jn_mem
  sec0Path := auto.sec0Path
  sec1Path := auto.sec1Path
  sec0_sub := auto.sec0_sub
  sec1_sub := auto.sec1_sub
  sec0_walk := auto.sec0_walk
  sec1_walk := auto.sec1_walk
  ears_total := by
    have h0 : (auto.sec0Path.map fun tr => blockEarDelta tr.blockKind).sum =
        trace.layout.pockets0.card := by
      have heq : auto.sec0Path.map (fun tr => blockEarDelta tr.blockKind) =
          (List.finRange S.a0).map (fun r => blockEarDelta (trace.layout.blockKind0 r)) := by
        apply List.ext_getElem
        · simp [auto.sec0_len]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          exact congrArg blockEarDelta (auto.sec0_kinds ⟨i, by simp [auto.sec0_len] at h1; exact h1⟩)
      rw [heq]; exact trace.layout.ears0_eq
    have h1 : (auto.sec1Path.map fun tr => blockEarDelta tr.blockKind).sum =
        trace.layout.pockets1.card := by
      have heq : auto.sec1Path.map (fun tr => blockEarDelta tr.blockKind) =
          (List.finRange S.a1).map (fun r => blockEarDelta (trace.layout.blockKind1 r)) := by
        apply List.ext_getElem
        · simp [auto.sec1_len]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          exact congrArg blockEarDelta (auto.sec1_kinds ⟨i, by simp [auto.sec1_len] at h1; exact h1⟩)
      rw [heq]; exact trace.layout.ears1_eq
    rw [h0, h1, ← Finset.card_union_of_disjoint trace.layout.pockets_disj,
      trace.layout.pockets_union, auto.eTot_match]
  h3_active := auto.h3_active
  cutLoc := auto.cutLoc
  cut_valid := auto.cut_valid
  real_decomposition :=
    real_decomposition_of_cut_slacks hOracle.delaunaySlack_nonneg hOracle.eq78Slack_nonneg
      hOracle.partition_atom_le

/-- Helper: prove `L.toBucket.canonicalize ∈ bkts.toList` for any `S: TwoDeepSectorData D bridge`
and `L = physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd`. -/
theorem dataLayout_bucket_mem_enumerateD2Buckets
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2)
    (hPairMem :
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip)
    (hC4 : allowC4 = false → singlePocketCount D = 0)
    (hC6 : allowC6 = false → doublePocketCount D = 0)
    (hMinMax :
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip)) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    ∃ bkts : Array D2Bucket,
      enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
        (if e1Flag then 1 else 0) 1 = some bkts ∧
      L.toBucket.canonicalize ∈ bkts.toList := by
  dsimp only
  let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  have he1L : L.e1Flag = e1Flag := rfl
  have hXDS : bridge.pX ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp
  have hYDS : bridge.pY ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp
  have hgX : L.gXEff ≤ gMaxCore := by
    have h1 := hgMaxCore bridge.pX hXDS
    have hcut : (if L.cutRegion = some .portX then 1 else 0) ≤ if e1Flag then 1 else 0 := by
      cases he1 : e1Flag with
      | true => simp only [↓reduceIte]; split_ifs <;> omega
      | false =>
        have hnone : L.cutRegion ≠ some .portX := fun h => by
          have := he1L.symm.trans (L.cut_iff.mpr (by rw [h]; rfl))
          rw [he1] at this; cases this
        simp [hnone]
    unfold PhysicalD2SectorLayout.gXEff; omega
  have hgY : L.gYEff ≤ gMaxCore := by
    have h1 := hgMaxCore bridge.pY hYDS
    have hcut : (if L.cutRegion = some .portY then 1 else 0) ≤ if e1Flag then 1 else 0 := by
      cases he1 : e1Flag with
      | true => simp only [↓reduceIte]; split_ifs <;> omega
      | false =>
        have hnone : L.cutRegion ≠ some .portY := fun h => by
          have := he1L.symm.trans (L.cut_iff.mpr (by rw [h]; rfl))
          rw [he1] at this; cases this
        simp [hnone]
    unfold PhysicalD2SectorLayout.gYEff; omega
  have hAllow0 : ∀ r : Fin S.a0, match L.blockKind0 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true := by
    intro r
    let g := extractStepGeo0 S hCore hPockets r
    change match g.kind with | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      cases hc4 : allowC4 with
      | true => rfl
      | false =>
        have h0 := hC4 hc4
        have hpos : 0 < singlePocketCount D := Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩
        omega
    | c6 d =>
      cases hc6 : allowC6 with
      | true => rfl
      | false =>
        have h0 := hC6 hc6
        obtain ⟨w', _, _, _, heDbl, _⟩ := g.c6_spec d hk
        have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, heDbl⟩
        omega
  have hAllow1 : ∀ r : Fin S.a1, match L.blockKind1 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true := by
    intro r
    let g := extractStepGeo1 S hCore hPockets r
    change match g.kind with | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      cases hc4 : allowC4 with
      | true => rfl
      | false =>
        have h0 := hC4 hc4
        have hpos : 0 < singlePocketCount D := Finset.card_pos.mpr ⟨g.oppApex, (g.c4_spec hk).1⟩
        omega
    | c6 d =>
      cases hc6 : allowC6 with
      | true => rfl
      | false =>
        have h0 := hC6 hc6
        obtain ⟨w', _, _, _, heDbl, _⟩ := g.c6_spec d hk
        have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{g.oppApex, w'}, heDbl⟩
        omega
  have hL0Hi : L.L0 ≤ (S.a0 - 1) * gMaxCore + L.pockets0.card * gMaxTip := by
    unfold PhysicalD2SectorLayout.L0
    by_cases hcut0 : L.cutRegion = some .sec0
    · have he1T : e1Flag = true := he1L.symm.trans (L.cut_iff.mpr (by rw [hcut0]; rfl))
      obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (show 0 < S.internalCore0.card by
        rw [S.internalCore0_card]; have := S.a0_ge_two; omega)
      have hsumIC0 : (∑ s ∈ S.internalCore0, fanDegree D s) + 1 ≤ S.internalCore0.card * gMaxCore := by
        have hsplitS := (Finset.add_sum_erase S.internalCore0 (fanDegree D) hs0).symm
        have h1 : fanDegree D s0 + 1 ≤ gMaxCore := by
          have := hgMaxCore s0 (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs0))
          simpa [he1T] using this
        have hrest : (∑ s ∈ S.internalCore0.erase s0, fanDegree D s) ≤
            (S.internalCore0.erase s0).card * gMaxCore := by
          calc
            _ ≤ ∑ _s ∈ S.internalCore0.erase s0, gMaxCore :=
              Finset.sum_le_sum fun s hs => by
                have hsM := Finset.mem_of_mem_erase hs
                have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hsM))
                omega
            _ = (S.internalCore0.erase s0).card * gMaxCore := by simp
        have hcardE : (S.internalCore0.erase s0).card + 1 = S.internalCore0.card :=
          Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨s0, hs0⟩) |> fun h => by
            rw [Finset.card_erase_of_mem hs0]; exact h
        rw [hsplitS]; nlinarith
      have hsumP0 : (∑ s ∈ L.pockets0, fanDegree D s) ≤ L.pockets0.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets0, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets0.card * gMaxTip := by simp
      rw [S.internalCore0_card] at hsumIC0
      simp only [hcut0, ↓reduceIte]; omega
    · simp only [hcut0, ↓reduceIte, Nat.add_zero]
      have hsumIC0 : (∑ s ∈ S.internalCore0, fanDegree D s) ≤ (S.a0 - 1) * gMaxCore := by
        rw [← S.internalCore0_card]
        calc
          _ ≤ ∑ _s ∈ S.internalCore0, gMaxCore :=
            Finset.sum_le_sum fun s hs => by
              have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs))
              omega
          _ = S.internalCore0.card * gMaxCore := by simp
      have hsumP0 : (∑ s ∈ L.pockets0, fanDegree D s) ≤ L.pockets0.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets0, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets0.card * gMaxTip := by simp
      omega
  have hL1Hi : L.L1 ≤ (S.a1 - 1) * gMaxCore + L.pockets1.card * gMaxTip := by
    unfold PhysicalD2SectorLayout.L1
    by_cases hcut1 : L.cutRegion = some .sec1
    · have he1T : e1Flag = true := he1L.symm.trans (L.cut_iff.mpr (by rw [hcut1]; rfl))
      obtain ⟨s1, hs1⟩ := Finset.card_pos.mp (show 0 < S.internalCore1.card by
        rw [S.internalCore1_card]; have := S.a1_ge_two; omega)
      have hsumIC1 : (∑ s ∈ S.internalCore1, fanDegree D s) + 1 ≤ S.internalCore1.card * gMaxCore := by
        have hsplitS := (Finset.add_sum_erase S.internalCore1 (fanDegree D) hs1).symm
        have h1 : fanDegree D s1 + 1 ≤ gMaxCore := by
          have := hgMaxCore s1 (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs1)
          simpa [he1T] using this
        have hrest : (∑ s ∈ S.internalCore1.erase s1, fanDegree D s) ≤
            (S.internalCore1.erase s1).card * gMaxCore := by
          calc
            _ ≤ ∑ _s ∈ S.internalCore1.erase s1, gMaxCore :=
              Finset.sum_le_sum fun s hs => by
                have hsM := Finset.mem_of_mem_erase hs
                have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hsM)
                omega
            _ = (S.internalCore1.erase s1).card * gMaxCore := by simp
        have hcardE : (S.internalCore1.erase s1).card + 1 = S.internalCore1.card :=
          Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨s1, hs1⟩) |> fun h => by
            rw [Finset.card_erase_of_mem hs1]; exact h
        rw [hsplitS]; nlinarith
      have hsumP1 : (∑ s ∈ L.pockets1, fanDegree D s) ≤ L.pockets1.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets1, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets1.card * gMaxTip := by simp
      rw [S.internalCore1_card] at hsumIC1
      simp only [hcut1, ↓reduceIte]; omega
    · simp only [hcut1, ↓reduceIte, Nat.add_zero]
      have hsumIC1 : (∑ s ∈ S.internalCore1, fanDegree D s) ≤ (S.a1 - 1) * gMaxCore := by
        rw [← S.internalCore1_card]
        calc
          _ ≤ ∑ _s ∈ S.internalCore1, gMaxCore :=
            Finset.sum_le_sum fun s hs => by
              have := hgMaxCore s (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs)
              omega
          _ = S.internalCore1.card * gMaxCore := by simp
      have hsumP1 : (∑ s ∈ L.pockets1, fanDegree D s) ≤ L.pockets1.card * gMaxTip := by
        calc
          _ ≤ ∑ _s ∈ L.pockets1, gMaxTip :=
            Finset.sum_le_sum fun s hs => by
              have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hs
              have := hgMaxTip s hsP; omega
          _ = L.pockets1.card * gMaxTip := by simp
      omega
  simpa only [he1L] using L.canonicalBucket_mem_enumerateD2Buckets hReg hPairsLe hPairMem
    hgX hgY hAllow0 hAllow1 hL0Hi hL1Hi hMinMax

/-- **Master Generated-Bundle Adjacent `d = 2` Exclusion Theorem**:
given ANY raw adjacent two-deep cover `D: RadialStrictVoronoiCover 30 radius`
(`hT: ResidualTarget D`, `hReg: RegimeD2 D`, `bridge: TwoDeepBridge D`,
`hCore: CoreBlockCover D`, `hPockets`, `hBnd: D2OuterBoundaryRegime D e1Flag`)
and a verified bundle partition covering `enumerateD2Buckets`, automatically
orients `(bridge', S') ∈ {(bridge, S), (bridge.swapBoth, S.swapBoth)}` canonically
(orientation-preserving, zero reflection!), proves `trace'.layout.toBucket ∈ bkts.toList`,
and excludes `D` (`False`) from ONLY the automaton-containment and K2-oracle hooks. -/
theorem d2_adjacent_excluded_of_generated_bundles
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket} {bundles : List D2BundleCert}
    (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
      (if e1Flag then 1 else 0) 1 = some bkts)
    (hPart : checkD2BundlePartition bkts.toList bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip)
    (hC4 : allowC4 = false → singlePocketCount D = 0)
    (hC6 : allowC6 = false → doublePocketCount D = 0)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip))
    (hGenOracle : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
        bktDP.bucket = trace'.layout.toBucket →
        ∃ (auto : D2GeneratedTransitionsContain cert bktDP trace'),
          Nonempty (D2OracleMatchesPhysical D cert bktDP trace' auto)) : False := by
  have hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2 :=
    (enumerateD2Buckets_sound hEnum).2.2.2.2.1
  let S0 := TwoDeepSectorData.ofBridge D bridge
  let L0 := physicalD2SectorLayout_of_data D hT hReg S0 hCore hPockets hBnd
  rcases d2Bucket_isCanonical_or_mirrorSwap L0.toBucket with hCan0 | hCanSw
  · have hCanEq : L0.toBucket.canonicalize = L0.toBucket := d2Bucket_canonicalize_of_isCanonical hCan0
    have hPair0 : (L0.toBucket.canonicalize.a0, L0.toBucket.canonicalize.a1) ∈ aPairs.toList := by
      rw [hCanEq]
      have haLe : S0.a0 ≤ S0.a1 := by
        unfold D2Bucket.isCanonical at hCan0
        rw [Bool.and_eq_true, Bool.and_eq_true] at hCan0
        exact decide_eq_true_eq.mp hCan0.1.1
      change (min S0.a0 S0.a1, max S0.a0 S0.a1) ∈ aPairs.toList at hPairMem
      rw [min_eq_left haLe, max_eq_right haLe] at hPairMem
      exact hPairMem
    obtain ⟨bkts', hEnum', hbMem⟩ := dataLayout_bucket_mem_enumerateD2Buckets
      D hT hReg S0 hCore hPockets hBnd hPairsLe hPair0 hgMaxCore hgMaxTip hC4 hC6 hMinMax
    have hEqBkts : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
    subst hEqBkts
    rw [hCanEq] at hbMem
    let trace0 := extractD2PhysicalSectorTrace_of_data D hT hReg S0 hCore hPockets hBnd
    have hCan0' : trace0.layout.toBucket.isCanonical = true := hCan0
    exact d2_bucket_partition_excluded hPart hAllBundles hbMem
      (fun cert hcert bktDP hbkt heq =>
        let hGO := hGenOracle bridge S0 hCan0' cert hcert bktDP hbkt heq
        let auto := hGO.choose
        let hOracle := Classical.choice hGO.choose_spec
        d2BucketRealization_of_cover hT (List.all_eq_true.mp hAllBundles cert hcert) hbkt
          (d2PhysicalBinding_of_generated_cert trace0 auto hOracle))
  · let S1 := S0.swapBoth
    let L1 := physicalD2SectorLayout_of_data D hT hReg S1 hCore hPockets hBnd
    obtain ⟨hP0, hP1, hBktSw⟩ := physicalD2SectorLayout_of_data_swapBoth_toBucket
      D hT hReg S0 hCore hPockets hBnd
    have hCan1 : L1.toBucket.isCanonical = true := by rw [hBktSw]; exact hCanSw
    have hCanEq : L1.toBucket.canonicalize = L1.toBucket := d2Bucket_canonicalize_of_isCanonical hCan1
    have hPair1 : (L1.toBucket.canonicalize.a0, L1.toBucket.canonicalize.a1) ∈ aPairs.toList := by
      rw [hCanEq]
      have haLe : S0.a1 ≤ S0.a0 := by
        unfold D2Bucket.isCanonical at hCan1
        rw [Bool.and_eq_true, Bool.and_eq_true] at hCan1
        exact decide_eq_true_eq.mp hCan1.1.1
      change (min S0.a0 S0.a1, max S0.a0 S0.a1) ∈ aPairs.toList at hPairMem
      rw [min_eq_right haLe, max_eq_left haLe] at hPairMem
      exact hPairMem
    have hL0Eq : L1.L0 = L0.L1 := congrArg D2Bucket.L0 hBktSw
    have hL1Eq : L1.L1 = L0.L0 := congrArg D2Bucket.L1 hBktSw
    have hgXEq : L1.gXEff = L0.gYEff := congrArg D2Bucket.gX hBktSw
    have hgYEq : L1.gYEff = L0.gXEff := congrArg D2Bucket.gY hBktSw
    have hMM1 :
        gMinMax = 0 ∨ gMinMax ≤ L1.gXEff ∨ gMinMax ≤ L1.gYEff ∨
        (2 ≤ S1.a0 ∧ gMinMax ≤ L1.L0 ∧ gMinMax ≤ gMaxCore) ∨
        (2 ≤ S1.a1 ∧ gMinMax ≤ L1.L1 ∧ gMinMax ≤ gMaxCore) ∨
        (1 ≤ L1.pockets0.card ∧ gMinMax ≤ L1.L0 ∧ gMinMax ≤ gMaxTip) ∨
        (1 ≤ L1.pockets1.card ∧ gMinMax ≤ L1.L1 ∧ gMinMax ≤ gMaxTip) := by
      rw [hL0Eq, hL1Eq, hgXEq, hgYEq, hP0, hP1]
      change gMinMax = 0 ∨ gMinMax ≤ L0.gYEff ∨ gMinMax ≤ L0.gXEff ∨
        (2 ≤ S0.a1 ∧ gMinMax ≤ L0.L1 ∧ gMinMax ≤ gMaxCore) ∨
        (2 ≤ S0.a0 ∧ gMinMax ≤ L0.L0 ∧ gMinMax ≤ gMaxCore) ∨
        (1 ≤ L0.pockets1.card ∧ gMinMax ≤ L0.L1 ∧ gMinMax ≤ gMaxTip) ∨
        (1 ≤ L0.pockets0.card ∧ gMinMax ≤ L0.L0 ∧ gMinMax ≤ gMaxTip)
      rcases hMinMax with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    obtain ⟨bkts', hEnum', hbMem⟩ := dataLayout_bucket_mem_enumerateD2Buckets
      D hT hReg S1 hCore hPockets hBnd hPairsLe hPair1 hgMaxCore hgMaxTip hC4 hC6 hMM1
    have hEqBkts : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
    subst hEqBkts
    rw [hCanEq] at hbMem
    let trace1 := extractD2PhysicalSectorTrace_of_data D hT hReg S1 hCore hPockets hBnd
    have hCan1' : trace1.layout.toBucket.isCanonical = true := hCan1
    exact d2_bucket_partition_excluded hPart hAllBundles hbMem
      (fun cert hcert bktDP hbkt heq =>
        let hGO := hGenOracle bridge.swapBoth S1 hCan1' cert hcert bktDP hbkt heq
        let auto := hGO.choose
        let hOracle := Classical.choice hGO.choose_spec
        d2BucketRealization_of_cover hT (List.all_eq_true.mp hAllBundles cert hcert) hbkt
          (d2PhysicalBinding_of_generated_cert trace1 auto hOracle))

/-- **Complement-Bundle Adjacent `d = 2` Exclusion Theorem** (`checkD2FamilyComplement`):
handles multi-bundle families with explicit `excl` complement buckets (e.g., buckets
discharged separately by `gam > 0` or `K4` slices). -/
theorem d2_adjacent_excluded_of_generated_complement_bundles
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket}
    {bundles : List D2BundleCert} {excl : List D2Bucket}
    (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
      (if e1Flag then 1 else 0) 1 = some bkts)
    (hCov : checkD2FamilyComplement bkts.toList bundles excl = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip)
    (hC4 : allowC4 = false → singlePocketCount D = 0)
    (hC6 : allowC6 = false → doublePocketCount D = 0)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip))
    (hGenOracle : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      (∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
        bktDP.bucket = trace'.layout.toBucket →
        ∃ (auto : D2GeneratedTransitionsContain cert bktDP trace'),
          Nonempty (D2OracleMatchesPhysical D cert bktDP trace' auto)) ∧
      (trace'.layout.toBucket ∈ excl → False)) : False := by
  have hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2 :=
    (enumerateD2Buckets_sound hEnum).2.2.2.2.1
  let S0 := TwoDeepSectorData.ofBridge D bridge
  let L0 := physicalD2SectorLayout_of_data D hT hReg S0 hCore hPockets hBnd
  have hDispatch : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      trace'.layout.toBucket ∈ bkts.toList → False := by
    intro bridge' S' trace' hCan hbMem
    have hcovB := List.all_eq_true.mp hCov trace'.layout.toBucket hbMem
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcovB
    obtain ⟨hAct, hEx⟩ := hGenOracle bridge' S' hCan
    rcases hcovB with hInB | hInE
    · obtain ⟨cert, hcertMem, hbInCert⟩ := List.any_eq_true.mp hInB
      simp only [decide_eq_true_eq] at hbInCert
      obtain ⟨bktDP, hbktMem, hbktEq⟩ := List.mem_map.mp hbInCert
      have hchk := List.all_eq_true.mp hAllBundles cert hcertMem
      obtain ⟨auto, hOr⟩ := hAct cert hcertMem bktDP hbktMem hbktEq
      exact DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.two_deep_sector_dp_excluded hchk hbktMem
        (d2BucketRealization_of_cover hT hchk hbktMem
          (d2PhysicalBinding_of_generated_cert trace' auto (Classical.choice hOr)))
    · exact hEx hInE
  rcases d2Bucket_isCanonical_or_mirrorSwap L0.toBucket with hCan0 | hCanSw
  · have hCanEq : L0.toBucket.canonicalize = L0.toBucket := d2Bucket_canonicalize_of_isCanonical hCan0
    have hPair0 : (L0.toBucket.canonicalize.a0, L0.toBucket.canonicalize.a1) ∈ aPairs.toList := by
      rw [hCanEq]
      have haLe : S0.a0 ≤ S0.a1 := by
        unfold D2Bucket.isCanonical at hCan0
        rw [Bool.and_eq_true, Bool.and_eq_true] at hCan0
        exact decide_eq_true_eq.mp hCan0.1.1
      change (min S0.a0 S0.a1, max S0.a0 S0.a1) ∈ aPairs.toList at hPairMem
      rw [min_eq_left haLe, max_eq_right haLe] at hPairMem
      exact hPairMem
    obtain ⟨bkts', hEnum', hbMem⟩ := dataLayout_bucket_mem_enumerateD2Buckets
      D hT hReg S0 hCore hPockets hBnd hPairsLe hPair0 hgMaxCore hgMaxTip hC4 hC6 hMinMax
    have hEqBkts : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
    subst hEqBkts
    rw [hCanEq] at hbMem
    have hCan0' : (extractD2PhysicalSectorTrace_of_data D hT hReg S0 hCore hPockets hBnd).layout.toBucket.isCanonical = true := hCan0
    exact hDispatch bridge S0 hCan0' hbMem
  · let S1 := S0.swapBoth
    let L1 := physicalD2SectorLayout_of_data D hT hReg S1 hCore hPockets hBnd
    obtain ⟨hP0, hP1, hBktSw⟩ := physicalD2SectorLayout_of_data_swapBoth_toBucket
      D hT hReg S0 hCore hPockets hBnd
    have hCan1 : L1.toBucket.isCanonical = true := by rw [hBktSw]; exact hCanSw
    have hCanEq : L1.toBucket.canonicalize = L1.toBucket := d2Bucket_canonicalize_of_isCanonical hCan1
    have hPair1 : (L1.toBucket.canonicalize.a0, L1.toBucket.canonicalize.a1) ∈ aPairs.toList := by
      rw [hCanEq]
      have haLe : S0.a1 ≤ S0.a0 := by
        unfold D2Bucket.isCanonical at hCan1
        rw [Bool.and_eq_true, Bool.and_eq_true] at hCan1
        exact decide_eq_true_eq.mp hCan1.1.1
      change (min S0.a0 S0.a1, max S0.a0 S0.a1) ∈ aPairs.toList at hPairMem
      rw [min_eq_right haLe, max_eq_left haLe] at hPairMem
      exact hPairMem
    have hL0Eq : L1.L0 = L0.L1 := congrArg D2Bucket.L0 hBktSw
    have hL1Eq : L1.L1 = L0.L0 := congrArg D2Bucket.L1 hBktSw
    have hgXEq : L1.gXEff = L0.gYEff := congrArg D2Bucket.gX hBktSw
    have hgYEq : L1.gYEff = L0.gXEff := congrArg D2Bucket.gY hBktSw
    have hMM1 :
        gMinMax = 0 ∨ gMinMax ≤ L1.gXEff ∨ gMinMax ≤ L1.gYEff ∨
        (2 ≤ S1.a0 ∧ gMinMax ≤ L1.L0 ∧ gMinMax ≤ gMaxCore) ∨
        (2 ≤ S1.a1 ∧ gMinMax ≤ L1.L1 ∧ gMinMax ≤ gMaxCore) ∨
        (1 ≤ L1.pockets0.card ∧ gMinMax ≤ L1.L0 ∧ gMinMax ≤ gMaxTip) ∨
        (1 ≤ L1.pockets1.card ∧ gMinMax ≤ L1.L1 ∧ gMinMax ≤ gMaxTip) := by
      rw [hL0Eq, hL1Eq, hgXEq, hgYEq, hP0, hP1]
      change gMinMax = 0 ∨ gMinMax ≤ L0.gYEff ∨ gMinMax ≤ L0.gXEff ∨
        (2 ≤ S0.a1 ∧ gMinMax ≤ L0.L1 ∧ gMinMax ≤ gMaxCore) ∨
        (2 ≤ S0.a0 ∧ gMinMax ≤ L0.L0 ∧ gMinMax ≤ gMaxCore) ∨
        (1 ≤ L0.pockets1.card ∧ gMinMax ≤ L0.L1 ∧ gMinMax ≤ gMaxTip) ∨
        (1 ≤ L0.pockets0.card ∧ gMinMax ≤ L0.L0 ∧ gMinMax ≤ gMaxTip)
      rcases hMinMax with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    obtain ⟨bkts', hEnum', hbMem⟩ := dataLayout_bucket_mem_enumerateD2Buckets
      D hT hReg S1 hCore hPockets hBnd hPairsLe hPair1 hgMaxCore hgMaxTip hC4 hC6 hMM1
    have hEqBkts : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
    subst hEqBkts
    rw [hCanEq] at hbMem
    have hCan1' : (extractD2PhysicalSectorTrace_of_data D hT hReg S1 hCore hPockets hBnd).layout.toBucket.isCanonical = true := hCan1
    exact hDispatch bridge.swapBoth S1 hCan1' hbMem

/-- **Zero-Geometric-Hypothesis `B = 15`, Pure-Ring (`pureShellSites D = ∅`) Generated-Bundle
Exclusion Theorem**: auto-discharges `CoreBlockCover D`, `hPockets`, `D2OuterBoundaryRegime D false`,
`hC4`, `hC6`, and `hgMaxTip` 100% unconditionally directly from raw `D`. -/
theorem d2_pureRing_B15_excluded_of_generated_bundles
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hB : D.B = 15) (hPureEmpty : pureShellSites D = ∅)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket} {bundles : List D2BundleCert}
    (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6 0 1 = some bkts)
    (hPart : checkD2BundlePartition bkts.toList bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D, fanDegree D s ≤ gMaxCore)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S
        (coreBlockCover_of_pureShell_empty D hT bridge hPureEmpty)
        (by
          have hp := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pocket_counts_le_shell D).1
          rw [hPureEmpty, Finset.card_empty] at hp ⊢; omega)
        (d2OuterBoundaryRegime_of_B15 D hT hB)
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore))
    (hGenOracle : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S'
        (coreBlockCover_of_pureShell_empty D hT bridge hPureEmpty)
        (by
          have hp := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pocket_counts_le_shell D).1
          rw [hPureEmpty, Finset.card_empty] at hp ⊢; omega)
        (d2OuterBoundaryRegime_of_B15 D hT hB)
      trace'.layout.toBucket.isCanonical = true →
      ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
        bktDP.bucket = trace'.layout.toBucket →
        ∃ (auto : D2GeneratedTransitionsContain cert bktDP trace'),
          Nonempty (D2OracleMatchesPhysical D cert bktDP trace' auto)) : False := by
  have hp0 : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card := by
    have hp := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.pocket_counts_le_shell D).1
    rw [hPureEmpty, Finset.card_empty] at hp ⊢; omega
  exact d2_adjacent_excluded_of_generated_bundles D hT hReg bridge
    (coreBlockCover_of_pureShell_empty D hT bridge hPureEmpty) hp0
    (d2OuterBoundaryRegime_of_B15 D hT hB) hEnum hPart hAllBundles hPairMem
    (fun s hs => by simpa using hgMaxCore s hs)
    (fun s hs => (Finset.notMem_empty s (hPureEmpty ▸ hs)).elim)
    (fun _ => by rw [hPureEmpty, Finset.card_empty] at hp0; omega)
    (fun _ => by rw [hPureEmpty, Finset.card_empty] at hp0; omega)
    (by
      rcases hMinMax with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    hGenOracle

/-- Pure-kernel self-check (`decide +kernel`) on orientation-preserving canonicalization
and `D2StepSignature` fields. -/
theorem d2LayoutExtraction_self_check :
    ((⟨4, 3, 5, 6, 2, 1⟩ : D2Bucket).mirrorSwap.isCanonical = true) ∧
    ((⟨3, 3, 6, 4, 2, 2⟩ : D2Bucket).mirrorSwap.isCanonical = true) ∧
    ((⟨false, 0, false, .c6 true, 2, 1, 2, true⟩ : D2StepSignature).kind = .c6 true) := by
  decide +kernel

end
end DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
