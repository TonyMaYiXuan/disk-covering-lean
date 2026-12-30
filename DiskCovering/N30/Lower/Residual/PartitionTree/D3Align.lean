module

public import DiskCovering.N30.Lower.Residual.PartitionTree.D3AlignCore

namespace DiskCovering.N30.Lower.Residual.PartitionTree.D3Align

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent pair_mem_voronoiEdges_iff mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges
   directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent touch_iff)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face
   interior_edge_second_face_of_mem interior_degree_ge_four site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites siteDegree deepDegree shellNeighborDegree
   deepShellSites pureShellSites singlePocketSites singlePocketCount doublePocketEdges
   doublePocketCount singleEarCount quadCapCount attachedLeafCount zeroFanCount
   oooBoundaryEdges fanDegree boundaryPrev isRawOOOEars isSingleEar
   boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeApex
   boundaryEdgeApex_mem_boundary_or_shell boundaryEdgeFace_mem_left
   boundaryEdgeFace_mem_right seven_le_boundary
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   shell_union_deep_eq_interior site_trichotomy mem_DeepSites_iff actualDelaunayFaces)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deepVoronoiEdges deep_edge_face_double_count)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deepRingEdges deepRingEdges_star_data deepRingEdges_balanced_nonempty
   deepRingEdges_cycle_covers_all deepRingEdges_mem_iff DeepRingStarData
   deep_euler_of_connected)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount extractedShellWord extractedHShell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing shellRing_shell shellRing_inj shellRing_surj
   dihedralShellRing dihedralShellIdx
   centralFaces centralFaces_card_eq centralPatch_size_eq_shellCount
   ssoFaces ssoFaces_card_eq clean_face_partition sooFacesClean
   ownerStep_val ownerStep_add outsideFace_directedEdges boundaryEdgeFace_directedEdges
   supIdx)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (SingleEarCutData extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (singleEar_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectFaceEquiv_val reflectBoundaryEquiv reflectEdgeEquiv
   reflectCover_B reflectCover_neighbors reflectCover_siteDegree
   reflectCover_ShellSites reflectCover_DeepSites reflectCover_BoundarySites
   reflectCover_shellCount reflectCover_deepCount reflectCover_residualTarget
   reflectCover_fanDegree reflectCover_attachedLeafCount
   reflectCover_isOOOBoundaryEdge_iff reflectCover_singleEarCount reflectCover_quadCapCount
   reflectCover_singlePocketCount reflectCover_doublePocketCount reflectCover_zeroFanCount
   reflectCover_directedEdge_swap)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (Skel301 K301FullCert decodeK301FullCert aftEdgeCount)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralRing
   canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralRing_dpShift canonicalDihedralWord_getD
   canonicalDihedralHShell_getD excisedEarWord excisedEarWord_length
   excisedEarWord_getD checkHShellDihedralEq)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (singleEar_oooBoundaryEdges_eq_of_cover oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0 Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (Skel301ExcisedMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch (cyclicDPAllPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (sssFaces checkHShellDihedralEq_iff)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf e1EdgeIdx checkSkel301D3WF Skel301D3Props
   skel301D3Props_of_wf D3CleanCoreAlign D3CapGeomAlign D3ExcisedGeomAlign
   prev_next_mod pred_mod_eq add_mod_sub_cancel mod_add_sub_eq
   owner_next_eq_step owner_next_prev boundaryPrev_eq_ownerPrev ownerStep_zero_eq
   cRing_shell cRing_inj cRing_surj posTri_of_dir
   list_range_sum_eq_finset_sum flatMap_range_getElem step_sum_lt
   owner_ne_next checkSkel301D3WF_of_mem_cyclicDP)

open scoped BigOperators Classical


@[expose] public section

private lemma sideF0Sig_getElem? (f m t b i : Nat) (hi : i ≤ b) :
    (sideF0Sig f m t b)[i]? =
      some (if i = 0 then (if b = 0 then (t, #[(m, f), (t, m)]) else (m, #[(m, f)]))
            else if i < b then (m, #[]) else (t, #[(t, m)])) := by
  cases b with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [sideF0Sig]
  | succ k =>
    cases i with
    | zero => simp [sideF0Sig]
    | succ r =>
      simp only [sideF0Sig, List.cons_append, List.nil_append, List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hlt : r < k
      · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt, ite_eq_left (by omega)]
      · have hrk : r = k := by omega
        subst hrk; rw [List.getElem?_append_right (by simp)]; simp

private lemma sideF0Sig_len (f m t b : Nat) : (sideF0Sig f m t b).length = b + 1 := by
  cases b <;> simp [sideF0Sig]

private lemma d3_f0_sig_getD {K p1 p2 p3 : Nat}
    (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (_hp3pos : 0 < p3) (hp3Lt : p3 < K) (u : Fin K) :
    (sideF0Sig 0 1 2 p1 ++ List.replicate (p2 - p1 - 1) (2, #[]) ++
      sideF0Sig 2 1 0 (p3 - p2) ++ List.replicate (K - 1 - p3) (0, #[])).getD u.val default =
      if u.val = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u.val < p1 then (1, #[])
      else if u.val = p1 then (2, #[(2, 1)])
      else if u.val < p2 then (2, #[])
      else if u.val = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u.val < p3 then (1, #[])
      else if u.val = p3 then (0, #[(0, 1)])
      else (0, #[]) := by
  set sig := sideF0Sig 0 1 2 p1 ++ List.replicate (p2 - p1 - 1) (2, #[]) ++
      sideF0Sig 2 1 0 (p3 - p2) ++ List.replicate (K - 1 - p3) (0, #[])
  have hS1 : (sideF0Sig 0 1 2 p1).length = p1 + 1 := sideF0Sig_len _ _ _ _
  have hS2 : (sideF0Sig 2 1 0 (p3 - p2)).length = p3 - p2 + 1 := sideF0Sig_len _ _ _ _
  have hG? : sig[u.val]? = some (
      if u.val = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u.val < p1 then (1, #[])
      else if u.val = p1 then (2, #[(2, 1)])
      else if u.val < p2 then (2, #[])
      else if u.val = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u.val < p3 then (1, #[])
      else if u.val = p3 then (0, #[(0, 1)])
      else (0, #[])) := by
    dsimp only [sig]
    by_cases h1 : u.val ≤ p1
    · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hS1, hS2]; omega),
          List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hS1]; omega),
          List.getElem?_append_left (by rw [hS1]; omega),
          sideF0Sig_getElem? 0 1 2 p1 u.val h1]
      by_cases c0 : u.val = 0
      · by_cases hp : p1 = 0
        · rw [ite_eq_left c0, ite_eq_left hp, ite_eq_left c0]
        · rw [ite_eq_left c0, ite_eq_right hp, ite_eq_left c0]
      · by_cases c1 : u.val < p1
        · rw [ite_eq_right c0, ite_eq_left c1, ite_eq_right c0, ite_eq_left c1]
        · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c0, ite_eq_right c1, ite_eq_left (by omega : u.val = p1)]
    · by_cases h2 : u.val < p2
      · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hS1, hS2]; omega),
            List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hS1]; omega),
            List.getElem?_append_right (by rw [hS1]; omega),
            List.getElem?_replicate, ite_eq_left (by rw [hS1]; omega)]
        rw [ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
            ite_eq_right (by omega : u.val ≠ p1), ite_eq_left h2]
      · by_cases h3 : u.val ≤ p3
        · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hS1, hS2]; omega),
              List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, hS1]; omega)]
          have hIdx : u.val - (sideF0Sig 0 1 2 p1 ++ List.replicate (p2 - p1 - 1) (2, #[])).length = u.val - p2 := by
            rw [List.length_append, List.length_replicate, hS1]; omega
          rw [hIdx, sideF0Sig_getElem? 2 1 0 (p3 - p2) (u.val - p2) (by omega)]
          by_cases c4 : u.val = p2
          · by_cases hp : p2 = p3
            · rw [ite_eq_left (by omega : u.val - p2 = 0), ite_eq_left (by omega : p3 - p2 = 0),
                  ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
                  ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : ¬u.val < p2),
                  ite_eq_left c4, ite_eq_left hp]
            · rw [ite_eq_left (by omega : u.val - p2 = 0), ite_eq_right (by omega : p3 - p2 ≠ 0),
                  ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
                  ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : ¬u.val < p2),
                  ite_eq_left c4, ite_eq_right hp]
          · by_cases c5 : u.val < p3
            · rw [ite_eq_right (by omega : u.val - p2 ≠ 0), ite_eq_left (by omega : u.val - p2 < p3 - p2),
                  ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
                  ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : ¬u.val < p2),
                  ite_eq_right c4, ite_eq_left c5]
            · rw [ite_eq_right (by omega : u.val - p2 ≠ 0), ite_eq_right (by omega : ¬u.val - p2 < p3 - p2),
                  ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
                  ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : ¬u.val < p2),
                  ite_eq_right c4, ite_eq_right c5, ite_eq_left (by omega : u.val = p3)]
        · rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, hS1, hS2]; omega),
              List.getElem?_replicate, ite_eq_left (by simp only [List.length_append, List.length_replicate, hS1, hS2]; omega)]
          rw [ite_eq_right (by omega : u.val ≠ 0), ite_eq_right (by omega : ¬u.val < p1),
              ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : ¬u.val < p2),
              ite_eq_right (by omega : u.val ≠ p2), ite_eq_right (by omega : ¬u.val < p3),
              ite_eq_right (by omega : u.val ≠ p3)]
  change (sig[u.val]?).getD default = _
  rw [hG?, Option.getD_some]

private lemma d3_f0_pair_mem_iff {p1 p2 p3 u : Nat}
    (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (hp3pos : 0 < p3) (k : Fin 3) :
    (let (zU, eU) :=
      if u = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u < p1 then (1, #[])
      else if u = p1 then (2, #[(2, 1)])
      else if u < p2 then (2, #[])
      else if u = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u < p3 then (1, #[])
      else if u = p3 then (0, #[(0, 1)])
      else (0, #[])
     zU % 3 = k.val ∨ ∃ j < eU.size, (eU.getD j default).1 % 3 = k.val ∨ (eU.getD j default).2 % 3 = k.val) ↔
    (k.val = 0 ∧ (u = 0 ∨ p3 ≤ u)) ∨
    (k.val = 2 ∧ (p1 ≤ u ∧ u ≤ p2)) ∨
    (k.val = 1 ∧ (u ≤ p1 ∨ (p2 ≤ u ∧ u ≤ p3))) := by
  by_cases c0 : u = 0
  · rw [ite_eq_left c0]
    by_cases hp10 : p1 = 0
    · rw [ite_eq_left hp10]; fin_cases k
      · simp [c0, hp10]; exact ⟨0, by decide⟩
      · simp [c0, hp10]; exact ⟨0, by decide⟩
      · simp [c0, hp10]
    · rw [ite_eq_right hp10]; fin_cases k <;> simp [c0, show ¬(p3 ≤ 0) by omega, show ¬(p1 ≤ 0) by omega]
  · rw [ite_eq_right c0]
    by_cases c1 : u < p1
    · rw [ite_eq_left c1]; fin_cases k <;> simp [c0, show ¬(p3 ≤ u) by omega, show ¬(p1 ≤ u) by omega, show u ≤ p1 by omega]
    · rw [ite_eq_right c1]
      by_cases c2 : u = p1
      · rw [ite_eq_left c2]; fin_cases k <;> simp [c2, show p1 ≠ 0 by omega, show ¬(p3 ≤ p1) by omega, show p1 ≤ p2 by omega, show ¬(p2 ≤ p1) by omega]
      · rw [ite_eq_right c2]
        by_cases c3 : u < p2
        · rw [ite_eq_left c3]; fin_cases k <;> simp [c0, show ¬(p3 ≤ u) by omega, show p1 ≤ u by omega, show u ≤ p2 by omega, show ¬(u ≤ p1) by omega, show ¬(p2 ≤ u) by omega]
        · rw [ite_eq_right c3]
          by_cases c4 : u = p2
          · rw [ite_eq_left c4]
            by_cases hp23' : p2 = p3
            · rw [ite_eq_left hp23']; fin_cases k
              · simp [c4, hp23', show p3 ≠ 0 by omega, show p1 ≤ p3 by omega, show ¬(p3 ≤ p1) by omega]
              · simp [c4, hp23', show p3 ≠ 0 by omega, show p1 ≤ p3 by omega, show ¬(p3 ≤ p1) by omega]; exact ⟨0, by decide⟩
              · simp [c4, hp23', show p3 ≠ 0 by omega, show p1 ≤ p3 by omega, show ¬(p3 ≤ p1) by omega]; exact ⟨0, by decide⟩
            · rw [ite_eq_right hp23']; fin_cases k <;> simp [c4, show p2 ≠ 0 by omega, show ¬(p3 ≤ p2) by omega, show p1 ≤ p2 by omega, show ¬(p2 ≤ p1) by omega, show p2 ≤ p3 by omega]
          · rw [ite_eq_right c4]
            by_cases c5 : u < p3
            · rw [ite_eq_left c5]; fin_cases k <;> simp [c0, show ¬(p3 ≤ u) by omega, show ¬(u ≤ p2) by omega, show ¬(u ≤ p1) by omega, show p2 ≤ u by omega, show u ≤ p3 by omega]
            · rw [ite_eq_right c5]
              by_cases c6 : u = p3
              · rw [ite_eq_left c6]; fin_cases k <;> simp [c6, show p3 ≠ 0 by omega, show ¬(p3 ≤ p2) by omega, show ¬(p3 ≤ p1) by omega, show p2 ≤ p3 by omega]
              · rw [ite_eq_right c6]; fin_cases k <;> simp [c0, show p3 ≤ u by omega, show ¬(u ≤ p2) by omega, show ¬(u ≤ p1) by omega, show ¬(u ≤ p3) by omega]

private lemma d3_f0_sig_mem_enum {K dMin dMax x0 x2 y1 y2 : Nat}
    (hS : x0 + x2 + y1 + y2 + 2 = K)
    (h0l : dMin ≤ x0 + 3) (h0u : x0 + 3 ≤ dMax)
    (h2l : dMin ≤ x2 + 3) (h2u : x2 + 3 ≤ dMax)
    (h1l : dMin ≤ y1 + y2 + 4) (h1u : y1 + y2 + 4 ≤ dMax) :
    sideF0Sig 0 1 2 y1 ++ List.replicate x2 (2, #[]) ++ sideF0Sig 2 1 0 y2 ++ List.replicate x0 (0, #[]) ∈
      enumD3F0CoreSig K dMin dMax := by
  unfold enumD3F0CoreSig
  refine List.mem_flatMap.mpr ⟨x0, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨x2, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨y1, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨y2, List.mem_range.mpr (by omega), ?_⟩⟩⟩⟩
  simp only [beq_iff_eq, hS, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    h0l, h0u, h2l, h2u, h1l, h1u, and_self, List.mem_singleton]

private theorem d3_f0_match_proof (D : C30) (hd3 : deepCount D = 3)
    {K : Nat} (hKPos : 0 < K)
    (B' : D3BaseCycle D hd3) (hL' : B'.C.length = K)
    (z0 z1 z2 : Fin D.m) (zBij : Fin 3 ≃ { z // z ∈ DeepSites D })
    (hz0' : (zBij 0).val = z0) (hz1' : (zBij 1).val = z1) (hz2' : (zBij 2).val = z2)
    (p1 p2 p3 : Nat) (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (hp3pos : 0 < p3) (hp3Lt : p3 < K)
    (hLenAt : ∀ u : Fin K, (B'.st (u.cast hL'.symm)).ddsF.length =
      (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
      (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0))
    (hDds0 : (B'.st ⟨0, by omega⟩).ddsV[0]'(by have h := hLenAt ⟨0, hKPos⟩; rw [(B'.st _).hLen]; change 0 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; rw [h]; omega) = z0 ∧
      (B'.st ⟨0, by omega⟩).ddsV[1]'(by have h := hLenAt ⟨0, hKPos⟩; rw [(B'.st _).hLen]; change 1 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1)
    (hDds1 : (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0)]'(by have h := hLenAt ⟨p1, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
      (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0) + 1]'(by have h := hLenAt ⟨p1, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z2)
    (hDds2 : (B'.st ⟨p2, by omega⟩).ddsV[0]'(by have h := hLenAt ⟨p2, by omega⟩; rw [(B'.st _).hLen]; change 0 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; omega) = z2 ∧
      (B'.st ⟨p2, by omega⟩).ddsV[1]'(by have h := hLenAt ⟨p2, by omega⟩; rw [(B'.st _).hLen]; change 1 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1)
    (hDds3 : (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0)]'(by have h := hLenAt ⟨p3, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
      (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0) + 1]'(by have h := hLenAt ⟨p3, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z0)
    (sig : D3CoreSig)
    (hGetS : ∀ u : Fin K, sig.getD u.val default =
      if u.val = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u.val < p1 then (1, #[])
      else if u.val = p1 then (2, #[(2, 1)])
      else if u.val < p2 then (2, #[])
      else if u.val = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u.val < p3 then (1, #[])
      else if u.val = p3 then (0, #[(0, 1)])
      else (0, #[]))
    (u : Fin K) :
      let stU := B'.st (u.cast hL'.symm)
      let (zU, eU) := sig.getD u.val default
      stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
      stU.ddsF.length = eU.size ∧
      ∀ (j : Nat) (hj : j < stU.ddsF.length),
        stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
  have hStepEnds (i : Fin B'.C.length) (r : Nat) (hr : r < (B'.st i).ddsF.length) :
      (r = 0 → (B'.st i).ddsV[r]'(by rw [(B'.st i).hLen]; omega) = (B'.st i).vL) ∧
      (r + 1 = (B'.st i).ddsF.length → (B'.st i).ddsV[r + 1]'(by rw [(B'.st i).hLen]; omega) = (B'.st i).vR) := by
    have ha := (B'.st i).ddsV_head; have hb := (B'.st i).ddsV_last; have hl := (B'.st i).hLen
    refine ⟨fun h0 => by subst h0; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha,
      fun h1 => by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb; simpa [show (B'.st i).ddsV.length - 1 = r + 1 by omega] using hb⟩
  have hVL_eq_vR (i : Fin B'.C.length) (h0 : (B'.st i).ddsF.length = 0) : (B'.st i).vL = (B'.st i).vR := by
    have h1 := (B'.st i).ddsV_head; have h2 := (B'.st i).ddsV_last; have hl : (B'.st i).ddsV.length = 1 := by rw [(B'.st i).hLen, h0]
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => rw [hv] at h1 h2; simp at h1 h2; exact h1.symm.trans h2 | cons _ _ => simp [hv] at hl
  have hDdsAt (i j : Fin B'.C.length) (hij : i.val = j.val) (k : Nat) (hk : k < (B'.st i).ddsV.length) :
      (B'.st i).ddsV[k]'hk = (B'.st j).ddsV[k]'(by have : i = j := Fin.ext hij; subst this; exact hk) := by
    have : i = j := Fin.ext hij; subst this; rfl
  have hConst' {a b : Nat} (hab : a ≤ b) (hb : b < K)
      (hz : ∀ u (hu1 : a < u) (hu2 : u ≤ b), (B'.st ⟨u, by rw [hL']; omega⟩).ddsF.length = 0) :
      ∀ u (hu1 : a ≤ u) (hu2 : u ≤ b), (B'.st ⟨u, by rw [hL']; omega⟩).vR = (B'.st ⟨a, by rw [hL']; omega⟩).vR := by
    intro u hau hub; induction u with
    | zero => exact congrArg (fun k : Fin B'.C.length => (B'.st k).vR) (Fin.ext (by omega : 0 = a))
    | succ m ih =>
      by_cases hA : a = m + 1
      · exact congrArg (fun k : Fin B'.C.length => (B'.st k).vR) (Fin.ext hA.symm)
      · have h1 := B'.hVRL ⟨m, by rw [hL']; omega⟩
        have hR : finRotate B'.C.length ⟨m, by rw [hL']; omega⟩ = ⟨m + 1, by rw [hL']; omega⟩ :=
          Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by rw [hL']; omega)])
        rw [hR] at h1
        exact (hVL_eq_vR ⟨m + 1, by rw [hL']; omega⟩ (hz (m + 1) (by omega) hub)).symm.trans (h1.symm.trans (ih (by omega) (by omega)))
  have hVR0 : (B'.st ⟨0, by rw [hL']; omega⟩).vR = if p1 = 0 then z2 else z1 := by
    by_cases hp10 : p1 = 0
    · rw [ite_eq_left hp10]
      have hL0 : (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length = 2 := by
        have h := hLenAt ⟨0, hKPos⟩
        rw [ite_eq_left rfl, ite_eq_left hp10.symm, ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h
        exact h
      have hStep := (hStepEnds ⟨0, by rw [hL']; omega⟩ 1 (by omega)).2 (by omega)
      have h2 := hDds1.2; simp only [hp10, ↓reduceIte] at h2
      rw [← h2, ← hDdsAt ⟨0, by rw [hL']; omega⟩ ⟨p1, by rw [hL']; omega⟩ hp10.symm 2 (by rw [(B'.st _).hLen]; omega)]
      exact hStep.symm
    · rw [ite_eq_right hp10]
      have hL0 : (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length = 1 := by
        have h := hLenAt ⟨0, hKPos⟩
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hp10), ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h
        exact h
      have hStep := (hStepEnds ⟨0, by rw [hL']; omega⟩ 0 (by omega)).2 (by omega)
      rw [← hDds0.2]; exact hStep.symm
  have hVR1 : (B'.st ⟨p1, by rw [hL']; omega⟩).vR = z2 := by
    by_cases hp10 : p1 = 0
    · have h := hVR0; rw [ite_eq_left hp10] at h
      rw [show (⟨p1, by rw [hL']; omega⟩ : Fin B'.C.length) = ⟨0, by rw [hL']; omega⟩ from Fin.ext hp10]; exact h
    · have hL1 : (B'.st ⟨p1, by rw [hL']; omega⟩).ddsF.length = 1 := by
        have h := hLenAt ⟨p1, by omega⟩
        rw [ite_eq_right hp10, ite_eq_left rfl, ite_eq_right (by omega : p1 ≠ p2), ite_eq_right (by omega : p1 ≠ p3)] at h
        exact h
      have hStep := (hStepEnds ⟨p1, by rw [hL']; omega⟩ 0 (by omega)).2 (by omega)
      have h2 := hDds1.2; simp only [hp10, ↓reduceIte] at h2; rw [← h2]; exact hStep.symm
  have hVR2 : (B'.st ⟨p2, by rw [hL']; omega⟩).vR = if p2 = p3 then z0 else z1 := by
    by_cases hp23' : p2 = p3
    · rw [ite_eq_left hp23']
      have hL2 : (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length = 2 := by
        have h := hLenAt ⟨p2, by omega⟩
        rw [ite_eq_right (by omega : p2 ≠ 0), ite_eq_right (by omega : p2 ≠ p1), ite_eq_left rfl, ite_eq_left hp23'] at h
        exact h
      have hStep := (hStepEnds ⟨p2, by rw [hL']; omega⟩ 1 (by omega)).2 (by omega)
      have h2 := hDds3.2; simp only [hp23', ↓reduceIte] at h2
      rw [← h2, ← hDdsAt ⟨p2, by rw [hL']; omega⟩ ⟨p3, by rw [hL']; omega⟩ hp23' 2 (by rw [(B'.st _).hLen]; omega)]
      exact hStep.symm
    · rw [ite_eq_right hp23']
      have hL2 : (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length = 1 := by
        have h := hLenAt ⟨p2, by omega⟩
        rw [ite_eq_right (by omega : p2 ≠ 0), ite_eq_right (by omega : p2 ≠ p1), ite_eq_left rfl, ite_eq_right hp23'] at h
        exact h
      have hStep := (hStepEnds ⟨p2, by rw [hL']; omega⟩ 0 (by omega)).2 (by omega)
      rw [← hDds2.2]; exact hStep.symm
  have hVR3 : (B'.st ⟨p3, by rw [hL']; omega⟩).vR = z0 := by
    by_cases hp23' : p2 = p3
    · have h := hVR2; rw [ite_eq_left hp23'] at h
      rw [show (⟨p3, by rw [hL']; omega⟩ : Fin B'.C.length) = ⟨p2, by rw [hL']; omega⟩ from Fin.ext hp23'.symm]; exact h
    · have hL3 : (B'.st ⟨p3, by rw [hL']; omega⟩).ddsF.length = 1 := by
        have h := hLenAt ⟨p3, by omega⟩
        rw [ite_eq_right (by omega : p3 ≠ 0), ite_eq_right (by omega : p3 ≠ p1), ite_eq_right (Ne.symm hp23'), ite_eq_left rfl] at h
        exact h
      have hStep := (hStepEnds ⟨p3, by rw [hL']; omega⟩ 0 (by omega)).2 (by omega)
      have h2 := hDds3.2; simp only [hp23', ↓reduceIte] at h2; rw [← h2]; exact hStep.symm
  rw [hGetS u]; have hLu := hLenAt u
  by_cases c0 : u.val = 0
  · have hu0' : u = ⟨0, hKPos⟩ := Fin.ext c0; subst hu0'
    by_cases hp10 : p1 = 0
    · simp only [↓reduceIte, hp10]
      have hLu' : (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length = 2 := by
        have h := hLenAt ⟨0, hKPos⟩
        rw [ite_eq_left rfl, ite_eq_left hp10.symm, ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h; exact h
      refine ⟨by change (B'.st ⟨0, by omega⟩).vR = _; rw [hVR0, ite_eq_left hp10]; exact hz2'.symm, hLu', fun j hj => ?_⟩
      have hj' : j < 2 := by change j < (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length at hj; omega
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨hDds0.2.trans hz1'.symm, hDds0.1.trans hz0'.symm⟩
      · have h1 := hDds1; simp only [hp10, ↓reduceIte] at h1
        exact ⟨(hDdsAt ⟨0, by rw [hL']; omega⟩ ⟨p1, by rw [hL']; omega⟩ hp10.symm 2 (by rw [(B'.st _).hLen]; omega)).trans (h1.2.trans hz2'.symm),
          (hDdsAt ⟨0, by rw [hL']; omega⟩ ⟨p1, by rw [hL']; omega⟩ hp10.symm 1 (by rw [(B'.st _).hLen]; omega)).trans (h1.1.trans hz1'.symm)⟩
    · simp only [↓reduceIte, hp10]
      have hLu' : (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length = 1 := by
        have h := hLenAt ⟨0, hKPos⟩
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hp10), ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h; exact h
      refine ⟨by change (B'.st ⟨0, by omega⟩).vR = _; rw [hVR0, ite_eq_right hp10]; exact hz1'.symm, hLu', fun j hj => ?_⟩
      have hj0 : j = 0 := by change j < (B'.st ⟨0, by rw [hL']; omega⟩).ddsF.length at hj; omega
      subst hj0
      exact ⟨hDds0.2.trans hz1'.symm, hDds0.1.trans hz0'.symm⟩
  · simp only [c0, ↓reduceIte]
    by_cases c1 : u.val < p1
    · simp only [c1, ↓reduceIte]
      have hV := hConst' (a := 0) (b := u.val) (by omega) u.isLt (fun x hx1 hx2 => by
        have h := hLenAt ⟨x, by omega⟩
        rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x ≠ p1), ite_eq_right (by omega : x ≠ p2), ite_eq_right (by omega : x ≠ p3)] at h; exact h) u.val (by omega) le_rfl
      have hLu' : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
        rw [ite_eq_right c0, ite_eq_right (by omega : u.val ≠ p1), ite_eq_right (by omega : u.val ≠ p2), ite_eq_right (by omega : u.val ≠ p3)] at hLu; exact hLu
      exact ⟨by change (B'.st ⟨u.val, by rw [hL']; omega⟩).vR = _; rw [hV, hVR0, ite_eq_right (by omega : p1 ≠ 0)]; exact hz1'.symm, hLu', fun j hj => by change j < (B'.st (u.cast hL'.symm)).ddsF.length at hj; omega⟩
    · simp only [c1, ↓reduceIte]
      by_cases c2 : u.val = p1
      · have hp1K : p1 < K := hp12.trans (hp23.trans_lt hp3Lt)
        have hup1 : u = ⟨p1, hp1K⟩ := Fin.ext c2; subst hup1
        simp only [↓reduceIte]
        have hLu' : (B'.st ⟨p1, by rw [hL']; omega⟩).ddsF.length = 1 := by
          have h := hLenAt ⟨p1, hp1K⟩
          rw [ite_eq_right c0, ite_eq_left rfl, ite_eq_right (by omega : p1 ≠ p2), ite_eq_right (by omega : p1 ≠ p3)] at h; exact h
        refine ⟨hVR1.trans hz2'.symm, hLu', fun j hj => ?_⟩
        have hj0 : j = 0 := by change j < (B'.st ⟨p1, by rw [hL']; omega⟩).ddsF.length at hj; omega
        subst hj0
        have h1 := hDds1; simp only [c0, ↓reduceIte] at h1
        exact ⟨h1.2.trans hz2'.symm, h1.1.trans hz1'.symm⟩
      · simp only [c2, ↓reduceIte]
        by_cases c3 : u.val < p2
        · simp only [c3, ↓reduceIte]
          have hV := hConst' (a := p1) (b := u.val) (by omega) u.isLt (fun x hx1 hx2 => by
            have h := hLenAt ⟨x, by omega⟩
            rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x ≠ p1), ite_eq_right (by omega : x ≠ p2), ite_eq_right (by omega : x ≠ p3)] at h; exact h) u.val (by omega) le_rfl
          have hLu' : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
            rw [ite_eq_right c0, ite_eq_right c2, ite_eq_right (by omega : u.val ≠ p2), ite_eq_right (by omega : u.val ≠ p3)] at hLu; exact hLu
          exact ⟨by change (B'.st ⟨u.val, by rw [hL']; omega⟩).vR = _; rw [hV, hVR1]; exact hz2'.symm, hLu', fun j hj => by change j < (B'.st (u.cast hL'.symm)).ddsF.length at hj; omega⟩
        · simp only [c3, ↓reduceIte]
          by_cases c4 : u.val = p2
          · have hp2K : p2 < K := hp23.trans_lt hp3Lt
            have hup2 : u = ⟨p2, hp2K⟩ := Fin.ext c4; subst hup2
            by_cases hp23' : p2 = p3
            · simp only [↓reduceIte, hp23']
              have hLu' : (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length = 2 := by
                have h := hLenAt ⟨p2, hp2K⟩
                rw [ite_eq_right c0, ite_eq_right c2, ite_eq_left rfl, ite_eq_left hp23'] at h; exact h
              refine ⟨by change (B'.st ⟨p2, by omega⟩).vR = _; rw [hVR2, ite_eq_left hp23']; exact hz0'.symm, hLu', fun j hj => ?_⟩
              have hj' : j < 2 := by change j < (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length at hj; omega
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · exact ⟨hDds2.2.trans hz1'.symm, hDds2.1.trans hz2'.symm⟩
              · have h3 := hDds3; simp only [hp23', ↓reduceIte] at h3
                exact ⟨(hDdsAt ⟨p2, by rw [hL']; omega⟩ ⟨p3, by rw [hL']; omega⟩ hp23' 2 (by rw [(B'.st _).hLen]; omega)).trans (h3.2.trans hz0'.symm),
                  (hDdsAt ⟨p2, by rw [hL']; omega⟩ ⟨p3, by rw [hL']; omega⟩ hp23' 1 (by rw [(B'.st _).hLen]; omega)).trans (h3.1.trans hz1'.symm)⟩
            · simp only [↓reduceIte, hp23']
              have hLu' : (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length = 1 := by
                have h := hLenAt ⟨p2, hp2K⟩
                rw [ite_eq_right c0, ite_eq_right c2, ite_eq_left rfl, ite_eq_right hp23'] at h; exact h
              refine ⟨by change (B'.st ⟨p2, by omega⟩).vR = _; rw [hVR2, ite_eq_right hp23']; exact hz1'.symm, hLu', fun j hj => ?_⟩
              have hj0 : j = 0 := by change j < (B'.st ⟨p2, by rw [hL']; omega⟩).ddsF.length at hj; omega
              subst hj0
              exact ⟨hDds2.2.trans hz1'.symm, hDds2.1.trans hz2'.symm⟩
          · simp only [c4, ↓reduceIte]
            by_cases c5 : u.val < p3
            · simp only [c5, ↓reduceIte]
              have hV := hConst' (a := p2) (b := u.val) (by omega) u.isLt (fun x hx1 hx2 => by
                have h := hLenAt ⟨x, by omega⟩
                rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x ≠ p1), ite_eq_right (by omega : x ≠ p2), ite_eq_right (by omega : x ≠ p3)] at h; exact h) u.val (by omega) le_rfl
              have hLu' : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                rw [ite_eq_right c0, ite_eq_right c2, ite_eq_right c4, ite_eq_right (by omega : u.val ≠ p3)] at hLu; exact hLu
              exact ⟨by change (B'.st ⟨u.val, by rw [hL']; omega⟩).vR = _; rw [hV, hVR2, ite_eq_right (by omega : p2 ≠ p3)]; exact hz1'.symm, hLu', fun j hj => by change j < (B'.st (u.cast hL'.symm)).ddsF.length at hj; omega⟩
            · simp only [c5, ↓reduceIte]
              by_cases c6 : u.val = p3
              · have hup3 : u = ⟨p3, hp3Lt⟩ := Fin.ext c6; subst hup3
                simp only [↓reduceIte]
                have hLu' : (B'.st ⟨p3, by rw [hL']; omega⟩).ddsF.length = 1 := by
                  have h := hLenAt ⟨p3, hp3Lt⟩
                  rw [ite_eq_right c0, ite_eq_right c2, ite_eq_right c4, ite_eq_left rfl] at h; exact h
                refine ⟨hVR3.trans hz0'.symm, hLu', fun j hj => ?_⟩
                have hj0 : j = 0 := by change j < (B'.st ⟨p3, by rw [hL']; omega⟩).ddsF.length at hj; omega
                subst hj0
                have h3 := hDds3; simp only [show p2 ≠ p3 from fun h => c4 h.symm, ↓reduceIte] at h3
                exact ⟨h3.2.trans hz0'.symm, h3.1.trans hz1'.symm⟩
              · simp only [c6, ↓reduceIte]
                have hV := hConst' (a := p3) (b := u.val) (by omega) u.isLt (fun x hx1 hx2 => by
                  have h := hLenAt ⟨x, by omega⟩
                  rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x ≠ p1), ite_eq_right (by omega : x ≠ p2), ite_eq_right (by omega : x ≠ p3)] at h; exact h) u.val (by omega) le_rfl
                have hLu' : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by
                  rw [ite_eq_right c0, ite_eq_right c2, ite_eq_right c4, ite_eq_right c6] at hLu; exact hLu
                exact ⟨by change (B'.st ⟨u.val, by rw [hL']; omega⟩).vR = _; rw [hV, hVR3]; exact hz0'.symm, hLu', fun j hj => by change j < (B'.st (u.cast hL'.symm)).ddsF.length at hj; omega⟩

private theorem d3_c1_zero_f0_match (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    {K dMin dMax : Nat} (hK : shellCount D = K) (hKPos : 0 < K)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax)
    (hF0 : (dddFaces D).card = 0)
    (B' : D3BaseCycle D hd3) (hL' : B'.C.length = K) (s0 p0 : Nat)
    (hRing' : ∀ u : Fin K, canonicalDihedralRing D hT ha0 hK ((s0 + p0) % K) false u = B'.C.vertex (u.cast hL'.symm))
    (z0 z1 z2 : Fin D.m) (hz01 : z0 ≠ z1) (hz12 : z1 ≠ z2) (hz02 : z0 ≠ z2)
    (hz0D : z0 ∈ DeepSites D) (hz1D : z1 ∈ DeepSites D) (hz2D : z2 ∈ DeepSites D)
    (hDD10 : deepDegree D z0 = 1) (hDD21 : deepDegree D z1 = 2) (hDD12 : deepDegree D z2 = 1)
    (hDeepCard : (DeepSites D).card = 3)
    (p1 p2 p3 : Nat) (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (hp3pos : 0 < p3) (hp3Lt : p3 < K)
    (hLenAt : ∀ u : Fin K, (B'.st (u.cast hL'.symm)).ddsF.length =
      (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
      (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0))
    (hDds0 : (B'.st ⟨0, by omega⟩).ddsV[0]'(by have h := hLenAt ⟨0, hKPos⟩; rw [(B'.st _).hLen]; change 0 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; rw [h]; omega) = z0 ∧
      (B'.st ⟨0, by omega⟩).ddsV[1]'(by have h := hLenAt ⟨0, hKPos⟩; rw [(B'.st _).hLen]; change 1 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1)
    (hDds1 : (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0)]'(by have h := hLenAt ⟨p1, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
      (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0) + 1]'(by have h := hLenAt ⟨p1, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z2)
    (hDds2 : (B'.st ⟨p2, by omega⟩).ddsV[0]'(by have h := hLenAt ⟨p2, by omega⟩; rw [(B'.st _).hLen]; change 0 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; omega) = z2 ∧
      (B'.st ⟨p2, by omega⟩).ddsV[1]'(by have h := hLenAt ⟨p2, by omega⟩; rw [(B'.st _).hLen]; change 1 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1)
    (hDds3 : (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0)]'(by have h := hLenAt ⟨p3, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
      (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0) + 1]'(by have h := hLenAt ⟨p3, by omega⟩; rw [(B'.st _).hLen]; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z0) :
    ∃ (B0 : D3BaseCycle D hd3) (hL0 : B0.C.length = K) (s0' : Nat)
      (zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}) (sig : D3CoreSig),
      sig.length = K ∧
      (∀ u : Fin K, canonicalDihedralRing D hT ha0 hK s0' false u = B0.C.vertex (u.cast hL0.symm)) ∧
      (∀ u : Fin K,
        let stU := B0.st (u.cast hL0.symm)
        let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) ∧
      (((dddFaces D).card = 0 ∧ sig ∈ enumD3F0CoreSig K dMin dMax) ∨
       ((dddFaces D).card = 1 ∧ sig ∈ enumD3F1CoreSig K dMin dMax ∧
        ∃ f : D.Face, f ∈ dddFaces D ∧ dirE f = {((zBij 0).val, (zBij 1).val), ((zBij 1).val, (zBij 2).val), ((zBij 2).val, (zBij 0).val)})) := by
  let b1i := p1; let a2 := p2 - p1 - 1; let b2i := p3 - p2; let a0 := K - 1 - p3
  have hSumK : a0 + a2 + b1i + b2i + 2 = K := by omega
  let sig := sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])
  have hSideLen (f m t b : Nat) : (sideF0Sig f m t b).length = b + 1 := sideF0Sig_len f m t b
  have hSigLen : sig.length = K := by simp [sig, hSideLen]; omega
  have hDeg0 := hDegBnd z0 hz0D; have hDeg1 := hDegBnd z1 hz1D; have hDeg2 := hDegBnd z2 hz2D
  let mkZBij := mkZBij_of_card D hDeepCard
  let zBij := mkZBij z0 z1 z2 hz01 hz12 hz02 hz0D hz1D hz2D
  have hVL_eq_vR (i : Fin B'.C.length) (h0 : (B'.st i).ddsF.length = 0) : (B'.st i).vL = (B'.st i).vR := by
    have h1 := (B'.st i).ddsV_head; have h2 := (B'.st i).ddsV_last; have hl : (B'.st i).ddsV.length = 1 := by rw [(B'.st i).hLen, h0]
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => rw [hv] at h1 h2; simp at h1 h2; exact h1.symm.trans h2 | cons _ _ => simp [hv] at hl
  have hMemV0 (i : Fin B'.C.length) (h0 : (B'.st i).ddsF.length = 0) (z : Fin D.m) : z ∈ (B'.st i).ddsV ↔ z = (B'.st i).vL := by
    have h1 := (B'.st i).ddsV_head; have hl : (B'.st i).ddsV.length = 1 := by rw [(B'.st i).hLen, h0]
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => rw [hv] at h1; simp at h1; simp [h1] | cons _ _ => simp [hv] at hl
  have hGetS (u : Fin K) : sig.getD u.val default =
      if u.val = 0 then (if p1 = 0 then (2, #[(1, 0), (2, 1)]) else (1, #[(1, 0)]))
      else if u.val < p1 then (1, #[])
      else if u.val = p1 then (2, #[(2, 1)])
      else if u.val < p2 then (2, #[])
      else if u.val = p2 then (if p2 = p3 then (0, #[(1, 2), (0, 1)]) else (1, #[(1, 2)]))
      else if u.val < p3 then (1, #[])
      else if u.val = p3 then (0, #[(0, 1)])
      else (0, #[]) :=
    d3_f0_sig_getD hp12 hp23 hp3pos hp3Lt u
  have hMatch (u : Fin K) := d3_f0_match_proof D hd3 hKPos B' hL' z0 z1 z2 zBij rfl rfl rfl
    p1 p2 p3 hp12 hp23 hp3pos hp3Lt hLenAt hDds0 hDds1 hDds2 hDds3 sig hGetS u
  -- Compute exact degrees `(d0, d1, d2) = (a0+3, b1i+b2i+4, a2+3)`
  have hShC (k : Nat) (hk : k < 3) :
      shellNeighborDegree D (zBij ⟨k, hk⟩).val =
        ((Finset.univ : Finset (Fin K)).filter fun u =>
          let stU := B'.st (u.cast hL'.symm)
          (zBij ⟨k, hk⟩).val ∈ stU.ddsV).card := by
    unfold shellNeighborDegree
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deep_shell_neighbors_eq_ddsV_image D hT hm30 B'.C B'.hImgDS B'.st B'.hNext B'.hPrev (zBij ⟨k, hk⟩).property,
        Finset.card_image_of_injective _ B'.C.vertex_injective]
    exact Finset.card_bij (fun i _ => i.cast hL')
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
      (fun u hu => ⟨u.cast hL'.symm, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu, rfl⟩)
  have hMemK (u : Fin K) (k : Fin 3) :
      (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV ↔
        let (zU, eU) := sig.getD u.val default
        zU % 3 = k.val ∨ ∃ j < eU.size, (eU.getD j default).1 % 3 = k.val ∨ (eU.getD j default).2 % 3 = k.val := by
    have hm := hMatch u; dsimp only at hm
    rcases hgu : sig.getD u.val default with ⟨zU, eU⟩; rw [hgu] at hm; dsimp only at hm
    constructor
    · intro hIn; obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hIn
      by_cases h0 : idx = 0
      · subst h0; by_cases he0 : eU.size = 0
        · have hL0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by omega
          have hV0 := (hMemV0 _ hL0 _).mp hIn; rw [hVL_eq_vR _ hL0, hm.1] at hV0
          exact Or.inl (congrArg Fin.val (zBij.injective (Subtype.ext hV0.symm)))
        · exact Or.inr ⟨0, by omega, Or.inr (congrArg Fin.val (zBij.injective (Subtype.ext ((hm.2.2 0 (by omega)).2.symm.trans hEq))))⟩
      · exact Or.inr ⟨idx - 1, by have := (B'.st (u.cast hL'.symm)).hLen; omega, Or.inl (congrArg Fin.val (zBij.injective (Subtype.ext ((hm.2.2 (idx - 1) (by have := (B'.st (u.cast hL'.symm)).hLen; omega)).1.symm.trans (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hEq)))))⟩
    · rintro (hz | ⟨j, hj, h1 | h2⟩)
      · rw [show (zBij k).val = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext hz.symm), ← hm.1]
        have hl := (B'.st (u.cast hL'.symm)).ddsV_last
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(B'.st _).hLen]; omega)] at hl
        rw [← Option.some.inj hl]; exact List.getElem_mem _
      · rw [show (zBij k).val = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext h1.symm), ← (hm.2.2 j (hm.2.1.symm ▸ hj)).1]
        exact List.getElem_mem _
      · rw [show (zBij k).val = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val from congrArg (fun x => (zBij x).val) (Fin.ext h2.symm), ← (hm.2.2 j (hm.2.1.symm ▸ hj)).2]
        exact List.getElem_mem _
  have hCards := d3_f0_range_cards hp12 hp23 hp3pos hp3Lt
  have hDegEq (k : Fin 3) : siteDegree D (zBij k).val = deepDegree D (zBij k).val + shellNeighborDegree D (zBij k).val := by
    unfold siteDegree deepDegree shellNeighborDegree
    have hS' : neighbors D.center (zBij k).val ⊆ D.interiorSites := fun w hw =>
      (site_trichotomy D w).elim (fun hb => (not_adj_bnd_deep' D (zBij k).property hb (mem_neighbors.mp hw)).elim)
        (fun hs => hs.elim (fun h => ShellSites_subset_interior D h) (fun h => DeepSites_subset_interior D h))
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D).symm)),
        ← Finset.inter_union_distrib_left, Finset.union_comm, shell_union_deep_eq_interior D, Finset.inter_eq_left.mpr hS']
  have hInPair (k : Fin 3) (u : Fin K) :
      ((zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔
        (k.val = 0 ∧ (u.val = 0 ∨ p3 ≤ u.val)) ∨
        (k.val = 2 ∧ (p1 ≤ u.val ∧ u.val ≤ p2)) ∨
        (k.val = 1 ∧ (u.val ≤ p1 ∨ (p2 ≤ u.val ∧ u.val ≤ p3))) := by
    rw [hMemK u k, hGetS u]
    exact d3_f0_pair_mem_iff hp12 hp23 hp3pos k
  have hC0 : shellNeighborDegree D z0 = a0 + 2 := by
    have hSh := hShC 0 (by decide); change shellNeighborDegree D z0 = _ at hSh; rw [hSh, ← hCards.1]
    exact Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 0 u).mp (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 0 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
  have hC2 : shellNeighborDegree D z2 = a2 + 2 := by
    have hSh := hShC 2 (by decide); change shellNeighborDegree D z2 = _ at hSh; rw [hSh, ← hCards.2.1]
    exact Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 2 u).mp (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 2 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
  have hC1 : shellNeighborDegree D z1 = b1i + b2i + 2 := by
    have hSh := hShC 1 (by decide); change shellNeighborDegree D z1 = _ at hSh; rw [hSh, ← hCards.2.2]
    exact Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, by simpa using (hInPair 1 u).mp (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hInPair 1 _).mpr (by simpa using (Finset.mem_filter.mp ht).2)⟩, rfl⟩)
  have hD0 : siteDegree D z0 = deepDegree D z0 + shellNeighborDegree D z0 := hDegEq 0
  have hD1 : siteDegree D z1 = deepDegree D z1 + shellNeighborDegree D z1 := hDegEq 1
  have hD2 : siteDegree D z2 = deepDegree D z2 + shellNeighborDegree D z2 := hDegEq 2
  rw [hDD10, hC0] at hD0; rw [hDD21, hC1] at hD1; rw [hDD12, hC2] at hD2
  have hSigIn : sig ∈ enumD3F0CoreSig K dMin dMax :=
    d3_f0_sig_mem_enum hSumK (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B', hL', (s0 + p0) % K, zBij, sig, hSigLen,
    fun u => hRing' u, hMatch, Or.inl ⟨hF0, hSigIn⟩⟩


/-- `f = 1` triangle `K_3` branch extracted from `d3_c1_zero_extract_sig`. -/
private theorem d3_c1_zero_f1_sig (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    {K dMin dMax : Nat} (hK : shellCount D = K)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax)
    (B : D3BaseCycle D hd3) (hCLen : B.C.length = K) (hKPos : 0 < K) (s0 : Nat)
    (hDeepCard : (DeepSites D).card = 3)
    (hDeepDegEq : ∀ z ∈ DeepSites D, deepDegree D z = ((DeepSites D).filter fun w => w ≠ z ∧ VoronoiAdjacent D.center z w).card)
    (hRotRing : ∀ (p0 : Nat) (u : Fin K), canonicalDihedralRing D hT ha0 hK ((s0 + p0) % K) false u =
      B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩)
    (mkShifted : ∀ p0 : Nat, ∃ B' : D3BaseCycle D hd3, ∃ hL' : B'.C.length = K,
      (∀ u : Fin K, B'.C.vertex (u.cast hL'.symm) = B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∧
      (∀ u : Fin K, (B'.st (u.cast hL'.symm)).vR = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vR ∧
        (B'.st (u.cast hL'.symm)).vL = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL ∧
        (B'.st (u.cast hL'.symm)).ddsF = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF ∧
        (B'.st (u.cast hL'.symm)).ddsV = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsV))
    (hF1 : (dddFaces D).card = 1) :
    ∃ (B' : D3BaseCycle D hd3) (hL' : B'.C.length = K) (s0' : Nat)
      (zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}) (sig : D3CoreSig),
      sig.length = K ∧
      (∀ u : Fin K, canonicalDihedralRing D hT ha0 hK s0' false u = B'.C.vertex (u.cast hL'.symm)) ∧
      (∀ u : Fin K,
        let stU := B'.st (u.cast hL'.symm)
        let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) ∧
      (((dddFaces D).card = 0 ∧ sig ∈ enumD3F0CoreSig K dMin dMax) ∨
       ((dddFaces D).card = 1 ∧ sig ∈ enumD3F1CoreSig K dMin dMax ∧
        ∃ f : D.Face, f ∈ dddFaces D ∧ dirE f = {((zBij 0).val, (zBij 1).val), ((zBij 1).val, (zBij 2).val), ((zBij 2).val, (zBij 0).val)})) := by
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
  obtain ⟨B', hL', hBV', hBS'⟩ := mkShifted p0Fin.val
  let off (q : Fin B.C.length) : Nat := (q.val + B.C.length - p0Fin.val) % B.C.length
  have hOffEq q1 q2 : off q1 = off q2 ↔ q1 = q2 :=
    ⟨fun h => Fin.ext (off_inj_mod q1.isLt q2.isLt p0Fin.isLt h), fun h => by subst h; rfl⟩
  let offs := (ones.erase p0Fin).image off
  have hOffsC : offs.card = 2 := by rw [Finset.card_image_of_injOn (fun _ _ _ _ h => (hOffEq _ _).mp h), Finset.card_erase_of_mem hp0M, hOnesC]
  obtain ⟨u1, v1, huv, hOffsEq⟩ := Finset.card_eq_two.mp hOffsC
  let d1 := min u1 v1; let d2 := max u1 v1
  have hdOrd : 1 ≤ d1 ∧ d1 < d2 ∧ d2 < K := by
    have hm x (hx : x ∈ offs) : 1 ≤ x ∧ x < K := by
      obtain ⟨q, hqE, rfl⟩ := Finset.mem_image.mp hx
      have hqne := (Finset.mem_erase.mp hqE).1
      have h0 : off p0Fin = 0 := by dsimp [off]; rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self]
      have := hOffEq q p0Fin; have : off q < K := by rw [← hCLen]; exact Nat.mod_lt _ B.C.length_pos
      omega
    have h1 := hm u1 (by rw [hOffsEq]; simp); have h2 := hm v1 (by rw [hOffsEq]; simp); omega
  have hLen1' (u : Fin K) : (B'.st (u.cast hL'.symm)).ddsF.length = if u.val = 0 ∨ u.val = d1 ∨ u.val = d2 then 1 else 0 := by
    let q : Fin B.C.length := ⟨(p0Fin.val + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
    have hQoff : off q = u.val := by
      dsimp [off, q]; have huL : u.val < B.C.length := hCLen.symm ▸ u.isLt
      rw [show (p0Fin.val + u.val) % B.C.length + B.C.length - p0Fin.val = (p0Fin.val + u.val) % B.C.length + B.C.length - p0Fin.val % B.C.length by rw [Nat.mod_eq_of_lt p0Fin.isLt]]
      exact add_mod_sub_cancel B.C.length_pos huL
    have hIff : q ∈ ones ↔ u.val = 0 ∨ u.val = d1 ∨ u.val = d2 := by
      by_cases h0 : u.val = 0
      · have hOff0 : off p0Fin = 0 := by
          change (p0Fin.val + B.C.length - p0Fin.val) % B.C.length = 0
          rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self]
        have hqp : q = p0Fin := (hOffEq q p0Fin).mp (hQoff.trans (h0.trans hOff0.symm))
        rw [hqp, h0]; exact ⟨fun _ => Or.inl rfl, fun _ => hp0M⟩
      · have hne : q ≠ p0Fin := fun h => h0 (by rw [← hQoff, h]; dsimp [off]; rw [show p0Fin.val + B.C.length - p0Fin.val = B.C.length by omega, Nat.mod_self])
        have : q ∈ ones ↔ off q ∈ offs := ⟨fun h => Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hne, h⟩, rfl⟩,
          fun h => by obtain ⟨q', hq', he⟩ := Finset.mem_image.mp h; rw [← (hOffEq q' q).mp he]; exact (Finset.mem_erase.mp hq').2⟩
        rw [this, hQoff, hOffsEq]; simp only [Finset.mem_insert, Finset.mem_singleton, h0, false_or, d1, d2]
        omega
    rw [(hBS' u).2.2.1]; have := hLe1 q
    by_cases hm : q ∈ ones
    · rw [ite_eq_left (hIff.mp hm)]; exact (Finset.mem_filter.mp hm).2
    · rw [ite_eq_right (mt hIff.mpr hm)]
      have hLe := hLe1 q
      have hNe : (B.st q).ddsF.length ≠ 1 := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Nat.eq_zero_of_not_pos fun hp => hNe (Nat.le_antisymm hLe hp)
  have hStepEnds' (i : Fin B'.C.length) (r : Nat) (hr : r < (B'.st i).ddsF.length) :
      (r = 0 → (B'.st i).ddsV[r]'(by rw [(B'.st i).hLen]; omega) = (B'.st i).vL) ∧
      (r + 1 = (B'.st i).ddsF.length → (B'.st i).ddsV[r + 1]'(by rw [(B'.st i).hLen]; omega) = (B'.st i).vR) := by
    have ha := (B'.st i).ddsV_head; have hb := (B'.st i).ddsV_last; have hl := (B'.st i).hLen
    constructor
    · intro h0; subst h0; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha
    · intro h1; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      have hEq : (B'.st i).ddsV.length - 1 = r + 1 := by omega
      exact (by simpa [hEq] using hb)
  have hVL_eq_vR' (i : Fin B'.C.length) (h0 : (B'.st i).ddsF.length = 0) : (B'.st i).vL = (B'.st i).vR := by
    have hl : (B'.st i).ddsV.length = 1 := by rw [(B'.st i).hLen, h0]
    have ha := (B'.st i).ddsV_head; have hb := (B'.st i).ddsV_last
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs =>
      cases xs with | nil => rw [hv] at ha hb; simp at ha hb; exact ha.symm.trans hb | cons _ _ => simp [hv] at hl
  have hMemV0' (i : Fin B'.C.length) (h0 : (B'.st i).ddsF.length = 0) (z : Fin D.m) : z ∈ (B'.st i).ddsV ↔ z = (B'.st i).vL := by
    have ha := (B'.st i).ddsV_head; have hl : (B'.st i).ddsV.length = 1 := by rw [(B'.st i).hLen, h0]
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs =>
      cases xs with | nil => rw [hv] at ha; simp at ha; simp [ha] | cons _ _ => simp [hv] at hl
  have hMemV1' (i : Fin B'.C.length) (h1 : (B'.st i).ddsF.length = 1) (z : Fin D.m) : z ∈ (B'.st i).ddsV ↔ z = (B'.st i).vL ∨ z = (B'.st i).vR := by
    have ha := (B'.st i).ddsV_head; have hb := (B'.st i).ddsV_last; have hl : (B'.st i).ddsV.length = 2 := by rw [(B'.st i).hLen, h1]
    cases hv : (B'.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => simp [hv] at hl | cons y ys =>
      cases ys with | nil => rw [hv] at ha hb; simp at ha hb; simp [ha, hb] | cons _ _ => simp [hv] at hl
  have hConst1 {a b : Nat} (hb : b < K) (hab : a ≤ b)
      (hz : ∀ u, a < u → u ≤ b → ¬(u = 0 ∨ u = d1 ∨ u = d2)) :
      ∀ u (hau : a ≤ u) (hub : u ≤ b), (B'.st ⟨u, by omega⟩).vR = (B'.st ⟨a, by omega⟩).vR := by
    intro u hau hub; induction u with
    | zero =>
      have ha0' : a = 0 := by omega
      exact congrArg (fun k : Fin B'.C.length => (B'.st k).vR) (Fin.ext ha0'.symm)
    | succ m ih =>
      by_cases hA : a = m + 1
      · exact congrArg (fun k : Fin B'.C.length => (B'.st k).vR) (Fin.ext hA.symm)
      have h1 := B'.hVRL ⟨m, by omega⟩
      have hR : finRotate B'.C.length ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])
      rw [hR] at h1
      have h0 : (B'.st ⟨m + 1, by omega⟩).ddsF.length = 0 := by
        have := hLen1' ⟨m + 1, by omega⟩; rw [ite_eq_right (hz (m + 1) (by omega) hub)] at this; exact this
      exact (hVL_eq_vR' ⟨m + 1, by omega⟩ h0).symm.trans (h1.symm.trans (ih (by omega) (by omega)))
  have h0L : (B'.st ⟨0, by omega⟩).ddsF.length = 1 := by
    have := hLen1' ⟨0, hKPos⟩; simpa only [Fin.cast_mk, Or.inl rfl, true_or, ↓reduceIte] using this
  have h1L : (B'.st ⟨d1, by omega⟩).ddsF.length = 1 := by
    have := hLen1' ⟨d1, by omega⟩; simpa only [Fin.cast_mk, or_self, true_or, or_true, ↓reduceIte] using this
  have h2L : (B'.st ⟨d2, by omega⟩).ddsF.length = 1 := by
    have := hLen1' ⟨d2, by omega⟩; simpa only [Fin.cast_mk, or_true, ↓reduceIte] using this
  let z0 := (B'.st ⟨0, by omega⟩).vL; let z1 := (B'.st ⟨0, by omega⟩).vR; let z2 := (B'.st ⟨d1, by omega⟩).vR
  have hD0_dir : dirE ((B'.st ⟨0, by omega⟩).ddsF[0]'(by omega)) = {(B'.C.vertex ⟨0, by omega⟩, z1), (z1, z0), (z0, B'.C.vertex ⟨0, by omega⟩)} := by
    have h := B'.hSddDir ⟨0, by omega⟩ ⟨0, by omega⟩; dsimp only at h
    rw [(hStepEnds' ⟨0, by omega⟩ 0 (by omega)).1 rfl,
        (hStepEnds' ⟨0, by omega⟩ 0 (by omega)).2 (by omega)] at h; exact h
  have hV1L : (B'.st ⟨d1, by omega⟩).vL = z1 := by
    have h := hConst1 (a := 0) (b := d1 - 1) (by omega) (by omega) (fun u h1 h2 => by omega) (d1 - 1) (by omega) le_rfl
    have hR := B'.hVRL ⟨d1 - 1, by omega⟩
    have hFr : finRotate B'.C.length ⟨d1 - 1, by omega⟩ = ⟨d1, by omega⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [show d1 - 1 + 1 = d1 by omega, Nat.mod_eq_of_lt (by omega)])
    rw [hFr] at hR; exact hR.symm.trans h
  have hV2L : (B'.st ⟨d2, by omega⟩).vL = z2 := by
    have h := hConst1 (a := d1) (b := d2 - 1) (by omega) (by omega) (fun u h1 h2 => by omega) (d2 - 1) (by omega) le_rfl
    have hR := B'.hVRL ⟨d2 - 1, by omega⟩
    have hFr : finRotate B'.C.length ⟨d2 - 1, by omega⟩ = ⟨d2, by omega⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [show d2 - 1 + 1 = d2 by omega, Nat.mod_eq_of_lt (by omega)])
    rw [hFr] at hR; exact hR.symm.trans h
  have hV2R : (B'.st ⟨d2, by omega⟩).vR = z0 := by
    have h := hConst1 (a := d2) (b := K - 1) (by omega) (by omega) (fun u h1 h2 => by omega) (K - 1) (by omega) le_rfl
    have hR := B'.hVRL ⟨K - 1, by omega⟩
    have hFr : finRotate B'.C.length ⟨K - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [show K - 1 + 1 = K by omega, hL', Nat.mod_self])
    rw [hFr] at hR; exact h.symm.trans hR
  have hD0M := (B'.st ⟨0, by omega⟩).vL_mem; have hD1M := (B'.st ⟨0, by omega⟩).vR_mem; have hD2M := (B'.st ⟨d1, by omega⟩).vR_mem
  have hz01 : z0 ≠ z1 := fun e => by
    let i0 : Fin B'.C.length := ⟨0, by omega⟩
    have hi0L : (B'.st i0).ddsF.length = 1 := h0L
    have hc := ((B'.st i0).ddsF[0]'(by omega)).card
    rw [(B'.st i0).ddsF_verts 0 (by omega), (hStepEnds' i0 0 (by omega)).1 rfl, (hStepEnds' i0 0 (by omega)).2 (by omega)] at hc
    change ({_, z0, z1} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B'.C.vertex i0, z1, z1} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z1}
    omega
  have hz12 : z1 ≠ z2 := fun e => by
    let i1 : Fin B'.C.length := ⟨d1, by omega⟩
    have hi1L : (B'.st i1).ddsF.length = 1 := h1L
    have hc := ((B'.st i1).ddsF[0]'(by omega)).card
    rw [(B'.st i1).ddsF_verts 0 (by omega), (hStepEnds' i1 0 (by omega)).1 rfl, (hStepEnds' i1 0 (by omega)).2 (by omega), hV1L] at hc
    change ({_, z1, z2} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B'.C.vertex i1, z2, z2} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z2}
    omega
  have hz20 : z2 ≠ z0 := fun e => by
    let i2 : Fin B'.C.length := ⟨d2, by omega⟩
    have hi2L : (B'.st i2).ddsF.length = 1 := h2L
    have hc := ((B'.st i2).ddsF[0]'(by omega)).card
    rw [(B'.st i2).ddsF_verts 0 (by omega), (hStepEnds' i2 0 (by omega)).1 rfl, (hStepEnds' i2 0 (by omega)).2 (by omega), hV2L, hV2R] at hc
    change ({_, z2, z0} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B'.C.vertex i2, z0, z0} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z0}
    omega
  have hZCard3 : ({z0, z1, z2} : Finset (Fin D.m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hz01, hz20.symm, or_self, not_false_eq_true]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, hz12, not_false_eq_true]), Finset.card_singleton]
  have hDeepEq3 : DeepSites D = {z0, z1, z2} :=
    (Finset.eq_of_subset_of_card_le (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [hDeepCard, hZCard3])).symm
  have hfDDDVal : fDDD.val = {z0, z1, z2} :=
    Finset.eq_of_subset_of_card_le (by rw [← hDeepEq3]; exact (mem_dddFaces_iff D fDDD).mp hfDDD)
      (by rw [hZCard3, fDDD.card])
  have hZ01D : (z0, z1) ∈ dirE fDDD := by
    have hNotRev : (z1, z0) ∉ dirE fDDD := fun hr => by
      let i0 : Fin B'.C.length := ⟨0, by omega⟩
      have hi0L : (B'.st i0).ddsF.length = 1 := h0L
      have h0Lt : 0 < (B'.st i0).ddsF.length := by omega
      have hEq := directed_edge_unique D.normalizedCover ((B'.st i0).ddsF[0]'h0Lt) fDDD (z1, z0)
        (by change (z1, z0) ∈ dirE ((B'.st i0).ddsF[0]'h0Lt); rw [hD0_dir]; simp) hr
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((B'.st i0).ddsF_iff _).mp (List.getElem_mem h0Lt))).2).2
      have h3 := (Finset.mem_filter.mp hfDDD).2; rw [hEq] at h2; exact absurd (h2.symm.trans h3) (by decide)
    exact (dirE_either_of_val hfDDDVal).resolve_right hNotRev
  have hfDDDDir : dirE fDDD = {(z0, z1), (z1, z2), (z2, z0)} := dirE_of_val_and_edge hfDDDVal hZ01D
  let a1 := d1; let a2 := d2 - d1; let a3 := K - d2
  let sig := sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3
  have hSigLen : sig.length = K := by simp [sig, sideF1Sig, a1, a2, a3]; omega
  let mkZBij := mkZBij_of_card D hDeepCard
  let zBij := mkZBij z0 z1 z2 hz01 hz12 hz20.symm hD0M hD1M hD2M
  have hMatch (u : Fin K) :
      let stU := B'.st (u.cast hL'.symm)
      let (zU, eU) := sig.getD u.val default
      stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
      stU.ddsF.length = eU.size ∧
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
      have hS1 : (sideF1Sig 0 1 a1) = (1, #[(1, 0)]) :: List.replicate (d1 - 1) (1, #[]) := rfl
      have hS2 : (sideF1Sig 1 2 a2) = (2, #[(2, 1)]) :: List.replicate (d2 - d1 - 1) (2, #[]) := rfl
      have hS3 : (sideF1Sig 2 0 a3) = (0, #[(0, 2)]) :: List.replicate (K - d2 - 1) (0, #[]) := rfl
      have hConsRep {α : Type} (hd : α) (tl : α) (m n : Nat) (h1 : n < (hd :: List.replicate m tl).length) (hn : 0 < n) :
          (hd :: List.replicate m tl)[n]'h1 = tl := by
        cases n with | zero => omega | succ k => simp only [List.getElem_cons_succ, List.getElem_replicate]
      change (sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3)[u.val]'(by
        change u.val < sig.length; rw [hSigLen]; exact u.isLt) = _
      by_cases c0 : u.val = 0
      · rw [ite_eq_left c0, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_left (by rw [hL1']; omega)]
        simp only [c0, hS1, List.getElem_cons_zero]
      · rw [ite_eq_right c0]
        by_cases c1 : u.val < d1
        · rw [ite_eq_left c1, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_left (by rw [hL1']; exact c1)]
          simp only [hS1]; exact hConsRep _ _ _ _ _ (by omega)
        · rw [ite_eq_right c1]
          by_cases c2 : u.val = d1
          · rw [ite_eq_left c2, List.getElem_append_left (by rw [hL2']; omega), List.getElem_append_right (by rw [hL1']; omega)]
            simp only [hL1', c2, Nat.sub_self, hS2, List.getElem_cons_zero]
          · rw [ite_eq_right c2]
            by_cases c3 : u.val < d2
            · rw [ite_eq_left c3, List.getElem_append_left (by rw [hL2']; exact c3), List.getElem_append_right (by rw [hL1']; omega)]
              simp only [hL1', hS2]; exact hConsRep _ _ _ _ _ (by omega)
            · rw [ite_eq_right c3]
              by_cases c4 : u.val = d2
              · rw [ite_eq_left c4, List.getElem_append_right (by rw [hL2']; omega)]
                simp only [hL2', c4, Nat.sub_self, hS3, List.getElem_cons_zero]
              · rw [ite_eq_right c4, List.getElem_append_right (by rw [hL2']; omega)]
                simp only [hL2', hS3]; exact hConsRep _ _ _ _ _ (by omega)
    rw [hG]; have hLu := hLen1' u
    by_cases c0 : u.val = 0
    · have hu' : u = ⟨0, hKPos⟩ := Fin.ext c0; subst hu'
      let i0 : Fin B'.C.length := ⟨0, by omega⟩
      have hi0L : (B'.st i0).ddsF.length = 1 := h0L
      simp only [↓reduceIte]
      exact ⟨rfl, hi0L, fun j hj => by
        have hj' : j < (B'.st i0).ddsF.length := hj
        have hj0 : j = 0 := by omega
        subst hj0; exact ⟨(hStepEnds' i0 0 (by omega)).2 (by omega), (hStepEnds' i0 0 (by omega)).1 rfl⟩⟩
    · simp only [c0, ↓reduceIte]
      by_cases c1 : u.val < d1
      · simp only [c1, ↓reduceIte]; have hV := hConst1 (a := 0) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl
        simp only [c0, show u.val ≠ d1 by omega, show u.val ≠ d2 by omega, or_self, ↓reduceIte] at hLu
        exact ⟨hV, hLu, fun j hj => by omega⟩
      · simp only [c1, ↓reduceIte]
        by_cases c2 : u.val = d1
        · have hd1K : d1 < K := hdOrd.2.1.trans hdOrd.2.2
          have hu' : u = ⟨d1, hd1K⟩ := Fin.ext c2; subst hu'
          let i1 : Fin B'.C.length := ⟨d1, by omega⟩
          have hi1L : (B'.st i1).ddsF.length = 1 := h1L
          rw [ite_eq_left rfl]
          exact ⟨rfl, hi1L, fun j hj => by
            have hj' : j < (B'.st i1).ddsF.length := hj
            have hj0 : j = 0 := by omega
            subst hj0; exact ⟨(hStepEnds' i1 0 (by omega)).2 (by omega), ((hStepEnds' i1 0 (by omega)).1 rfl).trans hV1L⟩⟩
        · simp only [c2, ↓reduceIte]
          by_cases c3 : u.val < d2
          · simp only [c3, ↓reduceIte]; have hV := hConst1 (a := d1) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl
            simp only [c0, c2, show u.val ≠ d2 by omega, or_self, ↓reduceIte] at hLu
            exact ⟨hV, hLu, fun j hj => by omega⟩
          · simp only [c3, ↓reduceIte]
            by_cases c4 : u.val = d2
            · have hd2K : d2 < K := hdOrd.2.2
              have hu' : u = ⟨d2, hd2K⟩ := Fin.ext c4; subst hu'
              let i2 : Fin B'.C.length := ⟨d2, by omega⟩
              have hi2L : (B'.st i2).ddsF.length = 1 := h2L
              rw [ite_eq_left rfl]
              exact ⟨hV2R, hi2L, fun j hj => by
                have hj' : j < (B'.st i2).ddsF.length := hj
                have hj0 : j = 0 := by omega
                subst hj0; exact ⟨((hStepEnds' i2 0 (by omega)).2 (by omega)).trans hV2R, ((hStepEnds' i2 0 (by omega)).1 rfl).trans hV2L⟩⟩
            · simp only [c4, ↓reduceIte]; have hV := hConst1 (a := d2) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl
              simp only [c0, c2, c4, or_self, ↓reduceIte] at hLu
              exact ⟨hV.trans hV2R, hLu, fun j hj => by omega⟩
  have hCards := d3_f1_range_cards hdOrd.1 hdOrd.2.1 hdOrd.2.2
  have hShC (k : Fin 3) : shellNeighborDegree D (zBij k).val =
      ((Finset.univ : Finset (Fin K)).filter fun u => (zBij k).val ∈ (B'.st (u.cast hL'.symm)).ddsV).card := by
    unfold shellNeighborDegree
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deep_shell_neighbors_eq_ddsV_image D hT hm30 B'.C B'.hImgDS B'.st B'.hNext B'.hPrev (zBij k).property,
        Finset.card_image_of_injective _ B'.C.vertex_injective]
    exact Finset.card_bij (fun i _ => i.cast hL') (fun i hi => by simpa using hi)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun u hu => ⟨u.cast hL'.symm, by simpa using hu, rfl⟩)
  have hMemF1 (u : Fin K) :
      ((z0 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ u.val = 0 ∨ d2 ≤ u.val) ∧
      ((z1 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ u.val ≤ d1) ∧
      ((z2 ∈ (B'.st (u.cast hL'.symm)).ddsV) ↔ d1 ≤ u.val ∧ u.val ≤ d2) := by
    have hLu := hLen1' u
    by_cases c0 : u.val = 0
    · have huEq : u.cast hL'.symm = ⟨0, by omega⟩ := Fin.ext c0
      rw [huEq, c0, hMemV1' _ h0L, hMemV1' _ h0L, hMemV1' _ h0L]
      simp only [true_or, iff_true, Nat.zero_le, show ¬(d1 ≤ 0) by omega, false_and, iff_false]
      exact ⟨Or.inl rfl, Or.inr rfl, fun h => h.elim (fun e => hz20 e) (fun e => hz12 e.symm)⟩
    · by_cases c1 : u.val < d1
      · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa only [c0, show u.val ≠ d1 by omega, show u.val ≠ d2 by omega, or_self, ↓reduceIte] using hLu
        rw [hMemV0' _ hl0, hMemV0' _ hl0, hMemV0' _ hl0, hVL_eq_vR' _ hl0]
        have hV : (B'.st (u.cast hL'.symm)).vR = z1 := hConst1 (a := 0) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl
        rw [hV]
        exact ⟨⟨fun e => (hz01 e).elim, fun h => by omega⟩, ⟨fun _ => c1.le, fun _ => rfl⟩, ⟨fun e => (hz12 e.symm).elim, fun h => by omega⟩⟩
      · by_cases c2 : u.val = d1
        · have huEq : u.cast hL'.symm = ⟨d1, by omega⟩ := Fin.ext c2
          rw [huEq, c2, hMemV1' _ h1L, hMemV1' _ h1L, hMemV1' _ h1L, hV1L]
          exact ⟨⟨fun h => (h.elim hz01 (fun e => hz20 e.symm)).elim, fun h => by omega⟩,
                 ⟨fun _ => le_rfl, fun _ => Or.inl rfl⟩,
                 ⟨fun _ => ⟨le_rfl, by omega⟩, fun _ => Or.inr rfl⟩⟩
        · by_cases c3 : u.val < d2
          · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa only [c0, c2, show u.val ≠ d2 by omega, or_self, ↓reduceIte] using hLu
            rw [hMemV0' _ hl0, hMemV0' _ hl0, hMemV0' _ hl0, hVL_eq_vR' _ hl0]
            have hV : (B'.st (u.cast hL'.symm)).vR = z2 := hConst1 (a := d1) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl
            rw [hV]
            exact ⟨⟨fun e => (hz20 e.symm).elim, fun h => by omega⟩, ⟨fun e => (hz12 e).elim, fun h => by omega⟩, ⟨fun _ => ⟨by omega, c3.le⟩, fun _ => rfl⟩⟩
          · by_cases c4 : u.val = d2
            · have huEq : u.cast hL'.symm = ⟨d2, by omega⟩ := Fin.ext c4
              rw [huEq, c4, hMemV1' _ h2L, hMemV1' _ h2L, hMemV1' _ h2L, hV2L, hV2R]
              exact ⟨⟨fun _ => Or.inr le_rfl, fun _ => Or.inr rfl⟩,
                     ⟨fun h => (h.elim hz12 (fun e => hz01 e.symm)).elim, fun h => by omega⟩,
                     ⟨fun _ => ⟨by omega, le_rfl⟩, fun _ => Or.inl rfl⟩⟩
            · have hl0 : (B'.st (u.cast hL'.symm)).ddsF.length = 0 := by simpa only [c0, c2, c4, or_self, ↓reduceIte] using hLu
              rw [hMemV0' _ hl0, hMemV0' _ hl0, hMemV0' _ hl0, hVL_eq_vR' _ hl0]
              have hV : (B'.st (u.cast hL'.symm)).vR = z0 := (hConst1 (a := d2) (b := u.val) u.isLt (by omega) (fun x h1 h2 => by omega) u.val (by omega) le_rfl).trans hV2R
              rw [hV]
              exact ⟨⟨fun _ => Or.inr (by omega), fun _ => rfl⟩, ⟨fun e => (hz01 e.symm).elim, fun h => by omega⟩, ⟨fun e => (hz20 e).elim, fun h => by omega⟩⟩
  have hDegEq (z : Fin D.m) (hz : z ∈ DeepSites D) : siteDegree D z = deepDegree D z + shellNeighborDegree D z := by
    unfold siteDegree deepDegree shellNeighborDegree
    have hS' : neighbors D.center z ⊆ D.interiorSites := fun w hw =>
      (site_trichotomy D w).elim (fun hb => (not_adj_bnd_deep' D hz hb (mem_neighbors.mp hw)).elim)
        (fun hs => hs.elim (fun h => ShellSites_subset_interior D h) (fun h => DeepSites_subset_interior D h))
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D).symm)),
        ← Finset.inter_union_distrib_left, Finset.union_comm, shell_union_deep_eq_interior D, Finset.inter_eq_left.mpr hS']
  have hD1E : siteDegree D z1 = a1 + 3 := by
    have h1 := hDegEq z1 hD1M; rw [hDD2 z1 hD1M, show shellNeighborDegree D z1 = d1 + 1 by
      have hC := hShC 1; change shellNeighborDegree D z1 = _ at hC; rw [hC, ← hCards.1]
      exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).2.1.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).2.1.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
  have hD2E : siteDegree D z2 = a2 + 3 := by
    have h1 := hDegEq z2 hD2M; rw [hDD2 z2 hD2M, show shellNeighborDegree D z2 = d2 - d1 + 1 by
      have hC := hShC 2; change shellNeighborDegree D z2 = _ at hC; rw [hC, ← hCards.2.1]
      exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).2.2.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).2.2.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
  have hD0E : siteDegree D z0 = a3 + 3 := by
    have h1 := hDegEq z0 hD0M; rw [hDD2 z0 hD0M, show shellNeighborDegree D z0 = K - d2 + 1 by
      have hC := hShC 0; change shellNeighborDegree D z0 = _ at hC; rw [hC, ← hCards.2.2]
      exact Finset.card_bij (fun u _ => u.val) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (hMemF1 u).1.mp (Finset.mem_filter.mp hu).2⟩) (fun _ _ _ _ h => Fin.ext h) (fun t ht => ⟨⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMemF1 _).1.mpr (Finset.mem_filter.mp ht).2⟩, rfl⟩)] at h1; omega
  have hSigIn : sig ∈ enumD3F1CoreSig K dMin dMax := by
    unfold enumD3F1CoreSig
    have hB1 := hDegBnd z1 hD1M; have hB2 := hDegBnd z2 hD2M; have hB0 := hDegBnd z0 hD0M
    exact List.mem_flatMap.mpr ⟨a1, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨a2, List.mem_range.mpr (by omega), by
        simp only [show 1 ≤ a1 ∧ 1 ≤ a2 ∧ a1 + a2 < K by omega, decide_true, Bool.and_self, ↓reduceIte,
          show K - a1 - a2 = a3 by omega,
          show a1 + 3 = siteDegree D z1 by omega, show a2 + 3 = siteDegree D z2 by omega, show a3 + 3 = siteDegree D z0 by omega,
          hB1.1, hB1.2, hB2.1, hB2.2, hB0.1, hB0.2, List.mem_singleton, sig]⟩⟩
  exact ⟨B', hL', (s0 + p0Fin.val) % K, zBij, sig, hSigLen,
    fun u => (hRotRing p0Fin.val u).trans (hBV' u).symm, hMatch,
    Or.inr ⟨hF1, hSigIn, fDDD, hfDDD, hfDDDDir⟩⟩

private lemma d3_f0_step_ord {L : Nat} (hL : 0 < L)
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
  have h3q : r3 = [q0, q1, q2, q3][(shR + 3) % 4]'(by simp; exact Nat.mod_lt _ (by decide)) :=
    hSh 3 (by decide)
  have h1q := hSh m1 h1; have h2q := hSh m2 h2
  change off ([r0, r1, r2, r3][m1]'(by simp; exact h1)).1 < off ([r0, r1, r2, r3][m2]'(by simp; exact h2)).1 ∨ _
  rw [h1q, h2q]
  have hM0 (q : Fin L × Nat) (hM : r0.1.val ≤ q.1.val) : off q.1 = q.1.val - r0.1.val := by
    dsimp [off]; rw [show q.1.val + L - r0.1.val = (q.1.val - r0.1.val) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hM1 (q : Fin L × Nat) (hM : q.1.val < r0.1.val) : off q.1 = q.1.val + L - r0.1.val :=
    Nat.mod_eq_of_lt (by omega)
  have hExf (k : Nat) (hk1 : k ≤ shR + 3 - 4) (hsh : 4 ≤ shR + 3)
      (he2 : ([q0, q1, q2, q3][k]'(by simp; omega)).1 = r0.1) : False := by
    have hm3 := hMonoQ k (shR + 3 - 4) (by omega) (by omega) hk1
    have hm30 := hMonoQ (shR + 3 - 4) shR (by omega) hShLt (by omega)
    dsimp only at hm3 hm30
    rw [← h0q] at hm30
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
    rcases hm0 with hl0 | ⟨he0, _⟩
    · rcases hm1 with hl1 | ⟨he1, hle1⟩
      · rw [hM0 _ hl0.le, hM0 _ (hl0.trans hl1).le]; exact Or.inl (by omega)
      · rw [he1]; exact Or.inr ⟨rfl, hle1⟩
    · rcases hm1 with hl1 | ⟨he1, hle1⟩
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

private lemma d3_f0_dds_quad (D : C30) (hd3 : deepCount D = 3)
    {K : Nat} (hKPos : 0 < K) (B : D3BaseCycle D hd3) (B' : D3BaseCycle D hd3) (hL' : B'.C.length = K)
    (z0 z1 z2 : Fin D.m) (p1 p2 p3 : Nat) (hp12 : p1 < p2) (hp23 : p2 ≤ p3) (hp3pos : 0 < p3) (hp3Lt : p3 < K)
    (hLenAt : ∀ u : Fin K, (B'.st (u.cast hL'.symm)).ddsF.length =
      (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
      (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0))
    (i0 i1 i2 i3 : Fin B.C.length) (r0 r1 r2 r3 : Nat)
    (hpr0 : ∃ hr : r0 < (B.st i0).ddsF.length, z0 = (B.st i0).ddsV[r0]'(by rw [(B.st i0).hLen]; omega) ∧ z1 = (B.st i0).ddsV[r0 + 1]'(by rw [(B.st i0).hLen]; omega))
    (hpr1 : ∃ hr : r1 < (B.st i1).ddsF.length, z1 = (B.st i1).ddsV[r1]'(by rw [(B.st i1).hLen]; omega) ∧ z2 = (B.st i1).ddsV[r1 + 1]'(by rw [(B.st i1).hLen]; omega))
    (hpr2 : ∃ hr : r2 < (B.st i2).ddsF.length, z2 = (B.st i2).ddsV[r2]'(by rw [(B.st i2).hLen]; omega) ∧ z1 = (B.st i2).ddsV[r2 + 1]'(by rw [(B.st i2).hLen]; omega))
    (hpr3 : ∃ hr : r3 < (B.st i3).ddsF.length, z1 = (B.st i3).ddsV[r3]'(by rw [(B.st i3).hLen]; omega) ∧ z0 = (B.st i3).ddsV[r3 + 1]'(by rw [(B.st i3).hLen]; omega))
    (hS0 : (B'.st ⟨0, by omega⟩).ddsF = (B.st i0).ddsF ∧ (B'.st ⟨0, by omega⟩).ddsV = (B.st i0).ddsV)
    (hS1 : (B'.st ⟨p1, by omega⟩).ddsF = (B.st i1).ddsF ∧ (B'.st ⟨p1, by omega⟩).ddsV = (B.st i1).ddsV)
    (hS2 : (B'.st ⟨p2, by omega⟩).ddsF = (B.st i2).ddsF ∧ (B'.st ⟨p2, by omega⟩).ddsV = (B.st i2).ddsV)
    (hS3 : (B'.st ⟨p3, by omega⟩).ddsF = (B.st i3).ddsF ∧ (B'.st ⟨p3, by omega⟩).ddsV = (B.st i3).ddsV)
    (hp1_eq0 : p1 = 0 → r0 < r1) (hp2_eq3 : p2 = p3 → r2 < r3) :
    ((B'.st ⟨0, by omega⟩).ddsV[0]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨0, hKPos⟩; dsimp only at h; rw [ite_eq_left rfl] at h; change 0 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; omega) = z0 ∧
     (B'.st ⟨0, by omega⟩).ddsV[1]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨0, hKPos⟩; dsimp only at h; rw [ite_eq_left rfl] at h; change 1 < (B'.st (Fin.cast hL'.symm ⟨0, hKPos⟩)).ddsF.length + 1; omega) = z1) ∧
    ((B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0)]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p1, by omega⟩; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
     (B'.st ⟨p1, by omega⟩).ddsV[(if p1 = 0 then 1 else 0) + 1]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p1, by omega⟩; change _ < (B'.st (Fin.cast hL'.symm ⟨p1, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z2) ∧
    ((B'.st ⟨p2, by omega⟩).ddsV[0]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p2, by omega⟩; change 0 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; omega) = z2 ∧
     (B'.st ⟨p2, by omega⟩).ddsV[1]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p2, by omega⟩; change 1 < (B'.st (Fin.cast hL'.symm ⟨p2, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1) ∧
    ((B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0)]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p3, by omega⟩; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z1 ∧
     (B'.st ⟨p3, by omega⟩).ddsV[(if p2 = p3 then 1 else 0) + 1]'(by rw [(B'.st _).hLen]; have h := hLenAt ⟨p3, by omega⟩; change _ < (B'.st (Fin.cast hL'.symm ⟨p3, by omega⟩)).ddsF.length + 1; rw [h]; dsimp only; split_ifs <;> omega) = z0) := by
  have hLen0 : (B'.st ⟨0, by omega⟩).ddsF.length = if p1 = 0 then 2 else 1 := by
    have h := hLenAt ⟨0, hKPos⟩; dsimp only at h
    rw [ite_eq_left rfl, ite_eq_right (by omega : (0 : Nat) ≠ p2), ite_eq_right (by omega : (0 : Nat) ≠ p3)] at h
    by_cases hp : p1 = 0
    · rw [ite_eq_left hp]; rw [ite_eq_left hp.symm] at h; exact h
    · rw [ite_eq_right hp]; rw [ite_eq_right (Ne.symm hp)] at h; exact h
  have hLen1 : (B'.st ⟨p1, by omega⟩).ddsF.length = if p1 = 0 then 2 else 1 := by
    have h := hLenAt ⟨p1, by omega⟩; dsimp only at h
    rw [ite_eq_left rfl, ite_eq_right (by omega : p1 ≠ p2), ite_eq_right (by omega : p1 ≠ p3)] at h
    by_cases hp : p1 = 0
    · rw [ite_eq_left hp] at h ⊢; exact h
    · rw [ite_eq_right hp] at h ⊢; exact h
  have hLen2 : (B'.st ⟨p2, by omega⟩).ddsF.length = if p2 = p3 then 2 else 1 := by
    have h := hLenAt ⟨p2, by omega⟩; dsimp only at h
    rw [ite_eq_right (by omega : p2 ≠ 0), ite_eq_right (by omega : p2 ≠ p1), ite_eq_left rfl] at h
    by_cases hp : p2 = p3
    · rw [ite_eq_left hp] at h ⊢; exact h
    · rw [ite_eq_right hp] at h ⊢; exact h
  have hLen3 : (B'.st ⟨p3, by omega⟩).ddsF.length = if p2 = p3 then 2 else 1 := by
    have h := hLenAt ⟨p3, by omega⟩; dsimp only at h
    rw [ite_eq_right (by omega : p3 ≠ 0), ite_eq_right (by omega : p3 ≠ p1), ite_eq_left rfl] at h
    by_cases hp : p2 = p3
    · rw [ite_eq_left hp]; rw [ite_eq_left hp.symm] at h; exact h
    · rw [ite_eq_right hp]; rw [ite_eq_right (Ne.symm hp)] at h; exact h
  have hF0L : (B.st i0).ddsF.length = if p1 = 0 then 2 else 1 := (congrArg List.length hS0.1).symm.trans hLen0
  have hF1L : (B.st i1).ddsF.length = if p1 = 0 then 2 else 1 := (congrArg List.length hS1.1).symm.trans hLen1
  have hF2L : (B.st i2).ddsF.length = if p2 = p3 then 2 else 1 := (congrArg List.length hS2.1).symm.trans hLen2
  have hF3L : (B.st i3).ddsF.length = if p2 = p3 then 2 else 1 := (congrArg List.length hS3.1).symm.trans hLen3
  have hR0 : r0 = 0 := by
    have h0 := hpr0.1; have h1 := hpr1.1
    by_cases hp : p1 = 0
    · have := hp1_eq0 hp; rw [ite_eq_left hp] at hF0L hF1L; omega
    · rw [ite_eq_right hp] at hF0L; omega
  have hR1 : r1 = if p1 = 0 then 1 else 0 := by
    have h0 := hpr0.1; have h1 := hpr1.1
    by_cases hp : p1 = 0
    · have := hp1_eq0 hp; rw [ite_eq_left hp] at hF0L hF1L ⊢; omega
    · rw [ite_eq_right hp] at hF1L ⊢; omega
  have hR2 : r2 = 0 := by
    have h2 := hpr2.1; have h3 := hpr3.1
    by_cases hp : p2 = p3
    · have := hp2_eq3 hp; rw [ite_eq_left hp] at hF2L hF3L; omega
    · rw [ite_eq_right hp] at hF2L; omega
  have hR3 : r3 = if p2 = p3 then 1 else 0 := by
    have h2 := hpr2.1; have h3 := hpr3.1
    by_cases hp : p2 = p3
    · have := hp2_eq3 hp; rw [ite_eq_left hp] at hF2L hF3L ⊢; omega
    · rw [ite_eq_right hp] at hF3L ⊢; omega
  have hP0 : ∀ (x : Nat) (hx : x = r0), (B.st i0).ddsV[x]'(by rw [(B.st i0).hLen]; have := hpr0.1; omega) = z0 ∧
      (B.st i0).ddsV[x + 1]'(by rw [(B.st i0).hLen]; have := hpr0.1; omega) = z1 := by
    rintro _ rfl; exact ⟨hpr0.2.1.symm, hpr0.2.2.symm⟩
  have hP1 : ∀ (x : Nat) (hx : x = r1), (B.st i1).ddsV[x]'(by rw [(B.st i1).hLen]; have := hpr1.1; omega) = z1 ∧
      (B.st i1).ddsV[x + 1]'(by rw [(B.st i1).hLen]; have := hpr1.1; omega) = z2 := by
    rintro _ rfl; exact ⟨hpr1.2.1.symm, hpr1.2.2.symm⟩
  have hP2 : ∀ (x : Nat) (hx : x = r2), (B.st i2).ddsV[x]'(by rw [(B.st i2).hLen]; have := hpr2.1; omega) = z2 ∧
      (B.st i2).ddsV[x + 1]'(by rw [(B.st i2).hLen]; have := hpr2.1; omega) = z1 := by
    rintro _ rfl; exact ⟨hpr2.2.1.symm, hpr2.2.2.symm⟩
  have hP3 : ∀ (x : Nat) (hx : x = r3), (B.st i3).ddsV[x]'(by rw [(B.st i3).hLen]; have := hpr3.1; omega) = z1 ∧
      (B.st i3).ddsV[x + 1]'(by rw [(B.st i3).hLen]; have := hpr3.1; omega) = z0 := by
    rintro _ rfl; exact ⟨hpr3.2.1.symm, hpr3.2.2.symm⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [hS0.2]; exact (hP0 0 hR0.symm).1
  · simp only [hS0.2]; exact (hP0 0 hR0.symm).2
  · simp only [hS1.2]; exact (hP1 _ hR1.symm).1
  · simp only [hS1.2]; exact (hP1 _ hR1.symm).2
  · simp only [hS2.2]; exact (hP2 0 hR2.symm).1
  · simp only [hS2.2]; exact (hP2 0 hR2.symm).2
  · simp only [hS3.2]; exact (hP3 _ hR3.symm).1
  · simp only [hS3.2]; exact (hP3 _ hR3.symm).2

private theorem d3_c1_zero_f0_sig (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    {K dMin dMax : Nat} (hK : shellCount D = K)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax)
    (B : D3BaseCycle D hd3) (hCLen : B.C.length = K) (hKPos : 0 < K) (s0 : Nat)
    (hDeepCard : (DeepSites D).card = 3)
    (hDeepDegEq : ∀ z ∈ DeepSites D, deepDegree D z = ((DeepSites D).filter fun w => w ≠ z ∧ VoronoiAdjacent D.center z w).card)
    (hRotRing : ∀ (p0 : Nat) (u : Fin K), canonicalDihedralRing D hT ha0 hK ((s0 + p0) % K) false u =
      B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩)
    (mkShifted : ∀ p0 : Nat, ∃ B' : D3BaseCycle D hd3, ∃ hL' : B'.C.length = K,
      (∀ u : Fin K, B'.C.vertex (u.cast hL'.symm) = B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∧
      (∀ u : Fin K, (B'.st (u.cast hL'.symm)).vR = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vR ∧
        (B'.st (u.cast hL'.symm)).vL = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL ∧
        (B'.st (u.cast hL'.symm)).ddsF = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF ∧
        (B'.st (u.cast hL'.symm)).ddsV = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsV))
    (hStepEnds : ∀ (i : Fin B.C.length) (r : Nat) (hr : r < (B.st i).ddsF.length),
      (r = 0 → (B.st i).ddsV[r]'(by rw [(B.st i).hLen]; omega) = (B.st i).vL) ∧
      (r + 1 = (B.st i).ddsF.length → (B.st i).ddsV[r + 1]'(by rw [(B.st i).hLen]; omega) = (B.st i).vR))
    (hVL_eq_vR : ∀ (i : Fin B.C.length), (B.st i).ddsF.length = 0 → (B.st i).vL = (B.st i).vR)
    (hF0 : (dddFaces D).card = 0) :
    ∃ (B' : D3BaseCycle D hd3) (hL' : B'.C.length = K) (s0' : Nat)
      (zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}) (sig : D3CoreSig),
      sig.length = K ∧
      (∀ u : Fin K, canonicalDihedralRing D hT ha0 hK s0' false u = B'.C.vertex (u.cast hL'.symm)) ∧
      (∀ u : Fin K,
        let stU := B'.st (u.cast hL'.symm)
        let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) ∧
      (((dddFaces D).card = 0 ∧ sig ∈ enumD3F0CoreSig K dMin dMax) ∨
       ((dddFaces D).card = 1 ∧ sig ∈ enumD3F1CoreSig K dMin dMax ∧
        ∃ f : D.Face, f ∈ dddFaces D ∧ dirE f = {((zBij 0).val, (zBij 1).val), ((zBij 1).val, (zBij 2).val), ((zBij 2).val, (zBij 0).val)})) := by
  let mkZBij := mkZBij_of_card D hDeepCard
  have hSum4 : (∑ i : Fin B.C.length, (B.st i).ddsF.length) = 4 := by rw [B.hSumDds]; have := B.hEulerD; omega
  have hE2 : (deepVoronoiEdges D).card = 2 := by
    have h := (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1; rw [hd3, hF0] at h; omega
  obtain ⟨eA, eB, heNe, hEdgesEq⟩ := Finset.card_eq_two.mp hE2
  have hEdgeP (e : Finset (Fin D.m)) (he : e ∈ deepVoronoiEdges D) :
      ∃ x y : Fin D.m, x ≠ y ∧ x ∈ DeepSites D ∧ y ∈ DeepSites D ∧ e = {x, y} := by
    obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp ((mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1
    exact ⟨x, y, ((pair_mem_voronoiEdges_iff D.center x y).mp (Finset.mem_filter.mp he).1).1,
      (Finset.mem_filter.mp he).2 (by simp), (Finset.mem_filter.mp he).2 (by simp), rfl⟩
  obtain ⟨a1, a2, haNe, ha1D, ha2D, heA⟩ := hEdgeP eA (by rw [hEdgesEq]; simp)
  obtain ⟨b1, b2, hbNe, hb1D, hb2D, heB⟩ := hEdgeP eB (by rw [hEdgesEq]; simp)
  have hPath : ∃ z0 z1 z2 : Fin D.m, z0 ≠ z1 ∧ z1 ≠ z2 ∧ z0 ≠ z2 ∧
      DeepSites D = {z0, z1, z2} ∧ deepVoronoiEdges D = {{z0, z1}, {z1, z2}} := by
    have hIU := Finset.card_union_add_card_inter eA eB
    have hUn : (eA ∪ eB).card ≤ 3 := (Finset.card_le_card (Finset.union_subset
      (by rw [heA]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by rw [heB]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))).trans hDeepCard.le
    rw [show eA.card = 2 by rw [heA, Finset.card_pair haNe], show eB.card = 2 by rw [heB, Finset.card_pair hbNe]] at hIU
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (eA ∩ eB).card)
    have hOther (x y : Fin D.m) (hxy : x ≠ y) (hz : z1 ∈ ({x, y} : Finset _)) : ∃ w, w ≠ z1 ∧ ({x, y} : Finset _) = {w, z1} := by
      simp at hz; rcases hz with rfl | rfl; exact ⟨y, hxy.symm, Finset.pair_comm z1 y⟩; exact ⟨x, hxy, rfl⟩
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
      · rintro ⟨hw, hwne, ha⟩
        rcases hw with rfl | rfl | hw2
        · exact (hwne rfl).elim
        · rfl
        · exfalso; rw [hw2] at ha
          exact hNot02 (Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center z0 z2).mpr ha, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩)
      · intro hw; rw [hw]
        have hM : ({z0, z1} : Finset _) ∈ deepVoronoiEdges D := by rw [hEDEq]; simp
        exact ⟨Or.inr (Or.inl rfl), hz01.symm, (pair_mem_voronoiEdges_iff D.center z0 z1).mp (Finset.mem_filter.mp hM).1⟩
    rw [this, Finset.card_singleton]
  have hDD12 : deepDegree D z2 = 1 := by
    rw [hDeepDegEq z2 hz2D]
    have : (DeepSites D).filter (fun w => w ≠ z2 ∧ VoronoiAdjacent D.center z2 w) = {z1} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton, hDeepEq, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwne, ha⟩
        rcases hw with hw0 | rfl | rfl
        · exfalso; rw [hw0] at ha
          exact hNot02 (Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center z0 z2).mpr ha.symm, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩)
        · rfl
        · exact (hwne rfl).elim
      · intro hw; rw [hw]
        have hM : ({z1, z2} : Finset _) ∈ deepVoronoiEdges D := by rw [hEDEq]; simp
        exact ⟨Or.inr (Or.inl rfl), hz12, ((pair_mem_voronoiEdges_iff D.center z1 z2).mp (Finset.mem_filter.mp hM).1).symm⟩
    rw [this, Finset.card_singleton]
  have hDD21 : deepDegree D z1 = 2 := by
    rw [hDeepDegEq z1 hz1D]
    have : (DeepSites D).filter (fun w => w ≠ z1 ∧ VoronoiAdjacent D.center z1 w) = {z0, z2} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hDeepEq]
      constructor
      · rintro ⟨hw, hwne, _⟩
        exact hw.elim Or.inl (fun h => h.elim (fun e => (hwne e).elim) Or.inr)
      · intro hw; rcases hw with hw0 | hw2
        · rw [hw0]; have hM : ({z0, z1} : Finset _) ∈ deepVoronoiEdges D := by rw [hEDEq]; simp
          exact ⟨Or.inl rfl, hz01, ((pair_mem_voronoiEdges_iff D.center z0 z1).mp (Finset.mem_filter.mp hM).1).symm⟩
        · rw [hw2]; have hM : ({z1, z2} : Finset _) ∈ deepVoronoiEdges D := by rw [hEDEq]; simp
          exact ⟨Or.inr (Or.inr rfl), hz12.symm, (pair_mem_voronoiEdges_iff D.center z1 z2).mp (Finset.mem_filter.mp hM).1⟩
    rw [this, Finset.card_pair hz02]
  -- Flatten the 4 `dds` transitions along `B.C`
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
          some ((⟨k, hk⟩ : Fin B.C.length), r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = rs.length := by
      intro rs hrs; induction rs with | nil => rfl | cons r rr ih => simp [hrs r List.mem_cons_self, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
    rw [hAux _ (fun r hr => List.mem_range.mp hr), List.length_range]
  have hItemsLen : items.length = 4 := by
    have hFL : ∀ ks : List Nat, (ks.flatMap flatV).length = (ks.map (fun k => (flatV k).length)).sum := fun ks => by
      induction ks with | nil => rfl | cons k ks ih => simp [List.flatMap_cons, ih]
    have hSum : ((List.range B.C.length).map fun k => (flatV k).length).sum = ∑ i : Fin B.C.length, (B.st i).ddsF.length := by
      rw [list_range_sum_eq_finset_sum]
      exact Finset.sum_congr rfl fun i _ => hFlatL i.val i.isLt
    rw [show items = _ from rfl, hFL, hSum, hSum4]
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
  have hStepVal (a b : Fin D.m) (h : ({a, b} : Finset _) = {z0, z1} ∨ ({a, b} : Finset _) = {z1, z2}) :
      (a = z0 ∧ b = z1) ∨ (a = z1 ∧ b = z0) ∨ (a = z1 ∧ b = z2) ∨ (a = z2 ∧ b = z1) := by
    rcases h with h1 | h2
    · have ha : a = z0 ∨ a = z1 := by have hm : a ∈ ({a, b} : Finset _) := by simp
                                      rw [h1] at hm; simpa using hm
      have hb : b = z0 ∨ b = z1 := by have hm : b ∈ ({a, b} : Finset _) := by simp
                                      rw [h1] at hm; simpa using hm
      have hne : a ≠ b := fun e => by subst e; have := congrArg Finset.card h1; simp [Finset.card_pair hz01] at this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact (hne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have ha : a = z1 ∨ a = z2 := by have hm : a ∈ ({a, b} : Finset _) := by simp
                                      rw [h2] at hm; simpa using hm
      have hb : b = z1 ∨ b = z2 := by have hm : b ∈ ({a, b} : Finset _) := by simp
                                      rw [h2] at hm; simpa using hm
      have hne : a ≠ b := fun e => by subst e; have := congrArg Finset.card h2; simp [Finset.card_pair hz12] at this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact (hne rfl).elim | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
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
    rw [hEDEq] at hIn; exact hStepVal u v (by simpa using hIn)
  have hFlatAt (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length) :
      (flatV k)[r]'(by rw [hFlatL k hk]; exact hr) = (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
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
            induction rs with | nil => rfl | cons x xs ihs => simp [hrs x List.mem_cons_self, ihs (fun y hy => hrs y (List.mem_cons_of_mem _ hy))]
          rw [hA _ (fun x hx => by have := List.mem_range.mp hx; omega), List.length_range]
        by_cases hlt : r < m
        · rw [List.getElem?_append_left (by omega)]; exact ih r hlt (by omega)
        · have hrm : r = m := by omega
          subst hrm
          have hA1 : ((List.range r).filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
              some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length ≤ r := by omega
          rw [List.getElem?_append_right hA1, hLm, Nat.sub_self, List.filterMap_cons,
              dite_eq_left (by omega : r < (B.st ⟨k, hk⟩).ddsF.length)]
          rfl
    have h := hAux (B.st ⟨k, hk⟩).ddsF.length r hr le_rfl
    have hLenFM : ((List.range (B.st ⟨k, hk⟩).ddsF.length).filterMap fun r' => if hr' : r' < (B.st ⟨k, hk⟩).ddsF.length then
        some ((⟨k, hk⟩ : Fin B.C.length), r', (B.st ⟨k, hk⟩).ddsV[r']'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r' + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) else none).length = (B.st ⟨k, hk⟩).ddsF.length := by
      simpa only [flatV, hk, ↓reduceDIte] using hFlatL k hk
    rw [List.getElem?_eq_getElem (by rw [hLenFM]; exact hr)] at h
    exact Option.some.inj h
  -- Extract the 4 items `[q0, q1, q2, q3]` with exact chain links.
  cases hItEq : items with
  | nil => simp [hItEq] at hItemsLen
  | cons q0 rest1 => cases rest1 with | nil => simp [hItEq] at hItemsLen | cons q1 rest2 =>
    cases rest2 with | nil => simp [hItEq] at hItemsLen | cons q2 rest3 =>
      cases rest3 with | nil => simp [hItEq] at hItemsLen | cons q3 rest4 =>
        cases rest4 with | cons _ _ => simp [hItEq] at hItemsLen | nil =>
        have hP (m : Nat) (hm : m < 4) := hItemsP ([q0, q1, q2, q3][m]'(by simp; exact hm)) (by rw [hItEq]; exact List.getElem_mem _)
        have hp0 := hP 0 (by decide); have hp1 := hP 1 (by decide); have hp2 := hP 2 (by decide); have hp3 := hP 3 (by decide)
        have : Inhabited (Fin B.C.length) := ⟨⟨0, B.C.length_pos⟩⟩
        have : Inhabited (Fin D.m) := ⟨⟨0, by omega⟩⟩
        have hItSub (k : Nat) (hk : k ≤ B.C.length) :
            ((List.range k).flatMap flatV).length = ((List.range k).map fun x => (flatV x).length).sum := by
          induction k with | zero => rfl | succ m ih => simp [List.range_succ, List.flatMap_append, ih (by omega)]
        have hConstV (a b : Fin B.C.length)
            (hgap : ∀ m < (b.val + B.C.length - (a.val + 1) % B.C.length) % B.C.length,
              (B.st ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0)
            (hNe : a ≠ b) : (B.st a).vR = (B.st b).vL := by
          have hWalk : ∀ d, (∀ m < d, (B.st ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0) →
              (B.st a).vR = (B.st ⟨(a.val + 1 + d) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL := by
            intro d; induction d with
            | zero =>
              intro _
              have h := B.hVRL a
              have hR0 : finRotate B.C.length a = ⟨(a.val + 1 + 0) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
                Fin.ext (by rw [finRotate_val, Nat.add_zero])
              rwa [hR0] at h
            | succ m ih =>
              intro hz; have h1 := ih (fun x hx => hz x (by omega))
              have h2 := hVL_eq_vR ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ (hz m (by omega))
              have h3 := B.hVRL ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
              have hR : finRotate B.C.length ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ =
                  ⟨(a.val + 1 + (m + 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
              rw [hR] at h3; exact h1.trans (h2.trans h3)
          let d := (b.val + B.C.length - (a.val + 1) % B.C.length) % B.C.length
          have hdEq : (a.val + 1 + d) % B.C.length = b.val := by
            have h1 := mod_add_sub_eq B.C.length_pos b.isLt (s := (a.val + 1) % B.C.length)
            simpa [d, Nat.mod_add_mod] using h1
          have hd := hWalk d hgap
          have hBEnd : (⟨(a.val + 1 + d) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = b := Fin.ext hdEq
          rw [hBEnd] at hd; exact hd
        have hFlatGet (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length) :
            items.getD (((List.range k).map fun x => (flatV x).length).sum + r) default =
              (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
          have h1 := flatMap_range_getElem flatV B.C.length k r hk (by rw [hFlatL k hk]; exact hr)
          exact h1.trans (by rw [List.getD_eq_getElem _ _ (by rw [hFlatL k hk]; exact hr)]; exact hFlatAt k hk r hr)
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
          have hND := (by
            -- nodup of `(i, r)` in `items`
            have hAux : ∀ ks : List Nat, ks.Nodup → (ks.flatMap flatV).Nodup := fun ks hnd => by
              induction ks with | nil => exact List.nodup_nil | cons k ks ih =>
                rw [List.flatMap_cons, List.nodup_append]; refine ⟨?_, ih (List.nodup_cons.mp hnd).2, fun x hx y hy he => ?_⟩
                · by_cases hk : k < B.C.length
                  · exact List.nodup_iff_injective_getElem.mpr fun a b hab => by
                      have hA := hFlatAt k hk a.val (by rw [← hFlatL k hk]; exact a.isLt)
                      have hB := hFlatAt k hk b.val (by rw [← hFlatL k hk]; exact b.isLt)
                      have := congrArg (fun x => x.2.1) (hA.symm.trans (hab.trans hB)); exact Fin.ext this
                  · simp [flatV, hk]
                · subst he; obtain ⟨k', hk', hy'⟩ := List.mem_flatMap.mp hy
                  have getK z kk (hz : z ∈ flatV kk) : z.1.val = kk := by
                    dsimp only [flatV] at hz; split_ifs at hz with hkk
                    · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hz; split_ifs at hr with hrr
                      · simp only [Option.some.injEq] at hr; exact congrArg (fun x => x.1.val) hr.symm
                    · simp at hz
                  exact (List.nodup_cons.mp hnd).1 ((getK x k hx).symm.trans (getK x k' hy') ▸ hk')
            exact hAux (List.range B.C.length) List.nodup_range : items.Nodup)
          have hE : items.getD (((List.range q.1.val).map fun x => (flatV x).length).sum + q.2.1) default = items.getD m default := by
            rw [h1, h2]
            exact Prod.ext (Fin.ext rfl) (Prod.ext rfl (Prod.ext hp.2.1.symm hp.2.2.symm))
          rw [List.getD_eq_getElem _ _ (by rw [hItemsLen]; exact hLt), List.getD_eq_getElem _ _ (by rw [hItemsLen]; exact hm)] at hE
          exact ((List.Nodup.getElem_inj_iff hND).mp hE).symm
        have hItSub' (m : Nat) (hm : m < 4) : ∀ (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length),
            ((List.range k).map fun x => (flatV x).length).sum + r = m →
            [q0, q1, q2, q3][m]'(by simp; exact hm) = (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega), (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)) := by
          intro k hk r hr he
          have h := hFlatGet k hk r hr; rw [he, hItEq, List.getD_eq_getElem _ _ (by simp; exact hm)] at h; exact h
        have hConsecLink := d3_f0_consec_link B flatV hFlatL hItemsLen hItSub hStepEnds hVL_eq_vR q0 q1 q2 q3 hP hConstV hPosOf hItSub'
        -- Now apply `d3_four_edge_order`.
        have hE (m : Nat) (hm : m < 4) :
            let q := [q0, q1, q2, q3][m]'(by simp; exact hm)
            (q.2.2.1 = z0 ∧ q.2.2.2 = z1) ∨ (q.2.2.1 = z1 ∧ q.2.2.2 = z0) ∨
            (q.2.2.1 = z1 ∧ q.2.2.2 = z2) ∨ (q.2.2.1 = z2 ∧ q.2.2.2 = z1) := by
          intro q; have hp := hP m hm
          have hS := hStepEdge q.1 q.2.1 hp.1; dsimp only at hS
          rw [← hp.2.1, ← hp.2.2] at hS; exact hS
        have hNot3 (u v : Fin D.m) (huv : u ≠ v) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4)
            (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
            (ea : ({([q0, q1, q2, q3][a]'(by simp; exact ha)).2.2.1, ([q0, q1, q2, q3][a]'(by simp; exact ha)).2.2.2} : Finset _) = {u, v})
            (eb : ({([q0, q1, q2, q3][b]'(by simp; exact hb)).2.2.1, ([q0, q1, q2, q3][b]'(by simp; exact hb)).2.2.2} : Finset _) = {u, v})
            (ec : ({([q0, q1, q2, q3][c]'(by simp; exact hc)).2.2.1, ([q0, q1, q2, q3][c]'(by simp; exact hc)).2.2.2} : Finset _) = {u, v}) : False := by
          let qa := [q0, q1, q2, q3][a]'(by simp only [List.length_cons, List.length_nil]; omega)
          let qb := [q0, q1, q2, q3][b]'(by simp only [List.length_cons, List.length_nil]; omega)
          let qc := [q0, q1, q2, q3][c]'(by simp only [List.length_cons, List.length_nil]; omega)
          have hpa := hP a ha; have hpb := hP b hb; have hpc := hP c hc
          have hFaceNe (i1 i2 : Fin B.C.length) (r1 r2 : Nat)
              (hr1 : r1 < (B.st i1).ddsF.length) (hr2 : r2 < (B.st i2).ddsF.length)
              (hNe : i1 ≠ i2 ∨ r1 ≠ r2) :
              (B.st i1).ddsF[r1]'hr1 ≠ (B.st i2).ddsF[r2]'hr2 := fun h => by
            have hM1 : (B.st i1).ddsF[r1]'hr1 ∈ (B.st i1).ddsF := List.getElem_mem hr1
            have hM2 : (B.st i1).ddsF[r1]'hr1 ∈ (B.st i2).ddsF := h ▸ List.getElem_mem hr2
            have hD := (Finset.mem_inter.mp (((B.st i1).ddsF_iff _).mp hM1)).2
            have hI : i1 = i2 := (B.hDdsUniq _ hD).unique hM1 hM2
            subst hI
            have hR : r1 = r2 := (List.Nodup.getElem_inj_iff (B.st i1).ddsF_nodup).mp h
            exact hNe.elim (fun hc => hc rfl) (fun hc => hc hR)
          have hFne {x y : Nat} (hx : x < 4) (hy : y < 4) (hxy : x ≠ y) :
              (B.st ([q0, q1, q2, q3][x]'(by simp only [List.length_cons, List.length_nil]; omega)).1).ddsF[([q0, q1, q2, q3][x]'(by simp only [List.length_cons, List.length_nil]; omega)).2.1]'(hP x hx).1 ≠
              (B.st ([q0, q1, q2, q3][y]'(by simp only [List.length_cons, List.length_nil]; omega)).1).ddsF[([q0, q1, q2, q3][y]'(by simp only [List.length_cons, List.length_nil]; omega)).2.1]'(hP y hy).1 :=
            hFaceNe _ _ _ _ (hP x hx).1 (hP y hy).1 (by
              by_contra hAll; push Not at hAll
              have hxP := hPosOf x hx; have hyP := hPosOf y hy
              dsimp only at hxP hyP; rw [hAll.1, hAll.2] at hxP; exact hxy (hxP.trans hyP.symm))
          have hMem (q : Fin B.C.length × Nat × Fin D.m × Fin D.m)
              (hq : ∃ hr : q.2.1 < (B.st q.1).ddsF.length, q.2.2.1 = (B.st q.1).ddsV[q.2.1]'(by rw [(B.st q.1).hLen]; omega) ∧ q.2.2.2 = (B.st q.1).ddsV[q.2.1 + 1]'(by rw [(B.st q.1).hLen]; omega))
              (e : ({q.2.2.1, q.2.2.2} : Finset _) = {u, v}) : u ∈ ((B.st q.1).ddsF[q.2.1]'hq.1).val ∧ v ∈ ((B.st q.1).ddsF[q.2.1]'hq.1).val := by
            rw [(B.st q.1).ddsF_verts q.2.1 hq.1, ← hq.2.1, ← hq.2.2]
            exact ⟨by have hm : u ∈ ({q.2.2.1, q.2.2.2} : Finset _) := by rw [e]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                      exact hm.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)),
                   by have hm : v ∈ ({q.2.2.1, q.2.2.2} : Finset _) := by rw [e]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                      exact hm.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))⟩
          exact not_three_faces_pair huv (hFne ha hb hab) (hFne ha hc hac) (hFne hb hc hbc)
            (hMem qa hpa ea).1 (hMem qa hpa ea).2 (hMem qb hpb eb).1 (hMem qb hpb eb).2 (hMem qc hpc ec).1 (hMem qc hpc ec).2
        have hOrder := d3_four_edge_order q0 q1 q2 q3 (fun q => q.2.2.1) (fun q => q.2.2.2) z0 z1 z2
          hz01 hz12 hz02 (hConsecLink 0 (by decide)) (hConsecLink 1 (by decide)) (hConsecLink 2 (by decide)) (hConsecLink 3 (by decide))
          (hE 0 (by decide)) (hE 1 (by decide)) (hE 2 (by decide)) (hE 3 (by decide)) hNot3
        obtain ⟨r0, r1, r2, r3, ⟨shR, hShLt, hShR⟩, hu0, hv0, hu1, hv1, hu2, hv2, hu3, hv3⟩ := hOrder
        -- Shift `B` to start at `r0.1`.
        obtain ⟨B', hL', hBV', hBS'⟩ := mkShifted r0.1.val
        let p0 := r0.1.val
        let off (i : Fin B.C.length) : Nat := (i.val + B.C.length - p0) % B.C.length
        let p1 := off r1.1; let p2 := off r2.1; let p3 := off r3.1
        have hpr (m : Nat) (hm : m < 4) := by
          have h := hShR m hm
          rw [List.getElem?_eq_getElem (by simp; exact hm), List.getElem?_eq_getElem (by simp; exact Nat.mod_lt _ (by decide))] at h
          exact hP ((shR + m) % 4) (Nat.mod_lt _ (by decide)) |> fun hp => by rwa [← Option.some.inj h] at hp
        have hpr0 := hpr 0 (by decide); have hpr1 := hpr 1 (by decide); have hpr2 := hpr 2 (by decide); have hpr3 := hpr 3 (by decide)
        have hPairNe (a b : Fin B.C.length × Nat × Fin D.m × Fin D.m)
            (hpa : ∃ hr : a.2.1 < (B.st a.1).ddsF.length,
              a.2.2.1 = (B.st a.1).ddsV[a.2.1]'(by rw [(B.st a.1).hLen]; omega) ∧
              a.2.2.2 = (B.st a.1).ddsV[a.2.1 + 1]'(by rw [(B.st a.1).hLen]; omega))
            (hpb : ∃ hr : b.2.1 < (B.st b.1).ddsF.length,
              b.2.2.1 = (B.st b.1).ddsV[b.2.1]'(by rw [(B.st b.1).hLen]; omega) ∧
              b.2.2.2 = (B.st b.1).ddsV[b.2.1 + 1]'(by rw [(B.st b.1).hLen]; omega))
            (hNeQ : a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1) (hSameE : ({a.2.2.1, a.2.2.2} : Finset _) = {b.2.2.1, b.2.2.2}) : a.1 ≠ b.1 := fun hEq =>
          ddsStep_pair_ne' (B.st a.1) hpa.1 (hEq ▸ hpb.1) (hNeQ.resolve_left (not_not.mpr hEq)) (by
            have h1 := hpa.2.1; have h2 := hpa.2.2; have h3 := hpb.2.1; have h4 := hpb.2.2
            cases a with | mk ia ra => cases b with | mk ib rb =>
            dsimp only at hEq h1 h2 h3 h4 hSameE ⊢; subst hEq; rw [← h1, ← h2, hSameE, h3, h4])
        have hG? (m : Nat) (hm : m < 4) : ([r0, r1, r2, r3][m]?) = some ([r0, r1, r2, r3][m]'(by simp only [List.length_cons, List.length_nil]; exact hm)) :=
          List.getElem?_eq_getElem (by simp only [List.length_cons, List.length_nil]; exact hm)
        have hGQ? (m : Nat) (hm : m < 4) : ([q0, q1, q2, q3][m]?) = some ([q0, q1, q2, q3][m]'(by simp only [List.length_cons, List.length_nil]; exact hm)) :=
          List.getElem?_eq_getElem (by simp only [List.length_cons, List.length_nil]; exact hm)
        have hShP (m : Nat) (hm : m < 4) :
            [r0, r1, r2, r3][m]'(by simp only [List.length_cons, List.length_nil]; exact hm) =
            [q0, q1, q2, q3][(shR + m) % 4]'(by simp only [List.length_cons, List.length_nil]; exact Nat.mod_lt _ (by decide)) :=
          Option.some.inj ((hG? m hm).symm.trans ((hShR m hm).trans (hGQ? _ (Nat.mod_lt _ (by decide)))))
        have hRne_q (x y : Nat) (hx : x < 4) (hy : y < 4) (hne : x ≠ y) :
            ([q0, q1, q2, q3][x]'(by simp only [List.length_cons, List.length_nil]; exact hx)).1 ≠ ([q0, q1, q2, q3][y]'(by simp only [List.length_cons, List.length_nil]; exact hy)).1 ∨
            ([q0, q1, q2, q3][x]'(by simp only [List.length_cons, List.length_nil]; exact hx)).2.1 ≠ ([q0, q1, q2, q3][y]'(by simp only [List.length_cons, List.length_nil]; exact hy)).2.1 := by
          by_contra hB; push Not at hB
          have p1' := hPosOf x hx; have p2' := hPosOf y hy
          dsimp only at p1' p2'
          have hb1 : ([q0, q1, q2, q3][x]'(by simp; exact hx)).1 = ([q0, q1, q2, q3][y]'(by simp; exact hy)).1 := hB.1
          have hb2 : ([q0, q1, q2, q3][x]'(by simp; exact hx)).2.1 = ([q0, q1, q2, q3][y]'(by simp; exact hy)).2.1 := hB.2
          rw [hb1, hb2] at p1'; omega
        let rs : List (Fin B.C.length × Nat × Fin D.m × Fin D.m) := [r0, r1, r2, r3]
        have hRne (m1 m2 : Nat) (h1 : m1 < 4) (h2 : m2 < 4) (hne : m1 ≠ m2) :
            rs[m1].1 ≠ rs[m2].1 ∨ rs[m1].2.1 ≠ rs[m2].2.1 := by
          dsimp only [rs]
          rw [hShP m1 h1, hShP m2 h2]
          exact hRne_q ((shR + m1) % 4) ((shR + m2) % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
        have hp12_ne : r1.1 ≠ r2.1 := hPairNe r1 r2 hpr1 hpr2 (hRne 1 2 (by decide) (by decide) (by decide)) (by rw [hu1, hv1, hu2, hv2, Finset.pair_comm])
        have hp30_ne : r3.1 ≠ r0.1 := hPairNe r3 r0 hpr3 hpr0 (hRne 3 0 (by decide) (by decide) (by decide)) (by rw [hu3, hv3, hu0, hv0, Finset.pair_comm])
        -- Determine `(p1, p2, p3)` ordering: `0 ≤ p1 < p2 ≤ p3 < K`
        have hOffEq i j : off i = off j ↔ i = j :=
          ⟨fun h => Fin.ext (off_inj_mod i.isLt j.isLt r0.1.isLt h), fun h => by subst h; rfl⟩
        have hOffLt i : off i < K := by rw [← hCLen]; exact Nat.mod_lt _ B.C.length_pos
        have hOffPos (i : Fin B.C.length) (hne : i ≠ r0.1) : 0 < off i := by
          have := hOffEq i r0.1; have h0 : off r0.1 = 0 := by dsimp [off, p0]; rw [show r0.1.val + B.C.length - r0.1.val = B.C.length by omega, Nat.mod_self]
          omega
        have hStepOrd (m1 m2 : Nat) (h1 : m1 < 4) (h2 : m2 < 4) (hle : m1 ≤ m2) :
            off rs[m1].1 < off rs[m2].1 ∨ (off rs[m1].1 = off rs[m2].1 ∧ rs[m1].2.1 ≤ rs[m2].2.1) := by
          have hMonoQ (x y : Nat) (hx : x < 4) (hy : y < 4) (hxy : x ≤ y) :
              let a := [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][x]'(by simp; exact hx)
              let b := [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][y]'(by simp; exact hy)
              a.1.val < b.1.val ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
            have hEqQ (k : Nat) (hk : k < 4) :
                [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][k]'(by simp; exact hk) =
                (([q0, q1, q2, q3][k]'(by simp; exact hk)).1, ([q0, q1, q2, q3][k]'(by simp; exact hk)).2.1) := by
              match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            dsimp only; rw [hEqQ x hx, hEqQ y hy]
            have px := hPosOf x hx; have py := hPosOf y hy
            dsimp only at px py
            set a := [q0, q1, q2, q3][x]'(by simp; exact hx)
            set b := [q0, q1, q2, q3][y]'(by simp; exact hy)
            by_cases hE : a.1 = b.1
            · rw [hE] at px; exact Or.inr ⟨hE, by omega⟩
            · by_contra hgt; push Not at hgt
              have hlt : b.1.val < a.1.val := lt_of_le_of_ne hgt.1 (fun h => hE (Fin.ext h.symm))
              have hss := step_sum_lt (fun z => (flatV z).length) a.1.val b.1.val b.2.1 hlt (by rw [hFlatL]; exact (hP y hy).1)
              omega
          have hAuxR (k : Nat) (hk : k < 4) :
              [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][k]'(by simp; exact hk) =
              (([r0, r1, r2, r3][k]'(by simp; exact hk)).1, ([r0, r1, r2, r3][k]'(by simp; exact hk)).2.1) := by
            match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          have hSh' (m : Nat) (hm : m < 4) :
              [(r0.1, r0.2.1), (r1.1, r1.2.1), (r2.1, r2.2.1), (r3.1, r3.2.1)][m]'(by simp; exact hm) =
              [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][(shR + m) % 4]'(by simp; exact Nat.mod_lt _ (by decide)) := by
            have h := hShP m hm
            have hAux (k : Nat) (hk : k < 4) :
                [(q0.1, q0.2.1), (q1.1, q1.2.1), (q2.1, q2.2.1), (q3.1, q3.2.1)][k]'(by simp; exact hk) =
                (([q0, q1, q2, q3][k]'(by simp; exact hk)).1, ([q0, q1, q2, q3][k]'(by simp; exact hk)).2.1) := by
              match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            rw [hAuxR m hm, hAux ((shR + m) % 4) (Nat.mod_lt _ (by decide)), h]
          have hRes := d3_f0_step_ord B.C.length_pos
            (q0.1, q0.2.1) (q1.1, q1.2.1) (q2.1, q2.2.1) (q3.1, q3.2.1)
            (r0.1, r0.2.1) (r1.1, r1.2.1) (r2.1, r2.2.1) (r3.1, r3.2.1)
            shR hShLt hSh' hMonoQ hp30_ne m1 m2 h1 h2 hle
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
        have hp3Lt : p3 < K := hOffLt r3.1
        have hOff0 : off r0.1 = 0 := by dsimp [off, p0]; rw [show r0.1.val + B.C.length - r0.1.val = B.C.length by omega, Nat.mod_self]
        have hp1_eq0 : p1 = 0 → r0.2.1 < r1.2.1 := fun h0 => by
          change off r0.1 < off r1.1 ∨ (off r0.1 = off r1.1 ∧ r0.2.1 ≤ r1.2.1) at h01
          rcases h01 with hlt | ⟨_, hle⟩
          · rw [hOff0] at hlt; omega
          · exact lt_of_le_of_ne hle fun he => (hRne 0 1 (by decide) (by decide) (by decide)).elim (fun h1 => h1 ((hOffEq r0.1 r1.1).mp (hOff0.trans h0.symm))) (fun h2 => h2 he)
        have hp2_eq3 : p2 = p3 → r2.2.1 < r3.2.1 := fun hE => by
          change off r2.1 < off r3.1 ∨ (off r2.1 = off r3.1 ∧ r2.2.1 ≤ r3.2.1) at h23
          rcases h23 with hlt | ⟨_, hle⟩
          · omega
          · exact lt_of_le_of_ne hle fun he => (hRne 2 3 (by decide) (by decide) (by decide)).elim (fun h1 => h1 ((hOffEq r2.1 r3.1).mp hE)) (fun h2 => h2 he)
        -- Read off `(b1i, a2, b2i, a0)` and verify exact match with `sig ∈ enumD3F0CoreSig K dMin dMax`.
        let b1i := p1; let a2 := p2 - p1 - 1; let b2i := p3 - p2; let a0 := K - 1 - p3
        have hSumK : a0 + a2 + b1i + b2i + 2 = K := by omega
        let sig := sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])
        have hSideLen (f m t b : Nat) : (sideF0Sig f m t b).length = b + 1 := sideF0Sig_len f m t b
        have hSigLen : sig.length = K := by simp [sig, hSideLen]; omega
        have hDeg0 := hDegBnd z0 hz0D; have hDeg1 := hDegBnd z1 hz1D; have hDeg2 := hDegBnd z2 hz2D
        let zBij := mkZBij z0 z1 z2 hz01 hz12 hz02 hz0D hz1D hz2D
        -- Verify `sig.getD u` matches `B'.st u` for every `u < K`.
        have hLenAt (u : Fin K) :
            (B'.st (u.cast hL'.symm)).ddsF.length =
              (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
              (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0) := by
          have hEq : (B'.st (u.cast hL'.symm)).ddsF.length =
              (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
              (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0) := by
            have hS : (Finset.univ.filter fun m : Fin 4 =>
                off ([r0, r1, r2, r3][m.val]'(m.isLt)).1 = u.val).card =
                (if u.val = 0 then 1 else 0) + (if u.val = p1 then 1 else 0) +
                (if u.val = p2 then 1 else 0) + (if u.val = p3 then 1 else 0) := by
              have h4step (f : Fin 4 → Prop) [DecidablePred f] :
                  ((Finset.univ : Finset (Fin 4)).filter f).card =
                    (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) + (if f 3 then 1 else 0) := by
                rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
                simp only [Finset.filter_insert, Finset.filter_singleton]
                by_cases h0 : f 0 <;> by_cases h1 : f 1 <;> by_cases h2 : f 2 <;> by_cases h3 : f 3 <;>
                  simp [h0, h1, h2, h3]
              rw [h4step]
              change (if off r0.1 = u.val then 1 else 0) + (if off r1.1 = u.val then 1 else 0) +
                     (if off r2.1 = u.val then 1 else 0) + (if off r3.1 = u.val then 1 else 0) = _
              rw [hOff0]; simp only [eq_comm (b := u.val)]; rfl
            have hL1 : (B'.st (u.cast hL'.symm)).ddsF.length =
                (Finset.univ.filter fun m : Fin 4 => off ([r0, r1, r2, r3][m.val]'(m.isLt)).1 = u.val).card := by
              have hInj : ∀ m : Fin 4, off ([r0, r1, r2, r3][m.val]'(m.isLt)).1 = u.val →
                  ([r0, r1, r2, r3][m.val]'(m.isLt)).2.1 < (B'.st (u.cast hL'.symm)).ddsF.length := fun m hm => by
                have hI : ([r0, r1, r2, r3][m.val]'(m.isLt)).1 = ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
                  Fin.ext (by
                    have h1 := mod_add_sub_eq B.C.length_pos ([r0, r1, r2, r3][m.val]'(m.isLt)).1.isLt (s := p0 % B.C.length)
                    rw [show p0 % B.C.length = p0 from Nat.mod_eq_of_lt r0.1.isLt] at h1
                    have hm' : ([r0, r1, r2, r3][m.val]'(m.isLt)).1.val = (p0 + off ([r0, r1, r2, r3][m.val]'(m.isLt)).1) % B.C.length := by
                      simpa [off, p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using h1.symm
                    rw [hm', hm])
                have hp : ([r0, r1, r2, r3][m.val]'(m.isLt)).2.1 < (B.st ([r0, r1, r2, r3][m.val]'(m.isLt)).1).ddsF.length :=
                  match m with | ⟨0, _⟩ => hpr0.1 | ⟨1, _⟩ => hpr1.1 | ⟨2, _⟩ => hpr2.1 | ⟨3, _⟩ => hpr3.1
                rw [(hBS' u).2.2.1, ← hI]; exact hp
              let S := Finset.univ.filter fun m : Fin 4 => off ([r0, r1, r2, r3][m.val]'(m.isLt)).1 = u.val
              rw [← Finset.card_fin (B'.st (u.cast hL'.symm)).ddsF.length]
              exact Eq.symm (Finset.card_bij (fun (m : Fin 4) (hm : m ∈ S) =>
                (⟨([r0, r1, r2, r3][m.val]'(m.isLt)).2.1, hInj m (Finset.mem_filter.mp hm).2⟩ : Fin (B'.st (u.cast hL'.symm)).ddsF.length))
                (fun _ _ => Finset.mem_univ _)
                (fun m1 hm1 m2 hm2 hEq => by
                  have hNe := hRne m1.val m2.val m1.isLt m2.isLt
                  by_contra hnm
                  rcases hNe (fun h => hnm (Fin.ext h)) with h1 | h2
                  · exact h1 ((hOffEq _ _).mp ((Finset.mem_filter.mp hm1).2.trans (Finset.mem_filter.mp hm2).2.symm))
                  · exact h2 (congrArg Fin.val hEq))
                (fun r _ => by
                  have hPos := step_sum_lt (fun x => (flatV x).length) B.C.length ((p0 + u.val) % B.C.length) r.val (Nat.mod_lt _ B.C.length_pos) (by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos), ← (hBS' u).2.2.1]; exact r.isLt)
                  have hTot : ((List.range B.C.length).map fun x => (flatV x).length).sum = 4 := by rw [← hItSub B.C.length le_rfl]; exact hItemsLen
                  set idxQ := ((List.range ((p0 + u.val) % B.C.length)).map fun x => (flatV x).length).sum + r.val
                  have hidxLt : idxQ < 4 := by omega
                  let mQ : Fin 4 := ⟨(idxQ + 4 - shR) % 4, Nat.mod_lt _ (by decide)⟩
                  have hEqM : (shR + mQ.val) % 4 = idxQ := by
                    simpa [mQ, Nat.mod_eq_of_lt hShLt] using mod_add_sub_eq (by decide : 0 < 4) hidxLt (s := shR)
                  have hQM := hShP mQ.val mQ.isLt
                  have hQEq := hItSub' idxQ hidxLt ((p0 + u.val) % B.C.length) (Nat.mod_lt _ B.C.length_pos) r.val (by rw [← (hBS' u).2.2.1]; exact r.isLt) rfl
                  have hRM := hQM.trans (by simp only [hEqM]; exact hQEq)
                  refine ⟨mQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; rw [hRM])⟩
                  rw [hRM]; dsimp [off]
                  have huL : u.val < B.C.length := hCLen.symm ▸ u.isLt
                  simpa [p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using add_mod_sub_cancel B.C.length_pos huL (s := r0.1.val)))
            rw [hL1, hS]
          exact hEq
        have hAtI (u : Nat) (hu : u < K) (m : Nat) (hm : m < 4) (hOffM : off ([r0, r1, r2, r3][m]'(hm)).1 = u) :
            ([r0, r1, r2, r3][m]'(hm)).1 = ⟨(p0 + u) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
          Fin.ext (by
            have h1 := mod_add_sub_eq B.C.length_pos ([r0, r1, r2, r3][m]'(hm)).1.isLt (s := p0 % B.C.length)
            rw [show p0 % B.C.length = p0 from Nat.mod_eq_of_lt r0.1.isLt] at h1
            change ([r0, r1, r2, r3][m]'(hm)).1.val = (p0 + u) % B.C.length
            rw [← hOffM]; simpa [off, p0, Nat.mod_add_mod, Nat.mod_eq_of_lt r0.1.isLt] using h1.symm)
        have hStM (m : Nat) (hm : m < 4) :
            let rm := [r0, r1, r2, r3][m]'(hm)
            let u : Fin K := ⟨off rm.1, hOffLt rm.1⟩
            (B'.st (u.cast hL'.symm)).ddsF = (B.st rm.1).ddsF ∧
            (B'.st (u.cast hL'.symm)).ddsV = (B.st rm.1).ddsV := by
          intro rm u
          have hEq := (hAtI u.val u.isLt m hm (by dsimp only [u, rm])).symm
          exact ⟨by rw [(hBS' u).2.2.1]; exact congrArg (fun x => (B.st x).ddsF) hEq,
                 by rw [(hBS' u).2.2.2]; exact congrArg (fun x => (B.st x).ddsV) hEq⟩
        have hS0 : (B'.st ⟨0, by omega⟩).ddsF = (B.st r0.1).ddsF ∧ (B'.st ⟨0, by omega⟩).ddsV = (B.st r0.1).ddsV := by
          have hE := hStM 0 (by decide)
          have hIdx : (⟨off r0.1, hOffLt r0.1⟩ : Fin K).cast hL'.symm = ⟨0, by omega⟩ := Fin.ext (by change off r0.1 = 0; exact hOff0)
          dsimp only [List.getElem_cons_zero] at hE; rw [hIdx] at hE; exact hE
        have hS1 : (B'.st ⟨p1, by omega⟩).ddsF = (B.st r1.1).ddsF ∧ (B'.st ⟨p1, by omega⟩).ddsV = (B.st r1.1).ddsV := hStM 1 (by decide)
        have hS2 : (B'.st ⟨p2, by omega⟩).ddsF = (B.st r2.1).ddsF ∧ (B'.st ⟨p2, by omega⟩).ddsV = (B.st r2.1).ddsV := hStM 2 (by decide)
        have hS3 : (B'.st ⟨p3, by omega⟩).ddsF = (B.st r3.1).ddsF ∧ (B'.st ⟨p3, by omega⟩).ddsV = (B.st r3.1).ddsV := hStM 3 (by decide)
        have hp0' : ∃ hr : r0.2.1 < (B.st r0.1).ddsF.length, z0 = (B.st r0.1).ddsV[r0.2.1]'(by rw [(B.st r0.1).hLen]; omega) ∧ z1 = (B.st r0.1).ddsV[r0.2.1 + 1]'(by rw [(B.st r0.1).hLen]; omega) :=
          ⟨hpr0.1, hu0.symm.trans hpr0.2.1, hv0.symm.trans hpr0.2.2⟩
        have hp1' : ∃ hr : r1.2.1 < (B.st r1.1).ddsF.length, z1 = (B.st r1.1).ddsV[r1.2.1]'(by rw [(B.st r1.1).hLen]; omega) ∧ z2 = (B.st r1.1).ddsV[r1.2.1 + 1]'(by rw [(B.st r1.1).hLen]; omega) :=
          ⟨hpr1.1, hu1.symm.trans hpr1.2.1, hv1.symm.trans hpr1.2.2⟩
        have hp2' : ∃ hr : r2.2.1 < (B.st r2.1).ddsF.length, z2 = (B.st r2.1).ddsV[r2.2.1]'(by rw [(B.st r2.1).hLen]; omega) ∧ z1 = (B.st r2.1).ddsV[r2.2.1 + 1]'(by rw [(B.st r2.1).hLen]; omega) :=
          ⟨hpr2.1, hu2.symm.trans hpr2.2.1, hv2.symm.trans hpr2.2.2⟩
        have hp3' : ∃ hr : r3.2.1 < (B.st r3.1).ddsF.length, z1 = (B.st r3.1).ddsV[r3.2.1]'(by rw [(B.st r3.1).hLen]; omega) ∧ z0 = (B.st r3.1).ddsV[r3.2.1 + 1]'(by rw [(B.st r3.1).hLen]; omega) :=
          ⟨hpr3.1, hu3.symm.trans hpr3.2.1, hv3.symm.trans hpr3.2.2⟩
        have hQ := d3_f0_dds_quad D hd3 hKPos B B' hL' z0 z1 z2 p1 p2 p3 hp12 hp23 hp3pos hp3Lt hLenAt
          r0.1 r1.1 r2.1 r3.1 r0.2.1 r1.2.1 r2.2.1 r3.2.1
          hp0' hp1' hp2' hp3' hS0 hS1 hS2 hS3 hp1_eq0 hp2_eq3
        exact d3_c1_zero_f0_match D hT ha0 hm30 hd3 hK hKPos hDegBnd hF0 B' hL' s0 p0 (fun u => (hRotRing p0 u).trans (hBV' u).symm) z0 z1 z2 hz01 hz12 hz02 hz0D hz1D hz2D hDD10 hDD21 hDD12 hDeepCard p1 p2 p3 hp12 hp23 hp3pos hp3Lt hLenAt hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2

/-- Direct `D3CoreSig` extraction for `d = 3, c1 = 0, c2 = 0, q0 = 0, e1 ∈ {0, 1}`
(returning `zMap: Fin 3 ≃ DeepSites D`, cyclic `s0`, and `sig ∈ enumD3F0CoreSig ∪ enumD3F1CoreSig`). -/
theorem d3_c1_zero_extract_sig (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K dMin dMax : Nat} (hK : shellCount D = K)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) :
    ∃ (B : D3BaseCycle D hd3) (hCLen : B.C.length = K) (s0 : Nat)
      (zBij : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}) (sig : D3CoreSig),
      sig.length = K ∧
      (∀ u : Fin K, canonicalDihedralRing D hT ha0 hK s0 false u = B.C.vertex (u.cast hCLen.symm)) ∧
      (∀ u : Fin K,
        let stU := B.st (u.cast hCLen.symm)
        let (zU, eU) := sig.getD u.val default
        stU.vR = (zBij ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsF.length = eU.size ∧
        ∀ (j : Nat) (hj : j < stU.ddsF.length),
          stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) ∧
      (((dddFaces D).card = 0 ∧ sig ∈ enumD3F0CoreSig K dMin dMax) ∨
       ((dddFaces D).card = 1 ∧ sig ∈ enumD3F1CoreSig K dMin dMax ∧
        ∃ f : D.Face, f ∈ dddFaces D ∧ dirE f = {((zBij 0).val, (zBij 1).val), ((zBij 1).val, (zBij 2).val), ((zBij 2).val, (zBij 0).val)})) := by
  have _ := hBnd
  have hPureEmpty : pureShellSites D = ∅ := Finset.card_eq_zero.mp (by
    have h := pureShell_pocket_conservation_of_cover D hT hm30; omega)
  have hDSEq : deepShellSites D = ShellSites D := by
    ext s; exact ⟨fun hs => (Finset.mem_filter.mp hs).1, fun hs => by
      by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hs, fun v hv ha =>
        hN (Finset.mem_filter.mpr ⟨hs, v, hv, ha⟩)⟩
      rw [hPureEmpty] at hP; exact Finset.notMem_empty s hP⟩
  let B := extractD3BaseCycle D hT hm30 hd3
  have hCLen : B.C.length = K := by
    have := congrArg Finset.card B.hImgDS
    rw [Finset.card_image_of_injective _ B.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hDSEq, ShellSites_card, hK] at this; exact this
  have hKPos : 0 < K := by have := B.hGe4; omega
  let P := cPatch D hT ha0
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hPartC := centralFaces_card_part D
  have hDssGe : K ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i => (B.st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hSssEmpty : sssFaces D = ∅ := Finset.card_eq_zero.mp (by have := B.hEulerD; omega)
  have hDssEqImg : Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]; have := B.hEulerD; omega)
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  -- Align `shellRing P` with `B.C.vertex`
  have hRim (t : Fin K) : ∃ i : Fin B.C.length,
      shellRing P (t.cast hK.symm) = B.C.vertex i ∧
      shellRing P ((⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) = B.C.vertex (finRotate B.C.length i) := by
    let idx := t.cast hSzP.symm; let f := P.insideFace idx
    have hfC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset idx⟩
    obtain ⟨hvf, hwf, hvw⟩ := dirE_owners (P.inside_edge idx)
    have hvS : P.vertex idx ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem idx)).2
    have hwS : P.vertex (finRotate P.size idx) ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
    have hNot0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 => Finset.notMem_empty f (hSssEmpty ▸ Finset.mem_filter.mpr ⟨hfC, h0⟩)
    have hLe1 : (f.val ∩ DeepSites D).card ≤ 1 := by
      have hPair : ({P.vertex idx, P.vertex (finRotate P.size idx)} : Finset _) ⊆ f.val := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hSub : f.val ∩ DeepSites D ⊆ f.val \ {P.vertex idx, P.vertex (finRotate P.size idx)} := fun z hz =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (Finset.mem_inter.mp hz).2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
      have hc := Finset.card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, f.card, Finset.card_pair hvw] at hc; omega
    have hfDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp (by rw [hDssEqImg]; exact hfDss)
    have hFV : f.val = {(B.st i).vR, B.C.vertex i, B.C.vertex (finRotate B.C.length i)} := by
      rw [← hiEq, (B.st i).fOut_val, ← B.hNext i]
    have hDI : (B.C.vertex i, B.C.vertex (finRotate B.C.length i)) ∈ dirE f := by rw [← hiEq, B.hNext i]; exact (B.st i).fOut_dir
    have hvEq := (Finset.mem_insert.mp (hFV ▸ hvf)).elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (by rw [hD]; exact (B.st i).vR_mem)).elim)
      (fun hm => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm)
    have hwEq := (Finset.mem_insert.mp (hFV ▸ hwf)).elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (by rw [hD]; exact (B.st i).vR_mem)).elim)
      (fun hm => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm)
    rcases hvEq with hv1 | hv2 <;> rcases hwEq with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hvw
    · refine ⟨i, hv1, (show shellRing P ((⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) = P.vertex (finRotate P.size idx) by
        unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [idx, hSzP])).trans hw2⟩
    · have hE := P.inside_edge idx; rw [hv2, hw1] at hE; exact (positive_no_reverse D.normalizedCover f hDI hE).elim
    · exact absurd (hv2.trans hw2.symm) hvw
  have hS0Mem : B.C.vertex ⟨0, B.C.length_pos⟩ ∈ Finset.univ.image (shellRing P) := by
    rw [shellRing_surj P]; exact B.hS ⟨0, B.C.length_pos⟩
  obtain ⟨s0Fin, _, hs0⟩ := Finset.mem_image.mp hS0Mem
  let s0 := s0Fin.val
  have hS0Lt : s0 < K := hK ▸ s0Fin.isLt
  have hRingAll (u : Fin K) : canonicalDihedralRing D hT ha0 hK s0 false u = B.C.vertex (u.cast hCLen.symm) := by
    rcases u with ⟨u, hu⟩
    induction u with
    | zero =>
      rw [cRing_eq_shellRing_shift D hT ha0 hK s0 0 hu]
      have : (⟨(s0 + 0) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm = s0Fin :=
        Fin.ext (by change (s0 + 0) % K = s0; rw [Nat.add_zero, Nat.mod_eq_of_lt hS0Lt])
      rw [this]; exact hs0
    | succ m ih =>
      obtain ⟨j, hj1, hj2⟩ := hRim ⟨(s0 + m) % K, Nat.mod_lt _ hKPos⟩
      have hPrevEq := ih (by omega)
      rw [cRing_eq_shellRing_shift D hT ha0 hK s0 m (by omega)] at hPrevEq
      have hjEq : j = (⟨m, by omega⟩ : Fin K).cast hCLen.symm := B.C.vertex_injective (hj1.symm.trans hPrevEq)
      rw [cRing_eq_shellRing_shift D hT ha0 hK s0 (m + 1) hu]
      have hIdx : (⟨(s0 + (m + 1)) % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨((s0 + m) % K + 1) % K, Nat.mod_lt _ hKPos⟩ :=
        Fin.ext (by change (s0 + (m + 1)) % K = ((s0 + m) % K + 1) % K; rw [Nat.mod_add_mod, Nat.add_assoc])
      rw [hIdx, hj2, hjEq]; congr 1; exact Fin.ext (by rw [finRotate_val]; dsimp; rw [hCLen, Nat.mod_eq_of_lt hu])
  -- Helper: shell neighbors of deep vertex `z` equal `ddsV` image.
  have hShCard (z : Fin D.m) (hz : z ∈ DeepSites D) :
      shellNeighborDegree D z = (Finset.univ.filter fun i : Fin B.C.length => z ∈ (B.st i).ddsV).card := by
    unfold shellNeighborDegree
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deep_shell_neighbors_eq_ddsV_image D hT hm30 B.C B.hImgDS B.st B.hNext B.hPrev hz,
        Finset.card_image_of_injective _ B.C.vertex_injective]
  have hDeepCard : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  have hDeepDegEq (z : Fin D.m) (hz : z ∈ DeepSites D) :
      deepDegree D z = ((DeepSites D).filter fun w => w ≠ z ∧ VoronoiAdjacent D.center z w).card := by
    unfold deepDegree; congr 1; ext w; simp only [Finset.mem_inter, Finset.mem_filter, mem_neighbors]
    exact ⟨fun ⟨ha, hw⟩ => ⟨hw, ha.1.symm, ha⟩, fun ⟨hw, _, ha⟩ => ⟨ha, hw⟩⟩
  have hRotRing (p0 : Nat) :
      let s0' := (s0 + p0) % K
      ∀ u : Fin K, canonicalDihedralRing D hT ha0 hK s0' false u =
        B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := by
    intro s0' u
    rw [cRing_eq_shellRing_shift D hT ha0 hK s0' u.val u.isLt]
    have hR := hRingAll ⟨(p0 + u.val) % K, Nat.mod_lt _ hKPos⟩
    rw [cRing_eq_shellRing_shift D hT ha0 hK s0 _ (Nat.mod_lt _ hKPos)] at hR
    have hEqI : (⟨(s0' + u.val) % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨(s0 + (p0 + u.val) % K) % K, Nat.mod_lt _ hKPos⟩ :=
      Fin.ext (by dsimp [s0']; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
    rw [hEqI]; exact hR.trans (congrArg B.C.vertex (Fin.ext (by simp [hCLen])))
  -- Shift helper turning a `p0`-shifted `B` into a `0`-shifted `B'` with exact ring match
  have mkShifted (p0 : Nat) : ∃ B' : D3BaseCycle D hd3, ∃ hL' : B'.C.length = K,
      (∀ u : Fin K, B'.C.vertex (u.cast hL'.symm) = B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩) ∧
      (∀ u : Fin K, (B'.st (u.cast hL'.symm)).vR = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vR ∧
        (B'.st (u.cast hL'.symm)).vL = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL ∧
        (B'.st (u.cast hL'.symm)).ddsF = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF ∧
        (B'.st (u.cast hL'.symm)).ddsV = (B.st ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsV) := by
    let rotIdx (i : Fin B.C.length) : Fin B.C.length := ⟨(p0 + i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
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
      length := B.C.length
      length_pos := B.C.length_pos
      vertex := fun i => B.C.vertex (rotIdx i)
      vertex_injective := B.C.vertex_injective.comp hRotInj
      edge_mem := fun i => by rw [hRotFin i]; exact B.C.edge_mem (rotIdx i) }
    have hImg' : Finset.univ.image C'.vertex = deepShellSites D := by
      rw [← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
      exact ⟨fun ⟨i, hi⟩ => ⟨rotIdx i, hi⟩, fun ⟨j, hj⟩ =>
        ⟨⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩,
         by have : rotIdx ⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ = j := Fin.ext (mod_add_sub_eq B.C.length_pos j.isLt); rwa [this]⟩⟩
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
      hDssDir := fun i => by show dirE (B.st (rotIdx i)).fOut = {(B.C.vertex (rotIdx i), B.C.vertex (rotIdx (finRotate B.C.length i))), (B.C.vertex (rotIdx (finRotate B.C.length i)), (B.st (rotIdx i)).vR), ((B.st (rotIdx i)).vR, B.C.vertex (rotIdx i))}; rw [hRotFin i]; exact B.hDssDir (rotIdx i)
      hSddDir := fun i r => B.hSddDir (rotIdx i) r
    }, hCLen, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have hDddCases : (dddFaces D).card = 0 ∨ (dddFaces D).card = 1 := by have := B.hDddLe1; omega
  have hStepEnds (i : Fin B.C.length) (r : Nat) (hr : r < (B.st i).ddsF.length) :
      (r = 0 → (B.st i).ddsV[r]'(by rw [(B.st i).hLen]; omega) = (B.st i).vL) ∧
      (r + 1 = (B.st i).ddsF.length → (B.st i).ddsV[r + 1]'(by rw [(B.st i).hLen]; omega) = (B.st i).vR) := by
    refine ⟨fun h0 => ?_, fun hE => ?_⟩
    · subst h0; have hh := (B.st i).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(B.st i).hLen]; omega)] at hh; exact Option.some.inj hh
    · have hl := (B.st i).ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(B.st i).hLen]; omega)] at hl
      simp only [show (B.st i).ddsV.length - 1 = r + 1 by rw [(B.st i).hLen]; omega] at hl; exact Option.some.inj hl
  have hVL_eq_vR (i : Fin B.C.length) (h0 : (B.st i).ddsF.length = 0) : (B.st i).vL = (B.st i).vR := by
    have h1 := (B.st i).ddsV_head; have h2 := (B.st i).ddsV_last; have hl : (B.st i).ddsV.length = 1 := by rw [(B.st i).hLen, h0]
    cases hv : (B.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => rw [hv] at h1 h2; simp at h1 h2; exact h1.symm.trans h2 | cons _ _ => simp [hv] at hl
  have hMemV0 (i : Fin B.C.length) (h0 : (B.st i).ddsF.length = 0) (z : Fin D.m) : z ∈ (B.st i).ddsV ↔ z = (B.st i).vL := by
    have h1 := (B.st i).ddsV_head; have hl : (B.st i).ddsV.length = 1 := by rw [(B.st i).hLen, h0]
    cases hv : (B.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => rw [hv] at h1; simp at h1; simp [h1] | cons _ _ => simp [hv] at hl
  have hMemV1 (i : Fin B.C.length) (h1 : (B.st i).ddsF.length = 1) (z : Fin D.m) : z ∈ (B.st i).ddsV ↔ z = (B.st i).vL ∨ z = (B.st i).vR := by
    have ha := (B.st i).ddsV_head; have hb := (B.st i).ddsV_last; have hl : (B.st i).ddsV.length = 2 := by rw [(B.st i).hLen, h1]
    cases hv : (B.st i).ddsV with | nil => simp [hv] at hl | cons x xs => cases xs with | nil => simp [hv] at hl | cons y ys =>
      cases ys with | nil => rw [hv] at ha hb; simp at ha hb; simp [ha, hb] | cons _ _ => simp [hv] at hl
  have hMemV2 (i : Fin B.C.length) (h2 : (B.st i).ddsF.length = 2) (z : Fin D.m) :
      z ∈ (B.st i).ddsV ↔ z = (B.st i).vL ∨ z = (B.st i).ddsV[1]'(by rw [(B.st i).hLen]; omega) ∨ z = (B.st i).vR := by
    have ha := (B.st i).ddsV_head; have hb := (B.st i).ddsV_last; have hl : (B.st i).ddsV.length = 3 := by rw [(B.st i).hLen, h2]
    have h0 : (B.st i).ddsV[0]'(by omega) = (B.st i).vL := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha
    have h2' : (B.st i).ddsV[2]'(by omega) = (B.st i).vR := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb; simp [show (B.st i).ddsV.length - 1 = 2 by omega] at hb; exact hb
    exact ⟨fun hz => by
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2'),
      fun hz => by
        rcases hz with rfl | rfl | rfl
        · rw [← h0]; exact List.getElem_mem _
        · exact List.getElem_mem _
        · rw [← h2']; exact List.getElem_mem _⟩
  have mkZBij (z0 z1 z2 : Fin D.m) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) (h02 : z0 ≠ z2)
      (h0D : z0 ∈ DeepSites D) (h1D : z1 ∈ DeepSites D) (h2D : z2 ∈ DeepSites D) :
      Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    Equiv.ofBijective (fun k : Fin 3 => match k with | ⟨0, _⟩ => ⟨z0, h0D⟩ | ⟨1, _⟩ => ⟨z1, h1D⟩ | ⟨2, _⟩ => ⟨z2, h2D⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => by
        fin_cases a <;> fin_cases b <;> dsimp at h
        · rfl
        · exact (h01 (congrArg Subtype.val h)).elim
        · exact (h02 (congrArg Subtype.val h)).elim
        · exact (h01 (congrArg Subtype.val h).symm).elim
        · rfl
        · exact (h12 (congrArg Subtype.val h)).elim
        · exact (h02 (congrArg Subtype.val h).symm).elim
        · exact (h12 (congrArg Subtype.val h).symm).elim
        · rfl, by rw [Fintype.card_fin, Fintype.card_coe, hDeepCard]⟩)
  rcases hDddCases with hF0 | hF1
  · exact d3_c1_zero_f0_sig D hT ha0 hm30 hd3 hK hDegBnd B hCLen hKPos s0 hDeepCard hDeepDegEq hRotRing mkShifted hStepEnds hVL_eq_vR hF0
  · exact d3_c1_zero_f1_sig D hT ha0 hm30 hd3 hK hDegBnd B hCLen hKPos s0 hDeepCard hDeepDegEq hRotRing mkShifted hF1

private noncomputable def reflectD3Star (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (B : D3BaseCycle D hd3) (i : Fin B.C.length)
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
    fOut_dss := by simp only [dssFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and, reflectFaceEquiv_val]; rw [hDeep']; exact (Finset.mem_filter.mp st0.fIn_dss).2
    fOut_val := by change st0.fIn.val = _; rw [st0.fIn_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    fOut_dir := reflectCover_directedEdge_swap D st0.fIn st0.fIn_dir
    fIn_dss := by simp only [dssFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and, reflectFaceEquiv_val]; rw [hDeep']; exact (Finset.mem_filter.mp st0.fOut_dss).2
    fIn_val := by change st0.fOut.val = _; rw [st0.fOut_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    fIn_dir := reflectCover_directedEdge_swap D st0.fOut st0.fOut_dir
    ddsLen_eq := by simp only [List.length_map, List.length_reverse]; rw [st0.ddsLen_eq]; unfold deepDegree; rw [reflectCover_neighbors, hDeep']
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
      simp only [i1, i2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    ddsF_nodup := List.Nodup.map (reflectFaceEquiv D).injective (List.nodup_reverse.mpr st0.ddsF_nodup)
    ddsF_iff := fun f' => by
      simp only [List.mem_map, List.mem_reverse, Finset.mem_inter, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces,
        Finset.mem_filter, Finset.mem_univ, true_and, ddsFaces, actualDelaunayFaces]
      have hIf := st0.ddsF_iff ((reflectFaceEquiv D).symm f')
      simp only [Finset.mem_inter, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces,
        Finset.mem_filter, Finset.mem_univ, true_and, ddsFaces, actualDelaunayFaces] at hIf
      constructor
      · rintro ⟨f, hf, rfl⟩
        have h := (st0.ddsF_iff f).mp hf
        simp only [Finset.mem_inter, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces,
          Finset.mem_filter, Finset.mem_univ, true_and, ddsFaces, actualDelaunayFaces] at h
        rw [show (reflectFaceEquiv D f).val = f.val from rfl, hDeep']; exact h
      · intro h; rw [hDeep'] at h; exact ⟨(reflectFaceEquiv D).symm f', hIf.mpr h, (reflectFaceEquiv D).apply_symm_apply f'⟩ }

private theorem reflectD3BaseCycle_spec (D : C30) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3) (B : D3BaseCycle D hd3) :
    ∃ (B' : D3BaseCycle (reflectCover D) ((reflectCover_deepCount D).trans hd3))
      (hL : B'.C.length = B.C.length),
      ∀ (u : Fin B.C.length),
        let revIdx : Fin B.C.length := ⟨(B.C.length - 1 - u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
        B'.C.vertex (u.cast hL.symm) = B.C.vertex revIdx ∧
        (B'.st (u.cast hL.symm)).vR = (B.st revIdx).vL ∧
        (B'.st (u.cast hL.symm)).ddsF = ((B.st revIdx).ddsF.reverse.map (reflectFaceEquiv D)) ∧
        (B'.st (u.cast hL.symm)).ddsV = (B.st revIdx).ddsV.reverse := by
  let D' := reflectCover D
  let hT' := reflectCover_residualTarget D hT
  let revIdx (i : Fin B.C.length) : Fin B.C.length :=
    ⟨(B.C.length - 1 - i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
  have hRevInv (j : Fin B.C.length) : revIdx (revIdx j) = j := Fin.ext (by
    dsimp [revIdx]; have := j.isLt
    rw [Nat.mod_eq_of_lt (show B.C.length - 1 - j.val < B.C.length by omega),
        Nat.mod_eq_of_lt (show B.C.length - 1 - (B.C.length - 1 - j.val) < B.C.length by omega)]
    omega)
  have hRevInj : Function.Injective revIdx := fun a b h => by
    have := congrArg revIdx h; rwa [hRevInv, hRevInv] at this
  have hRevFin (i : Fin B.C.length) :
      revIdx (finRotate B.C.length i) = (finRotate B.C.length).symm (revIdx i) := by
    apply (finRotate B.C.length).injective; rw [(finRotate B.C.length).apply_symm_apply]
    apply Fin.ext; rw [finRotate_val]; dsimp [revIdx]; rw [finRotate_val]; have hi := i.isLt
    by_cases c : i.val + 1 < B.C.length
    · rw [Nat.mod_eq_of_lt c,
          Nat.mod_eq_of_lt (show B.C.length - 1 - (i.val + 1) < B.C.length by omega),
          show B.C.length - 1 - (i.val + 1) + 1 = B.C.length - 1 - i.val by omega]
    · rw [show i.val + 1 = B.C.length by omega, Nat.mod_self, Nat.sub_zero,
          Nat.mod_eq_of_lt (show B.C.length - 1 < B.C.length by omega),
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
    · simp only [dssFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and, reflectFaceEquiv_val]
      rw [hDeep']
      exact (Finset.mem_filter.mp (B.st (revIdx i)).fIn_dss).2
    · rw [hDeep']; exact Finset.disjoint_left.mp (disjoint_shell_deep D) (B.hS _)
    · rw [hDeep']; exact Finset.disjoint_left.mp (disjoint_shell_deep D) (B.hS _)
    · rw [hRevFin i, B.hPrev (revIdx i)]; exact reflectCover_directedEdge_swap D _ (B.st (revIdx i)).fIn_dir
  let C' : SimpleCycle (deepRingEdges D') :=
    SimpleCycle.mk B.C.length B.C.length_pos (fun i => B.C.vertex (revIdx i))
      (B.C.vertex_injective.comp hRevInj) hEdgeR
  have hDS' : deepShellSites D' = deepShellSites D :=
    DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_deepShellSites D
  have hImgC' : Finset.univ.image C'.vertex = deepShellSites D' := by
    rw [hDS', ← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨i, hi⟩ => ⟨revIdx i, hi⟩, fun ⟨j, hj⟩ => ⟨revIdx j, by rwa [hRevInv]⟩⟩
  have hMemR (i : Fin B.C.length) : B.C.vertex (revIdx i) ∈ deepShellSites (reflectCover D) := by
    rw [hDS', ← B.hImgDS]; exact Finset.mem_image.mpr ⟨revIdx i, Finset.mem_univ _, rfl⟩
  let st' (i : Fin B.C.length) : DeepRingStarData (reflectCover D) (B.C.vertex (revIdx i)) :=
    reflectD3Star D hT hm30 hd3 B i revIdx hEdgeR hRevFin hRevSym (hMemR i)
  have hDdsCard : (ddsFaces D').card = (ddsFaces D).card := Finset.card_bij (fun f' _ => (reflectFaceEquiv D).symm f')
    (fun f' hf' => by simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at hf' ⊢; rwa [← hDeep'])
    (fun _ _ _ _ h => (reflectFaceEquiv D).symm.injective h)
    (fun f hf => ⟨reflectFaceEquiv D f, by simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; rw [show (reflectFaceEquiv D f).val = f.val from rfl, hDeep']; exact hf, rfl⟩)
  let B' : D3BaseCycle D' ((reflectCover_deepCount D).trans hd3) := {
    C := C', hGe4 := B.hGe4, st := st', hImgDS := hImgC',
    hS := fun i => by rw [reflectCover_ShellSites]; exact B.hS (revIdx i)
    hNext := fun i => by show B.C.vertex (revIdx (finRotate B.C.length i)) = (B.st (revIdx i)).sPrev; rw [hRevFin i]; exact B.hPrev (revIdx i)
    hPrev := fun i => by show B.C.vertex (revIdx ((finRotate B.C.length).symm i)) = (B.st (revIdx i)).sNext; rw [hRevSym i]; exact B.hNext (revIdx i)
    hVRL := fun i => by
      show (B.st (revIdx i)).vL = (B.st (revIdx (finRotate B.C.length i))).vR
      rw [hRevFin i]
      have h := B.hVRL ((finRotate B.C.length).symm (revIdx i))
      rw [(finRotate B.C.length).apply_symm_apply] at h; exact h.symm
    hFOutInj := fun a b h => hRevInj (by
      have hE : (B.st (revIdx a)).fIn = (B.st (revIdx b)).fIn := (reflectFaceEquiv D).injective h
      have hMk (j : Fin B.C.length) : (B.st ((finRotate B.C.length).symm j)).fOut = (B.st j).fIn := by
        have hOut := (B.st ((finRotate B.C.length).symm j)).fOut_dir
        rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at hOut
        have hIn := (B.st j).fIn_dir
        rw [← B.hPrev] at hIn
        exact directed_edge_unique D.normalizedCover _ _ (B.C.vertex ((finRotate B.C.length).symm j), B.C.vertex j) hOut hIn
      exact (finRotate B.C.length).symm.injective (B.hFOutInj ((hMk (revIdx a)).trans (hE.trans (hMk (revIdx b)).symm))))
    hDdsUniq := fun f' hf' => by
      have hf : (reflectFaceEquiv D).symm f' ∈ ddsFaces D := by
        simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at hf' ⊢; rwa [← hDeep']
      obtain ⟨j, hj, hU⟩ := B.hDdsUniq _ hf
      refine ⟨revIdx j, by show f' ∈ (B.st (revIdx (revIdx j))).ddsF.reverse.map (reflectFaceEquiv D); rw [hRevInv]; exact List.mem_map.mpr ⟨_, List.mem_reverse.mpr hj, (reflectFaceEquiv D).apply_symm_apply f'⟩, fun k hk => ?_⟩
      obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hk
      have hgE : g = (reflectFaceEquiv D).symm f' := (reflectFaceEquiv D).injective (hgf.trans ((reflectFaceEquiv D).apply_symm_apply f').symm)
      rw [hgE] at hg; have := hU (revIdx k) (List.mem_reverse.mp hg)
      exact hRevInj (this.trans (hRevInv j).symm)
    hSumDds := by
      let e : Fin B.C.length ≃ Fin B.C.length := Equiv.ofBijective revIdx ((Fintype.bijective_iff_injective_and_card revIdx).mpr ⟨hRevInj, rfl⟩)
      rw [hDdsCard]
      exact (Fintype.sum_equiv e (fun i => (st' i).ddsF.length) (fun k => (B.st k).ddsF.length) fun i => by
        show ((B.st (revIdx i)).ddsF.reverse.map (reflectFaceEquiv D)).length = (B.st (revIdx i)).ddsF.length
        rw [List.length_map, List.length_reverse]).trans B.hSumDds
    hEulerD := by rw [hDdsCard, reflectCover_dddFaces_card]; exact B.hEulerD
    hDddLe1 := by rw [reflectCover_dddFaces_card]; exact B.hDddLe1
    hDssDir := fun i => by
      have hV : (st' i).fOut.val = {C'.vertex i, C'.vertex (finRotate C'.length i), (st' i).vR} := by
        change (B.st (revIdx i)).fIn.val = _
        rw [(B.st (revIdx i)).fIn_val, show C'.vertex (finRotate C'.length i) = (B.st (revIdx i)).sPrev by
          show B.C.vertex (revIdx (finRotate B.C.length i)) = _; rw [hRevFin i]; exact B.hPrev (revIdx i)]
        ext x; simp only [C', st', Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
      exact dirE_of_val_and_edge hV (by
        show (B.C.vertex (revIdx i), B.C.vertex (revIdx (finRotate B.C.length i))) ∈ _
        rw [hRevFin i, B.hPrev (revIdx i)]; exact reflectCover_directedEdge_swap D _ (B.st (revIdx i)).fIn_dir)
    hSddDir := fun i r => by
      let st0 := B.st (revIdx i); let r0 := st0.ddsF.length - 1 - r.val
      have hR : r.val < st0.ddsF.length := by
        have := r.isLt; dsimp only [st', reflectD3Star, st0] at this; simpa only [List.length_map, List.length_reverse] using this
      have hr0 : r0 < st0.ddsF.length := by omega
      have hD0 := B.hSddDir (revIdx i) ⟨r0, hr0⟩; dsimp only at hD0
      have hF : (st' i).ddsF[r.val]'r.isLt = reflectFaceEquiv D (st0.ddsF[r0]'hr0) := by
        change (st0.ddsF.reverse.map (reflectFaceEquiv D))[r.val]'(by simp only [List.length_map, List.length_reverse]; exact hR) = _
        simp only [List.getElem_map, List.getElem_reverse]; rfl
      have h1 : (st' i).ddsV[r.val + 1]'(by rw [(st' i).hLen]; omega) = st0.ddsV[r0]'(by rw [st0.hLen]; dsimp only [r0]; omega) := by
        have hIdx : st0.ddsV.length - 1 - (r.val + 1) = r0 := by rw [st0.hLen]; dsimp only [r0]; omega
        change st0.ddsV.reverse[r.val + 1]'(by simp only [List.length_reverse]; rw [st0.hLen]; omega) = _
        simp only [List.getElem_reverse, hIdx]
      have h2 : (st' i).ddsV[r.val]'(by rw [(st' i).hLen]; omega) = st0.ddsV[r0 + 1]'(by rw [st0.hLen]; dsimp only [r0]; omega) := by
        have hIdx : st0.ddsV.length - 1 - r.val = r0 + 1 := by rw [st0.hLen]; dsimp only [r0]; omega
        change st0.ddsV.reverse[r.val]'(by simp only [List.length_reverse]; rw [st0.hLen]; omega) = _
        simp only [List.getElem_reverse, hIdx]
      rw [hF, h1, h2]
      ext e; simp only [dirE, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; have hr' := reflectCover_dirE_symm he
        rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D (st0.ddsF[r0]'hr0)) = st0.ddsF[r0]'hr0 from rfl] at hr'
        change (e.2, e.1) ∈ dirE (st0.ddsF[r0]'hr0) at hr'; rw [hD0] at hr'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
        rcases hr' with h | h | h
        · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      · intro he
        rcases he with rfl | rfl | rfl
        · exact reflectCover_directedEdge_swap D _ (by change _ ∈ dirE _; rw [hD0]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl))
        · exact reflectCover_directedEdge_swap D _ (by change _ ∈ dirE _; rw [hD0]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl))
        · exact reflectCover_directedEdge_swap D _ (by change _ ∈ dirE _; rw [hD0]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl) }
  exact ⟨B', rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Unconditional `D3CleanCoreAlign` Producer from `checkCyclicDPCoversCoreSigs`**
(automatically reflects `D` when the catalog matches with `mirror = true`!). -/
theorem d3CleanCoreAlign_of_catalog_coreSig {sis : List Nat} {f K dMin dMax : Nat}
    (hCat : checkCyclicDPCoversCoreSigs sis f (enumD3F0CoreSig K dMin dMax) = true ∧ f = 0 ∨
            checkCyclicDPCoversCoreSigs sis f (enumD3F1CoreSig K dMin dMax) = true ∧ f = 1)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    (hK : shellCount D = K) (hF : (dddFaces D).card = f)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) :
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
          Nonempty (D3CleanCoreAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF) := by
  obtain ⟨B, hCLen, s0, zBij, sig, hSigLen, hRing, hMatch, hCase⟩ :=
    d3_c1_zero_extract_sig D hT ha0 hm30 hd3 hc1 hc2 hBnd hK hDegBnd
  have hSigIn : sig ∈ (if f = 0 then enumD3F0CoreSig K dMin dMax else enumD3F1CoreSig K dMin dMax) := by
    rcases hCat with ⟨_, hf0⟩ | ⟨_, hf1⟩
    · rw [ite_eq_left hf0]; exact (hCase.resolve_right fun h => by omega).2
    · rw [ite_eq_right (by omega)]; exact (hCase.resolve_left fun h => by omega).2.1
  have hOk' : checkCyclicDPCoversCoreSigs sis f (if f = 0 then enumD3F0CoreSig K dMin dMax else enumD3F1CoreSig K dMin dMax) = true := by
    rcases hCat with ⟨ho, hf0⟩ | ⟨ho, hf1⟩ <;> [rwa [ite_eq_left hf0]; rwa [ite_eq_right (by omega)]]
  unfold checkCyclicDPCoversCoreSigs at hOk'
  have hAny := List.any_eq_true.mp (List.all_eq_true.mp hOk' sig hSigIn)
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
      unfold checkSkelMatchesCoreSig at hSkM
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hSkM
      rcases hSkM with ⟨⟨⟨⟨⟨⟨⟨_, hdSk⟩, hKK'⟩, hKpK'⟩, hEarsE⟩, hDddSz⟩, hI2fId⟩, sh, hShLt, hDirOr⟩
      have hKK : K = sk.K := hSigLen.symm.trans hKK'.symm
      have hK4 : 4 ≤ sk.K := P3.hK
      have hKPos : 0 < sk.K := by omega
      have hI2f (u : Nat) (hu : u < sk.K) : sk.i2f.getD u 0 = u := hI2fId u (by rw [hSigLen, hKK]; exact hu)
      have hRotLen : (d3RotSig (d3SigOfSkel sk) sh).length = sk.K := by
        have hSL : (d3SigOfSkel sk).length = sk.K := by simp [d3SigOfSkel]
        have hShL : sh < sk.K := by rw [hSigLen, hKK] at hShLt; exact hShLt
        simp [d3RotSig, List.length_append, List.length_drop, List.length_take, hSL]; omega
      have hShLtK : sh < sk.K := by rw [hSigLen, hKK] at hShLt; exact hShLt
      have hSigLenK : sig.length = sk.K := hSigLen.trans hKK
      have hZPermOk (pk : Nat) (k : Nat) (hk : k < 3) :
          let pEq := d3Perm3_equiv pk
          let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} :=
            ((Fin.castOrderIso P3.hd).toEquiv.trans pEq.symm).trans zBij
          d3Perm3 pk k % 3 < 3 ∧
          (deepBij ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij ⟨k, hk⟩).val := by
        intro pEq deepBij
        have hLt : d3Perm3 pk k < 3 := d3Perm3_lt pk k hk
        refine ⟨Nat.mod_lt _ (by decide), ?_⟩
        dsimp [deepBij]; congr 1
        have hAp : pEq ⟨k, hk⟩ = ⟨d3Perm3 pk k, hLt⟩ := Fin.ext rfl
        have hSym : pEq.symm ⟨d3Perm3 pk k % sk.d, by rw [P3.hd]; exact Nat.mod_lt _ (by decide)⟩ = ⟨k, hk⟩ :=
          pEq.injective (by rw [pEq.apply_symm_apply, hAp]; exact Fin.ext (by simp [P3.hd, Nat.mod_eq_of_lt hLt]))
        exact congrArg (fun x => zBij x) hSym
      have hPermInj3 (pk : Nat) (a b : Nat) (ha : a < 3) (hb : b < 3) (h : d3Perm3 pk a = d3Perm3 pk b) : a = b :=
        congrArg Fin.val ((d3Perm3_equiv pk).injective (Fin.ext h : (d3Perm3_equiv pk) ⟨a, ha⟩ = (d3Perm3_equiv pk) ⟨b, hb⟩))
      have hMkAlign (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
          (hd3_0 : deepCount D0 = 3) (hK0 : shellCount D0 = K) (B0 : D3BaseCycle D0 hd3_0) (hCLen0 : B0.C.length = K)
          (s0_0 : Nat) (zBij0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0})
          (sig0 : D3CoreSig) (hSigL0 : sig0.length = sk.K)
          (hRing0 : ∀ u : Fin K, canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false u = B0.C.vertex (u.cast hCLen0.symm))
          (hMatch0 : ∀ u : Fin K,
            let stU := B0.st (u.cast hCLen0.symm); let (zU, eU) := sig0.getD u.val default
            stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val)
          (hF0Card : (dddFaces D0).card = f)
          (hSigLt3_ext : ∀ x ∈ sig0, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3)
          (pk : Nat)
          (hPEq0 : d3PermEq (d3Perm3 pk) sig0 (d3RotSig (d3SigOfSkel sk) sh) = true)
          (hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size,
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} := ((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv pk).symm).trans zBij0
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D0.Face, g ∈ dddFaces D0 ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}) :
          let skShift := (s0_0 + sk.K - sh % sk.K) % sk.K
          Nonempty (D3CleanCoreAlign D0 hT0 ha00 sk cert.modeId (hK0.trans hKK) skShift hWF) := by
        intro skShift
        let pEq := d3Perm3_equiv pk
        let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} := ((Fin.castOrderIso P3.hd).toEquiv.trans pEq.symm).trans zBij0
        let uShift := (sk.K - sh % sk.K) % sk.K
        have hZOk (k : Nat) (hk : k < 3) :
            (deepBij ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij0 ⟨k, hk⟩).val := by
          have hLt : d3Perm3 pk k < 3 := d3Perm3_lt pk k hk
          dsimp [deepBij]; congr 1
          exact congrArg zBij0 (pEq.injective (by rw [pEq.apply_symm_apply]; exact Fin.ext (by change d3Perm3 pk k % sk.d = d3Perm3 pk k; rw [P3.hd, Nat.mod_eq_of_lt hLt])))
        have hZEq (k1 k2 : Nat) (hk1 : k1 < 3) (hEqP : d3Perm3 pk k1 = k2) :
            (zBij0 ⟨k1, hk1⟩).val = (deepBij ⟨k2 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := by
          rw [← hEqP]; exact (hZOk k1 hk1).symm
        have hPE := by unfold d3PermEq at hPEq0; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hPEq0; exact hPEq0.2
        have hUOf (i : Fin sk.Kp) :
            let uK : Nat := (uShift + i.val) % sk.K
            (sh + uK) % sk.K = i.val ∧
            (d3RotSig (d3SigOfSkel sk) sh).getD uK default = (d3SigOfSkel sk).getD i.val default := by
          intro uK; have hiLt : i.val < sk.K := by
            have hKpK : sk.Kp = sk.K := by change sk.Kp = sig.length at hKpK'; change sk.K = sig.length at hKK'; rw [hKpK', hKK']
            exact hKpK ▸ i.isLt
          have h1 : (sh + uK) % sk.K = i.val := by
            have hsM : sh % sk.K < sk.K := Nat.mod_lt _ hKPos
            have hE : uK = (i.val + sk.K - sh % sk.K) % sk.K := by
              dsimp [uK, uShift]
              by_cases hs0 : sh % sk.K = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.add_mod_right]
              · rw [Nat.mod_eq_of_lt (by omega : sk.K - sh % sk.K < sk.K),
                    show sk.K - sh % sk.K + i.val = i.val + sk.K - sh % sk.K by omega]
            rw [hE]; exact mod_add_sub_eq hKPos hiLt (s := sh)
          have hSL : (d3SigOfSkel sk).length = sk.K := by simp [d3SigOfSkel]
          have hG := d3RotSig_getD (d3SigOfSkel sk) sh uK (by rw [hSL]; exact hShLtK) (by rw [hSL]; exact Nat.mod_lt _ hKPos)
          rw [hSL, h1] at hG; exact ⟨h1, hG⟩
        have hEarsSz0 : sk.ears.size = 0 := by
          have hEE : sk.ears.isEmpty = true := hEarsE
          cases ha : sk.ears with | mk l =>
          cases l with | nil => rfl | cons _ _ => rw [ha] at hEE; simp [Array.isEmpty] at hEE
        have hKpK : sk.Kp = sk.K := by
          have h1 : sk.Kp = sig.length := hKpK'; have h2 : sk.K = sig.length := hKK'; exact h1.trans h2.symm
        have hDddSz' : sk.dddEdgeNbrs.size = f := hDddSz
        refine ⟨d3CleanCoreAlign_of_base D0 hT0 ha00 hd3_0 hK0 B0 sk cert.modeId hKK skShift hWF deepBij uShift ?_ (by rw [hCLen0, hKK, hKpK]) ?_ ?_ hDDD0 (fun h0 => by rw [hF0Card, ← hDddSz', h0]) (fun e => absurd (lt_of_lt_of_eq e.isLt hEarsSz0) (Nat.not_lt_zero _)) (fun e => absurd (lt_of_lt_of_eq e.isLt hEarsSz0) (Nat.not_lt_zero _)) (fun e => absurd (lt_of_lt_of_eq e.isLt hEarsSz0) (Nat.not_lt_zero _))⟩
        · intro u; have hiLt : u.val < sk.K := by
            have hKpK : sk.Kp = sk.K := by have h1 : sk.Kp = sig.length := hKpK'; have h2 : sk.K = sig.length := hKK'; exact h1.trans h2.symm
            exact hKpK ▸ u.isLt
          have hI : sk.i2f.getD u.val 0 = u.val := hI2f u.val hiLt
          have hSL : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨sk.i2f.getD u.val 0, P3.hI2fLt u.val u.isLt⟩ =
              canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(uShift + u.val) % K, Nat.mod_lt _ (hK0 ▸ shellCount_pos_of_residual D0 hT0)⟩ := by
            have hE : skShift = (s0_0 + K - sh % K) % K := by simp [skShift, hKK]
            have hR := cRing_shift_add D0 hT0 ha00 hK0 s0_0 sh ((uShift + u.val) % K) (Nat.mod_lt _ (hK0 ▸ shellCount_pos_of_residual D0 hT0))
            have hMod : (sh + (uShift + u.val) % K) % K = u.val := by
              have h := (hUOf u).1; rw [← hKK] at h; exact h
            rw [show canonicalDihedralRing D0 hT0 ha00 (hK0.trans hKK) skShift false ⟨sk.i2f.getD u.val 0, P3.hI2fLt u.val u.isLt⟩ =
                canonicalDihedralRing D0 hT0 ha00 hK0 ((s0_0 + K - sh % K) % K) false ⟨(sh + (uShift + u.val) % K) % K, Nat.mod_lt _ (hK0 ▸ shellCount_pos_of_residual D0 hT0)⟩ by
              subst hKK; congr 1; exact Fin.ext (by dsimp; rw [hI, hMod])]
            exact hR
          rw [hSL, hRing0]; congr 1; exact Fin.ext (by simp [hCLen0, hKK])
        · intro u; have hiLt : u.val < sk.K := by
            have hKpK : sk.Kp = sk.K := by have h1 : sk.Kp = sig.length := hKpK'; have h2 : sk.K = sig.length := hKK'; exact h1.trans h2.symm
            exact hKpK ▸ u.isLt
          have hI : sk.i2f.getD u.val 0 = u.val := hI2f u.val hiLt
          set uK := (uShift + u.val) % sk.K
          have hP := hPE uK (by rw [hSigL0]; exact Nat.mod_lt _ hKPos)
          rw [(hUOf u).2] at hP
          have hSkG : (d3SigOfSkel sk).getD u.val default = (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD u.val #[]).map fun (a, b, _, _, _) => (a, b)) := by
            simp [d3SigOfSkel, List.getD, hiLt]
          rw [hSkG] at hP
          have hM := hMatch0 ⟨uK, by rw [hKK]; exact Nat.mod_lt _ hKPos⟩
          have hM' : let stU := B0.st ⟨(uShift + u.val) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩
              let (zU, eU) := sig0.getD uK default
              stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
              ∀ j (hj : j < stU.ddsF.length),
                stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
            have hAuxM (i1 i2 : Fin B0.C.length) (h : i1 = i2) :
                (let stU := B0.st i1; let (zU, eU) := sig0.getD uK default
                 stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
                 ∀ j (hj : j < stU.ddsF.length),
                   stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                   stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) →
                (let stU := B0.st i2; let (zU, eU) := sig0.getD uK default
                 stU.vR = (zBij0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
                 ∀ j (hj : j < stU.ddsF.length),
                   stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                   stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val) := by
              subst h; exact id
            exact hAuxM _ _ (Fin.ext (by simp [uK, hCLen0, hKK])) hM
          rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM' hP; dsimp only at hM' hP
          rw [hI]; have hSzEq : eU.size = (sk.sddEdgeNbrs.getD u.val #[]).size := by
            have := congrArg Array.size hP.2; simpa using this
          refine ⟨hM'.2.1.trans hSzEq, fun j hj => ?_⟩
          have hjS : j < (sk.sddEdgeNbrs.getD u.val #[]).size := by omega
          have hjE : j < eU.size := by omega
          have hPairJ := congrArg (fun a : Array (Nat × Nat) => a.getD j default) hP.2
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < (eU.map _).size by simpa using hjE),
            Array.getElem_map, Option.getD_some] at hPairJ
          have hE1 : (eU.getD j default) = eU[j]'hjE := by simp [Array.getD, hjE]
          rcases hSx : (sk.sddEdgeNbrs.getD u.val #[]).getD j default with ⟨du, dv, fd, fsv, fsu⟩
          have hSx' : (sk.sddEdgeNbrs.getD u.val #[])[j]'hjS = (du, dv, fd, fsv, fsu) := by
            have : (sk.sddEdgeNbrs.getD u.val #[]).getD j default = (sk.sddEdgeNbrs.getD u.val #[])[j]'hjS := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjS, Option.getD_some]
            exact this.symm.trans hSx
          have hPairJ' : (d3Perm3 pk (eU[j]'hjE).1, d3Perm3 pk (eU[j]'hjE).2) = (du, dv) := by
            have h1 := hPairJ
            simp only [← Array.getD_eq_getD_getElem?] at h1
            rw [Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (show j < ((sk.sddEdgeNbrs.getD u.val #[]).map _).size by simpa using hjS),
                Array.getElem_map, Option.getD_some, hSx'] at h1
            exact h1
          simp only [Prod.mk.injEq] at hPairJ'
          have hmJ := hM'.2.2 j hj; rw [hE1] at hmJ
          have hMemS : sig0.getD uK default ∈ sig0 := by
            rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact Nat.mod_lt _ hKPos)]; exact List.getElem_mem _
          rw [hG] at hMemS
          have hD1Lt : (eU[j]'hjE).1 < 3 := ((hSigLt3_ext _ hMemS).2 _ (Array.getElem_mem_toList hjE)).1
          have hD2Lt : (eU[j]'hjE).2 < 3 := ((hSigLt3_ext _ hMemS).2 _ (Array.getElem_mem_toList hjE)).2
          exact ⟨hmJ.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD1Lt]; exact hPairJ'.1)),
                 hmJ.2.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD2Lt]; exact hPairJ'.2))⟩
        · intro u; have hiLt : u.val < sk.K := by
            have hKpK : sk.Kp = sk.K := by have h1 : sk.Kp = sig.length := hKpK'; have h2 : sk.K = sig.length := hKK'; exact h1.trans h2.symm
            exact hKpK ▸ u.isLt
          set uK := (uShift + u.val) % sk.K
          have hP := hPE uK (by rw [hSigL0]; exact Nat.mod_lt _ hKPos)
          rw [(hUOf u).2] at hP
          have hSkG : (d3SigOfSkel sk).getD u.val default = (sk.dssDeep.getD u.val 0, (sk.sddEdgeNbrs.getD u.val #[]).map fun (a, b, _, _, _) => (a, b)) := by
            simp [d3SigOfSkel, List.getD, hiLt]
          rw [hSkG] at hP
          have hM := hMatch0 ⟨uK, by rw [hKK]; exact Nat.mod_lt _ hKPos⟩
          have hMv : (B0.st ⟨(uShift + u.val) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩).vR =
              (zBij0 ⟨(sig0.getD uK default).1 % 3, Nat.mod_lt _ (by decide)⟩).val := by
            have hEq : (⟨uK, by rw [hKK]; exact Nat.mod_lt _ hKPos⟩ : Fin K).cast hCLen0.symm = ⟨(uShift + u.val) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩ :=
              Fin.ext (by simp [uK, hCLen0, hKK])
            rw [← hEq]; exact hM.1
          rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hMv hP; dsimp only at hMv hP
          have hMemS : sig0.getD uK default ∈ sig0 := by
            rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact Nat.mod_lt _ hKPos)]; exact List.getElem_mem _
          rw [hG] at hMemS
          have hzLt : zU < 3 := (hSigLt3_ext _ hMemS).1
          exact hMv.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hzLt]; exact hP.1))
      have hSigLt3 : ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 :=
        hCase.elim (fun h => mem_enumD3F0CoreSig_lt3 h.2) (fun h => mem_enumD3F1CoreSig_lt3 h.2.1)
      rcases hDirOr with ⟨pk, hPkM, hPEq⟩ | ⟨pk, hPkM, hPEq⟩
      · -- `mirror = false`
        have hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := ((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv pk).symm).trans zBij
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D.Face, g ∈ dddFaces D ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
          have hf1 : f = 1 := by have hD' : sk.dddEdgeNbrs.size = f := hDddSz; rw [← hD', h1]
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 h1
            have hj0 : j.val = 0 := by omega
            have hEq : sk.dddEdgeNbrs.getD 0 default = sk.dddEdgeNbrs[j] := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < sk.dddEdgeNbrs.size), Option.getD_some]
              exact congrArg (fun k : Fin sk.dddEdgeNbrs.size => sk.dddEdgeNbrs[k]) (Fin.ext hj0.symm : (⟨0, by omega⟩ : Fin sk.dddEdgeNbrs.size) = j)
            exact hEq.symm.trans h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 0 ∨ pk = 1 ∨ pk = 2 := by
            rw [ite_eq_right (by omega : ¬(f = 0))] at hPkM; simpa using hPkM
          have hZ k (hk : k < 3) := (hZPermOk pk k hk).2
          refine ⟨g, hgM, ?_⟩; rw [hgD]
          rcases hPk with rfl | rfl | rfl
          · have h0 : _ = (zBij 0).val := hZ 0 (by decide)
            have h1' : _ = (zBij 1).val := hZ 1 (by decide)
            have h2 : _ = (zBij 2).val := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1' h2; rw [← h0, ← h1', ← h2]
          · have h0 : _ = (zBij 0).val := hZ 0 (by decide)
            have h1' : _ = (zBij 1).val := hZ 1 (by decide)
            have h2 : _ = (zBij 2).val := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1' h2; rw [← h0, ← h1', ← h2]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])
          · have h0 : _ = (zBij 0).val := hZ 0 (by decide)
            have h1' : _ = (zBij 1).val := hZ 1 (by decide)
            have h2 : _ = (zBij 2).val := hZ 2 (by decide)
            simp only [d3Perm3] at h0 h1' h2; rw [← h0, ← h1', ← h2]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])
        exact ⟨false, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, (s0 + sk.K - sh % sk.K) % sk.K, hSiMem, hKK, hWF,
          hMkAlign D hT ha0 hd3 hK B hCLen s0 zBij sig hSigLenK hRing hMatch hF hSigLt3 pk hPEq hDDD0⟩
      · -- `mirror = true`: reflect `D` via `reflectCover`.
        let D' := reflectCover D
        let hT' := reflectCover_residualTarget D hT
        let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
        let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
        have hF' : (dddFaces D').card = f := (reflectCover_dddFaces_card D).trans hF
        obtain ⟨sh0, _, hRevRing⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 hBnd hK
        let revIdx (i : Fin B.C.length) : Fin B.C.length := ⟨(B.C.length - 1 - i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
        obtain ⟨B', hB'Len, hB'V⟩ := reflectD3BaseCycle_spec D hT hm30 hd3 B
        have hCLen' : B'.C.length = K := hB'Len.trans hCLen
        let s0' := (sh0 + K - (s0 + K - 1) % K) % K
        let zBij' : Fin 3 ≃ {v : Fin D'.m // v ∈ DeepSites D'} := zBij.trans (Equiv.subtypeEquivRight fun _ => by rw [reflectCover_DeepSites])
        have hRing' (u : Fin K) : canonicalDihedralRing D' hT' ha0' hK' s0' false u = B'.C.vertex (u.cast hCLen'.symm) := by
          have hBVu : B'.C.vertex (u.cast hCLen'.symm) = B.C.vertex (revIdx (u.cast hCLen.symm)) := (hB'V (u.cast hCLen.symm)).1
          rw [hBVu, hRevRing (s0 + K - 1) u]; unfold canonicalDihedralRing dihedralShellRing
          have hIdxEq : dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) (s0 + K - 1) true u =
              ⟨(s0 + (K - 1 - u.val)) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ := by
            apply Fin.ext; dsimp [dihedralShellIdx]
            have hKPos' : 0 < K := hK ▸ shellCount_pos_of_residual D hT
            have hu := u.isLt; have hr := Nat.mod_lt s0 hKPos'
            have hS : s0 = (s0 / K) * K + s0 % K := by rw [Nat.mul_comm]; exact (Nat.div_add_mod s0 K).symm
            have h1 : (s0 + K - 1) % K = (s0 % K + K - 1) % K := by
              rw [show s0 + K - 1 = (s0 % K + K - 1) + (s0 / K) * K by omega, Nat.add_mul_mod_self_right]
            rw [h1]
            by_cases c0 : s0 % K = 0
            · rw [c0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
                  show K - 1 + K - u.val = (K - 1 - u.val) + K by omega, Nat.add_mod_right,
                  show s0 + (K - 1 - u.val) = (K - 1 - u.val) + (s0 / K) * K by omega, Nat.add_mul_mod_self_right]
            · rw [show s0 % K + K - 1 = (s0 % K - 1) + K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : s0 % K - 1 < K),
                  show s0 % K - 1 + K - u.val = s0 % K + (K - 1 - u.val) by omega,
                  show s0 + (K - 1 - u.val) = (s0 % K + (K - 1 - u.val)) + (s0 / K) * K by omega,
                  Nat.add_mul_mod_self_right]
          dsimp only; rw [hIdxEq]
          have hR := hRing ⟨(K - 1 - u.val) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
          rw [cRing_eq_shellRing_shift D hT ha0 hK s0 _ (Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT))] at hR
          rw [show (⟨(s0 + (K - 1 - u.val)) % K, _⟩ : Fin K) = ⟨(s0 + (K - 1 - u.val) % K) % K, _⟩ from Fin.ext (by simp [Nat.add_mod])]
          exact hR.trans (congrArg B.C.vertex (Fin.ext (by simp [revIdx, hCLen])))
        have hMatch' (u : Fin K) :
            let stU := B'.st (u.cast hCLen'.symm); let (zU, eU) := (d3RevSig sig).getD u.val default
            stU.vR = (zBij' ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zBij' ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
          have hG : (d3RevSig sig).getD u.val default =
              ((sig.getD ((K - 1 - u.val + K - 1) % K) default).1,
               ((sig.getD (K - 1 - u.val) default).2.toList.reverse.map Prod.swap).toArray) := by
            simp [d3RevSig, hSigLen, u.isLt, Nat.mod_eq_of_lt (show K - 1 - u.val < K by omega)]
          rw [hG]; let i : Fin K := ⟨K - 1 - u.val, by omega⟩
          let iP : Fin K := ⟨(i.val + K - 1) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
          have hMi := hMatch i; have hMp := hMatch iP
          have hIeq : (⟨(B.C.length - 1 - (u.cast hCLen.symm).val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = i.cast hCLen.symm :=
            Fin.ext (by dsimp [i]; rw [hCLen, Nat.mod_eq_of_lt (show K - 1 - u.val < K by omega)])
          have hSt := hB'V (u.cast hCLen.symm)
          have hStVR : (B'.st (u.cast hCLen'.symm)).vR = (B.st (i.cast hCLen.symm)).vL := by
            have h1 := hSt.2.1; rw [hIeq] at h1; exact h1
          have hStF : (B'.st (u.cast hCLen'.symm)).ddsF = ((B.st (i.cast hCLen.symm)).ddsF.reverse.map (reflectFaceEquiv D)) := by
            have h1 := hSt.2.2.1; rw [hIeq] at h1; exact h1
          have hStV : (B'.st (u.cast hCLen'.symm)).ddsV = (B.st (i.cast hCLen.symm)).ddsV.reverse := by
            have h1 := hSt.2.2.2; rw [hIeq] at h1; exact h1
          have hVR' : (B'.st (u.cast hCLen'.symm)).vR = (B.st (iP.cast hCLen.symm)).vR := by
            have h2 := B.hVRL (iP.cast hCLen.symm)
            have hFr : finRotate B.C.length (iP.cast hCLen.symm) = i.cast hCLen.symm := Fin.ext (by rw [finRotate_val]; dsimp [iP]; rw [hCLen]; exact prev_next_mod (hK ▸ shellCount_pos_of_residual D hT) i.isLt)
            rw [hFr] at h2; exact hStVR.trans h2.symm
          dsimp only at hMi hMp ⊢
          rcases hGi : sig.getD i.val default with ⟨zi, ei⟩; rcases hGp : sig.getD iP.val default with ⟨zp, ep⟩
          rw [hGi] at hMi; rw [hGp] at hMp; dsimp only at hMi hMp
          have hFLen' : (B'.st (u.cast hCLen'.symm)).ddsF.length = ei.size := by simp [hStF, hMi.2.1]
          refine ⟨hVR'.trans hMp.1, by simpa using hFLen', fun j hj => ?_⟩
          have hjE : j < ei.size := by rw [← hFLen']; exact hj
          let r0 := ei.size - 1 - j; have hr0 : r0 < ei.size := by omega
          have hPair := hMi.2.2 r0 (by rw [hMi.2.1]; exact hr0)
          have hGetJ : ((ei.toList.reverse.map Prod.swap).toArray.getD j default) = ((ei.getD r0 default).2, (ei.getD r0 default).1) := by
            rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem (by simp; exact hjE)]
            simp only [Option.getD_some, List.getElem_map, List.getElem_reverse, Array.getElem_toList]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr0, Option.getD_some]
            exact Prod.ext rfl rfl
          rw [hGetJ]
          have hLenV : (B.st (i.cast hCLen.symm)).ddsV.length = ei.size + 1 := by rw [(B.st _).hLen, hMi.2.1]
          have hV1 : (B'.st (u.cast hCLen'.symm)).ddsV[j + 1]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast hCLen.symm)).ddsV[r0]'(by omega) := by
            simp only [hStV, List.getElem_reverse]; congr 1; omega
          have hV2 : (B'.st (u.cast hCLen'.symm)).ddsV[j]'(by rw [(B'.st _).hLen]; omega) =
              (B.st (i.cast hCLen.symm)).ddsV[r0 + 1]'(by omega) := by
            simp only [hStV, List.getElem_reverse]; congr 1; omega
          exact ⟨hV1.trans hPair.2, hV2.trans hPair.1⟩
        have hDDD' : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D'.m // v ∈ DeepSites D'} := ((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv pk).symm).trans zBij'
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D'.Face, g ∈ dddFaces D' ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have h1 : sk.dddEdgeNbrs.size = 1 := by have hL := P3.hDDDLe; have hJ := j.isLt; dsimp only [sk] at hL hJ ⊢; omega
          have hf1 : f = 1 := hDddSz.symm.trans h1
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 (by dsimp only [sk]; exact h1)
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            have hEqJ : j.val = 0 := by omega
            simpa only [Fin.getElem_fin, hEqJ] using h0
          rw [hItem]; obtain ⟨g, hgM, hgD⟩ := (hCase.resolve_left fun h => by omega).2.2
          have hPk : pk = 3 ∨ pk = 4 ∨ pk = 5 := by
            rw [hf1] at hPkM; simpa using hPkM
          have hZ k (hk : k < 3) : ((((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv pk).symm).trans zBij') ⟨d3Perm3 pk k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zBij ⟨k, hk⟩).val :=
            (hZPermOk pk k hk).2
          have hgM' : reflectFaceEquiv D g ∈ dddFaces D' := by rw [reflectCover_dddFaces_eq]; exact Finset.mem_image_of_mem _ hgM
          have hgD' : dirE (reflectFaceEquiv D g) = {((zBij 0).val, (zBij 2).val), ((zBij 2).val, (zBij 1).val), ((zBij 1).val, (zBij 0).val)} := by
            ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro he; have hr := reflectCover_dirE_symm he
              rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D g) = g from rfl] at hr
              change (e.2, e.1) ∈ dirE g at hr; rw [hgD] at hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with h | h | h
              · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
              · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            · intro he
              rcases he with rfl | rfl | rfl
              · exact reflectCover_directedEdge_swap D g (by change _ ∈ dirE g; rw [hgD]; simp)
              · exact reflectCover_directedEdge_swap D g (by change _ ∈ dirE g; rw [hgD]; simp)
              · exact reflectCover_directedEdge_swap D g (by change _ ∈ dirE g; rw [hgD]; simp)
          refine ⟨reflectFaceEquiv D g, hgM', ?_⟩; rw [hgD']
          rcases hPk with rfl | rfl | rfl <;>
            (simp only [d3Perm3] at hZ
             have hz0 : (zBij 0).val = ((((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv _).symm).trans zBij') ⟨_ % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := (hZ 0 (by decide)).symm
             have hz1 : (zBij 1).val = ((((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv _).symm).trans zBij') ⟨_ % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := (hZ 1 (by decide)).symm
             have hz2 : (zBij 2).val = ((((Fin.castOrderIso P3.hd).toEquiv.trans (d3Perm3_equiv _).symm).trans zBij') ⟨_ % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := (hZ 2 (by decide)).symm
             rw [hz0, hz1, hz2]
             first | rfl | (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)))
        have hRevLen : (d3RevSig sig).length = sk.K := by simp [d3RevSig, hSigLenK]
        exact ⟨true, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, (s0' + sk.K - sh % sk.K) % sk.K, hSiMem, hKK, hWF,
          hMkAlign D' hT' ha0' ((reflectCover_deepCount D).trans hd3) hK' B' hCLen' s0' zBij' (d3RevSig sig) hRevLen hRing' hMatch' hF' (d3RevSig_lt3 hSigLt3) pk hPEq hDDD'⟩
/-! ### Section 3: `D3CapGeomAlign` Real-Cover Producer (`c2 = 1, c1 = 0, e1 = 0, q0 = 0`) -/

/-- Helper for `d3CapGeomAlign_of_cover`: the two pure shell sites `{sA0, sB0}` must be consecutive on `shellRing P`. -/
private theorem d3Cap_sssPair {D : C30} (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {M : Nat} (hM6 : 6 ≤ M) (hMPos : 0 < M)
    (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center D.interiorSites) (hPeq : P = cPatch D hT ha0) (hKFull : shellCount D = M) (hSzP : P.size = M)
    (sA0 sB0 : Fin D.m) (hABne : sA0 ≠ sB0) (hPureEq : pureShellSites D = {sA0, sB0})
    (hA0S : sA0 ∈ ShellSites D) (hB0S : sB0 ∈ ShellSites D)
    (hABadj : VoronoiAdjacent D.center sA0 sB0)
    (hSssLe2 : (sssFaces D).card ≤ 2)
    (hInSss : ∀ (t : Fin M),
      shellRing P (t.cast hKFull.symm) ∈ pureShellSites D ∨
        shellRing P ((⟨(t.val + 1) % M, Nat.mod_lt _ hMPos⟩ : Fin M).cast hKFull.symm) ∈ pureShellSites D →
      P.insideFace (t.cast hSzP.symm) ∈ sssFaces D)
    (tA0 tB0 : Fin (shellCount D)) (htA0 : shellRing P tA0 = sA0) (htB0 : shellRing P tB0 = sB0) :
    let hIdxM (t : Nat) : Fin M := ⟨t % M, Nat.mod_lt _ hMPos⟩
    let rP (t : Nat) := shellRing P ((hIdxM t).cast hKFull.symm)
    ∃ tA : Nat, tA < M ∧
      ((rP tA = sA0 ∧ rP (tA + 1) = sB0) ∨ (rP tA = sB0 ∧ rP (tA + 1) = sA0)) := by
  intro hIdxM rP
  subst hPeq
  let P := cPatch D hT ha0
  let fP (t : Nat) := P.insideFace ((hIdxM t).cast hSzP.symm)
  by_contra hNo; push Not at hNo
  have hA_ne_B : tA0.val ≠ tB0.val := fun h => hABne (htA0.symm.trans ((congrArg (shellRing P) (Fin.ext h)).trans htB0))
  have htA0L : tA0.val < M := by rw [← hKFull]; exact tA0.isLt
  have htB0L : tB0.val < M := by rw [← hKFull]; exact tB0.isLt
  have hD1 : (tB0.val + M - tA0.val) % M ≠ 1 := fun h1 => hNo tA0.val htA0L |>.1
    (by simpa [rP, hIdxM, Nat.mod_eq_of_lt htA0L] using htA0)
    (by
      have hEq : (tA0.val + 1) % M = tB0.val := by
        have := mod_add_sub_eq hMPos htB0L (s := tA0.val)
        rw [Nat.mod_eq_of_lt htA0L] at this
        change (tA0.val + (tB0.val + M - tA0.val) % M) % M = tB0.val at this
        rw [h1] at this; exact this
      have : hIdxM (tA0.val + 1) = tB0.cast hKFull := Fin.ext hEq
      simpa [rP, this] using htB0)
  have hD2 : (tA0.val + M - tB0.val) % M ≠ 1 := fun h1 => hNo tB0.val htB0L |>.2
    (by simpa [rP, hIdxM, Nat.mod_eq_of_lt htB0L] using htB0)
    (by
      have hEq : (tB0.val + 1) % M = tA0.val := by
        have := mod_add_sub_eq hMPos htA0L (s := tB0.val)
        rw [Nat.mod_eq_of_lt htB0L] at this
        change (tB0.val + (tA0.val + M - tB0.val) % M) % M = tA0.val at this
        rw [h1] at this; exact this
      have : hIdxM (tB0.val + 1) = tA0.cast hKFull := Fin.ext hEq
      simpa [rP, this] using htA0)
  -- 4 distinct rim edges incident to `{sA0, sB0}` lie in `sssFaces D` (size ≤ 2), leaving no room for edge `{sA0, sB0}`.
  let a := tA0.val; let b := tB0.val
  have haL : a < M := htA0L; have hbL : b < M := htB0L
  have hPureA : rP a ∈ pureShellSites D := by
    have : rP a = sA0 := by simpa [rP, hIdxM, Nat.mod_eq_of_lt haL] using htA0
    rw [this, hPureEq]; simp
  have hPureB : rP b ∈ pureShellSites D := by
    have : rP b = sB0 := by simpa [rP, hIdxM, Nat.mod_eq_of_lt hbL] using htB0
    rw [this, hPureEq]; simp
  have hf1 := hInSss (hIdxM (a + M - 1)) (Or.inr (by convert hPureA using 2; exact Fin.ext (by change ((a + M - 1) % M + 1) % M = a % M; rw [Nat.mod_add_mod, show a + M - 1 + 1 = a + M by omega, Nat.add_mod_right])))
  have hf2 := hInSss (hIdxM a) (Or.inl hPureA)
  have hf3 := hInSss (hIdxM (b + M - 1)) (Or.inr (by convert hPureB using 2; exact Fin.ext (by change ((b + M - 1) % M + 1) % M = b % M; rw [Nat.mod_add_mod, show b + M - 1 + 1 = b + M by omega, Nat.add_mod_right])))
  have hf4 := hInSss (hIdxM b) (Or.inl hPureB)
  have hRP_edge (t : Nat) : (rP t, rP (t + 1)) ∈ dirE (fP t) := by
    have h := P.inside_edge ((hIdxM t).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((hIdxM t).cast hSzP.symm)) = rP (t + 1) := by
      unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; change (t % M + 1) % P.size = (t + 1) % M; rw [hSzP, Nat.mod_add_mod])
    rwa [hN] at h
  have hNE_f (t : Nat) (_ht : t < M) : rP t ≠ rP (t + 1) := (dirE_owners (hRP_edge t)).2.2
  have hRP_inj (x y : Nat) (h : rP x = rP y) : x % M = y % M := by
    have := congrArg Fin.val (shellRing_inj P h); simpa [hIdxM] using this
  obtain ⟨fE, hfE1, hfE2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hABadj)
  have hTE := (touch_iff fE (edgeOfAdjacent hABadj)).mpr ⟨hfE1, hfE2⟩
  have hfEA : sA0 ∈ fE.val := hTE (by simp [edgeOfAdjacent]); have hfEB : sB0 ∈ fE.val := hTE (by simp [edgeOfAdjacent])
  have hfESss : fE ∈ sssFaces D := by
    have hfC : fE ∈ centralFaces D :=
      (mem_central_or_sso_of_two_shell_d3 D hT ha0 (Or.inl hClean) hA0S hB0S hABne hfEA hfEB).resolve_right fun hS => by
        obtain ⟨idx, _, hiEq⟩ := Finset.mem_image.mp hS
        have hOv := hiEq ▸ P.outside_vertices idx
        have hm1 := hOv ▸ hfEA; have hm2 := hOv ▸ hfEB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have h1 := hm1.elim Or.inl fun h => h.elim Or.inr fun hB => (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ P.support_outer idx) hA0S).elim
        have h2 := hm2.elim Or.inl fun h => h.elim Or.inr fun hB => (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ P.support_outer idx) hB0S).elim
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hABne (h1.trans h2.symm)
        · have haI : idx.val = a := by
            have hEq : shellRing P (idx.cast (centralPatch_size_eq_shellCount P)) = shellRing P tA0 := h1.symm.trans htA0.symm
            exact congrArg Fin.val (shellRing_inj P hEq)
          have hbI : (idx.val + 1) % M = b := by
            have hN : P.vertex (finRotate P.size idx) = rP (idx.val + 1) := by
              unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; exact congrArg (fun n => (idx.val + 1) % n) hSzP)
            have hEq : shellRing P ((hIdxM (idx.val + 1)).cast hKFull.symm) = shellRing P tB0 := by rw [hN] at h2; exact h2.symm.trans htB0.symm
            exact congrArg Fin.val (shellRing_inj P hEq)
          exact hD1 (by
            have hIdxL : idx.val < M := Nat.lt_of_lt_of_eq idx.isLt hSzP
            have hEq := add_mod_sub_cancel hMPos (by omega : 1 < M) (s := idx.val)
            rw [Nat.mod_eq_of_lt hIdxL] at hEq
            show (tB0.val + M - tA0.val) % M = 1
            rw [show tB0.val = b from rfl, show tA0.val = a from rfl, ← hbI, ← haI]; exact hEq)
        · have haI : (idx.val + 1) % M = a := by
            have hN : P.vertex (finRotate P.size idx) = rP (idx.val + 1) := by
              unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; exact congrArg (fun n => (idx.val + 1) % n) hSzP)
            have hEq : shellRing P ((hIdxM (idx.val + 1)).cast hKFull.symm) = shellRing P tA0 := by rw [hN] at h1; exact h1.symm.trans htA0.symm
            exact congrArg Fin.val (shellRing_inj P hEq)
          have hbI : idx.val = b := by
            have hEq : shellRing P (idx.cast (centralPatch_size_eq_shellCount P)) = shellRing P tB0 := h2.symm.trans htB0.symm
            exact congrArg Fin.val (shellRing_inj P hEq)
          exact hD2 (by
            have hIdxL : idx.val < M := Nat.lt_of_lt_of_eq idx.isLt hSzP
            have hEq := add_mod_sub_cancel hMPos (by omega : 1 < M) (s := idx.val)
            rw [Nat.mod_eq_of_lt hIdxL] at hEq
            rw [show tA0.val = a from rfl, show tB0.val = b from rfl, ← haI, ← hbI]; exact hEq)
        · exact hABne (h1.trans h2.symm)
    exact Finset.mem_filter.mpr ⟨hfC, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
      (Finset.mem_filter.mp (show sA0 ∈ pureShellSites D by rw [hPureEq]; simp)).2 z (Finset.mem_inter.mp hz).2
        (adjacent_of_face D fE (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hA0S) (Finset.mem_inter.mp hz).2) hfEA (Finset.mem_inter.mp hz).1))⟩
  have hV_mem (t : Nat) : rP t ∈ (fP t).val ∧ rP (t + 1) ∈ (fP t).val :=
    ⟨(dirE_owners (hRP_edge t)).1, (dirE_owners (hRP_edge t)).2.1⟩
  have hD2_ne : (b + M - a) % M ≠ 0 ∧ (b + M - a) % M ≠ 1 ∧ (b + M - a) % M ≠ M - 1 := by
    refine ⟨fun h => hA_ne_B (by
        have h1 : (a + (b + M - a % M) % M) % M = b := mod_add_sub_eq hMPos hbL (s := a)
        rw [Nat.mod_eq_of_lt haL, h] at h1; simpa [Nat.mod_eq_of_lt haL] using h1), hD1, fun h => hD2 ?_⟩
    have h1 : (a + (b + M - a % M) % M) % M = b := mod_add_sub_eq hMPos hbL (s := a)
    rw [Nat.mod_eq_of_lt haL, h] at h1
    change (a + M - b) % M = 1
    by_cases c0 : a = 0
    · rw [c0] at h1; rw [show 0 + (M - 1) = M - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h1
      rw [c0, ← h1, show 0 + M - (M - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < M)]
    · have h3 : (b + 1) % M = a := by
        rw [← h1, show a + (M - 1) = (a - 1) + M by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show a - 1 < M by omega), show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt haL]
      rw [← h3]
      have hEq := add_mod_sub_cancel hMPos (by omega : 1 < M) (s := b)
      rwa [Nat.mod_eq_of_lt hbL] at hEq
  have hDiffNe (x y : Nat) (hx : x ∈ ({a + M - 1, a, a + 1} : Finset Nat)) (hy : y ∈ ({b + M - 1, b, b + 1} : Finset Nat))
      (hEq : rP x = rP y) : (x = a + M - 1 ∧ y = b + 1) ∨ (x = a + 1 ∧ y = b + M - 1) := by
    have hm := hRP_inj x y hEq
    have h0 := hD2_ne.1; have h1 := hD2_ne.2.1; have hM1 := hD2_ne.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hModD (k1 k2 : Nat) (he : (a + k1) % M = (b + k2) % M) : (b + M - a) % M = (k1 + M - k2 % M) % M := by
      have hModL (u v : Nat) : (u % M + M - v % M) % M = (u + M - v % M) % M := by
        have hv := Nat.le_of_lt (Nat.mod_lt v hMPos)
        rw [Nat.add_sub_assoc hv (u % M), Nat.mod_add_mod, ← Nat.add_sub_assoc hv u]
      have hBmod : ((b + k2) % M + M - a) % M = ((b + M - a) % M + k2) % M := by
        have : ((b + k2) % M + M - a) % M = (b + k2 + M - a) % M := by
          have := hModL (b + k2) a; rwa [Nat.mod_eq_of_lt haL] at this
        rw [this, show b + k2 + M - a = (b + M - a) + k2 by omega, ← Nat.mod_add_mod]
      have hAmod : ((a + k1) % M + M - a) % M = k1 % M := by
        have : ((a + k1) % M + M - a) % M = (a + k1 + M - a) % M := by
          have := hModL (a + k1) a; rwa [Nat.mod_eq_of_lt haL] at this
        rw [this, show a + k1 + M - a = k1 + M by omega, Nat.add_mod_right]
      have hEq1 : ((b + M - a) % M + k2) % M = k1 % M := by
        rw [← hBmod, ← hAmod, he]
      have hS := congrArg (fun z => (z + M - k2 % M) % M) hEq1
      have hK := Nat.mod_lt (b + M - a) hMPos
      have hC : ((k2 + (b + M - a) % M) % M + M - k2 % M) % M = (b + M - a) % M :=
        add_mod_sub_cancel hMPos hK (s := k2)
      rw [show (b + M - a) % M + k2 = k2 + (b + M - a) % M by omega, hC] at hS
      exact hS.trans (hModL k1 k2)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exfalso; have := hModD (M - 1) (M - 1) (by rw [← Nat.add_sub_assoc (by omega : 1 ≤ M), ← Nat.add_sub_assoc (by omega : 1 ≤ M)]; exact hm); simp [Nat.mod_eq_of_lt (by omega : M - 1 < M)] at this; exact h0 this
    · exfalso; have := hModD (M - 1) 0 (by rw [← Nat.add_sub_assoc (by omega : 1 ≤ M)]; simpa using hm); simp [Nat.mod_eq_of_lt (by omega : M - 1 < M)] at this; exact hM1 this
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; have := hModD 0 (M - 1) (by rw [← Nat.add_sub_assoc (by omega : 1 ≤ M)]; simpa using hm); simp [Nat.mod_eq_of_lt (by omega : M - 1 < M)] at this; rw [show M - (M - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < M)] at this; exact h1 this
    · exfalso; have := hModD 0 0 (by simpa using hm); simp at this; exact h0 this
    · exfalso; have := hModD 0 1 (by simpa using hm); simp [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : M - 1 < M)] at this; exact hM1 this
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso; have := hModD 1 0 (by simpa using hm); simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at this; exact h1 this
    · exfalso; have := hModD 1 1 (by simpa using hm); simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at this; exact h0 this
  have hNe3 (c x y : Nat) (hx : x ∈ ({c + M - 1, c, c + 1} : Finset Nat)) (hy : y ∈ ({c + M - 1, c, c + 1} : Finset Nat))
      (hne : x ≠ y) : rP x ≠ rP y := fun e => by
    have hm := congrArg (fun z => (z + 1) % M) (hRP_inj x y e)
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at hm
    have hNorm (t : Nat) (ht : t ∈ ({c + M - 1, c, c + 1} : Finset Nat)) :
        ((t + 1) % M + M - c % M) % M = (if t = c + M - 1 then 0 else if t = c then 1 else 2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht
      · rw [ht, show c + M - 1 + 1 = c + M by omega, Nat.add_mod_right, show (c % M + M - c % M) % M = 0 by rw [Nat.add_sub_cancel_left, Nat.mod_self]]; simp
      · rw [ht, show ((c + 1) % M + M - c % M) % M = 1 from add_mod_sub_cancel hMPos (by omega : 1 < M) (s := c)]
        simp [show c ≠ c + M - 1 by omega]
      · rw [ht, show c + 1 + 1 = c + 2 by omega, show ((c + 2) % M + M - c % M) % M = 2 from add_mod_sub_cancel hMPos (by omega : 2 < M) (s := c)]
        simp [show c + 1 ≠ c + M - 1 by omega]
    have hD := congrArg (fun z => (z + M - c % M) % M) hm
    rw [hNorm x hx, hNorm y hy] at hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      (rw [hx, hy] at hD hne; first | exact (hne rfl).elim | (simp [show c ≠ c + M - 1 by omega, show c + 1 ≠ c + M - 1 by omega] at hD))
  have hNePair := hNe3 a
  have hNePairB := hNe3 b
  have hRP_a : rP a = sA0 := by simpa [rP, hIdxM, Nat.mod_eq_of_lt haL] using htA0
  have hRP_b : rP b = sB0 := by simpa [rP, hIdxM, Nat.mod_eq_of_lt hbL] using htB0
  have hExG0 : ∃ g0 : D.Face, g0 ∈ sssFaces D ∧ g0 ≠ fE := by
    by_cases h : fP a ≠ fE
    · exact ⟨fP a, hf2, h⟩
    · refine ⟨fP (a + M - 1), hf1, fun h1 => ?_⟩
      push Not at h
      have hSub : ({rP (a + M - 1), rP a, rP (a + 1), rP b} : Finset _) ⊆ fE.val := fun x hx => by
        simp at hx; rcases hx with rfl | rfl | rfl | rfl
        · exact h1 ▸ (hV_mem (a + M - 1)).1
        · exact hRP_a ▸ hfEA
        · exact h ▸ (hV_mem a).2
        · exact hRP_b ▸ hfEB
      have hd1 : rP (a + M - 1) ≠ rP a := hNePair (a + M - 1) a (by simp) (by simp) (by omega)
      have hd2 : rP (a + M - 1) ≠ rP (a + 1) := hNePair (a + M - 1) (a + 1) (by simp) (by simp) (by omega)
      have hd3 : rP a ≠ rP (a + 1) := hNE_f a haL
      have hbN1 : rP b ≠ rP (a + M - 1) := fun e => by have := hDiffNe (a + M - 1) b (by simp) (by simp) e.symm; omega
      have hbN2 : rP b ≠ rP a := fun e => by have := hDiffNe a b (by simp) (by simp) e.symm; omega
      have hbN3 : rP b ≠ rP (a + 1) := fun e => by have := hDiffNe (a + 1) b (by simp) (by simp) e.symm; omega
      have hc := Finset.card_le_card hSub
      rw [fE.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hd1, hd2, hbN1.symm⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hd3, hbN2.symm⟩),
          Finset.card_pair hbN3.symm] at hc; omega
  obtain ⟨g0, hg0S, hne0⟩ := hExG0
  have hF_in (g : D.Face) (hg : g ∈ sssFaces D) : g = fE ∨ g = g0 := by
    have hEqS : sssFaces D = {fE, g0} := (Finset.eq_of_subset_of_card_le (fun f hf => by simp at hf; exact hf.elim (· ▸ hfESss) (· ▸ hg0S)) (by rw [Finset.card_pair hne0.symm]; exact hSssLe2)).symm
    rw [hEqS] at hg; simpa using hg
  have h4 (x y z w : Fin D.m) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) (f : D.Face)
      (hx : x ∈ f.val) (hy : y ∈ f.val) (hz : z ∈ f.val) (hw : w ∈ f.val) : False := by
    have hc := Finset.card_le_card (show ({x, y, z, w} : Finset _) ⊆ f.val from fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
    rw [f.card, Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6] at hc; omega
  have hNoG_AB (hxA : fP (a + M - 1) = g0 ∧ fP a = g0) : False := by
    have hV1 := (hV_mem (a + M - 1)).1; have hV2 := (hV_mem a).1; have hV3 := (hV_mem a).2
    rw [hxA.1] at hV1; rw [hxA.2] at hV2 hV3
    have hGeq : g0.val = {rP (a + M - 1), rP a, rP (a + 1)} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
      (by rw [g0.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNePair (a+M-1) a (by simp) (by simp) (by omega), hNePair (a+M-1) (a+1) (by simp) (by simp) (by omega)⟩), Finset.card_pair (hNePair a (a+1) (by simp) (by simp) (by omega))])).symm
    have hBnotG : rP b ∉ g0.val := by
      rw [hGeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => by have := hDiffNe (a + M - 1) b (by simp) (by simp) e.symm; omega,
             fun e => by have := hDiffNe a b (by simp) (by simp) e.symm; omega,
             fun e => by have := hDiffNe (a + 1) b (by simp) (by simp) e.symm; omega⟩
    have h3E : fP (b + M - 1) = fE := (hF_in _ hf3).resolve_right fun h => hBnotG (by
      have hEqR : rP (b + M - 1 + 1) = rP b := congrArg (shellRing P) (Fin.ext (by
        simp only [Fin.val_cast, hIdxM]; rw [show b + M - 1 + 1 = b + M by omega, Nat.add_mod_right]))
      rw [← h, ← hEqR]; exact (hV_mem (b + M - 1)).2)
    have h4E : fP b = fE := (hF_in _ hf4).resolve_right fun h => hBnotG (h ▸ (hV_mem b).1)
    have hEeq : fE.val = {rP (b + M - 1), rP b, rP (b + 1)} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl; exact h3E ▸ (hV_mem (b+M-1)).1; exact h4E ▸ (hV_mem b).1; exact h4E ▸ (hV_mem b).2)
      (by rw [fE.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNePairB (b+M-1) b (by simp) (by simp) (by omega), hNePairB (b+M-1) (b+1) (by simp) (by simp) (by omega)⟩), Finset.card_pair (hNePairB b (b+1) (by simp) (by simp) (by omega))])).symm
    have hm := hEeq ▸ (hRP_a ▸ hfEA); simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · have := hDiffNe a (b + M - 1) (by simp) (by simp) e; omega
    · have := hDiffNe a b (by simp) (by simp) e; omega
    · have := hDiffNe a (b + 1) (by simp) (by simp) e; omega
  have hNoG_BA (hxB : fP (b + M - 1) = g0 ∧ fP b = g0) : False := by
    have hV1 := (hV_mem (b + M - 1)).1; have hV2 := (hV_mem b).1; have hV3 := (hV_mem b).2
    rw [hxB.1] at hV1; rw [hxB.2] at hV2 hV3
    have hGeq : g0.val = {rP (b + M - 1), rP b, rP (b + 1)} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
      (by rw [g0.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNePairB (b+M-1) b (by simp) (by simp) (by omega), hNePairB (b+M-1) (b+1) (by simp) (by simp) (by omega)⟩), Finset.card_pair (hNePairB b (b+1) (by simp) (by simp) (by omega))])).symm
    have hAnotG : rP a ∉ g0.val := by
      rw [hGeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => by have := hDiffNe a (b + M - 1) (by simp) (by simp) e; omega,
             fun e => by have := hDiffNe a b (by simp) (by simp) e; omega,
             fun e => by have := hDiffNe a (b + 1) (by simp) (by simp) e; omega⟩
    have h1E : fP (a + M - 1) = fE := (hF_in _ hf1).resolve_right fun h => hAnotG (by
      have hEqR : rP (a + M - 1 + 1) = rP a := congrArg (shellRing P) (Fin.ext (by
        simp only [Fin.val_cast, hIdxM]; rw [show a + M - 1 + 1 = a + M by omega, Nat.add_mod_right]))
      rw [← h, ← hEqR]; exact (hV_mem (a + M - 1)).2)
    have h2E : fP a = fE := (hF_in _ hf2).resolve_right fun h => hAnotG (h ▸ (hV_mem a).1)
    have hEeq : fE.val = {rP (a + M - 1), rP a, rP (a + 1)} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl; exact h1E ▸ (hV_mem (a+M-1)).1; exact h2E ▸ (hV_mem a).1; exact h2E ▸ (hV_mem a).2)
      (by rw [fE.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNePair (a+M-1) a (by simp) (by simp) (by omega), hNePair (a+M-1) (a+1) (by simp) (by simp) (by omega)⟩), Finset.card_pair (hNePair a (a+1) (by simp) (by simp) (by omega))])).symm
    have hm := hEeq ▸ (hRP_b ▸ hfEB); simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · have := hDiffNe (a + M - 1) b (by simp) (by simp) e.symm; omega
    · have := hDiffNe a b (by simp) (by simp) e.symm; omega
    · have := hDiffNe (a + 1) b (by simp) (by simp) e.symm; omega
  have hAB_ne (x : Nat) (hx : x ∈ ({a + M - 1, a, a + 1} : Finset Nat)) (y : Nat) (hy : y ∈ ({b + M - 1, b, b + 1} : Finset Nat))
      (hNo : ¬((x = a + M - 1 ∧ y = b + 1) ∨ (x = a + 1 ∧ y = b + M - 1))) : rP x ≠ rP y := fun e => hNo (hDiffNe x y hx hy e)
  have hMaM1 : a + M - 1 ∈ ({a + M - 1, a, a + 1} : Finset Nat) := Finset.mem_insert_self _ _
  have hMa : a ∈ ({a + M - 1, a, a + 1} : Finset Nat) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMa1 : a + 1 ∈ ({a + M - 1, a, a + 1} : Finset Nat) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hMbM1 : b + M - 1 ∈ ({b + M - 1, b, b + 1} : Finset Nat) := Finset.mem_insert_self _ _
  have hMb : b ∈ ({b + M - 1, b, b + 1} : Finset Nat) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMb1 : b + 1 ∈ ({b + M - 1, b, b + 1} : Finset Nat) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hA_ne_aM1 : rP (a + M - 1) ≠ rP a := hNePair _ _ hMaM1 hMa (by omega)
  have hA_ne_a1 : rP a ≠ rP (a + 1) := hNePair _ _ hMa hMa1 (by omega)
  have hA_m1_1 : rP (a + M - 1) ≠ rP (a + 1) := hNePair _ _ hMaM1 hMa1 (by omega)
  have hB_ne_bM1 : rP (b + M - 1) ≠ rP b := hNePairB _ _ hMbM1 hMb (by omega)
  have hB_ne_b1 : rP b ≠ rP (b + 1) := hNePairB _ _ hMb hMb1 (by omega)
  have hB_m1_1 : rP (b + M - 1) ≠ rP (b + 1) := hNePairB _ _ hMbM1 hMb1 (by omega)
  have h_aM1_b : rP (a + M - 1) ≠ rP b := hAB_ne _ hMaM1 _ hMb (by omega)
  have h_aM1_bM1 : rP (a + M - 1) ≠ rP (b + M - 1) := hAB_ne _ hMaM1 _ hMbM1 (by omega)
  have h_a_b : rP a ≠ rP b := hAB_ne _ hMa _ hMb (by omega)
  have h_a_bM1 : rP a ≠ rP (b + M - 1) := hAB_ne _ hMa _ hMbM1 (by omega)
  have h_a_b1 : rP a ≠ rP (b + 1) := hAB_ne _ hMa _ hMb1 (by omega)
  have h_a1_b : rP (a + 1) ≠ rP b := hAB_ne _ hMa1 _ hMb (by omega)
  have h_a1_b1 : rP (a + 1) ≠ rP (b + 1) := hAB_ne _ hMa1 _ hMb1 (by omega)
  have hNotBoth (h1E : rP (a + M - 1) = rP (b + 1)) (h2E : rP (a + 1) = rP (b + M - 1)) : False := by
    have h1 := hRP_inj _ _ h2E; have h2 := hRP_inj _ _ h1E
    have hS : (a + 1 + 2) % M = (b + M - 1 + 2) % M := by rw [← Nat.mod_add_mod, h1, Nat.mod_add_mod]
    have hT' : (a + M - 1 + 2) % M = (b + 1 + 2) % M := by rw [← Nat.mod_add_mod, h2, Nat.mod_add_mod]
    have hP1 : (a + 3) % M = (b + 1) % M := by
      rw [show a + 3 = a + 1 + 2 by omega, hS, show b + M - 1 + 2 = (b + 1) + M by omega, Nat.add_mod_right]
    have hP2 : (a + 1) % M = (b + 3) % M := by
      rw [show b + 3 = b + 1 + 2 by omega, ← hT', show a + M - 1 + 2 = (a + 1) + M by omega, Nat.add_mod_right]
    have hD : (a + 5) % M = (a + 1) % M := by
      rw [show a + 5 = (a + 3) + 2 by omega, ← Nat.mod_add_mod, hP1, Nat.mod_add_mod, show b + 1 + 2 = b + 3 by omega, ← hP2]
    have hD' := congrArg (fun z => (z + M - (a + 1) % M) % M) hD
    rw [show a + 5 = (a + 1) + 4 by omega, add_mod_sub_cancel hMPos (by omega : 4 < M) (s := a + 1),
        show (a + 1) % M + M - (a + 1) % M = M by omega, Nat.mod_self] at hD'
    omega
  rcases hF_in _ hf1 with h1E | h1G <;> rcases hF_in _ hf2 with h2E | h2G
  · exact h4 (rP (a+M-1)) (rP a) (rP (a+1)) (rP b) hA_ne_aM1 hA_m1_1 h_aM1_b hA_ne_a1 h_a_b h_a1_b
      fE (by rw [← h1E]; exact (hV_mem (a + M - 1)).1) (by rw [hRP_a]; exact hfEA)
      (by rw [← h2E]; exact (hV_mem a).2) (by rw [hRP_b]; exact hfEB)
  · rcases hF_in _ hf3 with h3E | h3G <;> rcases hF_in _ hf4 with h4E | h4G
    · exact h4 (rP (b+M-1)) (rP b) (rP (b+1)) (rP a) hB_ne_bM1 hB_m1_1 h_a_bM1.symm hB_ne_b1 h_a_b.symm h_a_b1.symm
        fE (by rw [← h3E]; exact (hV_mem (b + M - 1)).1) (by rw [hRP_b]; exact hfEB)
        (by rw [← h4E]; exact (hV_mem b).2) (by rw [hRP_a]; exact hfEA)
    · exact h4 (rP (a+M-1)) (rP a) (rP b) (rP (b+M-1)) hA_ne_aM1 h_aM1_b h_aM1_bM1 h_a_b h_a_bM1 hB_ne_bM1.symm
        fE (by rw [← h1E]; exact (hV_mem (a + M - 1)).1) (by rw [hRP_a]; exact hfEA)
        (by rw [hRP_b]; exact hfEB) (by rw [← h3E]; exact (hV_mem (b + M - 1)).1)
    · have hSub : ({rP (a+M-1), rP a, rP b} : Finset _) ⊆ fE.val := fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [← h1E]; exact (hV_mem (a + M - 1)).1
        · rw [hRP_a]; exact hfEA
        · rw [hRP_b]; exact hfEB
      have hE' := (Finset.eq_of_subset_of_card_le hSub (by
        rw [fE.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hA_ne_aM1, h_aM1_b, or_self, not_false_eq_true]),
            Finset.card_pair h_a_b])).symm
      have hm : rP (b + 1) ∈ ({rP (a+M-1), rP a, rP b} : Finset _) := by rw [← hE', ← h4E]; exact (hV_mem b).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hEq1 : rP (a + M - 1) = rP (b + 1) := by
        rcases hm with e | e | e
        · exact e.symm
        · exact (h_a_b1 e.symm).elim
        · exact (hB_ne_b1 e.symm).elim
      exact h4 (rP a) (rP (a+1)) (rP (b+M-1)) (rP b) hA_ne_a1 h_a_bM1 h_a_b
        (fun hEq2 => hNotBoth hEq1 hEq2)
        h_a1_b hB_ne_bM1 g0
        (by rw [← h2G]; exact (hV_mem a).1) (by rw [← h2G]; exact (hV_mem a).2)
        (by rw [← h3G]; exact (hV_mem (b + M - 1)).1) (by rw [← h3G, ← show rP (b + M - 1 + 1) = rP b by dsimp only [rP, hIdxM]; rw [show (⟨(b + M - 1 + 1) % M, Nat.mod_lt _ hMPos⟩ : Fin M) = ⟨b % M, Nat.mod_lt _ hMPos⟩ from Fin.ext (by dsimp only; rw [show b + M - 1 + 1 = b + M by omega, Nat.add_mod_right])]]; exact (hV_mem (b + M - 1)).2)
    · exact hNoG_BA ⟨h3G, h4G⟩
  · rcases hF_in _ hf3 with h3E | h3G <;> rcases hF_in _ hf4 with h4E | h4G
    · exact h4 (rP (b+M-1)) (rP b) (rP (b+1)) (rP a) hB_ne_bM1 hB_m1_1 h_a_bM1.symm hB_ne_b1 h_a_b.symm h_a_b1.symm
        fE (by rw [← h3E]; exact (hV_mem (b + M - 1)).1) (by rw [hRP_b]; exact hfEB)
        (by rw [← h4E]; exact (hV_mem b).2) (by rw [hRP_a]; exact hfEA)
    · have hSub : ({rP a, rP (a+1), rP b} : Finset _) ⊆ fE.val := fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hRP_a]; exact hfEA
        · rw [← h2E]; exact (hV_mem a).2
        · rw [hRP_b]; exact hfEB
      have hE' := (Finset.eq_of_subset_of_card_le hSub (by
        rw [fE.card, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hA_ne_a1, h_a_b, or_self, not_false_eq_true]),
            Finset.card_pair h_a1_b])).symm
      have hm : rP (b + M - 1) ∈ ({rP a, rP (a+1), rP b} : Finset _) := by rw [← hE', ← h3E]; exact (hV_mem (b + M - 1)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hEq4 : rP (a + 1) = rP (b + M - 1) := by
        rcases hm with e | e | e
        · exact (h_a_bM1 e.symm).elim
        · exact e.symm
        · exact (hB_ne_bM1 e).elim
      exact h4 (rP (a+M-1)) (rP a) (rP b) (rP (b+1)) hA_ne_aM1 h_aM1_b
        (fun hEq1 => hNotBoth hEq1 hEq4)
        h_a_b h_a_b1 hB_ne_b1 g0
        (by rw [← h1G]; exact (hV_mem (a + M - 1)).1) (by rw [← h1G, ← show rP (a + M - 1 + 1) = rP a by dsimp only [rP, hIdxM]; rw [show (⟨(a + M - 1 + 1) % M, Nat.mod_lt _ hMPos⟩ : Fin M) = ⟨a % M, Nat.mod_lt _ hMPos⟩ from Fin.ext (by dsimp only; rw [show a + M - 1 + 1 = a + M by omega, Nat.add_mod_right])]]; exact (hV_mem (a + M - 1)).2)
        (by rw [← h4G]; exact (hV_mem b).1) (by rw [← h4G]; exact (hV_mem b).2)
    · exact h4 (rP a) (rP (a+1)) (rP b) (rP (b+1)) hA_ne_a1 h_a_b h_a_b1 h_a1_b h_a1_b1 hB_ne_b1
        fE (by rw [hRP_a]; exact hfEA) (by rw [← h2E]; exact (hV_mem a).2)
        (by rw [hRP_b]; exact hfEB) (by rw [← h4E]; exact (hV_mem b).2)
    · exact hNoG_BA ⟨h3G, h4G⟩
  · exact hNoG_AB ⟨h1G, h2G⟩

/-- Rotate a `D3BaseCycle` forward by `p0` steps. -/
private theorem shiftD3BaseCycle (D : C30) (hd3 : deepCount D = 3)
    (B : D3BaseCycle D hd3) (p0 : Nat) :
    ∃ B' : D3BaseCycle D hd3, ∃ hL' : B'.C.length = B.C.length,
      ∀ u : Fin B.C.length,
        B'.C.vertex (u.cast hL'.symm) = B.C.vertex ⟨(p0 + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := by
  let rotIdx (i : Fin B.C.length) : Fin B.C.length := ⟨(p0 + i.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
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
    length := B.C.length
    length_pos := B.C.length_pos
    vertex := fun i => B.C.vertex (rotIdx i)
    vertex_injective := B.C.vertex_injective.comp hRotInj
    edge_mem := fun i => by rw [hRotFin i]; exact B.C.edge_mem (rotIdx i) }
  have hImg' : Finset.univ.image C'.vertex = deepShellSites D := by
    rw [← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨i, hi⟩ => ⟨rotIdx i, hi⟩, fun ⟨j, hj⟩ =>
      ⟨⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩,
       by have : rotIdx ⟨(j.val + B.C.length - p0 % B.C.length) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ = j := Fin.ext (mod_add_sub_eq B.C.length_pos j.isLt); rwa [this]⟩⟩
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
    hDssDir := fun i => by show dirE (B.st (rotIdx i)).fOut = {(B.C.vertex (rotIdx i), B.C.vertex (rotIdx (finRotate B.C.length i))), (B.C.vertex (rotIdx (finRotate B.C.length i)), (B.st (rotIdx i)).vR), ((B.st (rotIdx i)).vR, B.C.vertex (rotIdx i))}; rw [hRotFin i]; exact B.hDssDir (rotIdx i)
    hSddDir := fun i r => B.hSddDir (rotIdx i) r
  }, rfl, fun _ => rfl⟩

private theorem d3Cap_inner (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (hClean : oooBoundaryEdges D = ∅)
    (sk : Skel301) (hKFull : shellCount D = sk.K + 2) (hWF : checkSkel301D3WF sk 3 = true)
    (_hEarsEmpty : sk.ears = #[])
    (P : Geometry.CentralPatch.CentralPatchBoundary.Data D.center D.interiorSites)
    (hPeq : P = cPatch D hT ha0) :
    ∃ (B : D3BaseCycle D hd3) (hCLen : B.C.length = sk.K) (shift capIdx diag : Nat)
      (_ : capIdx < sk.K), (diag = 0 ∨ diag = 1) ∧
      ∃ (capFaceA capFaceB : D.Face),
        capFaceA ≠ capFaceB ∧
        (∀ u : Fin sk.K,
          let idx t := if t ≤ capIdx then t else t + 2
          let hU : idx u.val < sk.K + 2 := by dsimp [idx]; split_ifs <;> omega
          cRing D hT ha0 hKFull shift ⟨idx u.val, hU⟩ = B.C.vertex (u.cast hCLen.symm)) ∧
        (let rAt j hj := cRing D hT ha0 hKFull shift ⟨j, hj⟩
         let sI := rAt capIdx (by omega); let sA := rAt (capIdx + 1) (by omega); let sB := rAt (capIdx + 2) (by omega)
         let sN := rAt (if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2)
           (by have := Nat.mod_lt (capIdx + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
         if diag = 0 then dirE capFaceA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE capFaceB = {(sI, sA), (sA, sB), (sB, sI)}
         else dirE capFaceA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE capFaceB = {(sA, sB), (sB, sN), (sN, sA)}) := by
  let P3 := skel301D3Props_of_wf hWF
  have hK4 : 4 ≤ sk.K := P3.hK
  have hKPos : 0 < sk.K := by omega
  have hMPos : 0 < sk.K + 2 := by omega
  have hCRing (sh j : Nat) (hj : j < sk.K + 2) :
      cRing D hT ha0 hKFull sh ⟨j, hj⟩ =
        shellRing P ((⟨(sh + j) % (sk.K + 2), Nat.mod_lt _ hMPos⟩ : Fin (sk.K + 2)).cast hKFull.symm) := by
    rw [hPeq]; exact cRing_eq_shellRing_shift D hT ha0 hKFull sh j hj
  have hPure2 : (pureShellSites D).card = 2 := by
    have h := pureShell_pocket_conservation_of_cover D hT hm30; omega
  obtain ⟨sA0, sB0, hABne, hPureEq⟩ := Finset.card_eq_two.mp hPure2
  have hBndEq : deepShellSites D = ((ShellSites D).erase sA0).erase sB0 := by
    ext s; simp only [Finset.mem_erase]
    constructor
    · intro hs; refine ⟨fun h => ?_, fun h => ?_, (Finset.mem_filter.mp hs).1⟩
      · rw [h] at hs; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs
        exact (Finset.mem_filter.mp (show sB0 ∈ pureShellSites D by rw [hPureEq]; simp)).2 z hz ha
      · rw [h] at hs; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs
        exact (Finset.mem_filter.mp (show sA0 ∈ pureShellSites D by rw [hPureEq]; simp)).2 z hz ha
    · rintro ⟨hnB, hnA, hsS⟩; by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩
      rw [hPureEq] at hP; simp at hP; exact hP.elim hnA hnB
  let B := extractD3BaseCycle D hT hm30 hd3
  have hA0S : sA0 ∈ ShellSites D := (Finset.mem_filter.mp (show sA0 ∈ pureShellSites D by rw [hPureEq]; simp)).1
  have hB0S : sB0 ∈ ShellSites D := (Finset.mem_filter.mp (show sB0 ∈ pureShellSites D by rw [hPureEq]; simp)).1
  have hCLen : B.C.length = sk.K := by
    have := congrArg Finset.card B.hImgDS
    rw [Finset.card_image_of_injective _ B.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hBndEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hABne.symm, hB0S⟩),
        Finset.card_erase_of_mem hA0S, ShellSites_card, hKFull] at this; omega
  have hSzP : P.size = sk.K + 2 := (centralPatch_size_eq_shellCount P).trans hKFull
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hPartC := centralFaces_card_part D
  have hDssGe : sk.K ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i => (B.st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hSssLe2 : (sssFaces D).card ≤ 2 := by have := B.hEulerD; omega
  have hInSss (t : Fin (sk.K + 2)) (hp : shellRing P (t.cast hKFull.symm) ∈ pureShellSites D ∨
      shellRing P ((⟨(t.val + 1) % (sk.K + 2), Nat.mod_lt _ hMPos⟩ : Fin (sk.K + 2)).cast hKFull.symm) ∈ pureShellSites D) :
      P.insideFace (t.cast hSzP.symm) ∈ sssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)⟩
    obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
    have hE := P.inside_edge (t.cast hSzP.symm); obtain ⟨hvf, hwf, _⟩ := dirE_owners hE
    rcases hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2 z hzD (adjacent_of_face D _ (fun he => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 (he ▸ hzD)) hvf hzF)
    · have hEq : P.vertex (finRotate P.size (t.cast hSzP.symm)) = shellRing P ((⟨(t.val + 1) % (sk.K + 2), Nat.mod_lt _ hMPos⟩ : Fin (sk.K + 2)).cast hKFull.symm) := by
        unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [hSzP])
      exact (Finset.mem_filter.mp h2).2 z hzD (adjacent_of_face D _ (fun he => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 (he ▸ hzD)) (hEq ▸ hwf) hzF)
  -- `sA0` and `sB0` are adjacent (since `doublePocketCount D = 1`)
  obtain ⟨eDP, heDP⟩ := Finset.card_pos.mp (by unfold doublePocketCount at hc2; omega : 0 < (doublePocketEdges D).card)
  have hABadj : VoronoiAdjacent D.center sA0 sB0 := by
    obtain ⟨s1, s2, hs1P, hs2P, hne12, hEq, _, _⟩ := (Finset.mem_filter.mp heDP).2
    have h1 := Finset.mem_filter.mp heDP
    have hadj12 := (pair_mem_voronoiEdges_iff D.center s1 s2).mp (hEq ▸ h1.1)
    rw [hPureEq] at hs1P hs2P; simp at hs1P hs2P
    rcases hs1P with rfl | rfl <;> rcases hs2P with rfl | rfl
    · exact (hne12 rfl).elim
    · exact hadj12
    · exact hadj12.symm
    · exact (hne12 rfl).elim
  -- Locate `sA0` and `sB0` on `shellRing P`
  obtain ⟨tA0, _, htA0⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hA0S)
  obtain ⟨tB0, _, htB0⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hB0S)
  let M := sk.K + 2
  have hMlt (n : Nat) : n % M < M := Nat.mod_lt n hMPos
  let hIdxM (t : Nat) : Fin M := ⟨t % M, Nat.mod_lt _ hMPos⟩
  let rP (t : Nat) := shellRing P ((hIdxM t).cast hKFull.symm)
  let fP (t : Nat) := P.insideFace ((hIdxM t).cast hSzP.symm)
  have hRP_edge (t : Nat) : (rP t, rP (t + 1)) ∈ dirE (fP t) := by
    have h := P.inside_edge ((hIdxM t).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((hIdxM t).cast hSzP.symm)) = rP (t + 1) := by
      unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; change (t % M + 1) % P.size = (t + 1) % M; rw [hSzP, Nat.mod_add_mod])
    rwa [hN] at h
  have hNE_f (t : Nat) (_ht : t < M) : rP t ≠ rP (t + 1) := (dirE_owners (hRP_edge t)).2.2
  have hRP_inj (x y : Nat) (h : rP x = rP y) : x % M = y % M := by
    have := congrArg Fin.val (shellRing_inj P h); simpa [hIdxM] using this
  have hSssPair := d3Cap_sssPair hT ha0 hClean (M := M) (by omega) hMPos P hPeq hKFull hSzP sA0 sB0 hABne hPureEq hA0S hB0S hABadj hSssLe2 hInSss tA0 tB0 htA0 htB0

  obtain ⟨tA, htAL, hPair⟩ := hSssPair
  dsimp only at hPair
  let sA := rP tA; let sB := rP (tA + 1)
  have hPureA : sA ∈ pureShellSites D := by
    rcases hPair with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [show sA = sA0 from h1, hPureEq]; simp
    · rw [show sA = sB0 from h1, hPureEq]; simp
  have hPureB : sB ∈ pureShellSites D := by
    rcases hPair with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [show sB = sB0 from h2, hPureEq]; simp
    · rw [show sB = sA0 from h2, hPureEq]; simp
  have hAB : sA ≠ sB := by
    rcases hPair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show sA = sA0 from h1, show sB = sB0 from h2]; exact hABne
    · rw [show sA = sB0 from h1, show sB = sA0 from h2]; exact hABne.symm
  have hPureEq' : pureShellSites D = {sA, sB} := by
    rcases hPair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show sA = sA0 from h1, show sB = sB0 from h2]; exact hPureEq
    · rw [show sA = sB0 from h1, show sB = sA0 from h2, Finset.pair_comm]; exact hPureEq
  have hDSEq' : deepShellSites D = ((ShellSites D).erase sA).erase sB := by
    rw [hBndEq]; rcases hPair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show sA = sA0 from h1, show sB = sB0 from h2]
    · rw [show sA = sB0 from h1, show sB = sA0 from h2]; ext x; simp only [Finset.mem_erase]; tauto
  have hF1 : fP (tA + M - 1) ∈ sssFaces D := hInSss (hIdxM (tA + M - 1)) (Or.inr (by convert hPureA using 2; exact Fin.ext (by simp only [Fin.val_cast, hIdxM, M, Nat.mod_eq_of_lt htAL]; exact prev_next_mod hMPos htAL)))
  have hF2 : fP tA ∈ sssFaces D := hInSss (hIdxM tA) (Or.inl hPureA)
  have hF3 : fP (tA + 1) ∈ sssFaces D := hInSss (hIdxM (tA + 1)) (Or.inl hPureB)
  set sI := rP (tA + M - 1); set sN := rP (tA + 2)
  have hNotP (t : Nat) (h1 : t % M ≠ tA) (h2 : t % M ≠ (tA + 1) % M) : rP t ∈ deepShellSites D := by
    have hS : rP t ∈ ShellSites D := shellRing_shell P _
    rw [hDSEq']; refine Finset.mem_erase.mpr ⟨fun he => h2 (by have := congrArg Fin.val (shellRing_inj P he); simpa [hIdxM] using this),
      Finset.mem_erase.mpr ⟨fun he => h1 (by have := congrArg Fin.val (shellRing_inj P he); simpa [hIdxM, Nat.mod_eq_of_lt htAL] using this), hS⟩⟩
  have hsI_DS : sI ∈ deepShellSites D := hNotP (tA + M - 1) (by have := prev_next_mod hMPos htAL; by_cases c0 : tA = 0 <;> [ (rw [c0] at *; simp [Nat.mod_eq_of_lt (by omega : M - 1 < M)]; omega) ; (rw [show tA + M - 1 = (tA - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega) ]) (by
    by_cases c0 : tA = 0 <;> [ (rw [c0]; simp [Nat.mod_eq_of_lt (by omega : M - 1 < M), Nat.mod_eq_of_lt (by omega : 1 < M)]; omega) ; (rw [show tA + M - 1 = (tA - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; by_cases c1 : tA + 1 = M <;> [ (rw [c1, Nat.mod_self]; omega) ; (rw [Nat.mod_eq_of_lt (by omega)]; omega) ]) ])
  have hsN_DS : sN ∈ deepShellSites D := hNotP (tA + 2) (by by_cases c : tA + 2 < M <;> [ (rw [Nat.mod_eq_of_lt c]; omega) ; (rw [show tA + 2 = (tA + 2 - M) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega) ]) (by
    by_cases c : tA + 2 < M <;> [ (rw [Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt (by omega)]; omega) ; (rw [show tA + 2 = (tA + 2 - M) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; by_cases c1 : tA + 1 = M <;> [ (rw [c1, Nat.mod_self]; omega) ; (rw [Nat.mod_eq_of_lt (by omega)]; omega) ]) ])
  have hP_rP (k : Nat) : P.vertex ((hIdxM k).cast hSzP.symm) = rP k := rfl
  have hE1 : (sI, sA) ∈ dirE (fP (tA + M - 1)) := by
    have h := P.inside_edge ((hIdxM (tA + M - 1)).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((hIdxM (tA + M - 1)).cast hSzP.symm)) = sA := by
      unfold sA rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp only [Fin.val_cast, hIdxM, M, hSzP, Nat.mod_eq_of_lt htAL]; exact prev_next_mod hMPos htAL)
    rw [hN, hP_rP] at h; exact h
  have hE2 : (sA, sB) ∈ dirE (fP tA) := by
    have h := P.inside_edge ((hIdxM tA).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((hIdxM tA).cast hSzP.symm)) = sB := by
      unfold sB rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp only [Fin.val_cast, hIdxM, M, hSzP, Nat.mod_add_mod])
    rw [hN, hP_rP] at h; exact h
  have hE3 : (sB, sN) ∈ dirE (fP (tA + 1)) := by
    have h := P.inside_edge ((hIdxM (tA + 1)).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((hIdxM (tA + 1)).cast hSzP.symm)) = sN := by
      unfold sN rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp only [Fin.val_cast, hIdxM, M, hSzP, Nat.mod_add_mod])
    rw [hN, hP_rP] at h; exact h
  have hIN : sI ≠ sN := fun h => by
    have hv := congrArg Fin.val (shellRing_inj P h); dsimp [hIdxM] at hv
    have hD := congrArg (fun x => (x + M - (tA + 2) % M) % M) hv
    rw [add_mod_sub_cancel hMPos (by omega : 0 < M), show tA + M - 1 = (tA + 2) + (M - 3) by omega, add_mod_sub_cancel hMPos (by omega : M - 3 < M)] at hD; omega
  have hF13 : fP (tA + M - 1) ≠ fP (tA + 1) := fun h => by
    have h1 : sI ∈ (fP (tA + 1)).val := by have := (dirE_owners hE1).1; rwa [h] at this
    have h2 : sA ∈ (fP (tA + 1)).val := by have := (dirE_owners hE1).2.1; rwa [h] at this
    have h3 : sB ∈ (fP (tA + 1)).val := (dirE_owners hE3).1
    have h4 : sN ∈ (fP (tA + 1)).val := (dirE_owners hE3).2.1
    have hSub : ({sI, sA, sB, sN} : Finset _) ⊆ (fP (tA + 1)).val := fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hIA : sI ≠ sA := (dirE_owners hE1).2.2
    have hIB : sI ≠ sB := fun he => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 he
    have hAN : sA ≠ sN := fun he => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 he.symm
    have hBN : sB ≠ sN := (dirE_owners hE3).2.2
    have hc := Finset.card_le_card hSub
    rw [(fP (tA + 1)).card, Finset.card_insert_of_notMem (by simp [hIA, hIB, hIN]), Finset.card_insert_of_notMem (by simp [hAB, hAN]), Finset.card_pair hBN] at hc; omega
  have hSssEq : sssFaces D = {fP (tA + M - 1), fP (tA + 1)} :=
    (Finset.eq_of_subset_of_card_le (fun f hf => by simp at hf; exact hf.elim (· ▸ hF1) (· ▸ hF3))
      (by rw [Finset.card_pair hF13]; exact hSssLe2)).symm
  have hDssEqImg : Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]; have := B.hEulerD; have : (sssFaces D).card = 2 := (by rw [hSssEq, Finset.card_pair hF13]); omega)
  have hF2Or : fP tA = fP (tA + M - 1) ∨ fP tA = fP (tA + 1) := by have := hSssEq ▸ hF2; simpa using this
  -- Extract `diag` (`0` if `fP tA = fP (tA-1)`, `1` if `fP tA = fP (tA+1)`) and `(capFaceA, capFaceB)`.
  obtain ⟨iI, _, hiI⟩ := Finset.mem_image.mp (B.hImgDS.symm ▸ hsI_DS)
  -- Helper: non-consecutive `shellRing P` vertices never share an `ssoFaces P` face.
  have hNotSso (x y : Nat) (h1 : (y + M - x % M) % M ≠ 0) (h2 : (y + M - x % M) % M ≠ 1) (h3 : (y + M - x % M) % M ≠ M - 1)
      (f : D.Face) (hf : f ∈ ssoFaces P) (hx : rP x ∈ f.val) (hy : rP y ∈ f.val) : False := by
    obtain ⟨idx, _, hiEq⟩ := Finset.mem_image.mp hf
    have hOv := hiEq ▸ P.outside_vertices idx
    have hZero (k : Nat) : (k + M - k % M) % M = 0 := by
      rw [show k + M - k % M = (k / M + 1) * M by have := Nat.div_add_mod k M; rw [Nat.mul_comm] at this; rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_mod_left]
    have hMem (q : Nat) (hq : rP q ∈ f.val) : q % M = idx.val ∨ q % M = (idx.val + 1) % M := by
      have hm := hOv ▸ hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e | e | e
      · left; have := congrArg Fin.val (shellRing_inj P (e.trans (show P.vertex idx = shellRing P (idx.cast (centralPatch_size_eq_shellCount P)) from rfl))); simpa [hIdxM, hSzP] using this
      · right; have hN : P.vertex (finRotate P.size idx) = rP (idx.val + 1) := by unfold rP shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [hIdxM, hSzP]; rfl)
        have := congrArg Fin.val (shellRing_inj P (e.trans hN)); simpa [hIdxM] using this
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (e ▸ P.support_outer idx) (shellRing_shell P _)).elim
    have hx' := hMem x hx; have hy' := hMem y hy
    have hIdxL : idx.val < M := Nat.lt_of_lt_of_eq idx.isLt hSzP
    have hModSub (k : Nat) (hk : k < M) : (y % M + M - k) % M = (y + M - k) % M := by
      have hYlt := hMlt y; have hYle := Nat.mod_le y M
      rw [show y % M + M - k = y % M + (M - k) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show y + (M - k) = y + M - k by omega]
    rcases hx' with ex | ex <;> rcases hy' with ey | ey
    · exact h1 (by rw [ex, ← ey]; exact hZero y)
    · exact h2 (by
        rw [ex, ← hModSub idx.val hIdxL, ey]
        have hEq := add_mod_sub_cancel hMPos (by omega : 1 < sk.K + 2) (s := idx.val)
        change ((idx.val + 1) % M + M - idx.val % M) % M = 1 at hEq
        rwa [Nat.mod_eq_of_lt hIdxL] at hEq)
    · exact h3 (by
        rw [ex, ← hModSub ((idx.val + 1) % M) (hMlt (idx.val + 1)), ey]
        by_cases c : idx.val + 1 < M
        · rw [Nat.mod_eq_of_lt c, show idx.val + M - (idx.val + 1) = M - 1 by omega, Nat.mod_eq_of_lt (by dsimp only [M] at *; omega)]
        · rw [show idx.val + 1 = M by omega, Nat.mod_self, Nat.sub_zero, show idx.val + M = (M - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [M] at *; omega)])
    · exact h1 (by
        rw [ex, ← hModSub ((idx.val + 1) % M) (hMlt (idx.val + 1)), ey]
        exact add_mod_sub_cancel hMPos (by omega : 0 < sk.K + 2))
  have hDiffC (d : Nat) (hD0 : d ≠ 0) (hD1 : d ≠ 1) (hDM1 : d ≠ M - 1) (hdL : d < M) (x : Nat) :
      ((x + d) + M - x % M) % M ≠ 0 ∧ ((x + d) + M - x % M) % M ≠ 1 ∧ ((x + d) + M - x % M) % M ≠ M - 1 := by
    have hxm : x % M ≤ x := Nat.mod_le x M
    have : (x + d + M - x % M) % M = d := by rw [show x + d + M - x % M = (x - x % M) + d + M by omega, show x - x % M = (x / M) * M by have := Nat.div_add_mod x M; rw [Nat.mul_comm] at this; omega, Nat.add_right_comm, show x / M * M + M = (x / M + 1) * M by ring, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdL]
    rw [this]; exact ⟨hD0, hD1, hDM1⟩
  have hCapData : ∃ (diag : Nat) (capA capB : D.Face), (diag = 0 ∨ diag = 1) ∧ capA ≠ capB ∧
      sssFaces D = {capA, capB} ∧
      (if diag = 0 then dirE capA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE capB = {(sI, sA), (sA, sB), (sB, sI)}
       else dirE capA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE capB = {(sA, sB), (sB, sN), (sN, sA)}) := by
    rcases hF2Or with hD0 | hD1
    · have hBdir : dirE (fP (tA + M - 1)) = {(sI, sA), (sA, sB), (sB, sI)} := dirE_of_mem_cyc hE1 (hD0 ▸ hE2)
      obtain ⟨f2, hf2ne, hf2S, hf2B⟩ := interior_edge_second_face_of_mem D (ShellSites_subset_interior D (Finset.mem_filter.mp hsI_DS).1) (fP (tA + M - 1))
        (dirE_owners hE1).1
        (dirE_owners (show (sB, sI) ∈ dirE (fP (tA + M - 1)) by rw [hBdir]; simp)).1
        (fun h => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 h)
      have hf2Sss : f2 ∈ sssFaces D := Finset.mem_filter.mpr ⟨(mem_central_or_sso_of_two_shell_d3 D hT ha0 (Or.inl hClean) (Finset.mem_filter.mp hsI_DS).1 (Finset.mem_filter.mp hPureB).1
          (fun h => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 h) hf2S hf2B).resolve_right (fun hS =>
            let ⟨h1, h2, h3⟩ := hDiffC 2 (by omega) (by omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega) (tA + M - 1)
            have hMod2 : (tA + 1 + M - (tA + M - 1) % M) % M = (tA + M - 1 + 2 + M - (tA + M - 1) % M) % M := by
              have hlt1 := hMlt (tA + M - 1)
              rw [show tA + M - 1 + 2 = (tA + 1) + M by omega, show tA + 1 + M + M - (tA + M - 1) % M = (tA + 1 + M - (tA + M - 1) % M) + M by omega, Nat.add_mod_right]
            hNotSso (tA + M - 1) (tA + 1) (hMod2 ▸ h1) (hMod2 ▸ h2) (hMod2 ▸ h3) f2 (hPeq ▸ hS) hf2S hf2B),
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => (Finset.mem_filter.mp hPureB).2 z (Finset.mem_inter.mp hz).2
          (adjacent_of_face D f2 (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ (Finset.mem_filter.mp hPureB).1) (Finset.mem_inter.mp hz).2) hf2B (Finset.mem_inter.mp hz).1))⟩
      have hf2Eq : f2 = fP (tA + 1) := by have := hSssEq ▸ hf2Sss; simpa [hf2ne] using this
      rw [hf2Eq] at hf2S hf2B
      have hAdir : dirE (fP (tA + 1)) = {(sI, sB), (sB, sN), (sN, sI)} := dirE_of_mem_cyc
        ((dirE_either_of_mem (fun h => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 h) hf2S hf2B).resolve_right fun hr => hf2ne (hf2Eq ▸ directed_edge_unique D.normalizedCover _ _ _ hr (show (sB, sI) ∈ dirE (fP (tA + M - 1)) by rw [hBdir]; simp))) hE3
      exact ⟨0, fP (tA + 1), fP (tA + M - 1), Or.inl rfl, hF13.symm, by rw [hSssEq, Finset.pair_comm], by simp [hAdir, hBdir]⟩
    · have hBdir : dirE (fP (tA + 1)) = {(sA, sB), (sB, sN), (sN, sA)} := dirE_of_mem_cyc (hD1 ▸ hE2) hE3
      obtain ⟨f2, hf2ne, hf2A, hf2N⟩ := interior_edge_second_face_of_mem D (ShellSites_subset_interior D (Finset.mem_filter.mp hPureA).1) (fP (tA + 1))
        (dirE_owners (show (sN, sA) ∈ dirE (fP (tA + 1)) by rw [hBdir]; simp)).2.1
        (dirE_owners (show (sN, sA) ∈ dirE (fP (tA + 1)) by rw [hBdir]; simp)).1
        (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 h.symm)
      have hf2Eq : f2 = fP (tA + M - 1) := by
        have hf2Sss : f2 ∈ sssFaces D := Finset.mem_filter.mpr ⟨(mem_central_or_sso_of_two_shell_d3 D hT ha0 (Or.inl hClean) (Finset.mem_filter.mp hPureA).1 (Finset.mem_filter.mp hsN_DS).1
            (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 h.symm) hf2A hf2N).resolve_right (fun hS =>
              let ⟨h1, h2, h3⟩ := hDiffC 2 (by omega) (by omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega) tA
              hNotSso tA (tA + 2) h1 h2 h3 f2 (hPeq ▸ hS) hf2A hf2N),
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => (Finset.mem_filter.mp hPureA).2 z (Finset.mem_inter.mp hz).2
            (adjacent_of_face D f2 (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ (Finset.mem_filter.mp hPureA).1) (Finset.mem_inter.mp hz).2) hf2A (Finset.mem_inter.mp hz).1))⟩
        have := hSssEq ▸ hf2Sss; simpa [hf2ne] using this
      rw [hf2Eq] at hf2A hf2N
      have hAdir : dirE (fP (tA + M - 1)) = {(sI, sA), (sA, sN), (sN, sI)} := dirE_of_mem_cyc hE1
        ((dirE_either_of_mem (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 h.symm) hf2A hf2N).resolve_right fun hr => hf2ne (hf2Eq ▸ directed_edge_unique D.normalizedCover _ _ _ hr (show (sN, sA) ∈ dirE (fP (tA + 1)) by rw [hBdir]; simp)))
      exact ⟨1, fP (tA + M - 1), fP (tA + 1), Or.inr rfl, hF13, hSssEq, by simp [hAdir, hBdir]⟩
  obtain ⟨diag, capA, capB, hDiag01, hCapNe, hSssAB, hCapDir⟩ := hCapData
  have hNI_dir : (sN, sI) ∈ dirE capA := by rcases hDiag01 with rfl | rfl <;> (simp only [↓reduceIte, Nat.one_ne_zero] at hCapDir; rw [hCapDir.1]; simp)
  have hNotCapB (f : D.Face) (hf : f = capB) (h1 : sI ∈ f.val) (h2 : sN ∈ f.val) : False := by
    rw [hf] at h1 h2; rcases hDiag01 with rfl | rfl <;> (simp only [↓reduceIte, Nat.one_ne_zero] at hCapDir)
    · have hM := dirE_owners (show (sI, sA) ∈ dirE capB by rw [hCapDir.2]; simp)
      have hV : capB.val = {sI, sA, sB} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact hM.1; exact hM.2.1; exact (dirE_owners (show (sA, sB) ∈ dirE capB by rw [hCapDir.2]; simp)).2.1)
        (by rw [capB.card, Finset.card_insert_of_notMem (by simp [hM.2.2, show sI ≠ sB from fun e => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 e]), Finset.card_pair hAB])).symm
      rw [hV] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with e | e | e
      · exact hIN e.symm
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 e
      · exact (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).1 e
    · have hM := dirE_owners (show (sA, sB) ∈ dirE capB by rw [hCapDir.2]; simp)
      have hV : capB.val = {sA, sB, sN} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact hM.1; exact hM.2.1; exact (dirE_owners (show (sB, sN) ∈ dirE capB by rw [hCapDir.2]; simp)).2.1)
        (by rw [capB.card, Finset.card_insert_of_notMem (by simp [hAB, show sA ≠ sN from fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 e.symm]), Finset.card_pair (dirE_owners hE3).2.2])).symm
      rw [hV] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with e | e | e
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).2).1 e
      · exact (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 e
      · exact hIN e
  have hNextI : B.C.vertex (finRotate B.C.length iI) = sN :=
    dss_chord_step D hT ha0 hm30 hd3 (Or.inl hClean) B hDssEqImg hsI_DS hsN_DS hIN hNI_dir
      (fun f _ h1 h2 hS =>
        let ⟨d0, d1, dM1⟩ := hDiffC 3 (by omega) (by omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega) (tA + M - 1)
        have hMod3 : (tA + 2 + M - (tA + M - 1) % M) % M = (tA + M - 1 + 3 + M - (tA + M - 1) % M) % M := by
          have hlt1 := hMlt (tA + M - 1)
          rw [show tA + M - 1 + 3 = (tA + 2) + M by omega, show tA + 2 + M + M - (tA + M - 1) % M = (tA + 2 + M - (tA + M - 1) % M) + M by omega, Nat.add_mod_right]
        hNotSso (tA + M - 1) (tA + 2) (hMod3 ▸ d0) (hMod3 ▸ d1) (hMod3 ▸ dM1) f (hPeq ▸ hS) h1 h2)
      (fun f hf h1 h2 hm => by rw [hSssAB] at hm; simp at hm; exact hm.elim hf (fun hb => hNotCapB f hb h1 h2)) hiI
  -- Shift `P` by `shift:= (tA + 2) % M`: `0 ↦ sN`, `K-1 ↦ sI`, `K ↦ sA`, `K+1 ↦ sB`.
  let shift := (tA + 2) % M
  let capIdx := sk.K - 1
  have hCapLt : capIdx < sk.K := by omega
  let iN : Fin B.C.length := finRotate B.C.length iI
  have hNotSssStep (m : Nat) (hm : m < sk.K - 1) : fP (tA + 2 + m) ∉ sssFaces D := by
    intro hIn
    have hV1 := (dirE_owners (hRP_edge (tA + 2 + m))).1
    have hV2 := (dirE_owners (hRP_edge (tA + 2 + m))).2.1
    have hShiftInj (a b c : Nat) (hb : b < M) (hc : c < M) (h : rP (a + b) = rP (a + c)) : b = c := by
      have := congrArg (fun x => (x + M - a % M) % M) (hRP_inj (a + b) (a + c) h)
      have hb' : ((a + b) % M + M - a % M) % M = b := add_mod_sub_cancel hMPos hb (s := a)
      have hc' : ((a + c) % M + M - a % M) % M = c := add_mod_sub_cancel hMPos hc (s := a)
      exact hb'.symm.trans (this.trans hc')
    have hNotAB (t : Nat) (ht : t < sk.K) : rP (tA + 2 + t) ≠ sA ∧ rP (tA + 2 + t) ≠ sB :=
      ⟨fun e => by have := hShiftInj tA (t + 2) 0 (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by simpa only [sA, show tA + 2 + t = tA + (t + 2) by omega, Nat.add_zero] using e); omega,
       fun e => by have := hShiftInj (tA + 1) (t + 1) 0 (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by simpa only [sB, show tA + 1 + (t + 1) = tA + 2 + t by omega, Nat.add_zero] using e); omega⟩
    have hAB1 := hNotAB m (by omega); have hAB2 := hNotAB (m + 1) (by omega)
    have hMemSss (g : D.Face) (hg : g ∈ sssFaces D) : rP (tA + 2 + m) ∈ g.val → rP (tA + 2 + (m + 1)) ∈ g.val → False := fun p1 p2 => by
      have hG : g = capA ∨ g = capB := by rwa [hSssAB, Finset.mem_insert, Finset.mem_singleton] at hg
      have hNeM : rP (tA + 2 + m) ≠ rP (tA + 2 + (m + 1)) := fun e => by
        have := hShiftInj (tA + 2 + m) 0 1 (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by simpa [Nat.add_assoc] using e); omega
      have hOnlyIN : (rP (tA + 2 + m) = sI ∨ rP (tA + 2 + m) = sN) ∧ (rP (tA + 2 + (m + 1)) = sI ∨ rP (tA + 2 + (m + 1)) = sN) := by
        have hBad (x : Fin D.m) (hx : x ∈ g.val) (hA : x ≠ sA) (hB : x ≠ sB) : x = sI ∨ x = sN := by
          rcases hG with rfl | rfl <;> rcases hDiag01 with rfl | rfl <;> (simp only [↓reduceIte, Nat.one_ne_zero] at hCapDir)
          · have hD := hCapDir.1; have m1 := dirE_owners (show (sI, sB) ∈ dirE g by rw [hD]; simp)
            have hV : g.val = {sI, sB, sN} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact m1.1; exact m1.2.1; exact (dirE_owners (show (sB, sN) ∈ dirE g by rw [hD]; simp)).2.1)
              (by rw [g.card, Finset.card_insert_of_notMem (by simp [show sI ≠ sB from fun e => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 e, hIN]), Finset.card_pair (dirE_owners hE3).2.2])).symm
            rw [hV] at hx; simp at hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact (hB rfl).elim; exact Or.inr rfl
          · have hD := hCapDir.1; have m1 := dirE_owners (show (sI, sA) ∈ dirE g by rw [hD]; simp)
            have hV : g.val = {sI, sA, sN} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact m1.1; exact m1.2.1; exact (dirE_owners (show (sA, sN) ∈ dirE g by rw [hD]; simp)).2.1)
              (by rw [g.card, Finset.card_insert_of_notMem (by simp [m1.2.2, hIN]), Finset.card_pair (show sA ≠ sN from fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 e.symm)])).symm
            rw [hV] at hx; simp at hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact (hA rfl).elim; exact Or.inr rfl
          · have hD := hCapDir.2; have m1 := dirE_owners (show (sI, sA) ∈ dirE g by rw [hD]; simp)
            have hV : g.val = {sI, sA, sB} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact m1.1; exact m1.2.1; exact (dirE_owners (show (sA, sB) ∈ dirE g by rw [hD]; simp)).2.1)
              (by rw [g.card, Finset.card_insert_of_notMem (by simp [m1.2.2, show sI ≠ sB from fun e => (Finset.mem_erase.mp (hDSEq' ▸ hsI_DS)).1 e]), Finset.card_pair hAB])).symm
            rw [hV] at hx; simp at hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact (hA rfl).elim; exact (hB rfl).elim
          · have hD := hCapDir.2; have m1 := dirE_owners (show (sA, sB) ∈ dirE g by rw [hD]; simp)
            have hV : g.val = {sA, sB, sN} := (Finset.eq_of_subset_of_card_le (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl; exact m1.1; exact m1.2.1; exact (dirE_owners (show (sB, sN) ∈ dirE g by rw [hD]; simp)).2.1)
              (by rw [g.card, Finset.card_insert_of_notMem (by simp [hAB, show sA ≠ sN from fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp (hDSEq' ▸ hsN_DS)).2).1 e.symm]), Finset.card_pair (dirE_owners hE3).2.2])).symm
            rw [hV] at hx; simp at hx; rcases hx with rfl | rfl | rfl; exact (hA rfl).elim; exact (hB rfl).elim; exact Or.inr rfl
        exact ⟨hBad _ p1 hAB1.1 hAB1.2, hBad _ p2 hAB2.1 hAB2.2⟩
      have hIsI (t : Nat) (ht : t < sk.K) (he : rP (tA + 2 + t) = sI) : t = sk.K - 1 := by
        have he' : rP (tA + 2 + t) = rP (tA + 2 + (sk.K - 1)) := he.trans (congrArg (shellRing P) (Fin.ext (by
          simp only [Fin.val_cast, hIdxM]
          have : tA + M - 1 = tA + 2 + (sk.K - 1) := by dsimp only [M]; omega
          rw [this])))
        exact hShiftInj (tA + 2) t (sk.K - 1) (by dsimp only [M]; omega) (by dsimp only [M]; omega) he'
      have hIsN (t : Nat) (ht : t < sk.K) (he : rP (tA + 2 + t) = sN) : t = 0 :=
        hShiftInj (tA + 2) t 0 (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by simpa using he)
      rcases hOnlyIN with ⟨hA | hA, hB | hB⟩ <;> [ (have := hIsI m (by omega) hA; omega) ; (have := hIsI m (by omega) hA; omega) ; (have := hIsN m (by omega) hA; have := hIsI (m+1) (by omega) hB; omega) ; (have := hIsN (m+1) (by omega) hB; omega) ]
    exact hMemSss (fP (tA + 2 + m)) hIn hV1 hV2
  have hRingIdx (u : Fin sk.K) :
      cRing D hT ha0 hKFull shift ⟨if u.val ≤ capIdx then u.val else u.val + 2, by split_ifs <;> omega⟩ =
        B.C.vertex ⟨(iN.val + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := by
    have huL : u.val ≤ capIdx := by omega
    simp only [huL, ↓reduceIte]; rcases u with ⟨u, hu⟩
    dsimp only
    induction u with
    | zero =>
      rw [hCRing shift 0 (by omega)]
      have h1 : shellRing P ((⟨(shift + 0) % (sk.K + 2), Nat.mod_lt _ hMPos⟩ : Fin (sk.K + 2)).cast hKFull.symm) = sN :=
        congrArg (shellRing P) (Fin.ext (by simp only [Fin.val_cast, shift, hIdxM, M, Nat.add_zero, Nat.mod_mod]))
      exact h1.trans (hNextI.symm.trans (congrArg B.C.vertex (Fin.ext (by simp only [Nat.add_zero, Nat.mod_eq_of_lt iN.isLt]; rfl))))
    | succ m ih =>
      have hPrev := ih (by omega) (by omega)
      rw [hCRing shift m (by omega)] at hPrev
      have hPrevR : rP (tA + 2 + m) = B.C.vertex ⟨(iN.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
        (congrArg (shellRing P) (Fin.ext (by simp only [Fin.val_cast, shift, hIdxM, M, Nat.mod_add_mod, Nat.add_assoc]))).symm.trans hPrev
      let f := fP (tA + 2 + m)
      have hfC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩
      have hNot0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 => hNotSssStep m (by omega) (Finset.mem_filter.mpr ⟨hfC, h0⟩)
      have hLe1 : (f.val ∩ DeepSites D).card ≤ 1 := by
        have hE := hRP_edge (tA + 2 + m); obtain ⟨h1, h2, hne⟩ := dirE_owners hE
        have hS1 := shellRing_shell P ((hIdxM (tA + 2 + m)).cast hKFull.symm)
        have hS2 := shellRing_shell P ((hIdxM (tA + 2 + m + 1)).cast hKFull.symm)
        have hSub : f.val ∩ DeepSites D ⊆ f.val \ {rP (tA + 2 + m), rP (tA + 2 + m + 1)} := fun z hz =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.elim (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hS1 (by have hd := (Finset.mem_inter.mp hz).2; rwa [e] at hd))
              (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) hS2 (by have hd := (Finset.mem_inter.mp hz).2; rwa [e] at hd))⟩
        have hPairSub : ({rP (tA + 2 + m), rP (tA + 2 + m + 1)} : Finset _) ⊆ f.val := fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact hq.elim (· ▸ h1) (· ▸ h2)
        have hc := Finset.card_le_card hSub
        rw [Finset.card_sdiff_of_subset hPairSub, f.card, Finset.card_pair hne] at hc; omega
      obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp (show f ∈ Finset.univ.image (fun i => (B.st i).fOut) by rw [hDssEqImg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hFV : f.val = {(B.st j).vR, B.C.vertex j, B.C.vertex (finRotate B.C.length j)} := by rw [← hjEq, (B.st j).fOut_val, ← B.hNext j]
      have hDI : (B.C.vertex j, B.C.vertex (finRotate B.C.length j)) ∈ dirE f := by rw [← hjEq, B.hNext j]; exact (B.st j).fOut_dir
      have hE := hRP_edge (tA + 2 + m); obtain ⟨h1, h2, hne⟩ := dirE_owners hE
      have h1' := (Finset.mem_insert.mp (hFV ▸ h1)).elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _) (hD ▸ (B.st j).vR_mem)).elim) (fun hm => by simpa using hm)
      have h2' := (Finset.mem_insert.mp (hFV ▸ h2)).elim (fun hD => (Finset.disjoint_left.mp (disjoint_shell_deep D) (shellRing_shell P _) (hD ▸ (B.st j).vR_mem)).elim) (fun hm => by simpa using hm)
      have hStepW : rP (tA + 2 + (m + 1)) = B.C.vertex (finRotate B.C.length j) ∧ rP (tA + 2 + m) = B.C.vertex j := by
        rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2
        · exact absurd (e1.trans e2.symm) hne
        · exact ⟨by simpa [Nat.add_assoc] using e2, e1⟩
        · rw [e1, e2] at hE
          have : NeZero B.C.length := ⟨by have := B.hGe4; omega⟩
          have hj1 : finRotate B.C.length j = j + 1 := Fin.ext (by
            rw [finRotate_val, Fin.val_add]
            simp [Nat.mod_eq_of_lt (show 1 < B.C.length by have := B.hGe4; omega)])
          rw [hj1] at hDI; exact (positive_no_reverse D.normalizedCover f hDI hE).elim
        · exact absurd (e1.trans e2.symm) hne
      have hjI : j = ⟨(iN.val + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := B.C.vertex_injective (hStepW.2.symm.trans hPrevR)
      rw [hCRing shift (m + 1) (by omega)]
      have hEqS : shellRing P ((⟨(shift + (m + 1)) % M, Nat.mod_lt _ hMPos⟩ : Fin M).cast hKFull.symm) = rP (tA + 2 + (m + 1)) :=
        congrArg (shellRing P) (Fin.ext (by simp [shift, hIdxM, Nat.mod_add_mod, Nat.add_assoc]))
      rw [hEqS, hStepW.1, hjI]; exact congrArg B.C.vertex (Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]))
  have hAtR (j : Nat) (hj : j < M) : cRing D hT ha0 hKFull shift ⟨j, hj⟩ = rP (tA + 2 + j) := by
    rw [hCRing shift j hj]
    exact congrArg (shellRing P) (Fin.ext (by simp only [Fin.val_cast, shift, hIdxM, M, Nat.mod_add_mod, Nat.add_assoc]))
  have hR_I : cRing D hT ha0 hKFull shift ⟨capIdx, by omega⟩ = sI :=
    (hAtR capIdx (by omega)).trans (congrArg (shellRing P) (Fin.ext (by simp [hIdxM]; congr 1; omega)))
  have hR_A : cRing D hT ha0 hKFull shift ⟨capIdx + 1, by omega⟩ = sA :=
    (hAtR (capIdx + 1) (by omega)).trans (congrArg (shellRing P) (Fin.ext (by simp [hIdxM, show tA + 2 + (capIdx + 1) = tA + M by omega, Nat.add_mod_right])))
  have hR_B : cRing D hT ha0 hKFull shift ⟨capIdx + 2, by omega⟩ = sB :=
    (hAtR (capIdx + 2) (by omega)).trans (congrArg (shellRing P) (Fin.ext (by simp [hIdxM, show tA + 2 + (capIdx + 2) = (tA + 1) + M by omega, Nat.add_mod_right])))
  have hR_N : cRing D hT ha0 hKFull shift ⟨if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2, by have := Nat.mod_lt (capIdx + 1) hKPos; split_ifs <;> omega⟩ = sN := by
    have h0 : (capIdx + 1) % sk.K = 0 := by rw [show capIdx + 1 = sk.K by omega, Nat.mod_self]
    simp only [h0, Nat.zero_le, ↓reduceIte]; exact (hAtR 0 (by omega)).trans (by simp [sN])
  obtain ⟨B', hLB', hB'v⟩ := shiftD3BaseCycle D hd3 B iN.val
  have hCLen' : B'.C.length = sk.K := hLB'.trans hCLen
  have hRingIdx' : ∀ u : Fin sk.K,
      let idx t := if t ≤ capIdx then t else t + 2
      let hU : idx u.val < sk.K + 2 := by dsimp [idx]; split_ifs <;> omega
      cRing D hT ha0 hKFull shift ⟨idx u.val, hU⟩ = B'.C.vertex (u.cast hCLen'.symm) := fun u => by
    dsimp only
    exact (hRingIdx u).trans (hB'v (u.cast hCLen.symm)).symm
  exact ⟨B', hCLen', shift, capIdx, diag, hCapLt, hDiag01, capA, capB, hCapNe, hRingIdx', by simpa only [hR_I, hR_A, hR_B, hR_N] using hCapDir⟩

/-- Exact `D3CapGeomAlign` real-cover producer for `m = 30, d = 3, c1 = 0, c2 = 1, e1 = 0, q0 = 0`
(`KFull = sk.K + 2`, `sk.ears = #[]`).
(Honest upstream note: the `16` `c2 = 1, c1 = 1` bundles in `cyclicDPAllPayloads` have
`sk.ears.size = 1`, which cannot inhabit `D3CapGeomAlign.hEarsEmpty: sk.ears = #[]`.) -/
theorem d3CapGeomAlign_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 1)
    (hClean : oooBoundaryEdges D = ∅)
    (sk : Skel301) (hKFull : shellCount D = sk.K + 2) (hWF : checkSkel301D3WF sk 3 = true)
    (hEarsEmpty : sk.ears = #[]) :
    ∃ (B : D3BaseCycle D hd3) (hCLen : B.C.length = sk.K) (shift capIdx diag : Nat)
      (_ : capIdx < sk.K), (diag = 0 ∨ diag = 1) ∧
      ∃ (capFaceA capFaceB : D.Face),
        capFaceA ≠ capFaceB ∧
        (∀ u : Fin sk.K,
          let idx t := if t ≤ capIdx then t else t + 2
          let hU : idx u.val < sk.K + 2 := by dsimp [idx]; split_ifs <;> omega
          cRing D hT ha0 hKFull shift ⟨idx u.val, hU⟩ = B.C.vertex (u.cast hCLen.symm)) ∧
        (let rAt j hj := cRing D hT ha0 hKFull shift ⟨j, hj⟩
         let sI := rAt capIdx (by omega); let sA := rAt (capIdx + 1) (by omega); let sB := rAt (capIdx + 2) (by omega)
         let sN := rAt (if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2)
           (by have := Nat.mod_lt (capIdx + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
         if diag = 0 then dirE capFaceA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE capFaceB = {(sI, sA), (sA, sB), (sB, sI)}
         else dirE capFaceA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE capFaceB = {(sA, sB), (sB, sN), (sN, sA)}) :=
  d3Cap_inner D hT ha0 hm30 hd3 hc1 hc2 hClean sk hKFull hWF hEarsEmpty (cPatch D hT ha0) rfl

/-- Wrap `d3CapGeomAlign_of_cover` plus exact `(sdd, dss, ddd)` deep-core match into `D3CapGeomAlign`. -/
noncomputable def d3CapGeomAlign_of_match (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (_hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (sk : Skel301) (hKFull : shellCount D = sk.K + 2) (hWF : checkSkel301D3WF sk 3 = true)
    (hEarsEmpty : sk.ears = #[])
    (B : D3BaseCycle D hd3) (hCLen : B.C.length = sk.K) (shift capIdx diag : Nat)
    (hCapLt : capIdx < sk.K) (hDiag01 : diag = 0 ∨ diag = 1)
    (capFaceA capFaceB : D.Face) (hCapNe : capFaceA ≠ capFaceB)
    (hRingIdx : ∀ u : Fin sk.K,
      cRing D hT ha0 hKFull shift ⟨if u.val ≤ capIdx then u.val else u.val + 2, by split_ifs <;> omega⟩ =
        B.C.vertex (u.cast hCLen.symm))
    (hCapDir : let rAt j hj := cRing D hT ha0 hKFull shift ⟨j, hj⟩
      let sI := rAt capIdx (by omega); let sA := rAt (capIdx + 1) (by omega); let sB := rAt (capIdx + 2) (by omega)
      let sN := rAt (if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2)
        (by have := Nat.mod_lt (capIdx + 1) (by omega : 0 < sk.K); split_ifs <;> omega)
      if diag = 0 then dirE capFaceA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE capFaceB = {(sI, sA), (sA, sB), (sB, sI)}
      else dirE capFaceA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE capFaceB = {(sA, sB), (sB, sN), (sN, sA)})
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (hSDD : ∀ i : Fin sk.K,
      (B.st (i.cast hCLen.symm)).ddsF.length = (sk.sddEdgeNbrs.getD i.val #[]).size ∧
      ∀ (j : Nat) (hj : j < (B.st (i.cast hCLen.symm)).ddsF.length),
        let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j default
        let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [(skel301D3Props_of_wf hWF).hd]; decide)⟩).val
        (B.st (i.cast hCLen.symm)).ddsV[j + 1]'(by rw [(B.st _).hLen]; omega) = z du ∧
        (B.st (i.cast hCLen.symm)).ddsV[j]'(by rw [(B.st _).hLen]; omega) = z dv)
    (hDSS : ∀ u : Fin sk.K,
      (B.st (u.cast hCLen.symm)).vR = (deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by rw [(skel301D3Props_of_wf hWF).hd]; decide)⟩).val)
    (hDDD : ∀ j : Fin sk.dddEdgeNbrs.size,
      let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [(skel301D3Props_of_wf hWF).hd]; decide)⟩).val
      ∃ g : D.Face, g ∈ dddFaces D ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)})
    (hDDD0 : sk.dddEdgeNbrs.size = 0 → (dddFaces D).card = 0) :
    D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF :=
  let P3 := skel301D3Props_of_wf hWF
  let dddFace (j : Fin sk.dddEdgeNbrs.size) : D.Face := Classical.choose (hDDD j)
  { hCapLt := hCapLt, hDiag01 := hDiag01, hEarsEmpty := hEarsEmpty
    deepBij := deepBij, dddFace := dddFace
    sddFace := fun i j => (B.st (i.cast hCLen.symm)).ddsF[j.val]'(by rw [(hSDD i).1]; exact j.isLt)
    dssFace := fun u => (B.st (u.cast hCLen.symm)).fOut
    capFaceA := capFaceA, capFaceB := capFaceB
    hDDD_dir := fun j => (Classical.choose_spec (hDDD j)).2
    hDDD_eq := by
      have hSub : Finset.univ.image dddFace ⊆ dddFaces D := fun g hg => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; exact (Classical.choose_spec (hDDD j)).1
      by_cases h0 : sk.dddEdgeNbrs.size = 0
      · rw [Finset.card_eq_zero.mp (hDDD0 h0)]; exact (Finset.eq_empty_of_forall_notMem fun g hg => by
          obtain ⟨j, _, _⟩ := Finset.mem_image.mp hg; have := j.isLt; omega).symm
      · have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; omega
        have hLe1 := B.hDddLe1
        have hC1 : (dddFaces D).card = 1 := le_antisymm hLe1 (Finset.card_pos.mpr ⟨_, (Classical.choose_spec (hDDD ⟨0, by omega⟩)).1⟩)
        exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_image_of_injOn (fun a _ b _ _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)), Finset.card_univ, Fintype.card_fin, h1, hC1])).symm
    hSDD_dir := fun i j => by
      dsimp only; have hD := B.hSddDir (i.cast hCLen.symm) ⟨j.val, by rw [(hSDD i).1]; exact j.isLt⟩
      have hP := (hSDD i).2 j.val (by rw [(hSDD i).1]; exact j.isLt)
      rcases hS : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, _, _, _⟩
      rw [hS] at hP; dsimp only at hP hD
      rw [hD, hP.1, hP.2, ← hRingIdx i]
      have hGet : ∀ (arr : Array (Nat × Nat × Nat × Nat × Nat)) (k : Nat),
          (if h : k < arr.size then arr.getInternal k h else default) = arr.getD k default := fun arr k => by
        rw [Array.getD_eq_getD_getElem?]
        by_cases hk : k < arr.size
        · rw [dite_eq_left hk, Array.getElem?_eq_getElem hk, Option.getD_some]; rfl
        · rw [dite_eq_right hk, Array.getElem?_eq_none (by omega), Option.getD_none]
      rw [hGet, hS]
    hSDD_inj := fun i1 i2 j1 j2 h => by
      have hU := (B.hDdsUniq _ (Finset.mem_inter.mp (((B.st _).ddsF_iff _).mp (List.getElem_mem _))).2).unique (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)
      have hi : i1 = i2 := Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hU)
      subst hi; exact ⟨rfl, (List.Nodup.getElem_inj_iff (B.st _).ddsF_nodup).mp h⟩
    hDSS_dir := fun u => by
      dsimp only; have hD := B.hDssDir (u.cast hCLen.symm)
      have hV : finRotate B.C.length (u.cast hCLen.symm) = (⟨(u.val + 1) % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩ : Fin sk.K).cast hCLen.symm :=
        Fin.ext (by rw [finRotate_val]; change (u.val + 1) % B.C.length = (u.val + 1) % sk.K; rw [hCLen])
      rw [hV] at hD
      rw [hD, hDSS u, ← hRingIdx u, ← hRingIdx ⟨(u.val + 1) % sk.K, Nat.mod_lt _ (by have := P3.hK; omega)⟩]
    hDSS_inj := fun a b h => Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (B.hFOutInj h))
    hCap_dir := hCapDir
    hCap_ne := hCapNe }

/-! ### Section 4: Unconditional `D3ExcisedGeomAlign` Producer (`e1 = 1, q0 = 0, c2 = 0`) -/

/-- Unified cyclic-offset proof for `D3ExcisedGeomAlign.hSurvPos` (proves `hAdvance` once for both
the cut slot `(tCut, rCut)` and ordinary slots). -/
private theorem d3Excised_survPos {D : C30} {K : Nat} (hKPos : 0 < K) (hB7 : 7 ≤ D.B)
    (word : List Nat) (hWLen : word.length = K) (hWSum : word.sum = D.B - 1)
    (tCut : Fin K) (rCut : Fin (word.getD tCut.val 0))
    (kEar : Fin D.B) (cB : Nat → Fin D.B)
    (hrCutPrev : ownerStep D rCut.val (cB ((tCut.val + K - 1) % K)) = ownerPrev D kEar)
    (hFanStep : ∀ t : Fin K,
      ownerStep D (if t.val = tCut.val then word.getD t.val 0 + 1 else word.getD t.val 0)
        (cB ((t.val + K - 1) % K)) = cB t.val)
    (t : Fin K) (r : Nat) (hr : r < word.getD t.val 0) (hnc : ¬(t.val = tCut.val ∧ r = rCut.val)) :
    ((ownerStep D (if t.val = tCut.val ∧ rCut.val < r then r + 1 else r) (cB ((t.val + K - 1) % K))).val + D.B - (kEar.val + 1)) % D.B =
    (e1EdgeIdx (D.B - 1) word t.val r + (D.B - 1) - (e1EdgeIdx (D.B - 1) word tCut.val rCut.val + 1) % (D.B - 1)) % (D.B - 1) := by
  have hB0Pos : 0 < D.B - 1 := by omega
  let B0 := D.B - 1
  let pos (t' : Fin K) (r' : Nat) : Nat := (word.take t'.val).sum + r'
  let stepO (t' : Fin K) (r' : Nat) : Fin D.B :=
    ownerStep D (if t'.val = tCut.val ∧ rCut.val < r' then r' + 1 else r') (cB ((t'.val + K - 1) % K))
  have hTakeSucc (a : Nat) (ha : a < K) : (word.take (a + 1)).sum = (word.take a).sum + word.getD a 0 := by
    have hl : a < word.length := by rw [hWLen]; exact ha
    rw [List.take_succ_eq_append_getElem hl, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp [List.getD, hl]
  have hTakeMono (a b : Nat) (hab : a ≤ b) : (word.take a).sum ≤ (word.take b).sum := by
    have h := List.sum_append (l₁ := word.take a) (l₂ := (word.drop a).take (b - a))
    rw [show word.take a ++ (word.drop a).take (b - a) = word.take b by
      rw [← List.take_add, Nat.add_sub_cancel' hab]] at h
    omega
  have hSumLe (t' : Fin K) : pos t' (word.getD t'.val 0) ≤ B0 := by
    dsimp only [pos, B0]; rw [← hTakeSucc t'.val t'.isLt, ← hWSum]
    have h := List.sum_append (l₁ := word.take (t'.val + 1)) (l₂ := word.drop (t'.val + 1))
    rw [List.take_append_drop] at h; omega
  have hPosLt (t' : Fin K) (r' : Nat) (hr' : r' < word.getD t'.val 0) : pos t' r' < B0 := by
    have := hSumLe t'; dsimp only [pos] at *; omega
  have hPosInj (t1 t2 : Fin K) (r1 r2 : Nat) (h1 : r1 < word.getD t1.val 0) (h2 : r2 < word.getD t2.val 0)
      (he : pos t1 r1 = pos t2 r2) : t1 = t2 ∧ r1 = r2 := by
    by_contra hNe
    have htNe : t1.val ≠ t2.val := fun h => hNe ⟨Fin.ext h, by
      have ht := Fin.ext h; subst ht; dsimp only [pos] at he; omega⟩
    rcases lt_or_gt_of_ne htNe with hlt | hgt
    · have := hTakeMono (t1.val + 1) t2.val (by omega); have := hTakeSucc t1.val t1.isLt
      dsimp only [pos] at he; omega
    · have := hTakeMono (t2.val + 1) t1.val (by omega); have := hTakeSucc t2.val t2.isLt
      dsimp only [pos] at he; omega
  have hSlot (p : Nat) (hp : p < B0) : ∃ (t' : Fin K) (r' : Nat), r' < word.getD t'.val 0 ∧ pos t' r' = p := by
    have hGo : ∀ n, n ≤ K → p < (word.take n).sum → ∃ (t' : Fin K) (r' : Nat), r' < word.getD t'.val 0 ∧ pos t' r' = p := by
      intro n; induction n with
      | zero => intro _ h; simp at h
      | succ m ih =>
        intro hn h; by_cases hl : p < (word.take m).sum
        · exact ih (by omega) hl
        · have h1 := hTakeSucc m (by omega)
          have hle : (word.take m).sum ≤ p := Nat.le_of_not_lt hl
          rw [h1] at h
          exact ⟨⟨m, by omega⟩, p - (word.take m).sum, show p - (word.take m).sum < word.getD m 0 by omega, by dsimp only [pos]; omega⟩
    exact hGo K le_rfl (by rw [List.take_of_length_le (by rw [hWLen]), hWSum]; exact hp)
  have hModShift (a b c : Nat) : ((a + c) % B0 + B0 - ((b + c) % B0 + 1) % B0) % B0 = (a + B0 - (b + 1) % B0) % B0 := by
    have hModL (x y : Nat) : (x % B0 + B0 - y % B0) % B0 = (x + B0 - y % B0) % B0 := by
      have hy : y % B0 ≤ B0 := Nat.le_of_lt (Nat.mod_lt y hB0Pos)
      rw [Nat.add_sub_assoc hy (x % B0), Nat.mod_add_mod, ← Nat.add_sub_assoc hy x]
    have h1 : ((b + c) % B0 + 1) % B0 = (b + 1 + c) % B0 := by
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [h1, hModL (a + c) (b + 1 + c)]
    let q := c / B0
    have hDiv : c = q * B0 + c % B0 := by dsimp [q]; rw [Nat.mul_comm]; exact (Nat.div_add_mod c B0).symm
    have hbt : (b + 1) % B0 < B0 := Nat.mod_lt (b + 1) hB0Pos
    have hct : c % B0 < B0 := Nat.mod_lt c hB0Pos
    rw [show (b + 1 + c) % B0 = ((b + 1) % B0 + c % B0) % B0 from Nat.add_mod _ _ _]
    by_cases hs : (b + 1) % B0 + c % B0 < B0
    · rw [Nat.mod_eq_of_lt hs]
      have hEq : a + c + B0 - ((b + 1) % B0 + c % B0) = (a + B0 - (b + 1) % B0) + q * B0 := by
        have hS1 : (b + 1) % B0 ≤ B0 := Nat.le_of_lt hbt
        generalize q * B0 = Q at hDiv ⊢; omega
      rw [hEq, Nat.add_mul_mod_self_right]
    · have hLt : (b + 1) % B0 + c % B0 - B0 < B0 := by omega
      have hM : ((b + 1) % B0 + c % B0) % B0 = (b + 1) % B0 + c % B0 - B0 := by
        conv_lhs => rw [show (b + 1) % B0 + c % B0 = ((b + 1) % B0 + c % B0 - B0) + B0 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
      rw [hM]
      have hEq : a + c + B0 - ((b + 1) % B0 + c % B0 - B0) = (a + B0 - (b + 1) % B0) + (q + 1) * B0 := by
        rw [Nat.add_mul, Nat.one_mul]
        have hS1 : (b + 1) % B0 ≤ B0 := Nat.le_of_lt hbt
        generalize q * B0 = Q at hDiv ⊢; omega
      rw [hEq, Nat.add_mul_mod_self_right]
  have hOffEq (t' : Fin K) (r' : Nat) :
      (pos t' r' + B0 - (pos tCut rCut.val + 1) % B0) % B0 =
      (e1EdgeIdx B0 word t'.val r' + B0 - (e1EdgeIdx B0 word tCut.val rCut.val + 1) % B0) % B0 := by
    have hAftLe : aftEdgeCount (word.getD 0 0) ≤ B0 := by
      have h0 : word.getD 0 0 ≤ word.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by
        rw [List.getD, List.getElem?_eq_getElem (by rw [hWLen]; exact hKPos)]
        exact List.getElem_mem (by rw [hWLen]; exact hKPos))
      rw [hWSum] at h0; unfold aftEdgeCount; split_ifs <;> omega
    have hEq (x : Nat) : (x + B0 - aftEdgeCount (word.getD 0 0)) % B0 = (x + (B0 - aftEdgeCount (word.getD 0 0))) % B0 := by
      rw [Nat.add_sub_assoc hAftLe x]
    change _ = (((pos t' r' + B0 - aftEdgeCount (word.getD 0 0)) % B0 + B0 - ((pos tCut rCut.val + B0 - aftEdgeCount (word.getD 0 0)) % B0 + 1) % B0) % B0)
    rw [hEq, hEq, hModShift]
  have hStepAdd (a b : Nat) (k : Fin D.B) : ownerStep D a (ownerStep D b k) = ownerStep D (a + b) k :=
    Fin.ext (by simp only [ownerStep_val, Nat.mod_add_mod]; congr 1; omega)
  -- Unified one-step advance lemma covering BOTH the cut slot and ordinary slots.
  have hAdvance (tp t' : Fin K) (rp r' : Nat) (hrp : rp < word.getD tp.val 0) (hr' : r' < word.getD t'.val 0)
      (hSucc : pos t' r' = (pos tp rp + 1) % B0) :
      stepO t' r' = if tp.val = tCut.val ∧ rp = rCut.val then ownerStep D 1 kEar else D.boundary.next (stepO tp rp) := by
    by_cases hSame : rp + 1 < word.getD tp.val 0
    · have hLt : pos tp rp + 1 < B0 := by have := hSumLe tp; dsimp only [pos] at *; omega
      rw [Nat.mod_eq_of_lt hLt] at hSucc
      obtain ⟨htE, hrE⟩ := hPosInj t' tp r' (rp + 1) hr' hSame hSucc
      subst htE; subst hrE
      by_cases hcp : t'.val = tCut.val ∧ rp = rCut.val
      · rw [ite_eq_left hcp]
        dsimp only [stepO]
        rw [ite_eq_left ⟨hcp.1, by omega⟩, hcp.2]
        have ht : t' = tCut := Fin.ext hcp.1; subst ht
        rw [show rCut.val + 2 = 1 + (1 + rCut.val) by omega, ← hStepAdd, ← hStepAdd,
            hrCutPrev, show ownerStep D 1 (ownerPrev D kEar) = kEar by
              rw [show (1 : Nat) = 0 + 1 from rfl, ← owner_next_eq_step, ownerStep_zero_eq, owner_next_prev]]
      · rw [ite_eq_right hcp]
        dsimp only [stepO]
        have hIf : (if t'.val = tCut.val ∧ rCut.val < rp + 1 then rp + 2 else rp + 1) =
            (if t'.val = tCut.val ∧ rCut.val < rp then rp + 1 else rp) + 1 := by
          by_cases hc : t'.val = tCut.val
          · have hne : rp ≠ rCut.val := fun h => hcp ⟨hc, h⟩
            by_cases hlt : rCut.val < rp <;> [simp [hc, hlt, show rCut.val < rp + 1 by omega]; simp [hc, hlt, show ¬(rCut.val < rp + 1) by omega]]
          · simp [hc]
        rw [hIf, owner_next_eq_step]
    · have hEnd : rp + 1 = word.getD tp.val 0 := by omega
      have hEndVal : (if tp.val = tCut.val ∧ rp = rCut.val then ownerStep D 1 kEar else D.boundary.next (stepO tp rp)) = cB tp.val := by
        by_cases hcp : tp.val = tCut.val ∧ rp = rCut.val
        · rw [ite_eq_left hcp]
          have ht : tp = tCut := Fin.ext hcp.1; subst ht
          have h := hFanStep tp; rw [ite_eq_left rfl, ← hEnd, hcp.2] at h
          rw [show rCut.val + 1 + 1 = 1 + (1 + rCut.val) by omega, ← hStepAdd, ← hStepAdd,
              hrCutPrev, show ownerStep D 1 (ownerPrev D kEar) = kEar by
                rw [show (1 : Nat) = 0 + 1 from rfl, ← owner_next_eq_step, ownerStep_zero_eq, owner_next_prev]] at h
          exact h
        · rw [ite_eq_right hcp]; dsimp only [stepO]
          rw [owner_next_eq_step]
          have hIf : (if tp.val = tCut.val ∧ rCut.val < rp then rp + 1 else rp) + 1 =
              if tp.val = tCut.val then word.getD tp.val 0 + 1 else word.getD tp.val 0 := by
            by_cases hc : tp.val = tCut.val
            · have hne : rp ≠ rCut.val := fun h => hcp ⟨hc, h⟩
              have hlt : rCut.val < rp := by have := rCut.isLt; rw [hc] at hEnd; omega
              rw [ite_eq_left ⟨hc, hlt⟩, ite_eq_left hc]; omega
            · rw [ite_eq_right (by simp [hc]), ite_eq_right hc]; exact hEnd
          rw [hIf]; exact hFanStep tp
      rw [hEndVal]
      have hWalk (d : Nat) (hz : ∀ j < d, word.getD ((tp.val + 1 + j) % K) 0 = 0) :
          cB ((tp.val + d) % K) = cB tp.val ∧
          (word.take ((tp.val + 1 + d) % K)).sum % B0 = (pos tp rp + 1) % B0 := by
        induction d with
        | zero =>
          refine ⟨by simp [Nat.mod_eq_of_lt tp.isLt], ?_⟩
          have h1 : (word.take (tp.val + 1)).sum = pos tp rp + 1 := by
            rw [hTakeSucc tp.val tp.isLt]; dsimp only [pos]; omega
          by_cases hL : tp.val + 1 < K
          · rw [Nat.mod_eq_of_lt hL, h1]
          · rw [show tp.val + 1 = K by omega, Nat.mod_self, List.take_zero, List.sum_nil,
                ← h1, show tp.val + 1 = K by omega, List.take_of_length_le (by rw [hWLen]), hWSum, Nat.mod_self, Nat.zero_mod]
        | succ j ihw =>
          have hj := ihw (fun x hx => hz x (by omega))
          let u : Fin K := ⟨(tp.val + 1 + j) % K, Nat.mod_lt _ hKPos⟩
          have hu0 : word.getD u.val 0 = 0 := hz j (by omega)
          have huNe : u.val ≠ tCut.val := fun he => by have := rCut.isLt; rw [he] at hu0; omega
          have hP' : (u.val + K - 1) % K = (tp.val + j) % K := by
            rw [show u.val = ((tp.val + j) + 1) % K by dsimp [u]; congr 1; omega]; exact pred_mod_eq hKPos
          have hB' : cB ((tp.val + (j + 1)) % K) = cB ((tp.val + j) % K) := by
            have := hFanStep u; rw [ite_eq_right huNe, hu0, ownerStep_zero_eq, hP'] at this
            rw [show (tp.val + (j + 1)) % K = u.val by dsimp [u]; congr 1; omega]; exact this.symm
          have hW' : (word.take ((tp.val + 1 + (j + 1)) % K)).sum % B0 = (word.take u.val).sum % B0 := by
            have h1 : (word.take (u.val + 1)).sum = (word.take u.val).sum := by
              rw [hTakeSucc u.val u.isLt, hu0, add_zero]
            by_cases hL : u.val + 1 < K
            · rw [show (tp.val + 1 + (j + 1)) % K = u.val + 1 by
                rw [show tp.val + 1 + (j + 1) = (tp.val + 1 + j) + 1 by omega, ← Nat.mod_add_mod]
                exact Nat.mod_eq_of_lt hL, h1]
            · rw [show (tp.val + 1 + (j + 1)) % K = 0 by
                rw [show tp.val + 1 + (j + 1) = (tp.val + 1 + j) + 1 by omega, ← Nat.mod_add_mod,
                    show u.val + 1 = K by omega, Nat.mod_self],
                List.take_zero, List.sum_nil, Nat.zero_mod,
                ← h1, show u.val + 1 = K by omega, List.take_of_length_le (by rw [hWLen]), hWSum, Nat.mod_self]
          exact ⟨hB'.trans hj.1, hW'.trans hj.2⟩
      by_cases hDt : t'.val = tp.val
      · have hEqB : pos tp rp + 1 = B0 := by
          have hSL := hSumLe tp; dsimp only [pos] at hSucc hSL; rw [hDt] at hSucc hr'
          by_contra hNe; dsimp only [pos] at hNe
          have hlt : (word.take tp.val).sum + rp + 1 < B0 := by omega
          rw [Nat.mod_eq_of_lt hlt] at hSucc; omega
        rw [hEqB, Nat.mod_self] at hSucc
        have hT0 : (word.take tp.val).sum = 0 := by dsimp only [pos] at hSucc; rw [hDt] at hSucc; omega
        have hR0 : r' = 0 := by dsimp only [pos] at hSucc; rw [hDt] at hSucc; omega
        have hOnly : word.getD tp.val 0 = B0 := by dsimp only [pos] at hEqB; omega
        have hzAll (j : Nat) (hj : j < K - 1) : word.getD ((tp.val + 1 + j) % K) 0 = 0 := by
          let u : Fin K := ⟨(tp.val + 1 + j) % K, Nat.mod_lt _ hKPos⟩
          have huNe : u.val ≠ tp.val := fun he => by
            have hC := congrArg (fun x => (x + K - tp.val) % K) he
            have h1 : (u.val + K - tp.val) % K = j + 1 := by
              have hEqU : u.val = (tp.val + (j + 1)) % K := by dsimp [u]; congr 1; omega
              have hC := add_mod_sub_cancel hKPos (by omega : j + 1 < K) (s := tp.val)
              rwa [Nat.mod_eq_of_lt tp.isLt, ← hEqU] at hC
            rw [h1, show tp.val + K - tp.val = K by omega, Nat.mod_self] at hC; omega
          have hTot : word.getD u.val 0 + word.getD tp.val 0 ≤ B0 := by
            change word.getD u.val 0 + word.getD tp.val 0 ≤ D.B - 1
            rw [← hWSum]
            have hTake : ∀ a b : Nat, a < b → b ≤ K → (word.take a).sum + word.getD a 0 ≤ (word.take b).sum := fun a b hab hb => by
              have := hTakeSucc a (by omega); have := hTakeMono (a + 1) b (by omega); omega
            have hTK : word.take K = word := List.take_of_length_le (by rw [hWLen])
            rcases lt_or_gt_of_ne huNe with hlt | hgt
            · have := hTake u.val tp.val hlt (by omega); have := hTake tp.val K tp.isLt le_rfl
              rw [hTK] at this; omega
            · have := hTake tp.val u.val hgt (by omega); have := hTake u.val K u.isLt le_rfl
              rw [hTK] at this; omega
          change word.getD u.val 0 = 0; omega
        have hWAll := hWalk (K - 1) hzAll
        have hPt' : (t'.val + K - 1) % K = (tp.val + (K - 1)) % K := by rw [hDt]; congr 1; omega
        dsimp only [stepO]; rw [hR0, ite_eq_right (by simp), ownerStep_zero_eq, hPt', hWAll.1]
      · let m := (t'.val + K - (tp.val + 1) % K) % K
        have hMLt : m < K := Nat.mod_lt _ hKPos
        have hMzero (j : Nat) (hj : j < m) : word.getD ((tp.val + 1 + j) % K) 0 = 0 := by
          by_contra hnz
          let u : Fin K := ⟨(tp.val + 1 + j) % K, Nat.mod_lt _ hKPos⟩
          have hWpos : 0 < word.getD u.val 0 := Nat.pos_of_ne_zero hnz
          have hT1 := hTakeSucc u.val u.isLt
          have hTp1 := hTakeSucc tp.val tp.isLt
          by_cases hWrap : pos tp rp + 1 < B0
          · rw [Nat.mod_eq_of_lt hWrap] at hSucc
            have hLt' : tp.val < t'.val := by
              by_contra hge; rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | hgt
              · exact hDt he
              · have := hTakeMono (t'.val + 1) tp.val (by omega); have := hTakeSucc t'.val t'.isLt
                dsimp only [pos] at hSucc; omega
            have hmE : m = t'.val - (tp.val + 1) := by
              dsimp [m]; rw [Nat.mod_eq_of_lt (by omega : tp.val + 1 < K),
                  show t'.val + K - (tp.val + 1) = (t'.val - (tp.val + 1)) + K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hUeq : u.val = tp.val + 1 + j := Nat.mod_eq_of_lt (by omega)
            have h1 := hTakeMono (tp.val + 1) u.val (by omega)
            have h2 := hTakeMono (u.val + 1) t'.val (by omega)
            dsimp only [pos] at hSucc; omega
          · have hEqB : pos tp rp + 1 = B0 := by have := hSumLe tp; dsimp only [pos] at *; omega
            rw [hEqB, Nat.mod_self] at hSucc
            have hT0 : (word.take t'.val).sum = 0 := by dsimp only [pos] at hSucc; omega
            by_cases hc : tp.val + 1 + j < K
            · have hUeq : u.val = tp.val + 1 + j := Nat.mod_eq_of_lt hc
              have h1 := hTakeMono (tp.val + 1) u.val (by omega)
              have h2 := hTakeMono (u.val + 1) word.length (by rw [hWLen]; omega)
              rw [List.take_length, hWSum] at h2; dsimp only [pos] at hEqB; omega
            · have hUeq : u.val = tp.val + 1 + j - K := by
                change (tp.val + 1 + j) % K = tp.val + 1 + j - K
                have hLtU : tp.val + 1 + j - K < K := by have := tp.isLt; omega
                conv_lhs => rw [show tp.val + 1 + j = (tp.val + 1 + j - K) + K by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hLtU]
              have hULt : u.val < t'.val := by
                dsimp [m] at hj; by_cases hct : tp.val + 1 < K
                · rw [Nat.mod_eq_of_lt hct] at hj
                  by_cases hlt : t'.val < tp.val + 1
                  · rw [Nat.mod_eq_of_lt (by omega)] at hj; omega
                  · rw [show t'.val + K - (tp.val + 1) = (t'.val - (tp.val + 1)) + K by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj; omega
                · rw [show tp.val + 1 = K by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
                      Nat.mod_eq_of_lt t'.isLt] at hj; omega
              have h2 := hTakeMono (u.val + 1) t'.val (by omega); omega
        have hWalkM := hWalk m hMzero
        have hEqT : (tp.val + 1 + m) % K = t'.val := by
          simpa [m, Nat.mod_add_mod] using mod_add_sub_eq hKPos t'.isLt (s := (tp.val + 1) % K)
        have hPt' : (t'.val + K - 1) % K = (tp.val + m) % K := by
          rw [← hEqT, show tp.val + 1 + m = (tp.val + m) + 1 by omega]; exact pred_mod_eq hKPos
        have hR0 : r' = 0 := by
          have hEq := hWalkM.2; rw [hEqT, ← hSucc] at hEq
          have hSL := hSumLe t'; dsimp only [pos] at hSucc hEq hSL
          rw [Nat.mod_eq_of_lt (by omega : (word.take t'.val).sum < B0)] at hEq; omega
        dsimp only [stepO]; rw [hR0, ite_eq_right (by simp), ownerStep_zero_eq, hPt', hWalkM.1]
  have hStepAll (d : Nat) (hd : d < D.B - 2) :
      ∀ (t' : Fin K) (r' : Nat), r' < word.getD t'.val 0 →
        pos t' r' = (pos tCut rCut.val + 1 + d) % B0 →
        stepO t' r' = ownerStep D (d + 1) kEar := by
    induction d with
    | zero =>
      intro t' r' hr' hP
      have h := hAdvance tCut t' rCut.val r' rCut.isLt hr' (by simpa using hP)
      simpa using h
    | succ k ih =>
      intro t' r' hr' hP
      let pPrev := (pos tCut rCut.val + 1 + k) % B0
      obtain ⟨tp, rp, hrp, hpp⟩ := hSlot pPrev (Nat.mod_lt _ hB0Pos)
      have hPrevEq := ih (by omega) tp rp hrp hpp
      have hPrevNC : ¬(tp.val = tCut.val ∧ rp = rCut.val) := by
        intro ⟨h1, h2⟩; have h1' : tp = tCut := Fin.ext h1; rw [h1', h2] at hpp
        have hpLt := hPosLt tCut rCut.val rCut.isLt
        have h1 := congrArg (fun x => (x + B0 - (pos tCut rCut.val + 1) % B0) % B0) hpp.symm
        have hC := add_mod_sub_cancel hB0Pos (by omega : k < B0) (s := pos tCut rCut.val + 1)
        dsimp only [pPrev] at h1
        rw [show pos tCut rCut.val + 1 + k = (pos tCut rCut.val + 1) + k by omega, hC] at h1
        have hL : (pos tCut rCut.val + B0 - (pos tCut rCut.val + 1) % B0) % B0 = B0 - 1 := by
          by_cases c : pos tCut rCut.val + 1 < B0
          · rw [Nat.mod_eq_of_lt c, show pos tCut rCut.val + B0 - (pos tCut rCut.val + 1) = B0 - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]
          · rw [show pos tCut rCut.val + 1 = B0 by omega, Nat.mod_self, Nat.sub_zero,
                show pos tCut rCut.val = B0 - 1 by omega, show B0 - 1 + B0 = (B0 - 1) + B0 by rfl,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have hSuccPos : pos t' r' = (pos tp rp + 1) % B0 := by
        rw [hP, hpp, Nat.mod_add_mod, show pos tCut rCut.val + 1 + (k + 1) = pos tCut rCut.val + 1 + k + 1 by omega]
      have hAdv := hAdvance tp t' rp r' hrp hr' hSuccPos
      rw [ite_eq_right hPrevNC, hPrevEq, owner_next_eq_step] at hAdv
      exact hAdv
  set d := (pos t r + B0 - (pos tCut rCut.val + 1) % B0) % B0
  have hdLt : d < B0 := Nat.mod_lt _ hB0Pos
  have hdNotLast : d < D.B - 2 := by
    by_contra hGe; have hEq : d = B0 - 1 := by omega
    have hLt1 := hPosLt t r hr; have hLt2 := hPosLt tCut rCut.val rCut.isLt
    have h1 : pos t r = pos tCut rCut.val := by
      have h2 := congrArg (fun x => ((pos tCut rCut.val + 1) + x) % B0) hEq
      have hC := mod_add_sub_eq hB0Pos hLt1 (s := pos tCut rCut.val + 1)
      rw [hC] at h2; rw [h2, show pos tCut rCut.val + 1 + (B0 - 1) = pos tCut rCut.val + B0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hLt2]
    have htEq := hPosInj t tCut r rCut.val hr rCut.isLt h1
    exact hnc ⟨congrArg Fin.val htEq.1, htEq.2⟩
  have hPeq : pos t r = (pos tCut rCut.val + 1 + d) % B0 := by
    have hLt1 := hPosLt t r hr
    simpa [d, Nat.add_assoc, Nat.mod_add_mod, Nat.add_comm] using
      (mod_add_sub_eq hB0Pos hLt1 (s := pos tCut rCut.val + 1)).symm
  have hRes := hStepAll d hdNotLast t r hr hPeq
  dsimp only [stepO] at hRes
  rw [hRes, ownerStep_val, ← hOffEq t r]
  have hK1 : ((d + (kEar.val + 1)) % D.B + D.B - (kEar.val + 1)) % D.B = d := by
    by_cases c : kEar.val + 1 < D.B
    · have hC := add_mod_sub_cancel D.boundary.count_pos (by omega : d < D.B) (s := kEar.val + 1)
      rw [Nat.mod_eq_of_lt c, Nat.add_comm (kEar.val + 1) d] at hC; exact hC
    · have hE : kEar.val + 1 = D.B := by have := kEar.isLt; omega
      rw [hE, Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : d < D.B)]
  rw [show kEar.val + (d + 1) = d + (kEar.val + 1) by omega, hK1]

/-- **Unconditional `D3ExcisedGeomAlign` Producer** upgrading any `D3CleanCoreAlign`
via `singleEar_oooBoundaryEdges_eq_of_cover`, `extractSingleEarCutData`, and
`TwoDeep.AutomatonSpec.singleEar_outer_fan_structure`. -/
theorem d3ExcisedGeomAlign_of_core (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (core : D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF) :
    ∃ (kEar : Fin D.B) (hEar : isRawOOOEars D kEar) (word : List Nat) (tCut rCut cutPos : Nat),
      Nonempty (D3ExcisedGeomAlign D hT ha0 sk modeId hK skShift hWF kEar hEar word tCut rCut cutPos) := by
  let P3 := skel301D3Props_of_wf hWF
  have hK4 : 4 ≤ sk.K := P3.hK
  have hKPos : 0 < sk.K := by omega
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hB0Pos : 0 < D.B - 1 := by omega
  obtain ⟨kEar, hkSingle, hOOO⟩ := singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0
  let P := cPatch D hT ha0
  let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P ⟨kEar, hkSingle, hOOO⟩
  have hKe : cd.kEar = kEar := by
    have h1 := cd.ooo_eq; rw [hOOO] at h1
    have hm : kEar ∈ ({boundaryPrev D cd.kEar, cd.kEar} : Finset _) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine hm.elim (fun h => (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D hkSingle.1 ?_).elim) (·.symm)
    have hnp : D.boundary.next (boundaryPrev D cd.kEar) = cd.kEar := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D cd.kEar
    rw [h, hnp]; exact cd.isSingle.1
  have hKP : cd.kPrev = ownerPrev D kEar := by rw [cd.kPrev_eq, hKe]
  have hKN : cd.kNext = D.boundary.next kEar := by rw [cd.kNext_eq, hKe]
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  obtain ⟨tCut, htCut⟩ := cRing_surj D hT ha0 hK dpSh cd.sCut_shell
  let rawW := canonicalDihedralWord D hT ha0 hK dpSh false
  let word := excisedEarWord rawW tCut.val
  have hWLen : word.length = sk.K := (excisedEarWord_length rawW tCut.val).trans (by simp [rawW, canonicalDihedralWord, extractedShellWord])
  have hWGet (t : Fin sk.K) : word.getD t.val 0 = fanDegree D (cRing D hT ha0 hK dpSh t) + if t.val = tCut.val then 1 else 0 := by
    rw [excisedEarWord_getD (by simp [rawW, canonicalDihedralWord, extractedShellWord]),
        canonicalDihedralWord_getD D hT ha0 hK dpSh false t.isLt]
    simp only [beq_iff_eq]; rfl
  have hSzP : P.size = sk.K := (centralPatch_size_eq_shellCount P).trans hK
  let iOf (t : Fin sk.K) : Fin P.size := (dihedralShellIdx hKPos dpSh false t).cast hSzP.symm
  have hVert (t : Fin sk.K) : P.vertex (iOf t) = cRing D hT ha0 hK dpSh t := rfl
  have hSup (t : Fin sk.K) : supIdx P (iOf t) = cBOf D hT ha0 hK dpSh t.val := by
    simp [supIdx, cBOf, iOf, Nat.mod_eq_of_lt t.isLt]
  have hSupPrev (t : Fin sk.K) : supIdx P ((finRotate P.size).symm (iOf t)) = cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K) := by
    have hSym : (finRotate P.size).symm (iOf t) = iOf ⟨(t.val + sk.K - 1) % sk.K, Nat.mod_lt _ hKPos⟩ := by
      apply (finRotate P.size).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      rw [finRotate_val]; dsimp [iOf, dihedralShellIdx]; rw [hSzP, Nat.mod_add_mod, Nat.add_assoc]; simp [Nat.add_mod, prev_next_mod hKPos t.isLt, Nat.mod_eq_of_lt t.isLt]
    rw [hSym, hSup]
  have hEqCut (t : Fin sk.K) : cRing D hT ha0 hK dpSh t = cd.sCut ↔ t = tCut :=
    ⟨fun h => cRing_inj D hT ha0 hK dpSh (h.trans htCut.symm), fun h => by subst h; exact htCut⟩
  have hFanCut := singleEar_outer_fan_structure D P cd (iOf tCut)
  rw [hVert tCut, hSupPrev tCut, hSup tCut] at hFanCut
  have hWtCut : word.getD tCut.val 0 = fanDegree D cd.sCut + 1 := by rw [hWGet tCut, htCut]; simp
  obtain ⟨rCut0, hrCutPrev, hrCutEnd, hrCutOrd, hrCutImg⟩ := hFanCut.2.2 htCut
  let rCut : Fin (word.getD tCut.val 0) := ⟨rCut0.val, by have := rCut0.isLt; rw [hWtCut]; simpa [htCut] using this⟩
  have hrCutLt : rCut.val < word.getD tCut.val 0 := rCut.isLt
  have hOrdBndEq : cd.ordBnd = ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar) := by
    rw [cd.ordBnd_eq, hKe, hKP]
  have hFanStep (t : Fin sk.K) :
      ownerStep D (if t.val = tCut.val then word.getD t.val 0 + 1 else word.getD t.val 0) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K)) = cBOf D hT ha0 hK dpSh t.val := by
    by_cases ht : t = tCut
    · subst ht; rw [ite_eq_left rfl, hWtCut]; simpa [htCut] using hrCutEnd
    · have hnt : t.val ≠ tCut.val := fun h => ht (Fin.ext h)
      rw [ite_eq_right hnt]
      have hF := singleEar_outer_fan_structure D P cd (iOf t)
      rw [hVert t, hSupPrev t, hSup t] at hF
      have hneS : cRing D hT ha0 hK dpSh t ≠ cd.sCut := mt (hEqCut t).mp ht
      have hWt : word.getD t.val 0 = fanDegree D (cRing D hT ha0 hK dpSh t) := by rw [hWGet t, ite_eq_right hnt, Nat.add_zero]
      rw [hWt]; simpa [hneS] using (hF.2.1 hneS).1
  have hFanDir' (t : Fin sk.K) (r : Nat) (hr : r < word.getD t.val 0) :
      let oA := ownerStep D (if t.val = tCut.val ∧ rCut.val < r then r + 1 else r) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K))
      let oB := if t.val = tCut.val ∧ r = rCut.val then ownerStep D 2 (ownerPrev D kEar) else D.boundary.next oA
      let fR := if t.val = tCut.val ∧ r = rCut.val then cd.fBack else boundaryEdgeFace D oA
      (t.val = tCut.val ∧ r = rCut.val → oA = ownerPrev D kEar) ∧
      (¬(t.val = tCut.val ∧ r = rCut.val) → oA ≠ kEar ∧ oA ≠ ownerPrev D kEar) ∧
      dirE fR = {(cRing D hT ha0 hK dpSh t, D.boundary.owner oA), (D.boundary.owner oA, D.boundary.owner oB), (D.boundary.owner oB, cRing D hT ha0 hK dpSh t)} := by
    intro oA oB fR
    by_cases hc : t.val = tCut.val ∧ r = rCut.val
    · have htE : t = tCut := Fin.ext hc.1; subst htE
      have hoA : oA = ownerPrev D kEar := by dsimp [oA]; simp [hc.2]; rw [show rCut.val = rCut0.val from rfl]; exact hrCutPrev.trans hKP
      have hoB : oB = D.boundary.next kEar := by
        dsimp [oB]; rw [ite_eq_left hc, show (2 : Nat) = 1 + 1 by rfl, ← ownerStep_add,
            show ownerStep D 1 (ownerPrev D kEar) = D.boundary.next (ownerPrev D kEar) by rw [← owner_next_eq_step, ownerStep_zero_eq],
            owner_next_prev, ← owner_next_eq_step, ownerStep_zero_eq]
      refine ⟨fun _ => hoA, fun h => absurd hc h, ?_⟩
      dsimp [fR]; rw [ite_eq_left hc, hoA, hoB, htCut, ← hKP, ← hKN]; unfold dirE; rw [cd.fBack_dir]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    · have hMemOrd : oA ∈ cd.ordBnd ∧ boundaryEdgeApex D oA = cRing D hT ha0 hK dpSh t := by
        by_cases ht : t = tCut
        · subst ht; have hnr : r ≠ rCut0.val := fun h => hc ⟨rfl, h⟩
          have hrF : (⟨r, by rw [hWtCut] at hr; simpa [htCut] using hr⟩ : Fin _) ≠ rCut0 := fun h => hnr (congrArg Fin.val h)
          have h := hrCutOrd ⟨r, by rw [hWtCut] at hr; simpa [htCut] using hr⟩ hrF
          have hIdxEq : (if t.val = t.val ∧ rCut.val < r then r + 1 else r) = if r < rCut0.val then r else r + 1 := by
            change (if t.val = t.val ∧ rCut0.val < r then r + 1 else r) = _
            by_cases hlt : r < rCut0.val <;> [simp [hlt, show ¬(rCut0.val < r) by omega]; simp [hlt, show rCut0.val < r by omega]]
          dsimp only [oA]; rw [hIdxEq]; exact ⟨h.1, h.2⟩
        · have hnt : t.val ≠ tCut.val := fun h => ht (Fin.ext h)
          have hF := singleEar_outer_fan_structure D P cd (iOf t); rw [hVert t, hSupPrev t, hSup t] at hF
          have hneS : cRing D hT ha0 hK dpSh t ≠ cd.sCut := mt (hEqCut t).mp ht
          have hWt : word.getD t.val 0 = fanDegree D (cRing D hT ha0 hK dpSh t) := by rw [hWGet t, ite_eq_right hnt, Nat.add_zero]
          dsimp [oA]; rw [ite_eq_right (by simp [hnt])]
          exact (hF.2.1 hneS).2.1 r (by rw [← hWt]; simpa [hneS] using hr)
      rw [hOrdBndEq] at hMemOrd; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hMemOrd
      refine ⟨fun h => absurd h hc, fun _ => ⟨hMemOrd.1.2, hMemOrd.1.1⟩, ?_⟩
      dsimp [fR, oB]; rw [ite_eq_right hc, ite_eq_right hc]; unfold dirE; rw [boundaryEdgeFace_directedEdges D oA, hMemOrd.2]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  have hWSum : word.sum = D.B - 1 := by
    -- Sum of `fanDegree` over `ShellSites D` equals `cd.ordBnd.card = D.B - 2`, plus `1` at `tCut`.
    have hOrdCard : cd.ordBnd.card = D.B - 2 := by
      have hne : ownerPrev D kEar ≠ kEar := fun h => by
        have := congrArg D.boundary.next h; rw [owner_next_prev] at this
        exact owner_ne_next D kEar this
      rw [hOrdBndEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hSumF : ∑ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK dpSh t) = D.B - 2 := by
      have hPart (t : Fin sk.K) : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D (cRing D hT ha0 hK dpSh t) ⊆ cd.ordBnd := fun k hk => by
        have hap : boundaryEdgeApex D k = cRing D hT ha0 hK dpSh t := (Finset.mem_filter.mp hk).2
        have hNotOOO : k ∉ oooBoundaryEdges D := fun hm =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_filter.mp hm).2 (hap ▸ cRing_shell D hT ha0 hK dpSh t)
        rw [hOOO] at hNotOOO; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, boundaryPrev_eq_ownerPrev] at hNotOOO
        rw [hOrdBndEq]; simp [hNotOOO.1, hNotOOO.2]
      have hU : Finset.univ.biUnion (fun t : Fin sk.K => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D (cRing D hT ha0 hK dpSh t)) = cd.ordBnd := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
        · rintro ⟨t, ht⟩; exact hPart t ht
        · intro hk; have hNotOOO : k ∉ oooBoundaryEdges D := by rw [hOOO]; rw [hOrdBndEq] at hk; simp [boundaryPrev_eq_ownerPrev] at hk ⊢; exact ⟨hk.1, hk.2⟩
          have hSh : boundaryEdgeApex D k ∈ ShellSites D := (boundaryEdgeApex_mem_boundary_or_shell D k).resolve_left fun hb => hNotOOO (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩)
          obtain ⟨t, ht⟩ := cRing_surj D hT ha0 hK dpSh hSh
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm⟩⟩
      have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin sk.K))) (fun t => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D (cRing D hT ha0 hK dpSh t)) :=
        fun a _ b _ hab => Finset.disjoint_left.mpr fun k ha hb => hab (cRing_inj D hT ha0 hK dpSh ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
      rw [show (∑ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK dpSh t)) = cd.ordBnd.card by rw [← hU, Finset.card_biUnion hDisj]; rfl, hOrdCard]
    have hWSumE : word.sum = ∑ t : Fin sk.K, word.getD t.val 0 := by
      have := list_range_sum_eq_finset_sum (fun t => word.getD t 0) sk.K
      rw [← this]; congr 1; exact List.ext_getElem (by simp [hWLen]) fun i h1 _ => by simp [List.getD, h1]
    rw [hWSumE]; simp_rw [hWGet]; rw [Finset.sum_add_distrib, hSumF]
    have h1 : (∑ t : Fin sk.K, if t.val = tCut.val then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single tCut (fun t _ hne => ite_eq_right (fun h => hne (Fin.ext h))) (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [h1]; have hB2 : 2 ≤ D.B := by have := seven_le_boundary D; omega
    generalize D.B = n at hB2 ⊢; omega
  let stepO (t : Fin sk.K) (r : Fin (word.getD t.val 0)) : Fin D.B :=
    ownerStep D (if t.val = tCut.val ∧ rCut.val < r.val then r.val + 1 else r.val) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K))
  have hSurvUniq (k : Fin D.B) (hk : k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)) :
      ∃! p : Σ t : Fin sk.K, Fin (word.getD t.val 0), ¬(p.1.val = tCut.val ∧ p.2.val = rCut.val) ∧ stepO p.1 p.2 = k := by
    have hkOrd : k ∈ cd.ordBnd := by rwa [hOrdBndEq]
    have hNotOOO : k ∉ oooBoundaryEdges D := by rw [hOOO]; rw [hOrdBndEq] at hkOrd; simp [boundaryPrev_eq_ownerPrev] at hkOrd ⊢; exact ⟨hkOrd.1, hkOrd.2⟩
    have hSh : boundaryEdgeApex D k ∈ ShellSites D := (boundaryEdgeApex_mem_boundary_or_shell D k).resolve_left fun hb => hNotOOO (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩)
    obtain ⟨pk, hpk⟩ := cRing_surj D hT ha0 hK dpSh hSh
    have hkS : k ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D (cRing D hT ha0 hK dpSh pk) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk.symm⟩
    have hPkEx : ∃ r : Fin (word.getD pk.val 0), ¬(pk.val = tCut.val ∧ r.val = rCut.val) ∧ stepO pk r = k := by
      by_cases ht : pk = tCut
      · subst ht; rw [hrCutImg] at hkS; obtain ⟨r, hrMem, hrEq⟩ := Finset.mem_image.mp hkS
        have hrNe : r ≠ rCut0 := (Finset.mem_erase.mp hrMem).1
        refine ⟨⟨r.val, by rw [hWtCut]; simpa [htCut] using r.isLt⟩, fun ⟨_, hr'⟩ => hrNe (Fin.ext hr'), ?_⟩
        dsimp [stepO]; rw [show (if pk.val = pk.val ∧ rCut.val < r.val then r.val + 1 else r.val) = if r.val < rCut0.val then r.val else r.val + 1 by
          have : r.val ≠ rCut0.val := fun h => hrNe (Fin.ext h); change (if pk.val = pk.val ∧ rCut0.val < r.val then r.val + 1 else r.val) = _; by_cases hl : r.val < rCut0.val <;> [simp [hl, show ¬(rCut0.val < r.val) by omega]; simp [hl, show rCut0.val < r.val by omega]]]
        exact hrEq
      · have hnt : pk.val ≠ tCut.val := fun h => ht (Fin.ext h)
        have hF := singleEar_outer_fan_structure D P cd (iOf pk); rw [hVert pk, hSupPrev pk, hSup pk] at hF
        have hneS : cRing D hT ha0 hK dpSh pk ≠ cd.sCut := mt (hEqCut pk).mp ht
        rw [(hF.2.1 hneS).2.2] at hkS; obtain ⟨r, _, hrEq⟩ := Finset.mem_image.mp hkS
        have hWt : word.getD pk.val 0 = fanDegree D (cRing D hT ha0 hK dpSh pk) := by rw [hWGet pk, ite_eq_right hnt, Nat.add_zero]
        refine ⟨⟨r.val, by rw [hWt]; simpa [hneS] using r.isLt⟩, fun ⟨h1, _⟩ => hnt h1, ?_⟩
        dsimp [stepO]; rw [ite_eq_right (by simp [hnt])]; exact hrEq
    obtain ⟨rk, hrkNC, hrkEq⟩ := hPkEx
    refine ⟨⟨pk, rk⟩, ⟨hrkNC, hrkEq⟩, fun q ⟨hqNC, hqEq⟩ => ?_⟩
    have hApexQ : boundaryEdgeApex D (stepO q.1 q.2) = cRing D hT ha0 hK dpSh q.1 := by
      have hD := (hFanDir' q.1 q.2.val q.2.isLt).2.2; rw [ite_eq_right hqNC] at hD
      have h1 := boundaryEdgeFace_directedEdges D (stepO q.1 q.2)
      have hMem : (cRing D hT ha0 hK dpSh q.1, D.boundary.owner (stepO q.1 q.2)) ∈ dirE (boundaryEdgeFace D (stepO q.1 q.2)) := by
        rw [hD]; exact Finset.mem_insert_self _ _
      unfold dirE at hMem; rw [h1] at hMem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) (cRing_shell D hT ha0 hK dpSh q.1)).elim
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) (cRing_shell D hT ha0 hK dpSh q.1)).elim
      · exact h.symm
    have htEq : q.1 = pk := cRing_inj D hT ha0 hK dpSh (by rw [← hApexQ, hqEq, hpk])
    rcases q with ⟨tq, rq⟩; dsimp only at htEq hqNC hqEq; subst htEq
    have hLtB : word.getD tq.val 0 < D.B := by
      have hF := singleEar_outer_fan_structure D P cd (iOf tq); rw [hVert tq] at hF
      have hDeg : fanDegree D (cRing D hT ha0 hK dpSh tq) ≤ D.B - 2 := by
        have hSub : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D (cRing D hT ha0 hK dpSh tq) ⊆ cd.ordBnd := fun x hx => by
          have hap : boundaryEdgeApex D x = cRing D hT ha0 hK dpSh tq := (Finset.mem_filter.mp hx).2
          have hN : x ∉ oooBoundaryEdges D := fun hm => Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_filter.mp hm).2 (hap ▸ cRing_shell D hT ha0 hK dpSh tq)
          rw [hOOO] at hN; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, boundaryPrev_eq_ownerPrev] at hN; rw [hOrdBndEq]; simp [hN.1, hN.2]
        have hCard := Finset.card_le_card hSub
        have hne : ownerPrev D kEar ≠ kEar := fun h => owner_ne_next D kEar (by have h2 := congrArg D.boundary.next h; rw [owner_next_prev] at h2; exact h2)
        rw [hOrdBndEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hCard; exact hCard
      have hW := hWGet tq
      by_cases hc : tq.val = tCut.val
      · rw [ite_eq_left hc] at hW; omega
      · rw [ite_eq_right hc] at hW; omega
    have h1 := congrArg Fin.val (hqEq.trans hrkEq.symm); rw [ownerStep_val, ownerStep_val] at h1
    have h2 := congrArg (fun x => (x + D.B - (cBOf D hT ha0 hK dpSh ((tq.val + sk.K - 1) % sk.K)).val % D.B) % D.B) h1
    have hRqLt : (if tq.val = tCut.val ∧ rCut.val < rq.val then rq.val + 1 else rq.val) < D.B := by
      have := rq.isLt; by_cases hc : tq.val = tCut.val
      · by_cases hl : rCut.val < rq.val <;> simp [hc, hl] <;> omega
      · simp [hc]; omega
    have hRkLt : (if tq.val = tCut.val ∧ rCut.val < rk.val then rk.val + 1 else rk.val) < D.B := by
      have := rk.isLt; by_cases hc : tq.val = tCut.val
      · by_cases hl : rCut.val < rk.val <;> simp [hc, hl] <;> omega
      · simp [hc]; omega
    rw [add_mod_sub_cancel D.boundary.count_pos hRqLt,
        add_mod_sub_cancel D.boundary.count_pos hRkLt] at h2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      by_cases hc : tq.val = tCut.val
      · by_cases hq : rCut.val < rq.val <;> by_cases hk : rCut.val < rk.val <;> simp [hc, hq, hk] at h2 <;> omega
      · simp [hc] at h2; exact h2)))
  let cutPos := e1EdgeIdx (D.B - 1) word tCut.val rCut.val
  have hSurvPos (t : Fin sk.K) (r : Nat) (hr : r < word.getD t.val 0) (hnc : ¬(t.val = tCut.val ∧ r = rCut.val)) :
      ((ownerStep D (if t.val = tCut.val ∧ rCut.val < r then r + 1 else r) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K))).val + D.B - (kEar.val + 1)) % D.B =
      (e1EdgeIdx (D.B - 1) word t.val r + (D.B - 1) - (cutPos + 1) % (D.B - 1)) % (D.B - 1) :=
    d3Excised_survPos hKPos hB7 word hWLen hWSum tCut rCut kEar (cBOf D hT ha0 hK dpSh) (hrCutPrev.trans hKP) hFanStep t r hr hnc
  exact ⟨kEar, hkSingle.1, word, tCut.val, rCut.val, cutPos, ⟨{
    toD3CleanCoreAlign := core
    hOOO := hOOO
    hTcutLt := tCut.isLt
    hRcutLt := hrCutLt
    hWLen := hWLen
    hWSum := hWSum
    hCutEq := rfl
    chordFace := cd.fBack
    hBndStep := hFanStep
    hFanDir := hFanDir'
    hSurvBndUniq := hSurvUniq
    hSurvPos := hSurvPos }⟩⟩

/-- **Unconditional `md[19]` `zOnly` `D3CleanCoreAlign` & `Skel301CleanMatch`**
(reflecting `D` via `reflectCover` when `mirror = true`). -/
theorem d3CleanCoreAlign_md19_z_of_cover (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hK11 : shellCount D = 11) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hK' : shellCount D' = 11 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hK11 else by dsimp only [D']; rw [ite_eq_right h]; exact hK11
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size) (skShift : Nat),
        si ∈ [9, 10, 19, 20] ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : 11 = sk.K) (hWF : checkSkel301D3WF sk cert.modeId = true),
          Nonempty (D3CleanCoreAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF) := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.1 hB16 he1
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 12 :=
    fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), (hCap z hz).trans (by decide)⟩
  have hDddLe1 : (dddFaces D).card ≤ 1 := (extractD3BaseCycle D hT hm30 hd3).hDddLe1
  have hRes : _ :=
    if hF0 : (dddFaces D).card = 0 then
      d3CleanCoreAlign_of_catalog_coreSig (Or.inl ⟨md19_f0_coreSig_ok, rfl⟩)
        D hT ha0 hm30 hd3 hc1 hc2 (Or.inl hClean) hK11 hF0 hDeg
    else
      d3CleanCoreAlign_of_catalog_coreSig (Or.inr ⟨md19_f1_coreSig_ok, rfl⟩)
        D hT ha0 hm30 hd3 hc1 hc2 (Or.inl hClean) hK11 (by omega) hDeg
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩ := hRes
  exact ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩

/-- **Unconditional `md[78]` `f = 0` `D3ExcisedGeomAlign` & `Skel301ExcisedMatch`**. -/
theorem d3ExcisedGeomAlign_md78_f0_of_cover (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF0 : (dddFaces D).card = 0) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hK' : shellCount D' = 10 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hK10 else by dsimp only [D']; rw [ite_eq_right h]; exact hK10
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size) (skShift : Nat),
        si ∈ [15, 25] ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : 10 = sk.K) (hWF : checkSkel301D3WF sk cert.modeId = true)
          (kEar : Fin D'.B) (hEar : isRawOOOEars D' kEar) (word : List Nat) (tCut rCut cutPos : Nat),
          Nonempty (D3ExcisedGeomAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF kEar hEar word tCut rCut cutPos) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 he1
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 8 :=
    fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩ :=
    d3CleanCoreAlign_of_catalog_coreSig (Or.inl ⟨md78_f0_coreSig_ok, rfl⟩)
      D hT ha0 hm30 hd3 hc1 hc2 (Or.inr ⟨he1, hq0⟩) hK10 hF0 hDeg
  have he1' : singleEarCount (if mir then reflectCover D else D) = 1 := by
    cases mir; exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1
  have hq0' : quadCapCount (if mir then reflectCover D else D) = 0 := by
    cases mir; exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0
  obtain ⟨kEar, hEar, word, tCut, rCut, cutPos, hEx⟩ := d3ExcisedGeomAlign_of_core _ _ _ _ _ _ _ hWF he1' hq0' align
  exact ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, kEar, hEar, word, tCut, rCut, cutPos, hEx⟩

/-- **Unconditional `md[78]` `f = 1` `D3ExcisedGeomAlign`**. -/
theorem d3ExcisedGeomAlign_md78_f1_of_cover (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF1 : (dddFaces D).card = 1) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hK' : shellCount D' = 10 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hK10 else by dsimp only [D']; rw [ite_eq_right h]; exact hK10
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size) (skShift : Nat),
        si ∈ [26, 16] ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : 10 = sk.K) (hWF : checkSkel301D3WF sk cert.modeId = true)
          (kEar : Fin D'.B) (hEar : isRawOOOEars D' kEar) (word : List Nat) (tCut rCut cutPos : Nat),
          Nonempty (D3ExcisedGeomAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF kEar hEar word tCut rCut cutPos) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 he1
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 8 :=
    fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩ :=
    d3CleanCoreAlign_of_catalog_coreSig (Or.inr ⟨md78_f1_coreSig_ok, rfl⟩)
      D hT ha0 hm30 hd3 hc1 hc2 (Or.inr ⟨he1, hq0⟩) hK10 hF1 hDeg
  have he1' : singleEarCount (if mir then reflectCover D else D) = 1 := by
    cases mir; exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1
  have hq0' : quadCapCount (if mir then reflectCover D else D) = 0 := by
    cases mir; exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0
  obtain ⟨kEar, hEar, word, tCut, rCut, cutPos, hEx⟩ := d3ExcisedGeomAlign_of_core _ _ _ _ _ _ _ hWF he1' hq0' align
  exact ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, kEar, hEar, word, tCut, rCut, cutPos, hEx⟩

/-- **Unconditional `md[136]` `f = 1` `D3ExcisedGeomAlign`**. -/
theorem d3ExcisedGeomAlign_md136_of_cover (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hK9 : shellCount D = 9) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF1 : (dddFaces D).card = 1) :
    ∃ (mir : Bool),
      let D' := if mir then reflectCover D else D
      let hT' : ResidualTarget D' := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact reflectCover_residualTarget D hT else by dsimp only [D']; rw [ite_eq_right h]; exact hT
      let ha0' : attachedLeafCount D' = 0 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_attachedLeafCount D hT.1).trans ha0 else by dsimp only [D']; rw [ite_eq_right h]; exact ha0
      let hK' : shellCount D' = 9 := if h : mir then by dsimp only [D']; rw [ite_eq_left h]; exact (reflectCover_shellCount D).trans hK9 else by dsimp only [D']; rw [ite_eq_right h]; exact hK9
      ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size)
        (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
        (cert : K301FullCert) (_ : decodeK301FullCert data = some cert)
        (skIdx : Nat) (hSkLt : skIdx < cert.skels.size) (skShift : Nat),
        si ∈ [27] ∧
        let sk := cert.skels[skIdx]'hSkLt
        ∃ (hKK : 9 = sk.K) (hWF : checkSkel301D3WF sk cert.modeId = true)
          (kEar : Fin D'.B) (hEar : isRawOOOEars D' kEar) (word : List Nat) (tCut rCut cutPos : Nat),
          Nonempty (D3ExcisedGeomAlign D' hT' ha0' sk cert.modeId (hK'.trans hKK) skShift hWF kEar hEar word tCut rCut cutPos) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.2 hB18 hq0 he1
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 8 :=
    fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩ :=
    d3CleanCoreAlign_of_catalog_coreSig (Or.inr ⟨md136_f1_coreSig_ok, rfl⟩)
      D hT ha0 hm30 hd3 hc1 hc2 (Or.inr ⟨he1, hq0⟩) hK9 hF1 hDeg
  have he1' : singleEarCount (if mir then reflectCover D else D) = 1 := by
    cases mir; exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1
  have hq0' : quadCapCount (if mir then reflectCover D else D) = 0 := by
    cases mir; exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0
  obtain ⟨kEar, hEar, word, tCut, rCut, cutPos, hEx⟩ := d3ExcisedGeomAlign_of_core _ _ _ _ _ _ _ hWF he1' hq0' align
  exact ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, kEar, hEar, word, tCut, rCut, cutPos, hEx⟩

end

end DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
