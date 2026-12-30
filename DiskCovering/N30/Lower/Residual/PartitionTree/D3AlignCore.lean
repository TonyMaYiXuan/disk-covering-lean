module

public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
meta import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction

/-!
Real-cover `d = 3` alignment producers closing `D3{CleanCore,CapGeom,ExcisedGeom}Align`:

1. **`reflectCover` for `d = 3` (`mirror = true` → `mirror = false`)**:
   Preserves `ResidualTarget`, `deepCount`, `shellCount`, `attachedLeafCount`,
   `singleEarCount`, `quadCapCount`, `singlePocketCount`, `doublePocketCount`,
   `zeroFanCount`, `B`, `(dddFaces D).card`, `siteDegree`, `fanDegree`,
   `interiorNeighborCount`, and `oooBoundaryEdges = ∅`; reverses `shellRing`
   orientation (`reflectCover_shellRing_rev`, `reflectCover_canonicalDihedralRing_mirror`,
   `reflectCover_canonicalDihedralWord_mirror`, `reflectCover_canonicalDihedralHShell_mirror`,
   `reflectCover_dihedralEq_mirror_to_false`).
2. **Unified `d = 3` core extraction (`c2 = 0`, any `c1`, `f ∈ {0, 1}`, `e1 ∈ {0, 1}`)
   & `D3CleanCoreAlign` producer**:
   - `extractD3CoreWitness` extracts the `deepRingEdges` cycle, `DeepRingStarData`,
     pigeonhole-unique pure-shell ear faces, `i2f`, `dssDeep`, `sdd`, and `fDDD`.
   - `d3CleanCoreAlign_of_match` builds `D3CleanCoreAlign` from exact incidence match.
   - `native_decide` exact-signature catalog checks (`miss = 0`, distinguishing
     entries sharing `canonHShell`) yield unconditional `md[19] zOnly`, `md[78] f=0,1`,
     and `md[136]` `D3CleanCoreAlign` (reflecting `D` when `mirror = true`).
3. **`D3CapGeomAlign` producer (`c2 = 1, c1 = 0, e1 = 0, q0 = 0`)**:
   Extracts the unique double-pocket edge `{sA, sB}`, proves consecutiveness on
   `shellRing P`, classifies `diag ∈ {0, 1}` matching `hCap_dir`, and constructs
   `D3CapGeomAlign` (`sk.ears = #[]`).
   (Honest upstream note: the `16` `c2 = 1, c1 = 1` bundles with `sk.ears.size = 1`
   are excluded by `D3CapGeomAlign.hEarsEmpty` in `PartitionTree.CoverIsoCore`.)
4. **`D3ExcisedGeomAlign` producer (`e1 = 1, q0 = 0, c2 = 0`)**:
   Unconditionally upgrades any `D3CleanCoreAlign` via `singleEar_oooBoundaryEdges_eq_of_cover`,
   `extractSingleEarCutData`, and `TwoDeep.AutomatonSpec.singleEar_outer_fan_structure`,
   yielding unconditional `md[78] f = 0, 1` and `md[136]` `D3ExcisedGeomAlign` and
   `Skel301ExcisedMatch` (on `D` or `reflectCover D`).
-/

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

/-! ### Private Tiny Graph / Modular Helpers -/

theorem dirE_of_mem_cyc {D : C30} {f : D.Face} {a b c : Fin D.m}
    (h1 : (a, b) ∈ dirE f) (h2 : (b, c) ∈ dirE f) :
    dirE f = {(a, b), (b, c), (c, a)} := by
  have ht := positiveTriangle_valid D.normalizedCover f
  set T := positiveTriangle f
  have hmem : (a = T.a ∧ b = T.b ∧ c = T.c) ∨
      (a = T.b ∧ b = T.c ∧ c = T.a) ∨ (a = T.c ∧ b = T.a ∧ c = T.b) := by
    simp only [dirE, directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact (ht.1.1 h.symm).elim
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact (ht.2.1.1 h).elim
    · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (ht.2.2.1 h).elim
      · exact (ht.2.1.1 h.symm).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rcases h2 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact (ht.1.1 h).elim
      · exact (ht.2.2.1 h.symm).elim
  change directedEdges T = _
  rw [show directedEdges T = {(T.a, T.b), (T.b, T.c), (T.c, T.a)} from rfl]
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (ext x; simp only [Finset.mem_insert, Finset.mem_singleton])
  all_goals tauto

theorem dirE_of_val_and_edge {D : C30} {f : D.Face} {a b c : Fin D.m}
    (hV : f.val = {a, b, c}) (hAB : (a, b) ∈ dirE f) :
    dirE f = {(a, b), (b, c), (c, a)} := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hPv := positiveTriangle_vertices f
  set T := positiveTriangle f
  have hbc : b ≠ c := fun h => by
    have hc := f.card; rw [hV, h] at hc
    have : ({a, c, c} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le a {c}
    omega
  have hca : c ≠ a := fun h => by
    have hc := f.card; rw [hV, h] at hc
    have : ({a, b, a} : Finset _).card ≤ 2 := by
      have : ({a, b, a} : Finset _) = {a, b} := by ext x; simp; tauto
      rw [this]; exact Finset.card_le_two
    omega
  have hc_in : c ∈ ({T.a, T.b, T.c} : Finset _) := by
    have : c ∈ f.val := by rw [hV]; simp
    rwa [← hPv] at this
  simp only [dirE, directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hAB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
  have hmem : (a = T.a ∧ b = T.b ∧ c = T.c) ∨
      (a = T.b ∧ b = T.c ∧ c = T.a) ∨ (a = T.c ∧ b = T.a ∧ c = T.b) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc_in with h | h | h
    · exact (hca h).elim
    · exact (hbc h.symm).elim
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
    · exact (hca h).elim
    · exact (hbc h.symm).elim
    · exact (hbc h.symm).elim
    · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
    · exact (hca h).elim
  change directedEdges T = _
  rw [show directedEdges T = {(T.a, T.b), (T.b, T.c), (T.c, T.a)} from rfl]
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (ext x; simp only [Finset.mem_insert, Finset.mem_singleton])
  all_goals tauto

theorem dirE_either_of_val {D : C30} {f : D.Face} {a b c : Fin D.m}
    (hV : f.val = {a, b, c}) :
    (a, b) ∈ dirE f ∨ (b, a) ∈ dirE f := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hPv := positiveTriangle_vertices f
  set T := positiveTriangle f
  have hm (x : Fin D.m) (hx : x ∈ ({T.a, T.b, T.c} : Finset _)) : x = a ∨ x = b ∨ x = c := by
    have : x ∈ f.val := by rw [← hPv]; exact hx
    rw [hV] at this; simpa using this
  have h1 := hm T.a (by simp); have h2 := hm T.b (by simp); have h3 := hm T.c (by simp)
  simp only [dirE, directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals first
    | exact (ht.1.1 (h1.trans h2.symm)).elim
    | exact (ht.2.1.1 (h2.trans h3.symm)).elim
    | exact (ht.2.2.1 (h3.trans h1.symm)).elim
    | exact Or.inl (Or.inl ⟨h1.symm, h2.symm⟩)
    | exact Or.inl (Or.inr (Or.inl ⟨h2.symm, h3.symm⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨h3.symm, h1.symm⟩))
    | exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h2.symm, h3.symm⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨h3.symm, h1.symm⟩))

theorem dirE_either_of_mem {D : C30} {f : D.Face} {a b : Fin D.m}
    (hne : a ≠ b) (ha : a ∈ f.val) (hb : b ∈ f.val) :
    (a, b) ∈ dirE f ∨ (b, a) ∈ dirE f := by
  have hd : (f.val \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
        f.card, Finset.card_pair hne]
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hd
  have hcM := Finset.mem_sdiff.mp (show c ∈ f.val \ {a, b} by rw [hcEq]; simp)
  have hV : f.val = {a, b, c} := (Finset.eq_of_subset_of_card_le
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hcM.1)
    (by
      have hcne : c ≠ a ∧ c ≠ b := by simpa [not_or] using hcM.2
      rw [f.card, Finset.card_insert_of_notMem (by simp [hne, hcne.1.symm]),
          Finset.card_insert_of_notMem (by simp [hcne.2.symm]), Finset.card_singleton])).symm
  exact dirE_either_of_val hV

theorem dirE_owners {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {f : D.Face} {a b : Fin D.m}
    (h : (a, b) ∈ directedEdges (positiveTriangle f)) : a ∈ f.val ∧ b ∈ f.val ∧ a ≠ b :=
  let ⟨_, _, ha, hb, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover f h; ⟨ha, hb, hne⟩

theorem reflectCover_dirE_symm {D : C30} {f' : (reflectCover D).Face} {u v : Fin D.m}
    (h : (u, v) ∈ directedEdges (positiveTriangle f')) :
    (v, u) ∈ dirE ((reflectFaceEquiv D).symm f') := by
  let f := (reflectFaceEquiv D).symm f'
  have hEq : reflectFaceEquiv D f = f' := (reflectFaceEquiv D).apply_symm_apply f'
  have hVal : f.val = f'.val := by simpa [reflectFaceEquiv_val] using congrArg Subtype.val hEq
  have hown := dirE_owners h
  have huF : u ∈ f.val := by rw [hVal]; exact hown.1
  have hvF : v ∈ f.val := by rw [hVal]; exact hown.2.1
  rcases dirE_either_of_mem hown.2.2 huF hvF with hfor | hrev
  · exfalso
    have hsw := reflectCover_directedEdge_swap D f hfor; rw [hEq] at hsw
    exact (positive_no_reverse (reflectCover D).normalizedCover f' h hsw).elim
  · exact hrev

theorem cRing_eq_canon (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) {K : Nat} (hK : shellCount D = K) (hKK : K = sk.K)
    (skShift idx : Nat) :
    cRing D hT ha0 (hK.trans hKK) (dpShift sk.K (earFu0 sk modeId) skShift false)
      ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ (hK.trans hKK ▸ shellCount_pos_of_residual D hT)⟩ =
    canonicalDihedralRing D hT ha0 (hK.trans hKK) skShift false
      ⟨idx % sk.K, Nat.mod_lt _ (hK.trans hKK ▸ shellCount_pos_of_residual D hT)⟩ := by
  have hKPos : 0 < sk.K := hK.trans hKK ▸ shellCount_pos_of_residual D hT
  have h := canonicalDihedralRing_dpShift D hT ha0 (hK.trans hKK) (earFu0 sk modeId) skShift false
    ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
  refine h.trans ?_
  congr 1; apply Fin.ext; dsimp only
  have hm := Nat.mod_lt (earFu0 sk modeId) hKPos
  have h1 := Nat.div_add_mod (earFu0 sk modeId) sk.K
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hm := Nat.mod_lt (earFu0 sk modeId) hKPos
  have hEq : earFu0 sk modeId + (idx + sk.K - earFu0 sk modeId % sk.K) = (earFu0 sk modeId / sk.K + 1) * sk.K + idx := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (earFu0 sk modeId / sk.K) sk.K]; omega
  rw [hEq, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem cRing_eq_shellRing_shift (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (s0 i : Nat) (hi : i < K) :
    canonicalDihedralRing D hT ha0 hK s0 false ⟨i, hi⟩ =
      shellRing (cPatch D hT ha0)
        ((⟨(s0 + i) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ : Fin K).cast hK.symm) := by
  unfold canonicalDihedralRing dihedralShellRing
  simp [dihedralShellIdx]

theorem cRing_shift_add (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh a b : Nat) (hb : b < K) :
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    canonicalDihedralRing D hT ha0 hK ((sh + K - a % K) % K) false ⟨(a + b) % K, Nat.mod_lt _ hKPos⟩ =
    canonicalDihedralRing D hT ha0 hK sh false ⟨b, hb⟩ := by
  intro hKPos
  rw [cRing_eq_shellRing_shift D hT ha0 hK _ _ (Nat.mod_lt _ hKPos),
      cRing_eq_shellRing_shift D hT ha0 hK _ _ hb]
  congr 1; apply Fin.ext; dsimp only [Fin.val_cast]
  have haM : a % K < K := Nat.mod_lt _ hKPos
  have h1 := Nat.div_add_mod a K; rw [Nat.mul_comm] at h1
  rw [Nat.add_mod_mod, Nat.mod_add_mod,
      show sh + K - a % K + (a + b) = (sh + b) + (a / K + 1) * K by rw [Nat.add_mul, Nat.one_mul]; omega,
      Nat.add_mul_mod_self_right]

theorem centralFaces_card_part {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
  have hSubD {S : Finset D.Face} (hpos : ∀ f ∈ S, 1 ≤ (f.val ∩ DeepSites D).card) : S ⊆ centralFaces D :=
    fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hpos f hf)
      by_cases hzv : z = v
      · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
      · rcases site_trichotomy D v with hb | hsh | hd
        · exact (((mem_DeepSites_iff D z).mp (Finset.mem_inter.mp hz).2).2 v hb
            (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv)).elim
        · exact ShellSites_subset_interior D hsh
        · exact DeepSites_subset_interior D hd⟩
  have hEq : centralFaces D = sssFaces D ∪ dssFaces D ∪ ddsFaces D ∪ dddFaces D := by
    ext f; constructor
    · intro hf
      have hle : (f.val ∩ DeepSites D).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
      simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces, Finset.mem_filter]
      have : (f.val ∩ DeepSites D).card = 0 ∨ (f.val ∩ DeepSites D).card = 1 ∨
          (f.val ∩ DeepSites D).card = 2 ∨ (f.val ∩ DeepSites D).card = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hf, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Finset.mem_univ _, h⟩))
      · exact Or.inl (Or.inr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr ⟨Finset.mem_univ _, h⟩
    · intro hf; rcases Finset.mem_union.mp hf with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]) h2
        · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; omega) h3
      · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; omega) h4
  have hD (a b : ℕ) (hab : a ≠ b) (A B : Finset D.Face)
      (hA : ∀ f ∈ A, (f.val ∩ DeepSites D).card = a)
      (hB : ∀ f ∈ B, (f.val ∩ DeepSites D).card = b) : Disjoint A B :=
    Finset.disjoint_left.mpr fun f h1 h2 => hab ((hA f h1).symm.trans (hB f h2))
  have c0 : ∀ f ∈ sssFaces D, (f.val ∩ DeepSites D).card = 0 := fun _ h => (Finset.mem_filter.mp h).2
  have c1 : ∀ f ∈ dssFaces D, (f.val ∩ DeepSites D).card = 1 := fun _ h => (Finset.mem_filter.mp h).2
  have c2 : ∀ f ∈ ddsFaces D, (f.val ∩ DeepSites D).card = 2 := fun _ h => (Finset.mem_filter.mp h).2
  have c3 : ∀ f ∈ dddFaces D, (f.val ∩ DeepSites D).card = 3 := fun _ h => (Finset.mem_filter.mp h).2
  rw [hEq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hD 0 3 (by decide) _ _ c0 c3, hD 1 3 (by decide) _ _ c1 c3⟩,
         hD 2 3 (by decide) _ _ c2 c3⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hD 0 2 (by decide) _ _ c0 c2, hD 1 2 (by decide) _ _ c1 c2⟩),
      Finset.card_union_of_disjoint (hD 0 1 (by decide) _ _ c0 c1)]

theorem not_adj_bnd_deep' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {z o : Fin D.m} (hz : z ∈ DeepSites D) (ho : o ∈ BoundarySites D)
    (hadj : VoronoiAdjacent D.center z o) : False :=
  ((mem_DeepSites_iff D z).mp hz).2 o ho hadj

theorem not_three_faces_pair {D : C30} {u v : Fin D.m} (huv : u ≠ v)
    {f1 f2 f3 : D.Face} (h12 : f1 ≠ f2) (h13 : f1 ≠ f3) (h23 : f2 ≠ f3)
    (hu1 : u ∈ f1.val) (hv1 : v ∈ f1.val) (hu2 : u ∈ f2.val) (hv2 : v ∈ f2.val)
    (hu3 : u ∈ f3.val) (hv3 : v ∈ f3.val) : False := by
  have hle := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two
    D.normalizedCover (Finset.univ : Finset (Fin D.m)) huv
  let PF := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center Finset.univ u v
  have hSub : ({f1, f2, f3} : Finset D.Face) ⊆ PF := fun f hf => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩, ‹_›, ‹_›⟩
  have h3 := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at h3
  have hle' : PF.card ≤ 2 := hle
  omega

theorem ddsStep_pair_ne' {D : C30} {s : Fin D.m} (st : DeepRingStarData D s)
    {r1 r2 : Nat} (h1 : r1 < st.ddsF.length) (h2 : r2 < st.ddsF.length) (hne : r1 ≠ r2)
    (hEq : ({st.ddsV[r1]'(by rw [st.hLen]; omega), st.ddsV[r1 + 1]'(by rw [st.hLen]; omega)} : Finset _) =
           {st.ddsV[r2]'(by rw [st.hLen]; omega), st.ddsV[r2 + 1]'(by rw [st.hLen]; omega)}) : False := by
  have hFne : st.ddsF[r1]'h1 ≠ st.ddsF[r2]'h2 := fun h => hne ((List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h)
  have hV1 := st.ddsF_verts r1 h1; have hV2 := st.ddsF_verts r2 h2
  have huIn2 : st.ddsV[r1]'(by rw [st.hLen]; omega) ∈ (st.ddsF[r2]'h2).val := by
    have hm : st.ddsV[r1]'(by rw [st.hLen]; omega) ∈ ({st.ddsV[r2]'(by rw [st.hLen]; omega), st.ddsV[r2 + 1]'(by rw [st.hLen]; omega)} : Finset _) :=
      hEq ▸ Finset.mem_insert_self _ _
    rw [hV2]; exact Finset.mem_insert_of_mem hm
  have hvIn2 : st.ddsV[r1 + 1]'(by rw [st.hLen]; omega) ∈ (st.ddsF[r2]'h2).val := by
    have hm : st.ddsV[r1 + 1]'(by rw [st.hLen]; omega) ∈ ({st.ddsV[r2]'(by rw [st.hLen]; omega), st.ddsV[r2 + 1]'(by rw [st.hLen]; omega)} : Finset _) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hV2]; exact Finset.mem_insert_of_mem hm
  have hEqSet : (st.ddsF[r1]'h1).val = (st.ddsF[r2]'h2).val :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      rw [hV1] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hV2]; simp
      · exact huIn2
      · exact hvIn2) (by rw [(st.ddsF[r1]'h1).card, (st.ddsF[r2]'h2).card])
  exact hFne (Subtype.ext hEqSet)

lemma d3_f0_range_cards {K' p1 p2 p3 : Nat}
    (h12 : p1 < p2) (h23 : p2 ≤ p3) (h30 : 0 < p3) (h3Lt : p3 < K') :
    ((Finset.range K').filter (fun t => t = 0 ∨ p3 ≤ t)).card = (K' - 1 - p3) + 2 ∧
    ((Finset.range K').filter (fun t => p1 ≤ t ∧ t ≤ p2)).card = (p2 - p1 - 1) + 2 ∧
    ((Finset.range K').filter (fun t => t ≤ p1 ∨ (p2 ≤ t ∧ t ≤ p3))).card = p1 + (p3 - p2) + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (Finset.range K').filter (fun t => t = 0 ∨ p3 ≤ t) = insert 0 (Finset.Ico p3 K') by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_Ico]; omega), Nat.card_Ico]; omega
  · rw [show (Finset.range K').filter (fun t => p1 ≤ t ∧ t ≤ p2) = Finset.Ico p1 (p2 + 1) by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]; omega
  · rw [show (Finset.range K').filter (fun t => t ≤ p1 ∨ (p2 ≤ t ∧ t ≤ p3)) = Finset.Ico 0 (p1 + 1) ∪ Finset.Ico p2 (p3 + 1) by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega),
      Nat.card_Ico, Nat.card_Ico]; omega

lemma d3_f1_range_cards {K' d1 d2 : Nat} (h1 : 1 ≤ d1) (h12 : d1 < d2) (h2K : d2 < K') :
    ((Finset.range K').filter (· ≤ d1)).card = d1 + 1 ∧
    ((Finset.range K').filter (fun t => d1 ≤ t ∧ t ≤ d2)).card = (d2 - d1) + 1 ∧
    ((Finset.range K').filter (fun t => t = 0 ∨ d2 ≤ t)).card = (K' - d2) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (Finset.range K').filter (· ≤ d1) = Finset.Ico 0 (d1 + 1) by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]; omega
  · rw [show (Finset.range K').filter (fun t => d1 ≤ t ∧ t ≤ d2) = Finset.Ico d1 (d2 + 1) by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]; omega
  · rw [show (Finset.range K').filter (fun t => t = 0 ∨ d2 ≤ t) = insert 0 (Finset.Ico d2 K') by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_Ico]; omega), Nat.card_Ico]

lemma d3_four_edge_order {α β : Type} [DecidableEq β]
    (q0 q1 q2 q3 : α) (fst snd : α → β) (z0 z1 z2 : β)
    (hz01 : z0 ≠ z1) (hz12 : z1 ≠ z2) (hz02 : z0 ≠ z2)
    (hc01 : snd q0 = fst q1) (hc12 : snd q1 = fst q2)
    (hc23 : snd q2 = fst q3) (_hc30 : snd q3 = fst q0)
    (s0 : (fst q0 = z0 ∧ snd q0 = z1) ∨ (fst q0 = z1 ∧ snd q0 = z0) ∨ (fst q0 = z1 ∧ snd q0 = z2) ∨ (fst q0 = z2 ∧ snd q0 = z1))
    (s1 : (fst q1 = z0 ∧ snd q1 = z1) ∨ (fst q1 = z1 ∧ snd q1 = z0) ∨ (fst q1 = z1 ∧ snd q1 = z2) ∨ (fst q1 = z2 ∧ snd q1 = z1))
    (s2 : (fst q2 = z0 ∧ snd q2 = z1) ∨ (fst q2 = z1 ∧ snd q2 = z0) ∨ (fst q2 = z1 ∧ snd q2 = z2) ∨ (fst q2 = z2 ∧ snd q2 = z1))
    (s3 : (fst q3 = z0 ∧ snd q3 = z1) ∨ (fst q3 = z1 ∧ snd q3 = z0) ∨ (fst q3 = z1 ∧ snd q3 = z2) ∨ (fst q3 = z2 ∧ snd q3 = z1))
    (hNot3 : ∀ (u v : β), u ≠ v → ∀ (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4),
      a ≠ b → a ≠ c → b ≠ c →
      ({fst ([q0, q1, q2, q3][a]'(by simp; exact ha)), snd ([q0, q1, q2, q3][a]'(by simp; exact ha))} : Finset β) = {u, v} →
      ({fst ([q0, q1, q2, q3][b]'(by simp; exact hb)), snd ([q0, q1, q2, q3][b]'(by simp; exact hb))} : Finset β) = {u, v} →
      ({fst ([q0, q1, q2, q3][c]'(by simp; exact hc)), snd ([q0, q1, q2, q3][c]'(by simp; exact hc))} : Finset β) = {u, v} → False) :
    ∃ r0 r1 r2 r3 : α,
      (∃ sh : Nat, sh < 4 ∧ ∀ m < 4, [r0, r1, r2, r3][m]? = [q0, q1, q2, q3][(sh + m) % 4]?) ∧
      fst r0 = z0 ∧ snd r0 = z1 ∧ fst r1 = z1 ∧ snd r1 = z2 ∧
      fst r2 = z2 ∧ snd r2 = z1 ∧ fst r3 = z1 ∧ snd r3 = z0 := by
  have hBad (u v : β) (huv : u ≠ v) (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4)
      (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
      (ea : ({fst ([q0, q1, q2, q3][a]'(by simp; exact ha)), snd ([q0, q1, q2, q3][a]'(by simp; exact ha))} : Finset β) = {u, v})
      (eb : ({fst ([q0, q1, q2, q3][b]'(by simp; exact hb)), snd ([q0, q1, q2, q3][b]'(by simp; exact hb))} : Finset β) = {u, v})
      (ec : ({fst ([q0, q1, q2, q3][c]'(by simp; exact hc)), snd ([q0, q1, q2, q3][c]'(by simp; exact hc))} : Finset β) = {u, v}) : False :=
    hNot3 u v huv a b c ha hb hc h1 h2 h3 ea eb ec
  rcases s0 with ⟨u0, v0⟩ | ⟨u0, v0⟩ | ⟨u0, v0⟩ | ⟨u0, v0⟩
  · rcases s1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩
    · exact (hz01 (u1.symm.trans (hc01.symm.trans v0))).elim
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · exact (hBad z0 z1 hz01 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u0, v0]) (by simp [u1, v1, Finset.pair_comm]) (by simp [u2, v2])).elim
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
      · exact (hz02 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · exact (hz02 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1))).elim
      · rcases s3 with ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩
        · exact (hz01 (u3.symm.trans (hc23.symm.trans v2))).elim
        · exact ⟨q0, q1, q2, q3, ⟨0, by decide, fun m hm => by interval_cases m <;> rfl⟩, u0, v0, u1, v1, u2, v2, u3, v3⟩
        · exact (hBad z1 z2 hz12 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u1, v1]) (by simp [u2, v2, Finset.pair_comm]) (by simp [u3, v3])).elim
        · exact (hz12 (u3.symm.trans (hc23.symm.trans v2)).symm).elim
    · exact (hz12 (u1.symm.trans (hc01.symm.trans v0)).symm).elim
  · rcases s1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hBad z0 z1 hz01 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u0, v0, Finset.pair_comm]) (by simp [u1, v1]) (by simp [u2, v2, Finset.pair_comm])).elim
      · rcases s3 with ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩
        · exact (hz02 (u3.symm.trans (hc23.symm.trans v2))).elim
        · exact (hz12 (u3.symm.trans (hc23.symm.trans v2))).elim
        · exact (hz12 (u3.symm.trans (hc23.symm.trans v2))).elim
        · exact ⟨q1, q2, q3, q0, ⟨1, by decide, fun m hm => by interval_cases m <;> rfl⟩, u1, v1, u2, v2, u3, v3, u0, v0⟩
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
    · exact (hz01 (u1.symm.trans (hc01.symm.trans v0)).symm).elim
    · exact (hz01 (u1.symm.trans (hc01.symm.trans v0)).symm).elim
    · exact (hz02 (u1.symm.trans (hc01.symm.trans v0)).symm).elim
  · rcases s1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩
    · exact (hz02 (u1.symm.trans (hc01.symm.trans v0))).elim
    · exact (hz12 (u1.symm.trans (hc01.symm.trans v0))).elim
    · exact (hz12 (u1.symm.trans (hc01.symm.trans v0))).elim
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1))).elim
      · rcases s3 with ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩
        · exact ⟨q3, q0, q1, q2, ⟨3, by decide, fun m hm => by interval_cases m <;> rfl⟩, u3, v3, u0, v0, u1, v1, u2, v2⟩
        · exact (hz01 (u3.symm.trans (hc23.symm.trans v2)).symm).elim
        · exact (hz01 (u3.symm.trans (hc23.symm.trans v2)).symm).elim
        · exact (hz02 (u3.symm.trans (hc23.symm.trans v2)).symm).elim
      · exact (hBad z1 z2 hz12 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u0, v0]) (by simp [u1, v1, Finset.pair_comm]) (by simp [u2, v2])).elim
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
  · rcases s1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩ | ⟨u1, v1⟩
    · exact (hz01 (u1.symm.trans (hc01.symm.trans v0))).elim
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · rcases s3 with ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩ | ⟨u3, v3⟩
        · exact (hz01 (u3.symm.trans (hc23.symm.trans v2))).elim
        · exact (hBad z0 z1 hz01 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u1, v1, Finset.pair_comm]) (by simp [u2, v2]) (by simp [u3, v3, Finset.pair_comm])).elim
        · exact ⟨q2, q3, q0, q1, ⟨2, by decide, fun m hm => by interval_cases m <;> rfl⟩, u2, v2, u3, v3, u0, v0, u1, v1⟩
        · exact (hz12 (u3.symm.trans (hc23.symm.trans v2)).symm).elim
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
      · exact (hz01 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
      · exact (hz02 (u2.symm.trans (hc12.symm.trans v1)).symm).elim
    · rcases s2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩ | ⟨u2, v2⟩
      · exact (hz02 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hz12 (u2.symm.trans (hc12.symm.trans v1))).elim
      · exact (hBad z1 z2 hz12 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [u0, v0, Finset.pair_comm]) (by simp [u1, v1]) (by simp [u2, v2, Finset.pair_comm])).elim
    · exact (hz12 (u1.symm.trans (hc01.symm.trans v0)).symm).elim

theorem d3_f1_step_len_le_one (D : C30) (hd3 : deepCount D = 3)
    {s : Fin D.m} (hs : s ∈ ShellSites D) (st : DeepRingStarData D s)
    {fDDD : D.Face} (hfDDD : fDDD ∈ dddFaces D) : st.ddsF.length ≤ 1 := by
  by_contra hGe2
  have h0 : 0 < st.ddsF.length := by omega
  have h1 : 1 < st.ddsF.length := by omega
  let a := st.ddsV[0]'(by rw [st.hLen]; omega)
  let b := st.ddsV[1]'(by rw [st.hLen]; omega)
  let c := st.ddsV[2]'(by rw [st.hLen]; omega)
  let f0 := st.ddsF[0]'h0; let f1 := st.ddsF[1]'h1
  have haD := st.ddsV_mem a (List.getElem_mem _); have hbD := st.ddsV_mem b (List.getElem_mem _); have hcD := st.ddsV_mem c (List.getElem_mem _)
  have hf0V : f0.val = {s, a, b} := st.ddsF_verts 0 h0
  have hf1V : f1.val = {s, b, c} := st.ddsF_verts 1 h1
  have hab : a ≠ b := fun e => by
    have hc := f0.card; rw [hf0V, e] at hc
    have hEq : ({s, b, b} : Finset _) = {s, b} := by ext x; simp
    have hle : ({s, b, b} : Finset _).card ≤ 2 := hEq ▸ Finset.card_le_two
    omega
  have hbc : b ≠ c := fun e => by
    have hc := f1.card; rw [hf1V, e] at hc
    have hEq : ({s, c, c} : Finset _) = {s, c} := by ext x; simp
    have hle : ({s, c, c} : Finset _).card ≤ 2 := hEq ▸ Finset.card_le_two
    omega
  have hac : a ≠ c := fun e => ddsStep_pair_ne' st h0 h1 (by decide) (by show ({a, b} : Finset _) = {b, c}; rw [e, Finset.pair_comm])
  have hDeepEq : DeepSites D = {a, b, c} := (Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [DeepSites_card, hd3, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton])).symm
  have hfDDDV : fDDD.val = {a, b, c} := (Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [DeepSites_card, hd3, fDDD.card])).trans hDeepEq
  have hsND : s ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hs
  have h01 : f0 ≠ f1 := fun h => by have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega
  have h0D : f0 ≠ fDDD := fun h => hsND (((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [← h, hf0V]; simp))
  have h1D : f1 ≠ fDDD := fun h => hsND (((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [← h, hf1V]; simp))
  have hbI := DeepSites_subset_interior D hbD
  have hbNb := (mem_interiorSites_iff D b).mp hbI
  have hk4 : 4 ≤ siteDegree D b := interior_degree_ge_four D hbI
  obtain ⟨u, F, hStep⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k := siteDegree D b) D.normalizedCover hbNb rfl
  let k := siteDegree D b
  have hPair x (hbx : b ≠ x) (g1 g2 : D.Face) (hne : g1 ≠ g2) (h1x : b ∈ g1.val ∧ x ∈ g1.val) (h2x : b ∈ g2.val ∧ x ∈ g2.val)
      (g : D.Face) (hbg : b ∈ g.val) (hxg : x ∈ g.val) : g = g1 ∨ g = g2 := by
    by_contra hN; push Not at hN; exact not_three_faces_pair hbx hne (Ne.symm hN.1) (Ne.symm hN.2) h1x.1 h1x.2 h2x.1 h2x.2 hbg hxg
  have hPFs := hPair s (fun h => hsND (h ▸ hbD)) f0 f1 h01 ⟨by rw [hf0V]; simp, by rw [hf0V]; simp⟩ ⟨by rw [hf1V]; simp, by rw [hf1V]; simp⟩
  have hPFa := hPair a hab.symm f0 fDDD h0D ⟨by rw [hf0V]; simp, by rw [hf0V]; simp⟩ ⟨by rw [hfDDDV]; simp, by rw [hfDDDV]; simp⟩
  have hPFc := hPair c hbc f1 fDDD h1D ⟨by rw [hf1V]; simp, by rw [hf1V]; simp⟩ ⟨by rw [hfDDDV]; simp, by rw [hfDDDV]; simp⟩
  have hFadj j : (F j).val.val = {b, (u j).val, (u (finRotate k j)).val} := by
    rw [(hStep j).2, ← (hStep j).1]; exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hbNb (u j)).complete_faces
  have hFne j : (F j).val ≠ (F (finRotate k j)).val := fun h => by
    have hi := congrArg Fin.val (F.injective (Subtype.ext h)); rw [finRotate_val] at hi
    by_cases c1 : j.val + 1 < k <;> [rw [Nat.mod_eq_of_lt c1] at hi; rw [show j.val + 1 = k by omega, Nat.mod_self] at hi] <;> omega
  have hFn j g (hg : (F j).val = g) : ∃ x ∈ g.val, x ≠ b ∧ x ∈ (F (finRotate k j)).val.val :=
    ⟨(u (finRotate k j)).val, by rw [← hg, hFadj j]; simp, (u (finRotate k j)).property.1.symm, by rw [hFadj (finRotate k j)]; simp⟩
  have hFp j g (hg : (F j).val = g) : ∃ x ∈ g.val, x ≠ b ∧ x ∈ (F ((finRotate k).symm j)).val.val :=
    ⟨(u j).val, by rw [← hg, hFadj j]; simp, (u j).property.1.symm, by rw [hFadj ((finRotate k).symm j), (finRotate k).apply_symm_apply]; simp⟩
  let j0 := F.symm ⟨f0, by rw [hf0V]; simp⟩
  have hj0 : (F j0).val = f0 := congrArg Subtype.val (F.apply_symm_apply _)
  have hNb0 t x (hx : x ∈ f0.val) (hxb : x ≠ b) (hxt : x ∈ (F t).val.val) (hne : (F t).val ≠ f0) : (F t).val = f1 ∨ (F t).val = fDDD := by
    rw [hf0V] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact Or.inl ((hPFs _ (F t).property hxt).resolve_left hne)
    · exact Or.inr ((hPFa _ (F t).property hxt).resolve_left hne)
    · exact (hxb rfl).elim
  have hNb1 t x (hx : x ∈ f1.val) (hxb : x ≠ b) (hxt : x ∈ (F t).val.val) (hne : (F t).val ≠ f1) : (F t).val = f0 ∨ (F t).val = fDDD := by
    rw [hf1V] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact Or.inl ((hPFs _ (F t).property hxt).resolve_right hne)
    · exact (hxb rfl).elim
    · exact Or.inr ((hPFc _ (F t).property hxt).resolve_left hne)
  have hNbD t x (hx : x ∈ fDDD.val) (hxb : x ≠ b) (hxt : x ∈ (F t).val.val) (hne : (F t).val ≠ fDDD) : (F t).val = f0 ∨ (F t).val = f1 := by
    rw [hfDDDV] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact Or.inl ((hPFa _ (F t).property hxt).resolve_right hne)
    · exact (hxb rfl).elim
    · exact Or.inr ((hPFc _ (F t).property hxt).resolve_right hne)
  have hNo2 (j : Fin k) (hEq : (F (finRotate k (finRotate k j))).val = (F j).val) : False := by
    have hv := congrArg Fin.val (F.injective (Subtype.ext hEq)); rw [finRotate_val, finRotate_val] at hv
    have := j.isLt; by_cases c1 : j.val + 1 < k <;> [ (rw [Nat.mod_eq_of_lt c1] at hv; by_cases c2 : j.val + 2 < k <;> [rw [Nat.mod_eq_of_lt c2] at hv; rw [show j.val + 1 + 1 = k by omega, Nat.mod_self] at hv]) ; rw [show j.val + 1 = k by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv ] <;> omega
  have hNo3 (j : Fin k) (hEq : (F (finRotate k (finRotate k j))).val = (F ((finRotate k).symm j)).val) : False := by
    have hv := congrArg Fin.val (congrArg (finRotate k) (F.injective (Subtype.ext hEq)))
    rw [(finRotate k).apply_symm_apply, finRotate_val, finRotate_val, finRotate_val] at hv; have := j.isLt
    by_cases c1 : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt c1] at hv; by_cases c2 : j.val + 2 < k
      · rw [Nat.mod_eq_of_lt c2] at hv; by_cases c3 : j.val + 3 < k <;> [rw [Nat.mod_eq_of_lt c3] at hv; rw [show j.val + 2 + 1 = k by omega, Nat.mod_self] at hv] <;> omega
      · rw [show j.val + 1 + 1 = k by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show j.val + 1 = k by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at hv; omega
  have hPN : (F ((finRotate k).symm j0)).val ≠ (F (finRotate k j0)).val := fun h => hNo2 ((finRotate k).symm j0) (by rw [(finRotate k).apply_symm_apply]; exact h.symm)
  obtain ⟨xN, hxN0, hxNb, hxNF⟩ := hFn j0 f0 hj0; obtain ⟨xP, hxP0, hxPb, hxPF⟩ := hFp j0 f0 hj0
  have hN := hNb0 (finRotate k j0) xN hxN0 hxNb hxNF (hj0 ▸ (hFne j0).symm)
  have hP := hNb0 ((finRotate k).symm j0) xP hxP0 hxPb hxPF (hj0 ▸ by have := hFne ((finRotate k).symm j0); rwa [(finRotate k).apply_symm_apply] at this)
  have hGo g1 g2 (hg1 : (F (finRotate k j0)).val = g1) (hg2 : (F ((finRotate k).symm j0)).val = g2)
      (hNbG : ∀ t x, x ∈ g1.val → x ≠ b → x ∈ (F t).val.val → (F t).val ≠ g1 → (F t).val = f0 ∨ (F t).val = g2) : False := by
    obtain ⟨x2, hx2g, hx2b, hx2F⟩ := hFn (finRotate k j0) g1 hg1
    exact (hNbG _ x2 hx2g hx2b hx2F (hg1 ▸ (hFne _).symm)).elim (fun h => hNo2 j0 (h.trans hj0.symm)) (fun h => hNo3 j0 (h.trans hg2.symm))
  rcases hN with hN1 | hND <;> rcases hP with hP1 | hPD
  · exact hPN (hP1.trans hN1.symm)
  · exact hGo f1 fDDD hN1 hPD hNb1
  · exact hGo fDDD f1 hND hP1 hNbD
  · exact hPN (hPD.trans hND.symm)

/-! ### Section 1: `reflectCover` Helpers for `d = 3` (`mirror = true` → `mirror = false`) -/

theorem reflectCover_dddFaces_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    dddFaces (reflectCover D) = (dddFaces D).image (reflectFaceEquiv D) := by
  ext f'
  simp only [dddFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, reflectCover_DeepSites]
  constructor
  · intro hc
    have hv : ((reflectFaceEquiv D).symm f').val = f'.val := by
      simpa only [reflectFaceEquiv_val] using congrArg Subtype.val ((reflectFaceEquiv D).apply_symm_apply f')
    exact ⟨(reflectFaceEquiv D).symm f', by rw [hv]; exact hc, (reflectFaceEquiv D).apply_symm_apply f'⟩
  · rintro ⟨f, hc, rfl⟩; simp only [reflectFaceEquiv_val]; exact hc

theorem reflectCover_dddFaces_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (dddFaces (reflectCover D)).card = (dddFaces D).card := by
  rw [reflectCover_dddFaces_eq, Finset.card_image_of_injective _ (reflectFaceEquiv D).injective]

theorem reflectCover_interiorNeighborCount {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (s : Fin D.m) :
    interiorNeighborCount (reflectCover D) s = interiorNeighborCount D s := by
  unfold interiorNeighborCount
  have hInt : (reflectCover D).interiorSites = D.interiorSites := by
    rw [← shell_union_deep_eq_interior, ← shell_union_deep_eq_interior, reflectCover_ShellSites, reflectCover_DeepSites]
  rw [reflectCover_neighbors, hInt]

theorem reflectCover_oooBoundaryEdges_empty_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) :
    oooBoundaryEdges (reflectCover D) = ∅ ↔ oooBoundaryEdges D = ∅ := by
  constructor <;> intro h <;> rw [Finset.eq_empty_iff_forall_notMem] at h ⊢ <;> intro k hk
  · have := (reflectCover_isOOOBoundaryEdge_iff D hU k).mpr (Finset.mem_filter.mp hk).2
    exact h (reflectEdgeEquiv D k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
  · have := (reflectCover_isOOOBoundaryEdge_iff D hU ((reflectEdgeEquiv D).symm k)).mp
      (by simpa using (Finset.mem_filter.mp hk).2)
    exact h ((reflectEdgeEquiv D).symm k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)

/-- Bundled `d = 3` cover-invariant preservation under `reflectCover`. -/
theorem reflectCover_d3_invariants (D : C30) (hT : ResidualTarget D) :
    ResidualTarget (reflectCover D) ∧
    (reflectCover D).m = D.m ∧
    (reflectCover D).B = D.B ∧
    deepCount (reflectCover D) = deepCount D ∧
    shellCount (reflectCover D) = shellCount D ∧
    attachedLeafCount (reflectCover D) = attachedLeafCount D ∧
    singleEarCount (reflectCover D) = singleEarCount D ∧
    quadCapCount (reflectCover D) = quadCapCount D ∧
    singlePocketCount (reflectCover D) = singlePocketCount D ∧
    doublePocketCount (reflectCover D) = doublePocketCount D ∧
    zeroFanCount (reflectCover D) = zeroFanCount D ∧
    (dddFaces (reflectCover D)).card = (dddFaces D).card ∧
    (∀ s : Fin D.m, siteDegree (reflectCover D) s = siteDegree D s) ∧
    (∀ s : Fin D.m, fanDegree (reflectCover D) s = fanDegree D s) ∧
    (∀ s : Fin D.m, interiorNeighborCount (reflectCover D) s = interiorNeighborCount D s) ∧
    (oooBoundaryEdges (reflectCover D) = ∅ ↔ oooBoundaryEdges D = ∅) :=
  ⟨reflectCover_residualTarget D hT, rfl, reflectCover_B D,
   reflectCover_deepCount D, reflectCover_shellCount D,
   reflectCover_attachedLeafCount D hT.1, reflectCover_singleEarCount D hT.1,
   reflectCover_quadCapCount D hT.1, reflectCover_singlePocketCount D,
   reflectCover_doublePocketCount D, reflectCover_zeroFanCount D hT.1,
   reflectCover_dddFaces_card D, reflectCover_siteDegree D,
   reflectCover_fanDegree D hT.1, reflectCover_interiorNeighborCount D,
   reflectCover_oooBoundaryEdges_empty_iff D hT.1⟩

/-- Under `e1 = 0` (`oooBoundaryEdges D = ∅`) or `e1 = 1 ∧ q0 = 0`, any face
containing two distinct shell sites lies in `centralFaces D ∪ ssoFaces P`. -/
theorem mem_central_or_sso_of_two_shell_d3 (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {f : D.Face} {s w : Fin D.m} (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
    (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) :
    f ∈ centralFaces D ∨ f ∈ ssoFaces (cPatch D hT ha0) := by
  let P := cPatch D hT ha0
  rcases hBnd with hClean | ⟨he1, hq0⟩
  · have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) P hClean
    have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := hPart.2.2.2.symm ▸ Finset.mem_univ f
    rcases Finset.mem_union.mp hfMem with h12 | h3
    · exact Finset.mem_union.mp h12
    · exfalso
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
      have hApex : boundaryEdgeApex D k ∈ ShellSites D :=
        (boundaryEdgeApex_mem_boundary_or_shell D k).resolve_left fun hb => by
          have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
          rw [hClean] at hk; exact Finset.notMem_empty k hk
      rw [boundaryEdgeFace_val D k] at hsf hwf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsf hwf
      have hnb (x : Fin D.m) (hx : x ∈ ShellSites D) (b : Fin D.B) : x ≠ D.boundary.owner b :=
        fun h => Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary b) hx
      have hsA : s = boundaryEdgeApex D k := by
        rcases hsf with h | h | h
        · exact (hnb s hs k h).elim
        · exact (hnb s hs _ h).elim
        · exact h
      have hwA : w = boundaryEdgeApex D k := by
        rcases hwf with h | h | h
        · exact (hnb w hw k h).elim
        · exact (hnb w hw _ h).elim
        · exact h
      exact hne (hsA.trans hwA.symm)
  · obtain ⟨kEar, hkSingle, hOOO⟩ := singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0
    let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P ⟨kEar, hkSingle, hOOO⟩
    have hfMem := cd.face_partition_univ.symm ▸ Finset.mem_univ f
    have hBndLe1 : (f.val ∩ BoundarySites D).card ≤ 1 := by
      have hPair : ({s, w} : Finset _) ⊆ f.val := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hSub : f.val ∩ BoundarySites D ⊆ f.val \ {s, w} := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_inter.mp hx).2 hs
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_inter.mp hx).2 hw⟩
      have hc := Finset.card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, f.card, Finset.card_pair hne] at hc; omega
    simp only [Finset.mem_union, Finset.mem_singleton] at hfMem
    rcases hfMem with (((hC | hS) | hO) | rfl) | rfl
    · exact Or.inl hC
    · exact Or.inr hS
    · exfalso; rw [cd.ordSOO_eq] at hO; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
      have hB7 : 7 ≤ D.boundary.count := seven_le_boundary D
      have hneO := D.boundary.neighbor_labels_ne (by omega) k
      have hSub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) ⊆
          (boundaryEdgeFace D k).val ∩ BoundarySites D := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_left D k, D.boundary.owner_boundary _⟩
        · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩
      have hc := Finset.card_le_card hSub; rw [Finset.card_pair hneO] at hc; omega
    · exfalso
      have hB7 : 7 ≤ D.boundary.count := seven_le_boundary D
      have hneO := D.boundary.neighbor_labels_ne (by omega) cd.kEar
      have hSub : ({D.boundary.owner cd.kEar, D.boundary.owner (D.boundary.next cd.kEar)} : Finset _) ⊆
          cd.fEar.val ∩ BoundarySites D := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by rw [cd.fEar_eq]; exact boundaryEdgeFace_mem_left D cd.kEar, D.boundary.owner_boundary _⟩
        · exact Finset.mem_inter.mpr ⟨by rw [cd.fEar_eq]; exact boundaryEdgeFace_mem_right D cd.kEar, D.boundary.owner_boundary _⟩
      have hc := Finset.card_le_card hSub; rw [Finset.card_pair hneO] at hc; omega
    · exfalso
      have hne13 : cd.kPrev ≠ cd.kNext := by
        rw [cd.kPrev_eq, cd.kNext_eq]; intro h
        have h1 : ownerStep D 2 (ownerPrev D cd.kEar) = D.boundary.next cd.kEar := by
          rw [show (2 : Nat) = 1 + 1 by rfl, ← ownerStep_add,
              show ownerStep D 1 (ownerPrev D cd.kEar) = D.boundary.next (ownerPrev D cd.kEar) by rw [← owner_next_eq_step, ownerStep_zero_eq],
              owner_next_prev, ← owner_next_eq_step, ownerStep_zero_eq]
        have hv := congrArg Fin.val (h1.trans h.symm); rw [ownerStep_val] at hv
        have := (ownerPrev D cd.kEar).isLt; have := seven_le_boundary D
        by_cases c : (ownerPrev D cd.kEar).val + 2 < D.B
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [show (ownerPrev D cd.kEar).val + 2 = ((ownerPrev D cd.kEar).val + 2 - D.B) + D.B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hSub : ({D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext} : Finset _) ⊆
          cd.fBack.val ∩ BoundarySites D := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by rw [cd.fBack_val]; simp, D.boundary.owner_boundary _⟩
        · exact Finset.mem_inter.mpr ⟨by rw [cd.fBack_val]; simp, D.boundary.owner_boundary _⟩
      have := Finset.card_le_card hSub; rw [Finset.card_pair (D.owner_injective.ne hne13)] at this; omega

/-- **Exact `shellRing` orientation reversal under `reflectCover`**. -/
theorem reflectCover_shellRing_rev (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K : Nat} (hK : shellCount D = K) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
    ∃ sh0 : Nat, sh0 < K ∧ ∀ t : Fin K,
      shellRing (cPatch D' hT' ha0') (t.cast hK'.symm) =
        shellRing (cPatch D hT ha0)
          ((⟨(sh0 + K - t.val) % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ : Fin K).cast hK.symm) := by
  intro D' hT' ha0' hK'
  let P := cPatch D hT ha0; let P' := cPatch D' hT' ha0'
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hSzP' : P'.size = K := (centralPatch_size_eq_shellCount P').trans hK'
  have hStep (t : Fin K) : ∃ j : Fin K,
      shellRing P' (t.cast hK'.symm) = shellRing P ((⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) ∧
      shellRing P' ((⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK'.symm) = shellRing P (j.cast hK.symm) := by
    let i' : Fin P'.size := t.cast hSzP'.symm
    let f' : D'.Face := P'.outsideFace i'
    let f : D.Face := (reflectFaceEquiv D).symm f'
    have hDir' : (P'.vertex (finRotate P'.size i'), P'.vertex i') ∈ directedEdges (positiveTriangle f') := by
      rw [outsideFace_directedEdges P' i']; simp
    have hDir : (P'.vertex i', P'.vertex (finRotate P'.size i')) ∈ dirE f :=
      reflectCover_dirE_symm hDir'
    have huS : P'.vertex i' ∈ ShellSites D := by
      rw [← reflectCover_ShellSites]; exact (Finset.mem_inter.mp (P'.vertex_mem i')).2
    have hvS : P'.vertex (finRotate P'.size i') ∈ ShellSites D := by
      rw [← reflectCover_ShellSites]; exact (Finset.mem_inter.mp (P'.vertex_mem _)).2
    have hValF : f.val = f'.val := rfl
    have hBnd1 : P'.support i' ∈ f.val ∩ BoundarySites D :=
      Finset.mem_inter.mpr ⟨by rw [hValF]; change P'.support i' ∈ f'.val; rw [P'.outside_vertices i']; simp,
        by rw [← reflectCover_BoundarySites]; exact P'.support_outer i'⟩
    have hown := dirE_owners hDir
    have hne : P'.vertex i' ≠ P'.vertex (finRotate P'.size i') := hown.2.2
    have huF : P'.vertex i' ∈ f.val := hown.1
    have hvF : P'.vertex (finRotate P'.size i') ∈ f.val := hown.2.1
    have hfSSO : f ∈ ssoFaces P :=
      (mem_central_or_sso_of_two_shell_d3 D hT ha0 hBnd huS hvS hne huF hvF).resolve_left fun hC =>
        (mem_interiorSites_iff D _).mp ((Finset.mem_filter.mp hC).2 (Finset.mem_inter.mp hBnd1).1)
          (Finset.mem_inter.mp hBnd1).2
    obtain ⟨jP, _, hjEq⟩ := Finset.mem_image.mp hfSSO
    have hJDir : (P.vertex (finRotate P.size jP), P.vertex jP) ∈ dirE f := by
      unfold dirE; rw [← hjEq, outsideFace_directedEdges P jP]; simp
    have hJV : f.val = {P.vertex jP, P.vertex (finRotate P.size jP), P.support jP} := by
      rw [← hjEq, P.outside_vertices jP]
    have hMemU : P'.vertex i' ∈ ({P.vertex jP, P.vertex (finRotate P.size jP), P.support jP} : Finset _) :=
      hJV ▸ huF
    have hMemV : P'.vertex (finRotate P'.size i') ∈ ({P.vertex jP, P.vertex (finRotate P.size jP), P.support jP} : Finset _) :=
      hJV ▸ hvF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMemU hMemV
    have hU := hMemU.elim Or.inl fun h => h.elim Or.inr fun hB =>
      (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ P.support_outer jP) huS).elim
    have hV := hMemV.elim Or.inl fun h => h.elim Or.inr fun hB =>
      (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ P.support_outer jP) hvS).elim
    rcases hU with hu1 | hu2 <;> rcases hV with hv1 | hv2
    · exact absurd (hu1.trans hv1.symm) hne
    · rw [hu1, hv2] at hDir; exact (positive_no_reverse D.normalizedCover f hJDir hDir).elim
    · refine ⟨jP.cast hSzP, ?_, ?_⟩
      · have hL : shellRing P' (t.cast hK'.symm) = P'.vertex i' := rfl
        rw [hL, hu2]; unfold shellRing; congr 1; apply Fin.ext
        simp only [Fin.val_cast, finRotate_val, hSzP]
      · have hL : shellRing P' ((⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK'.symm) =
            P'.vertex (finRotate P'.size i') := by
          unfold shellRing; congr 1; apply Fin.ext; rw [finRotate_val]; simp [i', hSzP']
        exact hL.trans hv1
    · exact absurd (hu2.trans hv2.symm) hne
  obtain ⟨j0, hj0, _⟩ := hStep ⟨0, hKPos⟩
  let sh0 := (j0.val + 1) % K
  refine ⟨sh0, Nat.mod_lt _ hKPos, fun t => ?_⟩
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    simpa [sh0, Nat.mod_eq_of_lt (Nat.mod_lt (j0.val + 1) hKPos)] using hj0
  | succ m ih =>
    obtain ⟨j, hj1, hj2⟩ := hStep ⟨m, by omega⟩
    have hJ : (j.val + 1) % K = (sh0 + K - m) % K := by
      have := congrArg Fin.val (shellRing_inj P (hj1.symm.trans (ih (by omega))))
      simpa using this
    have hJM : j.val = (sh0 + K - (m + 1)) % K := by
      have h2 := congrArg (fun x => (x + K - 1) % K) hJ
      rw [pred_mod_eq hKPos, Nat.mod_eq_of_lt j.isLt] at h2
      rw [h2]; have hsh : sh0 < K := Nat.mod_lt _ hKPos
      rw [show (sh0 + K - m) % K + K - 1 = (sh0 + K - m) % K + (K - 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : sh0 + K - m + (K - 1) = (sh0 + K - (m + 1)) + K := by omega
      rw [this, Nat.add_mod_right]
    have hL : shellRing P' ((⟨m + 1, ht⟩ : Fin K).cast hK'.symm) =
        shellRing P' ((⟨(m + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK'.symm) := by
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt ht])
    rw [hL, hj2]; congr 1; exact Fin.ext hJM

/-- Pointwise `canonicalDihedralRing` reversal under `reflectCover`. -/
theorem reflectCover_canonicalDihedralRing_mirror (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K : Nat} (hK : shellCount D = K) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
    ∃ sh0 : Nat, sh0 < K ∧ ∀ (shift : Nat) (t : Fin K),
      canonicalDihedralRing D' hT' ha0' hK' ((sh0 + K - shift % K) % K) false t =
        canonicalDihedralRing D hT ha0 hK shift true t := by
  intro D' hT' ha0' hK'
  obtain ⟨sh0, hSh0, hRev⟩ := reflectCover_shellRing_rev D hT ha0 hBnd hK
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  refine ⟨sh0, hSh0, fun shift t => ?_⟩
  unfold canonicalDihedralRing dihedralShellRing
  dsimp only
  change shellRing (cPatch D' hT' ha0') _ = shellRing (cPatch D hT ha0) _
  rw [hRev]
  congr 1; apply Fin.ext; dsimp only [dihedralShellIdx, Fin.val_cast]
  have hsLt : shift % K < K := Nat.mod_lt _ hKPos
  have htLt : t.val < K := t.isLt
  have hMod : (sh0 + K - ((sh0 + K - shift % K) % K + t.val) % K) % K = (shift % K + K - t.val) % K := by
    rw [show ((sh0 + K - shift % K) % K + t.val) % K = (sh0 + K - shift % K + t.val) % K by
      rw [Nat.add_mod ((sh0 + K - shift % K) % K), Nat.mod_mod, ← Nat.add_mod]]
    have hL : ∀ x y, x < K → y < K → (sh0 + K - (sh0 + K - x + y) % K) % K = (x + K - y) % K := fun x y hx hy => by
      by_cases c1 : sh0 + K - x + y < K
      · rw [Nat.mod_eq_of_lt c1, show sh0 + K - (sh0 + K - x + y) = x - y by omega, Nat.mod_eq_of_lt (by omega),
            show x + K - y = (x - y) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · by_cases c2 : sh0 + K - x + y < 2 * K
        · rw [show (sh0 + K - x + y) % K = sh0 + y - x by
                rw [show sh0 + K - x + y = (sh0 + y - x) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              show sh0 + K - (sh0 + y - x) = x + K - y by omega]
        · rw [show (sh0 + K - x + y) % K = sh0 + y - x - K by
                rw [show sh0 + K - x + y = (sh0 + y - x - K) + (K + K) by omega, ← Nat.add_assoc, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              show sh0 + K - (sh0 + y - x - K) = (x + K - y) + K by omega, Nat.add_mod_right]
    exact hL (shift % K) t.val hsLt htLt
  simp only [Bool.false_eq_true, ↓reduceIte, hMod]

theorem reflectCover_canonicalDihedralWord_mirror (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K : Nat} (hK : shellCount D = K) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
    ∃ sh0 : Nat, sh0 < K ∧ ∀ shift : Nat,
      canonicalDihedralWord D' hT' ha0' hK' ((sh0 + K - shift % K) % K) false =
        canonicalDihedralWord D hT ha0 hK shift true := by
  intro D' hT' ha0' hK'
  obtain ⟨sh0, hSh0, hRing⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 hBnd hK
  refine ⟨sh0, hSh0, fun shift => List.ext_getElem (by simp [canonicalDihedralWord, extractedShellWord]) fun i h1 h2 => ?_⟩
  have hi : i < K := by simpa [canonicalDihedralWord, extractedShellWord] using h1
  have hG1 := canonicalDihedralWord_getD D' hT' ha0' hK' ((sh0 + K - shift % K) % K) false hi
  have hG2 := canonicalDihedralWord_getD D hT ha0 hK shift true hi
  simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hG1 hG2
  rw [hG1, hG2, hRing shift ⟨i, hi⟩, reflectCover_fanDegree D hT.1]

theorem reflectCover_canonicalDihedralHShell_mirror (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K : Nat} (hK : shellCount D = K) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
    ∃ sh0 : Nat, sh0 < K ∧ ∀ shift : Nat,
      canonicalDihedralHShell D' hT' ha0' hK' ((sh0 + K - shift % K) % K) false =
        canonicalDihedralHShell D hT ha0 hK shift true := by
  intro D' hT' ha0' hK'
  obtain ⟨sh0, hSh0, hRing⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 hBnd hK
  refine ⟨sh0, hSh0, fun shift => Array.ext (by simp [canonicalDihedralHShell, extractedHShell]) fun i h1 h2 => ?_⟩
  have hi : i < K := by simpa [canonicalDihedralHShell, extractedHShell] using h1
  have hG1 := canonicalDihedralHShell_getD D' hT' ha0' hK' ((sh0 + K - shift % K) % K) false hi
  have hG2 := canonicalDihedralHShell_getD D hT ha0 hK shift true hi
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some] at hG1 hG2
  rw [hG1, hG2, hRing shift ⟨i, hi⟩, reflectCover_interiorNeighborCount D]

theorem reflectCover_dihedralEq_mirror_to_false (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    {K : Nat} (hK : shellCount D = K) {hSk : Array Nat} {skShift : Nat}
    (hEq : checkHShellDihedralEq hSk (canonicalDihedralHShell D hT ha0 hK 0 false) skShift true = true) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = K := (reflectCover_shellCount D).trans hK
    ∃ sh' : Nat, sh' < K ∧
      checkHShellDihedralEq hSk (canonicalDihedralHShell D' hT' ha0' hK' 0 false) sh' false = true := by
  intro D' hT' ha0' hK'
  obtain ⟨sh0, _, hH⟩ := reflectCover_canonicalDihedralHShell_mirror D hT ha0 hBnd hK
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  obtain ⟨hSz, _, hPt⟩ := checkHShellDihedralEq_iff.mp hEq
  have hSzH : (canonicalDihedralHShell D hT ha0 hK 0 false).size = K := by
    simp [canonicalDihedralHShell, extractedHShell]
  have hSzH' : (canonicalDihedralHShell D' hT' ha0' hK' 0 false).size = K := by
    simp [canonicalDihedralHShell, extractedHShell]
  let sh' := (sh0 + K - skShift % K) % K
  refine ⟨sh', Nat.mod_lt _ hKPos, checkHShellDihedralEq_iff.mpr ⟨by rw [hSz, hSzH, hSzH'], by rw [hSzH']; exact hKPos, fun j hj => ?_⟩⟩
  rw [hSzH'] at hj ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
  have hP := hPt j (by rw [hSzH]; exact hj); simp only [hSzH, ↓reduceIte] at hP
  rw [hP, canonicalDihedralHShell_getD D hT ha0 hK 0 false (Nat.mod_lt _ hKPos),
      canonicalDihedralHShell_getD D' hT' ha0' hK' 0 false (Nat.mod_lt _ hKPos)]
  have hEqH := congrArg (fun a : Array Nat => a.getD j 0) (hH skShift)
  rw [canonicalDihedralHShell_getD D' hT' ha0' hK' sh' false hj,
      canonicalDihedralHShell_getD D hT ha0 hK skShift true hj] at hEqH
  have h1 : canonicalDihedralRing D' hT' ha0' hK' sh' false ⟨j, hj⟩ =
      canonicalDihedralRing D' hT' ha0' hK' 0 false ⟨(sh' + j) % K, Nat.mod_lt _ hKPos⟩ := by
    unfold canonicalDihedralRing dihedralShellRing; congr 1; exact Fin.ext (by simp [dihedralShellIdx])
  have h2 : canonicalDihedralRing D hT ha0 hK skShift true ⟨j, hj⟩ =
      canonicalDihedralRing D hT ha0 hK 0 false ⟨(skShift % K + K - j) % K, Nat.mod_lt _ hKPos⟩ := by
    unfold canonicalDihedralRing dihedralShellRing; congr 1; exact Fin.ext (by simp [dihedralShellIdx])
  rw [h1, h2] at hEqH; exact hEqH.symm

/-! ### Section 2: Unified `d = 3` Core Extraction & `D3CleanCoreAlign` Producer -/

/-- Exact deep-ring cycle & star data shared across `c2 = 0` (`c1 ∈ {0, 1, 2...}`)
and `c2 = 1` (`c1 = 0`). -/
structure D3BaseCycle (D : C30) (hd3 : deepCount D = 3) where
  C : SimpleCycle (deepRingEdges D)
  hGe4 : 4 ≤ C.length
  st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)
  hImgDS : Finset.univ.image C.vertex = deepShellSites D
  hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D
  hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext
  hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev
  hVRL : ∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL
  hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut)
  hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF
  hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card
  hEulerD : (ddsFaces D).card + (dddFaces D).card + 2 = 6
  hDddLe1 : (dddFaces D).card ≤ 1
  hDssDir : ∀ i : Fin C.length, dirE (st i).fOut =
    {(C.vertex i, C.vertex (finRotate C.length i)),
     (C.vertex (finRotate C.length i), (st i).vR),
     ((st i).vR, C.vertex i)}
  hSddDir : ∀ (i : Fin C.length) (r : Fin (st i).ddsF.length),
    let du := (st i).ddsV[r.val + 1]'(by rw [(st i).hLen]; omega)
    let dv := (st i).ddsV[r.val]'(by rw [(st i).hLen]; omega)
    dirE ((st i).ddsF[r.val]'r.isLt) = {(C.vertex i, du), (du, dv), (dv, C.vertex i)}

noncomputable def extractD3BaseCycle (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) : D3BaseCycle D hd3 := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D :=
    hCov.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈ outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm; exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hE : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ deepRingEdges D := by
      have h := C.edge_mem ((finRotate C.length).symm i); rwa [(finRotate C.length).apply_symm_apply] at h
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ incoming (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm; exact congrArg Prod.fst hm
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hEq := directed_edge_unique D.normalizedCover (st i).fOut (st (finRotate C.length i)).fIn (C.vertex i, C.vertex (finRotate C.length i))
      (by rw [hNext i]; exact (st i).fOut_dir)
      (by have h := (st (finRotate C.length i)).fIn_dir; rw [← hPrev, Equiv.symm_apply_apply] at h; exact h)
    have hSet : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i); rw [Equiv.symm_apply_apply] at hP; rw [← hP] at h2
      rw [← h1, ← h2, hEq]
    have hm : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) :=
      hSet ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (h ▸ (st i).vR_mem)).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (h ▸ (st i).vR_mem)).elim
  have hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut) := fun i j hij => by
    dsimp only at hij
    have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) =
        {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st j).fOut_val; rw [← hNext j] at h2
      rw [← h1, ← h2, hij]
    have hiM : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) := hVal ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiM
    rcases hiM with hD | hEq | hSwap
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD ▸ (st j).vR_mem)).elim
    · exact C.vertex_injective hEq
    · have hiN : C.vertex (finRotate C.length i) ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) := hVal ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiN
      rcases hiN with hD | hRev | hEqN
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD ▸ (st j).vR_mem)).elim
      · have d1 : (C.vertex i, C.vertex (finRotate C.length i)) ∈ dirE (st i).fOut := by rw [hNext i]; exact (st i).fOut_dir
        have d2 : (C.vertex j, C.vertex (finRotate C.length j)) ∈ dirE (st i).fOut := by rw [hij, hNext j]; exact (st j).fOut_dir
        rw [← hSwap, ← hRev] at d2; exact (positive_no_reverse D.normalizedCover _ d1 d2).elim
      · have hv := congrArg Fin.val ((C.vertex_injective hSwap).trans (C.vertex_injective hEqN).symm)
        rw [finRotate_val] at hv; have := i.isLt; have := hCov.2
        by_cases c : i.val + 1 < C.length
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hv; omega
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := fun f hf => by
    have hCard := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have := Finset.card_sdiff_add_card_inter f.val (DeepSites D); rw [f.card, hCard] at this; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsM := Finset.mem_sdiff.mp (show s ∈ f.val \ DeepSites D by rw [hsEq]; simp)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
    have hzs : z ≠ s := fun h => hsM.2 (h ▸ (Finset.mem_inter.mp hz).2)
    have hadj := adjacent_of_face D f hzs (Finset.mem_inter.mp hz).1 hsM.1
    have hsS : s ∈ ShellSites D := (site_trichotomy D s).resolve_left
      (fun hb => not_adj_bnd_deep' D (Finset.mem_inter.mp hz).2 hb hadj) |>.resolve_right hsM.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by rw [hCov.1]; exact Finset.mem_filter.mpr ⟨hsS, z, (Finset.mem_inter.mp hz).2, hadj.symm⟩)
    have hCiF : C.vertex i ∈ f.val := by rw [hi]; exact hsM.1
    refine ⟨i, ((st i).ddsF_iff f).mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCiF⟩, hf⟩), fun j hj => ?_⟩
    have hM : C.vertex j ∈ f.val \ DeepSites D := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (((st j).ddsF_iff f).mp hj)).1).2,
       Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    exact C.vertex_injective ((Finset.mem_singleton.mp (hsEq ▸ hM)).trans hi.symm)
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    have hEq : ddsFaces D = Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩,
             fun ⟨i, hi⟩ => (Finset.mem_inter.mp (((st i).ddsF_iff f).mp hi)).2⟩
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length))) (fun i => (st i).ddsF.toFinset) :=
      fun i _ j _ hij => Finset.disjoint_left.mpr fun f h1 h2 =>
        hij ((hDdsUniq f (Finset.mem_inter.mp (((st i).ddsF_iff f).mp (List.mem_toFinset.mp h1))).2).unique
          (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))
    rw [hEq, Finset.card_biUnion hDisj]
    exact Finset.sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (st i).ddsF_nodup).symm
  have hEulerD : (ddsFaces D).card + (dddFaces D).card + 2 = 6 := by
    have h := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1; omega
  have hDeepCard : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  have hDddLe1 : (dddFaces D).card ≤ 1 := by
    by_contra hGe2
    obtain ⟨f1, hf1, f2, hf2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (dddFaces D).card)
    have h1 := Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D f1).mp hf1) (by rw [hDeepCard, f1.card])
    have h2 := Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D f2).mp hf2) (by rw [hDeepCard, f2.card])
    exact hne (Subtype.ext (h1.trans h2.symm))
  have hDssDir (i : Fin C.length) : dirE (st i).fOut =
      {(C.vertex i, C.vertex (finRotate C.length i)),
       (C.vertex (finRotate C.length i), (st i).vR),
       ((st i).vR, C.vertex i)} := by
    have hV : (st i).fOut.val = {C.vertex i, C.vertex (finRotate C.length i), (st i).vR} := by
      rw [(st i).fOut_val, ← hNext i]; ext x; simp [or_comm, or_left_comm]
    exact dirE_of_val_and_edge hV (by rw [hNext i]; exact (st i).fOut_dir)
  have hSddDir (i : Fin C.length) (r : Fin (st i).ddsF.length) :
      let du := (st i).ddsV[r.val + 1]'(by rw [(st i).hLen]; omega)
      let dv := (st i).ddsV[r.val]'(by rw [(st i).hLen]; omega)
      dirE ((st i).ddsF[r.val]'r.isLt) = {(C.vertex i, du), (du, dv), (dv, C.vertex i)} := by
    intro du dv
    have hPrevD : ∀ k (hk : k ≤ (st i).ddsF.length),
        (C.vertex i, (st i).ddsV[k]'(by rw [(st i).hLen]; omega)) ∈
          dirE (if hk0 : k = 0 then (st i).fIn else (st i).ddsF[k - 1]'(by omega)) := by
      intro k; induction k with
      | zero =>
        intro _; simp only [↓reduceDIte]
        have hh := (st i).ddsV_head
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(st i).hLen]; omega)] at hh
        rw [Option.some.inj hh]
        have hV : (st i).fIn.val = {(st i).sPrev, C.vertex i, (st i).vL} := by
          rw [(st i).fIn_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hD := dirE_of_val_and_edge hV (st i).fIn_dir; rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      | succ m ih =>
        intro hm
        have hpm := ih (by omega)
        have hFne : (st i).ddsF[m]'(by omega) ≠ (if h0 : m = 0 then (st i).fIn else (st i).ddsF[m - 1]'(by omega)) := by
          split_ifs with h0
          · intro hEq
            have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st i).ddsF_iff _).mp (List.getElem_mem (show m < (st i).ddsF.length by omega)))).2).2
            have h1 := (Finset.mem_filter.mp (st i).fIn_dss).2
            rw [hEq] at h2; omega
          · intro hEq
            have hidx := (List.Nodup.getElem_inj_iff (st i).ddsF_nodup).mp hEq
            omega
        have hV : ((st i).ddsF[m]'(by omega)).val =
            {(st i).ddsV[m]'(by rw [(st i).hLen]; omega), C.vertex i, (st i).ddsV[m + 1]'(by rw [(st i).hLen]; omega)} := by
          rw [(st i).ddsF_verts m (by omega)]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hBA : ((st i).ddsV[m]'(by rw [(st i).hLen]; omega), C.vertex i) ∈ dirE ((st i).ddsF[m]'(by omega)) :=
          (dirE_either_of_val hV).resolve_right fun hAB => hFne (directed_edge_unique D.normalizedCover _ _ _ hAB hpm)
        have hD := dirE_of_val_and_edge hV hBA
        have hNE0 : ¬(m + 1 = 0) := Nat.succ_ne_zero m
        rw [dite_eq_right hNE0]
        change (C.vertex i, (st i).ddsV[m + 1]'(by rw [(st i).hLen]; omega)) ∈ dirE ((st i).ddsF[m]'(by omega))
        rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hV : ((st i).ddsF[r.val]'r.isLt).val = {dv, C.vertex i, du} := by
      rw [(st i).ddsF_verts r.val r.isLt]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hFne : (st i).ddsF[r.val]'r.isLt ≠ (if hr0 : r.val = 0 then (st i).fIn else (st i).ddsF[r.val - 1]'(by omega)) := by
      split_ifs with hr0
      · intro hEq
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st i).ddsF_iff _).mp (List.getElem_mem r.isLt))).2).2
        have h1 := (Finset.mem_filter.mp (st i).fIn_dss).2
        rw [hEq] at h2; omega
      · intro hEq; have := (List.Nodup.getElem_inj_iff (st i).ddsF_nodup).mp hEq; omega
    have hBA : (dv, C.vertex i) ∈ dirE ((st i).ddsF[r.val]'r.isLt) :=
      (dirE_either_of_val hV).resolve_right fun hAB =>
        hFne (directed_edge_unique D.normalizedCover _ _ _ hAB (hPrevD r.val (by omega)))
    have hD := dirE_of_val_and_edge hV hBA
    rw [hD]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨C, hCov.2, st, hCov.1, hS, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD, hDddLe1, hDssDir, hSddDir⟩

/-- Helper: if `fOpp` is the second face on `(vP, vN)` with `vP, vN` consecutive on
the deep-shell ring and `sssFaces = {fEar1...}` excludes `fOpp`, then `fOpp ∈ dssFaces`
and `C.vertex (finRotate _ iP) = vN`. -/
theorem dss_chord_step (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hBnd : oooBoundaryEdges D = ∅ ∨ (singleEarCount D = 1 ∧ quadCapCount D = 0))
    (B : D3BaseCycle D hd3) (_hDssEq : Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D)
    {vP vN : Fin D.m} {fSss : D.Face}
    (hvP : vP ∈ deepShellSites D) (hvN : vN ∈ deepShellSites D) (hne : vP ≠ vN)
    (hDirRev : (vN, vP) ∈ dirE fSss)
    (hNotSso : ∀ f : D.Face, f ≠ fSss → vP ∈ f.val → vN ∈ f.val → f ∉ ssoFaces (cPatch D hT ha0))
    (hNotSss : ∀ f : D.Face, f ≠ fSss → vP ∈ f.val → vN ∈ f.val → f ∉ sssFaces D)
    {iP : Fin B.C.length} (hiP : B.C.vertex iP = vP) :
    B.C.vertex (finRotate B.C.length iP) = vN := by
  have hvPS : vP ∈ ShellSites D := (Finset.mem_filter.mp hvP).1
  have hvNS : vN ∈ ShellSites D := (Finset.mem_filter.mp hvN).1
  obtain ⟨hvf, hwf, _⟩ := dirE_owners hDirRev
  obtain ⟨fOpp, hfNe, hvPO, hvNO⟩ := interior_edge_second_face_of_mem D
    (ShellSites_subset_interior D hvPS) fSss hwf hvf hne
  have hfC : fOpp ∈ centralFaces D :=
    (mem_central_or_sso_of_two_shell_d3 D hT ha0 hBnd hvPS hvNS hne hvPO hvNO).resolve_right
      (hNotSso fOpp hfNe hvPO hvNO)
  have hNot0 : (fOpp.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
    hNotSss fOpp hfNe hvPO hvNO (Finset.mem_filter.mpr ⟨hfC, h0⟩)
  have hLe1 : (fOpp.val ∩ DeepSites D).card ≤ 1 := by
    have hPair : ({vP, vN} : Finset _) ⊆ fOpp.val := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hSub : fOpp.val ∩ DeepSites D ⊆ fOpp.val \ {vP, vN} := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvPS (Finset.mem_inter.mp hz).2
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvNS (Finset.mem_inter.mp hz).2⟩
    have hc := Finset.card_le_card hSub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, fOpp.card, Finset.card_pair hne] at hc; omega
  have hfDss : fOpp ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hDirOpp : (vP, vN) ∈ dirE fOpp :=
    (dirE_either_of_mem hne hvPO hvNO).resolve_right fun hRev =>
      hfNe (directed_edge_unique D.normalizedCover _ _ _ hRev hDirRev)
  have hE : (vP, vN) ∈ deepRingEdges D :=
    (deepRingEdges_mem_iff D (deepGraphConnected_of_m30 D hT hm30) _ _).mpr
      ⟨fOpp, hfDss, Finset.disjoint_left.mp (disjoint_shell_deep D) hvPS,
       Finset.disjoint_left.mp (disjoint_shell_deep D) hvNS, hDirOpp⟩
  rw [← hiP] at hE
  have hm : (B.C.vertex iP, vN) ∈ outgoing (deepRingEdges D) (B.C.vertex iP) := Finset.mem_filter.mpr ⟨hE, rfl⟩
  rw [(B.st iP).out_eq, Finset.mem_singleton] at hm
  rw [B.hNext iP]; exact (congrArg Prod.snd hm).symm

/-- Unified `D3CleanCoreAlign` producer from `D3BaseCycle` and finite catalog match. -/
noncomputable def d3CleanCoreAlign_of_base (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hd3 : deepCount D = 3) (hK : shellCount D = K)
    (B : D3BaseCycle D hd3)
    (sk : Skel301) (modeId : Nat) (hKK : K = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true)
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (uShift : Nat)
    (hI2f : ∀ u : Fin sk.Kp,
      canonicalDihedralRing D hT ha0 (hK.trans hKK) skShift false
        ⟨sk.i2f.getD u.val 0, (skel301D3Props_of_wf hWF).hI2fLt u.val u.isLt⟩ =
      B.C.vertex ⟨(uShift + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩)
    (hLenKp : B.C.length = sk.Kp)
    (hSDD : ∀ (u : Fin sk.Kp),
      let i := (⟨(uShift + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length)
      let stU := B.st i
      let sddU := sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]
      stU.ddsF.length = sddU.size ∧
      ∀ (j : Nat) (hj : j < stU.ddsF.length),
        let (du, dv, _, _, _) := sddU.getD j default
        let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; rw [this]; decide)⟩).val
        stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = z du ∧
        stU.ddsV[j]'(by rw [stU.hLen]; omega) = z dv)
    (hDSS : ∀ u : Fin sk.Kp,
      let i := (⟨(uShift + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length)
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [(skel301D3Props_of_wf hWF).hd]; decide)⟩).val
      (B.st i).vR = z (sk.dssDeep.getD u.val 0))
    (hDDD : ∀ j : Fin sk.dddEdgeNbrs.size,
      let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [(skel301D3Props_of_wf hWF).hd]; decide)⟩).val
      ∃ f : D.Face, f ∈ dddFaces D ∧ dirE f = {(z d0, z d1), (z d1, z d2), (z d2, z d0)})
    (hDDDEmp : sk.dddEdgeNbrs.size = 0 → (dddFaces D).card = 0)
    (earFace : Fin sk.ears.size → D.Face)
    (hEarDir : ∀ e : Fin sk.ears.size, let (rep, fm) := sk.ears[e]
      let sAt idx := canonicalDihedralRing D hT ha0 (hK.trans hKK) skShift false
        ⟨idx % sk.K, Nat.mod_lt _ (hK.trans hKK ▸ shellCount_pos_of_residual D hT)⟩
      dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))})
    (hEarInj : Function.Injective earFace) :
    D3CleanCoreAlign D hT ha0 sk modeId (hK.trans hKK) skShift hWF := by
  let P3 := skel301D3Props_of_wf hWF
  have hKPos : 0 < sk.K := hK.trans hKK ▸ shellCount_pos_of_residual D hT
  have hKp4 : 4 ≤ sk.Kp := P3.hKp
  have hKpPos : 0 < sk.Kp := by omega
  let idxOf (u : Fin sk.Kp) : Fin B.C.length := ⟨(uShift + u.val) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
  have hIdxInj : Function.Injective idxOf := fun a b h => by
    have hv := congrArg Fin.val h; dsimp [idxOf] at hv
    have h1 := congrArg (fun x => (x + B.C.length - uShift % B.C.length) % B.C.length) hv
    rw [add_mod_sub_cancel B.C.length_pos (hLenKp.symm ▸ a.isLt),
        add_mod_sub_cancel B.C.length_pos (hLenKp.symm ▸ b.isLt)] at h1
    exact Fin.ext h1
  have hRotIdx (u : Fin sk.Kp) : finRotate B.C.length (idxOf u) = idxOf ⟨(u.val + 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩ := by
    apply Fin.ext; rw [finRotate_val]; dsimp [idxOf]
    rw [Nat.mod_add_mod, hLenKp, Nat.add_mod_mod, Nat.add_assoc]
  let dddF (j : Fin sk.dddEdgeNbrs.size) : D.Face := (hDDD j).choose
  have hDDDSp (j : Fin sk.dddEdgeNbrs.size) := (hDDD j).choose_spec
  have hDDDEq : dddFaces D = Finset.univ.image dddF := by
    by_cases h0 : sk.dddEdgeNbrs.size = 0
    · rw [Finset.card_eq_zero.mp (hDDDEmp h0)]; symm; exact Finset.image_eq_empty.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j _ => by have := j.isLt; omega)
    · have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; omega
      have hMem := (hDDDSp ⟨0, by omega⟩).1
      have hLe := B.hDddLe1
      have hC1 : (dddFaces D).card = 1 := le_antisymm hLe (Finset.card_pos.mpr ⟨_, hMem⟩)
      have hSub : Finset.univ.image dddF ⊆ dddFaces D := fun f hf => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact (hDDDSp j).1
      exact (Finset.eq_of_subset_of_card_le hSub (by
        rw [hC1, Finset.card_image_of_injective _ (fun a b _ => Fin.ext (by omega)), Finset.card_fin]; omega)).symm
  let sddF (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) : D.Face :=
    if hNT : (sk.ears.toList.map (·.2)).contains i.val = false then
      let u := (P3.hI2fSurj i.val i.isLt hNT).choose
      let hu := (P3.hI2fSurj i.val i.isLt hNT).choose_spec.1
      let huE := (P3.hI2fSurj i.val i.isLt hNT).choose_spec.2
      (B.st (idxOf ⟨u, hu⟩)).ddsF[j.val]'(by have hL := (hSDD ⟨u, hu⟩).1; dsimp only at hL; rw [huE] at hL; rw [hL]; exact j.isLt)
    else
      -- unreachable because `hTipSdd` makes `sddEdgeNbrs[i]` empty on ear tips
      False.elim (by
        have hT : (sk.ears.toList.map (·.2)).contains i.val = true := Bool.eq_true_of_not_eq_false hNT
        have hE := P3.hTipSdd i.val i.isLt hT
        have hSz : (sk.sddEdgeNbrs.getD i.val #[]).size = 0 := by
          cases ha : sk.sddEdgeNbrs.getD i.val #[] with | mk l =>
          cases l with | nil => rfl | cons _ _ => rw [ha] at hE; simp [Array.isEmpty] at hE
        exact absurd (lt_of_lt_of_eq j.isLt hSz) (Nat.not_lt_zero _))
  have hDdsEqAt (u1 u2 : Fin sk.Kp) (h : u1 = u2) (j : Nat)
      (h1 : j < (B.st (idxOf u1)).ddsF.length) (h2 : j < (B.st (idxOf u2)).ddsF.length) :
      (B.st (idxOf u1)).ddsF[j]'h1 = (B.st (idxOf u2)).ddsF[j]'h2 := by
    subst h; rfl
  have hSddAt (u : Fin sk.Kp) (i : Fin sk.K) (hi : sk.i2f.getD u.val 0 = i.val)
      (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      sddF i j = (B.st (idxOf u)).ddsF[j.val]'(by have hL : (B.st (idxOf u)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).size := (hSDD u).1; rw [hi] at hL; rw [hL]; exact j.isLt) := by
    have hNT : (sk.ears.toList.map (·.2)).contains i.val = false := Bool.eq_false_iff.mpr fun hm => by
      obtain ⟨p, hp, hfm⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
      exact P3.hEarNotI2f u.val u.isLt p hp (hi.trans hfm.symm)
    have hEx := P3.hI2fSurj i.val i.isLt hNT
    have huEq : hEx.choose = u.val := P3.i2fInj hEx.choose_spec.1 u.isLt (hEx.choose_spec.2.trans hi.symm)
    change (if h : (sk.ears.toList.map (·.2)).contains i.val = false then _ else _) = _
    rw [dite_eq_left hNT]
    exact hDdsEqAt ⟨hEx.choose, hEx.choose_spec.1⟩ u (Fin.ext huEq) j.val _ _
  let dssF (u : Fin sk.Kp) : D.Face := (B.st (idxOf u)).fOut
  refine {
    deepBij := deepBij
    dddFace := dddF
    sddFace := sddF
    dssFace := dssF
    earFace := earFace
    hDDD_dir := fun j => (hDDDSp j).2
    hDDD_eq := hDDDEq
    hSDD_dir := fun i j => by
      have hNE : (sk.sddEdgeNbrs.getD i.val #[]).size > 0 := Nat.zero_lt_of_lt j.isLt
      have hNT : (sk.ears.toList.map (·.2)).contains i.val = false := Bool.eq_false_iff.mpr fun hm => by
        have hE := P3.hTipSdd i.val i.isLt hm
        cases ha : sk.sddEdgeNbrs.getD i.val #[] with | mk l =>
        cases l with | nil => rw [ha] at hNE; simp at hNE | cons _ _ => rw [ha] at hE; simp [Array.isEmpty] at hE
      obtain ⟨u, hu, huE⟩ := P3.hI2fSurj i.val i.isLt hNT
      rw [hSddAt ⟨u, hu⟩ i huE j]
      have hS := B.hSddDir (idxOf ⟨u, hu⟩) ⟨j.val, by have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; rw [hL]; exact j.isLt⟩
      have hPair := (hSDD ⟨u, hu⟩).2 j.val (by have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; rw [hL]; exact j.isLt)
      dsimp only at hS hPair
      rcases hx : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
      have hPairEq :
          (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val + 1]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) =
            (deepBij ⟨du % sk.d, Nat.mod_lt _ (by have := P3.hd; rw [this]; decide)⟩).val ∧
          (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) =
            (deepBij ⟨dv % sk.d, Nat.mod_lt _ (by have := P3.hd; rw [this]; decide)⟩).val := by
        have hAux : ∀ (a : Nat) (hEqA : a = i.val) (p : Nat × Nat × Nat × Nat × Nat)
            (hp : (sk.sddEdgeNbrs.getD a #[]).getD j.val default = p)
            (hM : match (sk.sddEdgeNbrs.getD a #[]).getD j.val default with
              | (du', dv', _, _, _) =>
                let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; rw [this]; decide)⟩).val
                (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val + 1]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) = z du' ∧
                (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) = z dv'),
            p = (du, dv, fd, fsv, fsu) →
            (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val + 1]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) =
              (deepBij ⟨du % sk.d, Nat.mod_lt _ (by have := P3.hd; rw [this]; decide)⟩).val ∧
            (B.st (idxOf ⟨u, hu⟩)).ddsV[j.val]'(by rw [(B.st _).hLen]; have hL : (B.st (idxOf ⟨u, hu⟩)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size := (hSDD ⟨u, hu⟩).1; rw [huE] at hL; omega) =
              (deepBij ⟨dv % sk.d, Nat.mod_lt _ (by have := P3.hd; rw [this]; decide)⟩).val := by
          intro a _ p hp hM hpeq; rw [hp, hpeq] at hM; exact hM
        exact hAux (sk.i2f.getD u 0) huE _ rfl hPair (by rw [huE]; exact hx)
      dsimp only
      rw [cRing_eq_canon D hT ha0 sk modeId hK hKK skShift i.val,
          show (⟨i.val % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) =
            ⟨sk.i2f.getD u 0, P3.hI2fLt u hu⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt i.isLt, huE]),
          hI2f ⟨u, hu⟩, ← hPairEq.1, ← hPairEq.2]
      exact hS
    hSDD_inj := fun i1 i2 j1 j2 hEq => by
      have getU (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
          ∃ u : Fin sk.Kp, sk.i2f.getD u.val 0 = i.val := by
        have hNT : (sk.ears.toList.map (·.2)).contains i.val = false := Bool.eq_false_iff.mpr fun hm => by
          have hE := P3.hTipSdd i.val i.isLt hm
          cases ha : sk.sddEdgeNbrs.getD i.val #[] with | mk l =>
          cases l with | nil => exact absurd (lt_of_lt_of_eq j.isLt (by rw [ha]; rfl)) (Nat.not_lt_zero _) | cons _ _ => rw [ha] at hE; simp [Array.isEmpty] at hE
        obtain ⟨u, hu, huE⟩ := P3.hI2fSurj i.val i.isLt hNT; exact ⟨⟨u, hu⟩, huE⟩
      obtain ⟨u1, hu1⟩ := getU i1 j1; obtain ⟨u2, hu2⟩ := getU i2 j2
      rw [hSddAt u1 i1 hu1 j1, hSddAt u2 i2 hu2 j2] at hEq
      have hM1 : (B.st (idxOf u1)).ddsF[j1.val]'(by have hL : (B.st (idxOf u1)).ddsF.length = (sk.sddEdgeNbrs.getD (sk.i2f.getD u1.val 0) #[]).size := (hSDD u1).1; rw [hu1] at hL; rw [hL]; exact j1.isLt) ∈ ddsFaces D :=
        (Finset.mem_inter.mp (((B.st (idxOf u1)).ddsF_iff _).mp (List.getElem_mem _))).2
      have hU := (B.hDdsUniq _ hM1).unique (List.getElem_mem _) (by rw [hEq]; exact List.getElem_mem _)
      have huEq : u1 = u2 := hIdxInj hU
      subst huEq
      have hiEq : i1 = i2 := Fin.ext (hu1.symm.trans hu2)
      exact ⟨hiEq, (List.Nodup.getElem_inj_iff (B.st (idxOf u1)).ddsF_nodup).mp hEq⟩
    hDSS_dir := fun u => by
      dsimp only
      have hD := B.hDssDir (idxOf u); rw [hRotIdx u, hDSS u] at hD
      rw [cRing_eq_canon D hT ha0 sk modeId hK hKK skShift (sk.i2f.getD u.val 0),
          cRing_eq_canon D hT ha0 sk modeId hK hKK skShift (sk.i2f.getD ((u.val + 1) % sk.Kp) 0),
          show (⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) =
            ⟨sk.i2f.getD u.val 0, P3.hI2fLt u.val u.isLt⟩ from Fin.ext (Nat.mod_eq_of_lt (P3.hI2fLt u.val u.isLt)),
          show (⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) =
            ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0, P3.hI2fLt _ (Nat.mod_lt _ hKpPos)⟩ from Fin.ext (Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ hKpPos))),
          hI2f u, hI2f ⟨(u.val + 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩]
      exact hD
    hDSS_inj := fun a b h => hIdxInj (B.hFOutInj h)
    hEar_dir := fun e => by
      have h := hEarDir e
      rcases hx : sk.ears[e] with ⟨rep, fm⟩; rw [hx] at h; dsimp only at h ⊢
      rw [cRing_eq_canon D hT ha0 sk modeId hK hKK skShift (sk.i2f.getD rep 0),
          cRing_eq_canon D hT ha0 sk modeId hK hKK skShift fm,
          cRing_eq_canon D hT ha0 sk modeId hK hKK skShift (sk.i2f.getD ((rep + 1) % sk.Kp) 0)]
      exact h
    hEar_inj := hEarInj }

/-! #### Exact `c1 = 0, c2 = 0` `d = 3` Core Signatures & `native_decide` Real-Catalog Match -/

/-- Exact `d = 3, c1 = 0` deep-core signature: list of `(dssDeep[u], sddPairs[u])`. -/
abbrev D3CoreSig := List (Nat × Array (Nat × Nat))

def sideF0Sig (from_ mid_ to_ : Nat) : Nat → D3CoreSig
  | 0 => [(to_, #[(mid_, from_), (to_, mid_)])]
  | b + 1 => [(mid_, #[(mid_, from_)])] ++ List.replicate b (mid_, #[]) ++ [(to_, #[(to_, mid_)])]

def sideF1Sig (from_ to_ a : Nat) : D3CoreSig :=
  (to_, #[(to_, from_)]) :: List.replicate (a - 1) (to_, #[])

def enumD3F0CoreSig (K dMin dMax : Nat) : List D3CoreSig :=
  (List.range K).flatMap fun a0 =>
    (List.range K).flatMap fun a2 =>
      (List.range (K + 1)).flatMap fun b1i =>
        (List.range (K + 1)).flatMap fun b2i =>
          if a0 + a2 + b1i + b2i + 2 == K then
            let d0 := a0 + 3; let d2 := a2 + 3; let d1 := b1i + b2i + 4
            if dMin ≤ d0 && d0 ≤ dMax && dMin ≤ d2 && d2 ≤ dMax && dMin ≤ d1 && d1 ≤ dMax then
              [sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[])]
            else []
          else []

def enumD3F1CoreSig (K dMin dMax : Nat) : List D3CoreSig :=
  (List.range K).flatMap fun a1 =>
    (List.range K).flatMap fun a2 =>
      if 1 ≤ a1 && 1 ≤ a2 && a1 + a2 < K then
        let a3 := K - a1 - a2
        if dMin ≤ a1 + 3 && a1 + 3 ≤ dMax && dMin ≤ a2 + 3 && a2 + 3 ≤ dMax && dMin ≤ a3 + 3 && a3 + 3 ≤ dMax then
          [sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3]
        else []
      else []

def d3SigOfSkel (sk : Skel301) : D3CoreSig :=
  (List.range sk.K).map fun u => (sk.dssDeep.getD u 0, (sk.sddEdgeNbrs.getD u #[]).map fun (a, b, _, _, _) => (a, b))

def d3PermEq (p : Nat → Nat) (s1 s2 : D3CoreSig) : Bool :=
  s1.length == s2.length &&
  (List.range s1.length).all fun u =>
    let (z1, e1) := s1.getD u default
    let (z2, e2) := s2.getD u default
    p z1 == z2 && e1.map (fun (a, b) => (p a, p b)) == e2

def d3RevSig (s : D3CoreSig) : D3CoreSig :=
  let K := s.length
  (List.range K).map fun u =>
    let i := (K - 1 - u) % K
    let iP := (i + K - 1) % K
    ((s.getD iP default).1, ((s.getD i default).2.toList.reverse.map fun (a, b) => (b, a)).toArray)

def d3Perm3 (k : Nat) : Nat → Nat :=
  match k with
  | 0 => fun x => x
  | 1 => fun | 0 => 1 | 1 => 2 | 2 => 0 | x => x
  | 2 => fun | 0 => 2 | 1 => 0 | 2 => 1 | x => x
  | 3 => fun | 0 => 2 | 1 => 1 | 2 => 0 | x => x
  | 4 => fun | 0 => 0 | 1 => 2 | 2 => 1 | x => x
  | _ => fun | 0 => 1 | 1 => 0 | 2 => 2 | x => x

def d3RotSig (s : D3CoreSig) (sh : Nat) : D3CoreSig := s.drop sh ++ s.take sh

def checkSkelMatchesCoreSig (sk : Skel301) (modeId f : Nat) (sig : D3CoreSig) : Bool :=
  let K := sig.length
  let ps := if f == 0 then [0, 3] else [0, 1, 2]
  let pm := if f == 0 then [0, 3] else [3, 4, 5]
  (modeId == 1 || modeId == 3) && sk.d == 3 && sk.K == K && sk.Kp == K &&
  sk.ears.isEmpty && sk.dddEdgeNbrs.size == f &&
  (List.range K).all (fun u => sk.i2f.getD u 0 == u) &&
  let c := d3SigOfSkel sk
  (List.range K).any fun sh =>
    ps.any (fun pk => d3PermEq (d3Perm3 pk) sig (d3RotSig c sh)) ||
    pm.any (fun pk => d3PermEq (d3Perm3 pk) (d3RevSig sig) (d3RotSig c sh))

def checkCyclicDPCoversCoreSigs (sis : List Nat) (f : Nat) (sigs : List D3CoreSig) : Bool :=
  let cat := sis.flatMap fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => []
    | some c => c.skels.toList.map (fun sk => (c.modeId, sk))
  sigs.all fun sig => cat.any fun (md, sk) => checkSkelMatchesCoreSig sk md f sig

theorem mem_sideF0Sig_lt3 {a b c n : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    ∀ x ∈ sideF0Sig a b c n, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
  intro x hx; cases n with
  | zero =>
    simp only [sideF0Sig, List.mem_singleton] at hx; subst hx
    refine ⟨hc, fun p hp => ?_⟩; simp at hp; rcases hp with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  | succ k =>
    simp only [sideF0Sig, List.mem_append, List.mem_singleton, List.mem_replicate] at hx
    rcases hx with ((rfl | ⟨_, rfl⟩) | rfl)
    · exact ⟨hb, fun p hp => by simp at hp; subst hp; exact ⟨hb, ha⟩⟩
    · exact ⟨hb, fun p hp => by simp at hp⟩
    · exact ⟨hc, fun p hp => by simp at hp; subst hp; exact ⟨hc, hb⟩⟩

theorem mem_enumD3F0CoreSig_lt3 {K dMin dMax : Nat} {sig : D3CoreSig}
    (h : sig ∈ enumD3F0CoreSig K dMin dMax) :
    ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
  unfold enumD3F0CoreSig at h
  obtain ⟨a0, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨a2, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b1i, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b2i, _, h⟩ := List.mem_flatMap.mp h
  have hEq : sig = sideF0Sig 0 1 2 b1i ++ List.replicate a2 (2, #[]) ++ sideF0Sig 2 1 0 b2i ++ List.replicate a0 (0, #[]) := by
    by_cases hc1 : (a0 + a2 + b1i + b2i + 2 == K) = true
    · rw [ite_eq_left hc1] at h; dsimp only at h
      split_ifs at h with h2
      · exact List.mem_singleton.mp h
      · simp at h
    · rw [ite_eq_right hc1] at h; simp at h
  intro x hx; rw [hEq] at hx; simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((hx | ⟨_, rfl⟩) | hx) | ⟨_, rfl⟩
  · exact mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
  · exact ⟨by decide, fun _ hp => by simp at hp⟩
  · exact mem_sideF0Sig_lt3 (by decide) (by decide) (by decide) x hx
  · exact ⟨by decide, fun _ hp => by simp at hp⟩

theorem mem_enumD3F1CoreSig_lt3 {K dMin dMax : Nat} {sig : D3CoreSig}
    (h : sig ∈ enumD3F1CoreSig K dMin dMax) :
    ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
  unfold enumD3F1CoreSig at h
  obtain ⟨a1, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨a2, _, h⟩ := List.mem_flatMap.mp h
  have hEq : sig = sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 (K - a1 - a2) := by
    by_cases hc1 : (decide (1 ≤ a1) && decide (1 ≤ a2) && decide (a1 + a2 < K)) = true
    · rw [ite_eq_left hc1] at h; dsimp only at h
      split_ifs at h with h2
      · exact List.mem_singleton.mp h
      · simp at h
    · rw [ite_eq_right hc1] at h; simp at h
  have hS {a b n : Nat} (ha : a < 3) (hb : b < 3) :
      ∀ x ∈ sideF1Sig a b n, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
    intro x hx; simp only [sideF1Sig, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact ⟨hb, fun p hp => by simp at hp; subst hp; exact ⟨hb, ha⟩⟩
    · exact ⟨hb, fun _ hp => by simp at hp⟩
  intro x hx; rw [hEq] at hx; simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hS (by decide) (by decide) x hx
  · exact hS (by decide) (by decide) x hx
  · exact hS (by decide) (by decide) x hx

theorem d3RevSig_lt3 {sig : D3CoreSig}
    (h : ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3) :
    ∀ x ∈ d3RevSig sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
  intro x hx; unfold d3RevSig at hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  have hPos : 0 < sig.length := Nat.zero_lt_of_lt (List.mem_range.mp hu)
  have hAt (m : Nat) : (sig.getD (m % sig.length) default) ∈ sig := by
    rw [List.getD_eq_getElem sig default (Nat.mod_lt m hPos)]; exact List.getElem_mem _
  have h1 := h _ (hAt ((sig.length - 1 - u) % sig.length + sig.length - 1))
  have h2 := h _ (hAt (sig.length - 1 - u))
  dsimp only
  refine ⟨h1.1, fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨(h2.2 q hq).2, (h2.2 q hq).1⟩

theorem md19_f0_coreSig_ok :
    checkCyclicDPCoversCoreSigs [9, 10, 19, 20] 0 (enumD3F0CoreSig 11 4 12) = true := by native_decide
theorem md19_f1_coreSig_ok :
    checkCyclicDPCoversCoreSigs [9, 10, 19, 20] 1 (enumD3F1CoreSig 11 4 12) = true := by native_decide
theorem md78_f0_coreSig_ok :
    checkCyclicDPCoversCoreSigs [15, 25] 0 (enumD3F0CoreSig 10 4 8) = true := by native_decide
theorem md78_f1_coreSig_ok :
    checkCyclicDPCoversCoreSigs [26, 16] 1 (enumD3F1CoreSig 10 4 8) = true := by native_decide
theorem md136_f1_coreSig_ok :
    checkCyclicDPCoversCoreSigs [27] 1 (enumD3F1CoreSig 9 4 8) = true := by native_decide

theorem d3Perm3_lt (k v : Nat) (hv : v < 3) : d3Perm3 k v < 3 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | hge
  · interval_cases v <;> decide
  · interval_cases v <;> decide
  · interval_cases v <;> decide
  · interval_cases v <;> decide
  · interval_cases v <;> decide
  · rcases k with _ | _ | _ | _ | _ | n <;> try omega
    interval_cases v <;> simp [d3Perm3]

theorem d3Perm3_bij (k : Nat) :
    Function.Bijective (fun i : Fin 3 => (⟨d3Perm3 k i.val, d3Perm3_lt k i.val i.isLt⟩ : Fin 3)) := by
  have hCase : ∀ x : Fin 3, ∀ y : Fin 3,
      d3Perm3 k x.val = d3Perm3 k y.val → x = y := fun a b hv => by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | hge
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    · rcases k with _ | _ | _ | _ | _ | n <;> try omega
      have hDa : d3Perm3 (n + 5) a.val = match a.val with | 0 => 1 | 1 => 0 | 2 => 2 | x => x := rfl
      have hDb : d3Perm3 (n + 5) b.val = match b.val with | 0 => 1 | 1 => 0 | 2 => 2 | x => x := rfl
      rw [hDa, hDb] at hv
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
  refine ⟨fun a b h => hCase a b (congrArg Fin.val h), fun b => ?_⟩
  · have hMem : ∀ y : Fin 3, ∃ x : Fin 3, d3Perm3 k x.val = y.val := fun y => by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | hge
      · exact ⟨y, rfl⟩
      · fin_cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      · fin_cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      · fin_cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      · fin_cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      · rcases k with _ | _ | _ | _ | _ | n <;> try omega
        fin_cases y <;> first | exact ⟨⟨0, by decide⟩, rfl⟩ | exact ⟨⟨1, by decide⟩, rfl⟩ | exact ⟨⟨2, by decide⟩, rfl⟩
    obtain ⟨x, hx⟩ := hMem b; exact ⟨x, Fin.ext hx⟩

noncomputable def d3Perm3_equiv (k : Nat) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective _ (d3Perm3_bij k)

theorem d3RotSig_getD (c : D3CoreSig) (sh u : Nat) (hsh : sh < c.length) (hu : u < c.length) :
    (d3RotSig c sh).getD u default = c.getD ((sh + u) % c.length) default := by
  have hL : (d3RotSig c sh).length = c.length := by
    simp [d3RotSig, List.length_append, List.length_drop, List.length_take]; omega
  rw [List.getD_eq_getElem _ _ (by rw [hL]; exact hu)]
  by_cases h1 : u < c.length - sh
  · change (c.drop sh ++ c.take sh)[u]'(by simp [List.length_append, List.length_drop, List.length_take]; omega) = _
    rw [List.getElem_append_left (by simp [List.length_drop]; exact h1), List.getElem_drop,
        Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ (by omega)]
  · change (c.drop sh ++ c.take sh)[u]'(by simp [List.length_append, List.length_drop, List.length_take]; omega) = _
    rw [List.getElem_append_right (by simp [List.length_drop]; omega), List.getElem_take]
    have hM : (sh + u) % c.length = u - (c.length - sh) := by
      rw [show sh + u = (u - (c.length - sh)) + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hM, List.getD_eq_getElem _ _ (by omega)]
    congr 1; rw [List.length_drop]

theorem off_inj_mod {L p x y : Nat} (hx : x < L) (hy : y < L) (hp : p < L)
    (h : (x + L - p) % L = (y + L - p) % L) : x = y := by
  by_cases c1 : p ≤ x <;> by_cases c2 : p ≤ y
  · rw [show x + L - p = (x - p) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show y + L - p = (y - p) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show x + L - p = (x - p) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega),
        show y + L - p = (y - p) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

theorem d3_f0_consec_link {D : C30} {hd3 : deepCount D = 3} (B : D3BaseCycle D hd3)
    (flatV : Nat → List (Fin B.C.length × Nat × Fin D.m × Fin D.m))
    (hFlatL : ∀ (k : Nat) (hk : k < B.C.length), (flatV k).length = (B.st ⟨k, hk⟩).ddsF.length)
    (hItemsLen : ((List.range B.C.length).flatMap flatV).length = 4)
    (hItSub : ∀ k, k ≤ B.C.length → ((List.range k).flatMap flatV).length = ((List.range k).map fun x => (flatV x).length).sum)
    (hStepEnds : ∀ (i : Fin B.C.length) (r : Nat) (hr : r < (B.st i).ddsF.length),
      (r = 0 → (B.st i).ddsV[r]'(by rw [(B.st i).hLen]; omega) = (B.st i).vL) ∧
      (r + 1 = (B.st i).ddsF.length → (B.st i).ddsV[r + 1]'(by rw [(B.st i).hLen]; omega) = (B.st i).vR))
    (hVL_eq_vR : ∀ (i : Fin B.C.length), (B.st i).ddsF.length = 0 → (B.st i).vL = (B.st i).vR)
    (q0 q1 q2 q3 : Fin B.C.length × Nat × Fin D.m × Fin D.m)
    (hP : ∀ m (hm : m < 4),
      let q := ([q0, q1, q2, q3] : List _)[m]'(by simp; exact hm)
      ∃ hr : q.2.1 < (B.st q.1).ddsF.length,
        q.2.2.1 = (B.st q.1).ddsV[q.2.1]'(by rw [(B.st q.1).hLen]; omega) ∧
        q.2.2.2 = (B.st q.1).ddsV[q.2.1 + 1]'(by rw [(B.st q.1).hLen]; omega))
    (hConstV : ∀ (a b : Fin B.C.length),
      (∀ m < (b.val + B.C.length - (a.val + 1) % B.C.length) % B.C.length,
        (B.st ⟨(a.val + 1 + m) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0) →
      a ≠ b → (B.st a).vR = (B.st b).vL)
    (hPosOf : ∀ m (hm : m < 4),
      let q := ([q0, q1, q2, q3] : List _)[m]'(by simp; exact hm)
      m = ((List.range q.1.val).map fun x => (flatV x).length).sum + q.2.1)
    (hItSub' : ∀ (m : Nat) (hm : m < 4) (k : Nat) (hk : k < B.C.length) (r : Nat) (hr : r < (B.st ⟨k, hk⟩).ddsF.length),
      ((List.range k).map fun x => (flatV x).length).sum + r = m →
      ([q0, q1, q2, q3] : List _)[m]'(by simp; exact hm) =
        (⟨k, hk⟩, r, (B.st ⟨k, hk⟩).ddsV[r]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega),
          (B.st ⟨k, hk⟩).ddsV[r + 1]'(by rw [(B.st ⟨k, hk⟩).hLen]; omega)))
    (m : Nat) (hm : m < 4) :
    (([q0, q1, q2, q3] : List _)[m]'(by simp; exact hm)).2.2.2 =
    (([q0, q1, q2, q3] : List _)[(m + 1) % 4]'(by simp; exact Nat.mod_lt _ (by decide))).2.2.1 := by
  set a := ([q0, q1, q2, q3] : List _)[m]'(by simp; exact hm)
  set b := ([q0, q1, q2, q3] : List _)[(m + 1) % 4]'(by simp; exact Nat.mod_lt _ (by decide))
  have hpa := hP m hm; have hpb := hP ((m + 1) % 4) (Nat.mod_lt _ (by decide))
  have hposA : m = ((List.range a.1.val).map fun x => (flatV x).length).sum + a.2.1 := hPosOf m hm
  have hposB : (m + 1) % 4 = ((List.range b.1.val).map fun x => (flatV x).length).sum + b.2.1 := hPosOf ((m + 1) % 4) (Nat.mod_lt _ (by decide))
  by_cases hSame : a.1 = b.1 ∧ a.2.1 + 1 = b.2.1
  · rw [hpa.2.2, hpb.2.1]
    have hAuxV (i1 i2 : Fin B.C.length) (r1 r2 : Nat)
        (hr1 : r1 < (B.st i1).ddsV.length) (hr2 : r2 < (B.st i2).ddsV.length)
        (hi : i1 = i2) (hr : r1 = r2) :
        (B.st i1).ddsV[r1]'hr1 = (B.st i2).ddsV[r2]'hr2 := by
      subst hi; subst hr; rfl
    exact hAuxV a.1 b.1 (a.2.1 + 1) b.2.1 _ _ hSame.1 hSame.2
  · have hEndA : a.2.1 + 1 = (B.st a.1).ddsF.length := by
      by_contra hne
      have hpa1 : a.2.1 < (B.st a.1).ddsF.length := hpa.1
      have hNextLt : a.2.1 + 1 < (B.st a.1).ddsF.length := by omega
      have hEqPos : ((List.range a.1.val).map fun x => (flatV x).length).sum + (a.2.1 + 1) = m + 1 := by
        have := hposA; omega
      have hM1 : m + 1 < 4 := by
        rw [← hEqPos, ← hItemsLen, hItSub B.C.length le_rfl]
        exact step_sum_lt (fun x => (flatV x).length) B.C.length a.1.val (a.2.1 + 1) a.1.isLt (by rw [hFlatL a.1.val a.1.isLt]; exact hNextLt)
      have hB' := hItSub' (m + 1) hM1 a.1.val a.1.isLt (a.2.1 + 1) hNextLt hEqPos
      have hBEq : b = ([q0, q1, q2, q3] : List _)[m + 1]'(by simp; exact hM1) := by
        dsimp only [b]; congr 1; exact Nat.mod_eq_of_lt hM1
      rw [← hBEq] at hB'
      exact hSame ⟨(congrArg (·.1) hB').symm, (congrArg (·.2.1) hB').symm⟩
    have hBegB : b.2.1 = 0 := by
      by_contra hne
      have hpb1 : b.2.1 < (B.st b.1).ddsF.length := hpb.1
      have hPrevLt : b.2.1 - 1 < (B.st b.1).ddsF.length := by omega
      have hPosB0 : 0 < (m + 1) % 4 := by
        by_contra h0; have hm3 : m = 3 := by omega
        have hSumB : ((List.range b.1.val).map fun x => (flatV x).length).sum + b.2.1 = 0 := by rw [← hposB]; simp [hm3]
        omega
      have hEqPos : ((List.range b.1.val).map fun x => (flatV x).length).sum + (b.2.1 - 1) = m := by
        have := hposB; omega
      have hA' := hItSub' m hm b.1.val b.1.isLt (b.2.1 - 1) hPrevLt hEqPos
      change a = _ at hA'
      have hValA : a.2.1 = b.2.1 - 1 := congrArg (·.2.1) hA'
      exact hSame ⟨congrArg (·.1) hA', by omega⟩
    rw [hpa.2.2, (hStepEnds a.1 a.2.1 hpa.1).2 hEndA, hpb.2.1, (hStepEnds b.1 b.2.1 hpb.1).1 hBegB]
    by_cases hab : a.1 = b.1
    · have hWalk0 : ∀ d, (∀ j < d, (B.st ⟨(a.1.val + 1 + j) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0) →
          (B.st a.1).vR = (B.st ⟨(a.1.val + 1 + d) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).vL := by
        intro d; induction d with
        | zero =>
          intro _
          have h := B.hVRL a.1
          have hR0 : finRotate B.C.length a.1 = ⟨(a.1.val + 1 + 0) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ :=
            Fin.ext (by rw [finRotate_val, Nat.add_zero])
          rwa [hR0] at h
        | succ k ih =>
          intro hz; have h1 := ih (fun x hx => hz x (by omega))
          have h2 := hVL_eq_vR ⟨(a.1.val + 1 + k) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ (hz k (by omega))
          have h3 := B.hVRL ⟨(a.1.val + 1 + k) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩
          have hR : finRotate B.C.length ⟨(a.1.val + 1 + k) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ =
              ⟨(a.1.val + 1 + (k + 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ := Fin.ext (by rw [finRotate_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
          rw [hR] at h3; exact h1.trans (h2.trans h3)
      have hAll0 : ∀ j < B.C.length - 1, (B.st ⟨(a.1.val + 1 + j) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩).ddsF.length = 0 := by
        intro j hj; by_contra hnz
        have hneA : (a.1.val + 1 + j) % B.C.length ≠ a.1.val := fun he => by
          have hM := congrArg (fun x => (x + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length) he
          have hSub : (((a.1.val + 1 + j) % B.C.length) + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length = j :=
            add_mod_sub_cancel B.C.length_pos (by omega : j < B.C.length) (s := a.1.val + 1)
          rw [hSub] at hM
          have : (a.1.val + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length = B.C.length - 1 := by
            have haL := a.1.isLt; by_cases c : a.1.val + 1 < B.C.length
            · rw [Nat.mod_eq_of_lt c, show a.1.val + B.C.length - (a.1.val + 1) = B.C.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            · rw [show a.1.val + 1 = B.C.length by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt haL]
              have hG4 := B.hGe4; omega
          omega
        have hPos0 : 0 < (flatV ((a.1.val + 1 + j) % B.C.length)).length := by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos)]; exact Nat.pos_of_ne_zero hnz
        have hM3 : m = 3 := by
          by_contra hm3; have : (m + 1) % 4 = m + 1 := Nat.mod_eq_of_lt (by omega)
          rw [this] at hposB; rw [hab] at hposA; omega
        rw [hM3] at hposA hposB
        have h0B : ((List.range b.1.val).map fun x => (flatV x).length).sum + b.2.1 = 0 := by simpa using hposB.symm
        rw [← hab] at h0B
        have h1 := step_sum_lt (fun x => (flatV x).length) B.C.length ((a.1.val + 1 + j) % B.C.length) 0 (Nat.mod_lt _ B.C.length_pos) hPos0
        rcases lt_or_gt_of_ne hneA with hlt | hgt
        · have := step_sum_lt (fun x => (flatV x).length) a.1.val _ 0 hlt hPos0; omega
        · have := step_sum_lt (fun x => (flatV x).length) _ a.1.val a.2.1 hgt (by rw [hFlatL _ a.1.isLt]; exact hpa.1)
          have hSum4' : ((List.range B.C.length).map fun x => (flatV x).length).sum = 4 := by rw [← hItSub B.C.length le_rfl]; exact hItemsLen
          omega
      have hWrap := hWalk0 (B.C.length - 1) hAll0
      have hWrapEq : (⟨(a.1.val + 1 + (B.C.length - 1)) % B.C.length, Nat.mod_lt _ B.C.length_pos⟩ : Fin B.C.length) = a.1 :=
        Fin.ext (by change (a.1.val + 1 + (B.C.length - 1)) % B.C.length = a.1.val; rw [show a.1.val + 1 + (B.C.length - 1) = a.1.val + B.C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.1.isLt])
      rw [hWrapEq] at hWrap
      rw [← hab]; exact hWrap
    · exact hConstV a.1 b.1 (fun j hj => by
        by_contra hnz
        have hPos0 : 0 < (flatV ((a.1.val + 1 + j) % B.C.length)).length := by rw [hFlatL _ (Nat.mod_lt _ B.C.length_pos)]; exact Nat.pos_of_ne_zero hnz
        set mid := (a.1.val + 1 + j) % B.C.length
        have hMidLt : mid < B.C.length := Nat.mod_lt _ B.C.length_pos
        have hSum4' : ((List.range B.C.length).map fun x => (flatV x).length).sum = 4 := by rw [← hItSub B.C.length le_rfl]; exact hItemsLen
        have hDlt : (b.1.val + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length < B.C.length := Nat.mod_lt _ B.C.length_pos
        have hJlt : j < (b.1.val + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length := hj
        by_cases hm3 : m < 3
        · have hNextM : (m + 1) % 4 = m + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hNextM] at hposB
          have hA_lt_B : a.1.val < b.1.val := by
            by_contra hge; rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hEq | hgt
            · exact hab (Fin.ext hEq.symm)
            · have := step_sum_lt (fun x => (flatV x).length) a.1.val b.1.val b.2.1 hgt (by rw [hFlatL _ b.1.isLt]; exact hpb.1); omega
          have hDval : (b.1.val + B.C.length - (a.1.val + 1) % B.C.length) % B.C.length = b.1.val - a.1.val - 1 := by
            have haL := a.1.isLt; have hbL := b.1.isLt
            rw [Nat.mod_eq_of_lt (by omega : a.1.val + 1 < B.C.length),
                show b.1.val + B.C.length - (a.1.val + 1) = (b.1.val - a.1.val - 1) + B.C.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hMidEq : mid = a.1.val + 1 + j := Nat.mod_eq_of_lt (by omega)
          have h1 := step_sum_lt (fun x => (flatV x).length) mid a.1.val a.2.1 (by omega) (by rw [hFlatL _ a.1.isLt]; exact hpa.1)
          have h2 := step_sum_lt (fun x => (flatV x).length) b.1.val mid 0 (by omega) hPos0
          omega
        · have hM3 : m = 3 := by omega
          rw [hM3] at hposA hposB
          have h0B : ((List.range b.1.val).map fun x => (flatV x).length).sum + b.2.1 = 0 := by simpa using hposB.symm
          have hB_lt_A : b.1.val < a.1.val := by
            by_contra hge; rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hEq | hgt
            · exact hab (Fin.ext hEq)
            · have := step_sum_lt (fun x => (flatV x).length) b.1.val a.1.val a.2.1 hgt (by rw [hFlatL _ a.1.isLt]; exact hpa.1); omega
          have hNoMid : mid < b.1.val ∨ a.1.val < mid := by
            have haL := a.1.isLt; have hbL := b.1.isLt
            by_cases cA : a.1.val + 1 < B.C.length
            · rw [Nat.mod_eq_of_lt cA] at hJlt
              have hDval : (b.1.val + B.C.length - (a.1.val + 1)) % B.C.length = b.1.val + B.C.length - (a.1.val + 1) := Nat.mod_eq_of_lt (by omega)
              rw [hDval] at hJlt
              by_cases cM : a.1.val + 1 + j < B.C.length
              · exact Or.inr (by rw [show mid = a.1.val + 1 + j from Nat.mod_eq_of_lt cM]; omega)
              · exact Or.inl (by
                  have hEq : mid = a.1.val + 1 + j - B.C.length := by
                    change (a.1.val + 1 + j) % B.C.length = _
                    conv_lhs => rw [show a.1.val + 1 + j = (a.1.val + 1 + j - B.C.length) + B.C.length by omega]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega)
            · have haE : a.1.val + 1 = B.C.length := by omega
              rw [haE, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hbL] at hJlt
              exact Or.inl (by
                have hEq : mid = j := by
                  change (a.1.val + 1 + j) % B.C.length = j
                  rw [show a.1.val + 1 + j = j + B.C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega)
          rcases hNoMid with h1 | h2
          · have := step_sum_lt (fun x => (flatV x).length) b.1.val mid 0 h1 hPos0; omega
          · have := step_sum_lt (fun x => (flatV x).length) B.C.length mid 0 hMidLt hPos0
            have := step_sum_lt (fun x => (flatV x).length) mid a.1.val a.2.1 h2 (by rw [hFlatL _ a.1.isLt]; exact hpa.1)
            omega) hab

/-- Helper building a `Fin 3 ≃ DeepSites D` equivalence from 3 distinct deep sites. -/
noncomputable def mkZBij_of_card (D : C30) (hDeepCard : (DeepSites D).card = 3)
    (z0 z1 z2 : Fin D.m) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) (h02 : z0 ≠ z2)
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


end

end DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
