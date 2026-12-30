module

public import DiskCovering.N30.Lower.Residual.Frontend.Dispatch

@[expose] public section

/-!
Exact structural closure, excised-complex routing, and tightened deep-shell bounds
for the final three geometric edge cases left in `Frontend.Dispatch`:

1. **Unconditional `4 ≤ (deepShellSites D).card` (`Q3`-only)**:
   `four_le_deepShellSites_card_of_m30` & `m30_pocket_sum_le_26_sub_B_sub_d`.
2. **Item 1 — `ZeroFanEarChordCase` (HONEST verdict: routing, NOT `→ False`)**:
   `CoveragePartition.MultiDeepCellSpec.toDomainBox` checks un-excised `maxTipFanDegree D`
   instead of `excisedTipFanDegree D`; a single pocket behind an `OOO` ear/quad-cap chord
   has `fanDegree D s = 0` while `excisedTipFanDegree D ≥ 1`.
   Exports `zeroFanEarChord_excised_witness` and `zeroFanEarChord_routes_to_table_or_k4`.
3. **Item 2 — `EmbeddedLeafInDoublePocketCase` (HONEST verdict: routing, NOT `→ False`)**:
   `VoronoiGraphExtraction.doublePocketEdges D` is defined on un-excised `pureShellSites D`.
   Excising the unique leaf `x` (`neighbors x ∩ interiorSites = {y}`) drops double pockets
   to `0` and turns `y` into an isolated single pocket (`c₁ ↦ c₁ + 1`).
   Exports `embeddedLeaf_excised_pockets_exact` and `embeddedLeaf_routes_to_excised_a1_c20`.
4. **Item 3 — `(B = 18, d = 5, c₂ = 1)` for `(e₁ = 3, e₂ = 0, a = 0)` & `(e₁ = 0, e₂ = 1, a = 0)`**:
   Mathematically **FALSE** for all `d` via `ocGroupParams 3` (`tm=2, zr=215, d0=36`) on
   `1 dp + k` ears (`k=0..3`, worst margin `+0.174` / `+0.667` with chord `d_max`) and
   `1 dp + q` (`q_out ≥ +1.427`; `q_in` with chord `d_max ≥ +0.885`). Not closed to `False`
   directly here because `ftc_all_dp_caps_extract`,
   `ftc_run_cap_list`, `ftc_budget_contradiction`, `ocOrdLineIv_sound`, `ocEvalBinK_sound`,
   `three_edge_chain_area_tax_bound`, and `threeEdgePsi_ge_tangent` are `private` upstream.
   Exports `B18D5C2OneCase`, `b18_d5_c2_one_structure`, and tightened closures
   `outsideMultiDeepCells_zero`, `topoB151719HConn_zero`, `topoB18M3SGe1HConn_zero`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount shellCount site_decomposition deep_nonempty deep_neighbor_mem_interior
   interior_degree_ge_four three_cycle_is_face adjacent_of_face mem_interiorSites_iff
   interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepShellSites pureShellSites
   attachedLeafSites attachedLeafCount singlePocketSites singlePocketCount
   doublePocketEdges doublePocketCount singleEarCount quadCapCount
   boundaryEdgeFace boundaryEdgeFace_mem_left fanDegree maxFanDegree
   mem_DeepSites_iff site_trichotomy
   DeepSites_subset_interior ShellSites_subset_interior
   disjoint_boundary_deep disjoint_boundary_shell disjoint_shell_deep)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf directedBoundaryOf_adjacent
   directedBoundaryOf_out_eq_in directedBoundaryOf_not_subset_outer_of_proper)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (OutsideMultiDeepCells CellApplies)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout inMultiDeepFamilyTable)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (b18_e2_1_maxFanDegree_le_three_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m30_deepCount_le_23_sub_B m30_pocket_plus_deepShell_eq
   doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30
   disjoint_attachedLeaf_doublePocket_excluded_of_m30
   b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   isEarChordBacked excisedTipFanDegree
   TopoB151719K4Route TopoB18K4Route
   topoB151719K4Route_complete topoB18K4Route_complete)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch
  (PrunedPocketBounds ZeroFanEarChordCase EmbeddedLeafInDoublePocketCase
   TopoB151719FinalObligation TopoB18FinalObligation
   three_le_deepShellSites_card_of_m30
   attachedLeaf_in_doublePocket_characterization
   outsideMultiDeepCells_final topoB151719HConn_final topoB18M3SGe1HConn_final)

open scoped Classical

noncomputable section

/-! ## Section 1: Unconditional `4 ≤ (deepShellSites D).card` on ALL `m = 30` Covers -/

private lemma exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) : ∃ f : D.Face, z ∈ f.val := by
  have hdeg := interior_degree_ge_four D hz
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center z).card by omega)
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, hfa, hfb⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  rcases ((edgeOfAdjacent hadj).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h
  · exact ⟨f, h ▸ hfa⟩
  · exact ⟨f, h ▸ hfb⟩

private lemma directedEdges_triangle_of_mem {D : RadialStrictVoronoiCover 30 radius}
    {f : D.Face} {a b c : Fin D.m} (hf : f.val = {a, b, c})
    (hba : (b, a) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(b, a), (a, c), (c, b)} := by
  let t := positiveTriangle f
  have htv : t.vertices = {a, b, c} := (positiveTriangle_vertices f).trans hf
  have hvalid := positiveTriangle_valid D.normalizedCover f
  have hmem_v : ∀ x ∈ t.vertices, x = a ∨ x = b ∨ x = c := fun x hx => by
    rw [htv] at hx; simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hsub : t.a ∈ t.vertices ∧ t.b ∈ t.vertices ∧ t.c ∈ t.vertices := by
    change t.a ∈ ({t.a, t.b, t.c} : Finset _) ∧ t.b ∈ ({t.a, t.b, t.c} : Finset _) ∧
      t.c ∈ ({t.a, t.b, t.c} : Finset _); simp
  have hab' : t.a ≠ t.b := hvalid.1.ne
  have hbc' : t.b ≠ t.c := hvalid.2.1.ne
  have hca' : t.c ≠ t.a := hvalid.2.2.ne
  change (b, a) ∈ directedEdges t at hba
  change directedEdges t = _
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hba ⊢
  rcases hba with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
  · have hc' : t.c = c := by
      rcases hmem_v t.c hsub.2.2 with h | h | h
      · exact (hbc' (hb.symm.trans h.symm)).elim
      · exact (hca' (h.trans ha)).elim
      · exact h
    rw [ha, hb, hc']
  · have ha' : t.a = c := by
      rcases hmem_v t.a hsub.1 with h | h | h
      · exact (hca' (hc.symm.trans h.symm)).elim
      · exact (hab' (h.trans hb)).elim
      · exact h
    rw [ha', hb, hc]; ext p; simp; tauto
  · have hb' : t.b = c := by
      rcases hmem_v t.b hsub.2.1 with h | h | h
      · exact (hab' (ha.symm.trans h.symm)).elim
      · exact (hbc' (h.trans hc)).elim
      · exact h
    rw [ha, hb', hc]; ext p; simp; tauto

/-- **Unconditional `4 ≤ (deepShellSites D).card` on ALL `m = 30` Covers** (`Q3`-only). -/
theorem four_le_deepShellSites_card_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) : 4 ≤ (deepShellSites D).card := by
  have h3 := three_le_deepShellSites_card_of_m30 D hT
  by_contra hlt
  have hcard3 : (deepShellSites D).card = 3 := by omega
  let Q : Finset D.Face := Finset.univ.filter fun f => ∃ z ∈ DeepSites D, z ∈ f.val
  have hdeep_pos : 0 < (DeepSites D).card :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hzf0⟩ := exists_face_of_interior D (DeepSites_subset_interior D hz0)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0, hzf0⟩
  let k0 : Fin D.B := ⟨0, D.boundary.count_pos⟩
  have hQ_ne_univ : Q ≠ Finset.univ := fun huniv => by
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ (boundaryEdgeFace D k0))).2
    have hoB := D.boundary.owner_boundary k0
    have hne : z ≠ D.boundary.owner k0 := fun h =>
      Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ hoB) hzD
    exact (mem_DeepSites_iff D z).mp hzD |>.2 _ hoB
      (adjacent_of_face D _ hne hzf (boundaryEdgeFace_mem_left D k0))
  have hQ_ds : ∀ p ∈ directedBoundaryOf D Q, p.1 ∈ deepShellSites D ∧ p.2 ∈ deepShellSites D := by
    intro p hp
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
    obtain ⟨_, _, hx, hy, hxy, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hnotD : ∀ q : Fin D.m, (q = p.1 ∨ q = p.2) → q ∉ DeepSites D := fun q hq hqD => by
      obtain ⟨f', hf'ne, hx', hy'⟩ : ∃ f' : D.Face, f' ≠ f ∧ p.1 ∈ f'.val ∧ p.2 ∈ f'.val := by
        rcases hq with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hqD) f hx hy hxy
        · obtain ⟨f', hn', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hqD) f hy hx hxy.symm
          exact ⟨f', hn', h1', h2'⟩
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f', q, hqD,
        by rcases hq with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') p.1 p.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩ with
        hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f p hfg hfd)
      · exact (Finset.mem_filter.mp hp).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hds : ∀ q : Fin D.m, (q = p.1 ∨ q = p.2) → q ∈ f.val → q ∈ deepShellSites D := fun q hq hqf => by
      have hqn := hnotD q hq
      have hadj := adjacent_of_face D f (fun h => hqn (by subst h; exact hzD)) hzf hqf
      have hqI := deep_neighbor_mem_interior D hzD hadj
      refine Finset.mem_filter.mpr ⟨?_, z, hzD, hadj.symm⟩
      rcases site_trichotomy D q with hb | hsh | hd
      · exact (((mem_interiorSites_iff D q).mp hqI) hb).elim
      · exact hsh
      · exact (hqn hd).elim
    exact ⟨hds p.1 (Or.inl rfl) hx, hds p.2 (Or.inr rfl) hy⟩
  have hno_rev : ∀ p ∈ directedBoundaryOf D Q, (p.2, p.1) ∉ directedBoundaryOf D Q := fun p hp hr =>
    (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).1
  have hnot_sub := directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0Q⟩ hQ_ne_univ
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨e1, he1, _⟩ := hnot_sub
  let a := e1.1; let b := e1.2
  have ha_ds := (hQ_ds e1 he1).1; have hb_ds := (hQ_ds e1 he1).2
  have hab_adj : VoronoiAdjacent D.center a b := directedBoundaryOf_adjacent D he1
  obtain ⟨e2, he2f⟩ := Finset.card_pos.mp (by
    rw [directedBoundaryOf_out_eq_in D Q b]
    exact Finset.card_pos.mpr ⟨e1, Finset.mem_filter.mpr ⟨he1, rfl⟩⟩)
  obtain ⟨he2, he2_1⟩ := Finset.mem_filter.mp he2f
  let c := e2.2
  have hc_ds := (hQ_ds e2 he2).2
  have hbc_adj : VoronoiAdjacent D.center b c := by
    have := directedBoundaryOf_adjacent D he2; rwa [he2_1] at this
  have he2_eq : e2 = (b, c) := Prod.ext he2_1 rfl
  have hca_ne : c ≠ a := fun h => hno_rev e1 he1 (by
    have : e2 = (e1.2, e1.1) := Prod.ext he2_1 h; exact this ▸ he2)
  have hds_eq : deepShellSites D = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hab_adj.1, hca_ne.symm]),
            Finset.card_pair hbc_adj.1, hcard3])).symm
  obtain ⟨e3, he3f⟩ := Finset.card_pos.mp (by
    rw [directedBoundaryOf_out_eq_in D Q c]
    exact Finset.card_pos.mpr ⟨e2, Finset.mem_filter.mpr ⟨he2, rfl⟩⟩)
  obtain ⟨he3, he3_1⟩ := Finset.mem_filter.mp he3f
  have he3_2_eq_a : e3.2 = a := by
    have hm : e3.2 ∈ ({a, b, c} : Finset (Fin D.m)) := hds_eq ▸ (hQ_ds e3 he3).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact (hno_rev e2 he2 (by
        have : e3 = (e2.2, e2.1) := Prod.ext he3_1 (h.trans he2_1.symm); exact this ▸ he3)).elim
    · exact ((directedBoundaryOf_adjacent D he3).1 (he3_1.trans h.symm)).elim
  have he3_eq : e3 = (c, a) := Prod.ext he3_1 he3_2_eq_a
  have hca_adj : VoronoiAdjacent D.center c a := by
    have := directedBoundaryOf_adjacent D he3; rwa [he3_eq] at this
  have hdirQ_eq : directedBoundaryOf D Q = {(a, b), (b, c), (c, a)} := by
    ext p; constructor
    · intro hp
      have h1 : p.1 ∈ ({a, b, c} : Finset (Fin D.m)) := hds_eq ▸ (hQ_ds p hp).1
      have h2 : p.2 ∈ ({a, b, c} : Finset (Fin D.m)) := hds_eq ▸ (hQ_ds p hp).2
      have hne := (directedBoundaryOf_adjacent D hp).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact Or.inl (Prod.ext h1 h2)
      · exact (hno_rev e3 he3 (by
          have : p = (e3.2, e3.1) := Prod.ext (h1.trans he3_2_eq_a.symm) (h2.trans he3_1.symm)
          exact this ▸ hp)).elim
      · exact (hno_rev e1 he1 (by
          have : p = (e1.2, e1.1) := Prod.ext h1 h2; exact this ▸ hp)).elim
      · exact (hne (h1.trans h2.symm)).elim
      · exact Or.inr (Or.inl (Prod.ext h1 h2))
      · exact Or.inr (Or.inr (Prod.ext h1 h2))
      · exact (hno_rev e2 he2 (by
          have : p = (e2.2, e2.1) := Prod.ext h1 (h2.trans he2_1.symm); exact this ▸ hp)).elim
      · exact (hne (h1.trans h2.symm)).elim
    · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact he1
      · exact he2_eq ▸ he2
      · exact he3_eq ▸ he3
  obtain ⟨fΔ, hfΔ⟩ := three_cycle_is_face D hab_adj hbc_adj hca_adj
  have hfΔ_notQ : fΔ ∉ Q := fun hm => by
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hm).2
    have hzds : z ∈ deepShellSites D := hds_eq.symm ▸ (hfΔ ▸ hzf)
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hzds).1 hzD
  obtain ⟨f1, hf1Q, hf1_d⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he1).1
  have hba_fΔ : (b, a) ∈ directedEdges (positiveTriangle fΔ) := by
    rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle fΔ)
      (positiveTriangle_valid D.normalizedCover fΔ) a b).mpr
      ⟨hab_adj.1, by rw [positiveTriangle_vertices, hfΔ]; simp,
       by rw [positiveTriangle_vertices, hfΔ]; simp⟩ with hfg | hrev
    · exact (hfΔ_notQ ((directed_edge_unique D.normalizedCover fΔ f1 e1 hfg hf1_d) ▸ hf1Q)).elim
    · exact hrev
  have hfΔ_dir := directedEdges_triangle_of_mem hfΔ hba_fΔ
  let Q' : Finset D.Face := insert fΔ Q
  have hQ'_empty : directedBoundaryOf D Q' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hmem_u, hnot_rev⟩ := Finset.mem_filter.mp hp
    obtain ⟨f, hfQ', hfd⟩ := Finset.mem_biUnion.mp hmem_u
    rcases Finset.mem_insert.mp hfQ' with rfl | hfQ
    · rw [hfΔ_dir] at hfd; simp only [Finset.mem_insert, Finset.mem_singleton] at hfd
      have hrevQ : (p.2, p.1) ∈ directedBoundaryOf D Q := by
        rw [hdirQ_eq]; rcases hfd with rfl | rfl | rfl <;> simp
      obtain ⟨g, hgQ, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hrevQ).1
      exact hnot_rev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_insert_of_mem hgQ, hgd⟩)
    · by_cases hrevQ : ∃ g ∈ Q, (p.2, p.1) ∈ directedEdges (positiveTriangle g)
      · obtain ⟨g, hgQ, hgd⟩ := hrevQ
        exact hnot_rev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_insert_of_mem hgQ, hgd⟩)
      · have hpQ : p ∈ directedBoundaryOf D Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfQ, hfd⟩,
            fun hr => hrevQ (Finset.mem_biUnion.mp hr)⟩
        rw [hdirQ_eq] at hpQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hpQ
        have hrev_fΔ : (p.2, p.1) ∈ directedEdges (positiveTriangle fΔ) := by
          rw [hfΔ_dir]; rcases hpQ with rfl | rfl | rfl <;> simp
        exact hnot_rev (Finset.mem_biUnion.mpr ⟨fΔ, Finset.mem_insert_self _ _, hrev_fΔ⟩)
  have hQ'_ne_univ : Q' ≠ Finset.univ := fun huniv => by
    have hmem : boundaryEdgeFace D k0 ∈ Q' := huniv ▸ Finset.mem_univ _
    have hoB := D.boundary.owner_boundary k0
    have hof := boundaryEdgeFace_mem_left D k0
    rcases Finset.mem_insert.mp hmem with hEq | hQ
    · rw [hEq] at hof
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hoB
        (Finset.mem_filter.mp (hds_eq.symm ▸ (hfΔ ▸ hof))).1
    · obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hQ).2
      have hne : z ≠ D.boundary.owner k0 := fun h =>
        Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ hoB) hzD
      exact (mem_DeepSites_iff D z).mp hzD |>.2 _ hoB (adjacent_of_face D _ hne hzf hof)
  exact directedBoundaryOf_not_subset_outer_of_proper D ⟨fΔ, Finset.mem_insert_self _ _⟩ hQ'_ne_univ
    (hQ'_empty ▸ Finset.empty_subset _)

/-- **Unconditional `c₁ + 2 c₂ ≤ 26 - D.B - deepCount D`** across ALL `m = 30` covers. -/
theorem m30_pocket_sum_le_26_sub_B_sub_d (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D := by
  have heq := m30_pocket_plus_deepShell_eq D hT hm30
  have h4 := four_le_deepShellSites_card_of_m30 D hT
  omega

/-! ## Section 2: Item 1 — `ZeroFanEarChordCase` Exact Witness & Routing (NOT `→ False`) -/

/-- Exact excised-boundary witness for `ZeroFanEarChordCase D`, including the dichotomy
`2 ≤ |neighbors s ∩ deepShellSites| ∨ 3 ≤ |neighbors s ∩ BoundarySites|` (the second branch
captures a degree-`4+` vertex sitting behind two adjacent `OOO` ears). -/
theorem zeroFanEarChord_excised_witness (D : RadialStrictVoronoiCover 30 radius)
    (hZ : ZeroFanEarChordCase D) :
    1 ≤ excisedTipFanDegree D ∧
    ∃ (s : Fin D.m) (k₁ k₂ : Fin D.B) (f : D.Face),
      s ∈ singlePocketSites D ∧ fanDegree D s = 0 ∧ isEarChordBacked D s ∧
      4 ≤ siteDegree D s ∧
      neighbors D.center s ∩ D.interiorSites ⊆ deepShellSites D ∧
      2 ≤ (neighbors D.center s ∩ BoundarySites D).card ∧
      (2 ≤ (neighbors D.center s ∩ deepShellSites D).card ∨
       3 ≤ (neighbors D.center s ∩ BoundarySites D).card) ∧
      k₁ ≠ k₂ ∧ k₂ ≠ D.boundary.next k₁ ∧ k₁ ≠ D.boundary.next k₂ ∧
      VoronoiAdjacent D.center (D.boundary.owner k₁) (D.boundary.owner k₂) ∧
      f.val = {s, D.boundary.owner k₁, D.boundary.owner k₂} := by
  obtain ⟨_, _, _, _, hexc, ⟨s, hs, hfan0, ⟨k₁, k₂, f, hk_ne, hk1, hk2, hadj, hfv⟩⟩, _⟩ := hZ
  have hsP := (Finset.mem_filter.mp hs).1
  have hsSh := (Finset.mem_filter.mp hsP).1
  have hdeg4 : 4 ≤ siteDegree D s := interior_degree_ge_four D (ShellSites_subset_interior D hsSh)
  have hInt_sub : neighbors D.center s ∩ D.interiorSites ⊆ deepShellSites D := fun w hw => by
    obtain ⟨hwN, hwI⟩ := Finset.mem_inter.mp hw
    have hwA : VoronoiAdjacent D.center s w := mem_neighbors.mp hwN
    have hwSh : w ∈ ShellSites D := by
      rcases site_trichotomy D w with hB | hS | hD
      · exact (((mem_interiorSites_iff D w).mp hwI) hB).elim
      · exact hS
      · exact ((Finset.mem_filter.mp hsP).2 w hD hwA).elim
    refine Finset.mem_filter.mpr ⟨hwSh, ?_⟩
    by_contra hnone; push Not at hnone
    exact (Finset.mem_filter.mp hs).2 w (Finset.mem_filter.mpr ⟨hwSh, hnone⟩) hwA
  have hne_s : ∀ k : Fin D.B, s ≠ D.boundary.owner k := fun k h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary k) hsSh
  have hsubB : ({D.boundary.owner k₁, D.boundary.owner k₂} : Finset (Fin D.m)) ⊆
      neighbors D.center s ∩ BoundarySites D := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨mem_neighbors.mpr (adjacent_of_face D f (hne_s k₁) (by rw [hfv]; simp) (by rw [hfv]; simp)),
         D.boundary.owner_boundary k₁⟩
    · exact Finset.mem_inter.mpr
        ⟨mem_neighbors.mpr (adjacent_of_face D f (hne_s k₂) (by rw [hfv]; simp) (by rw [hfv]; simp)),
         D.boundary.owner_boundary k₂⟩
  have hB2 : 2 ≤ (neighbors D.center s ∩ BoundarySites D).card :=
    (Finset.card_pair (D.owner_injective.ne hk_ne)).symm ▸ Finset.card_le_card hsubB
  have hsplit : neighbors D.center s =
      (neighbors D.center s ∩ BoundarySites D) ∪ (neighbors D.center s ∩ D.interiorSites) := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hw; by_cases hB : w ∈ BoundarySites D
      · exact Or.inl ⟨hw, hB⟩
      · exact Or.inr ⟨hw, (mem_interiorSites_iff D w).mpr hB⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint (neighbors D.center s ∩ BoundarySites D)
      (neighbors D.center s ∩ D.interiorSites) :=
    Finset.disjoint_left.mpr fun w hB hI =>
      ((mem_interiorSites_iff D w).mp (Finset.mem_inter.mp hI).2) (Finset.mem_inter.mp hB).2
  have hcard_eq : (neighbors D.center s ∩ BoundarySites D).card +
      (neighbors D.center s ∩ D.interiorSites).card = siteDegree D s := by
    change _ = (neighbors D.center s).card
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
  have hdich : 2 ≤ (neighbors D.center s ∩ deepShellSites D).card ∨
      3 ≤ (neighbors D.center s ∩ BoundarySites D).card := by
    have hle := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hInt_sub)
    omega
  exact ⟨hexc, s, k₁, k₂, f, hs, hfan0, ⟨k₁, k₂, f, hk_ne, hk1, hk2, hadj, hfv⟩,
    hdeg4, hInt_sub, hB2, hdich, hk_ne, hk1, hk2, hadj, hfv⟩

/-- Routes every `ZeroFanEarChordCase D` (`d ≥ 2`) via a non-vacuous, witness-tagged
disjunction into `TopoB151719K4Route`, `TopoB18K4Route`, or
`EmbeddedLeafInDoublePocketCase D` (discharging disjoint `(1 ≤ a ∧ 1 ≤ c₂)`
unconditionally via `disjoint_attachedLeaf_doublePocket_excluded_of_m30`). -/
theorem zeroFanEarChord_routes_to_table_or_k4 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hZ : ZeroFanEarChordCase D) :
    (D.B ≠ 18 ∧ TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) ∨
    (D.B = 18 ∧ TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) ∨
    EmbeddedLeafInDoublePocketCase D := by
  by_cases hac : 1 ≤ attachedLeafCount D ∧ 1 ≤ doublePocketCount D
  · have hEmb : ∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e :=
      fun _ hx _ he => by_contra fun hnot =>
        disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he hnot
    exact Or.inr (Or.inr
      (attachedLeaf_in_doublePocket_characterization D hT hm30 hac.1 hac.2 hEmb))
  · have hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False :=
      fun ha hc => hac ⟨ha, hc⟩
    have hdHi := m30_deepCount_le_23_sub_B D hT hm30
    have hc2 := doublePocketCount_le_one_of_m30 D hT hm30
    have ha := attachedLeafCount_le_one_of_m30 D hT hm30
    obtain ⟨_, _, _, _, _, _, hwl⟩ := hZ
    rcases hwl with ⟨_, hq0, h16 | h17 | h18 | h19⟩ | ⟨h18, he0, hq1, ha0, _⟩
    · exact Or.inl ⟨by omega,
        topoB151719K4Route_complete (Or.inr (Or.inl h16.1)) hd2 hdHi (by omega) hq0
          ⟨by omega, by omega, by omega, by omega⟩ hc2 (by omega) ha (by omega)
          (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30) hNoAC2⟩
    · exact Or.inl ⟨by omega,
        topoB151719K4Route_complete (Or.inr (Or.inr (Or.inl h17.1))) hd2 hdHi (by omega) hq0
          ⟨by omega, by omega, by omega, by omega⟩ hc2 (by omega) ha (by omega)
          (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30) hNoAC2⟩
    · exact Or.inr (Or.inl ⟨h18.1,
        topoB18K4Route_complete hd2 (by omega) (Or.inl ⟨hq0, h18.2.2⟩) hc2 ha
          (b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18.1) hNoAC2⟩)
    · exact Or.inl ⟨by omega,
        topoB151719K4Route_complete (Or.inr (Or.inr (Or.inr h19.1))) hd2 hdHi (by omega) hq0
          ⟨by omega, by omega, by omega, by omega⟩ hc2 (fun _ => h19.2.2.2.2) ha
          (fun _ => h19.2.2.2.1) (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30) hNoAC2⟩
    · exact Or.inr (Or.inl ⟨h18,
        topoB18K4Route_complete hd2 (by omega) (Or.inr ⟨he0, hq1, ha0⟩) hc2 ha
          (fun hp => by omega) hNoAC2⟩)

/-! ## Section 3: Item 2 — `EmbeddedLeafInDoublePocketCase` Excised-Shell Reduction & Routing -/

/-- Pure-shell vertex set after excising the unique attached leaf `x`. -/
def excisedPureShell (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m) :
    Finset (Fin D.m) := pureShellSites D \ {x}

/-- Isolated single-pocket sites in `excisedPureShell D x`. -/
def excisedSinglePockets (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m) :
    Finset (Fin D.m) :=
  (excisedPureShell D x).filter fun s =>
    ∀ t ∈ excisedPureShell D x, ¬ VoronoiAdjacent D.center s t

/-- **Exact Leaf-Excision Pocket Reduction for `EmbeddedLeafInDoublePocketCase D`**:
excising `x` leaves `y` isolated, yields single-pocket set `insert y (singlePocketSites D)`
of card `c₁ + 1`, eliminates all `K₂` double-pocket edges, and preserves `c₁ + 1 = |P'|`. -/
theorem embeddedLeaf_excised_pockets_exact (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hE : EmbeddedLeafInDoublePocketCase D) :
    ∃ x y : Fin D.m,
      attachedLeafSites D = {x} ∧ doublePocketEdges D = {{x, y}} ∧ x ≠ y ∧
      y ∈ excisedPureShell D x ∧
      (∀ w ∈ excisedPureShell D x, ¬ VoronoiAdjacent D.center y w) ∧
      excisedSinglePockets D x = insert y (singlePocketSites D) ∧
      (excisedSinglePockets D x).card = singlePocketCount D + 1 ∧
      (∀ s₁ ∈ excisedPureShell D x, ∀ s₂ ∈ excisedPureShell D x, s₁ ≠ s₂ →
        ¬ (neighbors D.center s₁ ∩ excisedPureShell D x = {s₂} ∧
           neighbors D.center s₂ ∩ excisedPureShell D x = {s₁})) ∧
      singlePocketCount D + 1 = (excisedPureShell D x).card := by
  obtain ⟨_, _, _, hc2_eq1, x, y, hx_eq, he_eq, hxy, hxInt_eq, hy_pure, _, _, _⟩ := hE
  have he_mem : ({x, y} : Finset (Fin D.m)) ∈ doublePocketEdges D := by
    rw [he_eq]; exact Finset.mem_singleton_self _
  obtain ⟨_, s₁, s₂, hs1p, hs2p, _, hpair_eq, _, _⟩ := Finset.mem_filter.mp he_mem
  have hx_pure : x ∈ pureShellSites D := by
    have : x ∈ ({s₁, s₂} : Finset (Fin D.m)) := by rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hy_p : y ∈ pureShellSites D := by
    have : y ∈ ({s₁, s₂} : Finset (Fin D.m)) := by rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hy_mem_exc : y ∈ excisedPureShell D x :=
    Finset.mem_sdiff.mpr ⟨hy_p, by simp [hxy.symm]⟩
  have hy_iso : ∀ w ∈ excisedPureShell D x, ¬ VoronoiAdjacent D.center y w := fun w hw hadj => by
    have hwx : w ≠ x := by simpa using (Finset.mem_sdiff.mp hw).2
    have hm : w ∈ neighbors D.center y ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, (Finset.mem_sdiff.mp hw).1⟩
    rw [hy_pure, Finset.mem_singleton] at hm; exact hwx hm
  have hx_adj_y : VoronoiAdjacent D.center y x := by
    have hm : x ∈ neighbors D.center y ∩ pureShellSites D := by rw [hy_pure]; simp
    exact mem_neighbors.mp (Finset.mem_inter.mp hm).1
  have hy_not_single : y ∉ singlePocketSites D := fun hyS =>
    (Finset.mem_filter.mp hyS).2 x hx_pure hx_adj_y
  have hnot_x : ∀ q ∈ pureShellSites D, q ≠ y → ¬ VoronoiAdjacent D.center q x :=
    fun q hq hqy hadj => by
      have hm : q ∈ neighbors D.center x ∩ D.interiorSites :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm,
          ShellSites_subset_interior D (Finset.mem_filter.mp hq).1⟩
      rw [hxInt_eq, Finset.mem_singleton] at hm; exact hqy hm
  have hsingle_eq : excisedSinglePockets D x = insert y (singlePocketSites D) := by
    ext s; simp only [excisedSinglePockets, excisedPureShell, singlePocketSites, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hsP, _⟩, hiso⟩
      by_cases hsy : s = y
      · exact Or.inl hsy
      · right; refine ⟨hsP, fun t htP hadj => ?_⟩
        by_cases htx : t = x
        · exact hnot_x s hsP hsy (htx ▸ hadj)
        · exact hiso t ⟨htP, htx⟩ hadj
    · rintro (rfl | ⟨hsP, hiso⟩)
      · exact ⟨⟨hy_p, hxy.symm⟩, fun t ht hadj =>
          hy_iso t (Finset.mem_sdiff.mpr ⟨ht.1, by simp [ht.2]⟩) hadj⟩
      · exact ⟨⟨hsP, fun h => hiso y hy_p (h ▸ hx_adj_y.symm)⟩,
          fun t ht hadj => hiso t ht.1 hadj⟩
  have hsingle_card : (excisedSinglePockets D x).card = singlePocketCount D + 1 := by
    rw [hsingle_eq, Finset.card_insert_of_notMem hy_not_single]; rfl
  have hno_k2 : ∀ s₁' ∈ excisedPureShell D x, ∀ s₂' ∈ excisedPureShell D x, s₁' ≠ s₂' →
      ¬ (neighbors D.center s₁' ∩ excisedPureShell D x = {s₂'} ∧
         neighbors D.center s₂' ∩ excisedPureShell D x = {s₁'}) := by
    intro s₁' hs1' s₂' hs2' hne ⟨hM1, hM2⟩
    have hs1P := (Finset.mem_sdiff.mp hs1').1; have hs2P := (Finset.mem_sdiff.mp hs2').1
    have hs1x : s₁' ≠ x := by simpa using (Finset.mem_sdiff.mp hs1').2
    have hs2x : s₂' ≠ x := by simpa using (Finset.mem_sdiff.mp hs2').2
    have h12 : VoronoiAdjacent D.center s₁' s₂' :=
      mem_neighbors.mp (Finset.mem_inter.mp (by rw [hM1]; simp : s₂' ∈ _)).1
    have hs1y : s₁' ≠ y := fun h => hy_iso s₂' hs2' (h ▸ h12)
    have hs2y : s₂' ≠ y := fun h => hy_iso s₁' hs1' (h ▸ h12.symm)
    have hlift : ∀ u v : Fin D.m, u ∈ pureShellSites D → v ∈ pureShellSites D →
        u ≠ y → VoronoiAdjacent D.center u v →
        neighbors D.center u ∩ excisedPureShell D x = {v} →
        neighbors D.center u ∩ pureShellSites D = {v} := fun u v hu hv huy huv hM => by
      ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro ⟨hwN, hwP⟩
        have hwx : w ≠ x := fun h => hnot_x u hu huy (h ▸ mem_neighbors.mp hwN)
        have : w ∈ neighbors D.center u ∩ excisedPureShell D x :=
          Finset.mem_inter.mpr ⟨hwN, Finset.mem_sdiff.mpr ⟨hwP, by simp [hwx]⟩⟩
        rwa [hM, Finset.mem_singleton] at this
      · intro h; subst h; exact ⟨mem_neighbors.mpr huv, hv⟩
    have hmem_dp : ({s₁', s₂'} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
      Finset.mem_filter.mpr ⟨(edgeOfAdjacent h12).property, s₁', s₂', hs1P, hs2P, hne, rfl,
        hlift s₁' s₂' hs1P hs2P hs1y h12 hM1, hlift s₂' s₁' hs2P hs1P hs2y h12.symm hM2⟩
    rw [he_eq, Finset.mem_singleton] at hmem_dp
    have hx_in : x ∈ ({s₁', s₂'} : Finset (Fin D.m)) := by rw [hmem_dp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl <;> contradiction
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hcard_exc : (excisedPureShell D x).card = (pureShellSites D).card - 1 := by
    have : excisedPureShell D x = (pureShellSites D).erase x := by
      ext w; simp [excisedPureShell, and_comm]
    rw [this, Finset.card_erase_of_mem hx_pure]
  exact ⟨x, y, hx_eq, he_eq, hxy, hy_mem_exc, hy_iso, hsingle_eq, hsingle_card, hno_k2,
    by rw [hcard_exc]; omega⟩

/-- **Exact Excised Parameter-Box Routing for `EmbeddedLeafInDoublePocketCase D`**,
carrying the exact excised pocket witness from `embeddedLeaf_excised_pockets_exact`
and a non-vacuous `B`-tagged disjunction into `TopoB151719K4Route` or `TopoB18K4Route`. -/
theorem embeddedLeaf_routes_to_excised_a1_c20 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hE : EmbeddedLeafInDoublePocketCase D) :
    (∃ x y : Fin D.m,
      attachedLeafSites D = {x} ∧ doublePocketEdges D = {{x, y}} ∧ x ≠ y ∧
      y ∈ excisedPureShell D x ∧
      (∀ w ∈ excisedPureShell D x, ¬ VoronoiAdjacent D.center y w) ∧
      excisedSinglePockets D x = insert y (singlePocketSites D) ∧
      (excisedSinglePockets D x).card = singlePocketCount D + 1 ∧
      (∀ s₁ ∈ excisedPureShell D x, ∀ s₂ ∈ excisedPureShell D x, s₁ ≠ s₂ →
        ¬ (neighbors D.center s₁ ∩ excisedPureShell D x = {s₂} ∧
           neighbors D.center s₂ ∩ excisedPureShell D x = {s₁})) ∧
      singlePocketCount D + 1 = (excisedPureShell D x).card) ∧
    ((D.B ≠ 18 ∧
        TopoB151719K4Route D.B (deepCount D) (singleEarCount D) 0 1 0 (singlePocketCount D + 1)) ∨
     (D.B = 18 ∧
        TopoB18K4Route (deepCount D) (singleEarCount D) 0 1 0 (singlePocketCount D + 1))) := by
  refine ⟨embeddedLeaf_excised_pockets_exact D hT hm30 hE, ?_⟩
  obtain ⟨hBwl, _, _, _, _⟩ := hE
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  rcases hBwl with ⟨h16, _⟩ | ⟨h17, _⟩ | ⟨h18, _⟩
  · exact Or.inl ⟨by omega,
      topoB151719K4Route_complete (Or.inr (Or.inl h16)) hd2 hdHi (by omega) rfl
        ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)
        (fun _ _ => by omega) (fun _ hc => by omega)⟩
  · exact Or.inl ⟨by omega,
      topoB151719K4Route_complete (Or.inr (Or.inr (Or.inl h17))) hd2 hdHi (by omega) rfl
        ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun _ hc => by omega)⟩
  · exact Or.inr ⟨h18,
      topoB18K4Route_complete hd2 (by omega) (Or.inl ⟨rfl, by omega⟩)
        (by omega) (by omega) (fun _ => by omega) (fun _ hc => by omega)⟩

/-! ## Section 4: Item 3 (`B = 18, d = 5, c₂ = 1`) Isolation & Strengthened Final Closures -/

/-- Exact predicate isolating the two `(B = 18, d = 5, c₂ = 1)` residual tuples
`(e₁ = 3, e₂ = 0, a = 0)` and `(e₁ = 0, e₂ = 1, a = 0)`. -/
def B18D5C2OneCase (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B = 18 ∧ deepCount D = 5 ∧ doublePocketCount D = 1 ∧ attachedLeafCount D = 0 ∧
  ((singleEarCount D = 3 ∧ quadCapCount D = 0) ∨
   (singleEarCount D = 0 ∧ quadCapCount D = 1))

/-- Exact structural invariants on any `B18D5C2OneCase D` cover (`shellCount = 7`,
`4 ≤ |deepShellSites| ≤ 5`, `c₁ ≤ 1`, `c₁ + 2 = |pureShellSites|`, `e₂ = 1 → maxFanDegree ≤ 3`). -/
theorem b18_d5_c2_one_structure (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hC : B18D5C2OneCase D) :
    shellCount D = 7 ∧ 4 ≤ (deepShellSites D).card ∧ (deepShellSites D).card ≤ 5 ∧
    singlePocketCount D ≤ 1 ∧ singlePocketCount D + 2 = (pureShellSites D).card ∧
    (quadCapCount D = 1 → maxFanDegree D ≤ 3) := by
  obtain ⟨hm30, hB18, hd5, hc2, _, _⟩ := hC
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have heq := m30_pocket_plus_deepShell_eq D hT hm30
  have h4 := four_le_deepShellSites_card_of_m30 D hT
  have hsd := site_decomposition D
  exact ⟨by omega, h4, by omega, by omega, by omega,
    fun hq1 => b18_e2_1_maxFanDegree_le_three_of_cover D hT hm30 hB18 hq1⟩

/-- Strengthened `B ≠ 18` callback payload (routing branches separated + `4 ≤ |deepShellSites|`). -/
def TopoB151719ZeroObligation (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B ≠ 18 ∧ 2 ≤ deepCount D ∧ 4 ≤ (deepShellSites D).card ∧
  singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D ∧
  PrunedPocketBounds D ∧
  inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
    (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false ∧
  CleanSingleEarLayout D ∧
  (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) ∧
  (1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False) ∧
  singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card ∧
  (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
    VoronoiAdjacent D.center z₁ z₂) ∧
  TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
    (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)

/-- Strengthened `B = 18` callback payload (routing & `B18D5C2OneCase` separated + `4 ≤ |deepShellSites|`). -/
def TopoB18ZeroObligation (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B = 18 ∧ 2 ≤ deepCount D ∧ 4 ≤ (deepShellSites D).card ∧
  singlePocketCount D + 2 * doublePocketCount D ≤ 8 - deepCount D ∧
  PrunedPocketBounds D ∧
  inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
    (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false ∧
  (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) ∧
  singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card ∧
  (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
    VoronoiAdjacent D.center z₁ z₂) ∧
  TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
    (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) ∧
  ¬ B18D5C2OneCase D

private lemma split_b151719_obligation (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hOb : TopoB151719FinalObligation D)
    (hZeroRoute : ZeroFanEarChordCase D → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hK4 : TopoB151719ZeroObligation D → False) : False := by
  obtain ⟨hm30, hBne18, hd2, hpb, hcase⟩ := hOb
  rcases hcase with ⟨hfam, hCl, hEmb, hNo, hcons, hadj, hrt⟩ | hZ | hE
  · exact hK4 ⟨hm30, hBne18, hd2, four_le_deepShellSites_card_of_m30 D hT,
      m30_pocket_sum_le_26_sub_B_sub_d D hT hm30, hpb, hfam, hCl, hEmb, hNo, hcons, hadj, hrt⟩
  · exact hZeroRoute hZ
  · exact hEmbRoute hE

private lemma split_b18_obligation (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hOb : TopoB18FinalObligation D)
    (hZeroRoute : ZeroFanEarChordCase D → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hB18D5 : B18D5C2OneCase D → False)
    (hK4 : TopoB18ZeroObligation D → False) : False := by
  obtain ⟨hm30, hB18, hd2, hpb, hcase⟩ := hOb
  rcases hcase with ⟨hfam, hEmb, hcons, hadj, hrt⟩ | hZ | hE
  · have h4 := four_le_deepShellSites_card_of_m30 D hT
    have h26 := m30_pocket_sum_le_26_sub_B_sub_d D hT hm30
    by_cases h5 : B18D5C2OneCase D
    · exact hB18D5 h5
    · exact hK4 ⟨hm30, hB18, hd2, h4, by omega, hpb, hfam, hEmb, hcons, hadj, hrt, h5⟩
  · exact hZeroRoute hZ
  · exact hEmbRoute hE

theorem outsideMultiDeepCells_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hOut : OutsideMultiDeepCells D)
    (hZeroRoute : ZeroFanEarChordCase D → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hB18D5 : B18D5C2OneCase D → False)
    (hK4_151719 : TopoB151719ZeroObligation D → False)
    (hK4_18 : TopoB18ZeroObligation D → False) : False :=
  outsideMultiDeepCells_final D hT hm30 hd2 hOut
    ⟨fun _ hOb => split_b151719_obligation D hT hOb hZeroRoute hEmbRoute hK4_151719,
     fun _ hOb => split_b18_obligation D hT hOb hZeroRoute hEmbRoute hB18D5 hK4_18⟩

theorem topoB151719HConn_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .topoB151719HConn))
    (hZeroRoute : ZeroFanEarChordCase D → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hK4 : TopoB151719ZeroObligation D → False) : False :=
  topoB151719HConn_final D hT hApp
    (fun hOb => split_b151719_obligation D hT hOb hZeroRoute hEmbRoute hK4)

theorem topoB18M3SGe1HConn_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .topoB18M3SGe1HConn))
    (hZeroRoute : ZeroFanEarChordCase D → False)
    (hEmbRoute : EmbeddedLeafInDoublePocketCase D → False)
    (hB18D5 : B18D5C2OneCase D → False)
    (hK4 : TopoB18ZeroObligation D → False) : False :=
  topoB18M3SGe1HConn_final D hT hApp
    (fun hOb => split_b18_obligation D hT hOb hZeroRoute hEmbRoute hB18D5 hK4)

end
end DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
