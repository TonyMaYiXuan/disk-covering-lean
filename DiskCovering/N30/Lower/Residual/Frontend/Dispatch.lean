module

public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable

@[expose] public section

/-!
Final frontend assembly and tail pruning for `N = 30` directly on any strict
competitor `D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`.

Contents:
1. **Unconditional `deepShellSites` Lower Bounds & Tightened `c₁ + 2 c₂` Caps**:
   - `three_le_deepShellSites_card_of_m30` (`3 ≤ |deepShellSites D|` for all `m = 30`),
   - `deepShellSites_card_ge_deg_sum_sub_four_of_d2` (`d = 2 → deg z₁ + deg z₂ ≤ |deepShellSites D| + 4`),
   - `four_le_deepShellSites_card_of_d2` (`d = 2 → 4 ≤ |deepShellSites D|`),
   - `six_le_deepShellSites_card_of_tight_ear_d2` (tight `(B, e₁)` rows at `d = 2 → 6 ≤ |deepShellSites D|`),
   - `m30_pocket_sum_le_27_sub_B_sub_d`, `m30_d2_pocket_sum_le_24_sub_B`,
     `m30_tight_ear_d2_pocket_sum_le_22_sub_B`.
2. **Unconditional Pruning & Exact Characterizations of `hZeroFan` and `hNoAC2`**:
   - `zeroFan_b15_excluded`: `B = 15, 0 < c₁ ≤ e₁ + e₂ → False` (unconditional),
   - `zeroFan_earChordBacked_characterization`: isolates the exact non-frontend
     `B ∈ {16..19}, 1 ≤ e₁ + e₂, 0 < c₁ ≤ e₁ + e₂, 1 ≤ excisedTipFanDegree D`
     ear-chord-backed covers (where `CoveragePartition.C1Bucket` checked un-excised
     `maxTipFanDegree` rather than `excisedTipFanDegree`),
   - `attachedLeaf_not_in_doublePocketEdge_of_non_embedded_case`: unconditionally
     excludes `B ∈ {15, 19}`, `(B ∈ {16, 18} ∧ 1 ≤ e₁)`, and `(B = 18 ∧ 1 ≤ e₂)`,
   - `attachedLeaf_in_doublePocket_characterization`: isolates the exact `3`
     definition-overlap cases (`(B = 16, e₁ = 0)`, `(B = 17, e₁ ≤ 2)`, `(B = 18, e₁ = 0)`
     with `e₂ = 0, a = 1, c₂ = 1` and a unique embedded leaf edge `{x, y}`).
3. **Pruned Route Predicates & Consolidated Final Closures**:
   - `TightEarB`, `TailK4Route151719`, `TailK4Route18`, `TailCallback151719`,
     `TailCallback18`, `TailCallbackAll`,
   - `outsideMultiDeepCells_final`, `topoB151719HConn_final`, `topoB18M3SGe1HConn_final`
     each taking a single unified tail callback carrying only truly surviving legal tuples
     after applying every unconditional Euler, `deepShellSites`, `deep_star_no_deg4`,
     `OOO`, leaf, and double-pocket bound.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.Dispatch

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outerEdges edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount deep_nonempty deep_neighbor_mem_interior interior_degree_ge_four
   three_cycle_is_face adjacent_of_face mem_interiorSites_iff
   interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepShellSites pureShellSites
   attachedLeafSites attachedLeafCount singlePocketSites singlePocketCount
   doublePocketEdges doublePocketCount singleEarCount quadCapCount
   boundaryEdgeFace boundaryEdgeFace_mem_left fanDegree
   mem_DeepSites_iff mem_BoundarySites_iff site_trichotomy
   DeepSites_subset_interior ShellSites_subset_interior
   disjoint_boundary_deep disjoint_boundary_shell disjoint_shell_deep)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf directedBoundaryOf_adjacent
   directedBoundaryOf_out_eq_in directedBoundaryOf_not_subset_outer_of_proper)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (maxTipFanDegree OutsideMultiDeepCells CellApplies)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout inMultiDeepFamilyTable deep_star_no_deg4_for_tight_ear_rows)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (ooo_whitelist_all_B_of_cover b18_e2_1_a_1_closed d2_deepSites_adjacent_of_cover
   pureShell_pocket_conservation_of_cover b15_doublePocketCount_eq_zero_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m30_deepCount_le_23_sub_B b15_deepCount_le_seven m30_pocket_plus_deepShell_eq
   doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30
   b15_attachedLeafCount_eq_zero_of_cover b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover b19_attachedLeafCount_eq_zero_of_cover
   b19_doublePocketCount_eq_zero_of_cover
   isEarChordBacked excisedTipFanDegree excisedTipFanDegree_pos_of_cover
   TopoB151719K4Route TopoB18K4Route
   outsideMultiDeepCells_tail_closed topoB151719HConn_tail_closed topoB18M3SGe1HConn_tail_closed)

open scoped Classical

noncomputable section

/-! ## Section 1: Unconditional `deepShellSites` Lower Bounds & Pocket Caps -/

/-- The six tight `(B, e₁)` clean-layout rows where `deep_star_no_deg4_for_tight_ear_rows`
rules out degree-`4` deep sites unconditionally on `m = 30`. -/
def TightEarPair (B e1 e2 : ℕ) : Prop :=
  e2 = 0 ∧
  ((B = 16 ∧ e1 = 1) ∨ (B = 17 ∧ e1 = 2) ∨ (B = 18 ∧ e1 = 2) ∨
   (B = 18 ∧ e1 = 3) ∨ (B = 19 ∧ e1 = 1) ∨ (B = 19 ∧ e1 = 2))

private lemma exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) : ∃ f : D.Face, z ∈ f.val := by
  have hdeg := interior_degree_ge_four D hz
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center z).card by omega)
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, hfa, hfb⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  have hm : z ∈ (edgeOfAdjacent hadj).val := by simp [edgeOfAdjacent]
  rcases ((edgeOfAdjacent hadj).mem_iff z).mp hm with h | h
  · exact ⟨f, h ▸ hfa⟩
  · exact ⟨f, h ▸ hfb⟩

/-- **Unconditional `3 ≤ (deepShellSites D).card` on ALL `m = 30` Covers**:
the deep-incident face region `Q` is nonempty and proper, so `directedBoundaryOf D Q`
contains a non-outer edge `(u, v)` inside `deepShellSites D` and by flow balance a
second outgoing edge `(v, w)` with `w ≠ u, v`. -/
theorem three_le_deepShellSites_card_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    3 ≤ (deepShellSites D).card := by
  let Q : Finset D.Face := Finset.univ.filter fun f => ∃ z ∈ DeepSites D, z ∈ f.val
  have hdeep_pos : 0 < (DeepSites D).card :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hzf0⟩ := exists_face_of_interior D (DeepSites_subset_interior D hz0)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0, hzf0⟩
  let k0 : Fin D.B := ⟨0, D.boundary.count_pos⟩
  have hQ_ne_univ : Q ≠ Finset.univ := fun huniv => by
    have hmem : boundaryEdgeFace D k0 ∈ Q := huniv ▸ Finset.mem_univ _
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hmem).2
    have hoB : D.boundary.owner k0 ∈ BoundarySites D := D.boundary.owner_boundary k0
    have hof : D.boundary.owner k0 ∈ (boundaryEdgeFace D k0).val := boundaryEdgeFace_mem_left D k0
    have hne : z ≠ D.boundary.owner k0 := fun h =>
      Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ hoB) hzD
    exact (mem_DeepSites_iff D z).mp hzD |>.2 _ hoB (adjacent_of_face D _ hne hzf hof)
  have hnot_sub := directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0Q⟩ hQ_ne_univ
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨e, he, _⟩ := hnot_sub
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
      have hf'Q : f' ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ f', q, hqD, by rcases hq with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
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
  have ⟨hu_ds, hv_ds⟩ := hQ_ds e he
  have huv : e.1 ≠ e.2 := (directedBoundaryOf_adjacent D he).1
  have hno_rev : (e.2, e.1) ∉ directedBoundaryOf D Q := fun hr =>
    (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hr).1
  have hin_pos : 0 < ((directedBoundaryOf D Q).filter fun p => p.2 = e.2).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hout_pos : 0 < ((directedBoundaryOf D Q).filter fun p => p.1 = e.2).card := by
    rw [directedBoundaryOf_out_eq_in D Q e.2]; exact hin_pos
  obtain ⟨e2, he2f⟩ := Finset.card_pos.mp hout_pos
  obtain ⟨he2, he2_1⟩ := Finset.mem_filter.mp he2f
  have hw_ds : e2.2 ∈ deepShellSites D := (hQ_ds e2 he2).2
  have hvw : e.2 ≠ e2.2 := by rw [← he2_1]; exact (directedBoundaryOf_adjacent D he2).1
  have huw : e.1 ≠ e2.2 := fun heq => hno_rev (by
    have hpair : e2 = (e.2, e.1) := Prod.ext he2_1 heq.symm
    exact hpair ▸ he2)
  have hsub : ({e.1, e.2, e2.2} : Finset (Fin D.m)) ⊆ deepShellSites D := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcard3 : ({e.1, e.2, e2.2} : Finset (Fin D.m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  exact hcard3 ▸ Finset.card_le_card hsub

/-- **Exact `d = 2` Deep-Shell Cardinality Bound From `Q3`**:
`siteDegree D z₁ + siteDegree D z₂ ≤ (deepShellSites D).card + 4` for the two adjacent
deep sites `z₁ ≠ z₂`. -/
theorem deepShellSites_card_ge_deg_sum_sub_four_of_d2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    ∃ z₁ ∈ DeepSites D, ∃ z₂ ∈ DeepSites D, z₁ ≠ z₂ ∧
      siteDegree D z₁ + siteDegree D z₂ ≤ (deepShellSites D).card + 4 := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ :=
    Finset.one_lt_card.mp (show 1 < (DeepSites D).card by change 1 < deepCount D; omega)
  have hDeep_eq : DeepSites D = {z₁, z₂} :=
    (Finset.eq_of_subset_of_card_le (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hne]; change deepCount D ≤ 2; omega)).symm
  have hadj := d2_deepSites_adjacent_of_cover D hT hm30 hd2 hz₁ hz₂ hne
  let A : Finset (Fin D.m) := (neighbors D.center z₁).erase z₂
  let B' : Finset (Fin D.m) := (neighbors D.center z₂).erase z₁
  have hsub_ds : ∀ (a b : Fin D.m), a ∈ DeepSites D → b ∈ DeepSites D →
      DeepSites D = {a, b} → (neighbors D.center a).erase b ⊆ deepShellSites D :=
    fun a b ha _ hEq w hw => by
      have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
      have hwA := mem_neighbors.mp (Finset.mem_erase.mp hw).2
      have hwI := deep_neighbor_mem_interior D ha hwA
      have hwSh : w ∈ ShellSites D := by
        rcases site_trichotomy D w with hB | hSh | hD
        · exact (((mem_interiorSites_iff D w).mp hwI) hB).elim
        · exact hSh
        · rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl
          · exact (hwA.1 rfl).elim
          · exact (hwb rfl).elim
      exact Finset.mem_filter.mpr ⟨hwSh, a, ha, hwA.symm⟩
  have hA_sub : A ⊆ deepShellSites D := hsub_ds z₁ z₂ hz₁ hz₂ hDeep_eq
  have hB_sub : B' ⊆ deepShellSites D :=
    hsub_ds z₂ z₁ hz₂ hz₁ (by rw [hDeep_eq, Finset.pair_comm])
  have hA_card : A.card = siteDegree D z₁ - 1 :=
    Finset.card_erase_of_mem (mem_neighbors.mpr hadj)
  have hB_card : B'.card = siteDegree D z₂ - 1 :=
    Finset.card_erase_of_mem (mem_neighbors.mpr hadj.symm)
  have hface_pair : ∀ (p : Fin D.m × Fin D.m) (w : Fin D.m),
      w ∈ A ∩ B' → p = (z₁, z₂) ∨ p = (z₂, z₁) →
      ∃ f : D.Face, f.val = {z₁, z₂, w} := fun _ w hw _ => by
    have h1 := mem_neighbors.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hw).1).2
    have h2 := mem_neighbors.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hw).2).2
    exact three_cycle_is_face D hadj h2 h1.symm
  have hAB_le2 : (A ∩ B').card ≤ 2 := by
    let F_inc : Finset D.Face := Finset.univ.filter fun f => z₁ ∈ f.val ∧ z₂ ∈ f.val
    have hF_le2 : F_inc.card ≤ 2 := by
      let F1 := F_inc.filter fun f => (z₁, z₂) ∈ directedEdges (positiveTriangle f)
      let F2 := F_inc.filter fun f => (z₂, z₁) ∈ directedEdges (positiveTriangle f)
      have hcov : F_inc ⊆ F1 ∪ F2 := fun f hf => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hf
        rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
          (positiveTriangle_valid D.normalizedCover f) z₁ z₂).mpr
          ⟨hne, (positiveTriangle_vertices f).symm ▸ h1, (positiveTriangle_vertices f).symm ▸ h2⟩ with
          hd | hr
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hr⟩)
      have hc1 : F1.card ≤ 1 := Finset.card_le_one.mpr fun f hf g hg =>
        directed_edge_unique D.normalizedCover f g (z₁, z₂)
          (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
      have hc2 : F2.card ≤ 1 := Finset.card_le_one.mpr fun f hf g hg =>
        directed_edge_unique D.normalizedCover f g (z₂, z₁)
          (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
      have := Finset.card_le_card hcov
      have := Finset.card_union_le F1 F2
      omega
    have hmap : ∀ w ∈ A ∩ B', ∃ f ∈ F_inc, f.val = {z₁, z₂, w} := fun w hw => by
      obtain ⟨f, hfv⟩ := hface_pair (z₁, z₂) w hw (Or.inl rfl)
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rw [hfv]; simp, by rw [hfv]; simp⟩, hfv⟩
    have hinj : (A ∩ B').card ≤ F_inc.card := by
      let φ : Fin D.m → Finset (Fin D.m) := fun w => {z₁, z₂, w}
      have hφ_inj : Set.InjOn φ ↑(A ∩ B') := fun w₁ hw₁ w₂ _ heq => by
        have hw₁' : w₁ ∈ A ∩ B' := Finset.mem_coe.mp hw₁
        have hw1_ne1 : w₁ ≠ z₁ := (mem_neighbors.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hw₁').1).2).1.symm
        have hw1_ne2 : w₁ ≠ z₂ := (Finset.mem_erase.mp (Finset.mem_inter.mp hw₁').1).1
        have hm : w₁ ∈ ({z₁, z₂, w₂} : Finset (Fin D.m)) := by change w₁ ∈ φ w₂; rw [← heq]; simp [φ]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | h
        · exact (hw1_ne1 rfl).elim
        · exact (hw1_ne2 rfl).elim
        · exact h
      have hsubI : (A ∩ B').image φ ⊆ F_inc.image Subtype.val := fun s hs => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨f, hf, hfv⟩ := hmap w hw
        exact Finset.mem_image.mpr ⟨f, hf, hfv⟩
      calc (A ∩ B').card = ((A ∩ B').image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ (F_inc.image Subtype.val).card := Finset.card_le_card hsubI
        _ ≤ F_inc.card := Finset.card_image_le
    exact hinj.trans hF_le2
  have hunion := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  have hiu := Finset.card_union_add_card_inter A B'
  have hd1 := interior_degree_ge_four D (DeepSites_subset_interior D hz₁)
  have hd2' := interior_degree_ge_four D (DeepSites_subset_interior D hz₂)
  exact ⟨z₁, hz₁, z₂, hz₂, hne, by change 4 ≤ siteDegree D z₁ at hd1; change 4 ≤ siteDegree D z₂ at hd2'; omega⟩

/-- **Unconditional `d = 2 → 4 ≤ (deepShellSites D).card`** on `m = 30`. -/
theorem four_le_deepShellSites_card_of_d2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    4 ≤ (deepShellSites D).card := by
  obtain ⟨z₁, hz₁, z₂, hz₂, _, hsum⟩ := deepShellSites_card_ge_deg_sum_sub_four_of_d2 D hT hm30 hd2
  have hd1 := interior_degree_ge_four D (DeepSites_subset_interior D hz₁)
  have hd2' := interior_degree_ge_four D (DeepSites_subset_interior D hz₂)
  change 4 ≤ siteDegree D z₁ at hd1; change 4 ≤ siteDegree D z₂ at hd2'; omega

/-- **Unconditional Tight-Ear `d = 2 → 6 ≤ (deepShellSites D).card`** on `m = 30`
(`(B, e₁) ∈ {(16, 1), (17, 2), (18, 2), (18, 3), (19, 1), (19, 2)}`, `e₂ = 0`, clean layout). -/
theorem six_le_deepShellSites_card_of_tight_ear_d2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (hCl : CleanSingleEarLayout D) (ht : TightEarPair D.B (singleEarCount D) (quadCapCount D)) :
    6 ≤ (deepShellSites D).card := by
  obtain ⟨z₁, hz₁, z₂, hz₂, _, hsum⟩ := deepShellSites_card_ge_deg_sum_sub_four_of_d2 D hT hm30 hd2
  have hnd4 := deep_star_no_deg4_for_tight_ear_rows D hT hm30 hCl ht.2
  have hd1 := interior_degree_ge_four D (DeepSites_subset_interior D hz₁)
  have hd2' := interior_degree_ge_four D (DeepSites_subset_interior D hz₂)
  have hne1 := hnd4 z₁ hz₁; have hne2 := hnd4 z₂ hz₂
  change 4 ≤ siteDegree D z₁ at hd1; change 4 ≤ siteDegree D z₂ at hd2'; omega

/-- **Unconditional `c₁ + 2 c₂ ≤ 27 - D.B - deepCount D`** across ALL `m = 30` covers. -/
theorem m30_pocket_sum_le_27_sub_B_sub_d (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    singlePocketCount D + 2 * doublePocketCount D ≤ 27 - D.B - deepCount D := by
  have heq := m30_pocket_plus_deepShell_eq D hT hm30
  have h3 := three_le_deepShellSites_card_of_m30 D hT
  omega

/-- **Unconditional `d = 2 → c₁ + 2 c₂ ≤ 24 - D.B`** across ALL `m = 30` covers. -/
theorem m30_d2_pocket_sum_le_24_sub_B (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    singlePocketCount D + 2 * doublePocketCount D ≤ 24 - D.B := by
  have heq := m30_pocket_plus_deepShell_eq D hT hm30
  have h4 := four_le_deepShellSites_card_of_d2 D hT hm30 hd2
  omega

/-- **Unconditional Tight-Ear `d = 2 → c₁ + 2 c₂ ≤ 22 - D.B`** on `m = 30`. -/
theorem m30_tight_ear_d2_pocket_sum_le_22_sub_B (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (hCl : CleanSingleEarLayout D) (ht : TightEarPair D.B (singleEarCount D) (quadCapCount D)) :
    singlePocketCount D + 2 * doublePocketCount D ≤ 22 - D.B := by
  have heq := m30_pocket_plus_deepShell_eq D hT hm30
  have h6 := six_le_deepShellSites_card_of_tight_ear_d2 D hT hm30 hd2 hCl ht
  omega

/-! ## Section 2: Unconditional Pruning for `hZeroFan` and `hNoAC2` -/

/-- **Unconditional `B = 15` Exclusion of Zero-Fan Ear-Backed Single Pockets**. -/
theorem zeroFan_b15_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15)
    (hc1 : 0 < singlePocketCount D)
    (hle : singlePocketCount D ≤ singleEarCount D + quadCapCount D) : False := by
  rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq0, hB⟩ | ⟨h18, _⟩
  · rcases hB with ⟨_, he0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · omega

/-- Exact surviving non-frontend characterization of a zero-fan ear-chord-backed
single-pocket cover (`B ∈ {16..19}`, `1 ≤ e₁ + e₂`, `1 ≤ excisedTipFanDegree D`). -/
def ZeroFanEarChordCase (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  (D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19) ∧
  0 < singlePocketCount D ∧
  singlePocketCount D ≤ singleEarCount D + quadCapCount D ∧
  1 ≤ singleEarCount D + quadCapCount D ∧
  1 ≤ excisedTipFanDegree D ∧
  (∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) ∧
  ((CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧
      ((D.B = 16 ∧ singleEarCount D = 1 ∧ singlePocketCount D = 1) ∨
       (D.B = 17 ∧ 1 ≤ singleEarCount D ∧ singleEarCount D ≤ 2) ∨
       (D.B = 18 ∧ 1 ≤ singleEarCount D ∧ singleEarCount D ≤ 3) ∨
       (D.B = 19 ∧ 1 ≤ singleEarCount D ∧ singleEarCount D ≤ 2 ∧
        attachedLeafCount D = 0 ∧ doublePocketCount D = 0))) ∨
   (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1 ∧
      attachedLeafCount D = 0 ∧ singlePocketCount D = 1))

theorem zeroFan_earChordBacked_characterization (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hc1 : 0 < singlePocketCount D)
    (hle : singlePocketCount D ≤ singleEarCount D + quadCapCount D)
    (hex : ∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) :
    ZeroFanEarChordCase D := by
  have hexc := excisedTipFanDegree_pos_of_cover D hT hm30 hc1
  rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, hq0, hB⟩ | ⟨h18, he0, hq1⟩
  · rcases hB with ⟨h15, he0⟩ | ⟨h16, he1⟩ | ⟨h17, he2⟩ | ⟨h18, he3⟩ | ⟨h19, he2⟩
    · exact (zeroFan_b15_excluded D hT hm30 h15 hc1 hle).elim
    · exact ⟨Or.inl h16, hc1, hle, by omega, hexc, hex,
        Or.inl ⟨hCl, hq0, Or.inl ⟨h16, by omega, by omega⟩⟩⟩
    · exact ⟨Or.inr (Or.inl h17), hc1, hle, by omega, hexc, hex,
        Or.inl ⟨hCl, hq0, Or.inr (Or.inl ⟨h17, by omega, he2⟩)⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h18)), hc1, hle, by omega, hexc, hex,
        Or.inl ⟨hCl, hq0, Or.inr (Or.inr (Or.inl ⟨h18, by omega, he3⟩))⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inr h19)), hc1, hle, by omega, hexc, hex,
        Or.inl ⟨hCl, hq0, Or.inr (Or.inr (Or.inr ⟨h19, by omega, he2,
          b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19,
          b19_doublePocketCount_eq_zero_of_cover D hT hm30 h19⟩))⟩⟩
  · have ha0 : attachedLeafCount D = 0 := by
      by_contra hne; exact b18_e2_1_a_1_closed D hT (by omega) (by omega)
    exact ⟨Or.inr (Or.inr (Or.inl h18)), hc1, hle, by omega, hexc, hex,
      Or.inr ⟨h18, he0, hq1, ha0, by omega⟩⟩

/-- Exact surviving definition-overlap case where `VoronoiGraphExtraction.attachedLeafSites`
intersects a unique `doublePocketEdges` pair `{x, y}` on `B ∈ {16, 17, 18}`. -/
def EmbeddedLeafInDoublePocketCase (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  ((D.B = 16 ∧ singleEarCount D = 0) ∨
   (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
   (D.B = 18 ∧ singleEarCount D = 0)) ∧
  quadCapCount D = 0 ∧
  attachedLeafCount D = 1 ∧
  doublePocketCount D = 1 ∧
  ∃ x y : Fin D.m,
    attachedLeafSites D = {x} ∧
    doublePocketEdges D = {{x, y}} ∧
    x ≠ y ∧
    neighbors D.center x ∩ D.interiorSites = {y} ∧
    neighbors D.center y ∩ pureShellSites D = {x} ∧
    1 ≤ fanDegree D x ∧
    4 ≤ siteDegree D x ∧
    3 ≤ (neighbors D.center x ∩ BoundarySites D).card

/-- **Exact Unconditional Reduction of `hNoAC2`**:
rules out `B ∈ {15, 19}`, `(B ∈ {16, 18} ∧ 1 ≤ e₁)`, and `(B = 18 ∧ 1 ≤ e₂)` completely,
leaving only a single unique embedded leaf-end `{x, y}` inside a `c₂ = 1` double pocket. -/
theorem attachedLeaf_in_doublePocket_characterization (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (ha1 : 1 ≤ attachedLeafCount D) (hc2 : 1 ≤ doublePocketCount D)
    (hEmb : ∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) :
    EmbeddedLeafInDoublePocketCase D := by
  have ha_le1 := attachedLeafCount_le_one_of_m30 D hT hm30
  have hc2_le1 := doublePocketCount_le_one_of_m30 D hT hm30
  have ha_eq1 : attachedLeafCount D = 1 := by omega
  have hc2_eq1 : doublePocketCount D = 1 := by omega
  have hBwl :
      ((D.B = 16 ∧ singleEarCount D = 0) ∨
       (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
       (D.B = 18 ∧ singleEarCount D = 0)) ∧ quadCapCount D = 0 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq0, hB⟩ | ⟨h18, _, hq1⟩
    · refine ⟨?_, hq0⟩
      rcases hB with ⟨h15, _⟩ | ⟨h16, he1⟩ | ⟨h17, he2⟩ | ⟨h18, he3⟩ | ⟨h19, _⟩
      · have := b15_attachedLeafCount_eq_zero_of_cover D hT hm30 h15; omega
      · by_cases hp : 1 ≤ singleEarCount D
        · have := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h16 hp; omega
        · exact Or.inl ⟨h16, by omega⟩
      · exact Or.inr (Or.inl ⟨h17, he2⟩)
      · by_cases hp : 1 ≤ singleEarCount D
        · have := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 hp; omega
        · exact Or.inr (Or.inr ⟨h18, by omega⟩)
      · have := b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19; omega
    · exact (b18_e2_1_a_1_closed D hT (by omega) ha1).elim
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp ha_eq1
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hc2_eq1
  have hx : x ∈ attachedLeafSites D := hx_eq ▸ Finset.mem_singleton_self x
  have he : e ∈ doublePocketEdges D := he_eq ▸ Finset.mem_singleton_self e
  have hxe : x ∈ e := hEmb x hx e he
  obtain ⟨_, s₁, s₂, _, _, hsne, rfl, hN1, hN2⟩ := Finset.mem_filter.mp he
  have hpair : ∃ y : Fin D.m, ({s₁, s₂} : Finset (Fin D.m)) = {x, y} ∧ x ≠ y ∧
      neighbors D.center y ∩ pureShellSites D = {x} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact ⟨s₂, rfl, hsne, hN2⟩
    · exact ⟨s₁, Finset.pair_comm s₁ x, hsne.symm, hN1⟩
  obtain ⟨y, he_pair, hxy, hy_pure⟩ := hpair
  have hy_int : y ∈ D.interiorSites := by
    have hy_in : y ∈ ({s₁, s₂} : Finset (Fin D.m)) := by rw [he_pair]; simp
    obtain ⟨_, s1', s2', hs1p, hs2p, _, hEq', _, _⟩ := Finset.mem_filter.mp he
    rw [hEq', Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl
    · exact ShellSites_subset_interior D (Finset.mem_filter.mp hs1p).1
    · exact ShellSites_subset_interior D (Finset.mem_filter.mp hs2p).1
  have hy_adj_x : VoronoiAdjacent D.center x y := by
    have hm : x ∈ neighbors D.center y ∩ pureShellSites D := by rw [hy_pure]; simp
    exact (mem_neighbors.mp (Finset.mem_inter.mp hm).1).symm
  obtain ⟨hxSh, hxInt_le1, hfan⟩ := Finset.mem_filter.mp hx
  have hxInt_eq : neighbors D.center x ∩ D.interiorSites = {y} :=
    (Finset.eq_of_subset_of_card_le (fun w hw => by
      rw [Finset.mem_singleton] at hw; subst hw
      exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hy_adj_x, hy_int⟩)
      (by rw [Finset.card_singleton]; exact hxInt_le1)).symm
  have hx_deg4 : 4 ≤ siteDegree D x := interior_degree_ge_four D (ShellSites_subset_interior D hxSh)
  have hx_bdry3 : 3 ≤ (neighbors D.center x ∩ BoundarySites D).card := by
    have hsplit : neighbors D.center x =
        (neighbors D.center x ∩ BoundarySites D) ∪ (neighbors D.center x ∩ D.interiorSites) := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw; by_cases hB : w ∈ BoundarySites D
        · exact Or.inl ⟨hw, hB⟩
        · exact Or.inr ⟨hw, (mem_interiorSites_iff D w).mpr hB⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj : Disjoint (neighbors D.center x ∩ BoundarySites D) (neighbors D.center x ∩ D.interiorSites) :=
      Finset.disjoint_left.mpr fun w hB hI =>
        ((mem_interiorSites_iff D w).mp (Finset.mem_inter.mp hI).2) (Finset.mem_inter.mp hB).2
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, hxInt_eq, Finset.card_singleton] at hcard
    change 4 ≤ (neighbors D.center x).card at hx_deg4; omega
  exact ⟨hBwl.1, hBwl.2, ha_eq1, hc2_eq1, x, y, hx_eq, he_pair ▸ he_eq, hxy, hxInt_eq,
    hy_pure, hfan, hx_deg4, hx_bdry3⟩

/-! ## Section 3: Pruned Tail Route Predicates & Final Closures -/

/-- Exact tightened `c₁ + 2 c₂` upper bound holding unconditionally on every `m = 30` cover
(combining `m30_pocket_sum_le_27_sub_B_sub_d`, `d = 2`, and tight-ear `d = 2` bounds). -/
def PrunedPocketBounds (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  singlePocketCount D + 2 * doublePocketCount D ≤ 27 - D.B - deepCount D ∧
  (deepCount D = 2 → singlePocketCount D + 2 * doublePocketCount D ≤ 24 - D.B) ∧
  (deepCount D = 2 → CleanSingleEarLayout D →
    TightEarPair D.B (singleEarCount D) (quadCapCount D) →
    singlePocketCount D + 2 * doublePocketCount D ≤ 22 - D.B)

theorem prunedPocketBounds_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    PrunedPocketBounds D :=
  ⟨m30_pocket_sum_le_27_sub_B_sub_d D hT hm30,
   fun hd2 => m30_d2_pocket_sum_le_24_sub_B D hT hm30 hd2,
   fun hd2 hCl ht => m30_tight_ear_d2_pocket_sum_le_22_sub_B D hT hm30 hd2 hCl ht⟩

/-- Unified pruned callback payload for `.summary .topoB151719HConn` (`m = 30, B ≠ 18, d ≥ 2`). -/
def TopoB151719FinalObligation (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B ≠ 18 ∧ 2 ≤ deepCount D ∧ PrunedPocketBounds D ∧
  ((inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false ∧
      CleanSingleEarLayout D ∧
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) ∧
      (1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False) ∧
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card ∧
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) ∧
      TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) ∨
   ZeroFanEarChordCase D ∨
   EmbeddedLeafInDoublePocketCase D)

/-- Unified pruned callback payload for `.summary .topoB18M3SGe1HConn` (`m = 30, B = 18, d ≥ 2`). -/
def TopoB18FinalObligation (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ D.B = 18 ∧ 2 ≤ deepCount D ∧ PrunedPocketBounds D ∧
  ((inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false ∧
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) ∧
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card ∧
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) ∧
      TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) ∨
   ZeroFanEarChordCase D ∨
   EmbeddedLeafInDoublePocketCase D)

/-- **Final Consolidated Closure of `OutsideMultiDeepCells D` Directly on `D`** (`d ≥ 2`):
discharges ALL unconditional frontend bounds, ALL `B = 15` zero-fan cases, ALL
`c₁ + 2 c₂ > 27 - B - d` / `d = 2: > 24 - B` / tight-ear `d = 2: > 22 - B` tuples,
and ALL non-embedded `a = 1, c₂ = 1` pairs, leaving a single pruned callback over
surviving legal K4-route tuples (plus explicit non-frontend `ZeroFanEarChordCase` and
`EmbeddedLeafInDoublePocketCase` tags). -/
theorem outsideMultiDeepCells_final (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D)
    (hOut : OutsideMultiDeepCells D)
    (hK4 :
      (D.B ≠ 18 → TopoB151719FinalObligation D → False) ∧
      (D.B = 18 → TopoB18FinalObligation D → False)) : False := by
  have hpb := prunedPocketBounds_of_cover D hT hm30
  by_cases hB18 : D.B = 18
  · refine outsideMultiDeepCells_tail_closed D hT hm30 hOut
      (fun hc1 hle hex =>
        hK4.2 hB18 ⟨hm30, hB18, hd2, hpb,
          Or.inr (Or.inl (zeroFan_earChordBacked_characterization D hT hm30 hc1 hle hex))⟩)
      (fun hfam hdHi _ hc2 ha _ haE1 hEmb hwl hcons hadj => ?_)
    have hwl' : (quadCapCount D = 0 ∧ singleEarCount D ≤ 3) ∨
        (singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0) := by
      rcases hwl with ⟨_, hq0, hB⟩ | ⟨_, he1, hq1, ha0⟩
      · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he3⟩ | ⟨h, _⟩ <;> omega
      · exact Or.inr ⟨he1, hq1, ha0⟩
    by_cases hac : 1 ≤ attachedLeafCount D ∧ 1 ≤ doublePocketCount D
    · exact hK4.2 hB18 ⟨hm30, hB18, hd2, hpb,
        Or.inr (Or.inr (attachedLeaf_in_doublePocket_characterization D hT hm30 hac.1 hac.2 hEmb))⟩
    · have hrt := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.topoB18K4Route_complete (c1 := singlePocketCount D) hd2
        (by omega) hwl' hc2 ha (haE1 (Or.inr hB18)) (fun ha1 hc21 => hac ⟨ha1, hc21⟩)
      exact hK4.2 hB18 ⟨hm30, hB18, hd2, hpb,
        Or.inl ⟨hB18 ▸ hfam, hEmb, hcons, hadj, hrt⟩⟩
  · refine outsideMultiDeepCells_tail_closed D hT hm30 hOut
      (fun hc1 hle hex =>
        hK4.1 hB18 ⟨hm30, hB18, hd2, hpb,
          Or.inr (Or.inl (zeroFan_earChordBacked_characterization D hT hm30 hc1 hle hex))⟩)
      (fun hfam hdHi hd15 hc2 ha haB haE1 hEmb hwl hcons hadj => ?_)
    rcases hwl with ⟨hCl, hq0, hB⟩ | ⟨h18', _⟩
    · by_cases hac : 1 ≤ attachedLeafCount D ∧ 1 ≤ doublePocketCount D
      · exact hK4.1 hB18 ⟨hm30, hB18, hd2, hpb,
          Or.inr (Or.inr (attachedLeaf_in_doublePocket_characterization D hT hm30 hac.1 hac.2 hEmb))⟩
      · have hNo : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False :=
          fun ha1 hc21 => hac ⟨ha1, hc21⟩
        have hB' : D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 19 := by
          rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact (hB18 h).elim
          · exact Or.inr (Or.inr (Or.inr h))
        have hrt := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.topoB151719K4Route_complete (c1 := singlePocketCount D) hB' hd2
          hdHi hd15 hq0
          ⟨fun h => by rcases hB with ⟨_, he, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> omega,
           fun h => by rcases hB with ⟨h', _⟩ | ⟨_, he⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> omega,
           fun h => by rcases hB with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, he⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> omega,
           fun h => by rcases hB with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, he⟩ <;> omega⟩
          hc2 (fun h => (haB h).2) ha (fun h => (haB h).1)
          (fun h16 he1 => haE1 (Or.inl h16) he1) hNo
        exact hK4.1 hB18 ⟨hm30, hB18, hd2, hpb,
          Or.inl ⟨hfam, hCl, hEmb, hNo, hcons, hadj, hrt⟩⟩
    · exact hB18 h18'

/-- **Final Consolidated Closure of Summary Cell `.topoB151719HConn` Directly on `D`**:
discharges BOTH `d = 1` nonclean branches, ALL `B = 15` zero-fan cases, ALL
`c₁ + 2 c₂ > 27 - B - d` / `d = 2: > 24 - B` / tight-ear `d = 2: > 22 - B` tuples,
and ALL non-embedded `a = 1, c₂ = 1` pairs, leaving a single pruned callback
`TopoB151719FinalObligation D → False`. -/
theorem topoB151719HConn_final (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : CellApplies D (.summary .topoB151719HConn))
    (hK4 : TopoB151719FinalObligation D → False) : False := by
  have hm30 : D.m = 30 := by
    dsimp only [CellApplies] at hApp
    rcases hApp with ⟨hNc, _⟩ | ⟨hm, _⟩
    · exact hNc.1
    · exact hm
  have hpb := prunedPocketBounds_of_cover D hT hm30
  refine topoB151719HConn_tail_closed D hT hApp
    (fun hc1 hle hex => by
      have hBne18 : D.B ≠ 18 := by
        dsimp only [CellApplies] at hApp
        rcases hApp with ⟨_, h15 | h16⟩ | ⟨_, _, hne, _⟩ <;> omega
      have hd2 : 2 ≤ deepCount D := by
        dsimp only [CellApplies] at hApp
        rcases hApp with ⟨hNc, h15 | h16⟩ | ⟨_, hd2', _⟩
        · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hNc.1 hNc.2.1 (Or.inl h15)).elim
        · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hNc.1 hNc.2.1 (Or.inr h16)).elim
        · exact hd2'
      exact hK4 ⟨hm30, hBne18, hd2, hpb,
        Or.inr (Or.inl (zeroFan_earChordBacked_characterization D hT hm30 hc1 hle hex))⟩)
    (fun hm30' hd2 hBne18 hfam hCl hEmb hNo hcons hadj hrt =>
      hK4 ⟨hm30', hBne18, hd2, hpb,
        Or.inl ⟨hfam, hCl, hEmb, hNo, hcons, hadj, hrt⟩⟩)
    (fun hm30' ha1 hc2 hEmb => by
      have hBne18 : D.B ≠ 18 := by
        dsimp only [CellApplies] at hApp
        rcases hApp with ⟨_, h15 | h16⟩ | ⟨_, _, hne, _⟩ <;> omega
      have hd2 : 2 ≤ deepCount D := by
        dsimp only [CellApplies] at hApp
        rcases hApp with ⟨hNc, h15 | h16⟩ | ⟨_, hd2', _⟩
        · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hNc.1 hNc.2.1 (Or.inl h15)).elim
        · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hNc.1 hNc.2.1 (Or.inr h16)).elim
        · exact hd2'
      exact hK4 ⟨hm30', hBne18, hd2, hpb,
        Or.inr (Or.inr (attachedLeaf_in_doublePocket_characterization D hT hm30' ha1 hc2 hEmb))⟩)

/-- **Final Consolidated Closure of Summary Cell `.topoB18M3SGe1HConn` Directly on `D`**:
discharges ALL `B = 18` leaf/double-pocket/Euler/deepShell/`deep_star_no_deg4` bounds
and ALL `B = 18` non-embedded `a = 1, c₂ = 1` pairs, leaving a single pruned callback
`TopoB18FinalObligation D → False`. -/
theorem topoB18M3SGe1HConn_final (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : CellApplies D (.summary .topoB18M3SGe1HConn))
    (hK4 : TopoB18FinalObligation D → False) : False := by
  dsimp only [CellApplies] at hApp
  have ⟨hm30, hd2, hB18, _, _⟩ := hApp
  have hpb := prunedPocketBounds_of_cover D hT hm30
  refine topoB18M3SGe1HConn_tail_closed D hT hApp
    (fun hc1 hle hex =>
      hK4 ⟨hm30, hB18, hd2, hpb,
        Or.inr (Or.inl (zeroFan_earChordBacked_characterization D hT hm30 hc1 hle hex))⟩)
    (fun hm30' hB18' ha1 hc2 hEmb =>
      hK4 ⟨hm30', hB18', hd2, hpb,
        Or.inr (Or.inr (attachedLeaf_in_doublePocket_characterization D hT hm30' ha1 hc2 hEmb))⟩)
    (fun hm30' hB18' hd2' hfam hEmb hcons hadj hrt =>
      hK4 ⟨hm30', hB18', hd2', hpb,
        Or.inl ⟨hfam, hEmb, hcons, hadj, hrt⟩⟩)

end
end DiskCovering.N30.Lower.Residual.Frontend.Dispatch
