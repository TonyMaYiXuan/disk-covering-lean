module

public import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline

@[expose] public section

/-!
Closure of `useIntCore = 1` obligations (`101` `a = 0` + `4` `a = 1` = `105` slices)
across all `20/20` `FlowDuality/Part00..19` shards and `peelBunPayloads 0..3`


1. **Geometric `maxD4 = 1` & `twoD4AdjGe8 > 0` Exclusions (`Section 1`)**:
   - `closed_face_set_false` & `quad_boundary_area_le` (compact Stokes helpers reusing
     `FiniteBoundaryIntegral.sum_faces_eq_boundary` and `StarAreaReduction.quad_shoelace_le_quarter_sum`).
   - `shared_outer_face_bound`: exact inequality
     `sqDist a b / 4 + sqDist b c / 4 + area h ≤ (3 / 2 + √2) * D.rho² ≤ (2 * C1 - A0) * D.rho²`
     for ANY Voronoi face `h: D.Face` with distinct vertices `a, b, c ∈ h.val`.
   - `lemma_2B_adjacent_deg4_deep_inner_deficit`: scopes `lemma_2B` to `innerFaces D`
     (`(10 * A0 - 4 * C1) * D.rho² ≤ innerAreaDeficit D`, `> 4.38838 * D.rho²`).
   - `two_nonadj_deg4_deep_inner_deficit` & `two_deg4_deep_inner_deficit`:
     proves `s ≤ 2` shared link edges (via `closed_face_set_false` on `S₄₁ ∪ S₄₂`) and
     `(12 * A0 - 4 * C1 - 4) * D.rho² ≤ innerAreaDeficit D` (`> 2.9864 * D.rho²`) for
     ALL pairs of distinct `deg = 4` deep sites (adjacent OR non-adjacent!).
   - `two_nonadj_deg4_plus_nonadj_deg8_inner_deficit`:
     proves `(12 * A0 - 4 * C1 - 4 + starDeficit 8) * D.rho² ≤ innerAreaDeficit D`
     (`> 3.7218 * D.rho² > (92 / 25) * D.rho²`) via angle price `p = √2 / 2` and a
     5-interval bound `sin² θ + height θ - (√2 / 2) θ ≤ 3 / 2 < m₂ + (C₁ - A₀)`.
   - **Closed slice counts**:
     - `maxD4 = 0`: `11/11` (inherited from `FlowDuality.Cutoffs.maxD4_zero_of_shard_and_cover`).
     - `maxD4 = 1`: **`24/40`** closed unconditionally (`17/17` `d = 2` via `maxD4_one_d2_of_cover`
       + `7/7` `d ∈ {3, 4}, (17,1)/(18,0)/(18,1)` via `maxD4_one_b17e1_b18_of_cover`);
       remaining `16/40` `(16, 0), d ∈ {3, 4}` slices use the `p = 3/5` outer-band lower bound
       from `FlowDuality.ZeroEarParams` (`maxD4_one_b16_of_innerAreaDeficit_le`
       isolates that `innerAreaDeficit D ≤ 328 / 100` bound).
     - `twoD4AdjGe8 > 0`: **`30/30` (100%!)** closed unconditionally via `twoD4AdjGe8_of_shard_and_cover`
       (`16/30` `d = 2` vacuous + `5/30` `d ≥ 3, (17,1)/(18,0)/(18,1)` vacuous + `9/30` `d ≥ 3, (17,0)`).

2. **`enumerateIC` & `FastSet` / `compositions` Completeness (`Section 2`)**:
   - Full pure-Lean proof of `probeSlotAux_some_eq` and `FastSet` membership tracking.
   - `compositions_mem`, `hasExcl_false_of_not_mem_decodeExclCoreTuples`, `canonAutVec_spec`,
     and finite catalog automorphism soundness for all 7 graphs in `opCoreCatalog 2/3/4`.
   - `enumerateIC_exists_of_coreMatch`: connects any `K4OuterplanarCoreMatch D` directly to
     `r ∈ intCoreItems env` with automorphism-adjusted `e: Fin env.c.d ≃ DeepSites D`,
     `r.toIntCoreTuple = coreTupleOfMatch M`, exact `taus / tVec / bVec` match, and
     `r.dddFs.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env))`.

3. **Master `useIntCore` Wiring Theorems (`Section 3`)**:
   - `all_20_intCore_extra_profile_ok` & `all_4_peel_intCore_profile_ok` (`native_decide`):
     verifies exact `icLe`, `sMin`, `exactS`, `allowS1`, `maxC2`, `kOff`, `maxD4`,
     `twoD4AdjGe8`, `mTauMode`, `exclCore`, and `fd[174]` (`useIc = 0`!).
   - `hIcDddOpt_of_dddFs_perm`: closes `∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)`
     unconditionally for ALL `d ∈ {2, 3, 4}` (including `d = 4, f = 2`!).
   - `intCore_perm_and_dddOpt_of_shard_and_cover`: master theorem covering all `105/105`
     slices (`a = 0` & `a = 1`, `kind = 101` & `23/23` `kind = 102` with
     `coreTupleOfEuler D hd hEuler ∉ cert.exclCoreTuples`, and `9/9` `mTauMode = 1`).
   - `intCore_domain_eq_of_f_le_one`: discharges the literal `=` field of
     `K4SliceParamBoundsA0.intCore_domain` / `K4A1ResidualSliceCutoffs.intCore_domain`
     for ALL `env.c.fHi ≤ 1` slices (noting that `d = 4, f = 2` has `=` instead of `.Perm`
     in upstream `FlowDuality.FrontendWiring:2634` / `FlowDuality.Dispatch:495,505`).
   - `peel_fd174_useIntCore_false`: closes `fd[174]` (`peelBunPayloads 1 [7]`) vacuously.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.IntCore

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount deep_neighbor_mem_interior interior_degree_ge_four
   interior_edge_second_face_of_mem adjacent_of_face three_cycle_is_face mem_interiorSites_iff)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 A0_bounds C1 face_deficit_nonneg single_edge_external_face_bound
   quad_shoelace_le_quarter_sum)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (starDeficit single_deg4_deficit_gt)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites DeepSites DeepSites_subset_interior DeepSites_card deepDegree siteDegree
   singleEarCount quadCapCount doublePocketCount oooBoundaryEdges)
open DiskCovering.N30.Lower.Energy.FlowDuality (IntCoreTuple)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family dddFaces dssFaces dddFaces_empty_of_deepCount_le_two)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (OPCoreGraph opCoreCatalog canonAutVec K4OuterplanarCoreMatch coreTupleOfMatch
   classify_outerplanar_deep_core coreTupleOfEuler K4CorridorDecomp K4CorridorStep)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount deepDddCount
   deepVoronoiEdges deep_dss_run_n2_n3_on_cover sum_deepDssCount_eq_dssFaces)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry ICRow VKey FKey
   FastMap FastSet probeSlotAux compositions enumerateIC intCoreItems intCoreRowOf
   checkOnlineIntCore decodeExclCoreTuples mkV1 tD tDDD mkDDDFace canonFKey cmpVKey
   cmpFCorner allIdx allIdx_iff initSliceEnv initSliceEnv_wf materializeK4SliceCert
   onlineAutomatonSchema mAlphaAdmissible decodeK4RawBundle checkK4OnlineSliceEnv)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf initSliceEnv_extra_fields)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (onlineDddFKeyOf onlineDddFKeyOf_eq_sorted streamAllOpt_some_of_mem)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (innerFaces innerAreaDeficit mem_innerFaces_of_deep
   unconditional_e0_innerAreaDeficit_le coupled_b17_e1_innerAreaDeficit_le
   innerAreaDeficit_le_of_singleTangentRow)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover d2_deepSites_adjacent_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable (k4BunPayloads)
open DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
  (intCore_mAlpha_ok_of_vert_mem maxD4_zero_of_shard_and_cover)
open DiskCovering.N30.Lower.Residual.TwoDeep.PeeledSlices (peelBunPayloads)
open scoped BigOperators Classical

/-! ## Section 1: Geometric `maxD4 = 1` & `twoD4AdjGe8 > 0` Exclusions -/

section Geometry

private theorem face_exists_third {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) (a b : Fin D.m) : ∃ c ∈ f.val, c ≠ a ∧ c ≠ b := by
  have hlt : ({a, b} : Finset (Fin D.m)).card < f.val.card := by
    calc ({a, b} : Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
      _ < 3 := by omega
      _ = f.val.card := f.card.symm
  obtain ⟨c, hcf, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn
  exact ⟨c, hcf, hcn.1, hcn.2⟩

private theorem face_ne_of_not_mem {D : RadialStrictVoronoiCover 30 radius}
    {f g : D.Face} {x : Fin D.m} (hf : x ∈ f.val) (hg : x ∉ g.val) : f ≠ g :=
  fun h => hg (h ▸ hf)

private theorem mem_inner_of_two_int {D : RadialStrictVoronoiCover 30 radius}
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b)
    (ha : a ∈ h.val) (hb : b ∈ h.val)
    (hai : a ∈ D.interiorSites) (hbi : b ∈ D.interiorSites) :
    h ∈ innerFaces D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
  have hsub : h.val ∩ BoundarySites D ⊆ h.val \ {a, b} := by
    intro x hx; obtain ⟨hxh, hxb⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxh, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hxa => (mem_interiorSites_iff D a).mp hai (hxa ▸ hxb),
           fun hxb' => (mem_interiorSites_iff D b).mp hbi (hxb' ▸ hxb)⟩
  have h2sub : ({a, b} : Finset (Fin D.m)) ⊆ h.val := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset h2sub, Finset.card_pair hab, h.card] at hcard
  omega

private theorem external_face_edge_bound (D : RadialStrictVoronoiCover 30 radius)
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ h.val) (hb : b ∈ h.val) :
    sqDist (D.center a) (D.center b) / 4 + VoronoiStarArea.area h ≤ C1 * D.rho ^ 2 := by
  obtain ⟨c, hc, hca, hcb⟩ := face_exists_third h a b
  have hhv := face_vertices_of_three D.normalizedCover h hab hca.symm hcb.symm ha hb hc
  have ht := positiveTriangle_valid D.normalizedCover h
  have hpos := positiveTriangle_positive D.normalizedCover h
  have hma : (positiveTriangle h).a ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hmb : (positiveTriangle h).b ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hmc : (positiveTriangle h).c ∈ h.val := by
    rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hperm : ∀ p q r : Fin D.m, 0 < orient (D.center p) (D.center q) (D.center r) →
      (orient (D.center p) (D.center q) (D.center r) = orient (D.center a) (D.center b) (D.center c) ∨
       orient (D.center p) (D.center q) (D.center r) = -orient (D.center a) (D.center b) (D.center c)) →
      orient (D.center p) (D.center q) (D.center r) = |orient (D.center a) (D.center b) (D.center c)| :=
    fun _ _ _ hp ho => by rcases ho with h1 | h1 <;> rw [h1] at hp ⊢
                          · exact (abs_of_pos hp).symm
                          · exact (abs_of_neg (by linarith)).symm
  have harea : VoronoiStarArea.area h = |orient (D.center a) (D.center b) (D.center c)| / 2 := by
    unfold VoronoiStarArea.area
    have hsum : (∑ e ∈ directedEdges (positiveTriangle h), cross (D.center e.1) (D.center e.2)) =
        orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
          (D.center (positiveTriangle h).c) := by
      have ab : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).b, (positiveTriangle h).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
      have ac : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
      have bc : ((positiveTriangle h).b, (positiveTriangle h).c) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        ab, ac, bc, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    rw [hsum]; congr 1
    rw [hhv] at hma hmb hmc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
    rcases hma with p | p | p <;> rcases hmb with q | q | q <;> rcases hmc with r | r | r
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl rfl)
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inl (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · rw [p, q, r] at hpos ⊢; exact hperm _ _ _ hpos (Or.inr (by dsimp [orient, cross, vsub]; ring))
    · exact (ht.2.1.ne (q.trans r.symm)).elim
    · exact (ht.2.2.ne (r.trans p.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
    · exact (ht.1.ne (p.trans q.symm)).elim
  rw [harea]
  exact single_edge_external_face_bound (rho_pos D)
    (D.witness_equal_distance h ha hb) (D.witness_equal_distance h hc ha) (D.witness_rods h ha)

private theorem face_area_pos {D : RadialStrictVoronoiCover 30 radius} (f : D.Face) :
    0 < VoronoiStarArea.area f := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hpos := positiveTriangle_positive D.normalizedCover f
  unfold VoronoiStarArea.area
  have ab : ((positiveTriangle f).a, (positiveTriangle f).b) ≠
      ((positiveTriangle f).b, (positiveTriangle f).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
  have ac : ((positiveTriangle f).a, (positiveTriangle f).b) ≠
      ((positiveTriangle f).c, (positiveTriangle f).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
  have bc : ((positiveTriangle f).b, (positiveTriangle f).c) ≠
      ((positiveTriangle f).c, (positiveTriangle f).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
  have hsum : (∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2)) =
      orient (D.center (positiveTriangle f).a) (D.center (positiveTriangle f).b)
        (D.center (positiveTriangle f).c) := by
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      ab, ac, bc, or_self, not_false_eq_true, Finset.sum_singleton]
    dsimp [orient, cross, vsub]; ring
  rw [show (∑ e ∈ directedEdges (positiveTriangle f), cross (D.base.center e.1) (D.base.center e.2)) =
      ∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2) from rfl, hsum]
  linarith

private theorem directedEdges_no_opp {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) {a b : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f))
    (h2 : (b, a) ∈ directedEdges (positiveTriangle f)) : False := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have h12 := ht.1.ne; have h23 := ht.2.1.ne; have h31 := ht.2.2.ne
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact h12 p.symm
  · exact h31 q.symm
  · exact h23 p
  · exact h31 p
  · exact h23 p.symm
  · exact h12 q.symm
  · exact h23 q.symm
  · exact h12 p
  · exact h31 p.symm

private theorem next_edge_of_face {D : RadialStrictVoronoiCover 30 radius}
    (F : D.Face) {p q r : Fin D.m} (hF : F.val = {p, q, r})
    (hqr : q ≠ r) (hrp : r ≠ p)
    (hpq_in : (p, q) ∈ directedEdges (positiveTriangle F)) :
    (q, r) ∈ directedEdges (positiveTriangle F) ∧
    (r, p) ∈ directedEdges (positiveTriangle F) := by
  let t := positiveTriangle F
  have hv : t.vertices = {p, q, r} := (positiveTriangle_vertices F).trans hF
  have hr_mem : r ∈ t.vertices := by rw [hv]; simp
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpq_in ⊢
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,
    Finset.mem_insert, Finset.mem_singleton] at hr_mem
  rcases hpq_in with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
  · rcases hr_mem with h | h | h
    · exact (hrp (h.trans ha.symm)).elim
    · exact (hqr (hb.trans h.symm)).elim
    · exact ⟨Or.inr (Or.inl ⟨hb, h⟩), Or.inr (Or.inr ⟨h, ha⟩)⟩
  · rcases hr_mem with h | h | h
    · exact ⟨Or.inr (Or.inr ⟨hc, h⟩), Or.inl ⟨h, hb⟩⟩
    · exact (hrp (h.trans hb.symm)).elim
    · exact (hqr (hc.trans h.symm)).elim
  · rcases hr_mem with h | h | h
    · exact (hqr (ha.trans h.symm)).elim
    · exact ⟨Or.inl ⟨ha, h⟩, Or.inr (Or.inl ⟨h, hc⟩)⟩
    · exact (hrp (h.trans hc.symm)).elim

private theorem dir_share_edge {D : RadialStrictVoronoiCover 30 radius}
    {f g : D.Face} {z a b c : Fin D.m}
    (hf : f.val = {z, a, b}) (hg : g.val = {z, b, c})
    (hfg : f ≠ g) (hbc : b ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) :
    ((a, b) ∈ directedEdges (positiveTriangle f) → (b, c) ∈ directedEdges (positiveTriangle g)) ∧
    ((b, a) ∈ directedEdges (positiveTriangle f) → (c, b) ∈ directedEdges (positiveTriangle g)) := by
  have hrot3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₂, x₃, x₁} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hswp3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₃, x₂, x₁} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hswp23 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₁, x₃, x₂} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  constructor
  · intro habF
    have hbz := (next_edge_of_face f (hf.trans hrot3) hzb.symm hza habF).1
    have hzbG : (z, b) ∈ directedEdges (positiveTriangle g) := by
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) b z).mpr
        ⟨hzb.symm, by rw [positiveTriangle_vertices, hg]; simp,
          by rw [positiveTriangle_vertices, hg]; simp⟩
      rcases hor with hfor | hrev
      · exact (hfg (directed_edge_unique D.normalizedCover f g (b, z) hbz hfor)).elim
      · exact hrev
    exact (next_edge_of_face g hg hbc hzc.symm hzbG).1
  · intro hbaF
    have hzb_e := (next_edge_of_face f (hf.trans hswp3) hza.symm hzb hbaF).2
    have hbzG : (b, z) ∈ directedEdges (positiveTriangle g) := by
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) z b).mpr
        ⟨hzb, by rw [positiveTriangle_vertices, hg]; simp,
          by rw [positiveTriangle_vertices, hg]; simp⟩
      rcases hor with hfor | hrev
      · exact (hfg (directed_edge_unique D.normalizedCover f g (z, b) hzb_e hfor)).elim
      · exact hrev
    exact (next_edge_of_face g (hg.trans (hrot3.trans hswp23)) hzc hbc.symm hbzG).2

/-- **Stokes Closed-Complex Contradiction**: a nonempty finite set of Voronoi faces
whose every directed edge has its reverse inside another face of the set is impossible
in `ℝ²` (since `sum_faces_eq_boundary` forces `∑ area = 0 < area f₀`). -/
private theorem closed_face_set_false {D : RadialStrictVoronoiCover 30 radius}
    (S : Finset D.Face) (f₀ : D.Face) (hf₀ : f₀ ∈ S)
    (hClosed : ∀ f ∈ S, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      ∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val) : False := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
    (fun f => directedEdges (positiveTriangle f))
  have hsum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hemp : bndE = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heIn, heNot⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp heIn
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
    obtain ⟨g, hgS, hgf, hga, hgb⟩ := hClosed f hfS e.1 e.2 hab ha hb
    have hor := (directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
      ⟨hab, by rw [positiveTriangle_vertices]; exact hga,
        by rw [positiveTriangle_vertices]; exact hgb⟩
    rcases hor with hfor | hrev
    · exact hgf (directed_edge_unique D.normalizedCover g f e hfor hef)
    · exact heNot (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
  have hzero : (∑ f ∈ S, VoronoiStarArea.area f) = 0 := by
    unfold VoronoiStarArea.area
    rw [← Finset.sum_div, show (∑ i ∈ S, ∑ e ∈ directedEdges (positiveTriangle i),
        cross (D.base.center e.1) (D.base.center e.2)) = ∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), wt e from rfl,
      hsum, show (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
        fun f => directedEdges (positiveTriangle f)) = bndE from rfl, hemp, Finset.sum_empty, zero_div]
  have hpos : 0 < ∑ f ∈ S, VoronoiStarArea.area f :=
    Finset.sum_pos (fun f _ => face_area_pos f) ⟨f₀, hf₀⟩
  linarith

/-- **Stokes 4-Cycle Boundary Area Bound**: if every edge of `S` except the 4-cycle
`p₁ - p₂ - p₃ - p₄` is shared by two faces of `S`, and the 4 cycle edges lie on faces
whose orientations propagate cyclically around the 4-cycle, then
`∑ f ∈ S, area f ≤ (sqDist p₁ p₂ + sqDist p₂ p₃ + sqDist p₃ p₄ + sqDist p₄ p₁) / 4`. -/
private theorem quad_boundary_area_le {D : RadialStrictVoronoiCover 30 radius}
    (S : Finset D.Face) {p₁ p₂ p₃ p₄ : Fin D.m}
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h34 : p₃ ≠ p₄) (h41 : p₄ ≠ p₁)
    (h13 : p₁ ≠ p₃) (h24 : p₂ ≠ p₄)
    {f₁ f₂ f₃ f₄ : D.Face}
    (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hf₃ : f₃ ∈ S) (hf₄ : f₄ ∈ S)
    (honly₁ : ∀ g ∈ S, p₁ ∈ g.val → p₂ ∈ g.val → g = f₁)
    (honly₂ : ∀ g ∈ S, p₂ ∈ g.val → p₃ ∈ g.val → g = f₂)
    (honly₃ : ∀ g ∈ S, p₃ ∈ g.val → p₄ ∈ g.val → g = f₃)
    (honly₄ : ∀ g ∈ S, p₄ ∈ g.val → p₁ ∈ g.val → g = f₄)
    (hOnlySub : ∀ f ∈ S, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      (∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val) ∨
      (a, b) ∈ ({(p₁, p₂), (p₂, p₁), (p₂, p₃), (p₃, p₂),
                  (p₃, p₄), (p₄, p₃), (p₄, p₁), (p₁, p₄)} : Finset (Fin D.m × Fin D.m)))
    (hProp :
      ((p₁, p₂) ∈ directedEdges (positiveTriangle f₁) →
        (p₂, p₃) ∈ directedEdges (positiveTriangle f₂) ∧
        (p₃, p₄) ∈ directedEdges (positiveTriangle f₃) ∧
        (p₄, p₁) ∈ directedEdges (positiveTriangle f₄)) ∧
      ((p₂, p₁) ∈ directedEdges (positiveTriangle f₁) →
        (p₃, p₂) ∈ directedEdges (positiveTriangle f₂) ∧
        (p₄, p₃) ∈ directedEdges (positiveTriangle f₃) ∧
        (p₁, p₄) ∈ directedEdges (positiveTriangle f₄)))
    (hp₁f : p₁ ∈ f₁.val) (hp₂f : p₂ ∈ f₁.val) :
    (∑ f ∈ S, VoronoiStarArea.area f) ≤
      (sqDist (D.center p₁) (D.center p₂) + sqDist (D.center p₂) (D.center p₃) +
       sqDist (D.center p₃) (D.center p₄) + sqDist (D.center p₄) (D.center p₁)) / 4 := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
    (fun f => directedEdges (positiveTriangle f))
  have hS_sum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hsum_eq : (∑ f ∈ S, VoronoiStarArea.area f) = (∑ e ∈ bndE, wt e) / 2 := by
    unfold VoronoiStarArea.area
    rw [← Finset.sum_div, show (∑ i ∈ S, ∑ e ∈ directedEdges (positiveTriangle i),
        cross (D.base.center e.1) (D.base.center e.2)) = ∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), wt e from rfl,
      hS_sum]
  have hbnd_sub : bndE ⊆ {(p₁, p₂), (p₂, p₁), (p₂, p₃), (p₃, p₂),
      (p₃, p₄), (p₄, p₃), (p₄, p₁), (p₁, p₄)} := by
    intro e he
    obtain ⟨heIn, heNot⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp heIn
    obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
    rcases hOnlySub f hfS e.1 e.2 hab ha hb with ⟨g, hgS, hgf, hga, hgb⟩ | hmem
    · exfalso
      have hor := (directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
        ⟨hab, by rw [positiveTriangle_vertices]; exact hga,
          by rw [positiveTriangle_vertices]; exact hgb⟩
      rcases hor with hfor | hrev
      · exact hgf (directed_edge_unique D.normalizedCover g f e hfor hef)
      · exact heNot (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
    · exact hmem
  have hmem_bnd {a b : Fin D.m} {f0 : D.Face} (hf0 : f0 ∈ S)
      (honly : ∀ g ∈ S, a ∈ g.val → b ∈ g.val → g = f0)
      (hdir : (a, b) ∈ directedEdges (positiveTriangle f0)) :
      (a, b) ∈ bndE ∧ (b, a) ∉ bndE := by
    have hba_not : (b, a) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
        (fun f => directedEdges (positiveTriangle f)) := by
      intro hm
      obtain ⟨g, hgS, hge⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨_, _, hb, ha, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hge
      have hgf := honly g hgS ha hb; subst hgf
      exact directedEdges_no_opp g hdir hge
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f0, hf0, hdir⟩, hba_not⟩,
      fun h => hba_not (Finset.mem_filter.mp h).1⟩
  have hor := (directed_or_swap_iff
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle f₁) (positiveTriangle_valid D.normalizedCover f₁) p₁ p₂).mpr
    ⟨h12, by rw [positiveTriangle_vertices]; exact hp₁f,
      by rw [positiveTriangle_vertices]; exact hp₂f⟩
  have hq := quad_shoelace_le_quarter_sum (D.center p₁) (D.center p₂) (D.center p₃) (D.center p₄)
  rw [hsum_eq]
  rcases hor with hfor | hrev
  · obtain ⟨hd2, hd3, hd4⟩ := hProp.1 hfor
    have m1 := hmem_bnd hf₁ honly₁ hfor
    have m2 := hmem_bnd hf₂ honly₂ hd2
    have m3 := hmem_bnd hf₃ honly₃ hd3
    have m4 := hmem_bnd hf₄ honly₄ hd4
    have hbe : bndE = {(p₁, p₂), (p₂, p₃), (p₃, p₄), (p₄, p₁)} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (m1.2 he).elim
        · exact Or.inr (Or.inl rfl)
        · exact (m2.2 he).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (m3.2 he).elim
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (m4.2 he).elim
      · rintro (rfl | rfl | rfl | rfl)
        exacts [m1.1, m2.1, m3.1, m4.1]
    rw [hbe, Finset.sum_insert (by simp [h12, h13, h41.symm]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    dsimp only [wt]
    linarith [le_abs_self (cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
      cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁))]
  · obtain ⟨hd2, hd3, hd4⟩ := hProp.2 hrev
    have m1 := hmem_bnd hf₁ (fun g hg hb ha => honly₁ g hg ha hb) hrev
    have m2 := hmem_bnd hf₂ (fun g hg hb ha => honly₂ g hg ha hb) hd2
    have m3 := hmem_bnd hf₃ (fun g hg hb ha => honly₃ g hg ha hb) hd3
    have m4 := hmem_bnd hf₄ (fun g hg hb ha => honly₄ g hg ha hb) hd4
    have hbe : bndE = {(p₂, p₁), (p₃, p₂), (p₄, p₃), (p₁, p₄)} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (m1.2 he).elim
        · exact Or.inl rfl
        · exact (m2.2 he).elim
        · exact Or.inr (Or.inl rfl)
        · exact (m3.2 he).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (m4.2 he).elim
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        exacts [m1.1, m2.1, m3.1, m4.1]
    rw [hbe, Finset.sum_insert (by simp [h12, h23, h13, h24, h12.symm, h41.symm]),
        Finset.sum_insert (by simp [h23, h34, h13.symm]),
        Finset.sum_insert (by simp [h34, h41]),
        Finset.sum_singleton]
    have hneg : cross (D.center p₂) (D.center p₁) + (cross (D.center p₃) (D.center p₂) +
        (cross (D.center p₄) (D.center p₃) + cross (D.center p₁) (D.center p₄))) =
        -(cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
          cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁)) := by
      dsimp only [cross]; ring
    dsimp only [wt]; rw [hneg]
    linarith [neg_le_abs (cross (D.center p₁) (D.center p₂) + cross (D.center p₂) (D.center p₃) +
      cross (D.center p₃) (D.center p₄) + cross (D.center p₄) (D.center p₁))]

/-- **Structured 4-Star Patch** for any degree-4 deep site `z ∈ DeepSites D`. -/
private structure Deg4Patch (D : RadialStrictVoronoiCover 30 radius) (z : Fin D.m) where
  v : Fin 4 → Fin D.m
  finF : Fin 4 → D.Face
  extF : Fin 4 → D.Face
  v_nodup : Function.Injective v
  v_int : ∀ i : Fin 4, v i ∈ D.interiorSites
  v_ne_z : ∀ i : Fin 4, v i ≠ z
  finF_val : ∀ i : Fin 4, (finF i).val = {z, v i, v (finRotate 4 i)}
  finF_inj : Function.Injective finF
  finF_all : ∀ f : D.Face, z ∈ f.val → ∃ i : Fin 4, f = finF i
  extF_ne : ∀ i : Fin 4, extF i ≠ finF i
  extF_v1 : ∀ i : Fin 4, v i ∈ (extF i).val
  extF_v2 : ∀ i : Fin 4, v (finRotate 4 i) ∈ (extF i).val
  extF_not_z : ∀ i : Fin 4, z ∉ (extF i).val
  extF_inj : Function.Injective extF
  extF_inner : ∀ i : Fin 4, extF i ∈ innerFaces D
  finF_inner : ∀ i : Fin 4, finF i ∈ innerFaces D
  no_diag_02 : ¬ VoronoiAdjacent D.center (v 0) (v 2)
  no_diag_13 : ¬ VoronoiAdjacent D.center (v 1) (v 3)
  inner_area_le : (∑ i : Fin 4, VoronoiStarArea.area (finF i)) ≤
    (∑ i : Fin 4, sqDist (D.center (v i)) (D.center (v (finRotate 4 i)))) / 4

private theorem build_deg4_patch (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) (hdeg : siteDegree D z = 4) :
    Nonempty (Deg4Patch D z) := by
  have hz_int : z ∈ D.interiorSites := DeepSites_subset_interior D hz
  have hz_nb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz_int
  have hdeg_pos : 0 < (neighbors D.center z).card := by unfold siteDegree at hdeg; omega
  obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hdeg_pos
  have hzy : VoronoiAdjacent D.center z y := mem_neighbors.mp hy_mem
  have hpair_card : (Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover hz_nb hzy
  obtain ⟨fu, fv, hfuv_ne, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : z ∈ fu.val ∧ y ∈ fu.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : z ∈ fv.val ∧ y ∈ fv.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, huz, huy⟩ := face_exists_third fu z y
  obtain ⟨v, hv_fv, hvz, hvy⟩ := face_exists_third fv z y
  have hfu_val : fu.val = {z, y, u} :=
    face_vertices_of_three D.normalizedCover fu hzy.1 huz.symm huy.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {z, y, v} :=
    face_vertices_of_three D.normalizedCover fv hzy.1 hvz.symm hvy.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => hfuv_ne (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  have hzu : VoronoiAdjacent D.center z u :=
    adjacent_of_face D fu huz.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hzv : VoronoiAdjacent D.center z v :=
    adjacent_of_face D fv hvz.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  obtain ⟨w, hzw, hwy, hwu, hwv, hno_yw, hgu_mem, hgv_mem⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzy hzu hzv huy.symm hvy.symm huv
      (hfu_val ▸ fu.prop) (hfv_val ▸ fv.prop)
  let gu : D.Face := ⟨{z, u, w}, hgu_mem⟩
  let gv : D.Face := ⟨{z, v, w}, hgv_mem⟩
  have hgu_val : gu.val = {z, u, w} := rfl
  have hgv_val : gv.val = {z, v, w} := rfl
  have hgv_swp : gv.val = {z, w, v} := by
    rw [hgv_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hfv_swp : fv.val = {z, v, y} := by
    rw [hfv_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hfu_u : ({z, u, y} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({z, u, y} : Finset (Fin D.m)) = fu.val := by rw [hfu_val]; ext x; simp; tauto
    exact this ▸ fu.prop
  obtain ⟨v', _, hv'u, hv'y, hv'w, hno_uv', hfv'_m, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzu hzy hzw huy hwu.symm hwy.symm hfu_u hgu_mem
  have hv'_eq_v : v' = v := by
    have hfv' : (⟨{z, y, v'}, hfv'_m⟩ : D.Face) ∈
        Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩
    rw [hfuv_eq, Finset.mem_insert, Finset.mem_singleton] at hfv'
    rcases hfv' with h1 | h2
    · exfalso
      have hv'in : v' ∈ fu.val := by rw [← h1]; simp
      rw [hfu_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h, show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto] at hcard
        exact absurd (hcard ▸ Finset.card_le_two) (by omega)
      · exact hv'y h
      · exact hv'u h
    · have hv'in : v' ∈ fv.val := by rw [← h2]; simp
      rw [hfv_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h, show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto] at hcard
        exact absurd (hcard ▸ Finset.card_le_two) (by omega)
      · exact (hv'y h).elim
      · exact h
  have hno_uv : ¬ VoronoiAdjacent D.center u v := hv'_eq_v ▸ hno_uv'
  have hy_int := deep_neighbor_mem_interior D hz hzy
  have hu_int := deep_neighbor_mem_interior D hz hzu
  have hv_int := deep_neighbor_mem_interior D hz hzv
  have hw_int := deep_neighbor_mem_interior D hz hzw
  obtain ⟨h0, hh0_ne, hh0_y, hh0_u⟩ :=
    interior_edge_second_face_of_mem D hy_int fu (by rw [hfu_val]; simp) (by rw [hfu_val]; simp) huy.symm
  obtain ⟨h1, hh1_ne, hh1_u, hh1_w⟩ :=
    interior_edge_second_face_of_mem D hu_int gu (by rw [hgu_val]; simp) (by rw [hgu_val]; simp) hwu.symm
  obtain ⟨h2, hh2_ne, hh2_w, hh2_v⟩ :=
    interior_edge_second_face_of_mem D hw_int gv (by rw [hgv_val]; simp) (by rw [hgv_val]; simp) hwv
  obtain ⟨h3, hh3_ne, hh3_v, hh3_y⟩ :=
    interior_edge_second_face_of_mem D hv_int fv (by rw [hfv_val]; simp) (by rw [hfv_val]; simp) hvy
  have hz_not_h0 : z ∉ h0.val := fun hz0 =>
    hh0_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h0 hzy.1 huz.symm huy.symm hz0 hh0_y hh0_u).trans hfu_val.symm))
  have hz_not_h1 : z ∉ h1.val := fun hz1 =>
    hh1_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h1 huz.symm hzw.1 hwu.symm hz1 hh1_u hh1_w).trans hgu_val.symm))
  have hz_not_h2 : z ∉ h2.val := fun hz2 =>
    hh2_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h2 hvz.symm hzw.1 hwv.symm hz2 hh2_v hh2_w).trans hgv_val.symm))
  have hz_not_h3 : z ∉ h3.val := fun hz3 =>
    hh3_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h3 hzy.1 hvz.symm hvy.symm hz3 hh3_y hh3_v).trans hfv_val.symm))
  have hne_fugu : fu ≠ gu := face_ne_of_not_mem (x := y) (by rw [hfu_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fugv : fu ≠ gv := face_ne_of_not_mem (x := y) (by rw [hfu_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_fvgu : fv ≠ gu := face_ne_of_not_mem (x := y) (by rw [hfv_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fvgv : fv ≠ gv := face_ne_of_not_mem (x := y) (by rw [hfv_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_gugv : gu ≠ gv := face_ne_of_not_mem (x := u) (by rw [hgu_val]; simp) (by rw [hgv_val]; simp [huz, huv, hwu.symm])
  have hh01 : h0 ≠ h1 := fun h => hno_yw (adjacent_of_face D h0 hwy.symm hh0_y (h ▸ hh1_w))
  have hh12 : h1 ≠ h2 := fun h => hno_uv (adjacent_of_face D h1 huv hh1_u (h ▸ hh2_v))
  have hh23 : h2 ≠ h3 := fun h => hno_yw (adjacent_of_face D h2 hwy.symm (h ▸ hh3_y) hh2_w)
  have hh30 : h3 ≠ h0 := fun h => hno_uv (adjacent_of_face D h3 huv.symm hh3_v (h ▸ hh0_u)).symm
  have hh02 : h0 ≠ h2 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h0.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh0_y, hh0_u, h ▸ hh2_w, h ▸ hh2_v]
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h0.card] at this; omega
  have hh13 : h1 ≠ h3 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h1.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [h ▸ hh3_y, hh1_u, hh1_w, h ▸ hh3_v]
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h1.card] at this; omega
  have hall_n : neighbors D.center z = {y, u, w, v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mem_neighbors.mpr (by assumption)
    · have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
        simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
      unfold siteDegree at hdeg; omega
  let vs : Fin 4 → Fin D.m := ![y, u, w, v]
  let fs : Fin 4 → D.Face := ![fu, gu, gv, fv]
  let hs : Fin 4 → D.Face := ![h0, h1, h2, h3]
  let S4 : Finset D.Face := {fu, gu, gv, fv}
  have hS4_area : (∑ i : Fin 4, VoronoiStarArea.area (fs i)) ≤
      (∑ i : Fin 4, sqDist (D.center (vs i)) (D.center (vs (finRotate 4 i)))) / 4 := by
    have hsumF : (∑ i : Fin 4, VoronoiStarArea.area (fs i)) = ∑ f ∈ S4, VoronoiStarArea.area f := by
      rw [Fin.sum_univ_four]
      simp only [fs, S4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Finset.sum_insert (by simp [hne_fugu, hne_fugv, hfuv_ne]),
          Finset.sum_insert (by simp [hne_gugv, hne_fvgu.symm]),
          Finset.sum_insert (by simp [hne_fvgv.symm]),
          Finset.sum_singleton]; ring
    have hs1 := dir_share_edge hfu_val hgu_val hne_fugu hwu.symm hzy.1 huz.symm hzw.1
    have hs2 := dir_share_edge hgu_val hgv_swp hne_gugv hwv huz.symm hzw.1 hvz.symm
    have hs3 := dir_share_edge hgv_swp hfv_swp hne_fvgv.symm hvy hzw.1 hvz.symm hzy.1
    have hqb := quad_boundary_area_le S4 huy.symm hwu.symm hwv hvy hwy.symm huv
      (by simp [S4]) (by simp [S4]) (by simp [S4]) (by simp [S4])
      (fun g hg hy hu => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rfl
        · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
        · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
        · rw [hfv_val] at hu; simp [huz, huy, huv] at hu)
      (fun g hg hu hw => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
        · rfl
        · rw [hgv_val] at hu; simp [huz, huv, hwu.symm] at hu
        · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw)
      (fun g hg hw hv => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
        · rw [hgu_val] at hv; simp [hvz, huv.symm, hwv.symm] at hv
        · rfl
        · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw)
      (fun g hg hv hy => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hfu_val] at hv; simp [hvz, hvy, huv.symm] at hv
        · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
        · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
        · rfl)
      (fun f hf a b hab ha hb => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, by simp [S4], hfuv_ne.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨gu, by simp [S4], hne_fugu.symm, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inl ⟨fv, by simp [S4], hfuv_ne.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gu, by simp [S4], hne_fugu.symm, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hgu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, by simp [S4], hne_fugu, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨gv, by simp [S4], hne_gugv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inl ⟨fu, by simp [S4], hne_fugu, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gv, by simp [S4], hne_gugv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hgv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, by simp [S4], hne_fvgv, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨gu, by simp [S4], hne_gugv, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inl ⟨fv, by simp [S4], hne_fvgv, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gu, by simp [S4], hne_gugv, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, by simp [S4], hfuv_ne, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨gv, by simp [S4], hne_fvgv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inl ⟨fu, by simp [S4], hfuv_ne, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨gv, by simp [S4], hne_fvgv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim)
      ⟨fun h => ⟨hs1.1 h, hs2.1 (hs1.1 h), hs3.1 (hs2.1 (hs1.1 h))⟩,
       fun h => ⟨hs1.2 h, hs2.2 (hs1.2 h), hs3.2 (hs2.2 (hs1.2 h))⟩⟩
      (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
    rw [hsumF]
    have hrhs : (∑ i : Fin 4, sqDist (D.center (vs i)) (D.center (vs (finRotate 4 i)))) =
        sqDist (D.center y) (D.center u) + sqDist (D.center u) (D.center w) +
        sqDist (D.center w) (D.center v) + sqDist (D.center v) (D.center y) := by
      have r0 : finRotate 4 0 = 1 := rfl
      have r1 : finRotate 4 1 = 2 := rfl
      have r2 : finRotate 4 2 = 3 := rfl
      have r3 : finRotate 4 3 = 0 := rfl
      rw [Fin.sum_univ_four, r0, r1, r2, r3]
      dsimp [vs]
    rw [hrhs]; exact hqb
  refine ⟨⟨vs, fs, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hno_yw, hno_uv, hS4_area⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [vs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> simp [vs]
    exacts [hzy.1.symm, huz, hzw.1.symm, hvz]
  · intro i; fin_cases i <;> simp [fs, vs]
    exacts [hfu_val, hgu_val, hgv_swp, hfv_swp]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [fs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro f hzf
    obtain ⟨a, b, hab, hza, hzb, hfa⟩ : ∃ a b : Fin D.m, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ f.val = {z, a, b} := by
      have hsub : (f.val \ {z}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hzf),
          Finset.card_singleton, f.card]
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hsub
      have ma := Finset.mem_sdiff.mp (by rw [heq]; simp : a ∈ f.val \ {z})
      have mb := Finset.mem_sdiff.mp (by rw [heq]; simp : b ∈ f.val \ {z})
      have haz : a ≠ z := by simpa using ma.2
      have hbz : b ≠ z := by simpa using mb.2
      exact ⟨a, b, hab, haz, hbz,
        face_vertices_of_three D.normalizedCover f haz.symm hbz.symm hab hzf ma.1 mb.1⟩
    have haN : a ∈ neighbors D.center z := mem_neighbors.mpr (adjacent_of_face D f hza.symm (by rw [hfa]; simp) (by rw [hfa]; simp))
    have hbN : b ∈ neighbors D.center z := mem_neighbors.mpr (adjacent_of_face D f hzb.symm (by rw [hfa]; simp) (by rw [hfa]; simp))
    rw [hall_n] at haN hbN
    simp only [Finset.mem_insert, Finset.mem_singleton] at haN hbN
    have htri_swap : ∀ (x y' z' : Fin D.m), ({x, z', y'} : Finset (Fin D.m)) = {x, y', z'} :=
      fun x y' z' => by rw [Finset.pair_comm]
    rcases haN with ha_e | ha_e | ha_e | ha_e <;> rcases hbN with hb_e | hb_e | hb_e | hb_e <;>
      rw [ha_e, hb_e] at hfa hab
    · exact (hab rfl).elim
    · exact ⟨0, Subtype.ext (by dsimp [fs]; rw [hfa, hfu_val])⟩
    · exact (hno_yw (adjacent_of_face D f hwy.symm (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨3, Subtype.ext (by dsimp [fs]; rw [hfa, hfv_val, htri_swap])⟩
    · exact ⟨0, Subtype.ext (by dsimp [fs]; rw [hfa, hfu_val, htri_swap])⟩
    · exact (hab rfl).elim
    · exact ⟨1, Subtype.ext (by dsimp [fs]; rw [hfa, hgu_val])⟩
    · exact (hno_uv (adjacent_of_face D f huv (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact (hno_yw (adjacent_of_face D f hwy.symm (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨1, Subtype.ext (by dsimp [fs]; rw [hfa, hgu_val, htri_swap])⟩
    · exact (hab rfl).elim
    · exact ⟨2, Subtype.ext (by dsimp [fs]; rw [hfa, hgv_val, htri_swap])⟩
    · exact ⟨3, Subtype.ext (by dsimp [fs]; rw [hfa, hfv_val, htri_swap])⟩
    · exact (hno_uv (adjacent_of_face D f huv (by rw [hfa]; simp) (by rw [hfa]; simp))).elim
    · exact ⟨2, Subtype.ext (by dsimp [fs]; rw [hfa, hgv_val])⟩
    · exact (hab rfl).elim
  · intro i; fin_cases i <;> simp [hs, fs] <;> assumption
  · intro i; fin_cases i <;> simp [hs, vs] <;> assumption
  · intro i; fin_cases i <;> simp [hs, vs] <;> assumption
  · intro i; fin_cases i <;> simp [hs] <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hs] at hij ⊢ <;>
      first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  · intro i; fin_cases i <;> simp [hs]
    · exact mem_inner_of_two_int h0 huy.symm hh0_y hh0_u hy_int hu_int
    · exact mem_inner_of_two_int h1 hwu.symm hh1_u hh1_w hu_int hw_int
    · exact mem_inner_of_two_int h2 hwv hh2_w hh2_v hw_int hv_int
    · exact mem_inner_of_two_int h3 hvy hh3_v hh3_y hv_int hy_int
  · intro i; fin_cases i <;> simp [fs]
    · exact mem_innerFaces_of_deep D hz fu (by rw [hfu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gu (by rw [hgu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gv (by rw [hgv_val]; simp)
    · exact mem_innerFaces_of_deep D hz fv (by rw [hfv_val]; simp)

/-- **Shared Outer-Face Exact Bound**: for ANY Voronoi face `h: D.Face` with three
distinct vertices `a, b, c ∈ h.val`,
`sqDist a b / 4 + sqDist b c / 4 + area h ≤ (3 / 2 + √2) * D.rho²`. -/
theorem shared_outer_face_bound (D : RadialStrictVoronoiCover 30 radius)
    (h : D.Face) {a b c : Fin D.m} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ∈ h.val) (hb : b ∈ h.val) (hc : c ∈ h.val) :
    sqDist (D.center a) (D.center b) / 4 + sqDist (D.center b) (D.center c) / 4 +
      VoronoiStarArea.area h ≤ (3 / 2 + Real.sqrt 2) * D.rho ^ 2 := by
  let w := D.witness h
  have hda : sqDist (D.center a) w = sqDist (D.center b) w := by
    rw [sqDist_swap _ w, sqDist_swap _ w]; exact D.witness_equal_distance h ha hb
  have hdc : sqDist (D.center c) w = sqDist (D.center a) w := by
    rw [sqDist_swap _ w, sqDist_swap _ w]; exact D.witness_equal_distance h hc ha
  have hrad : sqDist (D.center b) w ≤ D.rho ^ 2 := by
    rw [sqDist_swap _ w]; exact D.witness_rods h hb
  let va := vsub (D.center a) w
  let vb := vsub (D.center b) w
  let vc := vsub (D.center c) w
  let R2 := sqNorm vb
  have hRa : sqNorm va = R2 := by
    change sqDist (D.center a) w = sqDist (D.center b) w; exact hda
  have hRc : sqNorm vc = R2 := by
    change sqDist (D.center c) w = sqDist (D.center b) w; exact hdc.trans hda
  have hR2_le : R2 ≤ D.rho ^ 2 := hrad
  have hR2_pos : 0 < R2 := by
    by_contra hnp
    have h0 : R2 = 0 := le_antisymm (not_lt.mp hnp) (sqNorm_nonneg vb)
    have h1 : va = 0 := by
      have hv : va.1 ^ 2 + va.2 ^ 2 = 0 := hRa.trans h0
      exact Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg va.1, sq_nonneg va.2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg va.1, sq_nonneg va.2]))
    have h2 : vb = 0 := by
      have hv : vb.1 ^ 2 + vb.2 ^ 2 = 0 := h0
      exact Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg vb.1, sq_nonneg vb.2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg vb.1, sq_nonneg vb.2]))
    have harea0 : VoronoiStarArea.area h = 0 := by
      have hv : h.val = {a, b, c} := face_vertices_of_three D.normalizedCover h hab hca.symm hbc ha hb hc
      unfold VoronoiStarArea.area
      have ht := positiveTriangle_valid D.normalizedCover h
      have hab_e : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).b, (positiveTriangle h).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
      have hac_e : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
      have hbc_e : ((positiveTriangle h).b, (positiveTriangle h).c) ≠
          ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
      have hsum : (∑ e ∈ directedEdges (positiveTriangle h), cross (D.base.center e.1) (D.base.center e.2)) =
          orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
            (D.center (positiveTriangle h).c) := by
        simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          hab_e, hac_e, hbc_e, or_self, not_false_eq_true, Finset.sum_singleton]
        dsimp [orient, cross, vsub]; ring
      rw [hsum]
      have hor0 : orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
          (D.center (positiveTriangle h).c) = 0 := by
        have hpa : D.center a = w := Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h1)) (sub_eq_zero.mp (congrArg Prod.snd h1))
        have hpb : D.center b = w := Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h2)) (sub_eq_zero.mp (congrArg Prod.snd h2))
        have hmem_a : (positiveTriangle h).a ∈ h.val := by
          rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
        have hmem_b : (positiveTriangle h).b ∈ h.val := by
          rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
        have hmem_c : (positiveTriangle h).c ∈ h.val := by
          rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
        rw [hv] at hmem_a hmem_b hmem_c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_b hmem_c
        rcases hmem_a with p | p | p <;> rcases hmem_b with q | q | q <;> rcases hmem_c with r | r | r <;>
          first | exact (ht.1.ne (p.trans q.symm)).elim | exact (ht.2.1.ne (q.trans r.symm)).elim
                | exact (ht.2.2.ne (r.trans p.symm)).elim
                | (rw [p, q, r, hpa, hpb]; dsimp [orient, cross, vsub]; ring)
      rw [hor0, zero_div]
    linarith [face_area_pos h]
  have hR_pos : 0 < Real.sqrt R2 := Real.sqrt_pos.mpr hR2_pos
  -- Rotate by unit vector `vb / √R2` so `vb` maps to `(1, 0)`.
  let x1 : ℝ := dot va vb / R2
  let y1 : ℝ := cross vb va / R2
  let x2 : ℝ := dot vc vb / R2
  let y2 : ℝ := cross vb vc / R2
  have hnorm1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have hid : (dot va vb) ^ 2 + (cross vb va) ^ 2 = sqNorm va * sqNorm vb := by
      dsimp [dot, cross, sqNorm]; ring
    dsimp [x1, y1]; field_simp [hR2_pos.ne']
    rw [hid, hRa, show sqNorm vb = R2 from rfl]; ring
  have hnorm2 : x2 ^ 2 + y2 ^ 2 = 1 := by
    have hid : (dot vc vb) ^ 2 + (cross vb vc) ^ 2 = sqNorm vc * sqNorm vb := by
      dsimp [dot, cross, sqNorm]; ring
    dsimp [x2, y2]; field_simp [hR2_pos.ne']
    rw [hid, hRc, show sqNorm vb = R2 from rfl]; ring
  have hsd1 : sqDist (D.center a) (D.center b) = 2 * R2 * (1 - x1) := by
    have h1 : sqDist (D.center a) (D.center b) = sqNorm va + sqNorm vb - 2 * dot va vb := by
      dsimp [sqDist, sqNorm, dot, va, vb, vsub]; ring
    dsimp [x1]; rw [h1, hRa]; field_simp [hR2_pos.ne']; ring
  have hsd2 : sqDist (D.center b) (D.center c) = 2 * R2 * (1 - x2) := by
    have h1 : sqDist (D.center b) (D.center c) = sqNorm vb + sqNorm vc - 2 * dot vc vb := by
      dsimp [sqDist, sqNorm, dot, vb, vc, vsub]; ring
    dsimp [x2]; rw [h1, hRc]; field_simp [hR2_pos.ne']; ring
  have harea_eq : VoronoiStarArea.area h = R2 * |y2 * (1 - x1) - y1 * (1 - x2)| / 2 := by
    have hhv : h.val = {a, b, c} := face_vertices_of_three D.normalizedCover h hab hca.symm hbc ha hb hc
    have hperm : ∀ p q r : Fin D.m, (orient (D.center p) (D.center q) (D.center r) =
          orient (D.center a) (D.center b) (D.center c) ∨
        orient (D.center p) (D.center q) (D.center r) =
          -orient (D.center a) (D.center b) (D.center c)) →
        0 < orient (D.center p) (D.center q) (D.center r) →
        orient (D.center p) (D.center q) (D.center r) =
          |orient (D.center a) (D.center b) (D.center c)| := fun _ _ _ ho hp => by
      rcases ho with h1 | h1 <;> rw [h1] at hp ⊢
      · exact (abs_of_pos hp).symm
      · rw [abs_of_neg (by linarith)]
    have hma : (positiveTriangle h).a ∈ h.val := by
      rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hmb : (positiveTriangle h).b ∈ h.val := by
      rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hmc : (positiveTriangle h).c ∈ h.val := by
      rw [← positiveTriangle_vertices]; simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have ht := positiveTriangle_valid D.normalizedCover h
    have hor_abs : orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
        (D.center (positiveTriangle h).c) = |orient (D.center a) (D.center b) (D.center c)| := by
      have hp := positiveTriangle_positive D.normalizedCover h
      rw [hhv] at hma hmb hmc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
      rcases hma with p | p | p <;> rcases hmb with q | q | q <;> rcases hmc with r | r | r
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inl rfl) hp
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inr (by dsimp [orient, cross, vsub]; ring)) hp
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inr (by dsimp [orient, cross, vsub]; ring)) hp
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inl (by dsimp [orient, cross, vsub]; ring)) hp
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inl (by dsimp [orient, cross, vsub]; ring)) hp
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · rw [p, q, r] at hp ⊢; exact hperm _ _ _ (Or.inr (by dsimp [orient, cross, vsub]; ring)) hp
      · exact (ht.2.1.ne (q.trans r.symm)).elim
      · exact (ht.2.2.ne (r.trans p.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
      · exact (ht.1.ne (p.trans q.symm)).elim
    have hcross_id : orient (D.center a) (D.center b) (D.center c) =
        R2 * (y2 * (1 - x1) - y1 * (1 - x2)) := by
      have h1 : (y2 * (1 - x1) - y1 * (1 - x2)) * R2 ^ 2 =
          R2 * orient (D.center a) (D.center b) (D.center c) := by
        have hvb : R2 = ((D.center b).1 - w.1) ^ 2 + ((D.center b).2 - w.2) ^ 2 := rfl
        have hne : R2 ≠ 0 := hR2_pos.ne'
        simp only [x1, y1, x2, y2, orient, cross, dot, va, vb, vc, vsub]
        field_simp [hne]; rw [hvb]; ring
      have h2 : R2 * (R2 * (y2 * (1 - x1) - y1 * (1 - x2))) =
          R2 * orient (D.center a) (D.center b) (D.center c) := by linarith
      exact (mul_left_cancel₀ hR2_pos.ne' h2).symm
    unfold VoronoiStarArea.area
    have hab_e : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
        ((positiveTriangle h).b, (positiveTriangle h).c) := fun hh => ht.1.ne (congrArg Prod.fst hh)
    have hac_e : ((positiveTriangle h).a, (positiveTriangle h).b) ≠
        ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.2.ne (congrArg Prod.fst hh).symm
    have hbc_e : ((positiveTriangle h).b, (positiveTriangle h).c) ≠
        ((positiveTriangle h).c, (positiveTriangle h).a) := fun hh => ht.2.1.ne (congrArg Prod.fst hh)
    have hsum : (∑ e ∈ directedEdges (positiveTriangle h), cross (D.base.center e.1) (D.base.center e.2)) =
        orient (D.center (positiveTriangle h).a) (D.center (positiveTriangle h).b)
          (D.center (positiveTriangle h).c) := by
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hab_e, hac_e, hbc_e, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    rw [hsum, hor_abs, hcross_id, abs_mul, abs_of_pos hR2_pos]
  -- Core trig inequality: `((1-x1)+(1-x2))/2 + |y2*(1-x1) - y1*(1-x2)|/2 ≤ 3/2 + √2`.
  have hx1_bd : -1 ≤ x1 ∧ x1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx2_bd : -1 ≤ x2 ∧ x2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  let α : ℝ := Real.arccos x1 / 2
  let β : ℝ := Real.arccos x2 / 2
  have hα0 : 0 ≤ α := div_nonneg (Real.arccos_nonneg x1) (by norm_num)
  have hα2 : α ≤ Real.pi / 2 := by
    have := Real.arccos_le_pi x1; dsimp [α]; linarith
  have hβ0 : 0 ≤ β := div_nonneg (Real.arccos_nonneg x2) (by norm_num)
  have hβ2 : β ≤ Real.pi / 2 := by
    have := Real.arccos_le_pi x2; dsimp [β]; linarith
  have hsinα_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (hα2.trans (by linarith [Real.pi_pos]))
  have hcosα_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα2⟩
  have hsinβ_nn : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (hβ2.trans (by linarith [Real.pi_pos]))
  have hcosβ_nn : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ2⟩
  have hx1_eq : 1 - x1 = 2 * Real.sin α ^ 2 := by
    have hc : Real.cos (2 * α) = x1 := by
      rw [show 2 * α = Real.arccos x1 by dsimp [α]; ring]
      exact Real.cos_arccos hx1_bd.1 hx1_bd.2
    rw [← hc, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq α]
  have hx2_eq : 1 - x2 = 2 * Real.sin β ^ 2 := by
    have hc : Real.cos (2 * β) = x2 := by
      rw [show 2 * β = Real.arccos x2 by dsimp [β]; ring]
      exact Real.cos_arccos hx2_bd.1 hx2_bd.2
    rw [← hc, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq β]
  have hy1_abs : |y1| = 2 * Real.sin α * Real.cos α := by
    have hcα : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hsq : |y1| ^ 2 = (2 * Real.sin α * Real.cos α) ^ 2 := by
      rw [sq_abs]
      calc y1 ^ 2 = (1 - x1) * (2 - (1 - x1)) := by linarith [hnorm1]
        _ = (2 * Real.sin α ^ 2) * (2 - 2 * Real.sin α ^ 2) := by rw [hx1_eq]
        _ = 4 * Real.sin α ^ 2 * (1 - Real.sin α ^ 2) := by ring
        _ = 4 * Real.sin α ^ 2 * Real.cos α ^ 2 := by rw [hcα]
        _ = (2 * Real.sin α * Real.cos α) ^ 2 := by ring
    exact (sq_eq_sq₀ (abs_nonneg y1) (by positivity)).mp hsq
  have hy2_abs : |y2| = 2 * Real.sin β * Real.cos β := by
    have hcβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    have hsq : |y2| ^ 2 = (2 * Real.sin β * Real.cos β) ^ 2 := by
      rw [sq_abs]
      calc y2 ^ 2 = (1 - x2) * (2 - (1 - x2)) := by linarith [hnorm2]
        _ = (2 * Real.sin β ^ 2) * (2 - 2 * Real.sin β ^ 2) := by rw [hx2_eq]
        _ = 4 * Real.sin β ^ 2 * (1 - Real.sin β ^ 2) := by ring
        _ = 4 * Real.sin β ^ 2 * Real.cos β ^ 2 := by rw [hcβ]
        _ = (2 * Real.sin β * Real.cos β) ^ 2 := by ring
    exact (sq_eq_sq₀ (abs_nonneg y2) (by positivity)).mp hsq
  have hdet_le : |y2 * (1 - x1) - y1 * (1 - x2)| ≤
      4 * Real.sin α * Real.sin β * Real.sin (α + β) := by
    have htri : |y2 * (1 - x1) - y1 * (1 - x2)| ≤ |y2| * (1 - x1) + |y1| * (1 - x2) := by
      calc |y2 * (1 - x1) - y1 * (1 - x2)|
          ≤ |y2 * (1 - x1)| + |y1 * (1 - x2)| := abs_sub _ _
        _ = |y2| * |1 - x1| + |y1| * |1 - x2| := by rw [abs_mul, abs_mul]
        _ = |y2| * (1 - x1) + |y1| * (1 - x2) := by
            have h1nn : 0 ≤ 1 - x1 := by linarith [hx1_bd.2]
            have h2nn : 0 ≤ 1 - x2 := by linarith [hx2_bd.2]
            rw [abs_of_nonneg h1nn, abs_of_nonneg h2nn]
    rw [hy1_abs, hy2_abs, hx1_eq, hx2_eq] at htri
    rw [Real.sin_add, hx1_eq, hx2_eq]
    calc |y2 * (2 * Real.sin α ^ 2) - y1 * (2 * Real.sin β ^ 2)|
        ≤ 2 * Real.sin β * Real.cos β * (2 * Real.sin α ^ 2) +
          2 * Real.sin α * Real.cos α * (2 * Real.sin β ^ 2) := htri
      _ = 4 * Real.sin α * Real.sin β * (Real.sin α * Real.cos β + Real.cos α * Real.sin β) := by ring
  let θ : ℝ := α + β
  have hcos_d_lo : Real.cos θ ≤ Real.cos (α - β) := by
    have h1 : |α - β| ≤ θ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hθpi : θ ≤ Real.pi := by dsimp [θ]; linarith
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg (α - β), h1.trans hθpi⟩ ⟨by linarith, hθpi⟩ h1
    rwa [Real.cos_abs] at h
  have hcos_d_hi : Real.cos (α - β) ≤ 1 := Real.cos_le_one _
  have hcore_id : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.sin θ =
      1 - Real.sin θ * Real.cos θ + (Real.sin θ - Real.cos θ) * Real.cos (α - β) := by
    have h1 : Real.cos (α - β) - Real.cos (α + β) = 2 * Real.sin α * Real.sin β := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have h2 : Real.cos (α - β) * Real.cos (α + β) = 1 - Real.sin α ^ 2 - Real.sin β ^ 2 := by
      have hca : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
      have hcb : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
      rw [Real.cos_sub, Real.cos_add]
      calc (Real.cos α * Real.cos β + Real.sin α * Real.sin β) *
            (Real.cos α * Real.cos β - Real.sin α * Real.sin β)
          = Real.cos α ^ 2 * Real.cos β ^ 2 - Real.sin α ^ 2 * Real.sin β ^ 2 := by ring
        _ = (1 - Real.sin α ^ 2) * (1 - Real.sin β ^ 2) - Real.sin α ^ 2 * Real.sin β ^ 2 := by rw [hca, hcb]
        _ = 1 - Real.sin α ^ 2 - Real.sin β ^ 2 := by ring
    dsimp [θ]
    calc Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.sin (α + β)
        = (1 - Real.cos (α - β) * Real.cos (α + β)) +
          (Real.cos (α - β) - Real.cos (α + β)) * Real.sin (α + β) := by rw [h1, h2]; ring
      _ = 1 - Real.sin (α + β) * Real.cos (α + β) +
          (Real.sin (α + β) - Real.cos (α + β)) * Real.cos (α - β) := by ring
  have hcore_le : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.sin θ ≤
      3 / 2 + Real.sqrt 2 := by
    rw [hcore_id]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    by_cases hsign : Real.sin θ - Real.cos θ ≤ 0
    · have hle : (Real.sin θ - Real.cos θ) * Real.cos (α - β) ≤
          (Real.sin θ - Real.cos θ) * Real.cos θ := mul_le_mul_of_nonpos_left hcos_d_lo hsign
      have hsin_le : Real.sin θ ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.cos θ)]
      linarith
    · push Not at hsign
      have hle : (Real.sin θ - Real.cos θ) * Real.cos (α - β) ≤ Real.sin θ - Real.cos θ := by
        calc (Real.sin θ - Real.cos θ) * Real.cos (α - β)
            ≤ (Real.sin θ - Real.cos θ) * 1 := mul_le_mul_of_nonneg_left hcos_d_hi hsign.le
          _ = Real.sin θ - Real.cos θ := mul_one _
      have hsq : (Real.sin θ - Real.cos θ) ^ 2 ≤ 2 := by
        have hnn : 0 ≤ (Real.sin θ + Real.cos θ) ^ 2 := sq_nonneg _
        linarith
      have ht_le : Real.sin θ - Real.cos θ ≤ Real.sqrt 2 :=
        (Real.le_sqrt (by linarith) (by norm_num)).mpr hsq
      linarith
  have hscaled : ((1 - x1) + (1 - x2)) / 2 + |y2 * (1 - x1) - y1 * (1 - x2)| / 2 ≤
      3 / 2 + Real.sqrt 2 := by
    linarith [hx1_eq, hx2_eq, hdet_le, hcore_le]
  rw [hsd1, hsd2, harea_eq]
  have hstep : 2 * R2 * (1 - x1) / 4 + 2 * R2 * (1 - x2) / 4 +
      R2 * |y2 * (1 - x1) - y1 * (1 - x2)| / 2 =
      R2 * (((1 - x1) + (1 - x2)) / 2 + |y2 * (1 - x1) - y1 * (1 - x2)| / 2) := by ring
  rw [hstep]
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc R2 * (((1 - x1) + (1 - x2)) / 2 + |y2 * (1 - x1) - y1 * (1 - x2)| / 2)
      ≤ R2 * (3 / 2 + Real.sqrt 2) := mul_le_mul_of_nonneg_left hscaled hR2_pos.le
    _ ≤ D.rho ^ 2 * (3 / 2 + Real.sqrt 2) := mul_le_mul_of_nonneg_right hR2_le (by linarith)
    _ = (3 / 2 + Real.sqrt 2) * D.rho ^ 2 := mul_comm _ _

theorem shared_outer_const_le : (3 / 2 + Real.sqrt 2 : ℝ) ≤ 2 * C1 - A0 := by
  have hs2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA0 := A0_bounds.2
  unfold C1; linarith

set_option maxHeartbeats 400000 in
/-- **Lemma 2B Scoped to `innerFaces D`**: any adjacent pair of degree-4 deep sites
produces 10 distinct faces ALL lying in `innerFaces D` with combined deficit
at least `(10 * A0 - 4 * C1) * D.rho² > (438838 / 10^5) * D.rho²`. -/
theorem lemma_2B_adjacent_deg4_deep_inner_deficit (D : RadialStrictVoronoiCover 30 radius)
    {d₁ d₂ : Fin D.m} (hd₁ : d₁ ∈ DeepSites D) (hd₂ : d₂ ∈ DeepSites D)
    (hadj : VoronoiAdjacent D.center d₁ d₂)
    (hdeg₁ : siteDegree D d₁ = 4) (hdeg₂ : siteDegree D d₂ = 4) :
    (10 * A0 - 4 * C1) * D.rho ^ 2 ≤ innerAreaDeficit D := by
  have hd₁_int : d₁ ∈ D.interiorSites := DeepSites_subset_interior D hd₁
  have hd₂_int : d₂ ∈ D.interiorSites := DeepSites_subset_interior D hd₂
  have hd₁₂ : d₁ ≠ d₂ := hadj.1
  have hpair_card : (Finset.univ.filter (fun f : D.Face => d₁ ∈ f.val ∧ d₂ ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover ((mem_interiorSites_iff D d₁).mp hd₁_int) hadj
  obtain ⟨fu, fv, huv_face, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : d₁ ∈ fu.val ∧ d₂ ∈ fu.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : d₁ ∈ fv.val ∧ d₂ ∈ fv.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, hud₁, hud₂⟩ := face_exists_third fu d₁ d₂
  obtain ⟨v, hv_fv, hvd₁, hvd₂⟩ := face_exists_third fv d₁ d₂
  have hfu_val : fu.val = {d₁, d₂, u} :=
    face_vertices_of_three D.normalizedCover fu hd₁₂ hud₁.symm hud₂.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {d₁, d₂, v} :=
    face_vertices_of_three D.normalizedCover fv hd₁₂ hvd₁.symm hvd₂.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => huv_face (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  have hd₁u := adjacent_of_face D fu hud₁.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hd₁v := adjacent_of_face D fv hvd₁.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  have hd₂u := adjacent_of_face D fu hud₂.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hd₂v := adjacent_of_face D fv hvd₂.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  obtain ⟨w₁, hd₁w₁, hw₁d₂, hw₁u, hw₁v, hno_d₂w₁, hg₁u_m, hg₁v_m⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points ((mem_interiorSites_iff D d₁).mp hd₁_int)
      hdeg₁ hadj hd₁u hd₁v hud₂.symm hvd₂.symm huv (hfu_val ▸ fu.prop) (hfv_val ▸ fv.prop)
  have hfu_2 : ({d₂, d₁, u} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({d₂, d₁, u} : Finset (Fin D.m)) = fu.val := by rw [hfu_val]; ext x; simp; tauto
    exact this ▸ fu.prop
  have hfv_2 : ({d₂, d₁, v} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({d₂, d₁, v} : Finset (Fin D.m)) = fv.val := by rw [hfv_val]; ext x; simp; tauto
    exact this ▸ fv.prop
  obtain ⟨w₂, hd₂w₂, hw₂d₁, hw₂u, hw₂v, hno_d₁w₂, hg₂u_m, hg₂v_m⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points ((mem_interiorSites_iff D d₂).mp hd₂_int)
      hdeg₂ hadj.symm hd₂u hd₂v hud₁.symm hvd₁.symm huv hfu_2 hfv_2
  let g₁u : D.Face := ⟨{d₁, u, w₁}, hg₁u_m⟩
  let g₁v : D.Face := ⟨{d₁, v, w₁}, hg₁v_m⟩
  let g₂u : D.Face := ⟨{d₂, u, w₂}, hg₂u_m⟩
  let g₂v : D.Face := ⟨{d₂, v, w₂}, hg₂v_m⟩
  have hg₁u : g₁u.val = {d₁, u, w₁} := rfl
  have hg₁v : g₁v.val = {d₁, v, w₁} := rfl
  have hg₂u : g₂u.val = {d₂, u, w₂} := rfl
  have hg₂v : g₂v.val = {d₂, v, w₂} := rfl
  have h6_1 : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_2 : fu ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_3 : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_4 : fu ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_5 : fv ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_6 : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_7 : fv ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_8 : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_9 : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (by rw [hg₁u]; simp) (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm])
  have h6_10 : g₁u ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_11 : g₁u ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_12 : g₁v ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_13 : g₁v ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_14 : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (by rw [hg₂u]; simp) (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm])
  let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  have hw₁₂ : w₁ ≠ w₂ := fun heq => by
    subst heq
    refine closed_face_set_false S₆ fu (by simp [S₆]) fun f hf a b hab ha hb => ?_
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, by simp [S₆], huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, by simp [S₆], h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, by simp [S₆], huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, by simp [S₆], h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, by simp [S₆], h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, by simp [S₆], h6_10.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_10.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, by simp [S₆], h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, by simp [S₆], h6_13.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_13.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, by simp [S₆], h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fu, by simp [S₆], h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₁u, by simp [S₆], h6_10, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂v, by simp [S₆], h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁u, by simp [S₆], h6_10, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, by simp [S₆], h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fv, by simp [S₆], h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₁v, by simp [S₆], h6_13, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂u, by simp [S₆], h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁v, by simp [S₆], h6_13, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact (hab rfl).elim
  have hno_uv : ¬ VoronoiAdjacent D.center u v := by
    intro huv_adj
    obtain ⟨fuv, hfuv⟩ := three_cycle_is_face D hd₁u huv_adj hd₁v.symm
    obtain ⟨p1⟩ := build_deg4_patch D hd₁ hdeg₁
    obtain ⟨i0, hi0⟩ := p1.finF_all fu (by rw [hfu_val]; simp)
    obtain ⟨i1, hi1⟩ := p1.finF_all fv (by rw [hfv_val]; simp)
    obtain ⟨i2, hi2⟩ := p1.finF_all g₁u (by rw [hg₁u]; simp)
    obtain ⟨i3, hi3⟩ := p1.finF_all g₁v (by rw [hg₁v]; simp)
    obtain ⟨i4, hi4⟩ := p1.finF_all fuv (by rw [hfuv]; simp)
    -- 5 distinct faces in a 4-element `Fin 4`.
    have hf1 : fuv ≠ fu := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hfuv]; simp [hd₁₂.symm, hud₂.symm, hvd₂.symm]) |>.symm
    have hf2 : fuv ≠ fv := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hfuv]; simp [hd₁₂.symm, hud₂.symm, hvd₂.symm]) |>.symm
    have hf3 : fuv ≠ g₁u := face_ne_of_not_mem (x := w₁) (by rw [hg₁u]; simp) (by rw [hfuv]; simp [hd₁w₁.1.symm, hw₁u, hw₁v]) |>.symm
    have hf4 : fuv ≠ g₁v := face_ne_of_not_mem (x := w₁) (by rw [hg₁v]; simp) (by rw [hfuv]; simp [hd₁w₁.1.symm, hw₁u, hw₁v]) |>.symm
    have hc : ({fu, fv, g₁u, g₁v, fuv} : Finset D.Face).card = 5 := by
      simp [huv_face, h6_1, h6_2, h6_5, h6_6, h6_9, hf1.symm, hf2.symm, hf3.symm, hf4.symm]
    have hsub : ({fu, fv, g₁u, g₁v, fuv} : Finset D.Face) ⊆ Finset.univ.image p1.finF := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0.symm⟩
      · exact Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, hi1.symm⟩
      · exact Finset.mem_image.mpr ⟨i2, Finset.mem_univ _, hi2.symm⟩
      · exact Finset.mem_image.mpr ⟨i3, Finset.mem_univ _, hi3.symm⟩
      · exact Finset.mem_image.mpr ⟨i4, Finset.mem_univ _, hi4.symm⟩
    have hle := Finset.card_le_card hsub
    have himg : (Finset.univ.image p1.finF).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    omega
  have hno_w₁₂ : ¬ VoronoiAdjacent D.center w₁ w₂ := by
    intro hw_adj
    obtain ⟨fuw, hfuw⟩ := three_cycle_is_face D
      (adjacent_of_face D g₁u hw₁u.symm (by rw [hg₁u]; simp) (by rw [hg₁u]; simp))
      hw_adj
      (adjacent_of_face D g₂u hw₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp))
    obtain ⟨fvw, hfvw⟩ := three_cycle_is_face D
      (adjacent_of_face D g₁v hw₁v.symm (by rw [hg₁v]; simp) (by rw [hg₁v]; simp))
      hw_adj
      (adjacent_of_face D g₂v hw₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp))
    let S₈ : Finset D.Face := insert fuw (insert fvw S₆)
    have hne_uw_vw : fuw ≠ fvw := face_ne_of_not_mem (x := u) (by rw [hfuw]; simp) (by rw [hfvw]; simp [huv, hw₁u.symm, hw₂u.symm])
    have hnotS₆ (f : D.Face) (hw1 : w₁ ∈ f.val) (hw2 : w₂ ∈ f.val) : f ∉ S₆ := fun hm => by
      simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfu_val] at hw1; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw1
      · rw [hfv_val] at hw1; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw1
      · rw [hg₁u] at hw2; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw2
      · rw [hg₁v] at hw2; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw2
      · rw [hg₂u] at hw1; simp [hw₁d₂, hw₁u, hw₁₂] at hw1
      · rw [hg₂v] at hw1; simp [hw₁d₂, hw₁v, hw₁₂] at hw1
    have hnuw : fuw ∉ S₆ := hnotS₆ fuw (by rw [hfuw]; simp) (by rw [hfuw]; simp)
    have hnvw : fvw ∉ S₆ := hnotS₆ fvw (by rw [hfvw]; simp) (by rw [hfvw]; simp)
    have hm_uw : fuw ∈ S₈ := Finset.mem_insert_self _ _
    have hm_vw : fvw ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm_fu : fu ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hm_fv : fv ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hm_g1u : g₁u ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hm_g1v : g₁v ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
    have hm_g2u : g₂u ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
    have hm_g2v : g₂v ∈ S₈ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
    have hs6_fu : fu ∈ S₆ := Finset.mem_insert_self _ _
    have hs6_fv : fv ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hs6_g1u : g₁u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hs6_g1v : g₁v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hs6_g2u : g₂u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hs6_g2v : g₂v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    refine closed_face_set_false S₈ fu hm_fu fun f hf a b hab ha hb => ?_
    simp only [S₈, S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfuw] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨g₁u, hm_g1u, fun h => hnuw (h ▸ hs6_g1u), by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, hm_g2u, fun h => hnuw (h ▸ hs6_g2u), by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, hm_g1u, fun h => hnuw (h ▸ hs6_g1u), by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, hne_uw_vw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₂u, hm_g2u, fun h => hnuw (h ▸ hs6_g2u), by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fvw, hm_vw, hne_uw_vw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
    · rw [hfvw] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨g₁v, hm_g1v, fun h => hnvw (h ▸ hs6_g1v), by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, hm_g2v, fun h => hnvw (h ▸ hs6_g2v), by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, hm_g1v, fun h => hnvw (h ▸ hs6_g1v), by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, hne_uw_vw, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₂v, hm_g2v, fun h => hnvw (h ▸ hs6_g2v), by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fuw, hm_uw, hne_uw_vw, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact (hab rfl).elim
    · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ hs6_g1u), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ hs6_g1u), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g1v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g1v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ by simp [S₆]), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      · exact ⟨fuw, hm_uw, fun h => hnuw (h ▸ by simp [S₆]), by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      · exact (hab rfl).elim
    · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
      · exact (hab rfl).elim
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g2v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      · exact ⟨fvw, hm_vw, fun h => hnvw (h ▸ hs6_g2v), by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      · exact (hab rfl).elim
  have hu_int := deep_neighbor_mem_interior D hd₁ hd₁u
  have hv_int := deep_neighbor_mem_interior D hd₁ hd₁v
  have hw₁_int := deep_neighbor_mem_interior D hd₁ hd₁w₁
  have hw₂_int := deep_neighbor_mem_interior D hd₂ hd₂w₂
  obtain ⟨h₁, hh₁_ne, hh₁_u, hh₁_w₁⟩ :=
    interior_edge_second_face_of_mem D hu_int g₁u (by rw [hg₁u]; simp) (by rw [hg₁u]; simp) hw₁u.symm
  obtain ⟨h₂, hh₂_ne, hh₂_v, hh₂_w₁⟩ :=
    interior_edge_second_face_of_mem D hv_int g₁v (by rw [hg₁v]; simp) (by rw [hg₁v]; simp) hw₁v.symm
  obtain ⟨h₃, hh₃_ne, hh₃_v, hh₃_w₂⟩ :=
    interior_edge_second_face_of_mem D hv_int g₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp) hw₂v.symm
  obtain ⟨h₄, hh₄_ne, hh₄_u, hh₄_w₂⟩ :=
    interior_edge_second_face_of_mem D hu_int g₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp) hw₂u.symm
  -- Distinctness of `h₁..h₄` and `S₆` (exact same as `StarAreaReduction.lemma_2B_adjacent_deg4_deep_deficit`)
  have hnotS₆_of_w₁ (h : D.Face) (hw : w₁ ∈ h.val) (hn1 : h ≠ g₁u) (hn2 : h ≠ g₁v) : h ∉ S₆ := fun hm => by
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
    · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
    · exact hn1 rfl
    · exact hn2 rfl
    · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
    · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw
  have hnotS₆_of_w₂ (h : D.Face) (hw : w₂ ∈ h.val) (hn1 : h ≠ g₂u) (hn2 : h ≠ g₂v) : h ∉ S₆ := fun hm => by
    simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
    · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
    · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
    · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
    · exact hn1 rfl
    · exact hn2 rfl
  have hh₁_nS6 := hnotS₆_of_w₁ h₁ hh₁_w₁ hh₁_ne (face_ne_of_not_mem hh₁_u (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm]))
  have hh₂_nS6 := hnotS₆_of_w₁ h₂ hh₂_w₁ (face_ne_of_not_mem hh₂_v (by rw [hg₁u]; simp [hvd₁, huv.symm, hw₁v.symm])) hh₂_ne
  have hh₃_nS6 := hnotS₆_of_w₂ h₃ hh₃_w₂ (face_ne_of_not_mem hh₃_v (by rw [hg₂u]; simp [hvd₂, huv.symm, hw₂v.symm])) hh₃_ne
  have hh₄_nS6 := hnotS₆_of_w₂ h₄ hh₄_w₂ hh₄_ne (face_ne_of_not_mem hh₄_u (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm]))
  have hh₁₂ : h₁ ≠ h₂ := fun h => hno_uv (adjacent_of_face D h₁ huv hh₁_u (h ▸ hh₂_v))
  have hh₃₄ : h₃ ≠ h₄ := fun h => hno_uv (adjacent_of_face D h₃ huv (h ▸ hh₄_u) hh₃_v)
  have hh₂₃ : h₂ ≠ h₃ := fun h => hno_w₁₂ (adjacent_of_face D h₂ hw₁₂ hh₂_w₁ (h ▸ hh₃_w₂))
  have hh₁₄ : h₁ ≠ h₄ := fun h => hno_w₁₂ (adjacent_of_face D h₁ hw₁₂ hh₁_w₁ (h ▸ hh₄_w₂))
  have hh₁₃ : h₁ ≠ h₃ := fun h => by
    have hsub : ({u, w₁, v, w₂} : Finset (Fin D.m)) ⊆ h₁.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh₁_u, hh₁_w₁, h ▸ hh₃_v, h ▸ hh₃_w₂]
    have h4c : ({u, w₁, v, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁u.symm, huv, hw₂u.symm, hw₁v, hw₁₂, hw₂v.symm]
    have := Finset.card_le_card hsub; rw [h4c, h₁.card] at this; omega
  have hh₂₄ : h₂ ≠ h₄ := fun h => by
    have hsub : ({v, w₁, u, w₂} : Finset (Fin D.m)) ⊆ h₂.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh₂_v, hh₂_w₁, h ▸ hh₄_u, h ▸ hh₄_w₂]
    have h4c : ({v, w₁, u, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁v.symm, huv.symm, hw₂v.symm, hw₁u, hw₁₂, hw₂u.symm]
    have := Finset.card_le_card hsub; rw [h4c, h₂.card] at this; omega
  -- `∑ S₆ area ≤ (|uw₁|² + |w₁v|² + |vw₂|² + |w₂u|²) / 4` via `quad_boundary_area_le`.
  have hS₆_area : (∑ f ∈ S₆, VoronoiStarArea.area f) ≤
      (sqDist (D.center u) (D.center w₁) + sqDist (D.center w₁) (D.center v) +
       sqDist (D.center v) (D.center w₂) + sqDist (D.center w₂) (D.center u)) / 4 := by
    have hrot_g₁u : g₁u.val = {d₁, u, w₁} := hg₁u
    have hswp_g₁v : g₁v.val = {d₁, w₁, v} := by rw [hg₁v, Finset.pair_comm]
    have hrot_g₂v : g₂v.val = {d₂, v, w₂} := hg₂v
    have hswp_g₂u : g₂u.val = {d₂, w₂, u} := by rw [hg₂u, Finset.pair_comm]
    have htri_s12 : ∀ (p q r : Fin D.m), ({p, q, r} : Finset (Fin D.m)) = {q, p, r} :=
      fun p q r => by rw [Finset.insert_comm]
    have htri_rotL : ∀ (p q r : Fin D.m), ({p, q, r} : Finset (Fin D.m)) = {r, q, p} :=
      fun p q r => by rw [Finset.pair_comm, Finset.insert_comm, Finset.pair_comm]
    have hs1 := dir_share_edge hrot_g₁u hswp_g₁v h6_9 hw₁v hud₁.symm hd₁w₁.1 hvd₁.symm
    have hstep23 :
        ((w₁, v) ∈ directedEdges (positiveTriangle g₁v) → (v, w₂) ∈ directedEdges (positiveTriangle g₂v)) ∧
        ((v, w₁) ∈ directedEdges (positiveTriangle g₁v) → (w₂, v) ∈ directedEdges (positiveTriangle g₂v)) := by
      have hg₁v_r1 : g₁v.val = {w₁, v, d₁} := by rw [hg₁v, htri_rotL]
      have hg₁v_r2 : g₁v.val = {v, w₁, d₁} := by rw [hg₁v_r1, htri_s12]
      have hfv_r1 : fv.val = {d₁, v, d₂} := by rw [hfv_val, Finset.pair_comm]
      have hfv_r2 : fv.val = {v, d₁, d₂} := by rw [hfv_r1, htri_s12]
      have hg₂v_r1 : g₂v.val = {d₂, v, w₂} := hg₂v
      have hg₂v_r2 : g₂v.val = {v, d₂, w₂} := by rw [hg₂v, htri_s12]
      constructor
      · intro hwv_g
        have hvd₁_g := (next_edge_of_face g₁v hg₁v_r1 hvd₁ hd₁w₁.1 hwv_g).1
        have hd₁v_f : (d₁, v) ∈ directedEdges (positiveTriangle fv) := by
          have hor := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle fv) (positiveTriangle_valid D.normalizedCover fv) v d₁).mpr
            ⟨hvd₁, by rw [positiveTriangle_vertices, hfv_val]; simp,
              by rw [positiveTriangle_vertices, hfv_val]; simp⟩
          rcases hor with hf | hr
          · exact (h6_6.symm (directed_edge_unique D.normalizedCover g₁v fv (v, d₁) hvd₁_g hf)).elim
          · exact hr
        have hvd₂_f := (next_edge_of_face fv hfv_r1 hvd₂ hd₁₂.symm hd₁v_f).1
        have hd₂v_g2 : (d₂, v) ∈ directedEdges (positiveTriangle g₂v) := by
          have hor := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle g₂v) (positiveTriangle_valid D.normalizedCover g₂v) v d₂).mpr
            ⟨hvd₂, by rw [positiveTriangle_vertices, hg₂v]; simp,
              by rw [positiveTriangle_vertices, hg₂v]; simp⟩
          rcases hor with hf | hr
          · exact (h6_8 (directed_edge_unique D.normalizedCover fv g₂v (v, d₂) hvd₂_f hf)).elim
          · exact hr
        exact (next_edge_of_face g₂v hg₂v_r1 hw₂v.symm hd₂w₂.1.symm hd₂v_g2).1
      · intro hvw_g
        have hd₁v_g := (next_edge_of_face g₁v hg₁v_r2 hd₁w₁.1.symm hvd₁.symm hvw_g).2
        have hvd₁_f : (v, d₁) ∈ directedEdges (positiveTriangle fv) := by
          have hm1 : d₁ ∈ (positiveTriangle fv).vertices := by
            rw [positiveTriangle_vertices, hfv_val]; exact Finset.mem_insert_self _ _
          have hm2 : v ∈ (positiveTriangle fv).vertices := by
            rw [positiveTriangle_vertices, hfv_val]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hpair := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle fv) (positiveTriangle_valid D.normalizedCover fv) d₁ v).mpr
            ⟨hvd₁.symm, hm1, hm2⟩
          rcases hpair with hf | hr
          · exact (h6_6.symm (directed_edge_unique D.normalizedCover g₁v fv (d₁, v) hd₁v_g hf)).elim
          · exact hr
        have hd₂v_f' : (d₂, v) ∈ directedEdges (positiveTriangle fv) :=
          (next_edge_of_face fv hfv_r2 hd₁₂ hvd₂.symm hvd₁_f).2
        have hvd₂_g2 : (v, d₂) ∈ directedEdges (positiveTriangle g₂v) := by
          have hm1 : d₂ ∈ (positiveTriangle g₂v).vertices := by
            rw [positiveTriangle_vertices, hg₂v]; exact Finset.mem_insert_self _ _
          have hm2 : v ∈ (positiveTriangle g₂v).vertices := by
            rw [positiveTriangle_vertices, hg₂v]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hpair := (directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (positiveTriangle g₂v) (positiveTriangle_valid D.normalizedCover g₂v) d₂ v).mpr
            ⟨hvd₂.symm, hm1, hm2⟩
          rcases hpair with hf | hr
          · exact (h6_8 (directed_edge_unique D.normalizedCover fv g₂v (d₂, v) hd₂v_f' hf)).elim
          · exact hr
        exact (next_edge_of_face g₂v hg₂v_r2 hd₂w₂.1 hw₂v hvd₂_g2).2
    have hm_fu : fu ∈ S₆ := Finset.mem_insert_self _ _
    have hm_fv : fv ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm_g1u : g₁u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hm_g1v : g₁v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hm_g2u : g₂u ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hm_g2v : g₂v ∈ S₆ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    exact quad_boundary_area_le S₆ hw₁u.symm hw₁v hw₂v.symm hw₂u huv hw₁₂
      hm_g1u hm_g1v hm_g2v hm_g2u
      (fun g hg hu hw => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
        · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
        · rfl
        · rw [hg₁v] at hu; simp [hud₁, huv, hw₁u.symm] at hu
        · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
        · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw)
      (fun g hg hw hv => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁u] at hw
        · rw [hfv_val] at hw; simp [hd₁w₁.1.symm, hw₁d₂, hw₁v] at hw
        · rw [hg₁u] at hv; simp [hvd₁, huv.symm, hw₁v.symm] at hv
        · rfl
        · rw [hg₂u] at hw; simp [hw₁d₂, hw₁u, hw₁₂] at hw
        · rw [hg₂v] at hw; simp [hw₁d₂, hw₁v, hw₁₂] at hw)
      (fun g hg hv hw => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
        · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
        · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
        · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
        · rw [hg₂u] at hv; simp [hvd₂, huv.symm, hw₂v.symm] at hv
        · rfl)
      (fun g hg hw hu => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂u] at hw
        · rw [hfv_val] at hw; simp [hw₂d₁, hd₂w₂.1.symm, hw₂v] at hw
        · rw [hg₁u] at hw; simp [hw₂d₁, hw₂u, hw₁₂.symm] at hw
        · rw [hg₁v] at hw; simp [hw₂d₁, hw₂v, hw₁₂.symm] at hw
        · rfl
        · rw [hg₂v] at hu; simp [hud₂, huv, hw₂u.symm] at hu)
      (fun f hf a b hab ha hb => by
        simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, huv_face.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inl ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_1.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨g₂u, hm_g2u, h6_3.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact (hab rfl).elim
        · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, huv_face, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inl ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_6.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨g₂v, hm_g2v, h6_8.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact (hab rfl).elim
        · rw [hg₁u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, h6_1, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₁v, hm_g1v, h6_9.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₁v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, h6_6, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₁u, hm_g1u, h6_9, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₂u] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact Or.inl ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inl ⟨fu, hm_fu, h6_3, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₂v, hm_g2v, h6_14.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim
        · rw [hg₂v] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact Or.inl ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inl ⟨fv, hm_fv, h6_8, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
          · exact (hab rfl).elim
          · exact Or.inr (by simp)
          · exact Or.inl ⟨g₂u, hm_g2u, h6_14, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
          · exact Or.inr (by simp)
          · exact (hab rfl).elim)
      ⟨fun h => ⟨hs1.1 h, hstep23.1 (hs1.1 h),
          (dir_share_edge hrot_g₂v hswp_g₂u h6_14.symm hw₂u hvd₂.symm hd₂w₂.1 hud₂.symm).1 (hstep23.1 (hs1.1 h))⟩,
       fun h => ⟨hs1.2 h, hstep23.2 (hs1.2 h),
          (dir_share_edge hrot_g₂v hswp_g₂u h6_14.symm hw₂u hvd₂.symm hd₂w₂.1 hud₂.symm).2 (hstep23.2 (hs1.2 h))⟩⟩
      (by rw [hg₁u]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [hg₁u]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have he1 := external_face_edge_bound D h₁ hw₁u.symm hh₁_u hh₁_w₁
  have he2 := external_face_edge_bound D h₂ hw₁v hh₂_w₁ hh₂_v
  have he3 := external_face_edge_bound D h₃ hw₂v.symm hh₃_v hh₃_w₂
  have he4 := external_face_edge_bound D h₄ hw₂u hh₄_w₂ hh₄_u
  let S₁₀ : Finset D.Face := insert h₁ (insert h₂ (insert h₃ (insert h₄ S₆)))
  have hS₆_card : S₆.card = 6 := by
    simp [S₆, huv_face, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, h6_13, h6_14]
  have hh₄_not : h₄ ∉ S₆ := hh₄_nS6
  have hh₃_not : h₃ ∉ insert h₄ S₆ := by simp [hh₃₄, hh₃_nS6]
  have hh₂_not : h₂ ∉ insert h₃ (insert h₄ S₆) := by simp [hh₂₃, hh₂₄, hh₂_nS6]
  have hh₁_not : h₁ ∉ insert h₂ (insert h₃ (insert h₄ S₆)) := by simp [hh₁₂, hh₁₃, hh₁₄, hh₁_nS6]
  have hS₁₀_card : S₁₀.card = 10 := by
    simp only [S₁₀, Finset.card_insert_of_notMem hh₁_not, Finset.card_insert_of_notMem hh₂_not,
      Finset.card_insert_of_notMem hh₃_not, Finset.card_insert_of_notMem hh₄_not, hS₆_card]
  have hS₁₀_sub : S₁₀ ⊆ innerFaces D := by
    intro f hf
    simp only [S₁₀, S₆, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_inner_of_two_int f hw₁u.symm hh₁_u hh₁_w₁ hu_int hw₁_int
    · exact mem_inner_of_two_int f hw₁v hh₂_w₁ hh₂_v hw₁_int hv_int
    · exact mem_inner_of_two_int f hw₂v.symm hh₃_v hh₃_w₂ hv_int hw₂_int
    · exact mem_inner_of_two_int f hw₂u hh₄_w₂ hh₄_u hw₂_int hu_int
    · exact mem_innerFaces_of_deep D hd₁ f (by rw [hfu_val]; simp)
    · exact mem_innerFaces_of_deep D hd₁ f (by rw [hfv_val]; simp)
    · exact mem_innerFaces_of_deep D hd₁ g₁u (by rw [hg₁u]; simp)
    · exact mem_innerFaces_of_deep D hd₁ g₁v (by rw [hg₁v]; simp)
    · exact mem_innerFaces_of_deep D hd₂ g₂u (by rw [hg₂u]; simp)
    · exact mem_innerFaces_of_deep D hd₂ g₂v (by rw [hg₂v]; simp)
  have hS₁₀_area : (∑ f ∈ S₁₀, VoronoiStarArea.area f) =
      VoronoiStarArea.area h₁ + VoronoiStarArea.area h₂ +
        VoronoiStarArea.area h₃ + VoronoiStarArea.area h₄ +
        (∑ f ∈ S₆, VoronoiStarArea.area f) := by
    simp only [S₁₀, Finset.sum_insert hh₁_not, Finset.sum_insert hh₂_not,
      Finset.sum_insert hh₃_not, Finset.sum_insert hh₄_not]; ring
  have hS₁₀_def : (10 * A0 - 4 * C1) * D.rho ^ 2 ≤
      ∑ f ∈ S₁₀, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS₁₀_card, nsmul_eq_mul, hS₁₀_area]
    push_cast; linarith
  exact hS₁₀_def.trans (Finset.sum_le_sum_of_subset_of_nonneg hS₁₀_sub
    fun f _ _ => face_deficit_nonneg D.normalizedCover f)

/-- Elementary upper bound on squared distance between any two vertices of a Voronoi face. -/
private theorem face_edge_sqDist_le_four_rho_sq (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) {a b : Fin D.m} (ha : a ∈ f.val) (hb : b ∈ f.val) :
    sqDist (D.center a) (D.center b) ≤ 4 * D.rho ^ 2 := by
  let w := D.witness f
  have h1 : sqDist (D.center a) w ≤ D.rho ^ 2 := by rw [sqDist_swap]; exact D.witness_rods f ha
  have h2 : sqDist (D.center b) w ≤ D.rho ^ 2 := by rw [sqDist_swap]; exact D.witness_rods f hb
  have htri : sqDist (D.center a) (D.center b) ≤
      2 * (sqDist (D.center a) w + sqDist (D.center b) w) := by
    dsimp [sqDist, sqNorm, vsub]
    nlinarith [sq_nonneg ((D.center a).1 - w.1 + ((D.center b).1 - w.1)),
               sq_nonneg ((D.center a).2 - w.2 + ((D.center b).2 - w.2))]
  linarith

/-- For any incident face `fi` at `v` with `fi.val = {v, x, y}`, the opposite edge `{x, y}`
has `sqDist x y / 4 ≤ sin²(faceAngle fi) * D.rho²`. -/
private theorem opposite_sqDist_div_four_le (D : RadialStrictVoronoiCover 30 radius)
    {v x y : Fin D.m} (fi : IncidentFace D.center v)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hx : x ∈ fi.val.val) (hy : y ∈ fi.val.val) :
    sqDist (D.center x) (D.center y) / 4 ≤
      Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 * D.rho ^ 2 := by
  have heq_f : fi.val.val = {v, VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} :=
    VoronoiStarBudget.face_eq fi
  have hsub : ({x, y} : Finset (Fin D.m)) ⊆
      {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    have hq_in : q ∈ fi.val.val := by rcases hq with rfl | rfl <;> assumption
    rw [heq_f] at hq_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
    rcases hq_in with rfl | h1 | h2
    · rcases hq with h | h; exact (hxv h.symm).elim; exact (hyv h.symm).elim
    · exact Or.inl h1
    · exact Or.inr h2
  have hne_o : VoronoiStarBudget.other fi 0 ≠ VoronoiStarBudget.other fi 1 := by
    intro h
    have hle : fi.val.val.card ≤ 2 := by
      rw [heq_f, h, show ({v, VoronoiStarBudget.other fi 1, VoronoiStarBudget.other fi 1} :
        Finset (Fin D.m)) = {v, VoronoiStarBudget.other fi 1} by ext q; simp]
      exact Finset.card_le_two
    have := fi.val.card; omega
  have hpair : ({x, y} : Finset (Fin D.m)) =
      {VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, Finset.card_pair hne_o])
  have hsq_eq : sqDist (D.center x) (D.center y) = (VoronoiStarBudget.oppositeLength fi) ^ 2 := by
    have hx' : x ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) :=
      by rw [← hpair]; simp
    have hy' : y ∈ ({VoronoiStarBudget.other fi 0, VoronoiStarBudget.other fi 1} : Finset (Fin D.m)) :=
      by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    have hlen : (VoronoiStarBudget.oppositeLength fi) ^ 2 =
        sqDist (D.center (VoronoiStarBudget.other fi 0)) (D.center (VoronoiStarBudget.other fi 1)) := by
      simp [VoronoiStarBudget.oppositeLength,
        length_sq, sqDist, sqNorm, vsub]
    rw [hlen]
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact sqDist_swap _ _
    · exact (hxy rfl).elim
  have rr := VoronoiStarBudget.radius_bound D.normalizedCover fi
  have hr2 := mul_self_le_mul_self rr.1 rr.2
  rw [hsq_eq, VoronoiStarBudget.opposite_sine D.normalizedCover fi]
  have hs := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (Real.sin (VoronoiStarBudget.faceAngle fi)))
  nlinarith

/-- Key 5-interval bound at `p = √2 / 2`: for every `θ ∈ [0, π]`,
`sin² θ + height θ - (√2 / 2) * θ ≤ 3 / 2`. -/
private theorem sin_sq_add_height_sub_sqrt2_half_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin θ ^ 2 + VoronoiStarArea.height θ - (Real.sqrt 2 / 2) * θ ≤ 3 / 2 := by
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hA0_hi : VoronoiStarArea.A < (1299039 / 10 ^ 6 : ℝ) := A0_bounds.2
  have hh_le_A0 : VoronoiStarArea.height θ ≤ VoronoiStarArea.A :=
    DiskCovering.N30.Lower.Geometry.DeepGraphClassification.height_le_A0 θ hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  by_cases c1 : θ ≤ Real.pi / 6
  · have hs : Real.sin θ ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hθ.1, Real.pi_pos]) (by linarith [Real.pi_pos]) c1
    have h1 : Real.sin θ ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : VoronoiStarArea.height θ ≤ 1 := by
      unfold VoronoiStarArea.height; nlinarith [Real.cos_le_one θ]
    have h3 : 0 ≤ (Real.sqrt 2 / 2) * θ := mul_nonneg (by positivity) hθ.1
    linarith
  · by_cases c2 : θ ≤ Real.pi / 4
    · have hs : Real.sin θ ≤ Real.sqrt 2 / 2 := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) c2
      have h1 : Real.sin θ ^ 2 ≤ 1 / 2 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith
      have hsup := VoronoiStarArea.supporting (a := Real.pi / 4) (x := θ)
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ
      have hsl : VoronoiStarArea.slope (Real.pi / 4) = Real.sqrt 2 / 2 := by
        unfold VoronoiStarArea.slope; rw [Real.cos_pi_div_four]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hhp : VoronoiStarArea.height (Real.pi / 4) = (1 + Real.sqrt 2) / 2 := by
        unfold VoronoiStarArea.height; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [hsl, hhp] at hsup
      have h3 : (Real.sqrt 2 / 2) * (Real.pi / 4) > 55 / 100 := by nlinarith
      linarith
    · by_cases c3 : θ ≤ Real.pi / 3
      · have hs : Real.sin θ ≤ Real.sqrt 3 / 2 := by
          rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) c3
        have h1 : Real.sin θ ^ 2 ≤ 3 / 4 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith
        have h3 : (Real.sqrt 2 / 2) * (Real.pi / 4) ≤ (Real.sqrt 2 / 2) * θ :=
          mul_le_mul_of_nonneg_left (le_of_not_ge c2) (by positivity)
        have h4 : (555 / 1000 : ℝ) < (Real.sqrt 2 / 2) * (Real.pi / 4) := by nlinarith
        linarith
      · by_cases c4 : θ ≤ 5 * Real.pi / 12
        · have hs : Real.sin θ ≤ Real.sin (5 * Real.pi / 12) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) c4
          have hsin5 : Real.sin (5 * Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
            have hadd : (5 * Real.pi / 12 : ℝ) = Real.pi / 6 + Real.pi / 4 := by ring
            rw [hadd, Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six,
              Real.sin_pi_div_four, Real.cos_pi_div_four]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
                       Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
          have h1 : Real.sin θ ^ 2 ≤ (2 + Real.sqrt 3) / 4 := by
            rw [← hsin5]; nlinarith
          have h3 : (Real.sqrt 2 / 2) * (Real.pi / 3) ≤ (Real.sqrt 2 / 2) * θ :=
            mul_le_mul_of_nonneg_left (le_of_not_ge c3) (by positivity)
          have h4 : (740 / 1000 : ℝ) < (Real.sqrt 2 / 2) * (Real.pi / 3) := by nlinarith
          linarith
        · have h1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
          have h3 : (Real.sqrt 2 / 2) * (5 * Real.pi / 12) ≤ (Real.sqrt 2 / 2) * θ :=
            mul_le_mul_of_nonneg_left (le_of_not_ge c4) (by positivity)
          have h4 : (925 / 1000 : ℝ) < (Real.sqrt 2 / 2) * (5 * Real.pi / 12) := by nlinarith
          linarith

/-- Helper: `L` edge pair injectivity on a `Deg4Patch`. -/
private theorem deg4_link_inj {D : RadialStrictVoronoiCover 30 radius} {z : Fin D.m}
    (p : Deg4Patch D z) :
    Function.Injective (fun i : Fin 4 => ({p.v i, p.v (finRotate 4 i)} : Finset (Fin D.m))) := by
  intro i j hij
  dsimp only at hij
  have hmem' (k : Fin 4) (hk : p.v k ∈ ({p.v j, p.v (finRotate 4 j)} : Finset (Fin D.m))) :
      k = j ∨ k = finRotate 4 j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hk.imp (fun h => p.v_nodup h) (fun h => p.v_nodup h)
  have h1 := hmem' i (by rw [← hij]; simp)
  have h2 := hmem' (finRotate 4 i) (by rw [← hij]; simp)
  fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢

/-- Helper: for two non-adjacent degree-4 deep sites `z₁, z₂` with patches `p₁, p₂`,
`s:= #{i: Fin 4 | ∃ j: Fin 4, L₁ i = L₂ j} ≤ 2` (by `closed_face_set_false` on `S₄₁ ∪ S₄₂`). -/
private theorem deg4_nonadj_shared_links_le_two (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hneq : z₁ ≠ z₂) (hna : ¬ VoronoiAdjacent D.center z₁ z₂)
    (p₁ : Deg4Patch D z₁) (p₂ : Deg4Patch D z₂) :
    (Finset.univ.filter fun i : Fin 4 =>
      ∃ j : Fin 4, ({p₁.v i, p₁.v (finRotate 4 i)} : Finset (Fin D.m)) =
        {p₂.v j, p₂.v (finRotate 4 j)}).card ≤ 2 := by
  let L₁ (i : Fin 4) : Finset (Fin D.m) := {p₁.v i, p₁.v (finRotate 4 i)}
  let L₂ (j : Fin 4) : Finset (Fin D.m) := {p₂.v j, p₂.v (finRotate 4 j)}
  let sh₁ := Finset.univ.filter fun i : Fin 4 => ∃ j : Fin 4, L₁ i = L₂ j
  by_contra hgt
  have hge3 : 3 ≤ sh₁.card := Nat.lt_of_not_ge hgt
  -- If ≥ 3 edges of `L₁` are in `L₂`, then ALL 4 edges of `L₁` are in `L₂` (and vice versa).
  have hmiss : ∀ i₀ : Fin 4, (∀ i : Fin 4, i ≠ i₀ → ∃ j : Fin 4, L₁ i = L₂ j) →
      ∃ j₀ : Fin 4, L₁ i₀ = L₂ j₀ := by
    intro i₀ h3
    obtain ⟨j1, hj1⟩ := h3 (finRotate 4 i₀) (by fin_cases i₀ <;> decide)
    obtain ⟨j2, hj2⟩ := h3 (finRotate 4 (finRotate 4 i₀)) (by fin_cases i₀ <;> decide)
    obtain ⟨j3, hj3⟩ := h3 (finRotate 4 (finRotate 4 (finRotate 4 i₀))) (by fin_cases i₀ <;> decide)
    -- The three edges `L₂ j1, L₂ j2, L₂ j3` are distinct, so the unique remaining `j₀: Fin 4`
    -- has `L₂ j₀` equal to the unique edge joining the two degree-1 endpoints of the path.
    have hL1_inj := deg4_link_inj p₁
    have hL2_inj := deg4_link_inj p₂
    have hj12 : j1 ≠ j2 := fun h => by
      have : finRotate 4 i₀ = finRotate 4 (finRotate 4 i₀) := hL1_inj (hj1.trans (h ▸ hj2.symm))
      fin_cases i₀ <;> simp at this
    have hj23 : j2 ≠ j3 := fun h => by
      have : finRotate 4 (finRotate 4 i₀) = finRotate 4 (finRotate 4 (finRotate 4 i₀)) :=
        hL1_inj (hj2.trans (h ▸ hj3.symm))
      fin_cases i₀ <;> simp at this
    have hj13 : j1 ≠ j3 := fun h => by
      have : finRotate 4 i₀ = finRotate 4 (finRotate 4 (finRotate 4 i₀)) :=
        hL1_inj (hj1.trans (h ▸ hj3.symm))
      fin_cases i₀ <;> simp at this
    have hsum_rem : ∃ j₀ : Fin 4, j₀ ≠ j1 ∧ j₀ ≠ j2 ∧ j₀ ≠ j3 := by
      have hsub : ({j1, j2, j3} : Finset (Fin 4)).card = 3 := by simp [hj12, hj13, hj23]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {j1, j2, j3}) (t := Finset.univ) (by rw [hsub]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₀
      exact ⟨j₀, hj₀.1, hj₀.2.1, hj₀.2.2⟩
    obtain ⟨j₀, h01, h02, h03⟩ := hsum_rem
    -- Count how many of `{j1, j2, j3}` contain each vertex of `L₂ j₀` vs each vertex of `L₁ i₀`:
    -- A vertex `x` lies in `L₂ j₀` iff `x` belongs to `L₂ j1 ∪ L₂ j2 ∪ L₂ j3` and lies in exactly 1 of them.
    -- Wait: in `Fin 4`, every vertex `p₁.v k` is mapped to a unique `φ k: Fin 4` with `p₂.v (φ k) = p₁.v k`.
    have hmem_v (k : Fin 4) : ∃ r : Fin 4, p₂.v r = p₁.v k := by
      have hex_e : ∃ j : Fin 4, p₁.v k ∈ L₂ j := by
        by_cases hA : k = finRotate 4 i₀
        · exact ⟨j1, by rw [hA, ← hj1]; simp [L₁]⟩
        · by_cases hB : k = finRotate 4 (finRotate 4 i₀)
          · exact ⟨j2, by rw [hB, ← hj2]; simp [L₁]⟩
          · by_cases hC : k = finRotate 4 (finRotate 4 (finRotate 4 i₀))
            · exact ⟨j3, by rw [hC, ← hj3]; simp [L₁]⟩
            · have hk0 : k = i₀ := by fin_cases i₀ <;> fin_cases k <;> simp at hA hB hC ⊢
              exact ⟨j3, by rw [hk0, ← hj3]; simp [L₁]; right; congr 1; fin_cases i₀ <;> decide⟩
      obtain ⟨j, hj⟩ := hex_e
      simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h; exact ⟨j, h.symm⟩; exact ⟨finRotate 4 j, h.symm⟩
    choose φ hφ using hmem_v
    have hφ_inj : Function.Injective φ := fun a b h => p₁.v_nodup (by rw [← hφ a, ← hφ b, h])
    have he_iff (j : Fin 4) (i : Fin 4) :
        L₁ i = L₂ j ↔ ({φ i, φ (finRotate 4 i)} : Finset (Fin 4)) = {j, finRotate 4 j} := by
      constructor
      · intro heq; ext r
        have := Finset.ext_iff.mp heq (p₂.v r)
        simp only [L₁, L₂, Finset.mem_insert, Finset.mem_singleton, ← hφ] at this ⊢
        constructor
        · rintro (rfl | rfl)
          · have : p₂.v (φ i) = p₂.v j ∨ p₂.v (φ i) = p₂.v (finRotate 4 j) := this.mp (Or.inl rfl)
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
          · have : p₂.v (φ (finRotate 4 i)) = p₂.v j ∨
                p₂.v (φ (finRotate 4 i)) = p₂.v (finRotate 4 j) := this.mp (Or.inr rfl)
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
        · rintro (hr1 | hr2)
          · have : p₂.v r = p₂.v (φ i) ∨ p₂.v r = p₂.v (φ (finRotate 4 i)) := this.mpr (Or.inl (by rw [hr1]))
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
          · have : p₂.v r = p₂.v (φ i) ∨ p₂.v r = p₂.v (φ (finRotate 4 i)) := this.mpr (Or.inr (by rw [hr2]))
            exact this.imp (fun h => p₂.v_nodup h) (fun h => p₂.v_nodup h)
      · intro heq; ext x
        simp only [L₁, L₂, Finset.mem_insert, Finset.mem_singleton, ← hφ]
        constructor
        · rintro (rfl | rfl)
          · have : φ i = j ∨ φ i = finRotate 4 j := by
              simpa using (Finset.ext_iff.mp heq (φ i)).mp (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
          · have : φ (finRotate 4 i) = j ∨ φ (finRotate 4 i) = finRotate 4 j := by
              simpa using (Finset.ext_iff.mp heq (φ (finRotate 4 i))).mp (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
        · rintro (rfl | rfl)
          · have : j = φ i ∨ j = φ (finRotate 4 i) := by
              simpa using (Finset.ext_iff.mp heq j).mpr (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
          · have : finRotate 4 j = φ i ∨ finRotate 4 j = φ (finRotate 4 i) := by
              simpa using (Finset.ext_iff.mp heq (finRotate 4 j)).mpr (by simp)
            rcases this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [h])
    have h1 := (he_iff j1 (finRotate 4 i₀)).mp hj1
    have h2 := (he_iff j2 (finRotate 4 (finRotate 4 i₀))).mp hj2
    have h3' := (he_iff j3 (finRotate 4 (finRotate 4 (finRotate 4 i₀)))).mp hj3
    refine ⟨j₀, (he_iff j₀ i₀).mpr ?_⟩
    -- Pure `Fin 4` fact: an injective `φ: Fin 4 → Fin 4` mapping 3 edges of `C₄` to 3 edges of `C₄` maps the 4th to the 4th.
    have hfin4 : ∀ (i0 j0 j1' j2' j3' : Fin 4) (f : Fin 4 → Fin 4),
        Function.Injective f →
        j0 ≠ j1' → j0 ≠ j2' → j0 ≠ j3' →
        ({f (finRotate 4 i0), f (finRotate 4 (finRotate 4 i0))} : Finset (Fin 4)) = {j1', finRotate 4 j1'} →
        ({f (finRotate 4 (finRotate 4 i0)), f (finRotate 4 (finRotate 4 (finRotate 4 i0)))} : Finset (Fin 4)) = {j2', finRotate 4 j2'} →
        ({f (finRotate 4 (finRotate 4 (finRotate 4 i0))), f i0} : Finset (Fin 4)) = {j3', finRotate 4 j3'} →
        ({f i0, f (finRotate 4 i0)} : Finset (Fin 4)) = {j0, finRotate 4 j0} := by
      intro i0 j0 j1' j2' j3' f hf a1 a2 a3 e1 e2 e3
      -- Distinctness of `j1', j2', j3'` follows from injectivity of `f` on `C₄`.
      have hpair_ne : ∀ u v : Fin 4, u ≠ v → ∀ p q : Fin 4,
          ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {p, finRotate 4 p} →
          ({f v, f (finRotate 4 v)} : Finset (Fin 4)) = {q, finRotate 4 q} → p ≠ q := by
        intro u v huv p q hp hq hpq
        subst hpq
        have heq_s : ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {f v, f (finRotate 4 v)} :=
          hp.trans hq.symm
        have hmu : f u ∈ ({f v, f (finRotate 4 v)} : Finset (Fin 4)) := by rw [← heq_s]; simp
        have hmr : f (finRotate 4 u) ∈ ({f v, f (finRotate 4 v)} : Finset (Fin 4)) := by rw [← heq_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff] at hmu hmr
        have hfin : ∀ a b : Fin 4, a ≠ b →
            (a = b ∨ a = finRotate 4 b) → (finRotate 4 a = b ∨ finRotate 4 a = finRotate 4 b) → False := by
          decide
        exact hfin u v huv hmu hmr
      have hr4 : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))) = i0 := by fin_cases i0 <;> decide
      have e3' : ({f (finRotate 4 (finRotate 4 (finRotate 4 i0))),
                   f (finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))))} : Finset (Fin 4)) =
          {j3', finRotate 4 j3'} := by rwa [hr4]
      have h12 : j1' ≠ j2' := hpair_ne (finRotate 4 i0) (finRotate 4 (finRotate 4 i0))
        (by fin_cases i0 <;> decide) j1' j2' e1 e2
      have h23 : j2' ≠ j3' := hpair_ne (finRotate 4 (finRotate 4 i0)) (finRotate 4 (finRotate 4 (finRotate 4 i0)))
        (by fin_cases i0 <;> decide) j2' j3' e2 e3'
      have h13 : j1' ≠ j3' := hpair_ne (finRotate 4 i0) (finRotate 4 (finRotate 4 (finRotate 4 i0)))
        (by fin_cases i0 <;> decide) j1' j3' e1 e3'
      -- In `C₄`, the 4th edge consists precisely of the vertices appearing in 1 of the other 3 edges.
      let inE (x p : Fin 4) : Nat := if x == p || x == finRotate 4 p then 1 else 0
      have hok : ∀ a b c d e : Fin 4,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (e == a || e == finRotate 4 a) = (inE e b + inE e c + inE e d == 1) := by
        intro a b c d e h1 h2 h3 h4 h5 h6
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim
                | exact (h4 rfl).elim | exact (h5 rfl).elim | exact (h6 rfl).elim
                | (fin_cases e <;> rfl)
      have hcntL : ∀ k : Fin 4,
          (f k ∈ ({f i0, f (finRotate 4 i0)} : Finset (Fin 4))) ↔
          (inE (f k) j1' + inE (f k) j2' + inE (f k) j3' == 1) = true := by
        intro k
        have hmem_eq : ∀ u q : Fin 4,
            ({f u, f (finRotate 4 u)} : Finset (Fin 4)) = {q, finRotate 4 q} →
            inE (f k) q = (if k == u || k == finRotate 4 u then 1 else 0) := by
          intro u q hq
          have hm : (f k ∈ ({q, finRotate 4 q} : Finset (Fin 4))) ↔
              (f k ∈ ({f u, f (finRotate 4 u)} : Finset (Fin 4))) := by rw [hq]
          have hm' : (f k = q ∨ f k = finRotate 4 q) ↔ (k = u ∨ k = finRotate 4 u) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff] at hm; exact hm
          dsimp only [inE]
          have hbe : (f k == q || f k == finRotate 4 q) = true ↔ (k == u || k == finRotate 4 u) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hm'
          by_cases hb : (k == u || k == finRotate 4 u) = true
          · rw [ite_eq_left (hbe.mpr hb), ite_eq_left hb]
          · rw [ite_eq_right (mt hbe.mp hb), ite_eq_right hb]
        rw [hmem_eq _ _ e1, hmem_eq _ _ e2, hmem_eq _ _ e3']
        simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff]
        have hl : ∀ p q : Fin 4,
            (q = p ∨ q = finRotate 4 p) ↔
            ((if (q == finRotate 4 p || q == finRotate 4 (finRotate 4 p)) = true then 1 else 0) +
             (if (q == finRotate 4 (finRotate 4 p) || q == finRotate 4 (finRotate 4 (finRotate 4 p))) = true then 1 else 0) +
             (if (q == finRotate 4 (finRotate 4 (finRotate 4 p)) || q == p) = true then 1 else 0) == 1) = true := by
          intro p q; fin_cases p <;> fin_cases q <;> decide
        have hl' := hl i0 k
        have hbool : ∀ a b : Bool, (a || b) = true ↔ a = true ∨ b = true := fun a b => by
          cases a <;> cases b <;> decide
        exact hl'.trans (by
          have hr4' : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i0))) = i0 := by
            fin_cases i0 <;> decide
          simp only [hbool, beq_iff_eq, hr4'])
      ext x
      have hsurj : ∀ y : Fin 4, ∃ k : Fin 4, f k = y := Finite.injective_iff_surjective.mp hf
      obtain ⟨k, rfl⟩ := hsurj x
      rw [hcntL k, ← hok j0 j1' j2' j3' (f k) a1 a2 a3 h12 h13 h23]
      simp [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    have hr4 : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 i₀))) = i₀ := by fin_cases i₀ <;> decide
    exact hfin4 i₀ j₀ j1 j2 j3 φ hφ_inj h01 h02 h03 h1 h2 (by rwa [hr4] at h3')
  have hall₁ : ∀ i : Fin 4, ∃ j : Fin 4, L₁ i = L₂ j := fun i => by
    by_cases hi : i ∈ sh₁
    · exact (Finset.mem_filter.mp hi).2
    · exact hmiss i fun i' hi' => by
        by_contra hni'
        have hsub : sh₁ ⊆ Finset.univ \ {i, i'} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => hi (h ▸ hx), fun h => hni' ?_⟩
            have hxm : ∃ j : Fin 4, L₁ x = L₂ j := (Finset.mem_filter.mp hx).2
            rwa [h] at hxm⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hi'.symm] at hc
        simp at hc; omega
  have hall₂ : ∀ j : Fin 4, ∃ i : Fin 4, L₂ j = L₁ i := by
    let fMap : Fin 4 → Fin 4 := fun i => (hall₁ i).choose
    have hfSpec (i : Fin 4) : L₁ i = L₂ (fMap i) := (hall₁ i).choose_spec
    have hinj : Function.Injective fMap := fun a b h =>
      deg4_link_inj p₁ ((hfSpec a).trans (by rw [h, ← hfSpec b]))
    intro j
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj j
    exact ⟨i, by rw [← hi, ← hfSpec i]⟩
  -- Now `S₈:= image p₁.finF ∪ image p₂.finF` is closed → contradiction.
  let S₈ : Finset D.Face := (Finset.univ.image p₁.finF) ∪ (Finset.univ.image p₂.finF)
  have hne_12 (i j : Fin 4) : p₁.finF i ≠ p₂.finF j := fun h => by
    have hz1 : z₁ ∈ (p₂.finF j).val := by rw [← h, p₁.finF_val i]; simp
    rw [p₂.finF_val j] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
    rcases hz1 with h1 | h1 | h1
    · exact hneq h1
    · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
    · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h1]) (by rw [p₂.finF_val j]; simp))
  have hspoke (z : Fin D.m) (p : Deg4Patch D z) (hsub : Finset.univ.image p.finF ⊆ S₈)
      (i : Fin 4) (k : Fin 4) (hk : k = i ∨ k = finRotate 4 i) :
      ∃ g ∈ S₈, g ≠ p.finF i ∧ z ∈ g.val ∧ p.v k ∈ g.val := by
    rcases hk with hk | hk
    · subst k
      refine ⟨p.finF (finRotate 4 (finRotate 4 (finRotate 4 i))),
        hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun h => ?_, by rw [p.finF_val]; simp,
        by rw [p.finF_val]; simp; right; right; congr 1; fin_cases i <;> decide⟩
      have := p.finF_inj h; fin_cases i <;> simp at this
    · subst k
      refine ⟨p.finF (finRotate 4 i), hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        fun h => ?_, by rw [p.finF_val]; simp, by rw [p.finF_val]; simp⟩
      have := p.finF_inj h; fin_cases i <;> simp at this
  refine closed_face_set_false S₈ (p₁.finF 0)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ?_
  have hmem_tri (z : Fin D.m) (p : Deg4Patch D z) (i : Fin 4) :
      z ∈ (p.finF i).val ∧ p.v i ∈ (p.finF i).val ∧ p.v (finRotate 4 i) ∈ (p.finF i).val := by
    rw [p.finF_val i]
    exact ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hside (z : Fin D.m) (p : Deg4Patch D z) (hsub : Finset.univ.image p.finF ⊆ S₈)
      (hlink : ∀ (i : Fin 4) (x y : Fin D.m),
        (x = p.v i ∨ x = p.v (finRotate 4 i)) → (y = p.v i ∨ y = p.v (finRotate 4 i)) →
        ∃ g ∈ S₈, g ≠ p.finF i ∧ x ∈ g.val ∧ y ∈ g.val)
      (i : Fin 4) (a b : Fin D.m) (hab : a ≠ b) (ha : a ∈ (p.finF i).val) (hb : b ∈ (p.finF i).val) :
      ∃ g ∈ S₈, g ≠ p.finF i ∧ a ∈ g.val ∧ b ∈ g.val := by
    rw [p.finF_val i] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
    · exact (hab rfl).elim
    · exact hspoke z p hsub i i (Or.inl rfl)
    · exact hspoke z p hsub i (finRotate 4 i) (Or.inr rfl)
    · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hspoke z p hsub i i (Or.inl rfl)
      exact ⟨g, hg1, hg2, hg4, hg3⟩
    · exact (hab rfl).elim
    · exact hlink i _ _ (Or.inl rfl) (Or.inr rfl)
    · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hspoke z p hsub i (finRotate 4 i) (Or.inr rfl)
      exact ⟨g, hg1, hg2, hg4, hg3⟩
    · exact hlink i _ _ (Or.inr rfl) (Or.inl rfl)
    · exact (hab rfl).elim
  intro f hf a b hab ha hb
  rcases Finset.mem_union.mp hf with h1 | h2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    refine hside z₁ p₁ Finset.subset_union_left (fun i' x y hx hy => ?_) i a b hab ha hb
    obtain ⟨j, hj⟩ := hall₁ i'
    have hx' : x ∈ L₂ j := hj ▸ by
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy' : y ∈ L₂ j := hj ▸ by
      rcases hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨p₂.finF j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (hne_12 i' j).symm,
      by rw [p₂.finF_val j]; exact Finset.mem_insert_of_mem hx',
      by rw [p₂.finF_val j]; exact Finset.mem_insert_of_mem hy'⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
    refine hside z₂ p₂ Finset.subset_union_right (fun j' x y hx hy => ?_) j a b hab ha hb
    obtain ⟨i, hi⟩ := hall₂ j'
    have hx' : x ∈ L₁ i := hi ▸ by
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy' : y ∈ L₁ i := hi ▸ by
      rcases hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨p₁.finF i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hne_12 i j',
      by rw [p₁.finF_val i]; exact Finset.mem_insert_of_mem hx',
      by rw [p₁.finF_val i]; exact Finset.mem_insert_of_mem hy'⟩

set_option maxHeartbeats 600000 in
/-- **Master Non-Adjacent Two-`deg = 4` Deep-Site Deficit Theorem (with optional disjoint `deg ≥ 8` deep site!)**:
- Alone: `(12 * A0 - 4 * C1 - 4) * D.rho² ≤ innerAreaDeficit D` (`> 2.9864 * D.rho²`).
- Together with any deep site `v` of degree `≥ 8` not adjacent to `z₁` or `z₂`:
  `(12 * A0 - 4 * C1 - 4 + 7354 / 10000) * D.rho² ≤ innerAreaDeficit D` (`> 3.7218 * D.rho² > 92 / 25 * D.rho²`). -/
theorem two_nonadj_deg4_deep_inner_deficit_aux (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hneq : z₁ ≠ z₂) (hna : ¬ VoronoiAdjacent D.center z₁ z₂)
    (hd₁ : siteDegree D z₁ = 4) (hd₂ : siteDegree D z₂ = 4)
    (optV : Option {v : Fin D.m // v ∈ DeepSites D ∧ 8 ≤ siteDegree D v ∧
      ¬ VoronoiAdjacent D.center v z₁ ∧ ¬ VoronoiAdjacent D.center v z₂}) :
    (12 * A0 - 4 * C1 - 4 + (if optV.isSome then (7354 / 10000 : ℝ) else 0)) * D.rho ^ 2 ≤
      innerAreaDeficit D := by
  obtain ⟨p₁⟩ := build_deg4_patch D hz₁ hd₁
  obtain ⟨p₂⟩ := build_deg4_patch D hz₂ hd₂
  let L₁ (i : Fin 4) : Finset (Fin D.m) := {p₁.v i, p₁.v (finRotate 4 i)}
  let L₂ (j : Fin 4) : Finset (Fin D.m) := {p₂.v j, p₂.v (finRotate 4 j)}
  let isSh₁ (i : Fin 4) : Prop := ∃ j : Fin 4, L₁ i = L₂ j
  let isSh₂ (j : Fin 4) : Prop := ∃ i : Fin 4, L₂ j = L₁ i
  let sh₁ := Finset.univ.filter isSh₁
  let un₁ := Finset.univ.filter fun i : Fin 4 => ¬ isSh₁ i
  let sh₂ := Finset.univ.filter isSh₂
  let un₂ := Finset.univ.filter fun j : Fin 4 => ¬ isSh₂ j
  have hs_le : sh₁.card ≤ 2 := deg4_nonadj_shared_links_le_two D hneq hna p₁ p₂
  have hsh_eq : sh₁.card = sh₂.card := by
    refine Finset.card_bij (fun i hi => (Finset.mem_filter.mp hi).2.choose) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Finset.mem_filter.mp hi).2.choose_spec.symm⟩
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2.choose_spec
      have hb' := (Finset.mem_filter.mp hb).2.choose_spec
      exact deg4_link_inj p₁ (ha'.trans (h ▸ hb'.symm))
    · intro j hj
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      have hmem1 : i ∈ sh₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hi.symm⟩
      refine ⟨i, hmem1, ?_⟩
      have hch := (Finset.mem_filter.mp hmem1).2.choose_spec
      exact deg4_link_inj p₂ (hch.symm.trans hi.symm)
  have hun₁_card : un₁.card = 4 - sh₁.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := isSh₁)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change sh₁.card + un₁.card = 4 at this; omega
  have hun₂_card : un₂.card = 4 - sh₁.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := isSh₂)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change sh₂.card + un₂.card = 4 at this; omega
  let S₄₁ : Finset D.Face := Finset.univ.image p₁.finF
  let S₄₂ : Finset D.Face := Finset.univ.image p₂.finF
  let Ext₁ : Finset D.Face := un₁.image p₁.extF
  let Ext₂ : Finset D.Face := un₂.image p₂.extF
  let Ext : Finset D.Face := Ext₁ ∪ Ext₂
  have hDisj_S : Disjoint S₄₁ S₄₂ := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact hna (adjacent_of_face D (p₁.finF i) hneq (by rw [p₁.finF_val i]; simp)
      (by have : z₂ ∈ (p₁.finF i).val := by rw [← hj, p₂.finF_val j]; simp
          exact this))
  have hS41_card : S₄₁.card = 4 := by
    rw [Finset.card_image_of_injective _ p₁.finF_inj]; simp
  have hS42_card : S₄₂.card = 4 := by
    rw [Finset.card_image_of_injective _ p₂.finF_inj]; simp
  have hExt1_card : Ext₁.card = 4 - sh₁.card := by
    rw [Finset.card_image_of_injective _ p₁.extF_inj, hun₁_card]
  have hExt2_card : Ext₂.card = 4 - sh₁.card := by
    rw [Finset.card_image_of_injective _ p₂.extF_inj, hun₂_card]
  have hDisj_Ext1_S : Disjoint Ext₁ (S₄₁ ∪ S₄₂) := Finset.disjoint_left.mpr fun f hf hS => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
      exact p₁.extF_not_z i (by rw [← hk, p₁.finF_val k]; simp)
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hz2_n : z₂ ∉ L₁ i := fun hm => by
        simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact hna (adjacent_of_face D (p₁.finF i) hneq (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i]; simp [h]))
        · exact hna (adjacent_of_face D (p₁.finF i) hneq (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i]; simp [h]))
      have hsub : L₁ i ⊆ L₂ j := fun x hx => by
        have hm : x ∈ (p₂.finF j).val := by
          rw [hj]; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact p₁.extF_v1 i; exact p₁.extF_v2 i
        rw [p₂.finF_val j] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h | h
        · exact (hz2_n hx).elim
        · simp [L₂, h]
        · simp [L₂, h]
      have heq : L₁ i = L₂ j := Finset.eq_of_subset_of_card_le hsub
        (by have h1ne : p₁.v i ≠ p₁.v (finRotate 4 i) := fun h => by have := p₁.v_nodup h; fin_cases i <;> simp at this
            have h2ne : p₂.v j ≠ p₂.v (finRotate 4 j) := fun h => by have := p₂.v_nodup h; fin_cases j <;> simp at this
            rw [Finset.card_pair h1ne, Finset.card_pair h2ne])
      exact (Finset.mem_filter.mp hi).2 ⟨j, heq⟩
  have hDisj_Ext2_S : Disjoint Ext₂ (S₄₁ ∪ S₄₂) := Finset.disjoint_left.mpr fun f hf hS => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      have hz1_n : z₁ ∉ L₂ j := fun hm => by
        simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h]) (by rw [p₂.finF_val j]; simp))
        · exact hna (adjacent_of_face D (p₂.finF j) hneq (by rw [p₂.finF_val j]; simp [h]) (by rw [p₂.finF_val j]; simp))
      have hsub : L₂ j ⊆ L₁ i := fun x hx => by
        have hm : x ∈ (p₁.finF i).val := by
          rw [hi]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact p₂.extF_v1 j; exact p₂.extF_v2 j
        rw [p₁.finF_val i] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h | h
        · exact (hz1_n hx).elim
        · simp [L₁, h]
        · simp [L₁, h]
      have heq : L₂ j = L₁ i := Finset.eq_of_subset_of_card_le hsub
        (by have h2ne : p₂.v j ≠ p₂.v (finRotate 4 j) := fun h => by have := p₂.v_nodup h; fin_cases j <;> simp at this
            have h1ne : p₁.v i ≠ p₁.v (finRotate 4 i) := fun h => by have := p₁.v_nodup h; fin_cases i <;> simp at this
            rw [Finset.card_pair h2ne, Finset.card_pair h1ne])
      exact (Finset.mem_filter.mp hj).2 ⟨i, heq⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
      exact p₂.extF_not_z j (by rw [← hk, p₂.finF_val k]; simp)
  have hS_sub_in : S₄₁ ∪ S₄₂ ⊆ innerFaces D := Finset.union_subset
    (fun f hf => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact p₁.finF_inner i)
    (fun f hf => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact p₂.finF_inner j)
  have hExt_sub_in : Ext ⊆ innerFaces D := Finset.union_subset
    (fun f hf => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact p₁.extF_inner i)
    (fun f hf => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact p₂.extF_inner j)
  -- Per-edge squared-length helper
  let eSq₁ (i : Fin 4) : ℝ := sqDist (D.center (p₁.v i)) (D.center (p₁.v (finRotate 4 i))) / 4
  let eSq₂ (j : Fin 4) : ℝ := sqDist (D.center (p₂.v j)) (D.center (p₂.v (finRotate 4 j))) / 4
  have hvne₁ (i : Fin 4) : p₁.v i ≠ p₁.v (finRotate 4 i) := fun h => by
    have := p₁.v_nodup h; fin_cases i <;> simp at this
  have hvne₂ (j : Fin 4) : p₂.v j ≠ p₂.v (finRotate 4 j) := fun h => by
    have := p₂.v_nodup h; fin_cases j <;> simp at this
  have hSh_sum : (∑ i ∈ sh₁, eSq₁ i) + (∑ j ∈ sh₂, eSq₂ j) ≤ (2 * sh₁.card : ℝ) * D.rho ^ 2 := by
    have h1 : ∑ i ∈ sh₁, eSq₁ i ≤ sh₁.card * D.rho ^ 2 :=
      calc ∑ i ∈ sh₁, eSq₁ i ≤ ∑ _i ∈ sh₁, D.rho ^ 2 := Finset.sum_le_sum fun i _ => by
              have := face_edge_sqDist_le_four_rho_sq D (p₁.finF i)
                (a := p₁.v i) (b := p₁.v (finRotate 4 i))
                (by rw [p₁.finF_val i]; simp) (by rw [p₁.finF_val i]; simp)
              dsimp [eSq₁]; linarith
        _ = sh₁.card * D.rho ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ j ∈ sh₂, eSq₂ j ≤ sh₂.card * D.rho ^ 2 :=
      calc ∑ j ∈ sh₂, eSq₂ j ≤ ∑ _j ∈ sh₂, D.rho ^ 2 := Finset.sum_le_sum fun j _ => by
              have := face_edge_sqDist_le_four_rho_sq D (p₂.finF j)
                (a := p₂.v j) (b := p₂.v (finRotate 4 j))
                (by rw [p₂.finF_val j]; simp) (by rw [p₂.finF_val j]; simp)
              dsimp [eSq₂]; linarith
        _ = sh₂.card * D.rho ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsh_eq] at h1 ⊢; linarith
  have hSum_S : (∑ f ∈ S₄₁ ∪ S₄₂, VoronoiStarArea.area f) ≤
      (∑ i ∈ sh₁, eSq₁ i) + (∑ j ∈ sh₂, eSq₂ j) +
      (∑ i ∈ un₁, eSq₁ i) + (∑ j ∈ un₂, eSq₂ j) := by
    rw [Finset.sum_union hDisj_S,
        Finset.sum_image (fun a _ b _ h => p₁.finF_inj h),
        Finset.sum_image (fun a _ b _ h => p₂.finF_inj h)]
    have h1 := p₁.inner_area_le
    have h2 := p₂.inner_area_le
    have hs1 : (∑ i : Fin 4, sqDist (D.center (p₁.v i)) (D.center (p₁.v (finRotate 4 i)))) / 4 =
        (∑ i ∈ sh₁, eSq₁ i) + (∑ i ∈ un₁, eSq₁ i) := by
      rw [Finset.sum_div, ← Finset.sum_add_sum_compl sh₁ eSq₁]
      have hce : sh₁ᶜ = un₁ := by ext i; simp [sh₁, un₁]
      rw [hce]
    have hs2 : (∑ j : Fin 4, sqDist (D.center (p₂.v j)) (D.center (p₂.v (finRotate 4 j)))) / 4 =
        (∑ j ∈ sh₂, eSq₂ j) + (∑ j ∈ un₂, eSq₂ j) := by
      rw [Finset.sum_div, ← Finset.sum_add_sum_compl sh₂ eSq₂]
      have hce : sh₂ᶜ = un₂ := by ext j; simp [sh₂, un₂]
      rw [hce]
    linarith
  have hA0_C1_pos : 0 < A0 - C1 + 1 := by linarith [A0_bounds.1, show C1 = 4301 / 2000 from rfl]
  have hcard_base : 12 * A0 - 4 * C1 - 4 ≤ (16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ) := by
    have hsR : (sh₁.card : ℝ) ≤ 2 := by exact_mod_cast hs_le
    nlinarith
  -- Helper: bound on unshared `Ext`
  let w₁ (f : D.Face) : ℝ := if h : ∃ i ∈ un₁, p₁.extF i = f then eSq₁ h.choose else 0
  let w₂ (f : D.Face) : ℝ := if h : ∃ j ∈ un₂, p₂.extF j = f then eSq₂ h.choose else 0
  have hw1_sum : (∑ f ∈ Ext, w₁ f) = ∑ i ∈ un₁, eSq₁ i := by
    have hsub : Ext₁ ⊆ Ext := Finset.subset_union_left
    have hzero : ∀ f ∈ Ext, f ∉ Ext₁ → w₁ f = 0 := fun f _ hnf => by
      dsimp only [w₁]; split_ifs with h
      · exact (hnf (Finset.mem_image.mpr ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩)).elim
      · rfl
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (fun a _ b _ h => p₁.extF_inj h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [w₁]; have hex : ∃ i' ∈ un₁, p₁.extF i' = p₁.extF i := ⟨i, hi, rfl⟩
    rw [dite_eq_left hex]; congr 1; exact p₁.extF_inj hex.choose_spec.2
  have hw2_sum : (∑ f ∈ Ext, w₂ f) = ∑ j ∈ un₂, eSq₂ j := by
    have hsub : Ext₂ ⊆ Ext := Finset.subset_union_right
    have hzero : ∀ f ∈ Ext, f ∉ Ext₂ → w₂ f = 0 := fun f _ hnf => by
      dsimp only [w₂]; split_ifs with h
      · exact (hnf (Finset.mem_image.mpr ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩)).elim
      · rfl
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (fun a _ b _ h => p₂.extF_inj h)]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [w₂]; have hex : ∃ j' ∈ un₂, p₂.extF j' = p₂.extF j := ⟨j, hj, rfl⟩
    rw [dite_eq_left hex]; congr 1; exact p₂.extF_inj hex.choose_spec.2
  have hExt_ptwise (f : D.Face) (hf : f ∈ Ext) :
      w₁ f + w₂ f + VoronoiStarArea.area f ≤
        (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1) * D.rho ^ 2 := by
    by_cases h1 : f ∈ Ext₁ <;> by_cases h2 : f ∈ Ext₂
    · simp only [Finset.mem_inter, h1, h2, and_self, ↓reduceIte]
      have ex1 : ∃ i ∈ un₁, p₁.extF i = f := Finset.mem_image.mp h1
      have ex2 : ∃ j ∈ un₂, p₂.extF j = f := Finset.mem_image.mp h2
      dsimp only [w₁, w₂]; rw [dite_eq_left ex1, dite_eq_left ex2]
      set i := ex1.choose; set j := ex2.choose
      have hi_un := ex1.choose_spec.1; have hfi : p₁.extF i = f := ex1.choose_spec.2
      have hj_un := ex2.choose_spec.1; have hfj : p₂.extF j = f := ex2.choose_spec.2
      have hneL : L₁ i ≠ L₂ j := fun heq => (Finset.mem_filter.mp hi_un).2 ⟨j, heq⟩
      have hsub1 : L₁ i ⊆ f.val := fun x hx => by
        rw [← hfi]; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact p₁.extF_v1 i; exact p₁.extF_v2 i
      have hsub2 : L₂ j ⊆ f.val := fun x hx => by
        rw [← hfj]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact p₂.extF_v1 j; exact p₂.extF_v2 j
      -- Two distinct 2-element subsets of a 3-element set share exactly 1 vertex.
      have hinter_card : (L₁ i ∩ L₂ j).card = 1 := by
        have hu : (L₁ i ∪ L₂ j).card ≤ 3 := (Finset.card_le_card (Finset.union_subset hsub1 hsub2)).trans_eq f.card
        have hl1 : (L₁ i).card = 2 := Finset.card_pair (hvne₁ i)
        have hl2 : (L₂ j).card = 2 := Finset.card_pair (hvne₂ j)
        have hadd := Finset.card_union_add_card_inter (L₁ i) (L₂ j)
        have hlt2 : (L₁ i ∩ L₂ j).card < 2 := by
          by_contra hge
          have h2e : (L₁ i ∩ L₂ j).card = 2 := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := L₁ i) (s₂ := L₂ j)); omega
          have heq1 : L₁ i ∩ L₂ j = L₁ i := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heq2 : L₁ i ∩ L₂ j = L₂ j := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hneL (heq1.symm.trans heq2)
        omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hinter_card
      have hb1 : b ∈ L₁ i := (Finset.mem_inter.mp (by rw [hb_eq]; simp : b ∈ L₁ i ∩ L₂ j)).1
      have hb2 : b ∈ L₂ j := (Finset.mem_inter.mp (by rw [hb_eq]; simp : b ∈ L₁ i ∩ L₂ j)).2
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (show (L₁ i \ {b}).card = 1 by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hb1),
          Finset.card_pair (hvne₁ i), Finset.card_singleton])
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (show (L₂ j \ {b}).card = 1 by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hb2),
          Finset.card_pair (hvne₂ j), Finset.card_singleton])
      have ha1 := Finset.mem_sdiff.mp (by rw [ha_eq]; simp : a ∈ L₁ i \ {b})
      have hc2 := Finset.mem_sdiff.mp (by rw [hc_eq]; simp : c ∈ L₂ j \ {b})
      have hab : a ≠ b := by simpa using ha1.2
      have hbc : b ≠ c := fun h => (by simpa using hc2.2 : c ≠ b) h.symm
      have hca : c ≠ a := fun h => by
        subst h
        have : c ∈ L₁ i ∩ L₂ j := Finset.mem_inter.mpr ⟨ha1.1, hc2.1⟩
        rw [hb_eq, Finset.mem_singleton] at this; exact hbc this.symm
      have hL1_ab : L₁ i = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab, Finset.card_pair (hvne₁ i)])).symm
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha1.1; exact hb1
      have hL2_bc : L₂ j = {b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hbc, Finset.card_pair (hvne₂ j)])).symm
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hb2; exact hc2.1
      have he1_eq : eSq₁ i = sqDist (D.center a) (D.center b) / 4 := by
        have hpa : p₁.v i ∈ ({a, b} : Finset (Fin D.m)) := by rw [← hL1_ab]; simp [L₁]
        have hpb : p₁.v (finRotate 4 i) ∈ ({a, b} : Finset (Fin D.m)) := by rw [← hL1_ab]; simp [L₁]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        dsimp [eSq₁]
        rcases hpa with r1 | r1 <;> rcases hpb with r2 | r2
        · exact ((hvne₁ i) (r1.trans r2.symm)).elim
        · rw [r1, r2]
        · rw [r1, r2, sqDist_swap]
        · exact ((hvne₁ i) (r1.trans r2.symm)).elim
      have he2_eq : eSq₂ j = sqDist (D.center b) (D.center c) / 4 := by
        have hpa : p₂.v j ∈ ({b, c} : Finset (Fin D.m)) := by rw [← hL2_bc]; simp [L₂]
        have hpb : p₂.v (finRotate 4 j) ∈ ({b, c} : Finset (Fin D.m)) := by rw [← hL2_bc]; simp [L₂]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        dsimp [eSq₂]
        rcases hpa with r1 | r1 <;> rcases hpb with r2 | r2
        · exact ((hvne₂ j) (r1.trans r2.symm)).elim
        · rw [r1, r2]
        · rw [r1, r2, sqDist_swap]
        · exact ((hvne₂ j) (r1.trans r2.symm)).elim
      rw [he1_eq, he2_eq]
      exact (shared_outer_face_bound D f hab hbc hca (hsub1 (by rw [hL1_ab]; simp))
        (hsub1 (by rw [hL1_ab]; simp)) (hsub2 (by rw [hL2_bc]; simp))).trans
        (mul_le_mul_of_nonneg_right shared_outer_const_le (sq_nonneg D.rho))
    · simp only [Finset.mem_inter, h1, h2, and_false, ↓reduceIte]
      have ex1 : ∃ i ∈ un₁, p₁.extF i = f := Finset.mem_image.mp h1
      have nh2 : ¬ ∃ j ∈ un₂, p₂.extF j = f := fun ⟨j, hj, hfj⟩ => h2 (Finset.mem_image.mpr ⟨j, hj, hfj⟩)
      dsimp only [w₁, w₂]; rw [dite_eq_left ex1, dite_eq_right nh2, add_zero]
      have hfi := ex1.choose_spec.2
      have hv1 := p₁.extF_v1 ex1.choose; rw [hfi] at hv1
      have hv2 := p₁.extF_v2 ex1.choose; rw [hfi] at hv2
      exact (external_face_edge_bound D f (hvne₁ ex1.choose) hv1 hv2)
    · simp only [Finset.mem_inter, h1, h2, false_and, ↓reduceIte]
      have nh1 : ¬ ∃ i ∈ un₁, p₁.extF i = f := fun ⟨i, hi, hfi⟩ => h1 (Finset.mem_image.mpr ⟨i, hi, hfi⟩)
      have ex2 : ∃ j ∈ un₂, p₂.extF j = f := Finset.mem_image.mp h2
      dsimp only [w₁, w₂]; rw [dite_eq_right nh1, dite_eq_left ex2, zero_add]
      have hfj := ex2.choose_spec.2
      have hv1 := p₂.extF_v1 ex2.choose; rw [hfj] at hv1
      have hv2 := p₂.extF_v2 ex2.choose; rw [hfj] at hv2
      exact (external_face_edge_bound D f (hvne₂ ex2.choose) hv1 hv2)
    · exact ((Finset.mem_union.mp hf).elim h1 h2).elim
  have hExt_card_eq : Ext.card + (Ext₁ ∩ Ext₂).card = 2 * (4 - sh₁.card) := by
    have hcu : Ext.card + (Ext₁ ∩ Ext₂).card = Ext₁.card + Ext₂.card :=
      Finset.card_union_add_card_inter Ext₁ Ext₂
    rw [hExt1_card, hExt2_card] at hcu; omega
  have hExt_budget : (∑ f ∈ Ext, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1)) =
      (Ext.card : ℝ) * A0 + (2 * ((4 - sh₁.card : ℕ) : ℝ)) * (C1 - A0) := by
    have hsplit : (∑ f ∈ Ext, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1)) =
        (Ext.card : ℝ) * C1 + ((Ext₁ ∩ Ext₂).card : ℝ) * (C1 - A0) := by
      have : ∀ f ∈ Ext, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1) =
          C1 + (if f ∈ Ext₁ ∩ Ext₂ then (C1 - A0) else 0) := fun f _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsubI : Ext₁ ∩ Ext₂ ⊆ Ext := Finset.inter_subset_left.trans Finset.subset_union_left
      rw [← Finset.sum_filter, show Ext.filter (fun f => f ∈ Ext₁ ∩ Ext₂) = Ext₁ ∩ Ext₂ by
        ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hf => hsubI hf,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    have hceR : (Ext.card : ℝ) + ((Ext₁ ∩ Ext₂).card : ℝ) = 2 * ((4 - sh₁.card : ℕ) : ℝ) := by
      exact_mod_cast hExt_card_eq
    calc (Ext.card : ℝ) * C1 + ((Ext₁ ∩ Ext₂).card : ℝ) * (C1 - A0)
        = (Ext.card : ℝ) * A0 + ((Ext.card : ℝ) + ((Ext₁ ∩ Ext₂).card : ℝ)) * (C1 - A0) := by ring
      _ = (Ext.card : ℝ) * A0 + (2 * ((4 - sh₁.card : ℕ) : ℝ)) * (C1 - A0) := by rw [hceR]
  cases optV with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    have htot := Finset.sum_le_sum hExt_ptwise
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hw1_sum, hw2_sum, ← Finset.sum_mul,
      hExt_budget] at htot
    have hunion_sub : (S₄₁ ∪ S₄₂) ∪ Ext ⊆ innerFaces D := Finset.union_subset hS_sub_in hExt_sub_in
    have hdisj_all : Disjoint (S₄₁ ∪ S₄₂) Ext :=
      (Finset.disjoint_union_left.mpr ⟨hDisj_Ext1_S, hDisj_Ext2_S⟩).symm
    have hdef_le := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
      (fun f _ _ => face_deficit_nonneg D.normalizedCover f)
    rw [Finset.sum_union hdisj_all, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_union_of_disjoint hDisj_S, hS41_card, hS42_card] at hdef_le
    have h4sub : ((4 - sh₁.card : ℕ) : ℝ) = 4 - (sh₁.card : ℝ) := by
      rw [Nat.cast_sub (hs_le.trans (by decide))]; push_cast; rfl
    rw [h4sub] at htot
    have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
    have hcard_cast : ((4 + 4 : ℕ) : ℝ) = 8 := by norm_num
    rw [hcard_cast] at hdef_le
    have hmul_le := mul_le_mul_of_nonneg_right hcard_base hρ2
    calc (12 * A0 - 4 * C1 - 4) * D.rho ^ 2
        ≤ ((16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ)) * D.rho ^ 2 := hmul_le
      _ ≤ 8 * (A0 * D.rho ^ 2) - ∑ x ∈ S₄₁ ∪ S₄₂, VoronoiStarArea.area x +
            ((Ext.card : ℝ) * (A0 * D.rho ^ 2) - ∑ x ∈ Ext, VoronoiStarArea.area x) := by
          linarith [hSum_S, hSh_sum, htot]
      _ ≤ ∑ i ∈ innerFaces D, (A0 * D.rho ^ 2 - VoronoiStarArea.area i) := hdef_le
  | some vSub =>
    rcases vSub with ⟨v, hv, hdV, hna1, hna2⟩
    simp only [Option.isSome_some, ↓reduceIte]
    have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
    have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
    let Sv : Finset D.Face := Finset.univ.image (fun fi : IncidentFace D.center v => fi.val)
    have hSv_sub_in : Sv ⊆ innerFaces D := fun f hf => by
      obtain ⟨fi, _, rfl⟩ := Finset.mem_image.mp hf
      exact mem_innerFaces_of_deep D hv fi.val fi.property
    have hDisj_Sv_S : Disjoint Sv (S₄₁ ∪ S₄₂) := Finset.disjoint_left.mpr fun f hfv hfS => by
      obtain ⟨fi, _, rfl⟩ := Finset.mem_image.mp hfv
      rcases Finset.mem_union.mp hfS with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        have hne : v ≠ z₁ := fun h => by rw [h] at hdV; omega
        exact hna1 (adjacent_of_face D fi.val hne fi.property (by rw [← hi, p₁.finF_val i]; simp))
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        have hne : v ≠ z₂ := fun h => by rw [h] at hdV; omega
        exact hna2 (adjacent_of_face D fi.val hne fi.property (by rw [← hj, p₂.finF_val j]; simp))
    have hDisj_Sv_Inter : Disjoint Sv (Ext₁ ∩ Ext₂) := Finset.disjoint_left.mpr fun f hfv hfi => by
      obtain ⟨fi, _, rfl⟩ := Finset.mem_image.mp hfv
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hfi
      obtain ⟨i, hi_un, hfi1⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hfj2⟩ := Finset.mem_image.mp h2
      have hv_n1 : v ∉ L₁ i := fun hm => by
        simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact hna1 (adjacent_of_face D (p₁.finF i) (fun he => by rw [he] at hdV; omega)
            (by rw [p₁.finF_val i]; simp [h]) (by rw [p₁.finF_val i]; simp))
        · exact hna1 (adjacent_of_face D (p₁.finF i) (fun he => by rw [he] at hdV; omega)
            (by rw [p₁.finF_val i]; simp [h]) (by rw [p₁.finF_val i]; simp))
      have hv_n2 : v ∉ L₂ j := fun hm => by
        simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact hna2 (adjacent_of_face D (p₂.finF j) (fun he => by rw [he] at hdV; omega)
            (by rw [p₂.finF_val j]; simp [h]) (by rw [p₂.finF_val j]; simp))
        · exact hna2 (adjacent_of_face D (p₂.finF j) (fun he => by rw [he] at hdV; omega)
            (by rw [p₂.finF_val j]; simp [h]) (by rw [p₂.finF_val j]; simp))
      have hsub1 : L₁ i ⊆ fi.val.val \ {v} := fun x hx => Finset.mem_sdiff.mpr
        ⟨by rw [← hfi1]; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact p₁.extF_v1 i; exact p₁.extF_v2 i,
         by simp only [Finset.mem_singleton]; intro h; exact hv_n1 (h ▸ hx)⟩
      have hsub2 : L₂ j ⊆ fi.val.val \ {v} := fun x hx => Finset.mem_sdiff.mpr
        ⟨by rw [← hfj2]; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact p₂.extF_v1 j; exact p₂.extF_v2 j,
         by simp only [Finset.mem_singleton]; intro h; exact hv_n2 (h ▸ hx)⟩
      have hsd : (fi.val.val \ {v}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr fi.property),
          Finset.card_singleton, fi.val.card]
      have he1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hsd, Finset.card_pair (hvne₁ i)])
      have he2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hsd, Finset.card_pair (hvne₂ j)])
      exact (Finset.mem_filter.mp hi_un).2 ⟨j, he1.trans he2.symm⟩
    -- Angle-priced bound at `a = π/4, p = √2/2, b = height(π/4) - p*(π/4)`
    let a : ℝ := Real.pi / 4
    let p : ℝ := Real.sqrt 2 / 2
    let b : ℝ := VoronoiStarArea.height a - p * a
    have ha_icc : a ∈ Set.Icc (0 : ℝ) (Real.pi / 3) :=
      ⟨by dsimp [a]; positivity, by dsimp [a]; linarith [Real.pi_pos]⟩
    have hsl : VoronoiStarArea.slope a = p := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change 2 * (Real.cos (Real.pi / 4)) ^ 2 + Real.cos (Real.pi / 4) - 1 = Real.sqrt 2 / 2
      rw [Real.cos_pi_div_four]
      calc 2 * (Real.sqrt 2 / 2) ^ 2 + Real.sqrt 2 / 2 - 1
          = Real.sqrt 2 ^ 2 / 2 + Real.sqrt 2 / 2 - 1 := by ring
        _ = 2 / 2 + Real.sqrt 2 / 2 - 1 := by rw [hsq2]
        _ = Real.sqrt 2 / 2 := by ring
    have hhp : VoronoiStarArea.height a = (1 + Real.sqrt 2) / 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change Real.sin (Real.pi / 4) * (1 + Real.cos (Real.pi / 4)) = (1 + Real.sqrt 2) / 2
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      calc Real.sqrt 2 / 2 * (1 + Real.sqrt 2 / 2)
          = (Real.sqrt 2 ^ 2 / 2 + Real.sqrt 2) / 2 := by ring
        _ = (2 / 2 + Real.sqrt 2) / 2 := by rw [hsq2]
        _ = (1 + Real.sqrt 2) / 2 := by ring
    have hA_b_nn : 0 ≤ A0 - b := by
      have hs2_hi : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hA0 := A0_bounds.1
      dsimp [b]; rw [hhp]
      have hp_nn : 0 ≤ p * a := mul_nonneg (by dsimp [p]; positivity) ha_icc.1
      linarith
    have hb_C1_A0 : (3 / 2 : ℝ) ≤ b + (C1 - A0) := by
      have hs2_hi : Real.sqrt 2 < 1414214 / 10 ^ 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs2_lo : 1414213 / 10 ^ 6 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
      have hA0 := A0_bounds.2
      have hpa : p * a ≤ (1414214 / 10 ^ 6 / 2) * (31416 / 10000 / 4) := by
        dsimp [p, a]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      dsimp [b, C1]; rw [hhp]; linarith
    have hSv_ptwise (fi : IncidentFace D.center v) :
        (if fi.val ∈ Ext then w₁ fi.val + w₂ fi.val else 0) + VoronoiStarArea.area fi.val ≤
          ((if fi.val ∈ Ext then b + (C1 - A0) else b) + p * VoronoiStarBudget.faceAngle fi) * D.rho ^ 2 := by
      have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (VoronoiStarBudget.ray₀ fi) (VoronoiStarBudget.ray₁ fi)
      have harea := (VoronoiStarArea.area_at_site D.normalizedCover fi).trans
        (VoronoiStarArea.one_triangle D.normalizedCover fi)
      by_cases hfE : fi.val ∈ Ext
      · simp only [hfE, ↓reduceIte]
        have hnotI : fi.val ∉ Ext₁ ∩ Ext₂ := fun h =>
          Finset.disjoint_left.mp hDisj_Sv_Inter (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
        have hsum_w_le : w₁ fi.val + w₂ fi.val ≤
            Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 * D.rho ^ 2 := by
          rcases Finset.mem_union.mp hfE with h1 | h2
          · have nh2 : fi.val ∉ Ext₂ := fun h2' => hnotI (Finset.mem_inter.mpr ⟨h1, h2'⟩)
            have ex1 : ∃ i ∈ un₁, p₁.extF i = fi.val := Finset.mem_image.mp h1
            have nex2 : ¬ ∃ j ∈ un₂, p₂.extF j = fi.val := fun ⟨j, hj, hfj⟩ => nh2 (Finset.mem_image.mpr ⟨j, hj, hfj⟩)
            dsimp only [w₁, w₂]; rw [dite_eq_left ex1, dite_eq_right nex2, add_zero]
            set i := ex1.choose; have hfi := ex1.choose_spec.2
            have hv_n1 : v ≠ p₁.v i ∧ v ≠ p₁.v (finRotate 4 i) := by
              constructor <;> intro he <;>
                exact hna1 (adjacent_of_face D (p₁.finF i) (fun h => by rw [h] at hdV; omega)
                  (by rw [p₁.finF_val i]; simp [he]) (by rw [p₁.finF_val i]; simp))
            exact opposite_sqDist_div_four_le D fi (hvne₁ i) hv_n1.1.symm hv_n1.2.symm
              (hfi ▸ p₁.extF_v1 i) (hfi ▸ p₁.extF_v2 i)
          · have nh1 : fi.val ∉ Ext₁ := fun h1' => hnotI (Finset.mem_inter.mpr ⟨h1', h2⟩)
            have nex1 : ¬ ∃ i ∈ un₁, p₁.extF i = fi.val := fun ⟨i, hi, hfi⟩ => nh1 (Finset.mem_image.mpr ⟨i, hi, hfi⟩)
            have ex2 : ∃ j ∈ un₂, p₂.extF j = fi.val := Finset.mem_image.mp h2
            dsimp only [w₁, w₂]; rw [dite_eq_right nex1, dite_eq_left ex2, zero_add]
            set j := ex2.choose; have hfj := ex2.choose_spec.2
            have hv_n2 : v ≠ p₂.v j ∧ v ≠ p₂.v (finRotate 4 j) := by
              constructor <;> intro he <;>
                exact hna2 (adjacent_of_face D (p₂.finF j) (fun h => by rw [h] at hdV; omega)
                  (by rw [p₂.finF_val j]; simp [he]) (by rw [p₂.finF_val j]; simp))
            exact opposite_sqDist_div_four_le D fi (hvne₂ j) hv_n2.1.symm hv_n2.2.symm
              (hfj ▸ p₂.extF_v1 j) (hfj ▸ p₂.extF_v2 j)
        have h5 := sin_sq_add_height_sub_sqrt2_half_le hθ
        change Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 +
            VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) -
            (Real.sqrt 2 / 2) * VoronoiStarBudget.faceAngle fi ≤ 3 / 2 at h5
        change VoronoiStarArea.area fi.val ≤ D.rho ^ 2 * VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) at harea
        have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
        have hstep_r : Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 +
            VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) ≤
            (b + (C1 - A0)) + p * VoronoiStarBudget.faceAngle fi := by
          calc Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 +
                VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi)
              ≤ 3 / 2 + (Real.sqrt 2 / 2) * VoronoiStarBudget.faceAngle fi := by linarith [h5]
            _ ≤ (b + (C1 - A0)) + p * VoronoiStarBudget.faceAngle fi := by
                have hp_def : p = Real.sqrt 2 / 2 := rfl
                rw [hp_def]; linarith [hb_C1_A0]
        have hstep := mul_le_mul_of_nonneg_right hstep_r hρ2
        have harea' : VoronoiStarArea.area fi.val ≤
            VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) * D.rho ^ 2 := by
          rw [mul_comm]; exact harea
        calc w₁ fi.val + w₂ fi.val + VoronoiStarArea.area fi.val
            ≤ Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 * D.rho ^ 2 +
                VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) * D.rho ^ 2 :=
              add_le_add hsum_w_le harea'
          _ = (Real.sin (VoronoiStarBudget.faceAngle fi) ^ 2 +
                VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi)) * D.rho ^ 2 := by ring
          _ ≤ ((b + (C1 - A0)) + p * VoronoiStarBudget.faceAngle fi) * D.rho ^ 2 := hstep
      · simp only [hfE, ↓reduceIte, zero_add]
        have hsup := VoronoiStarArea.supporting ha_icc hθ
        rw [hsl] at hsup
        have harea' : VoronoiStarArea.area fi.val ≤ D.rho ^ 2 * VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) := harea
        have hstep_r : VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi) ≤
            b + p * VoronoiStarBudget.faceAngle fi := by
          calc VoronoiStarArea.height (VoronoiStarBudget.faceAngle fi)
              ≤ VoronoiStarArea.height a + p * (VoronoiStarBudget.faceAngle fi - a) := hsup
            _ = (VoronoiStarArea.height a - p * a) + p * VoronoiStarBudget.faceAngle fi := by ring
        have hstep := mul_le_mul_of_nonneg_right hstep_r (sq_nonneg D.rho)
        linarith [harea', hstep]
    have hSv_sum := Finset.sum_le_sum (s := Finset.univ) fun fi _ => hSv_ptwise fi
    have hSv_inj : Function.Injective (fun fi : IncidentFace D.center v => fi.val) :=
      fun _ _ h => Subtype.ext h
    have hSv_card : Sv.card = Fintype.card (IncidentFace D.center v) := by
      rw [Finset.card_image_of_injective _ hSv_inj, Finset.card_univ]
    have hSv_filt : Sv.filter (· ∈ Ext) = Sv ∩ Ext := Finset.filter_mem_eq_inter
    have hang := VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover hv_nb
    have hcard_inc := VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover hv_nb
    have hSv_lhs : (∑ fi : IncidentFace D.center v,
        ((if fi.val ∈ Ext then w₁ fi.val + w₂ fi.val else 0) + VoronoiStarArea.area fi.val)) =
        (∑ f ∈ Sv ∩ Ext, (w₁ f + w₂ f)) + (∑ f ∈ Sv, VoronoiStarArea.area f) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have h1 := (Finset.sum_image (s := Finset.univ) (f := fun f => if f ∈ Ext then w₁ f + w₂ f else 0)
            (g := fun fi : IncidentFace D.center v => fi.val) (fun a _ b _ h => hSv_inj h)).symm
        change (∑ fi : IncidentFace D.center v, if fi.val ∈ Ext then w₁ fi.val + w₂ fi.val else 0) =
            ∑ f ∈ Sv, (if f ∈ Ext then w₁ f + w₂ f else 0) at h1
        rw [h1, ← Finset.sum_filter, hSv_filt]
      · exact (Finset.sum_image (s := Finset.univ) (f := VoronoiStarArea.area)
          (g := fun fi : IncidentFace D.center v => fi.val) (fun a _ b _ h => hSv_inj h)).symm
    have hSv_rhs : (∑ fi : IncidentFace D.center v,
        ((if fi.val ∈ Ext then b + (C1 - A0) else b) + p * VoronoiStarBudget.faceAngle fi) * D.rho ^ 2) =
        ((Sv.card : ℝ) * b + ((Sv ∩ Ext).card : ℝ) * (C1 - A0) + p * (2 * Real.pi)) * D.rho ^ 2 := by
      rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hang]
      have hsp_fi : (∑ fi : IncidentFace D.center v, if fi.val ∈ Ext then b + (C1 - A0) else b) =
          (∑ _fi : IncidentFace D.center v, b) +
          (∑ fi : IncidentFace D.center v, if fi.val ∈ Ext then (C1 - A0) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun fi _ => by split_ifs <;> ring
      rw [hsp_fi, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hSv_card]
      have h2 := (Finset.sum_image (s := Finset.univ) (f := fun f => if f ∈ Ext then (C1 - A0) else 0)
        (g := fun fi : IncidentFace D.center v => fi.val) (fun a _ b _ h => hSv_inj h)).symm
      change (∑ fi : IncidentFace D.center v, if fi.val ∈ Ext then (C1 - A0) else 0) =
          ∑ f ∈ Sv, (if f ∈ Ext then (C1 - A0) else 0) at h2
      rw [h2, ← Finset.sum_filter, hSv_filt, Finset.sum_const, nsmul_eq_mul]
    rw [hSv_lhs, hSv_rhs] at hSv_sum
    have hExt_diff_sum := Finset.sum_le_sum (s := Ext \ Sv) fun f hf =>
      hExt_ptwise f (Finset.mem_sdiff.mp hf).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hExt_diff_sum
    have hExt_diff_budget :
        (∑ f ∈ Ext \ Sv, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1)) =
        ((Ext \ Sv).card : ℝ) * A0 + (2 * ((4 - sh₁.card : ℕ) : ℝ) - ((Sv ∩ Ext).card : ℝ)) * (C1 - A0) := by
      have hdisjE : Disjoint (Ext \ Sv) (Sv ∩ Ext) :=
        Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hunE : (Ext \ Sv) ∪ (Sv ∩ Ext) = Ext := by
        ext f; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> first | exact h1 | exact h2
        · intro hf; by_cases hs : f ∈ Sv
          · exact Or.inr ⟨hs, hf⟩
          · exact Or.inl ⟨hf, hs⟩
      have hfull := hExt_budget
      rw [← hunE, Finset.sum_union hdisjE] at hfull
      have hSvE : (∑ f ∈ Sv ∩ Ext, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1)) =
          ((Sv ∩ Ext).card : ℝ) * C1 := by
        refine (Finset.sum_congr rfl fun f hf => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
        have hnotI : f ∉ Ext₁ ∩ Ext₂ := fun hi =>
          Finset.disjoint_left.mp hDisj_Sv_Inter (Finset.mem_inter.mp hf).1 hi
        simp [hnotI]
      have hcardU : ((Ext \ Sv).card : ℝ) + ((Sv ∩ Ext).card : ℝ) = (Ext.card : ℝ) := by
        have hcu : (Ext \ Sv).card + (Sv ∩ Ext).card = Ext.card := by
          rw [← Finset.card_union_of_disjoint hdisjE, hunE]
        exact_mod_cast hcu
      rw [hSvE] at hfull
      calc (∑ f ∈ Ext \ Sv, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1))
          = ((∑ f ∈ Ext \ Sv, (if f ∈ Ext₁ ∩ Ext₂ then (2 * C1 - A0) else C1)) + ((Sv ∩ Ext).card : ℝ) * C1) -
              ((Sv ∩ Ext).card : ℝ) * C1 := by ring
        _ = (Ext.card : ℝ) * A0 + (2 * ((4 - sh₁.card : ℕ) : ℝ)) * (C1 - A0) - ((Sv ∩ Ext).card : ℝ) * C1 := by
              rw [hfull, hunE]
        _ = ((Ext \ Sv).card : ℝ) * A0 + (2 * ((4 - sh₁.card : ℕ) : ℝ) - ((Sv ∩ Ext).card : ℝ)) * (C1 - A0) := by
              rw [← hcardU]; ring
    rw [hExt_diff_budget] at hExt_diff_sum
    have hdisj_w : (∑ f ∈ Ext \ Sv, w₁ f) + (∑ f ∈ Ext \ Sv, w₂ f) + (∑ f ∈ Sv ∩ Ext, (w₁ f + w₂ f)) =
        (∑ i ∈ un₁, eSq₁ i) + (∑ j ∈ un₂, eSq₂ j) := by
      have hdisjE : Disjoint (Ext \ Sv) (Sv ∩ Ext) :=
        Finset.disjoint_left.mpr fun f h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hunE : (Ext \ Sv) ∪ (Sv ∩ Ext) = Ext := by
        ext f; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> first | exact h1 | exact h2
        · intro hf; by_cases hs : f ∈ Sv
          · exact Or.inr ⟨hs, hf⟩
          · exact Or.inl ⟨hf, hs⟩
      calc (∑ f ∈ Ext \ Sv, w₁ f) + (∑ f ∈ Ext \ Sv, w₂ f) + (∑ f ∈ Sv ∩ Ext, (w₁ f + w₂ f))
          = (∑ f ∈ Ext \ Sv, (w₁ f + w₂ f)) + (∑ f ∈ Sv ∩ Ext, (w₁ f + w₂ f)) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ f ∈ Ext, (w₁ f + w₂ f) := by rw [← Finset.sum_union hdisjE, hunE]
        _ = (∑ i ∈ un₁, eSq₁ i) + (∑ j ∈ un₂, eSq₂ j) := by
              rw [Finset.sum_add_distrib, hw1_sum, hw2_sum]
    have hunion_sub : ((S₄₁ ∪ S₄₂) ∪ (Ext \ Sv)) ∪ Sv ⊆ innerFaces D :=
      Finset.union_subset (Finset.union_subset hS_sub_in (Finset.sdiff_subset.trans hExt_sub_in)) hSv_sub_in
    have hdisj_1 : Disjoint (S₄₁ ∪ S₄₂) (Ext \ Sv) :=
      (Finset.disjoint_union_left.mpr ⟨hDisj_Ext1_S, hDisj_Ext2_S⟩).symm.mono_right Finset.sdiff_subset
    have hdisj_2 : Disjoint ((S₄₁ ∪ S₄₂) ∪ (Ext \ Sv)) Sv :=
      Finset.disjoint_union_left.mpr ⟨hDisj_Sv_S.symm, disjoint_sdiff_self_left⟩
    have hdef_le := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
      (fun f _ _ => face_deficit_nonneg D.normalizedCover f)
    rw [Finset.sum_union hdisj_2, Finset.sum_union hdisj_1,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
        Finset.card_union_of_disjoint hDisj_S, hS41_card, hS42_card] at hdef_le
    have hSv_card_ge : (8 : ℝ) ≤ (Sv.card : ℝ) := by
      have hc : Sv.card = siteDegree D v := by
        rw [Finset.card_image_of_injective _ hSv_inj, Finset.card_univ, hcard_inc]; rfl
      rw [hc]; exact_mod_cast hdV
    have hbase8 : (7354 / 10000 : ℝ) ≤ 8 * (A0 - VoronoiStarArea.height a) := by
      have hs2_hi : Real.sqrt 2 ≤ 1414214 / 10 ^ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hA0 := A0_bounds.1
      rw [hhp]; linarith
    have hturn : 8 * a = 2 * Real.pi := by dsimp [a]; ring
    have h8_bd : (7354 / 10000 : ℝ) ≤ (Sv.card : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
      calc (7354 / 10000 : ℝ) ≤ 8 * (A0 - VoronoiStarArea.height a) := hbase8
        _ = 8 * (A0 - b) - p * (2 * Real.pi) := by rw [← hturn]; dsimp [b]; ring
        _ ≤ (Sv.card : ℝ) * (A0 - b) - p * (2 * Real.pi) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right hSv_card_ge hA_b_nn) _
    have h4sub : ((4 - sh₁.card : ℕ) : ℝ) = 4 - (sh₁.card : ℝ) := by
      rw [Nat.cast_sub (hs_le.trans (by decide))]; push_cast; rfl
    rw [h4sub] at hExt_diff_sum
    have hρ2 : 0 ≤ D.rho ^ 2 := sq_nonneg D.rho
    have h8ρ : (7354 / 10000 : ℝ) * D.rho ^ 2 ≤
        ((Sv.card : ℝ) * (A0 - b) - p * (2 * Real.pi)) * D.rho ^ 2 :=
      mul_le_mul_of_nonneg_right h8_bd hρ2
    have hcbρ : (12 * A0 - 4 * C1 - 4) * D.rho ^ 2 ≤
        ((16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ)) * D.rho ^ 2 :=
      mul_le_mul_of_nonneg_right hcard_base hρ2
    have hstep1 :
        ((16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ)) * D.rho ^ 2 +
        ((Sv.card : ℝ) * (A0 - b) - p * (2 * Real.pi)) * D.rho ^ 2 ≤ innerAreaDeficit D := by
      unfold innerAreaDeficit
      have hsub_area : (∑ f ∈ S₄₁ ∪ S₄₂, VoronoiStarArea.area f) + (∑ f ∈ Ext \ Sv, VoronoiStarArea.area f) +
          (∑ f ∈ Sv, VoronoiStarArea.area f) ≤
          2 * (sh₁.card : ℝ) * D.rho ^ 2 +
          (((Ext \ Sv).card : ℝ) * A0 + (2 * (4 - (sh₁.card : ℝ)) - ((Sv ∩ Ext).card : ℝ)) * (C1 - A0)) * D.rho ^ 2 +
          ((Sv.card : ℝ) * b + ((Sv ∩ Ext).card : ℝ) * (C1 - A0) + p * (2 * Real.pi)) * D.rho ^ 2 := by
        linarith [hSum_S, hSh_sum, hExt_diff_sum, hSv_sum, hdisj_w]
      have hring :
          ((16 - 2 * (sh₁.card : ℝ)) * A0 - (8 - 2 * (sh₁.card : ℝ)) * C1 - 2 * (sh₁.card : ℝ)) * D.rho ^ 2 +
          ((Sv.card : ℝ) * (A0 - b) - p * (2 * Real.pi)) * D.rho ^ 2 =
          ((4 : ℝ) * (A0 * D.rho ^ 2) + (4 : ℝ) * (A0 * D.rho ^ 2) +
            ((Ext \ Sv).card : ℝ) * (A0 * D.rho ^ 2) + (Sv.card : ℝ) * (A0 * D.rho ^ 2)) -
          (2 * (sh₁.card : ℝ) * D.rho ^ 2 +
            (((Ext \ Sv).card : ℝ) * A0 + (2 * (4 - (sh₁.card : ℝ)) - ((Sv ∩ Ext).card : ℝ)) * (C1 - A0)) * D.rho ^ 2 +
            ((Sv.card : ℝ) * b + ((Sv ∩ Ext).card : ℝ) * (C1 - A0) + p * (2 * Real.pi)) * D.rho ^ 2) := by ring
      have hdef' :
          ((4 : ℝ) * (A0 * D.rho ^ 2) + (4 : ℝ) * (A0 * D.rho ^ 2) +
            ((Ext \ Sv).card : ℝ) * (A0 * D.rho ^ 2) + (Sv.card : ℝ) * (A0 * D.rho ^ 2)) -
          ((∑ f ∈ S₄₁ ∪ S₄₂, VoronoiStarArea.area f) + (∑ f ∈ Ext \ Sv, VoronoiStarArea.area f) +
            (∑ f ∈ Sv, VoronoiStarArea.area f)) ≤
          ∑ f ∈ innerFaces D, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
        have h44 : (((4 + 4 : Nat) : ℝ)) = (4 : ℝ) + (4 : ℝ) := by norm_num
        rw [h44] at hdef_le
        linarith [hdef_le]
      linarith [hdef', hsub_area, hring]
    linarith [hstep1, h8ρ, hcbρ]

/-- **Unified Two-`deg = 4` Deep-Site Inner-Deficit Bound**: ANY two distinct `deg = 4`
deep sites `z₁ ≠ z₂` on `D` (adjacent OR non-adjacent!) force
`(29864 / 10000) * D.rho² < innerAreaDeficit D`. -/
theorem two_deg4_deep_inner_deficit_gt (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hneq : z₁ ≠ z₂) (hd₁ : siteDegree D z₁ = 4) (hd₂ : siteDegree D z₂ = 4) :
    (29864 / 10000 : ℝ) * D.rho ^ 2 < innerAreaDeficit D := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  by_cases hadj : VoronoiAdjacent D.center z₁ z₂
  · have h := lemma_2B_adjacent_deg4_deep_inner_deficit D hz₁ hz₂ hadj hd₁ hd₂
    have hc := DiskCovering.N30.Lower.Geometry.StarAreaReduction.lemma_2B_numeric_constant
    nlinarith
  · have h := two_nonadj_deg4_deep_inner_deficit_aux D hz₁ hz₂ hneq hadj hd₁ hd₂ none
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at h
    have hA0 := A0_bounds.1
    have hC1 : C1 = 4301 / 2000 := rfl
    nlinarith

/-- **Unified `twoD4AdjGe8` Exclusion**: if `innerAreaDeficit D < (37218 / 10000) * D.rho²`
(true for ALL `(17,0) ≤ 92/25 = 3.68`, `(17,1) ≤ 2.77`, `(18,0) ≤ 2.81`, `(18,1) ≤ 2.35`!),
then whenever there are two distinct `deg = 4` deep sites, EVERY `deg ≥ 8` deep site
must be adjacent to a `deg = 4` deep site. -/
theorem two_d4_forbid_nonadj_8_of_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    {D_ub : ℝ} (hdef : innerAreaDeficit D ≤ D_ub * D.rho ^ 2)
    (hD : D_ub < 37218 / 10000)
    (hd4 : 2 ≤ ((DeepSites D).filter fun v => siteDegree D v = 4).card) :
    ∀ v ∈ DeepSites D, 8 ≤ siteDegree D v →
      ∃ u ∈ DeepSites D, VoronoiAdjacent D.center v u ∧ siteDegree D u = 4 := by
  intro v hv hdV
  by_contra hnone
  push Not at hnone
  obtain ⟨z₁, hz₁m, z₂, hz₂m, hneq⟩ := Finset.one_lt_card.mp (show 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card by omega)
  obtain ⟨hz₁, hd₁⟩ := Finset.mem_filter.mp hz₁m
  obtain ⟨hz₂, hd₂⟩ := Finset.mem_filter.mp hz₂m
  have hna1 : ¬ VoronoiAdjacent D.center v z₁ := fun ha => hnone z₁ hz₁ ha hd₁
  have hna2 : ¬ VoronoiAdjacent D.center v z₂ := fun ha => hnone z₂ hz₂ ha hd₂
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  by_cases hadj : VoronoiAdjacent D.center z₁ z₂
  · have h := lemma_2B_adjacent_deg4_deep_inner_deficit D hz₁ hz₂ hadj hd₁ hd₂
    have hc := DiskCovering.N30.Lower.Geometry.StarAreaReduction.lemma_2B_numeric_constant
    nlinarith
  · have h := two_nonadj_deg4_deep_inner_deficit_aux D hz₁ hz₂ hneq hadj hd₁ hd₂
      (some ⟨v, hv, hdV, hna1, hna2⟩)
    simp only [Option.isSome_some, ↓reduceIte] at h
    have hA0 := A0_bounds.1
    have hC1 : C1 = 4301 / 2000 := rfl
    nlinarith

/-- Unified `innerAreaDeficit D` upper bounds for all five `useIntCore = 1` `(B, e1)` rows
(`(16,0) ≤ 98/25`, `(17,0) ≤ 92/25`, `(17,1) ≤ 277/100`, `(18,0) ≤ 281/100`, `(18,1) ≤ 47/20`). -/
theorem innerAreaDeficit_le_of_intCore_Be1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (he2 : quadCapCount D = 0) :
    (D.B = 16 → singleEarCount D = 0 → innerAreaDeficit D ≤ (98 / 25 : ℝ) * D.rho ^ 2) ∧
    (D.B = 17 → singleEarCount D = 0 → innerAreaDeficit D ≤ (92 / 25 : ℝ) * D.rho ^ 2) ∧
    (D.B = 17 → singleEarCount D = 1 → innerAreaDeficit D ≤ (277 / 100 : ℝ) * D.rho ^ 2) ∧
    (D.B = 18 → singleEarCount D = 0 → innerAreaDeficit D ≤ (281 / 100 : ℝ) * D.rho ^ 2) ∧
    (D.B = 18 → singleEarCount D = 1 → innerAreaDeficit D ≤ (47 / 20 : ℝ) * D.rho ^ 2) := by
  have hClean := cleanSingleEarLayout_of_cover D hT he2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hB he1
    exact (unconditional_e0_innerAreaDeficit_le D hT
      (DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.oooBoundaryEdges_empty_of_counts_zero D hT he1 he2)).1 hm30 hB
  · intro hB he1
    exact (unconditional_e0_innerAreaDeficit_le D hT
      (DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.oooBoundaryEdges_empty_of_counts_zero D hT he1 he2)).2.1 hm30 hB
  · intro hB he1
    exact (coupled_b17_e1_innerAreaDeficit_le D hT hm30 hB hClean he1).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg D.rho))
  · intro hB he1
    exact (unconditional_e0_innerAreaDeficit_le D hT
      (DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.oooBoundaryEdges_empty_of_counts_zero D hT he1 he2)).2.2.1 hm30 hB
  · intro hB he1
    have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
      (d0N := 358) (d0D := 1000) (d1N := 494) (d1D := 1000) (duN := 47) (duD := 20)
      (by decide) hB he1
    simp only [show D.m ≠ 29 by omega, ↓reduceIte, sub_zero] at h
    exact h

/-- **Closes all `17/17` `d = 2, maxD4 = 1` slices (`5` `(16,0)` + `6` `(17,1)` + `3` `(18,0)` + `3` `(18,1)`)
AND `d = 2, (17, 0)` unconditionally!** -/
theorem maxD4_one_d2_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (he2 : quadCapCount D = 0)
    (hBe1 : (D.B = 16 ∧ singleEarCount D = 0) ∨ (D.B = 17 ∧ singleEarCount D = 0) ∨
      (D.B = 17 ∧ singleEarCount D = 1) ∨ (D.B = 18 ∧ singleEarCount D = 0) ∨
      (D.B = 18 ∧ singleEarCount D = 1)) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
  by_contra hgt
  obtain ⟨z₁, hz₁m, z₂, hz₂m, hne⟩ := Finset.one_lt_card.mp (show 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card by omega)
  obtain ⟨hz₁, hd₁⟩ := Finset.mem_filter.mp hz₁m
  obtain ⟨hz₂, hd₂⟩ := Finset.mem_filter.mp hz₂m
  have hadj := d2_deepSites_adjacent_of_cover D hT hm30 hd2 hz₁ hz₂ hne
  have hlb := lemma_2B_adjacent_deg4_deep_inner_deficit D hz₁ hz₂ hadj hd₁ hd₂
  have hbd := innerAreaDeficit_le_of_intCore_Be1 D hT hm30 he2
  have hub : innerAreaDeficit D ≤ (98 / 25 : ℝ) * D.rho ^ 2 := by
    have hρ2 := sq_nonneg D.rho
    rcases hBe1 with ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩
    · exact hbd.1 hB he
    · exact (hbd.2.1 hB he).trans (by nlinarith)
    · exact (hbd.2.2.1 hB he).trans (by nlinarith)
    · exact (hbd.2.2.2.1 hB he).trans (by nlinarith)
    · exact (hbd.2.2.2.2 hB he).trans (by nlinarith)
  have hc := DiskCovering.N30.Lower.Geometry.StarAreaReduction.lemma_2B_numeric_constant
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- **Closes all `7/7` `d ∈ {3, 4}, (17, 1) / (18, 0) / (18, 1), maxD4 = 1` slices unconditionally!**
Combined with `maxD4_one_d2_of_cover`, this closes **`24/40`** `maxD4 = 1` slices unconditionally. -/
theorem maxD4_one_b17e1_b18_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (he2 : quadCapCount D = 0)
    (hBe1 : (D.B = 17 ∧ singleEarCount D = 1) ∨ (D.B = 18 ∧ singleEarCount D = 0) ∨
      (D.B = 18 ∧ singleEarCount D = 1)) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
  by_contra hgt
  obtain ⟨z₁, hz₁m, z₂, hz₂m, hne⟩ := Finset.one_lt_card.mp (show 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card by omega)
  obtain ⟨hz₁, hd₁⟩ := Finset.mem_filter.mp hz₁m
  obtain ⟨hz₂, hd₂⟩ := Finset.mem_filter.mp hz₂m
  have hlb := two_deg4_deep_inner_deficit_gt D hz₁ hz₂ hne hd₁ hd₂
  have hbd := innerAreaDeficit_le_of_intCore_Be1 D hT hm30 he2
  have hub : innerAreaDeficit D ≤ (281 / 100 : ℝ) * D.rho ^ 2 := by
    have hρ2 := sq_nonneg D.rho
    rcases hBe1 with ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩
    · exact (hbd.2.2.1 hB he).trans (by nlinarith)
    · exact hbd.2.2.2.1 hB he
    · exact (hbd.2.2.2.2 hB he).trans (by nlinarith)
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- Isolates the `(B = 16, e1 = 0), d ∈ {3, 4}` `maxD4 = 1` subcase (`16/40`),
closed by the `p = 3/5` outer-band lower bound in `FlowDuality.ZeroEarParams`. -/
theorem maxD4_one_b16_of_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hdef : innerAreaDeficit D ≤ (29864 / 10000 : ℝ) * D.rho ^ 2) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
  by_contra hgt
  obtain ⟨z₁, hz₁m, z₂, hz₂m, hne⟩ := Finset.one_lt_card.mp (show 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card by omega)
  obtain ⟨hz₁, hd₁⟩ := Finset.mem_filter.mp hz₁m
  obtain ⟨hz₂, hd₂⟩ := Finset.mem_filter.mp hz₂m
  linarith [two_deg4_deep_inner_deficit_gt D hz₁ hz₂ hne hd₁ hd₂]

/-- **Closes all `30/30` (100%!) `twoD4AdjGe8 > 0` slices unconditionally**
across ALL `d ∈ {2, 3, 4}` and ALL `(B, e1) ∈ {(17, 0), (17, 1), (18, 0), (18, 1)}`. -/
theorem twoD4AdjGe8_of_Be1_and_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (he2 : quadCapCount D = 0)
    (hBe1 : (D.B = 17 ∧ singleEarCount D = 0) ∨ (D.B = 17 ∧ singleEarCount D = 1) ∨
      (D.B = 18 ∧ singleEarCount D = 0) ∨ (D.B = 18 ∧ singleEarCount D = 1)) :
    2 ≤ ((DeepSites D).filter fun v => siteDegree D v = 4).card →
    ∀ v ∈ DeepSites D, 8 ≤ siteDegree D v →
      ∃ u ∈ DeepSites D, VoronoiAdjacent D.center v u ∧ siteDegree D u = 4 := by
  intro hd4
  have hbd := innerAreaDeficit_le_of_intCore_Be1 D hT hm30 he2
  have hub : innerAreaDeficit D ≤ (92 / 25 : ℝ) * D.rho ^ 2 := by
    have hρ2 := sq_nonneg D.rho
    rcases hBe1 with ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩
    · exact hbd.2.1 hB he
    · exact (hbd.2.2.1 hB he).trans (by nlinarith)
    · exact (hbd.2.2.2.1 hB he).trans (by nlinarith)
    · exact (hbd.2.2.2.2 hB he).trans (by nlinarith)
  exact two_d4_forbid_nonadj_8_of_innerAreaDeficit_le D hub (by norm_num) hd4

end Geometry

/-! ## Section 2: `FastSet`, `compositions`, `canonAutVec`, & `enumerateIC` Completeness -/

section EnumIC

/-- Exact linear-probing soundness: when `keys` has a power-of-2 length and contains at least
one `none` slot, `probeSlotAux` can only stop on `some k'` when `k' == k`. -/
private theorem probeSlotAux_some_eq {K : Type} [BEq K]
    (keys : Array (Option K)) (mask : Nat) (k k' : K)
    (hMask : mask + 1 = keys.size)
    (hPow : ∃ q, keys.size = 2 ^ q)
    (hSlot : ∀ s < keys.size, ((s + 1) &&& mask) = (s + 1) % keys.size)
    (hFree : ∃ i < keys.size, keys[i]? = some none) :
    ∀ (fuel slot : Nat), slot < keys.size →
      (∃ j < fuel, keys[(slot + j) % keys.size]? = some none) →
      keys.getD (probeSlotAux keys mask k fuel slot) none = some k' → (k' == k) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ ⟨j, hj, _⟩; omega
  | succ f ih =>
    intro slot hlt ⟨j, hj, hfree⟩ hget
    unfold probeSlotAux at hget
    cases hc : keys.getD slot none with
    | none => simp [hc] at hget
    | some k0 =>
      simp only [hc] at hget
      by_cases heq : (k0 == k) = true
      · simp only [heq, ↓reduceIte, hc, Option.some.injEq] at hget
        exact hget ▸ heq
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
        have hpos : 0 < j := by
          by_contra h0; have : j = 0 := by omega
          subst this; simp [Nat.mod_eq_of_lt hlt] at hfree
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hc
          simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hfree
          simp [hfree] at hc
        have hnext : (slot + 1) &&& mask = (slot + 1) % keys.size := hSlot slot hlt
        rw [hnext] at hget
        have hnlt : (slot + 1) % keys.size < keys.size := Nat.mod_lt _ (by omega)
        refine ih ((slot + 1) % keys.size) hnlt ⟨j - 1, by omega, ?_⟩ hget
        have hmod : ((slot + 1) % keys.size + (j - 1)) % keys.size = (slot + j) % keys.size := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hmod]; exact hfree

/-- Power-of-2 mask helper: for `n = 2^q` (`q ≥ 1`), `a &&& (n - 1) = a % n`. -/
private theorem and_pred_pow2 (a q : Nat) : a &&& (2 ^ q - 1) = a % 2 ^ q :=
  Nat.and_two_pow_sub_one_eq_mod a q

/-- Invariant on `FastSet K` tracking exact key membership for `contains = true`. -/
private structure FastSetInv {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (s : FastSet K) (P : K → Prop) : Prop where
  pow2 : ∃ q, s.map.keys.size = 2 ^ q ∧ 8 ≤ s.map.keys.size
  mask_eq : s.map.mask + 1 = s.map.keys.size
  vals_sz : s.map.vals.size = s.map.keys.size
  cnt_lt : s.map.count < s.map.keys.size
  cnt_eq : (List.range s.map.keys.size |>.filter fun i => (s.map.keys.getD i none).isSome).length =
    s.map.count
  mem_imp : ∀ i < s.map.keys.size, ∀ k, s.map.keys.getD i none = some k → P k

private theorem FastSetInv_free {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {s : FastSet K} {P : K → Prop} (h : FastSetInv s P) :
    ∃ i < s.map.keys.size, s.map.keys[i]? = some none := by
  by_contra hno; push Not at hno
  have hall : (List.range s.map.keys.size).filter (fun i => (s.map.keys.getD i none).isSome) =
      List.range s.map.keys.size := by
    refine List.filter_eq_self.mpr fun i hi => ?_
    have hilt := List.mem_range.mp hi
    have hne := hno i hilt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt, Option.getD_some]
    cases hc : s.map.keys[i] with
    | none => exact (hne (by rw [Array.getElem?_eq_getElem hilt, hc])).elim
    | some _ => rfl
  have := h.cnt_eq; rw [hall, List.length_range] at this
  have := h.cnt_lt; omega

private theorem FastSetInv_contains_imp {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {s : FastSet K} {P : K → Prop} (h : FastSetInv s P) {k : K}
    (hc : s.map.contains k = true) : P k := by
  unfold FastMap.contains FastMap.getOpt at hc
  obtain ⟨q, hq, h8⟩ := h.pow2
  have hmask : s.map.mask = 2 ^ q - 1 := by have := h.mask_eq; omega
  have hs0 : (hash k).toNat &&& s.map.mask < s.map.keys.size := by
    rw [hmask, and_pred_pow2, hq]; exact Nat.mod_lt _ (by omega)
  have hSlot : ∀ sl < s.map.keys.size, ((sl + 1) &&& s.map.mask) = (sl + 1) % s.map.keys.size :=
    fun sl _ => by rw [hmask, and_pred_pow2, hq]
  obtain ⟨fi, hfi, hfn⟩ := FastSetInv_free h
  have hfind : ∃ j < s.map.keys.size,
      s.map.keys[(((hash k).toNat &&& s.map.mask) + j) % s.map.keys.size]? = some none := by
    let s0 := (hash k).toNat &&& s.map.mask
    refine ⟨(fi + s.map.keys.size - s0) % s.map.keys.size,
      Nat.mod_lt _ (by omega), ?_⟩
    have hadd : (s0 + (fi + s.map.keys.size - s0) % s.map.keys.size) % s.map.keys.size = fi := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show s0 + (fi + s.map.keys.size - s0) = fi + s.map.keys.size by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hfi]
    change s.map.keys[(s0 + (fi + s.map.keys.size - s0) % s.map.keys.size) % s.map.keys.size]? = some none
    rw [hadd]; exact hfn
  cases hget : s.map.keys.getD (probeSlotAux s.map.keys s.map.mask k s.map.keys.size
      ((hash k).toNat &&& s.map.mask)) none with
  | none => simp [hget] at hc
  | some k' =>
    have heq := probeSlotAux_some_eq s.map.keys s.map.mask k k' h.mask_eq ⟨q, hq⟩ hSlot
      ⟨fi, hfi, hfn⟩ s.map.keys.size _ hs0 hfind hget
    have hk' : k' = k := eq_of_beq heq
    have hslt : probeSlotAux s.map.keys s.map.mask k s.map.keys.size
        ((hash k).toNat &&& s.map.mask) < s.map.keys.size := by
      have hgen : ∀ fuel sl, sl < s.map.keys.size →
          probeSlotAux s.map.keys s.map.mask k fuel sl < s.map.keys.size := by
        intro fuel; induction fuel with
        | zero => intro sl hsl; exact hsl
        | succ f ih =>
          intro sl hsl; unfold probeSlotAux
          cases s.map.keys.getD sl none with
          | none => exact hsl
          | some k'' =>
            dsimp only
            by_cases hkq : (k'' == k) = true
            · simp [hkq, hsl]
            · simp [hkq]; exact ih _ (by rw [hSlot sl hsl]; exact Nat.mod_lt _ (by omega))
      exact hgen _ _ hs0
    exact hk' ▸ h.mem_imp _ hslt k' hget

private theorem FastSetInv_empty {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (expected : Nat) (hbd : expected * 2 + 8 ≤ 2 ^ 67) :
    FastSetInv (FastSet.empty (K := K) expected) (fun _ => False) := by
  obtain ⟨q, hq, _, h8⟩ := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2_spec hbd
  refine ⟨⟨q, by simp [FastSet.empty, FastMap.empty, hq], by simp [FastSet.empty, FastMap.empty, hq, h8]⟩,
    by simp [FastSet.empty, FastMap.empty, hq]; omega,
    by simp [FastSet.empty, FastMap.empty, hq],
    by simp [FastSet.empty, FastMap.empty, hq],
    ?_, fun i hi k hk => by
      simp [FastSet.empty, FastMap.empty, hq, Array.getD_eq_getD_getElem?,
        show i < 2 ^ q by simpa [FastSet.empty, FastMap.empty, hq] using hi] at hk⟩
  simp only [FastSet.empty, FastMap.empty]
  have : ∀ l : List Nat, (∀ i ∈ l, i < (Array.replicate (2 ^ q) (none : Option K)).size) →
      (l.filter fun i => ((Array.replicate (2 ^ q) (none : Option K)).getD i none).isSome) = [] := by
    intro l hl; refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    have hilt := hl i hi; simp [Array.getD_eq_getD_getElem?,
      show i < 2 ^ q by simpa using hilt]
  rw [hq, this _ (fun i hi => by simpa using List.mem_range.mp hi)]; rfl

private theorem insertRaw_preserves_keys_subset {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (m : FastMap K) (k : K) (v : Int) (P : K → Prop)
    (hsz : 0 < m.keys.size)
    (hvals : m.vals.size = m.keys.size)
    (hcnt : (List.range m.keys.size |>.filter fun i => (m.keys.getD i none).isSome).length = m.count)
    (hmem : ∀ i < m.keys.size, ∀ k', m.keys.getD i none = some k' → P k')
    (hmask : m.mask + 1 = m.keys.size) (hpow : ∃ q, m.keys.size = 2 ^ q)
    (_hslot_bd : m.count < m.keys.size) :
    let m' := m.insertRaw k v
    m'.keys.size = m.keys.size ∧ m'.mask = m.mask ∧ m'.vals.size = m.vals.size ∧
    m'.count ≤ m.count + 1 ∧
    (List.range m'.keys.size |>.filter fun i => (m'.keys.getD i none).isSome).length = m'.count ∧
    (∀ i < m'.keys.size, ∀ k', m'.keys.getD i none = some k' → k' = k ∨ P k') := by
  dsimp only [FastMap.insertRaw]
  have hs0 : (hash k).toNat &&& m.mask < m.keys.size := by
    obtain ⟨q, hq⟩ := hpow
    rw [show m.mask = 2 ^ q - 1 by omega, and_pred_pow2, hq]; exact Nat.mod_lt _ (by omega)
  have hslt : probeSlotAux m.keys m.mask k m.keys.size ((hash k).toNat &&& m.mask) < m.keys.size := by
    obtain ⟨q, hq⟩ := hpow
    have hgen : ∀ fuel sl, sl < m.keys.size → probeSlotAux m.keys m.mask k fuel sl < m.keys.size := by
      intro fuel; induction fuel with
      | zero => intro sl hsl; exact hsl
      | succ f ih =>
        intro sl hsl; unfold probeSlotAux
        cases m.keys.getD sl none with
        | none => exact hsl
        | some k'' =>
          dsimp only
          by_cases hkq : (k'' == k) = true
          · simp [hkq, hsl]
          · simp [hkq]
            exact ih _ (by rw [show m.mask = 2 ^ q - 1 by omega, and_pred_pow2, hq]; exact Nat.mod_lt _ (by omega))
    exact hgen _ _ hs0
  set sl := probeSlotAux m.keys m.mask k m.keys.size ((hash k).toNat &&& m.mask)
  have getElem?_set!_self {α : Type} (xs : Array α) {i : Nat} (hi : i < xs.size) (a : α) :
      (xs.set! i a)[i]? = some a := by
    change (xs.setIfInBounds i a)[i]? = some a
    rw [Array.getElem?_setIfInBounds_self, ite_eq_left hi]
  have getElem?_set!_ne {α : Type} (xs : Array α) {i j : Nat} (hne : i ≠ j) (a : α) :
      (xs.set! i a)[j]? = xs[j]? := by
    change (xs.setIfInBounds i a)[j]? = xs[j]?
    exact Array.getElem?_setIfInBounds_ne hne
  cases hc : m.keys.getD sl none with
  | some k0 =>
    simp only
    exact ⟨trivial, trivial, by simp, by omega, hcnt,
      fun i hi k' hk' => Or.inr (hmem i hi k' hk')⟩
  | none =>
    simp only
    have hcnt' : (List.range (m.keys.set! sl (some k)).size |>.filter fun i =>
        ((m.keys.set! sl (some k)).getD i none).isSome).length = m.count + 1 := by
      rw [Array.size_set!]
      have hcnt_add : ∀ l : List Nat, l.Nodup → sl ∈ l →
          (l.filter fun i => ((m.keys.set! sl (some k)).getD i none).isSome).length =
          (l.filter fun i => (m.keys.getD i none).isSome).length + 1 := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons x xs ih =>
          intro hnd hm
          obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
          by_cases hx : x = sl
          · subst x
            have hrest : xs.filter (fun i => ((m.keys.set! sl (some k)).getD i none).isSome) =
                xs.filter (fun i => (m.keys.getD i none).isSome) :=
              List.filter_congr fun i hi => by
                have hne : i ≠ sl := fun h => hxn (h ▸ hi)
                simp only [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm hne)]
            have hfx : (m.keys.getD sl none).isSome = false := by rw [hc]; rfl
            have htx : ((m.keys.set! sl (some k)).getD sl none).isSome = true := by
              rw [Array.getD_eq_getD_getElem?, getElem?_set!_self m.keys hslt]; rfl
            simp only [List.filter_cons, hrest, htx, hfx, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
          · have hxs_mem : sl ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hx)
            have hx_eq : ((m.keys.set! sl (some k)).getD x none).isSome = (m.keys.getD x none).isSome := by
              simp only [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm hx)]
            simp only [List.filter_cons, hx_eq]
            by_cases hb : (m.keys.getD x none).isSome = true
            · simp only [hb, ite_true, List.length_cons]; rw [ih hnd' hxs_mem]
            · simp only [hb]; exact ih hnd' hxs_mem
      rw [hcnt_add _ List.nodup_range (List.mem_range.mpr hslt), hcnt]
    refine ⟨by simp, trivial, by simp [hvals], le_rfl, hcnt',
      fun i hi k' hk' => ?_⟩
    rw [Array.size_set!] at hi
    by_cases h : i = sl
    · subst h
      rw [Array.getD_eq_getD_getElem?, getElem?_set!_self m.keys hslt] at hk'
      simp only [Option.getD_some, Option.some.injEq] at hk'
      exact Or.inl hk'.symm
    · rw [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm h)] at hk'
      rw [← Array.getD_eq_getD_getElem?] at hk'
      exact Or.inr (hmem i hi k' hk')

private theorem FastSetInv_add {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {s : FastSet K} {P : K → Prop} (h : FastSetInv s P) (k : K) :
    FastSetInv (s.add k) (fun x => x = k ∨ P x) := by
  have hrehash : ∀ (m : FastMap K), (∃ q, m.keys.size = 2 ^ q ∧ 8 ≤ m.keys.size) →
      m.mask + 1 = m.keys.size → m.vals.size = m.keys.size → m.count < m.keys.size →
      (List.range m.keys.size |>.filter fun i => (m.keys.getD i none).isSome).length = m.count →
      (∀ i < m.keys.size, ∀ k', m.keys.getD i none = some k' → P k') →
      let m' := m.rehash (m.keys.size * 2)
      m'.keys.size = m.keys.size * 2 ∧
      (∃ q, m'.keys.size = 2 ^ q ∧ 8 ≤ m'.keys.size) ∧
      m'.mask + 1 = m'.keys.size ∧ m'.vals.size = m'.keys.size ∧
      m'.count ≤ m.count ∧
      (List.range m'.keys.size |>.filter fun i => (m'.keys.getD i none).isSome).length = m'.count ∧
      (∀ i < m'.keys.size, ∀ k', m'.keys.getD i none = some k' → P k') := by
    intro m ⟨q, hq, h8⟩ hmask hvals hclt hceq hmem
    unfold FastMap.rehash
    let init : FastMap K := {
      keys := Array.replicate (m.keys.size * 2) none,
      vals := Array.replicate (m.keys.size * 2) 0,
      mask := m.keys.size * 2 - 1, count := 0 }
    have hgo : ∀ i acc,
        acc.keys.size = m.keys.size * 2 → acc.mask + 1 = acc.keys.size →
        acc.vals.size = acc.keys.size →
        acc.count ≤ (List.range i |>.filter fun t => (m.keys.getD t none).isSome).length →
        (List.range acc.keys.size |>.filter fun t => (acc.keys.getD t none).isSome).length = acc.count →
        (∀ t < acc.keys.size, ∀ k', acc.keys.getD t none = some k' → P k') →
        let r := FastMap.rehash.go m i acc
        r.keys.size = m.keys.size * 2 ∧ r.mask + 1 = r.keys.size ∧
        r.vals.size = r.keys.size ∧ r.count ≤ m.count ∧
        (List.range r.keys.size |>.filter fun t => (r.keys.getD t none).isSome).length = r.count ∧
        (∀ t < r.keys.size, ∀ k', r.keys.getD t none = some k' → P k') := by
      intro i
      induction hrem : m.keys.size - i generalizing i with
      | zero =>
        intro acc ha1 ha2 ha3 ha4 ha5 ha6
        have hni : ¬ i < m.keys.size := by omega
        unfold FastMap.rehash.go; rw [dite_eq_right hni]
        have hi_eq : i = m.keys.size ∨ m.keys.size ≤ i := Or.inr (by omega)
        have hcnt_le : acc.count ≤ m.count := by
          have hle : (List.range i |>.filter fun t => (m.keys.getD t none).isSome).length = m.count := by
            rw [show i = m.keys.size + (i - m.keys.size) by omega, List.range_add, List.filter_append, List.length_append, hceq]
            have : (List.map (m.keys.size + ·) (List.range (i - m.keys.size))).filter
                (fun t => (m.keys.getD t none).isSome) = [] :=
              List.filter_eq_nil_iff.mpr fun t ht => by
                obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
                simp [Array.getD_eq_getD_getElem?]
            rw [this]; simp
          exact ha4.trans hle.le
        exact ⟨ha1, ha2, ha3, hcnt_le, ha5, ha6⟩
      | succ k ih =>
        intro acc ha1 ha2 ha3 ha4 ha5 ha6
        have hi : i < m.keys.size := by omega
        unfold FastMap.rehash.go; rw [dite_eq_left hi]
        have hstep : (List.range (i + 1) |>.filter fun t => (m.keys.getD t none).isSome).length =
            (List.range i |>.filter fun t => (m.keys.getD t none).isSome).length +
              (if (m.keys[i]).isSome then 1 else 0) := by
          rw [List.range_succ, List.filter_append, List.length_append]
          have hget : m.keys.getD i none = m.keys[i] := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]; rfl
          simp only [List.filter_cons, List.filter_nil, hget]
          by_cases hb : (m.keys[i]).isSome = true <;> simp [hb]
        have hle_m : (List.range i |>.filter fun t => (m.keys.getD t none).isSome).length ≤ m.count := by
          have hceq' := hceq
          rw [show m.keys.size = i + (m.keys.size - i) by omega,
            List.range_add, List.filter_append, List.length_append] at hceq'; omega
        cases hm : m.keys[i] with
        | none =>
          refine ih (i + 1) (by omega) acc ha1 ha2 ha3 ?_ ha5 ha6
          rw [hstep, hm]; simpa using ha4
        | some ki =>
          have hPki : P ki := hmem i hi ki (by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, hm])
          have hpow' : ∃ q', acc.keys.size = 2 ^ q' := ⟨q + 1, by rw [ha1, hq, Nat.pow_succ]⟩
          have hins := insertRaw_preserves_keys_subset acc ki (m.vals.getD i 0) P
            (by omega) ha3 ha5 ha6 ha2 hpow' (by omega)
          refine ih (i + 1) (by omega) _ (hins.1.trans ha1) (by rw [hins.2.1, ha2, hins.1])
            (by rw [hins.2.2.1, ha3, hins.1]) ?_ hins.2.2.2.2.1
            (fun t ht k' hk' => (hins.2.2.2.2.2 t ht k' hk').elim (fun he => he ▸ hPki) id)
          rw [hstep, hm]; simp only [Option.isSome_some, ↓reduceIte]
          exact hins.2.2.2.1.trans (Nat.add_le_add_right ha4 1)
    have hinit_cnt : (List.range init.keys.size |>.filter fun t => (init.keys.getD t none).isSome).length = 0 := by
      have : ∀ l : List Nat, (∀ i ∈ l, i < init.keys.size) →
          (l.filter fun i => (init.keys.getD i none).isSome) = [] := fun l hl =>
        List.filter_eq_nil_iff.mpr fun i hi => by
          have := hl i hi; dsimp [init] at this ⊢
          simp [Array.getD_eq_getD_getElem?, show i < m.keys.size * 2 by simpa using this]
      rw [this _ (fun i hi => List.mem_range.mp hi)]; rfl
    have hr := hgo 0 init (by simp [init]) (by simp [init]; omega) (by simp [init])
      (by simp [init]) hinit_cnt (fun i hi k' hk' => by
        dsimp [init] at hi hk'
        simp [Array.getD_eq_getD_getElem?, show i < m.keys.size * 2 by simpa using hi] at hk')
    exact ⟨hr.1, ⟨q + 1, by rw [hr.1, hq, Nat.pow_succ], by rw [hr.1]; omega⟩, hr.2.1, hr.2.2.1,
      hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  unfold FastSet.add
  dsimp only
  have hbase : let m := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
      (∃ q, m.keys.size = 2 ^ q ∧ 8 ≤ m.keys.size) ∧ m.mask + 1 = m.keys.size ∧
      m.vals.size = m.keys.size ∧ m.count < m.keys.size ∧
      (List.range m.keys.size |>.filter fun i => (m.keys.getD i none).isSome).length = m.count ∧
      (∀ i < m.keys.size, ∀ k', m.keys.getD i none = some k' → P k') := by
    split_ifs with hgt
    · have hr := hrehash s.map h.pow2 h.mask_eq h.vals_sz h.cnt_lt h.cnt_eq h.mem_imp
      have hcnt_lt' : (s.map.rehash (s.map.keys.size * 2)).count < (s.map.rehash (s.map.keys.size * 2)).keys.size := by
        have hsz_eq := hr.1
        have hle := hr.2.2.2.2.1
        have := h.cnt_lt; omega
      exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1, hcnt_lt', hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    · exact ⟨h.pow2, h.mask_eq, h.vals_sz, h.cnt_lt, h.cnt_eq, h.mem_imp⟩
  set m := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
  obtain ⟨⟨q, hq, h8⟩, hmask, hvals, hclt, hceq, hmem⟩ := hbase
  have hs0 : (hash k).toNat &&& m.mask < m.keys.size := by
    rw [show m.mask = 2 ^ q - 1 by omega, and_pred_pow2, hq]; exact Nat.mod_lt _ (by omega)
  have hslt : probeSlotAux m.keys m.mask k m.keys.size ((hash k).toNat &&& m.mask) < m.keys.size := by
    have hgen : ∀ fuel sl, sl < m.keys.size → probeSlotAux m.keys m.mask k fuel sl < m.keys.size := by
      intro fuel; induction fuel with
      | zero => intro sl hsl; exact hsl
      | succ f ih =>
        intro sl hsl; unfold probeSlotAux
        cases m.keys.getD sl none with
        | none => exact hsl
        | some k' =>
          dsimp only
          by_cases heq : (k' == k) = true
          · rw [ite_eq_left heq]; exact hsl
          · rw [ite_eq_right heq]
            exact ih _ (by rw [show m.mask = 2 ^ q - 1 by omega, and_pred_pow2, hq]; exact Nat.mod_lt _ (by omega))
    exact hgen _ _ hs0
  set sl := probeSlotAux m.keys m.mask k m.keys.size ((hash k).toNat &&& m.mask)
  have getElem?_set!_self {α : Type} (xs : Array α) {i : Nat} (hi : i < xs.size) (a : α) :
      (xs.set! i a)[i]? = some a := by
    change (xs.setIfInBounds i a)[i]? = some a
    rw [Array.getElem?_setIfInBounds_self, ite_eq_left hi]
  have getElem?_set!_ne {α : Type} (xs : Array α) {i j : Nat} (hne : i ≠ j) (a : α) :
      (xs.set! i a)[j]? = xs[j]? := by
    change (xs.setIfInBounds i a)[j]? = xs[j]?
    exact Array.getElem?_setIfInBounds_ne hne
  cases hc : m.keys.getD sl none with
  | some _ =>
    exact ⟨⟨q, hq, h8⟩, hmask, hvals, hclt, hceq, fun i hi k' hk' => Or.inr (hmem i hi k' hk')⟩
  | none =>
    have hcnt' : (List.range (m.keys.set! sl (some k)).size |>.filter fun i =>
        ((m.keys.set! sl (some k)).getD i none).isSome).length = m.count + 1 := by
      rw [Array.size_set!]
      have hcnt_add : ∀ l : List Nat, l.Nodup → sl ∈ l →
          (l.filter fun i => ((m.keys.set! sl (some k)).getD i none).isSome).length =
          (l.filter fun i => (m.keys.getD i none).isSome).length + 1 := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons x xs ih =>
          intro hnd hm
          have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
          by_cases hx : x = sl
          · subst x
            have hrest : xs.filter (fun i => ((m.keys.set! sl (some k)).getD i none).isSome) =
                xs.filter (fun i => (m.keys.getD i none).isSome) :=
              List.filter_congr fun i hi => by
                have hne : i ≠ sl := fun h => hxn (h ▸ hi)
                simp only [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm hne)]
            have hfx : (m.keys.getD sl none).isSome = false := by rw [hc]; rfl
            have htx : ((m.keys.set! sl (some k)).getD sl none).isSome = true := by
              rw [Array.getD_eq_getD_getElem?, getElem?_set!_self m.keys hslt]; rfl
            simp only [List.filter_cons, hrest, htx, hfx, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
          · have hxs_mem : sl ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hx)
            have hx_eq : ((m.keys.set! sl (some k)).getD x none).isSome = (m.keys.getD x none).isSome := by
              simp only [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm hx)]
            simp only [List.filter_cons, hx_eq]
            by_cases hb : (m.keys.getD x none).isSome = true
            · simp only [hb, ite_true, List.length_cons]; rw [ih hnd' hxs_mem]
            · simp only [hb]; exact ih hnd' hxs_mem
      rw [hcnt_add _ List.nodup_range (List.mem_range.mpr hslt), hceq]
    refine ⟨⟨q, by rw [Array.size_set!, hq], by rw [Array.size_set!]; exact h8⟩,
      by rw [Array.size_set!]; exact hmask,
      by rw [Array.size_set!]; exact hvals,
      by rw [Array.size_set!]; have hre : m.count + 1 < m.keys.size := by
           by_cases hgt : (s.map.count + 1) * 2 > s.map.keys.size
           · have hr := hrehash s.map h.pow2 h.mask_eq h.vals_sz h.cnt_lt h.cnt_eq h.mem_imp
             have hm_eq : m = s.map.rehash (s.map.keys.size * 2) := ite_eq_left hgt
             rw [hm_eq, hr.1]; have := hr.2.2.2.2.1; have := h.cnt_lt; omega
           · have : (s.map.count + 1) * 2 ≤ s.map.keys.size := Nat.le_of_not_lt hgt
             have hm_eq : m = s.map := ite_eq_right hgt
             rw [hm_eq]; omega
         exact hre,
      hcnt', fun i hi k' hk' => ?_⟩
    rw [Array.size_set!] at hi
    by_cases h : i = sl
    · subst h
      rw [Array.getD_eq_getD_getElem?, getElem?_set!_self m.keys hslt] at hk'
      simp only [Option.getD_some, Option.some.injEq] at hk'
      exact Or.inl hk'.symm
    · rw [Array.getD_eq_getD_getElem?, getElem?_set!_ne m.keys (Ne.symm h)] at hk'
      rw [← Array.getD_eq_getD_getElem?] at hk'
      exact Or.inr (hmem i hi k' hk')

/-- `compositions n k` contains every `Array Nat` of length `k` summing to `n`. -/
private theorem compositions_mem : ∀ (k n : Nat) (v : Array Nat),
    v.size = k → v.toList.sum = n → v ∈ (compositions n k).toList
  | 0, n, v, hsz, hsum => by
    have hv : v = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst hv; simp at hsum; subst hsum; simp [compositions]
  | 1, n, v, hsz, hsum => by
    cases h : v.toList with
    | nil => have := congrArg List.length h; simp [hsz] at this
    | cons x xs =>
      have hxs : xs = [] := by
        have hl : (x :: xs).length = 1 := by rw [← h, Array.length_toList, hsz]
        exact List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
      subst hxs; rw [h] at hsum; simp at hsum; subst hsum
      have hv : v = #[x] := by rw [← Array.toList_inj, h]
      subst hv; simp [compositions]
  | k + 2, n, v, hsz, hsum => by
    cases h : v.toList with
    | nil => have := congrArg List.length h; simp [hsz] at this
    | cons x xs =>
      have hlen : xs.length = k + 1 := by
        have := congrArg List.length h; simp [hsz] at this; omega
      have hsum' : x + xs.sum = n := by rw [h] at hsum; simpa using hsum
      have hx_le : x < n + 1 := by omega
      have hs_mem : xs.toArray ∈ (compositions (n - x) (k + 1)).toList :=
        compositions_mem (k + 1) (n - x) xs.toArray (by simpa using hlen) (by simp; omega)
      have hv_eq : #[x] ++ xs.toArray = v := by
        rw [← Array.toList_inj, h]; simp
      rw [← hv_eq]
      unfold compositions
      have hfold : ∀ (l : List Nat) (init : Array (Array Nat)),
          (∀ y ∈ init.toList, y ∈ (l.foldl (init := init) fun acc z =>
            (compositions (n - z) (k + 1)).foldl (init := acc) fun a s => a.push (#[z] ++ s)).toList) ∧
          (∀ z ∈ l, ∀ s ∈ (compositions (n - z) (k + 1)).toList,
            #[z] ++ s ∈ (l.foldl (init := init) fun acc z' =>
              (compositions (n - z') (k + 1)).foldl (init := acc) fun a s' => a.push (#[z'] ++ s')).toList) := by
        have hpush : ∀ (ls : List (Array Nat)) (z : Nat) (init : Array (Array Nat)),
            (∀ y ∈ init.toList, y ∈ (ls.foldl (init := init) fun a s => a.push (#[z] ++ s)).toList) ∧
            (∀ s ∈ ls, #[z] ++ s ∈ (ls.foldl (init := init) fun a s => a.push (#[z] ++ s)).toList) := by
          intro ls z; induction ls with
          | nil => intro init; exact ⟨fun _ h => h, fun _ h => by cases h⟩
          | cons s rs ih =>
            intro init; simp only [List.foldl_cons]
            constructor
            · intro y hy; exact (ih _).1 y (by simp [hy])
            · intro s' hs'; rcases List.mem_cons.mp hs' with rfl | hrs
              · exact (ih _).1 _ (by simp)
              · exact (ih _).2 s' hrs
        intro l; induction l with
        | nil => intro init; exact ⟨fun _ h => h, fun _ h => by cases h⟩
        | cons z zs ih =>
          intro init; simp only [List.foldl_cons]
          have hinner := hpush (compositions (n - z) (k + 1)).toList z init
          rw [← Array.foldl_toList] at *
          constructor
          · intro y hy; exact (ih _).1 y (hinner.1 y hy)
          · intro z' hz' s' hs'; rcases List.mem_cons.mp hz' with rfl | hzs
            · exact (ih _).1 _ (hinner.2 s' hs')
            · exact (ih _).2 z' hzs s' hs'
      change #[x] ++ xs.toArray ∈ ((List.range (n + 1)).foldl (init := #[]) fun acc z =>
        (compositions (n - z) (k + 1)).foldl (init := acc) fun a s => a.push (#[z] ++ s)).toList
      exact (hfold (List.range (n + 1)) #[]).2 x (List.mem_range.mpr hx_le) xs.toArray hs_mem

/-- Soundness of `hasExcl` against `decodeExclCoreTuples`. -/
private theorem hasExcl_false_of_not_mem {d gIdx : Nat} {hg : gIdx < (opCoreCatalog d).size}
    {excl : Array (Array Nat)} {canon : Array Nat}
    (hnot : ({ graphId := gIdx, degs := canon,
               branches := ((opCoreCatalog d)[gIdx]'hg).bVec,
               dddFaces := ((opCoreCatalog d)[gIdx]'hg).ddd.size } : IntCoreTuple) ∉
      decodeExclCoreTuples d excl) :
    (excl.any fun e => e.size == 1 + d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = false := by
  by_contra h
  have ht := Bool.eq_true_of_not_eq_false h
  rw [Array.any_eq_true] at ht
  obtain ⟨i, hi, hp⟩ := ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  apply hnot
  unfold decodeExclCoreTuples
  refine List.mem_filterMap.mpr ⟨excl[i], Array.getElem_mem_toList hi, ?_⟩
  simp only [hp.1.1, beq_self_eq_true, ↓reduceIte, hp.1.2, dite_eq_left hg]
  have hext : excl[i].extract 1 (1 + d) = canon := by
    have h1 : excl[i].extract 1 excl[i].size = canon := hp.2
    rwa [hp.1.1] at h1
  rw [hext]

/-- `canonAutVec` always returns `v ∘ p` for some permutation `p ∈ auts` (provided `v` is in `auts` or `auts ≠ #[]`). -/
private theorem canonAutVec_spec {auts : Array (Array Nat)} {v : Array Nat}
    (hid : v ∈ auts.map (fun p => Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0) ∨
      ∃ p ∈ auts.toList, (Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0) = v) :
    ∃ p ∈ auts.toList,
      canonAutVec auts v = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0 := by
  have hinv : ∀ (l : List (Array Nat)) (best : Array Nat),
      (∃ q ∈ auts.toList, best = Array.ofFn fun i : Fin v.size => v.getD (q.getD i.val 0) 0) →
      (∀ p ∈ l, p ∈ auts.toList) →
      ∃ q ∈ auts.toList,
        (l.foldl (init := best) fun b p =>
          let pv := Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0
          if DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr pv b == .lt then pv else b) =
        Array.ofFn fun i : Fin v.size => v.getD (q.getD i.val 0) 0 := by
    intro l; induction l with
    | nil => intro best hb _; exact hb
    | cons p ps ih =>
      intro best hb hl; simp only [List.foldl_cons]
      have hp : p ∈ auts.toList := hl p (List.mem_cons_self ..)
      have hps : ∀ p' ∈ ps, p' ∈ auts.toList := fun p' h => hl p' (List.mem_cons_of_mem _ h)
      split_ifs
      · exact ih _ ⟨p, hp, rfl⟩ hps
      · exact ih _ hb hps
  unfold canonAutVec; rw [← Array.foldl_toList]
  refine hinv auts.toList v ?_ (fun _ h => h)
  rcases hid with hm | ⟨p, hp, hpe⟩
  · rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hm
    obtain ⟨p, hp, hpe⟩ := hm; exact ⟨p, hp, hpe.symm⟩
  · exact ⟨p, hp, hpe.symm⟩

/-- Finite catalog property (kernel `decide`): every `p ∈ g.auts` of every graph `g` in
`opCoreCatalog d` (`d ∈ {2, 3, 4}`) is a permutation of `Fin d` preserving `bVec`, `jVec`, `adj`,
and `ddd` (as unordered triples), and `id ∈ g.auts`. -/
private def sort3Triple (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if b < a then (b, a) else (a, b)
  let (y, z) := if c < y then (c, y) else (y, c)
  let (x, y) := if y < x then (y, x) else (x, y)
  (x, y, z)

private theorem sort3Triple_spec (a b c : Nat) :
    let t := sort3Triple a b c
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ ([t.1, t.2.1, t.2.2] : List Nat).Perm [a, b, c] := by
  have h2 (u v : Nat) :
      let p := if v < u then (v, u) else (u, v)
      p.1 ≤ p.2 ∧ ([p.1, p.2] : List Nat).Perm [u, v] := by
    by_cases h : v < u
    · simp only [h, ↓reduceIte]; exact ⟨by omega, List.Perm.swap u v []⟩
    · simp only [h, ↓reduceIte]; exact ⟨by omega, List.Perm.refl _⟩
  unfold sort3Triple
  set p1 := if b < a then (b, a) else (a, b)
  obtain ⟨hp1_le, hp1_p⟩ := h2 a b
  set p2 := if c < p1.2 then (c, p1.2) else (p1.2, c)
  obtain ⟨hp2_le, hp2_p⟩ := h2 p1.2 c
  set p3 := if p2.1 < p1.1 then (p2.1, p1.1) else (p1.1, p2.1)
  obtain ⟨hp3_le, hp3_p⟩ := h2 p1.1 p2.1
  refine ⟨hp3_le, ?_, ?_⟩
  · change p3.2 ≤ p2.2
    by_cases h : p2.1 < p1.1
    · have hp32 : p3.2 = p1.1 := by simp [p3, h]
      rw [hp32]; by_cases h' : c < p1.2
      · have hp22 : p2.2 = p1.2 := by simp [p2, h']
        rw [hp22]; exact hp1_le
      · have hp22 : p2.2 = c := by simp [p2, h']
        rw [hp22]; exact hp1_le.trans (Nat.le_of_not_lt h')
    · have hp32 : p3.2 = p2.1 := by simp [p3, h]
      rw [hp32]; exact hp2_le
  · change ([p3.1, p3.2, p2.2] : List Nat).Perm [a, b, c]
    exact (hp3_p.append (List.Perm.refl [p2.2])).trans
      ((List.Perm.cons p1.1 hp2_p).trans (hp1_p.append (List.Perm.refl [c])))

private theorem sort3Triple_perm (a b c : Nat) :
    let t := sort3Triple a b c
    ([t.1, t.2.1, t.2.2] : List Nat).Perm [a, b, c] :=
  (sort3Triple_spec a b c).2.2

private def checkOpCoreAuts (d : Nat) : Bool :=
  let cat := opCoreCatalog d
  allIdx cat.size fun gIdx =>
    let g := cat.getD gIdx default
    g.d == d && g.bVec.size == d && g.jVec.size == d && g.adj.size == d &&
    (g.auts.any fun p => p == (List.range d).toArray) &&
    allIdx g.auts.size fun ai =>
      let p := g.auts.getD ai default
      p.size == d &&
      (allIdx d fun i =>
        let pi := p.getD i 0
        decide (pi < d) &&
        g.bVec.getD pi 0 == g.bVec.getD i 0 &&
        g.jVec.getD pi 0 == g.jVec.getD i 0 &&
        allIdx d fun j =>
          let pj := p.getD j 0
          (g.adj.getD pi #[]).contains pj == (g.adj.getD i #[]).contains j) &&
      (allIdx d fun k => p.any (· == k)) &&
      (allIdx g.ddd.size fun ti =>
        let (u, v, w) := g.ddd.getD ti (0, 0, 0)
        decide (u < d && v < d && w < d) &&
        let sA := sort3Triple (p.getD u 0) (p.getD v 0) (p.getD w 0)
        g.ddd.any fun (a, b, c) => sort3Triple a b c == sA) &&
      (allIdx g.ddd.size fun ti =>
        let (a, b, c) := g.ddd.getD ti (0, 0, 0)
        let sA := sort3Triple a b c
        g.ddd.any fun (u, v, w) =>
          sort3Triple (p.getD u 0) (p.getD v 0) (p.getD w 0) == sA)

private theorem opCoreAuts_2_ok : checkOpCoreAuts 2 = true := by decide +kernel
private theorem opCoreAuts_3_ok : checkOpCoreAuts 3 = true := by decide +kernel
private theorem opCoreAuts_4_ok : checkOpCoreAuts 4 = true := by decide +kernel

private theorem opCoreAuts_ok_of_d {d : Nat} (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    checkOpCoreAuts d = true := by
  rcases hd with rfl | rfl | rfl
  exacts [opCoreAuts_2_ok, opCoreAuts_3_ok, opCoreAuts_4_ok]

private theorem cmpVKey_mkV1_tD_lt_iff (a b : Nat) :
    (cmpVKey (mkV1 tD a) (mkV1 tD b) == .lt) = decide (a < b) := by
  unfold cmpVKey mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have : a = b := by omega
      subst this; simp

private theorem canonFKey_tDDD_mkV1_eq_of_perm {a0 a1 a2 b0 b1 b2 : Nat}
    (hperm : ([a0, a1, a2] : List Nat).Perm [b0, b1, b2]) :
    canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDDD ⟨mkV1 tD a0, none, 0⟩ ⟨mkV1 tD a1, none, 0⟩ ⟨mkV1 tD a2, none, 0⟩ =
      canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDDD ⟨mkV1 tD b0, none, 0⟩ ⟨mkV1 tD b1, none, 0⟩ ⟨mkV1 tD b2, none, 0⟩ := by
  have huniq : ∀ (p q r p' q' r' : Nat), p ≤ q → q ≤ r → p' ≤ q' → q' ≤ r' →
      ([p, q, r] : List Nat).Perm [p', q', r'] → p = p' ∧ q = q' ∧ r = r' := by
    intro p q r p' q' r' h1 h2 h3 h4 hp
    have hsorted1 : List.Pairwise (· ≤ ·) [p, q, r] := by simp [h1, h2, h1.trans h2]
    have hsorted2 : List.Pairwise (· ≤ ·) [p', q', r'] := by simp [h3, h4, h3.trans h4]
    have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hsorted1 hsorted2 hp
    simpa using heq
  have hcm (x y : Nat) :
      (cmpFCorner ⟨mkV1 tD x, none, 0⟩ ⟨mkV1 tD y, none, 0⟩ = .lt) ↔ x < y := by
    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen, cmpVKey, mkV1,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptEKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpInt]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · have : x = y := by omega
        subst this
        simp
  have hcf_sort (x y z : Nat) :
      let t := sort3Triple x y z
      canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDDD ⟨mkV1 tD x, none, 0⟩ ⟨mkV1 tD y, none, 0⟩ ⟨mkV1 tD z, none, 0⟩ =
        ⟨DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDDD, ⟨mkV1 tD t.1, none, 0⟩, ⟨mkV1 tD t.2.1, none, 0⟩, ⟨mkV1 tD t.2.2, none, 0⟩⟩ := by
    unfold canonFKey sort3Triple; simp only [beq_iff_eq]
    by_cases h1 : y < x
    · by_cases h2 : z < x
      · by_cases h3 : z < y <;> simp [hcm, h1, h2, h3]
      · have h3 : ¬ x < y := by omega
        simp [hcm, h1, h2, h3]
    · by_cases h2 : z < y
      · by_cases h3 : z < x <;> simp [hcm, h1, h2, h3]
      · simp [hcm, h1, h2]
  rw [hcf_sort a0 a1 a2, hcf_sort b0 b1 b2]
  obtain ⟨ha1, ha2, hpa⟩ := sort3Triple_spec a0 a1 a2
  obtain ⟨hb1, hb2, hpb⟩ := sort3Triple_spec b0 b1 b2
  obtain ⟨e1, e2, e3⟩ := huniq _ _ _ _ _ _ ha1 ha2 hb1 hb2 (hpa.trans (hperm.trans hpb.symm))
  rw [e1, e2, e3]

private def icInnerStep (p : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.AutoParams) (fv gi : Nat) (gi_g : OPCoreGraph)
    (bv mt : Array Nat) (st : FastSet (Array Nat) × Array ICRow) (delta : Array Nat) :
    FastSet (Array Nat) × Array ICRow :=
  let (seen, acc) := st
  let tv := Array.ofFn fun i : Fin p.d => mt.getD i.val 0 + delta.getD i.val 0
  let mr := Array.ofFn fun i : Fin p.d => tv.getD i.val 0 + bv.getD i.val 0
  let oM := p.degDMax == 0 || mr.all (· ≤ p.degDMax)
  let d4c := mr.foldl (fun c m => if m == 4 then c + 1 else c) 0
  let oD := p.maxD4 < 0 || (d4c : Int) ≤ p.maxD4
  let oA := p.twoD4AdjGe8 == 0 || d4c < 2 ||
    allIdx p.d fun i =>
      if mr.getD i 0 ≥ 8 then (gi_g.adj.getD i #[]).any fun j => mr.getD j 0 == 4
      else true
  if !(oM && oD && oA) then (seen, acc)
  else
    let cn := canonAutVec gi_g.auts tv
    if seen.map.contains cn then (seen, acc)
    else
      let seen' := seen.add cn
      if p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gi && e.extract 1 e.size == cn then (seen', acc)
      else
        let mv := Array.ofFn fun i : Fin p.d => cn.getD i.val 0 + bv.getD i.val 0
        let ts := mv.map fun m => mkV1 tD (min m p.degCap)
        let dfs := gi_g.ddd.map fun (u, v, w) =>
          canonFKey tDDD ⟨ts.getD u default, none, 0⟩
            ⟨ts.getD v default, none, 0⟩ ⟨ts.getD w default, none, 0⟩
        (seen', acc.push ⟨fv, gi, cn, gi_g.bVec, mv, ts, dfs⟩)

private theorem icInnerStep_mono (p : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.AutoParams) (fv gi : Nat) (gi_g : OPCoreGraph)
    (bv mt : Array Nat) (l : List (Array Nat)) (st : FastSet (Array Nat) × Array ICRow)
    (x : ICRow) (hx : x ∈ st.2.toList) :
    x ∈ (l.foldl (icInnerStep p fv gi gi_g bv mt) st).2.toList := by
  induction l generalizing st with
  | nil => exact hx
  | cons dl rs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    unfold icInnerStep; dsimp only
    split_ifs
    · exact hx
    · exact hx
    · exact hx
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inl hx

private theorem foldl_cnt4_int_eq_nat (mr : Array Nat) :
    mr.foldl (fun (c : Int) m => if m == 4 then c + 1 else c) 0 =
    ((mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 : Nat) : Int) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hgen : ∀ (l : List Nat) (a : Nat),
      l.foldl (fun (c : Int) m => if m == 4 then c + 1 else c) (a : Int) =
      ((l.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) a : Nat) : Int) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      by_cases hx : (x == 4) = true
      · simp only [hx, ↓reduceIte]
        rw [show (a : Int) + 1 = ((a + 1 : Nat) : Int) by omega]
        exact ih (a + 1)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact ih a
  exact hgen mr.toList 0

private theorem icInnerStep_eq_if_ok (p : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.AutoParams) (fv gi : Nat)
    (gi_g : OPCoreGraph) (bv mt : Array Nat) (sn : FastSet (Array Nat)) (ac : Array ICRow)
    (dl tv mr cn : Array Nat)
    (htv : tv = Array.ofFn fun i : Fin p.d => mt.getD i.val 0 + dl.getD i.val 0)
    (hmr : mr = Array.ofFn fun i : Fin p.d => tv.getD i.val 0 + bv.getD i.val 0)
    (hM : (p.degDMax == 0 || mr.all (· ≤ p.degDMax)) = true)
    (hD : (p.maxD4 < 0 || ((mr.foldl (fun c m => if m == 4 then c + 1 else c) 0 : Nat) : Int) ≤ p.maxD4) = true)
    (hA : (let d4c := mr.foldl (fun c m => if m == 4 then c + 1 else c) 0
           p.twoD4AdjGe8 == 0 || d4c < 2 ||
             allIdx p.d fun i => if mr.getD i 0 ≥ 8 then (gi_g.adj.getD i #[]).any fun j => mr.getD j 0 == 4 else true) = true)
    (hcn : cn = canonAutVec gi_g.auts tv)
    (hExcl : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gi && e.extract 1 e.size == cn) = false) :
    icInnerStep p fv gi gi_g bv mt (sn, ac) dl =
      if sn.map.contains cn then (sn, ac)
      else
        let mv := Array.ofFn fun i : Fin p.d => cn.getD i.val 0 + bv.getD i.val 0
        let ts := mv.map fun m => mkV1 tD (min m p.degCap)
        let dfs := gi_g.ddd.map fun (u, v, w) =>
          canonFKey tDDD ⟨ts.getD u default, none, 0⟩
            ⟨ts.getD v default, none, 0⟩ ⟨ts.getD w default, none, 0⟩
        (sn.add cn, ac.push ⟨fv, gi, cn, gi_g.bVec, mv, ts, dfs⟩) := by
  unfold icInnerStep; dsimp only
  rw [← htv, ← hmr, foldl_cnt4_int_eq_nat mr]
  dsimp only at hA
  have hlt_iff : (((mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 : Nat) : Int) < 2) ↔
      mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 < 2 := by omega
  have hA' : (p.twoD4AdjGe8 == 0 ||
      decide (((mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 : Nat) : Int) < 2) ||
      allIdx p.d fun i => if mr.getD i 0 ≥ 8 then (gi_g.adj.getD i #[]).any fun j => mr.getD j 0 == 4 else true) = true := by
    rw [show decide (((mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 : Nat) : Int) < 2) =
      decide (mr.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0 < 2) by
        exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hlt_iff)]
    exact hA
  rw [hM, hD, hA']
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hcn, hExcl]

private theorem perm3_cases (x1 x2 x3 y1 y2 y3 : Nat)
    (hp : ([x1, x2, x3] : List Nat).Perm [y1, y2, y3]) :
    (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) ∨ (x1 = y1 ∧ x2 = y3 ∧ x3 = y2) ∨
    (x1 = y2 ∧ x2 = y1 ∧ x3 = y3) ∨ (x1 = y2 ∧ x2 = y3 ∧ x3 = y1) ∨
    (x1 = y3 ∧ x2 = y1 ∧ x3 = y2) ∨ (x1 = y3 ∧ x2 = y2 ∧ x3 = y1) := by
  have hs1 := sort3Triple_spec x1 x2 x3
  have hs2 := sort3Triple_spec y1 y2 y3
  have hpe := List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (show List.Pairwise (· ≤ ·) [(sort3Triple x1 x2 x3).1, (sort3Triple x1 x2 x3).2.1, (sort3Triple x1 x2 x3).2.2]
      by simp [hs1.1, hs1.2.1, hs1.1.trans hs1.2.1])
    (show List.Pairwise (· ≤ ·) [(sort3Triple y1 y2 y3).1, (sort3Triple y1 y2 y3).2.1, (sort3Triple y1 y2 y3).2.2]
      by simp [hs2.1, hs2.2.1, hs2.1.trans hs2.2.1])
    (hs1.2.2.trans (hp.trans hs2.2.2.symm))
  have hperm3 (a b c : Nat) (t1 t2 t3 : Nat) (ht : sort3Triple a b c = (t1, t2, t3)) :
      (a = t1 ∧ b = t2 ∧ c = t3) ∨ (a = t1 ∧ b = t3 ∧ c = t2) ∨
      (a = t2 ∧ b = t1 ∧ c = t3) ∨ (a = t2 ∧ b = t3 ∧ c = t1) ∨
      (a = t3 ∧ b = t1 ∧ c = t2) ∨ (a = t3 ∧ b = t2 ∧ c = t1) := by
    unfold sort3Triple at ht
    by_cases h1 : b < a
    · by_cases h2 : c < a
      · by_cases h3 : c < b
        · simp [h1, h2, h3] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
        · simp [h1, h2, h3] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
      · have h3 : ¬ a < b := by omega
        simp [h1, h2, h3] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
    · by_cases h2 : c < b
      · by_cases h3 : c < a
        · simp [h1, h2, h3] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
        · simp [h1, h2, h3] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
      · simp [h1, h2] at ht; rcases ht with ⟨rfl, rfl, rfl⟩; simp
  simp only [List.cons.injEq, and_true] at hpe
  rcases hpe with ⟨he1, he2, he3⟩
  have htx : sort3Triple x1 x2 x3 = ((sort3Triple x1 x2 x3).1, (sort3Triple x1 x2 x3).2.1, (sort3Triple x1 x2 x3).2.2) := rfl
  have hty : sort3Triple y1 y2 y3 = ((sort3Triple x1 x2 x3).1, (sort3Triple x1 x2 x3).2.1, (sort3Triple x1 x2 x3).2.2) := by
    rw [he1, he2, he3]
  have hx := hperm3 x1 x2 x3 _ _ _ htx
  have hy := hperm3 y1 y2 y3 _ _ _ hty
  generalize (sort3Triple x1 x2 x3).1 = t1 at hx hy
  generalize (sort3Triple x1 x2 x3).2.1 = t2 at hx hy
  generalize (sort3Triple x1 x2 x3).2.2 = t3 at hx hy
  rcases hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases hy with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rw [a1, a2, a3, b1, b2, b3] <;>
    first | exact Or.inl ⟨rfl, rfl, rfl⟩
          | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

private theorem ddd_perm_of_shape {d : Nat} {D : RadialStrictVoronoiCover 30 radius}
    (ddd : Array (Nat × Nat × Nat)) (taus : Array VKey) (e : Fin d ≃ DeepSites D)
    (fKey : D.Face → FKey)
    (hsz : (dddFaces D).card = ddd.size)
    (hshape : (ddd = #[(0, 1, 2)] ∧ 3 ≤ d) ∨ (ddd = #[(0, 1, 2), (0, 2, 3)] ∧ d = 4))
    (hface : ∀ (a b c : Fin d), (a.val, b.val, c.val) ∈ ddd.toList →
      ∃ f ∈ dddFaces D, f.val = {(e a).val, (e b).val, (e c).val})
    (hfKey : ∀ (f : D.Face) (u v w : Fin d),
      f.val = {(e u).val, (e v).val, (e w).val} →
      fKey f = canonFKey tDDD ⟨taus.getD u.val default, none, 0⟩
        ⟨taus.getD v.val default, none, 0⟩ ⟨taus.getD w.val default, none, 0⟩) :
    (ddd.map fun (u, v, w) =>
      canonFKey tDDD ⟨taus.getD u default, none, 0⟩
        ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩).toList.Perm
      ((dddFaces D).toList.map fKey) := by
  rcases hshape with ⟨hd, hd_ge3⟩ | ⟨hd, hd4⟩
  · have hf1 : (dddFaces D).card = 1 := by rw [hsz, hd]; rfl
    obtain ⟨f0, hf0_eq⟩ := Finset.card_eq_one.mp hf1
    have hmem0 : ((⟨0, by omega⟩ : Fin d).val, (⟨1, by omega⟩ : Fin d).val, (⟨2, by omega⟩ : Fin d).val) ∈ ddd.toList := by
      rw [hd]; exact List.mem_cons_self ..
    obtain ⟨f, hf, hfv⟩ := hface ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hmem0
    have hff : f = f0 := by rw [hf0_eq, Finset.mem_singleton] at hf; exact hf
    subst hff
    rw [Array.toList_map, hd, hf0_eq, Finset.toList_singleton, List.map_singleton]
    change [canonFKey tDDD ⟨taus.getD 0 default, none, 0⟩ ⟨taus.getD 1 default, none, 0⟩
      ⟨taus.getD 2 default, none, 0⟩].Perm [fKey f]
    rw [hfKey f ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hfv]
  · have hf2 : (dddFaces D).card = 2 := by rw [hsz, hd]; rfl
    have hmem1 : ((⟨0, by omega⟩ : Fin d).val, (⟨1, by omega⟩ : Fin d).val, (⟨2, by omega⟩ : Fin d).val) ∈ ddd.toList := by
      rw [hd]; exact List.mem_cons_self ..
    have hmem2 : ((⟨0, by omega⟩ : Fin d).val, (⟨2, by omega⟩ : Fin d).val, (⟨3, by omega⟩ : Fin d).val) ∈ ddd.toList := by
      rw [hd]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    obtain ⟨f1, hf1, hf1_eq⟩ := hface ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hmem1
    obtain ⟨f2, hf2m, hf2_eq⟩ := hface ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ hmem2
    have hf12 : f1 ≠ f2 := fun h => by
      have hm : (e ⟨1, by omega⟩).val ∈ f2.val := by rw [← h, hf1_eq]; simp
      rw [hf2_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with r | r | r <;>
        (have := congrArg Fin.val (e.injective (Subtype.ext r)); simp at this)
    have hset : dddFaces D = {f1, f2} :=
      (Finset.eq_of_subset_of_card_le
        (fun f hf => by simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hf12, hf2])).symm
    have hpermF : (dddFaces D).toList.Perm [f1, f2] := by
      rw [hset]
      exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [hf12])).mpr fun f => by simp
    have hlhs : (ddd.map fun (u, v, w) =>
        canonFKey tDDD ⟨taus.getD u default, none, 0⟩
          ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩).toList =
        [fKey f1, fKey f2] := by
      rw [Array.toList_map, hd]
      change [canonFKey tDDD ⟨taus.getD 0 default, none, 0⟩ ⟨taus.getD 1 default, none, 0⟩
                ⟨taus.getD 2 default, none, 0⟩,
              canonFKey tDDD ⟨taus.getD 0 default, none, 0⟩ ⟨taus.getD 2 default, none, 0⟩
                ⟨taus.getD 3 default, none, 0⟩] = [fKey f1, fKey f2]
      rw [hfKey f1 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hf1_eq,
          hfKey f2 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ hf2_eq]
    rw [hlhs]; exact (hpermF.map fKey).symm

private theorem ic_comp_size_le (k n : Nat) : (compositions n k).size ≤ (n + 1) ^ k := by
  induction k generalizing n with
  | zero => unfold compositions; split_ifs <;> simp
  | succ k ih =>
    cases k with
    | zero => simp [compositions]
    | succ k' =>
      rw [compositions.eq_def]; simp only
      have hf : ∀ (l : List Nat) (init : Array (Array Nat)),
          (l.foldl (init := init) fun acc x =>
            (compositions (n - x) (k' + 1)).foldl (init := acc) fun a s => a.push (#[x] ++ s)).size ≤
          init.size + l.length * (n + 1) ^ (k' + 1) := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ihx =>
          intro init; simp only [List.foldl_cons, List.length_cons]
          have hp : ∀ (ls : List (Array Nat)) (acc : Array (Array Nat)),
              (ls.foldl (init := acc) fun a s => a.push (#[x] ++ s)).size = acc.size + ls.length := by
            intro ls; induction ls with
            | nil => intro a; simp
            | cons _ rs ihr => intro a; simp only [List.foldl_cons, ihr, Array.size_push, List.length_cons]; omega
          have h1 := ihx ((compositions (n - x) (k' + 1)).foldl (init := init) fun a s => a.push (#[x] ++ s))
          have hsz_in : ((compositions (n - x) (k' + 1)).foldl (init := init) fun a s => a.push (#[x] ++ s)).size =
              init.size + (compositions (n - x) (k' + 1)).size := by
            rw [← Array.foldl_toList, hp, Array.length_toList]
          have h2 : (compositions (n - x) (k' + 1)).size ≤ (n + 1) ^ (k' + 1) :=
            (ih (n - x)).trans (Nat.pow_le_pow_left (by omega) _)
          calc (List.foldl (fun acc x => (compositions (n - x) (k' + 1)).foldl (init := acc) fun a s => a.push (#[x] ++ s))
                  ((compositions (n - x) (k' + 1)).foldl (init := init) fun a s => a.push (#[x] ++ s)) xs).size
              ≤ ((compositions (n - x) (k' + 1)).foldl (init := init) fun a s => a.push (#[x] ++ s)).size +
                  xs.length * (n + 1) ^ (k' + 1) := h1
            _ = init.size + (compositions (n - x) (k' + 1)).size + xs.length * (n + 1) ^ (k' + 1) := by
                  rw [hsz_in]
            _ ≤ init.size + (n + 1) ^ (k' + 1) + xs.length * (n + 1) ^ (k' + 1) := by omega
            _ = init.size + (xs.length + 1) * (n + 1) ^ (k' + 1) := by ring
      have h := hf (List.range (n + 1)) #[]
      simpa [Nat.pow_succ, Nat.mul_comm] using h

private theorem ic_outer_mono (p : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.AutoParams) (fv kCore : Nat)
    (l : List Nat) (out : Array ICRow) (x : ICRow) (hx : x ∈ out.toList) :
    x ∈ (l.foldl (init := out) fun o gi =>
      let gi_g := (opCoreCatalog p.d).getD gi default
      if gi_g.ddd.size != fv then o
      else
        let bv := Array.ofFn fun i : Fin p.d => 2 * gi_g.bVec.getD i.val 0 + gi_g.jVec.getD i.val 0
        let mt := Array.ofFn fun i : Fin p.d => p.degDMin - bv.getD i.val 0
        let bm := p.degDMax > 0 && (List.range p.d).any fun i => bv.getD i 0 > p.degDMax
        let ms := mt.foldl (· + ·) 0
        if bm || kCore < ms then o
        else
          let ds := compositions (kCore - ms) p.d
          (ds.foldl (icInnerStep p fv gi gi_g bv mt)
            (FastSet.empty (ds.size + 4) (K := Array Nat), o)).2).toList := by
  induction l generalizing out with
  | nil => exact hx
  | cons gi rs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih _ hx
    · exact ih _ hx
    · exact ih _ (by rw [← Array.foldl_toList]; exact icInnerStep_mono _ _ _ _ _ _ _ _ x hx)

private theorem ic_inner_hit (p : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.AutoParams) (fv gIdx : Nat)
    (g : OPCoreGraph) (baseV minT delta0 tVec0 mRaw0 canon0 : Array Nat) (r0 : ICRow)
    (htv_eq : (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta0.getD i.val 0) = tVec0)
    (hmr_eq : mRaw0 = Array.ofFn fun i : Fin p.d => tVec0.getD i.val 0 + baseV.getD i.val 0)
    (hcn_eq : canon0 = canonAutVec g.auts tVec0)
    (hr0_eq : r0 =
      let mv := Array.ofFn fun i : Fin p.d => canon0.getD i.val 0 + baseV.getD i.val 0
      let ts := mv.map fun m => mkV1 tD (min m p.degCap)
      let dfs := g.ddd.map fun (u, v, w) =>
        canonFKey tDDD ⟨ts.getD u default, none, 0⟩ ⟨ts.getD v default, none, 0⟩ ⟨ts.getD w default, none, 0⟩
      ⟨fv, gIdx, canon0, g.bVec, mv, ts, dfs⟩)
    (hokM : (p.degDMax == 0 || mRaw0.all (· ≤ p.degDMax)) = true)
    (hokD : (p.maxD4 < 0 || ((mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0 : Nat) : Int) ≤ p.maxD4) = true)
    (hokA : (let d4c := mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0
             p.twoD4AdjGe8 == 0 || d4c < 2 ||
               allIdx p.d fun i => if mRaw0.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw0.getD j 0 == 4 else true) = true)
    (hExcl : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon0) = false)
    (l : List (Array Nat)) (seen : FastSet (Array Nat)) (acc : Array ICRow)
    (hinv : r0 ∈ acc.toList ∨ FastSetInv seen (fun cn => cn ≠ canon0))
    (hmem : delta0 ∈ l) :
    r0 ∈ (l.foldl (icInnerStep p fv gIdx g baseV minT) (seen, acc)).2.toList := by
  induction l generalizing seen acc with
  | nil => cases hmem
  | cons dl rs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrs
    · have hstep0 : icInnerStep p fv gIdx g baseV minT (seen, acc) delta0 =
          if seen.map.contains canon0 then (seen, acc) else (seen.add canon0, acc.push r0) := by
        have h := icInnerStep_eq_if_ok p fv gIdx g baseV minT seen acc delta0 tVec0 mRaw0 canon0
          htv_eq.symm hmr_eq hokM hokD hokA hcn_eq hExcl
        simpa only [← hr0_eq] using h
      rw [hstep0]
      by_cases hcont : seen.map.contains canon0 = true
      · simp only [hcont, ↓reduceIte]
        rcases hinv with hr | hfs
        · exact icInnerStep_mono _ _ _ _ _ _ rs (seen, acc) r0 hr
        · exact (FastSetInv_contains_imp hfs hcont rfl).elim
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        exact icInnerStep_mono _ _ _ _ _ _ rs (seen.add canon0, acc.push r0) r0
          (by rw [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
    · rcases hinv with hr | hfs
      · exact icInnerStep_mono _ _ _ _ _ _ (dl :: rs) (seen, acc) r0 hr
      · have hst_cases :
            icInnerStep p fv gIdx g baseV minT (seen, acc) dl = (seen, acc) ∨
            (∃ cn, cn = canonAutVec g.auts (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + dl.getD i.val 0) ∧
              cn ≠ canon0 ∧
              icInnerStep p fv gIdx g baseV minT (seen, acc) dl = (seen.add cn, acc)) ∨
            (∃ cn, cn = canonAutVec g.auts (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + dl.getD i.val 0) ∧
              r0 ∈ (icInnerStep p fv gIdx g baseV minT (seen, acc) dl).2.toList) ∨
            (∃ cn, cn = canonAutVec g.auts (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + dl.getD i.val 0) ∧
              cn ≠ canon0 ∧
              (icInnerStep p fv gIdx g baseV minT (seen, acc) dl).1 = seen.add cn) := by
          unfold icInnerStep; dsimp only
          split_ifs with h1 h2 h3
          · exact Or.inl rfl
          · exact Or.inl rfl
          · set tv := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + dl.getD i.val 0
            set cn := canonAutVec g.auts tv
            by_cases hc0 : cn = canon0
            · exfalso; rw [hc0] at h3; rw [hExcl] at h3; cases h3
            · exact Or.inr (Or.inl ⟨cn, rfl, hc0, rfl⟩)
          · set tv := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + dl.getD i.val 0
            set cn := canonAutVec g.auts tv
            by_cases hc0 : cn = canon0
            · refine Or.inr (Or.inr (Or.inl ⟨cn, rfl, ?_⟩))
              rw [Array.toList_push, List.mem_append, List.mem_singleton]; right
              rw [hr0_eq]; simp only [hc0]
            · exact Or.inr (Or.inr (Or.inr ⟨cn, rfl, hc0, rfl⟩))
        rcases hst_cases with hst | ⟨cn, _, hc0, hst⟩ | ⟨cn, _, hrm⟩ | ⟨cn, _, hc0, hst1⟩
        · rw [hst]; exact ih seen acc (Or.inr hfs) hrs
        · rw [hst]; have hadd := FastSetInv_add hfs cn
          exact ih (seen.add cn) acc (Or.inr ⟨hadd.pow2, hadd.mask_eq, hadd.vals_sz, hadd.cnt_lt,
            hadd.cnt_eq, fun i hi k' hk' => (hadd.mem_imp i hi k' hk').elim
              (fun he => he ▸ hc0) id⟩) hrs
        · exact icInnerStep_mono _ _ _ _ _ _ rs _ r0 hrm
        · have hadd := FastSetInv_add hfs cn
          rw [show icInnerStep p fv gIdx g baseV minT (seen, acc) dl =
            (seen.add cn, (icInnerStep p fv gIdx g baseV minT (seen, acc) dl).2) from
            Prod.ext hst1 rfl]
          exact ih (seen.add cn) _ (Or.inr ⟨hadd.pow2, hadd.mask_eq, hadd.vals_sz, hadd.cnt_lt,
            hadd.cnt_eq, fun i hi k' hk' => (hadd.mem_imp i hi k' hk').elim
              (fun he => he ▸ hc0) id⟩) hrs

set_option maxHeartbeats 400000 in
/-- **Master `enumerateIC` Completeness Theorem**: given ANY `K4OuterplanarCoreMatch D`
with `d = env.c.d = env.p.d ∈ {2, 3, 4}`, matching parameter bounds, and
`coreTupleOfMatch M ∉ decodeExclCoreTuples env.p.d env.p.exclCore`, produces `r ∈ intCoreItems env`
and an automorphism-adjusted bijection `e: Fin env.c.d ≃ DeepSites D` with exact
`r.fv`, `r.toIntCoreTuple`, `r.taus`, `r.tVec`, `r.bVec`, AND `r.dddFs.toList.Perm`. -/
theorem enumerateIC_exists_of_coreMatch
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    (hIc : env.c.useIc = true)
    (hdEq : env.p.d = env.c.d)
    (hd234 : env.c.d = 2 ∨ env.c.d = 3 ∨ env.c.d = 4)
    (hfLoEq : env.c.fLo = env.p.fLo) (hfHiEq : env.c.fHi = env.p.fHi)
    (_hKEq : env.p.K = env.c.K) (haEq : env.c.a = env.p.a)
    (hTauBnd : env.tauAll = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf env.p)
    (hNotPrune : ¬ (env.p.d = 1 ∧ env.p.pruneD1 = true))
    (hDegCap4 : 4 ≤ env.p.degCap)
    (M : K4OuterplanarCoreMatch D) (hdM : deepCount D = env.c.d)
    (hFvLo : env.c.fLo ≤ (dddFaces D).card) (hFvHi : (dddFaces D).card ≤ env.c.fHi)
    (hA0_of_fpos : 0 < (dddFaces D).card → env.c.a = 0)
    (hKCore : if env.p.icLe == 1 then (dssFaces D).card ≤ ((env.c.K : Int) - env.c.kOff).toNat
              else (dssFaces D).card = ((env.c.K : Int) - env.c.kOff).toNat)
    (hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hDegMax : 0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax)
    (hMaxD4 : 0 ≤ env.p.maxD4 →
      (((DeepSites D).filter fun v => siteDegree D v = 4).card : Int) ≤ env.p.maxD4)
    (hAdj8 : env.p.twoD4AdjGe8 > 0 →
      2 ≤ ((DeepSites D).filter fun v => siteDegree D v = 4).card →
      ∀ v ∈ DeepSites D, 8 ≤ siteDegree D v →
        ∃ u ∈ DeepSites D, VoronoiAdjacent D.center v u ∧ siteDegree D u = 4)
    (hNotExcl :
      ({ graphId := M.gIdx
         degs := canonAutVec ((opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx).auts
           (Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val)
         branches := ((opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx).bVec
         dddFaces := ((opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx).ddd.size } : IntCoreTuple) ∉
      decodeExclCoreTuples env.p.d env.p.exclCore)
    (hBrPos : ∀ v ∈ DeepSites D, 0 < deepBranchCount D v) :
    ∃ (r : ICRow) (e : Fin env.c.d ≃ DeepSites D),
      r ∈ intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple = coreTupleOfMatch M ∧
      r.taus.size = env.c.d ∧
      (∀ i : Fin env.c.d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      r.dddFs.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env)) := by
  let d := env.c.d
  let fv := (dddFaces D).card
  let kCore := (dssFaces D).card
  have hAutOk : checkOpCoreAuts d = true := opCoreAuts_ok_of_d hd234
  have hgIdx : M.gIdx < (opCoreCatalog d).size := by simpa [hdM] using M.hgIdx
  let g := (opCoreCatalog d)[M.gIdx]'hgIdx
  have hg_eq_getD : (opCoreCatalog d).getD M.gIdx default = g := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hgIdx, Option.getD_some]
  have hg_info := (allIdx_iff _ _).mp hAutOk M.gIdx hgIdx
  simp only [hg_eq_getD, Bool.and_eq_true, beq_iff_eq] at hg_info
  have hgd : g.d = d := hg_info.1.1.1.1.1
  have hgbSz : g.bVec.size = d := hg_info.1.1.1.1.2
  have hgjSz : g.jVec.size = d := hg_info.1.1.1.2
  have hgAdjSz : g.adj.size = d := hg_info.1.1.2
  have hHasId : g.auts.any (fun p => p == (List.range d).toArray) = true := by
    simpa [Array.any_eq_true, beq_iff_eq] using hg_info.1.2
  have hAutValid := hg_info.2
  -- Cast `M.verts` to `Fin d ≃ DeepSites D`
  have hcatEq : ∀ (d1 d2 : Nat) (h : d1 = d2) (gi : Nat) (h1 : gi < (opCoreCatalog d1).size),
      ((opCoreCatalog d1)[gi]'h1) = ((opCoreCatalog d2)[gi]'(h ▸ h1)) := by
    rintro d1 _ rfl _ _; rfl
  let gM := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hgM_eq : gM = g := hcatEq (deepCount D) d hdM M.gIdx M.hgIdx
  let e0 : Fin d ≃ DeepSites D := (finCongr hdM.symm).trans M.verts
  have he0_adj (i j : Fin d) : VoronoiAdjacent D.center (e0 i).val (e0 j).val ↔
      j.val ∈ g.adj.getD i.val #[] := by
    have := M.adj_iff (finCongr hdM.symm i) (finCongr hdM.symm j)
    simpa [e0, gM, hgM_eq] using this
  have he0_br (i : Fin d) : deepBranchCount D (e0 i).val = g.bVec.getD i.val 0 := by
    have := M.branch_eq (finCongr hdM.symm i)
    simpa [e0, gM, hgM_eq] using this
  have he0_ddd (i : Fin d) : deepDddCount D (e0 i).val = g.jVec.getD i.val 0 := by
    have := M.dddCount_eq (finCongr hdM.symm i)
    simpa [e0, gM, hgM_eq] using this
  have hg_ddd_sz : g.ddd.size = fv := by
    have := M.ddd_card_eq.symm
    simpa [fv, gM, hgM_eq] using this
  -- Build `tVec0`, `baseV`, `minT`, `delta`
  let tVec0 : Array Nat := Array.ofFn fun i : Fin d => deepDssCount D (e0 i).val
  let baseV : Array Nat := Array.ofFn fun i : Fin env.p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
  let minT : Array Nat := Array.ofFn fun i : Fin env.p.d => env.p.degDMin - baseV.getD i.val 0
  have hdeg_split (i : Fin d) : siteDegree D (e0 i).val = deepDssCount D (e0 i).val + baseV.getD i.val 0 := by
    have hsp := (deep_dss_run_n2_n3_on_cover D (e0 i).property).2.2.1
    rw [he0_br i, he0_ddd i] at hsp
    have hilt : i.val < env.p.d := by rw [hdEq]; exact i.isLt
    have hb : baseV.getD i.val 0 = 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0 := by
      simp [baseV, Array.getD_eq_getD_getElem?, hilt]
    rw [hb]; omega
  have hminT_le (i : Fin d) : minT.getD i.val 0 ≤ deepDssCount D (e0 i).val := by
    have hilt : i.val < env.p.d := by rw [hdEq]; exact i.isLt
    have hm : minT.getD i.val 0 = env.p.degDMin - baseV.getD i.val 0 := by
      simp [minT, Array.getD_eq_getD_getElem?, hilt]
    have hlo := hDegMin (e0 i).val (e0 i).property
    rw [hdeg_split i] at hlo; rw [hm]; omega
  have hbadMax : (env.p.degDMax > 0 && (List.range env.p.d).any fun i => baseV.getD i 0 > env.p.degDMax) = false := by
    by_contra h
    have ht := Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at ht
    obtain ⟨hpos, i, hi, hgt⟩ := ht
    have hdeg_hi := hDegMax hpos (e0 ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩).val
      (e0 ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩).property
    have hsp : deepDssCount D (e0 ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩).val +
        baseV.getD i 0 = siteDegree D (e0 ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩).val :=
      (hdeg_split ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩).symm
    omega
  let ep : Fin env.p.d ≃ DeepSites D := (finCongr hdEq).trans e0
  let delta0 : Array Nat := Array.ofFn fun i : Fin env.p.d =>
    deepDssCount D (ep i).val - minT.getD i.val 0
  have hofFn_sum {n : Nat} (f : Fin n → Nat) :
      (Array.ofFn f).toList.sum = ∑ i : Fin n, f i := by
    have h1 : (Array.ofFn f).toList = (List.finRange n).map f := by
      apply List.ext_getElem <;> simp
    rw [h1]
    have hgen : ∀ (l : List (Fin n)), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hnd; obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (show a ∉ as.toFinset by simpa using han), ih hnd']
    rw [hgen _ (List.nodup_finRange n)]
    congr 1; ext i; simp
  have hsum_tVec : (∑ i : Fin env.p.d, deepDssCount D (ep i).val) = kCore := by
    have himg : Finset.univ.image (fun i : Fin env.p.d => (ep i).val) = DeepSites D := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (ep i).property,
        fun hv => ⟨ep.symm ⟨v, hv⟩, congrArg Subtype.val (ep.apply_symm_apply ⟨v, hv⟩)⟩⟩
    have hs := Finset.sum_image (s := Finset.univ) (f := deepDssCount D)
      (g := fun i : Fin env.p.d => (ep i).val) (fun a _ b _ h => ep.injective (Subtype.ext h))
    rw [himg] at hs
    rw [show kCore = (dssFaces D).card from rfl, ← sum_deepDssCount_eq_dssFaces D, hs]
  have hminSum_le : minT.foldl (· + ·) 0 ≤ kCore := by
    rw [← Array.foldl_toList, ← List.sum_eq_foldl, ← hsum_tVec, hofFn_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : i.val < d := by change i.val < env.c.d; rw [← hdEq]; exact i.isLt
    have := hminT_le ⟨i.val, hi0⟩
    have hep_eq : (ep i).val = (e0 ⟨i.val, hi0⟩).val := rfl
    rw [hep_eq]
    simpa [minT, Array.getD_eq_getD_getElem?, i.isLt] using this
  have hdelta_sum : delta0.toList.sum = kCore - minT.foldl (· + ·) 0 := by
    rw [hofFn_sum, ← Array.foldl_toList, ← List.sum_eq_foldl, hofFn_sum, ← hsum_tVec]
    have hadd : (∑ i : Fin env.p.d, (deepDssCount D (ep i).val - minT.getD i.val 0)) +
        (∑ i : Fin env.p.d, (env.p.degDMin - baseV.getD i.val 0)) =
        ∑ i : Fin env.p.d, deepDssCount D (ep i).val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi0 : i.val < d := by change i.val < env.c.d; rw [← hdEq]; exact i.isLt
      have hmt := hminT_le ⟨i.val, hi0⟩
      have hmt_eq : minT.getD i.val 0 = env.p.degDMin - baseV.getD i.val 0 := by
        simp [minT, Array.getD_eq_getD_getElem?, i.isLt]
      have hep_eq : (ep i).val = (e0 ⟨i.val, hi0⟩).val := rfl
      rw [hmt_eq] at hmt ⊢; rw [hep_eq]; exact Nat.sub_add_cancel hmt
    omega
  have hdelta_mem : delta0 ∈ (compositions (kCore - minT.foldl (· + ·) 0) env.p.d).toList :=
    compositions_mem env.p.d _ delta0 (by simp [delta0]) hdelta_sum
  -- Verify `okMax`, `okD4`, `okAdj` on `tVec0`
  let mRaw0 : Array Nat := Array.ofFn fun i : Fin env.p.d =>
    tVec0.getD i.val 0 + baseV.getD i.val 0
  have hmRaw0_eq (i : Fin env.p.d) : mRaw0.getD i.val 0 = siteDegree D (ep i).val := by
    have hilt : i.val < d := by change i.val < env.c.d; rw [← hdEq]; exact i.isLt
    have hep_eq : (ep i).val = (e0 ⟨i.val, hilt⟩).val := rfl
    rw [hep_eq]
    have h1 : mRaw0.getD i.val 0 = tVec0.getD i.val 0 + baseV.getD i.val 0 := by
      simp [mRaw0, Array.getD_eq_getD_getElem?, i.isLt]
    have h2 : tVec0.getD i.val 0 = deepDssCount D (e0 ⟨i.val, hilt⟩).val := by
      simp [tVec0, Array.getD_eq_getD_getElem?, hilt]
    rw [h1, h2]; exact (hdeg_split ⟨i.val, hilt⟩).symm
  have hd4_eq : mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0 =
      ((DeepSites D).filter fun v => siteDegree D v = 4).card := by
    have hfl : mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0 =
        (Finset.univ.filter fun i : Fin env.p.d => siteDegree D (ep i).val = 4).card := by
      rw [← Array.foldl_toList]
      have htl : mRaw0.toList = (List.finRange env.p.d).map fun i => siteDegree D (ep i).val := by
        apply List.ext_getElem
        · simp [mRaw0]
        · intro i h1 h2
          have hilt : i < env.p.d := by simpa [mRaw0] using h1
          have := hmRaw0_eq ⟨i, hilt⟩
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1] at this ⊢
          exact this
      rw [htl]
      have hgen : ∀ (l : List (Fin env.p.d)) (acc : Nat),
          (l.map fun i => siteDegree D (ep i).val).foldl (fun c m => if m == 4 then c + 1 else c) acc =
          acc + (l.filter fun i => decide (siteDegree D (ep i).val = 4)).length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.map_cons, List.foldl_cons, List.filter_cons]
          by_cases hx : siteDegree D (ep x).val = 4
          · simp only [hx, beq_self_eq_true, ↓reduceIte, decide_true, List.length_cons, ih]; omega
          · simp only [hx, beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte, decide_false, ih]
      rw [hgen (List.finRange env.p.d) 0, zero_add]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange env.p.d).filter _)]
      congr 1; ext i; simp
    rw [hfl]
    have himg : (Finset.univ.filter fun i : Fin env.p.d => siteDegree D (ep i).val = 4).image
        (fun i => (ep i).val) = (DeepSites D).filter fun v => siteDegree D v = 4 := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ => ⟨heq ▸ (ep i).property, heq ▸ hi⟩,
        fun ⟨hv, hd4⟩ => ⟨ep.symm ⟨v, hv⟩,
          by simpa [congrArg Subtype.val (ep.apply_symm_apply ⟨v, hv⟩)] using hd4,
          congrArg Subtype.val (ep.apply_symm_apply ⟨v, hv⟩)⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => ep.injective (Subtype.ext h))]
  have hokMax0 : (env.p.degDMax == 0 || mRaw0.all (· ≤ env.p.degDMax)) = true := by
    by_cases h0 : env.p.degDMax = 0
    · simp [h0]
    · simp only [Bool.or_eq_true, Array.all_eq_true]
      right; intro i hi
      have hpos : 0 < env.p.degDMax := by omega
      have hsz : i < env.p.d := by simpa [mRaw0] using hi
      have := hmRaw0_eq ⟨i, hsz⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at this
      exact decide_eq_true (this ▸ hDegMax hpos _ (ep ⟨i, hsz⟩).property)
  have hokD4_0 : (env.p.maxD4 < 0 || ((mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0 : Nat) : Int) ≤ env.p.maxD4) = true := by
    by_cases hneg : env.p.maxD4 < 0
    · simp [hneg]
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      right; rw [hd4_eq]; exact hMaxD4 (by omega)
  have hokAdj0 : (env.p.twoD4AdjGe8 == 0 || mRaw0.foldl (fun c m => if m == 4 then c + 1 else c) 0 < 2 ||
      allIdx env.p.d fun i =>
        if mRaw0.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw0.getD j 0 == 4
        else true) = true := by
    by_cases h0 : env.p.twoD4AdjGe8 = 0
    · simp [h0]
    · by_cases hlt2 : ((DeepSites D).filter fun v => siteDegree D v = 4).card < 2
      · rw [hd4_eq]; simp [hlt2]
      · simp only [Bool.or_eq_true, allIdx_iff]
        right; intro i hi
        by_cases h8 : mRaw0.getD i 0 ≥ 8
        · simp only [h8, ↓reduceIte, Array.any_eq_true, beq_iff_eq]
          have h8' : 8 ≤ siteDegree D (ep ⟨i, hi⟩).val := by rwa [← hmRaw0_eq ⟨i, hi⟩]
          obtain ⟨u, hu, hadj, hd4u⟩ := hAdj8 (by omega) (by omega) _ (ep ⟨i, hi⟩).property h8'
          let j := ep.symm ⟨u, hu⟩
          have hj_eq : (ep j).val = u := congrArg Subtype.val (ep.apply_symm_apply ⟨u, hu⟩)
          have hmem_adj : j.val ∈ g.adj.getD i #[] :=
            (he0_adj ⟨i, by change i < env.c.d; rw [← hdEq]; exact hi⟩
              ⟨j.val, by change j.val < env.c.d; rw [← hdEq]; exact j.isLt⟩).mp (hj_eq.symm ▸ hadj)
          rw [Array.mem_iff_getElem] at hmem_adj
          obtain ⟨idx, hidx, hval⟩ := hmem_adj
          refine ⟨idx, hidx, ?_⟩
          rw [hval, hmRaw0_eq j]
          simpa [hj_eq] using hd4u
        · simp only [h8, ↓reduceIte]
  -- Canonical vector of `tVec0` and its winning automorphism `p ∈ g.auts`
  let canon0 := canonAutVec g.auts tVec0
  have hcanon_eq_M : canon0 = canonAutVec ((opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx).auts
      (Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val) := by
    have hcongr : ∀ (d1 d2 : Nat) (h : d1 = d2) (gi : Nat) (h1 : gi < (opCoreCatalog d1).size)
        (v1 : Fin d1 → Nat) (v2 : Fin d2 → Nat),
        (∀ i : Fin d1, v1 i = v2 (finCongr h i)) →
        canonAutVec ((opCoreCatalog d1)[gi]'h1).auts (Array.ofFn v1) =
        canonAutVec ((opCoreCatalog d2)[gi]'(h ▸ h1)).auts (Array.ofFn v2) := by
      rintro d1 _ rfl gi h1 v1 v2 hv
      have : v1 = v2 := funext hv; subst this; rfl
    exact hcongr d (deepCount D) hdM.symm M.gIdx hgIdx _ _ (fun _ => rfl)
  have hExcl0 : (env.p.exclCore.any fun e =>
      e.size == 1 + env.p.d && e.getD 0 999 == M.gIdx && e.extract 1 e.size == canon0) = false := by
    have hnot' : ({ graphId := M.gIdx, degs := canon0, branches := g.bVec, dddFaces := g.ddd.size } :
        IntCoreTuple) ∉ decodeExclCoreTuples env.p.d env.p.exclCore := by
      have h1 : g.bVec = gM.bVec := congrArg (·.bVec) hgM_eq.symm
      have h2 : g.ddd.size = gM.ddd.size := congrArg (·.ddd.size) hgM_eq.symm
      rwa [hcanon_eq_M, h1, h2]
    have hgIdxP : M.gIdx < (opCoreCatalog env.p.d).size := by rw [hdEq]; exact hgIdx
    have hgP_eq : ((opCoreCatalog env.p.d)[M.gIdx]'hgIdxP) = g := hcatEq env.p.d d hdEq M.gIdx hgIdxP
    exact hasExcl_false_of_not_mem (d := env.p.d) (hg := hgIdxP) (by
      rwa [congrArg (·.bVec) hgP_eq, congrArg (·.ddd.size) hgP_eq])
  -- Build the exact `ICRow` `r0`.
  let mVec0 : Array Nat := Array.ofFn fun i : Fin env.p.d => canon0.getD i.val 0 + baseV.getD i.val 0
  let taus0 : Array VKey := mVec0.map fun mv => mkV1 tD (min mv env.p.degCap)
  let dddFs0 : Array FKey := g.ddd.map fun (u, v, w) =>
    canonFKey tDDD ⟨taus0.getD u default, none, 0⟩
      ⟨taus0.getD v default, none, 0⟩ ⟨taus0.getD w default, none, 0⟩
  let r0 : ICRow := ⟨fv, M.gIdx, canon0, g.bVec, mVec0, taus0, dddFs0⟩
  -- Prove `r0 ∈ (enumerateIC env.p fv kCore).toList` via `FastSetInv` foldl invariant.
  have hr0_mem_enum : r0 ∈ (enumerateIC env.p fv kCore).toList := by
    unfold enumerateIC
    have hcat_p : opCoreCatalog env.p.d = opCoreCatalog d := by rw [hdEq]
    have houter_eq : ∀ (out : Array ICRow) (gi : Nat),
        (let gi_g := (opCoreCatalog env.p.d).getD gi default
         if gi_g.ddd.size != fv then out
         else
           let bv := Array.ofFn fun i : Fin env.p.d => 2 * gi_g.bVec.getD i.val 0 + gi_g.jVec.getD i.val 0
           let mt := Array.ofFn fun i : Fin env.p.d => env.p.degDMin - bv.getD i.val 0
           let bm := env.p.degDMax > 0 && (List.range env.p.d).any fun i => bv.getD i 0 > env.p.degDMax
           let ms := mt.foldl (· + ·) 0
           if bm || kCore < ms then out
           else
             let ds := compositions (kCore - ms) env.p.d
             (ds.foldl (init := (FastSet.empty (ds.size + 4) (K := Array Nat), out)) fun (seen, acc) delta =>
               let tv := Array.ofFn fun i : Fin env.p.d => mt.getD i.val 0 + delta.getD i.val 0
               let mr := Array.ofFn fun i : Fin env.p.d => tv.getD i.val 0 + bv.getD i.val 0
               let oM := env.p.degDMax == 0 || mr.all (· ≤ env.p.degDMax)
               let d4c := mr.foldl (fun c m => if m == 4 then c + 1 else c) 0
               let oD := env.p.maxD4 < 0 || (d4c : Int) ≤ env.p.maxD4
               let oA := env.p.twoD4AdjGe8 == 0 || d4c < 2 ||
                 allIdx env.p.d fun i =>
                   if mr.getD i 0 ≥ 8 then (gi_g.adj.getD i #[]).any fun j => mr.getD j 0 == 4
                   else true
               if !(oM && oD && oA) then (seen, acc)
               else
                 let cn := canonAutVec gi_g.auts tv
                 if seen.map.contains cn then (seen, acc)
                 else
                   let seen' := seen.add cn
                   if env.p.exclCore.any fun e => e.size == 1 + env.p.d && e.getD 0 999 == gi && e.extract 1 e.size == cn then (seen', acc)
                   else
                     let mv := Array.ofFn fun i : Fin env.p.d => cn.getD i.val 0 + bv.getD i.val 0
                     let ts := mv.map fun m => mkV1 tD (min m env.p.degCap)
                     let dfs := gi_g.ddd.map fun (u, v, w) =>
                       canonFKey tDDD ⟨ts.getD u default, none, 0⟩
                         ⟨ts.getD v default, none, 0⟩ ⟨ts.getD w default, none, 0⟩
                     (seen', acc.push ⟨fv, gi, cn, gi_g.bVec, mv, ts, dfs⟩)).2) =
        (let gi_g := (opCoreCatalog env.p.d).getD gi default
         if gi_g.ddd.size != fv then out
         else
           let bv := Array.ofFn fun i : Fin env.p.d => 2 * gi_g.bVec.getD i.val 0 + gi_g.jVec.getD i.val 0
           let mt := Array.ofFn fun i : Fin env.p.d => env.p.degDMin - bv.getD i.val 0
           let bm := env.p.degDMax > 0 && (List.range env.p.d).any fun i => bv.getD i 0 > env.p.degDMax
           let ms := mt.foldl (· + ·) 0
           if bm || kCore < ms then out
           else
             let ds := compositions (kCore - ms) env.p.d
             (ds.foldl (icInnerStep env.p fv gi gi_g bv mt)
               (FastSet.empty (ds.size + 4) (K := Array Nat), out)).2) := fun _ _ => rfl
    simp only [houter_eq]
    have htv_eq : (Array.ofFn fun i : Fin env.p.d => minT.getD i.val 0 + delta0.getD i.val 0) = tVec0 := by
      apply Array.ext_iff.mpr
      refine ⟨by change (Array.ofFn fun i : Fin env.p.d => minT.getD i.val 0 + delta0.getD i.val 0).size =
                  (Array.ofFn fun i : Fin d => deepDssCount D (e0 i).val).size
                 rw [Array.size_ofFn, Array.size_ofFn]; exact hdEq, fun i h1 h2 => ?_⟩
      have hiP : i < env.p.d := by simpa only [Array.size_ofFn] using h1
      have hiC : i < d := by change i < env.c.d; rw [← hdEq]; exact hiP
      have hle : minT.getD i 0 ≤ deepDssCount D (e0 ⟨i, hiC⟩).val := hminT_le ⟨i, hiC⟩
      simp only [tVec0, delta0, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, hiP, ↓reduceDIte, Option.getD_some]
      have hval_eq : (ep ⟨i, hiP⟩).val = (e0 ⟨i, hiC⟩).val := rfl
      rw [hval_eq]
      exact Nat.add_sub_of_le (by simpa only [Array.getD_eq_getD_getElem?] using hle)
    have hsplit_cat : ∀ (l : List Nat) (init : Array ICRow), M.gIdx ∈ l →
        (compositions (kCore - minT.foldl (· + ·) 0) env.p.d).size + 4 ≤ (2 ^ 67 - 8) / 2 →
        r0 ∈ (l.foldl (init := init) fun o gi =>
          let gi_g := (opCoreCatalog env.p.d).getD gi default
          if gi_g.ddd.size != fv then o
          else
            let bv := Array.ofFn fun i : Fin env.p.d => 2 * gi_g.bVec.getD i.val 0 + gi_g.jVec.getD i.val 0
            let mt := Array.ofFn fun i : Fin env.p.d => env.p.degDMin - bv.getD i.val 0
            let bm := env.p.degDMax > 0 && (List.range env.p.d).any fun i => bv.getD i 0 > env.p.degDMax
            let ms := mt.foldl (· + ·) 0
            if bm || kCore < ms then o
            else
              let ds := compositions (kCore - ms) env.p.d
              (ds.foldl (icInnerStep env.p fv gi gi_g bv mt)
                (FastSet.empty (ds.size + 4) (K := Array Nat), o)).2).toList := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons gi rs ih =>
        intro init hmem hsz_bd; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hrs
        · have hg_at : (opCoreCatalog env.p.d).getD M.gIdx default = g := by
            rw [hcat_p]; exact hg_eq_getD
          simp only [hg_at, hg_ddd_sz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hbm : (env.p.degDMax > 0 && (List.range env.p.d).any fun i => baseV.getD i 0 > env.p.degDMax) = false := hbadMax
          have hlt : ¬ kCore < minT.foldl (· + ·) 0 := Nat.not_lt.mpr hminSum_le
          rw [hbm, decide_eq_false hlt]
          simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          have hfst := FastSetInv_empty (K := Array Nat)
            ((compositions (kCore - minT.foldl (· + ·) 0) env.p.d).size + 4) (by omega)
          have hfs' : FastSetInv (FastSet.empty ((compositions (kCore - minT.foldl (· + ·) 0) env.p.d).size + 4))
              (fun cn => cn ≠ canon0) :=
            ⟨hfst.pow2, hfst.mask_eq, hfst.vals_sz, hfst.cnt_lt, hfst.cnt_eq,
             fun i hi k' hk' => (hfst.mem_imp i hi k' hk').elim⟩
          have hin := ic_inner_hit env.p fv M.gIdx g baseV minT delta0 tVec0 mRaw0 canon0 r0
            htv_eq rfl rfl rfl hokMax0 hokD4_0 hokAdj0 hExcl0
            (compositions (kCore - minT.foldl (· + ·) 0) env.p.d).toList _ init
            (Or.inr hfs') hdelta_mem
          exact ic_outer_mono env.p fv kCore rs _ r0 (by rw [← Array.foldl_toList]; exact hin)
        · exact ih _ hrs hsz_bd
    have hcomp_bd : (compositions (kCore - minT.foldl (· + ·) 0) env.p.d).size + 4 ≤ (2 ^ 67 - 8) / 2 := by
      have hk_bd : kCore ≤ 60 := by
        have h1 : (dssFaces D).card ≤ D.faces.card :=
          (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_coe D.faces)
        have hD_le : D.faces.card ≤ 60 := by
          have := DiskCovering.N30.Lower.Geometry.GraphTopology.face_count_euler D
          have hm := D.within_budget
          omega
        change (dssFaces D).card ≤ 60; omega
      have hd_le4 : env.p.d ≤ 4 := by rcases hd234 with h | h | h <;> omega
      have hsub_le : kCore - minT.foldl (· + ·) 0 + 1 ≤ 61 := by omega
      have h1 := (ic_comp_size_le env.p.d (kCore - minT.foldl (· + ·) 0)).trans
        (Nat.pow_le_pow_left hsub_le env.p.d)
      have h2 : 61 ^ env.p.d ≤ 61 ^ 4 := Nat.pow_le_pow_right (by decide) hd_le4
      omega
    exact hsplit_cat (List.range (opCoreCatalog env.p.d).size) #[]
      (List.mem_range.mpr (by simpa [hdEq] using hgIdx)) hcomp_bd
  -- Show `r0 ∈ intCoreItems env`
  have hr0_items : r0 ∈ intCoreItems env := by
    unfold intCoreItems
    simp only [hIc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨fv - env.c.fLo, List.mem_range.mpr (by omega), ?_⟩
    rw [show env.c.fLo + (fv - env.c.fLo) = fv by omega]
    refine ⟨kCore, ?_, hr0_mem_enum⟩
    by_cases hle : (env.p.icLe == 1) = true
    · simp only [hle, ↓reduceIte, List.mem_range] at hKCore ⊢; omega
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hKCore ⊢; exact hKCore
  -- Extract winning automorphism `p ∈ g.auts` and define `e: Fin d ≃ DeepSites D`.
  have hid_mem : ∃ p ∈ g.auts.toList, (Array.ofFn fun i : Fin tVec0.size => tVec0.getD (p.getD i.val 0) 0) = tVec0 := by
    rw [Array.any_eq_true] at hHasId
    obtain ⟨ai, hai, hp⟩ := hHasId
    refine ⟨g.auts[ai], Array.getElem_mem_toList hai, ?_⟩
    have hpe : g.auts[ai] = (List.range d).toArray := eq_of_beq hp
    apply Array.ext_iff.mpr; refine ⟨by simp [tVec0], fun i h1 h2 => ?_⟩
    have hilt : i < d := by simpa [tVec0] using h2
    have hget : (List.range d).toArray.getD i 0 = i := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hilt)]
      simp
    simp only [hpe, Array.getElem_ofFn, hget]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
  obtain ⟨p, hp_mem, hcanon_p⟩ := canonAutVec_spec (auts := g.auts) (v := tVec0) (Or.inr hid_mem)
  rw [List.mem_iff_getElem] at hp_mem
  obtain ⟨ai, hai', hp_eq'⟩ := hp_mem
  have hai : ai < g.auts.size := by simpa using hai'
  have hp_eq : g.auts[ai] = p := by simpa using hp_eq'
  have hp_info := (allIdx_iff _ _).mp hAutValid ai hai
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hai, Option.getD_some, hp_eq] at hp_info
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allIdx_iff] at hp_info
  obtain ⟨⟨⟨⟨hp_sz, hp_v⟩, hp_surj⟩, hp_ddd1⟩, hp_ddd2⟩ := hp_info
  let pf : Fin d → Fin d := fun i => ⟨p.getD i.val 0, by
    have := (hp_v i.val i.isLt).1.1.1; exact this⟩
  have hpf_surj : Function.Surjective pf := fun k => by
    have hk := hp_surj k.val k.isLt
    rw [Array.any_eq_true] at hk
    obtain ⟨i, hi, heq⟩ := hk
    refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
    simp only [pf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact eq_of_beq heq
  let pEquiv : Fin d ≃ Fin d := Equiv.ofBijective pf ⟨Finite.injective_iff_surjective.mpr hpf_surj, hpf_surj⟩
  let e : Fin d ≃ DeepSites D := pEquiv.trans e0
  have hmv_eq (i : Fin d) : mVec0.getD i.val 0 = siteDegree D (e i).val := by
    have hilt : i.val < env.p.d := by rw [hdEq]; exact i.isLt
    simp only [mVec0, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hilt, ↓reduceDIte, Option.getD_some]
    have hcn : canon0.getD i.val 0 = deepDssCount D (e i).val := by
      have : canon0 = Array.ofFn fun j : Fin tVec0.size => tVec0.getD (p.getD j.val 0) 0 := hcanon_p
      simp only [this, tVec0, e, Equiv.trans_apply, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, show i.val < tVec0.size by simp [tVec0],
        ↓reduceDIte, Option.getD_some]
      have hplt : p.getD i.val 0 < d := (hp_v i.val i.isLt).1.1.1
      have hplt' : p[i.val]?.getD 0 < d := by simpa only [Array.getD_eq_getD_getElem?] using hplt
      simp only [hplt', ↓reduceDIte, Option.getD_some]
      exact congrArg (fun x : Fin d => deepDssCount D (e0 x).val) (Fin.ext (by simp [pEquiv, pf, Array.getD_eq_getD_getElem?]))
    have hbv : baseV.getD i.val 0 = 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0 := by
      simp [baseV, Array.getD_eq_getD_getElem?, hilt]
    have hpi := hp_v i.val i.isLt
    have hsp := (deep_dss_run_n2_n3_on_cover D (e i).property).2.2.1
    change siteDegree D (e0 (pEquiv i)).val =
      deepDssCount D (e0 (pEquiv i)).val + 2 * deepBranchCount D (e0 (pEquiv i)).val +
        deepDddCount D (e0 (pEquiv i)).val at hsp
    rw [he0_br (pEquiv i), he0_ddd (pEquiv i)] at hsp
    have hcn' : canon0[i.val]?.getD 0 = deepDssCount D (e0 (pEquiv i)).val := by
      have hc : canon0.getD i.val 0 = deepDssCount D (e0 (pEquiv i)).val := hcn
      simpa only [Array.getD_eq_getD_getElem?] using hc
    have hbv' : baseV[i.val]?.getD 0 = 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0 := by
      simpa only [Array.getD_eq_getD_getElem?] using hbv
    rw [hcn', hbv']
    have hb_eq : g.bVec.getD (p.getD i.val 0) 0 = g.bVec.getD i.val 0 := hpi.1.1.2
    have hj_eq : g.jVec.getD (p.getD i.val 0) 0 = g.jVec.getD i.val 0 := hpi.1.2
    have hpe : (pEquiv i).val = p.getD i.val 0 := rfl
    rw [hpe] at hsp; rw [hb_eq, hj_eq] at hsp
    change deepDssCount D (e0 (pEquiv i)).val + (2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0) =
      siteDegree D (e0 (pEquiv i)).val
    omega
  refine ⟨r0, e, hr0_items, rfl, ?_, by change taus0.size = d; rw [Array.size_map, Array.size_ofFn]; exact hdEq, ?_, ?_⟩
  · dsimp only [ICRow.toIntCoreTuple, r0, coreTupleOfMatch]
    have h1 : g.bVec = gM.bVec := congrArg (·.bVec) hgM_eq.symm
    have h2 : g.ddd.size = gM.ddd.size := congrArg (·.ddd.size) hgM_eq.symm
    have hfv_eq : fv = gM.ddd.size := hg_ddd_sz.symm.trans h2
    rw [hcanon_eq_M, h1, hfv_eq]
  · intro i
    have hpi := hp_v i.val i.isLt
    have hcn : canon0.getD i.val 0 = deepDssCount D (e i).val := by
      have hiT : i.val < tVec0.size := by
        show i.val < (Array.ofFn fun j : Fin d => deepDssCount D (e0 j).val).size
        rw [Array.size_ofFn]; exact i.isLt
      dsimp only [canon0]
      rw [hcanon_p, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp only [hiT, ↓reduceDIte, Option.getD_some]
      have hplt : p.getD i.val 0 < d := hpi.1.1.1
      rw [show tVec0 = Array.ofFn fun j : Fin d => deepDssCount D (e0 j).val from rfl,
          Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp only [hplt, ↓reduceDIte, Option.getD_some]; rfl
    have hbr : g.bVec.getD i.val 0 = deepBranchCount D (e i).val := by
      change g.bVec.getD i.val 0 = deepBranchCount D (e0 (pEquiv i)).val
      rw [he0_br (pEquiv i)]; exact hpi.1.1.2.symm
    have htau : taus0.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val := by
      have hilt : i.val < mVec0.size := by
        show i.val < (Array.ofFn fun j : Fin env.p.d => canon0.getD j.val 0 + baseV.getD j.val 0).size
        rw [Array.size_ofFn, hdEq]; exact i.isLt
      simp only [taus0, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
      have hmv : mVec0[i.val]'hilt = siteDegree D (e i).val := by
        simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt] using hmv_eq i
      rw [hmv]
      unfold onlineDeepVKeyOf
      have hbpos : 0 < deepBranchCount D (e i).val := hBrPos _ (e i).property
      simp only [hbpos, or_true, ↓reduceIte]
      rw [← (deep_dss_run_n2_n3_on_cover D (e i).property).2.2.1]
    exact ⟨htau, hcn, hbr⟩
  · -- Prove `dddFs0.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env))`.
    clear hKCore hDegMin hDegMax hMaxD4 hAdj8 hNotExcl hminT_le hbadMax hminSum_le
      hdelta_mem hdelta_sum hsum_tVec hExcl0 hokMax0 hokD4_0 hokAdj0 hcanon_eq_M
      hcanon_p hid_mem hr0_mem_enum hr0_items hdeg_split
      hofFn_sum hmRaw0_eq hd4_eq hFvLo hFvHi hfLoEq hfHiEq
    by_cases hfv0 : fv = 0
    · have hemp : dddFaces D = ∅ := Finset.card_eq_zero.mp hfv0
      have hd0 : g.ddd.size = 0 := by omega
      simp [r0, dddFs0, Array.eq_empty_of_size_eq_zero (by simpa using hd0), hemp]
    · have ha0 : env.c.a = 0 := hA0_of_fpos (by omega)
      have htau_deg (i : Fin d) : taus0.getD i.val default = mkV1 tD (min (siteDegree D (e i).val) env.p.degCap) := by
        have hilt : i.val < mVec0.size := by
          show i.val < (Array.ofFn fun j : Fin env.p.d => canon0.getD j.val 0 + baseV.getD j.val 0).size
          rw [Array.size_ofFn, hdEq]; exact i.isLt
        have hmv : mVec0[i.val]'hilt = siteDegree D (e i).val := by
          simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt] using hmv_eq i
        simp only [taus0, Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some, hmv]
      have hidx_mono {v0 v1 : Fin D.m} (hv0 : v0 ∈ DeepSites D) (hv1 : v1 ∈ DeepSites D)
          (hle : min (siteDegree D v0) env.p.degCap ≤ min (siteDegree D v1) env.p.degCap) :
          onlineDeepTauOf D env v0 ≤ onlineDeepTauOf D env v1 := by
        have hlo : (if env.p.a == 1 then (if env.p.d == 1 then min env.p.degDMin env.p.degCap else env.p.degDMin) else 4) = 4 := by
          have hpa0 : env.p.a = 0 := haEq.symm.trans ha0; simp [hpa0]
        have hidx_range_mkV1 : ∀ (m k : Nat) (s : Nat), k < m →
            ((List.range m).map fun di => mkV1 tD (s + di)).idxOf (mkV1 tD (s + k)) = k := by
          intro m; induction m with
          | zero => intro _ _ hk; omega
          | succ m ih =>
            intro k s hk
            have hcons : List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
              rw [List.range_succ_eq_map]
            rw [hcons, List.map_cons, List.map_map]
            cases k with
            | zero => simp [List.idxOf_cons_self]
            | succ k' =>
              have hne : mkV1 tD (s + 0) ≠ mkV1 tD (s + (k' + 1)) := by
                intro heq; have := congrArg VKey.a0 heq; simp [mkV1] at this
              rw [List.idxOf_cons_ne _ hne]
              have hfun : (fun di => mkV1 tD (s + di)) ∘ Nat.succ = fun di => mkV1 tD ((s + 1) + di) := by
                funext di; simp only [Function.comp_apply, show s + (di + 1) = (s + 1) + di by omega]
              rw [hfun, show s + (k' + 1) = (s + 1) + k' by omega, ih k' (s + 1) (by omega)]
        have hget_idx (deg : Nat) (h4 : 4 ≤ deg) :
            env.tauAll.toList.idxOf (mkV1 tD (min deg env.p.degCap)) = min deg env.p.degCap - 4 := by
          have hbnd : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd env.p =
              (List.range (env.p.degCap - 4 + 1)).toArray.map fun di => mkV1 tD (4 + di) := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd; rw [hlo]; simp [show ¬ env.p.degCap < 4 by omega]
          have hnp : ¬ (env.p.d == 1 && env.p.pruneD1) = true := by simpa [Bool.and_eq_true, beq_iff_eq] using hNotPrune
          rw [hTauBnd]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf; simp [hnp, hbnd]
          have hk : min deg env.p.degCap - 4 < env.p.degCap - 4 + 1 := by omega
          have hmk : mkV1 tD (min deg env.p.degCap) = mkV1 tD (4 + (min deg env.p.degCap - 4)) := by
            congr 1; omega
          rw [hmk, List.idxOf_append_of_mem (by rw [List.mem_map]; exact ⟨min deg env.p.degCap - 4, List.mem_range.mpr hk, rfl⟩)]
          exact hidx_range_mkV1 _ _ 4 hk
        have hvk (v : Fin D.m) (hv : v ∈ DeepSites D) :
            onlineDeepVKeyOf D env.p env.c.d v = mkV1 tD (min (siteDegree D v) env.p.degCap) := by
          unfold onlineDeepVKeyOf; simp [hBrPos v hv]
          have hdm : siteDegree D v = deepDssCount D v + 2 * deepBranchCount D v + deepDddCount D v :=
            (deep_dss_run_n2_n3_on_cover D hv).2.2.1
          change mkV1 tD (min (deepDssCount D v + 2 * deepBranchCount D v + deepDddCount D v) env.p.degCap) = _
          rw [← hdm]
        unfold onlineDeepTauOf; rw [hvk v0 hv0, hvk v1 hv1]
        have hd0 : 4 ≤ siteDegree D v0 := interior_degree_ge_four D (DeepSites_subset_interior D hv0)
        have hd1 : 4 ≤ siteDegree D v1 := interior_degree_ge_four D (DeepSites_subset_interior D hv1)
        rw [hget_idx (siteDegree D v0) hd0, hget_idx (siteDegree D v1) hd1]
        omega
      have hfKey_of_tri (f : D.Face) (u v w : Fin d)
          (hf : f.val = {(e u).val, (e v).val, (e w).val}) :
          onlineDddFKeyOf D env f =
            canonFKey tDDD ⟨taus0.getD u.val default, none, 0⟩
              ⟨taus0.getD v.val default, none, 0⟩ ⟨taus0.getD w.val default, none, 0⟩ := by
        let du := min (siteDegree D (e u).val) env.p.degCap
        let dv := min (siteDegree D (e v).val) env.p.degCap
        let dw := min (siteDegree D (e w).val) env.p.degCap
        let s3 :=
          if du ≤ dv then
            if dv ≤ dw then (u, v, w) else if du ≤ dw then (u, w, v) else (w, u, v)
          else
            if du ≤ dw then (v, u, w) else if dv ≤ dw then (v, w, u) else (w, v, u)
        have htri_s : f.val = {(e s3.1).val, (e s3.2.1).val, (e s3.2.2).val} ∧
            min (siteDegree D (e s3.1).val) env.p.degCap ≤ min (siteDegree D (e s3.2.1).val) env.p.degCap ∧
            min (siteDegree D (e s3.2.1).val) env.p.degCap ≤ min (siteDegree D (e s3.2.2).val) env.p.degCap ∧
            ([min (siteDegree D (e s3.1).val) env.p.degCap,
              min (siteDegree D (e s3.2.1).val) env.p.degCap,
              min (siteDegree D (e s3.2.2).val) env.p.degCap] : List Nat).Perm [du, dv, dw] := by
          have hset_eq (a b c : Fin d) (hp : ([a, b, c] : List (Fin d)).Perm [u, v, w]) :
              f.val = {(e a).val, (e b).val, (e c).val} := by
            rw [hf]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · have hm := hp.symm.subset (show u ∈ [u, v, w] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
              · have hm := hp.symm.subset (show v ∈ [u, v, w] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
              · have hm := hp.symm.subset (show w ∈ [u, v, w] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
            · rintro (rfl | rfl | rfl)
              · have hm := hp.subset (show a ∈ [a, b, c] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
              · have hm := hp.subset (show b ∈ [a, b, c] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
              · have hm := hp.subset (show c ∈ [a, b, c] by simp); simp at hm
                rcases hm with r | r | r <;> simp [r]
          by_cases h1 : du ≤ dv
          · by_cases h2 : dv ≤ dw
            · have hs : s3 = (u, v, w) := by simp only [s3, h1, h2, ↓reduceIte]
              rw [hs]; exact ⟨hf, h1, h2, List.Perm.refl _⟩
            · by_cases h3 : du ≤ dw
              · have hs : s3 = (u, w, v) := by simp only [s3, h1, h2, h3, ↓reduceIte]
                rw [hs]; exact ⟨hset_eq u w v (List.Perm.cons u (List.Perm.swap v w [])),
                  h3, by dsimp [du, dv, dw] at *; omega, List.Perm.cons du (List.Perm.swap dv dw [])⟩
              · have hs : s3 = (w, u, v) := by simp only [s3, h1, h2, h3, ↓reduceIte]
                rw [hs]; exact ⟨hset_eq w u v ((List.Perm.swap u w [v]).trans (List.Perm.cons u (List.Perm.swap v w []))),
                  by dsimp [du, dv, dw] at *; omega, h1,
                  (List.Perm.swap du dw [dv]).trans (List.Perm.cons du (List.Perm.swap dv dw []))⟩
          · by_cases h2 : du ≤ dw
            · have hs : s3 = (v, u, w) := by simp only [s3, h1, h2, ↓reduceIte]
              rw [hs]; exact ⟨hset_eq v u w (List.Perm.swap u v [w]),
                by dsimp [du, dv, dw] at *; omega, h2, List.Perm.swap du dv [dw]⟩
            · by_cases h3 : dv ≤ dw
              · have hs : s3 = (v, w, u) := by simp only [s3, h1, h2, h3, ↓reduceIte]
                rw [hs]; exact ⟨hset_eq v w u ((List.Perm.cons v (List.Perm.swap u w [])).trans (List.Perm.swap u v [w])),
                  h3, by dsimp [du, dv, dw] at *; omega,
                  (List.Perm.cons dv (List.Perm.swap du dw [])).trans (List.Perm.swap du dv [dw])⟩
              · have hs : s3 = (w, v, u) := by simp only [s3, h1, h2, h3, ↓reduceIte]
                rw [hs]; exact ⟨hset_eq w v u ((List.Perm.swap v w [u]).trans ((List.Perm.cons v (List.Perm.swap u w [])).trans (List.Perm.swap u v [w]))),
                  by dsimp [du, dv, dw] at *; omega, by dsimp [du, dv, dw] at *; omega,
                  (List.Perm.swap dv dw [du]).trans ((List.Perm.cons dv (List.Perm.swap du dw [])).trans (List.Perm.swap du dv [dw]))⟩
        have hle01 := hidx_mono (e s3.1).property (e s3.2.1).property htri_s.2.1
        have hle12 := hidx_mono (e s3.2.1).property (e s3.2.2).property htri_s.2.2.1
        rw [onlineDddFKeyOf_eq_sorted htri_s.1 hle01 hle12]
        have hgetT (q : Fin d) : env.tauAll.getD (onlineDeepTauOf D env (e q).val) default =
            mkV1 tD (min (siteDegree D (e q).val) env.p.degCap) := by
          have hlo : (if env.p.a == 1 then (if env.p.d == 1 then min env.p.degDMin env.p.degCap else env.p.degDMin) else 4) = 4 := by
            have hpa0 : env.p.a = 0 := haEq.symm.trans ha0; simp [hpa0]
          have h4 : 4 ≤ siteDegree D (e q).val := interior_degree_ge_four D (DeepSites_subset_interior D (e q).property)
          have hnp : ¬ (env.p.d == 1 && env.p.pruneD1) = true := by simpa [Bool.and_eq_true, beq_iff_eq] using hNotPrune
          have hmem : onlineDeepVKeyOf D env.p env.c.d (e q).val ∈ env.tauAll.toList := by
            rw [hTauBnd]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf; simp [hnp]
            left; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd; rw [hlo]; simp [show ¬ env.p.degCap < 4 by omega]
            refine ⟨min (siteDegree D (e q).val) env.p.degCap - 4, by omega, ?_⟩
            unfold onlineDeepVKeyOf; simp [hBrPos _ (e q).property]
            rw [← (deep_dss_run_n2_n3_on_cover D (e q).property).2.2.1]; congr 1; omega
          have hlt := List.idxOf_lt_length_iff.mpr hmem
          have hltSz : onlineDeepTauOf D env (e q).val < env.tauAll.size := by simpa [onlineDeepTauOf] using hlt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltSz, Option.getD_some,
              ← Array.getElem_toList]
          simp only [onlineDeepTauOf, List.getElem_idxOf hlt]
          unfold onlineDeepVKeyOf; simp [hBrPos _ (e q).property]
          have hdm : siteDegree D (e q).val =
              deepDssCount D (e q).val + 2 * deepBranchCount D (e q).val + deepDddCount D (e q).val :=
            (deep_dss_run_n2_n3_on_cover D (e q).property).2.2.1
          change mkV1 tD (min (deepDssCount D (e q).val + 2 * deepBranchCount D (e q).val + deepDddCount D (e q).val) env.p.degCap) = _
          rw [← hdm]
        rw [hgetT s3.1, hgetT s3.2.1, hgetT s3.2.2, ha0, htau_deg u, htau_deg v, htau_deg w]
        unfold mkDDDFace
        exact canonFKey_tDDD_mkV1_eq_of_perm htri_s.2.2.2
      -- Map every triple of `g.ddd` directly to its unique `D.Face ∈ dddFaces D`.
      have hcard_lt2 : d = 3 ∧ M.gIdx = 0 ∨ d = 4 ∧ (M.gIdx = 2 ∨ M.gIdx = 3) := by
        have hcat2_sz : (opCoreCatalog 2).size = 1 := by decide
        have hcat3_sz : (opCoreCatalog 3).size = 2 := by decide
        have hcat4_sz : (opCoreCatalog 4).size = 4 := by decide
        have hcat2_d0 : ((opCoreCatalog 2).getD 0 default).ddd.size = 0 := by decide
        have hcat3_d1 : ((opCoreCatalog 3).getD 1 default).ddd.size = 0 := by decide
        have hcat4_d0 : ((opCoreCatalog 4).getD 0 default).ddd.size = 0 := by decide
        have hcat4_d1 : ((opCoreCatalog 4).getD 1 default).ddd.size = 0 := by decide
        rcases hd234 with hd2 | hd3 | hd4
        · exfalso; have hd2' : d = 2 := hd2
          have hgi0 : M.gIdx = 0 := by have := hgIdx; rw [hd2', hcat2_sz] at this; omega
          have hgz : g.ddd.size = 0 := by
            have := hg_eq_getD; rw [hd2', hgi0] at this; rw [← this]; exact hcat2_d0
          omega
        · have hd3' : d = 3 := hd3
          have hgi01 : M.gIdx = 0 ∨ M.gIdx = 1 := by have := hgIdx; rw [hd3', hcat3_sz] at this; omega
          rcases hgi01 with h0 | h1
          · exact Or.inl ⟨hd3', h0⟩
          · exfalso; have hgz : g.ddd.size = 0 := by
              have := hg_eq_getD; rw [hd3', h1] at this; rw [← this]; exact hcat3_d1
            omega
        · have hd4' : d = 4 := hd4
          have hgi03 : M.gIdx = 0 ∨ M.gIdx = 1 ∨ M.gIdx = 2 ∨ M.gIdx = 3 := by
            have := hgIdx; rw [hd4', hcat4_sz] at this; omega
          rcases hgi03 with h0 | h1 | h2 | h3
          · exfalso; have hgz : g.ddd.size = 0 := by
              have := hg_eq_getD; rw [hd4', h0] at this; rw [← this]; exact hcat4_d0
            omega
          · exfalso; have hgz : g.ddd.size = 0 := by
              have := hg_eq_getD; rw [hd4', h1] at this; rw [← this]; exact hcat4_d1
            omega
          · exact Or.inr ⟨hd4', Or.inl h2⟩
          · exact Or.inr ⟨hd4', Or.inr h3⟩
      have hcat_ddd : gM.ddd = g.ddd := congrArg OPCoreGraph.ddd hgM_eq
      have hface_of_triple : ∀ (u v w : Fin d), (u.val, v.val, w.val) ∈ g.ddd.toList →
          ∃ f ∈ dddFaces D, f.val = {(e0 u).val, (e0 v).val, (e0 w).val} := by
        intro u v w hmem
        obtain ⟨hi, hj, hk, f, hf, hfv⟩ := M.ddd_bijection (u.val, v.val, w.val) (hcat_ddd.symm ▸ hmem)
        exact ⟨f, hf, hfv⟩
      have hddd_eq : ∀ (u v w : Fin d), (u.val, v.val, w.val) ∈ g.ddd.toList →
          ∃ (u' v' w' : Fin d),
            ([u', v', w'] : List (Fin d)).Perm [pEquiv u, pEquiv v, pEquiv w] ∧
            ∃ f ∈ dddFaces D, f.val = {(e0 u').val, (e0 v').val, (e0 w').val} := by
        intro u v w hm
        have hidx_t := List.mem_iff_getElem.mp hm
        obtain ⟨ti, hti, hval⟩ := hidx_t
        have htiA : ti < g.ddd.size := by simpa using hti
        have hvalA : g.ddd[ti]'htiA = (u.val, v.val, w.val) := by
          simpa [Array.getElem_toList] using hval
        have hinfo := hp_ddd1 ti htiA
        have hgt : (if h : ti < g.ddd.size then g.ddd.getInternal ti h else (0, 0, 0)) = (u.val, v.val, w.val) := by
          rw [dite_eq_left htiA]; exact hvalA
        rw [hgt] at hinfo
        simp only [Array.any_eq_true, beq_iff_eq] at hinfo
        obtain ⟨_, idx2, hidx2, hms⟩ := hinfo
        let t2 := g.ddd[idx2]
        have hms_perm : ([t2.1, t2.2.1, t2.2.2] : List Nat).Perm [(pEquiv u).val, (pEquiv v).val, (pEquiv w).val] := by
          have hs1 := sort3Triple_perm t2.1 t2.2.1 t2.2.2
          have hs2 := sort3Triple_perm (p.getD u.val 0) (p.getD v.val 0) (p.getD w.val 0)
          have hms' : sort3Triple t2.1 t2.2.1 t2.2.2 =
              sort3Triple (p.getD u.val 0) (p.getD v.val 0) (p.getD w.val 0) := by
            simpa only [Array.getD_eq_getD_getElem?, t2] using hms
          exact hs1.symm.trans (hms' ▸ hs2)
        have hmem_t2 : (t2.1, t2.2.1, t2.2.2) ∈ g.ddd.toList := by
          rw [show (t2.1, t2.2.1, t2.2.2) = t2 from rfl]; exact Array.getElem_mem_toList hidx2
        have hbd2 : t2.1 < d ∧ t2.2.1 < d ∧ t2.2.2 < d := by
          have h1 : t2.1 ∈ [(pEquiv u).val, (pEquiv v).val, (pEquiv w).val] := hms_perm.subset (by simp)
          have h2 : t2.2.1 ∈ [(pEquiv u).val, (pEquiv v).val, (pEquiv w).val] := hms_perm.subset (by simp)
          have h3 : t2.2.2 ∈ [(pEquiv u).val, (pEquiv v).val, (pEquiv w).val] := hms_perm.subset (by simp)
          refine ⟨by simp at h1; rcases h1 with r | r | r <;> omega,
                  by simp at h2; rcases h2 with r | r | r <;> omega,
                  by simp at h3; rcases h3 with r | r | r <;> omega⟩
        obtain ⟨f, hf, hfv⟩ := hface_of_triple ⟨t2.1, hbd2.1⟩ ⟨t2.2.1, hbd2.2.1⟩ ⟨t2.2.2, hbd2.2.2⟩ hmem_t2
        have hp_fin : ([⟨t2.1, hbd2.1⟩, ⟨t2.2.1, hbd2.2.1⟩, ⟨t2.2.2, hbd2.2.2⟩] : List (Fin d)).Perm
            [pEquiv u, pEquiv v, pEquiv w] := by
          rcases perm3_cases t2.1 t2.2.1 t2.2.2 (pEquiv u).val (pEquiv v).val (pEquiv w).val hms_perm with
            ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv u from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv v from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv w from Fin.ext c]
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv u from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv w from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv v from Fin.ext c]
            exact List.Perm.cons _ (List.Perm.swap _ _ _)
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv v from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv u from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv w from Fin.ext c]
            exact List.Perm.swap _ _ _
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv v from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv w from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv u from Fin.ext c]
            exact (List.Perm.cons (pEquiv v) (List.Perm.swap (pEquiv u) (pEquiv w) [])).trans
              (List.Perm.swap (pEquiv u) (pEquiv v) [pEquiv w])
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv w from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv u from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv v from Fin.ext c]
            exact (List.Perm.swap (pEquiv u) (pEquiv w) [pEquiv v]).trans
              (List.Perm.cons (pEquiv u) (List.Perm.swap (pEquiv v) (pEquiv w) []))
          · rw [show (⟨t2.1, hbd2.1⟩ : Fin d) = pEquiv w from Fin.ext a,
                show (⟨t2.2.1, hbd2.2.1⟩ : Fin d) = pEquiv v from Fin.ext b,
                show (⟨t2.2.2, hbd2.2.2⟩ : Fin d) = pEquiv u from Fin.ext c]
            exact (List.Perm.swap (pEquiv v) (pEquiv w) [pEquiv u]).trans
              ((List.Perm.cons (pEquiv v) (List.Perm.swap (pEquiv u) (pEquiv w) [])).trans
                (List.Perm.swap (pEquiv u) (pEquiv v) [pEquiv w]))
        exact ⟨⟨t2.1, hbd2.1⟩, ⟨t2.2.1, hbd2.2.1⟩, ⟨t2.2.2, hbd2.2.2⟩, hp_fin, f, hf, hfv⟩
      -- Case-split on the 3 non-empty `g.ddd` shapes (`K_3`, `TriTail`, `K_4 - e`).
      have hset_of_perm : ∀ {u' v' w' a b c : Fin d} {f : D.Face},
          ([u', v', w'] : List (Fin d)).Perm [pEquiv a, pEquiv b, pEquiv c] →
          f.val = {(e0 u').val, (e0 v').val, (e0 w').val} →
          f.val = {(e a).val, (e b).val, (e c).val} := by
        intro u' v' w' a b c f hp' hfv
        rw [hfv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, e, Equiv.trans_apply]
        constructor
        · rintro (rfl | rfl | rfl)
          · have hm := hp'.subset (List.mem_cons_self ..); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
          · have hm := hp'.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
          · have hm := hp'.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
        · rintro (rfl | rfl | rfl)
          · have hm := hp'.symm.subset (List.mem_cons_self ..); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
          · have hm := hp'.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
          · have hm := hp'.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with r | r | r <;> simp [r]
      have hd3_g0_ddd : ((opCoreCatalog 3).getD 0 default).ddd = #[(0, 1, 2)] := by decide
      have hd4_g2_ddd : ((opCoreCatalog 4).getD 2 default).ddd = #[(0, 1, 2)] := by decide
      have hd4_g3_ddd : ((opCoreCatalog 4).getD 3 default).ddd = #[(0, 1, 2), (0, 2, 3)] := by decide
      have hgd_shape : (g.ddd = #[(0, 1, 2)] ∧ 3 ≤ d) ∨ (g.ddd = #[(0, 1, 2), (0, 2, 3)] ∧ d = 4) := by
        rcases hcard_lt2 with ⟨hd3, hgi0⟩ | ⟨hd4, hgi2 | hgi3⟩
        · exact Or.inl ⟨(congrArg OPCoreGraph.ddd hg_eq_getD).symm.trans (by rw [hd3, hgi0]; exact hd3_g0_ddd), by omega⟩
        · exact Or.inl ⟨(congrArg OPCoreGraph.ddd hg_eq_getD).symm.trans (by rw [hd4, hgi2]; exact hd4_g2_ddd), by omega⟩
        · exact Or.inr ⟨(congrArg OPCoreGraph.ddd hg_eq_getD).symm.trans (by rw [hd4, hgi3]; exact hd4_g3_ddd), hd4⟩
      exact ddd_perm_of_shape g.ddd taus0 e (onlineDddFKeyOf D env) hg_ddd_sz.symm hgd_shape
        (fun a b c hm => by
          obtain ⟨u', v', w', hp', f, hf, hfv⟩ := hddd_eq a b c hm
          exact ⟨f, hf, hset_of_perm hp' hfv⟩)
        hfKey_of_tri

end EnumIC

/-! ## Section 3: Master `useIntCore` Profile, `faceSlotOpt`, `intCore_domain`, & `d2Peels` -/

section MasterWire

/-- Extended static profile across all `105/105` `useIntCore = 1` slices in `Part00..19`. -/
@[inline] def checkIntCoreExtraProfile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.useIc != 1 then true
  else
    decide (2 ≤ sl.d && sl.d ≤ 4) &&
    decide (4 ≤ sl.degCap) &&
    (if sl.a == 0 then
       sl.kOff == sl.sMin + 2 * sl.maxC2 &&
       (if sl.icLe == 0 then
          (sl.sMin == 0 && sl.allowS1 == 0) || (sl.sMin == 1 && sl.exactS == 1)
        else sl.icLe == 1)
     else
       sl.a == 1 && sl.d == 2 && sl.fHi == 0 && sl.e2 == 0 &&
       sl.icLe == 1 && sl.kOff == 1 && sl.sMin == 1 && sl.maxC2 == 0 &&
       sl.mTauMode == 0 && sl.exclCore.isEmpty) &&
    (if sl.maxD4 == 0 then
       bun.kind == 101 && sl.e2 == 0 &&
       ((sl.B == 17 && sl.e1 == 2) || (sl.B == 18 && (sl.e1 == 2 || sl.e1 == 3)))
     else if sl.maxD4 == 1 then
       sl.e2 == 0 && ((sl.B == 16 && sl.e1 == 0) || (sl.B == 17 && sl.e1 == 1) ||
                      (sl.B == 18 && (sl.e1 == 0 || sl.e1 == 1)))
     else sl.maxD4 == -1) &&
    (if sl.twoD4AdjGe8 > 0 then
       sl.e2 == 0 && ((sl.B == 17 && (sl.e1 == 0 || sl.e1 == 1)) ||
                      (sl.B == 18 && (sl.e1 == 0 || sl.e1 == 1)))
     else true) &&
    (if sl.mTauMode != 0 then
       sl.mTauMode == 1 && sl.e1 == 1 && sl.e2 == 0 && sl.a == 0 && sl.maxC2 == 0 &&
       decide (2 * (sl.degCap - 3) ≤ sl.mAlphaArr.size)
     else true) &&
    (sl.exclCore.isEmpty || bun.kind == 102) &&
    (sl.maxC2 == 0 || (sl.maxC2 == 1 && sl.a == 0)) &&
    (bun.kind == 101 || bun.kind == 102)

private def checkAll20IntCoreExtra : Bool :=
  (List.finRange 20).all fun j =>
    allIdx (k4BunPayloads j).size fun bi =>
      match (k4BunPayloads j)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkIntCoreExtraProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false

private def checkAll4PeelIntCore : Bool :=
  (List.finRange 4).all fun j =>
    allIdx (peelBunPayloads j).size fun bi =>
      match (peelBunPayloads j)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkIntCoreExtraProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false

/-- **`fd[174]` (`peelBunPayloads 1 [7]`) has `useIc = 0`**, so `useIntCore = true → ...`
is vacuously closed for `d2PeelFd174Params`. -/
private def checkPeelFd174UseIcZero : Bool :=
  (List.finRange 4).all fun j =>
    if j.val != 1 then true
    else
      match (peelBunPayloads j)[7]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => (bun.slices.getD 0 default).useIc == 0
          | none => false
        | none => false
      | none => false

private theorem all_intCore_profiles_ok :
    (checkAll20IntCoreExtra && checkAll4PeelIntCore && checkPeelFd174UseIcZero) = true := by
  native_decide

theorem all_20_intCore_extra_profile_ok (i : Fin 20) :
    allIdx (k4BunPayloads i).size (fun bi =>
      match (k4BunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkIntCoreExtraProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : checkAll20IntCoreExtra = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp all_intCore_profiles_ok).1).1
  exact List.all_eq_true.mp h i (List.mem_finRange i)

theorem all_4_peel_intCore_profile_ok (i : Fin 4) :
    allIdx (peelBunPayloads i).size (fun bi =>
      match (peelBunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkIntCoreExtraProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : checkAll4PeelIntCore = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp all_intCore_profiles_ok).1).2
  exact List.all_eq_true.mp h i (List.mem_finRange i)

private theorem checkPeelFd174UseIcZero_ok : checkPeelFd174UseIcZero = true :=
  (Bool.and_eq_true _ _ |>.mp all_intCore_profiles_ok).2

theorem peel_fd174_useIc_eq_zero :
    (match (peelBunPayloads ⟨1, by decide⟩)[7]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun => (bun.slices.getD 0 default).useIc == 0
        | none => false
      | none => false
    | none => false) = true := by
  have h := List.all_eq_true.mp checkPeelFd174UseIcZero_ok ⟨1, by decide⟩ (List.mem_finRange _)
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  exact h

private theorem initSliceEnv_ic_fields {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    env.c.useIc = (sl.useIc == 1) ∧
    env.c.kOff = sl.kOff ∧
    env.c.icLe = (sl.icLe == 1) ∧
    env.c.mTau = (sl.mTauMode > 0) ∧
    env.c.mAlpha.size = sl.mAlphaArr.size := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      generalize hsz : ((((if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)).foldl
        (init := FastSet.empty 16) fun acc s => acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted
        cmpVKey).size != pr.pot.nBlk) = bsz at hinit
      cases bsz
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinit
        cases hSK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildIndexMap (K := VKey) _ with
        | none => rw [hSK] at hinit; cases hinit
        | some skMap =>
          cases hPsi : Array.mapM (m := Option) _ _ with
          | none => rw [hSK, hPsi] at hinit; cases hinit
          | some psiBlks =>
            rw [hSK, hPsi] at hinit; cases hinit
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep at hpr
            split at hpr
            · cases hpr
            · split at hpr
              · cases hpr
              · cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
                | none => simp [hk] at hpr
                | some knd =>
                  cases hds : bun.donors[sl.pid]? with
                  | none => simp [hk, hds] at hpr
                  | some ds =>
                    cases hdm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps ds with
                    | none => simp [hk, hds, hdm] at hpr
                    | some dm =>
                      simp only [hk, hds, hdm] at hpr
                      generalize hg1 : (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards _ || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget _) = b1 at hpr
                      cases b1
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                        generalize hg2 : (pot.nPB != _ || pot.nQ != _ || pot.nT != _) = b2 at hpr
                        cases b2
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                          cases hpr
                          simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx]
                        · simp only [↓reduceIte] at hpr; cases hpr
                      · simp only [↓reduceIte] at hpr; cases hpr
      · simp only [↓reduceIte] at hinit; cases hinit

theorem peel_fd174_useIntCore_false
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (_hcache : K2CacheVerified eval cache)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (h7 : 7 < (peelBunPayloads ⟨1, by decide⟩).size)
    (hdB : (peelBunPayloads ⟨1, by decide⟩)[7].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hinit : initSliceEnv cache bun (bun.slices.getD 0 default) pot none = some env) :
    (materializeK4SliceCert env pi1 entries).useIntCore = false := by
  have h := peel_fd174_useIc_eq_zero
  simp only [Array.getElem?_eq_getElem h7, hdB, hB, beq_iff_eq] at h
  have hic := (initSliceEnv_ic_fields hinit).1
  change env.c.useIc = false
  rw [hic, h]; rfl

/-- **Exact `hIcDddOpt` from `List.Perm`** (works for ALL `d ∈ {2, 3, 4}`, including `d = 4, f = 2`.
Avoids the `=` vs `.Perm` over-constraint in `FlowDuality.FrontendExclusion.hIcDddOpt_of_dddFs_eq`). -/
theorem hIcDddOpt_of_dddFs_perm
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hEx : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ r ∈ intCoreItems env,
        r.dddFs.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env))) :
    (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := by
  intro hIc f hf
  have hIcOk : checkOnlineIntCore env = true := by
    unfold checkK4OnlineSliceEnv at hSlOk
    have hIcEnv : env.c.useIc = true := hIc
    simp only [hIcEnv, ↓reduceIte] at hSlOk
    by_cases hcf : (!checkOnlineIntCore env) = true
    · rw [ite_eq_left hcf] at hSlOk; cases hSlOk
    · simpa using hcf
  obtain ⟨r, hr, hPerm⟩ := hEx hIc
  obtain ⟨row, hrow, _⟩ := streamAllOpt_some_of_mem hIcOk hr
  unfold intCoreRowOf at hrow
  let g : FKey → Option Nat := fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx
  have hM : ∃ dddIdxs, r.dddFs.mapM g = some dddIdxs := by
    cases hm : r.dddFs.mapM g with
    | none =>
      change (r.dddFs.mapM g).bind _ = some row at hrow
      rw [hm] at hrow; cases hrow
    | some xs => exact ⟨xs, rfl⟩
  obtain ⟨dddIdxs, hMd⟩ := hM
  rw [Array.mapM_eq_mapM_toList] at hMd
  have hMem : ∀ (l : List FKey) (zs : List Nat),
      l.mapM g = some zs → ∀ fk ∈ l, ∃ idx val, env.faceSlotOpt fk = some (idx, val) := by
    intro l; induction l with
    | nil => intro _ _ _ hfk; cases hfk
    | cons x rest ih =>
      intro zs hzs fk hfk
      rw [List.mapM_cons] at hzs
      cases hfx : env.faceSlotOpt x with
      | none => simp [g, hfx] at hzs
      | some p =>
        rcases List.mem_cons.mp hfk with rfl | hrest
        · exact ⟨p.1, p.2, hfx⟩
        · have hgx : g x = some p.1 := by simp [g, hfx]
          simp only [hgx] at hzs
          cases hmr : rest.mapM g with
          | none => simp [hmr] at hzs
          | some zs' => exact ih zs' hmr fk hrest
  exact hMem r.dddFs.toList dddIdxs.toList (by
    cases hml : r.dddFs.toList.mapM g with
    | none => simp [hml] at hMd
    | some zs => simp [hml] at hMd; exact by cases hMd; rfl) (onlineDddFKeyOf D env f)
    (hPerm.symm.subset (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩))

/-- Helper: `r.dddFs.toList.map env.faceSlotOf` matches `onlineDddSlotOf D env` from `Perm`. -/
private theorem onlineDddSlotOf_eq_faceSlotOf_of_ddd {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {f : D.Face} :
    env.faceSlotOf (onlineDddFKeyOf D env f) = onlineDddSlotOf D env f := rfl

/-- Helper: if `∀ v ∈ DeepSites D, 1 ≤ deepDegree D v` and `1 ≤ deepDssCount D v`,
then `0 < deepBranchCount D v`! (Because a deep site has both a shell neighbor and a
deep neighbor, so its cyclic link must contain at least one `DDS` transition face.) -/
private theorem deepBranchCount_pos_of_dss_pos {D : RadialStrictVoronoiCover 30 radius}
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hdeg : 1 ≤ deepDegree D v)
    (ht : 1 ≤ deepDssCount D v) : 0 < deepBranchCount D v := by
  by_contra h0; push Not at h0
  have hb0 : deepBranchCount D v = 0 := Nat.eq_zero_of_le_zero h0
  have hdds0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D v = 0 := by
    have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
  obtain ⟨u, F, hcyc⟩ := VoronoiFullStar.exists_cycle (k := k) D.normalizedCover hv_nb rfl
  have hF_verts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
    have hstep := (VoronoiPositiveStar.step D.normalizedCover hv_nb (u i)).complete_faces
    have h1 := (hcyc i).2; have h2 := (hcyc i).1
    rw [h1, hstep, h2]
  have hstep_deep (i : Fin k) (hi : (u i).val ∈ DeepSites D) :
      (u (finRotate k i)).val ∈ DeepSites D := by
    by_contra hns
    have hmem : (F i).val ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hv_d := hv; have hui_d := hi
      have hne_v1 : v ≠ (u i).val := (u i).property.1
      have hsh : (u (finRotate k i)).val ∈ D.interiorSites \ DeepSites D := by
        have hnt := deep_neighbor_mem_interior D hv (u (finRotate k i)).property
        exact Finset.mem_sdiff.mpr ⟨hnt, hns⟩
      have hd_eq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
        rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hns hx).elim
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hv_d⟩; exact ⟨Or.inr (Or.inl rfl), hui_d⟩
      have hs_eq : (F i).val.val ∩ (D.interiorSites \ DeepSites D) = {(u (finRotate k i)).val} := by
        rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact ((Finset.mem_sdiff.mp hx).2 hv_d).elim
          · exact ((Finset.mem_sdiff.mp hx).2 hui_d).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hsh⟩
      simp [hd_eq, Finset.card_pair hne_v1]
    have hpos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, hmem⟩
    omega
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i j hij =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext hij])
  have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center v ∩ DeepSites D).card by unfold deepDegree at hdeg; omega)
  obtain ⟨hwN, hwD⟩ := Finset.mem_inter.mp hw
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_img ▸ hwN)
  have hall_deep : ∀ t : Nat, (u ((finRotate k)^[t] i0)).val ∈ DeepSites D := fun t => by
    induction t with
    | zero => simpa [hi0] using hwD
    | succ t ih => rw [Function.iterate_succ_apply']; exact hstep_deep _ ih
  have hall_i : ∀ i : Fin k, (u i).val ∈ DeepSites D := fun i => by
    have hstep := hall_deep ((i.val + k - i0.val) % k)
    have hrot_iter : ∀ t (j : Fin k), ((finRotate k)^[t] j).val = (j.val + t) % k := fun t => by
      induction t with
      | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
      | succ t ih =>
        intro j; rw [Function.iterate_succ_apply',
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
    have heq : (finRotate k)^[(i.val + k - i0.val) % k] i0 = i := Fin.ext (by
      rw [hrot_iter, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + (i.val + k - i0.val) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    rwa [heq] at hstep
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v ∩ dssFaces D).card from ht)
  obtain ⟨hfi, hfdss⟩ := Finset.mem_inter.mp hf
  have hmem_F : ∃ i : Fin k, (F i).val = f := by
    have hinjF : Function.Injective (fun i : Fin k => (F i).val) := fun _ _ h => F.injective (Subtype.ext h)
    have himgF : Finset.univ.image (fun i : Fin k => (F i).val) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩
      · rw [Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_fin]
        have hc1 := VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover hv_nb
        have hc2 : (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v).card = Fintype.card (IncidentFace D.center v) := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr {
            toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
            invFun := fun y => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [hc2, hc1]; rfl
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himgF ▸ hfi); exact ⟨i, hi⟩
  obtain ⟨i, rfl⟩ := hmem_F
  have hd_card : ((F i).val.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfdss).2
  have hsub : ({v, (u i).val} : Finset (Fin D.m)) ⊆ (F i).val.val ∩ DeepSites D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨by rw [hF_verts i]; simp, hv⟩
    · exact Finset.mem_inter.mpr ⟨by rw [hF_verts i]; simp, hall_i i⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair (u i).property.1, hd_card] at h2; omega

/-- **Master `useIntCore` Wiring Theorem (all `105/105` `Part00..19` slices — `a = 0` & `a = 1`,
`kind = 101` & `23/23` `kind = 102`, `9/9` `mTauMode = 1`, `11/11` `maxD4 = 0`, `24/40` `maxD4 = 1`,
`30/30` `twoD4AdjGe8 > 0`)!**
Produces BOTH the full `intCore_domain` (with `List.Perm` on `dddFs`) AND the unconditional
`∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)`
for ALL `d ∈ {2, 3, 4}` (including `d = 4, f = 2`!).

Explicit remaining geometric inputs (non-vacuous only on the indicated subsets):
- `hMaxD4B16`: `(16, 0), d ∈ {3, 4}, maxD4 = 1` (`16/40` slices, discharged in `FlowDuality.ZeroEarParams`)
- `hC2Eq`: `env.c.maxC2 = true → CD.c2Count = 1` (when `a = 0` and slice box pins `c2 = 1`)
- `hNotExcl`: `23/23` `kind = 102` slices (`coreTupleOfEuler D hd hEuler ∉ cert.exclCoreTuples`). -/
theorem intCore_perm_and_dddOpt_of_shard_and_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      CD.sCount CD.c2Count)
    (hFvLo : env.c.fLo ≤ (dddFaces D).card) (hFvHi : (dddFaces D).card ≤ env.c.fHi)
    (hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hDegMax : 0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax)
    (hC2Eq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.a = 0 → env.c.maxC2 = true → CD.c2Count = 1)
    (hShellEq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K)
    (hMaxD4B16 : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.p.maxD4 = 1 → D.B = 16 → singleEarCount D = 0 → 3 ≤ deepCount D →
      ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1)
    (hNotExcl : ∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples)
    (hBrPos : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ v ∈ DeepSites D, 0 < deepBranchCount D v) :
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env)) ∧
        (r.dddFs.toList.map env.faceSlotOf).Perm ((dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0) r = true)) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ dddFaces D, ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val)) := by
  have hExCore : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.Perm ((dddFaces D).toList.map (onlineDddFKeyOf D env)) ∧
        (r.dddFs.toList.map env.faceSlotOf).Perm ((dddFaces D).toList.map (onlineDddSlotOf D env)) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0) r = true) := by
    intro hIc
    obtain ⟨hEnvWf, hBunEq, hSlEq, _, hpEq, _, hB_eq, hK_eq, hd_eq, he1_eq, ha_eq, he2_eq,
      hfLo_eq, hfHi_eq, hsMin_eq, hExS_eq, hAlS1_eq, hMaxC2_eq, _, _⟩ := initSliceEnv_wf hcache hinit
    have hIcF := initSliceEnv_ic_fields hinit
    have hEx := initSliceEnv_extra_fields hinit
    have hSh := all_20_intCore_extra_profile_ok pi
    have hBi := (allIdx_iff _ _).mp hSh bi hbi
    simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
    have hPr := (allIdx_iff _ _).mp hBi si hsi
    unfold checkIntCoreExtraProfile at hPr
    have hIcEnv : env.c.useIc = true := hIc
    have huseIcSl : (bun.slices.getD si default).useIc = 1 := by
      have := hIcF.1; rw [hIcEnv] at this; simpa using this.symm
    have hne : ((bun.slices.getD si default).useIc != 1) = false := by rw [huseIcSl]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hPr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd24, hCap4Sl⟩, haBlock⟩, hMdBlock⟩, hAdjBlock⟩, hMtBlock⟩, _⟩, hMcBlock⟩, hKind12⟩ := hPr
    have hKindNe : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
      have hk := hEnvWf.kind_eq; rw [hBunEq] at hk
      simp only [Bool.or_eq_true, beq_iff_eq] at hKind12
      rcases hKind12 with h101 | h102
      · rw [h101] at hk
        have : env.knd = .v4f := (Option.some.inj (by simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] using hk)).symm
        change env.knd ≠ .v4fCm4; rw [this]; decide
      · rw [h102] at hk
        have : env.knd = .v5Excl := (Option.some.inj (by simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] using hk)).symm
        change env.knd ≠ .v4fCm4; rw [this]; decide
    have hBEq : D.B = env.c.B := by
      have h := hMatch.B_eq
      rw [ite_eq_right hKindNe] at h; exact h.symm
    have hE1Eq : singleEarCount D = env.c.e1 := by
      have h := hMatch.e1_eq; rw [ite_eq_right hKindNe] at h; exact h
    have hE2Eq : quadCapCount D = env.c.e2 := hMatch.e2_eq
    have hdM : deepCount D = env.c.d := hMatch.d_eq
    have hdEq : env.p.d = env.c.d := by rw [hpEq]; exact hd_eq.symm
    have hKEq : env.p.K = env.c.K := by rw [hpEq]; exact hK_eq.symm
    have haEq : env.c.a = env.p.a := by rw [hpEq]; exact ha_eq
    have hfLoEq : env.c.fLo = env.p.fLo := by rw [hpEq]; exact hfLo_eq
    have hfHiEq : env.c.fHi = env.p.fHi := by rw [hpEq]; exact hfHi_eq
    have hCap4 : 4 ≤ env.p.degCap := by rw [hpEq]; exact hCap4Sl
    have hd234 : env.c.d = 2 ∨ env.c.d = 3 ∨ env.c.d = 4 := by
      rw [hd_eq]; omega
    have hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card :=
      (CD.deep_euler.resolve_left (by change env.c.d ≠ 1; omega)).1
    let M : K4OuterplanarCoreMatch D :=
      Classical.choice (classify_outerplanar_deep_core D (by rw [hdM]; exact hd234) hEuler).1
    have hCoreNE : coreTupleOfMatch M ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples :=
      hNotExcl hIc (by rw [hdM]; exact hd234) hEuler
    have hExclEqCert : (materializeK4SliceCert env pi1 entries).exclCoreTuples =
        decodeExclCoreTuples env.p.d env.p.exclCore := by
      change decodeExclCoreTuples env.c.d env.sl.exclCore = decodeExclCoreTuples env.p.d env.p.exclCore
      rw [hdEq, hpEq, hSlEq]; rfl
    have hShellSum : CD.R + CD.sCount + 2 * CD.c2Count = E.survivingShell.card := by
      have hlen := CD.shell_perm.length_eq
      rw [Finset.length_toList, List.length_flatMap] at hlen
      have hmap : ((List.finRange CD.R).map fun j => (CD.core j :: (CD.step j).shellSites).length).sum =
          CD.R + CD.sCount + 2 * CD.c2Count := by
        have hstep (j : Fin CD.R) : (CD.core j :: (CD.step j).shellSites).length =
            1 + (if (CD.step j).isSinglePocket then 1 else 0) +
                (if (CD.step j).isDoublePocket then 2 else 0) := by
          cases CD.step j <;> simp [K4CorridorStep.shellSites, K4CorridorStep.isSinglePocket,
            K4CorridorStep.isDoublePocket]
        rw [List.map_congr_left fun j _ => hstep j, List.sum_map_add, List.sum_map_add]
        have hs1 : ((List.finRange CD.R).map fun _ => 1).sum = CD.R := by simp
        have hs2 : ((List.finRange CD.R).map fun j => if (CD.step j).isSinglePocket then 1 else 0).sum = CD.sCount := by
          rw [← CD.singlePocket_count_eq]
          clear hlen hstep hs1; generalize List.finRange CD.R = l
          induction l with | nil => rfl | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases (CD.step x).isSinglePocket <;> simp [ih]; omega
        have hs3 : ((List.finRange CD.R).map fun j => if (CD.step j).isDoublePocket then 2 else 0).sum = 2 * CD.c2Count := by
          rw [← CD.doublePocket_count_eq]
          clear hlen hstep hs1 hs2; generalize List.finRange CD.R = l
          induction l with | nil => rfl | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases (CD.step x).isDoublePocket <;> simp [ih]; omega
        rw [hs1, hs2, hs3]
      omega
    have hDssR : (dssFaces D).card = CD.R := by
      have := CD.dss_perm.length_eq; simpa using this.symm
    have hKCore : if env.p.icLe == 1 then (dssFaces D).card ≤ ((env.c.K : Int) - env.c.kOff).toNat
                  else (dssFaces D).card = ((env.c.K : Int) - env.c.kOff).toNat := by
      by_cases ha0 : (bun.slices.getD si default).a = 0
      · simp only [ha0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at haBlock
        have hca0 : env.c.a = 0 := ha_eq.trans ha0
        have hkOffEq : env.c.kOff = (env.c.sMin + 2 * (if env.c.maxC2 then 1 else 0) : Nat) := by
          rw [hIcF.2.1, haBlock.1, hsMin_eq, hMaxC2_eq]
          by_cases hm1 : (bun.slices.getD si default).maxC2 = 1
          · simp only [hm1, beq_self_eq_true, ↓reduceIte]; push_cast; ring
          · have hm0 : (bun.slices.getD si default).maxC2 = 0 := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMcBlock
              rcases hMcBlock with h0 | ⟨h1, _⟩
              · exact h0
              · exact (hm1 h1).elim
            simp only [hm0, beq_false_of_ne (by decide : (0 : Nat) ≠ 1), Bool.false_eq_true, ↓reduceIte]
            push_cast; ring
        have hSmin_le : env.c.sMin ≤ CD.sCount := hGuards.sMin_le
        have hC2_eq : CD.c2Count = if env.c.maxC2 then 1 else 0 := by
          cases hmc : env.c.maxC2 with
          | false => exact hGuards.c2_zero hmc
          | true => exact hC2Eq hIc hca0 hmc
        have hShK : E.survivingShell.card = env.c.K := hShellEq hIc
        by_cases hle1 : (env.p.icLe == 1) = true
        · simp only [hle1, ↓reduceIte]; omega
        · simp only [hle1, Bool.false_eq_true, ↓reduceIte]
          have hle0 : (bun.slices.getD si default).icLe = 0 := by
            by_contra hne0
            have := haBlock.2
            rw [ite_eq_right hne0] at this
            simp only [beq_iff_eq] at this hle1
            have hpl : env.p.icLe = (bun.slices.getD si default).icLe := congrArg (·.icLe) hpEq
            omega
          have hsBlock := haBlock.2; rw [ite_eq_left hle0] at hsBlock
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsBlock
          have hSC_eq : CD.sCount = env.c.sMin := by
            rcases hsBlock with ⟨hs0, haS0⟩ | ⟨hs1, hexS1⟩
            · have hf : (materializeK4SliceCert env pi1 entries).allowS1 = false := by
                change env.c.allowS1 = false
                rw [hAlS1_eq, haS0]; rfl
              rw [hGuards.allowS1_false hf, hsMin_eq, hs0]
            · have ht : (materializeK4SliceCert env pi1 entries).exactS = true := by
                change env.c.exactS = true
                rw [hExS_eq, hexS1]; rfl
              rw [hGuards.exactS_eq ht, hsMin_eq, hs1]
          omega
      · have hne0 : ((bun.slices.getD si default).a == 0) = false := beq_false_of_ne ha0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at haBlock
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hic1⟩, hk1⟩, hs1⟩, _⟩, _⟩, _⟩ := haBlock
        have hle1 : (env.p.icLe == 1) = true := by rw [hpEq]; change ((bun.slices.getD si default).icLe == 1) = true; rw [hic1]; rfl
        simp only [hle1, ↓reduceIte]
        have hShK : E.survivingShell.card = env.c.K := hShellEq hIc
        have hs1' : 1 ≤ CD.sCount := by
          have := hGuards.sMin_le
          change env.c.sMin ≤ CD.sCount at this
          rw [hsMin_eq, hs1] at this; exact this
        have hkOff1 : env.c.kOff = 1 := hIcF.2.1.trans (by rw [hk1])
        omega
    -- Discharge `hMaxD4` across `maxD4 = 0` (`11/11`), `maxD4 = 1` (`24/40` proved, `16/40` via `hMaxD4B16`).
    have hMaxD4 : 0 ≤ env.p.maxD4 →
        (((DeepSites D).filter fun v => siteDegree D v = 4).card : Int) ≤ env.p.maxD4 := by
      intro hnn
      have hmdEq : env.p.maxD4 = (bun.slices.getD si default).maxD4 := congrArg (·.maxD4) hpEq
      by_cases h0 : (bun.slices.getD si default).maxD4 = 0
      · rw [hmdEq, h0, maxD4_zero_of_shard_and_cover hcache hbi hdB hB hsi hinit D hT hm30 hMatch huseIcSl h0]; exact le_rfl
      · by_cases h1 : (bun.slices.getD si default).maxD4 = 1
        · rw [hmdEq, h1]
          have hm1 : ((bun.slices.getD si default).maxD4 == 0) = false := beq_false_of_ne h0
          rw [ite_eq_right (by rw [hm1]; decide)] at hMdBlock
          rw [ite_eq_left (by simp only [beq_iff_eq]; exact h1)] at hMdBlock
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hMdBlock
          obtain ⟨he20, hBe1⟩ := hMdBlock
          have hE2Z : quadCapCount D = 0 := hE2Eq.trans (he2_eq.trans he20)
          have hBe1D : (D.B = 16 ∧ singleEarCount D = 0) ∨ (D.B = 17 ∧ singleEarCount D = 1) ∨
              (D.B = 18 ∧ singleEarCount D = 0) ∨ (D.B = 18 ∧ singleEarCount D = 1) := by
            have hBeq' : D.B = (bun.slices.getD si default).B := hBEq.trans hB_eq
            have hE1' : singleEarCount D = (bun.slices.getD si default).e1 := hE1Eq.trans he1_eq
            rcases hBe1 with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩)
            · exact Or.inl ⟨hBeq'.trans a, hE1'.trans b⟩
            · exact Or.inr (Or.inl ⟨hBeq'.trans a, hE1'.trans b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hBeq'.trans a, hE1'.trans b⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hBeq'.trans a, hE1'.trans b⟩))
          have hle1 : ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
            rcases hBe1D with ⟨hB16, hE10⟩ | hRest
            · by_cases hd2 : deepCount D = 2
              · exact maxD4_one_d2_of_cover D hT hm30 hd2 hE2Z (Or.inl ⟨hB16, hE10⟩)
              · exact hMaxD4B16 hIc (hmdEq.trans h1) hB16 hE10 (by omega)
            · exact maxD4_one_b17e1_b18_of_cover D hT hm30 hE2Z hRest
          exact_mod_cast hle1
        · have hm1 : ((bun.slices.getD si default).maxD4 == 0) = false := beq_false_of_ne h0
          have hm2 : ((bun.slices.getD si default).maxD4 == 1) = false := beq_false_of_ne h1
          rw [ite_eq_right (by rw [hm1]; decide), ite_eq_right (by rw [hm2]; decide)] at hMdBlock
          simp only [beq_iff_eq] at hMdBlock; omega
    -- Discharge `hAdj8` across all `30/30` (100%!) `twoD4AdjGe8 > 0` slices.
    have hAdj8 : env.p.twoD4AdjGe8 > 0 →
        2 ≤ ((DeepSites D).filter fun v => siteDegree D v = 4).card →
        ∀ v ∈ DeepSites D, 8 ≤ siteDegree D v →
          ∃ u ∈ DeepSites D, VoronoiAdjacent D.center v u ∧ siteDegree D u = 4 := by
      intro hpos hd4
      have hposSl : (bun.slices.getD si default).twoD4AdjGe8 > 0 := by
        have := congrArg (·.twoD4AdjGe8) hpEq; change env.p.twoD4AdjGe8 = (bun.slices.getD si default).twoD4AdjGe8 at this; omega
      simp only [hposSl, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAdjBlock
      obtain ⟨he20, hBe1⟩ := hAdjBlock
      have hE2Z : quadCapCount D = 0 := hE2Eq.trans (he2_eq.trans he20)
      have hBeq' : D.B = (bun.slices.getD si default).B := hBEq.trans hB_eq
      have hE1' : singleEarCount D = (bun.slices.getD si default).e1 := hE1Eq.trans he1_eq
      have hBe1D : (D.B = 17 ∧ singleEarCount D = 0) ∨ (D.B = 17 ∧ singleEarCount D = 1) ∨
          (D.B = 18 ∧ singleEarCount D = 0) ∨ (D.B = 18 ∧ singleEarCount D = 1) := by
        rcases hBe1 with ⟨hB', hE' | hE'⟩ | ⟨hB', hE' | hE'⟩
        · exact Or.inl ⟨hBeq'.trans hB', hE1'.trans hE'⟩
        · exact Or.inr (Or.inl ⟨hBeq'.trans hB', hE1'.trans hE'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hBeq'.trans hB', hE1'.trans hE'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hBeq'.trans hB', hE1'.trans hE'⟩))
      exact twoD4AdjGe8_of_Be1_and_cover D hT hm30 hE2Z hBe1D hd4
    have hA0_fpos : 0 < (dddFaces D).card → env.c.a = 0 := fun hpos => by
      by_cases ha0 : (bun.slices.getD si default).a = 0
      · exact ha_eq.trans ha0
      · have hne0 : ((bun.slices.getD si default).a == 0) = false := beq_false_of_ne ha0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at haBlock
        have hfHi0 : env.c.fHi = 0 := hfHi_eq.trans haBlock.1.1.1.1.1.1.1.2
        omega
    obtain ⟨r, e, hMem, hFv, hCtEq, hTausSz, hVerts, hDddPerm⟩ :=
      enumerateIC_exists_of_coreMatch hIcEnv hdEq hd234 hfLoEq hfHiEq hKEq haEq
        hEx.2.2.2.2.2.2.2.1 (fun ⟨hd1, _⟩ => by omega) hCap4 M hdM hFvLo hFvHi hA0_fpos
        hKCore hDegMin hDegMax hMaxD4 hAdj8 (hExclEqCert ▸ hCoreNE) (hBrPos hIc)
    have hSlotPerm : (r.dddFs.toList.map env.faceSlotOf).Perm
        ((dddFaces D).toList.map (onlineDddSlotOf D env)) := by
      have hm := hDddPerm.map env.faceSlotOf
      rw [List.map_map] at hm; exact hm
    refine ⟨r, e, hMem, hFv, hCtEq ▸ hCoreNE, hVerts, hDddPerm, hSlotPerm, ?_⟩
    intro hmTau v hv isXb0 hDss
    have hmtSl : (bun.slices.getD si default).mTauMode ≠ 0 := by
      have hmt : env.c.mTau = true := hmTau
      have h := hIcF.2.2.2.1
      rw [hmt] at h
      have hgt : 0 < (bun.slices.getD si default).mTauMode := by simpa [decide_eq_true_eq] using h.symm
      omega
    have hneM : ((bun.slices.getD si default).mTauMode != 0) = true := by
      change (decide ((bun.slices.getD si default).mTauMode ≠ 0)) = true; exact decide_eq_true hmtSl
    simp only [hneM, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMtBlock
    obtain ⟨⟨⟨⟨⟨hMode1Sl, _⟩, _⟩, ha0Sl⟩, _⟩, hMalSz⟩ := hMtBlock
    have hMode1 : env.p.mTauMode = 1 := (congrArg (·.mTauMode) hpEq).trans hMode1Sl
    have hSzOk : 2 * (env.p.degCap - 3) ≤ (materializeK4SliceCert env pi1 entries).mAlphaList.size := by
      change 2 * (env.p.degCap - 3) ≤ env.c.mAlpha.size
      rw [hIcF.2.2.2.2, hpEq]; exact hMalSz
    have hTauMem : ∀ w ∈ DeepSites D, 1 ≤ deepDssCount D w →
        onlineDeepVKeyOf D env.p env.c.d w ∈ env.tauAll.toList := by
      intro w hw _
      rw [hEx.2.2.2.2.2.2.2.1]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf
      have hnp : ¬ (env.p.d == 1 && env.p.pruneD1) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; rintro ⟨hd1, _⟩; omega
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.mem_append]
      left
      have hpa0 : env.p.a = 0 := (congrArg (·.a) hpEq).trans ha0Sl
      have hd4 := interior_degree_ge_four D (DeepSites_subset_interior D hw)
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd; simp only [hpa0,
        beq_false_of_ne (by decide : (0 : Nat) ≠ 1), Bool.false_eq_true, ↓reduceIte,
        show ¬ env.p.degCap < 4 by omega, Array.toList_map, List.mem_map]
      refine ⟨min (siteDegree D w) env.p.degCap - 4, by simp; omega, ?_⟩
      unfold onlineDeepVKeyOf; simp [hBrPos hIc w hw]
      have hdm : siteDegree D w = deepDssCount D w + 2 * deepBranchCount D w + deepDddCount D w :=
        (deep_dss_run_n2_n3_on_cover D hw).2.2.1
      have hcapW : 4 ≤ min (siteDegree D w) env.p.degCap := Nat.le_min.mpr ⟨hd4, hCap4⟩
      rw [hdm]; congr 1; omega
    exact intCore_mAlpha_ok_of_vert_mem hMode1 hSzOk hCap4 r e hTausSz hVerts hTauMem
      (fun w hw _ => hBrPos hIc w hw) v hv isXb0 hDss
  exact ⟨hExCore, hIcDddOpt_of_dddFs_perm hSlOk D fun hIc => by
    obtain ⟨r, _, hMem, _, _, _, hPerm, _, _⟩ := hExCore hIc
    exact ⟨r, hMem, hPerm⟩⟩

/-- **Literal `=` Corollary for ALL `fHi ≤ 1` Slices** (`d = 2`, `d = 3`, `a = 1`, and `d = 4, f ≤ 1`):
whenever `env.c.fHi ≤ 1`, `(dddFaces D).card ≤ 1`, so `List.Perm` implies exact `=`. -/
theorem perm_eq_of_card_le_one {α : Type} {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (hle : l₂.length ≤ 1) : l₁ = l₂ := by
  have hl1 : l₁.length ≤ 1 := hp.length_eq.le.trans hle
  cases l₁ with
  | nil => exact (hp.nil_eq).symm ▸ rfl
  | cons a as =>
    cases as with
    | nil =>
      cases l₂ with
      | nil => simp at hp
      | cons b bs =>
        cases bs with
        | nil => simpa using hp
        | cons _ _ => simp at hle
    | cons _ _ => simp at hl1

/-- **Direct `K4SliceParamBoundsA0.intCore_domain` / `K4A1ResidualSliceCutoffs.intCore_domain`
Adapter for ALL `fHi ≤ 1` `useIntCore = 1` Slices** (plugs directly into
`FlowDuality.Dispatch.k4A0ParamsAt_of_reduced` and `FlowDuality.OneCapExcision.K4A1ResidualSliceCutoffs`!). -/
theorem intCore_domain_eq_of_f_le_one
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hfHi1 : env.c.fHi ≤ 1)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries)
      CD.sCount CD.c2Count)
    (hFvLo : env.c.fLo ≤ (dddFaces D).card) (hFvHi : (dddFaces D).card ≤ env.c.fHi)
    (hDegMin : ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hDegMax : 0 < env.p.degDMax → ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax)
    (hC2Eq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.c.a = 0 → env.c.maxC2 = true → CD.c2Count = 1)
    (hShellEq : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      E.survivingShell.card = env.c.K)
    (hMaxD4B16 : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      env.p.maxD4 = 1 → D.B = 16 → singleEarCount D = 0 → 3 ≤ deepCount D →
      ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1)
    (hNotExcl : ∀ (_ : (materializeK4SliceCert env pi1 entries).useIntCore = true)
      (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
      (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
      coreTupleOfEuler D hd hEuler ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples)
    (hBrPos : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ v ∈ DeepSites D, 0 < deepBranchCount D v) :
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.map env.faceSlotOf =
          (dddFaces D).toList.map (onlineDddSlotOf D env) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0) r = true)) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ r ∈ intCoreItems env,
        r.dddFs.toList = (dddFaces D).toList.map (onlineDddFKeyOf D env)) := by
  have hM := (intCore_perm_and_dddOpt_of_shard_and_cover hcache hbi hdB hB hsi hinit hSlOk D hT hm30
    E CD hMatch hGuards hFvLo hFvHi hDegMin hDegMax hC2Eq hShellEq hMaxD4B16 hNotExcl hBrPos).1
  refine ⟨fun hIc => ?_, fun hIc => ?_⟩
  · obtain ⟨r, e, hMem, hFv, hNe, hV, _, hSlotP, hMt⟩ := hM hIc
    have hle1 : ((dddFaces D).toList.map (onlineDddSlotOf D env)).length ≤ 1 := by
      simp only [List.length_map, Finset.length_toList]; omega
    exact ⟨r, e, hMem, hFv, hNe, hV, perm_eq_of_card_le_one hSlotP hle1, hMt⟩
  · obtain ⟨r, _, hMem, _, _, _, hPerm, _, _⟩ := hM hIc
    have hle1 : ((dddFaces D).toList.map (onlineDddFKeyOf D env)).length ≤ 1 := by
      simp only [List.length_map, Finset.length_toList]; omega
    exact ⟨r, hMem, perm_eq_of_card_le_one hPerm hle1⟩

end MasterWire

end DiskCovering.N30.Lower.Residual.FlowDuality.IntCore
