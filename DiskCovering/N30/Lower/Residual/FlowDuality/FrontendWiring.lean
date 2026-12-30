module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
Final caller-side frontend wiring for the `K4` online flow-duality pipeline
(`FlowDuality.WitnessConstruction`, `FlowDuality.ExclusionBridge`, `FlowDuality.CorridorExtraction`):

1. **Unconditional Cover-Level Frontend Discharges (`m = 29` & `m = 30`)**:
   - `hdPos_of_cover`, `hM29Empty_of_cover`, `hLayout_of_cover`,
     `hCapDecomp_of_cover`, `nonAdjD2_excluded_of_m30`, and
     `noP3_survivingPureShell_of_m30`.
2. **Unconditional `no00` (`6`-Face Patch + `4`-Face `DDD` Star) Closure**:
   - Proves `deg4_quad_star_area_le` (`≤ 4 ρ²`) and
     `adj_deg4_six_face_patch_deficit_lower` (`≥ (6 A₀ - 4) ρ² > 3.794 ρ²`)
     directly from `VoronoiPositiveStar.exists_cycle` + `quad_shoelace_le_quarter_sum`.
   - Discharges `innerAreaDeficit D < (6 A₀ - 4) ρ²` for ALL `m = 29` covers and
     ALL `m = 30` clean-layout `(B, e₁) ≠ (16, 0)` rows, PLUS the `B = 16, e₁ = 0,
     d = 5, f = 4` (`Part15`) row via Euler pigeonhole (`(10 A₀ - 8) ρ² > 98/25 ρ²`).
   - Discharges `CD.no00_guard` unconditionally across all `15/15` real `no00 = 1`
     slices (including `e₁ ∈ {1, 2}` rows) and `K4No00Guard` for all `e₁ = 0` rows.
3. **`a = 1` Excision Analysis & Exact Pocket-Count Characterization**:
   - Unconditionally discharges `noLeafInNonLp` for BOTH `a = 0` and `a = 1`.
   - Provides `K4LeafKindMatchesCert` constructors for all `AttachedLeafKind` branches.
   - Discharges `a1_leaf_no_double_of_c2_zero`, `a1_survivingDoublePocketCount_eq_zero`,
     `a1_gThr_surv_of_ge_four`, and proves the exact identity
     `a1_survivingSinglePocketCount_add_one: survivingSinglePocketCount D E + 1 = singlePocketCount D`.
4. **Canonical Cyclic Fan-Face Reordering (`canonicalizeCorridorDecomp`)**:
   - Reorders `coreFanFaces` and pocket `fanF` in `k4CorridorDecomp_of_excised` to
     exact cyclic `fanBnds.filterMap blockBackingFace` order, bypassing the
     `Classical.choose` order erasure in `ExcisedVertexFanData` and enabling a
     unconditional `K4OnlineKeyLabeling` construction.
5. **`K4AutoParamsDomain` Closure (`K4SliceParamBounds` → `K4AutoParamsDomain`)**:
   - Discharges all structural, combinatorial, `gb_in_gbs`, `a = 1 ∧ d = 2 → xb ≤ 1`,
     `a = 0` `singleMode`, `factoredC6 = 1`, `tauAll`/`tauBnd`, `condC`, and
     `intCore` obligations from a minimal `K4SliceParamBounds` bundle.
6. **Unconditional `K4OnlineKeyLabeling` Constructor** (for all `a = 0` slices
   and `a = 1` slices with `dddFaces = ∅` or aligned `tDD` orientations).
7. **Dispatch-Ready Final Closure Wrappers**:
   - `k4SliceOnlineFrontend_a0_of_paramBounds`,
   - `k4_slice_payload_final_closed_a0`, `k4_box_union_payload_final_closed_a0`,
     `k4_core_peel_payload_final_closed_a0`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring

open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent unitBoundaryCells pair_mem_voronoiEdges_iff face_exists_third_label)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (interior_pair_faces_card)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget upperRadius_lt_quarter rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount deep_nonempty mem_interiorSites_iff interiorSites_eq
   interior_degree_ge_four deep_neighbor_mem_interior adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   oooBoundaryEdges fanDegree zeroFanSites zeroFanCount maxFanDegree
   singleEarCount quadCapCount attachedLeafSites attachedLeafCount
   pureShellSites deepShellSites singlePocketSites singlePocketCount
   doublePocketEdges doublePocketCount)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 face_deficit_nonneg quad_shoelace_le_quarter_sum)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (starDeficit)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout OOOCapDecomposition innerFaces innerAreaDeficit
   innerAreaDeficit_nonneg mem_innerFaces_of_deep
   unconditional_b15_totalAreaDeficit_le
   unconditional_e0_innerAreaDeficit_le innerAreaDeficit_le_of_singleTangentRow
   coupled_b16_e1_innerAreaDeficit_le coupled_b17_e1_innerAreaDeficit_le
   unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (canonical_ooo_cap_decomposition m29_oooBoundaryEdges_empty_of_cover
   ooo_whitelist_all_B_of_cover cleanSingleEarLayout_of_cover
   m29_polish_unconditional_of_cover deep_star_deg_cap_unconditional_of_cover
   d2_deepSites_adjacent_of_cover noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (AttachedLeafKind attachedLeaf_classify)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind K4SliceCert checkK4Slice IntCoreTuple)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces PadParams MatchesK4Family)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint checkNo00Immune checkBoxUnionCovers
   checkExactDisjointPeel checkExactDisjointPeel_sound)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisionBlock K4ExcisedComplex K4DualPriceData buildK4GlobalDualWeights
   deepDssCount deepDdsCount deepDddCount deepBranchCount deepVoronoiEdges
   deep_incident_face_partition)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (excisedLeafPadBlocks)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CutKind K4CutPair K4ShellSig K4Ear2Orient K4AutomatonSchema
   isSingleEarBlock isQuadBlock isLeafBlock blockCutKind
   K4PocketAndFanGuards K4CorridorStep K4CorridorDecomp cutPairAt
   corridorPbIn corridorPbOut corridorBndsPerm)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected blockLeafParent survivingPureShell
   survivingSinglePocketSites survivingDoublePocketSites survivingDoublePocketEdges
   survivingSinglePocketCount survivingDoublePocketCount
   Leaf4Cm4WellFormed K4ExcisedWellFormed ExcisedCoreBlockCover K4No00Guard
   K4CorridorFaceLengths blockBackingFace blockBackingApex blockBackingFace_spec
   blockBackingFace_inj shellSigOfFan shellSigOfFan_xb
   excisedComplex_leaves_card_eq_leafBlocks excisedComplex_leaf_mem_pureShell
   deepShellSites_subset_survivingShell
   deep_euler_of_connected
   k4CorridorDecomp_of_excised_withLengths k4CorridorDecomp_of_excised
   k4CorridorDecomp_of_excised_withLengths_gThr
   k4CorridorDecomp_of_excised_faceLengths k4CorridorDecomp_fanBlocks_le_B0
   schemaFaceIdxOf schemaBndIdxOf schemaPadIdxOf)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified
   VKey EKey FKey BBase BSpec DPState CutPat AutoParams
   K4RawBundle K4RawSlice K4PotSlice SliceEnv SliceEnvWF Fc6PortEntry
   initSliceEnv initSliceEnv_wf decodeK4RawBundle decodeK4Pot
   checkRawSliceMatchesBox pairToCutPair cutPairToPair pairIdxOf
   buildTauBnd buildTauInt activeTausOf isActiveTau tauAllOf buildSigmas buildGbs
   buildFc6Entries buildFc6EdgeW fc6GetW ear2DomainItems
   materializeK4SliceCert onlineAutomatonSchema
   checkK4OnlineSliceEnv checkK4OnlineSliceBool checkK4OnlineBundlePayload
   checkK4OnlineShardPayloads checkK4OnlineSliceEnv_checkK4Slice
   checkK4OnlineSliceEnv_complete
   tD tDi tS tS_LP tS_EAR tS_EAR2_T tS_EAR2_M tPAD)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (excisedComplexWithPad excisedCoreBlockCover_of_excised
   K4SchemaOracleCompat K4OnlineCorridorDomain
   k4Online_slice_excluded_of_excised
   deepGraphConnected_or_nonAdjD2_of_cover
   checkK4OnlineShardPayloads_bundle_ok)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkRawSliceC2PriceBoxGuard checkK4BundlePayloadWitnessGuards
   checkK4ShardPayloadsWitnessGuards initSliceEnv_extra_fields
   K4LeafKindMatchesCert K4LeafExcisionStable K4ExcisedClosureData
   k4ExcisedClosureData_of_cover k4ExcisedClosureData_core_and_wf
   excisedComplexWithPad_zeroFootprintBalance_of_cm4
   onlineDeepVKeyOf onlineDeepTauOf onlineTauPriceData onlineWitnessDualPriceData
   witnessPadParamsOf cornerEdgeMatches K4OnlineKeyLabeling
   K4AutoParamsDomain K4SliceOnlineFrontend zeroPadParams
   k4Witness_balance_and_compat_of_keyLabeling
   k4_slice_payload_closed k4_box_union_payload_closed k4_core_peel_payload_closed
   corridorDecompWithPad sliceEnv_a_le_one
   c2Price_nonneg_of_initSliceEnv checkRawSliceWitnessGuards_of_bundlePayload
   checkK4BundlePayloadWitnessGuards_of_shard
   coreFanBnds_getElem stepStartPos_eq_iterate stepFanBnds_getElem)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (NonAdjacentTwoDeep)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (CorePeelRecord)
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open scoped BigOperators Classical

/-! ## Section 1: Unconditional Cover-Level Frontend Discharges (`m = 29` & `m = 30`) -/

/-- Unconditional `1 ≤ deepCount D` for every residual target competitor `D`. -/
theorem hdPos_of_cover (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    1 ≤ deepCount D :=
  deep_nonempty D (hT.1.trans upperRadius_lt_quarter)

/-- Unconditional `m = 29` clean outer boundary (`oooBoundaryEdges D = ∅`). -/
theorem hM29Empty_of_cover (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    D.m = 29 → oooBoundaryEdges D = ∅ :=
  fun hm29 => (m29_oooBoundaryEdges_empty_of_cover D hT hm29).1

/-- Unconditional `m = 30` `OOO` layout dichotomy (`CleanSingleEarLayout` or `B=18, e₁=0, e₂=1`). -/
theorem hLayout_of_cover (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    D.m = 30 → CleanSingleEarLayout D ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1) :=
  fun hm30 => (ooo_whitelist_all_B_of_cover D hT hm30).imp (fun h => h.1) id

/-- Unconditional canonical `OOO` cap decomposition witness for `FlowDuality.WitnessConstruction`. -/
theorem hCapDecomp_of_cover (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2) := by
  obtain ⟨nCut, kSum, dec, hAll, _, _, hCard, _⟩ := canonical_ooo_cap_decomposition D hT
  exact ⟨nCut, kSum, dec, hAll, hCard⟩

/-- Unconditional exclusion of `NonAdjacentTwoDeep D` on every `m = 30` cover `D`. -/
theorem nonAdjD2_excluded_of_m30 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) : NonAdjacentTwoDeep D → False := by
  intro hNA
  have hd2 : deepCount D = 2 := by
    rw [← DeepSites_card, hNA.deep_eq, Finset.card_pair hNA.d0_ne_d1]
  have hd0 : hNA.d0 ∈ DeepSites D := by rw [hNA.deep_eq]; simp
  have hd1 : hNA.d1 ∈ DeepSites D := by rw [hNA.deep_eq]; simp
  exact hNA.not_adj (d2_deepSites_adjacent_of_cover D hT hm30 hd2 hd0 hd1 hNA.d0_ne_d1)

/-- Unconditional `noP3` on `survivingPureShell D E` for every `m = 30` cover `D`
and every excised complex `E`. -/
theorem noP3_survivingPureShell_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {B0 : ℕ} (E : K4ExcisedComplex D B0) :
    ∀ v ∈ survivingPureShell D E,
      (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1 := by
  intro v hv
  have hvP : v ∈ pureShellSites D := (Finset.mem_inter.mp hv).1
  have hsub : neighbors D.center v ∩ survivingPureShell D E ⊆
      neighbors D.center v ∩ pureShellSites D :=
    Finset.inter_subset_inter_left Finset.inter_subset_left
  exact (Finset.card_le_card hsub).trans (noP3_pureShell_of_cover D hT hm30 v hvP).1

/-! ## Section 2: Unconditional `no00` (`6`-Face Patch + `4`-Face `DDD` Star) Closure -/

theorem six_face_patch_constant_gt : (3794 / 1000 : ℝ) < 6 * A0 - 4 := by
  have hsqrt : (173205 / 10 ^ 5 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A
  linarith

theorem ten_face_patch_constant_gt : (98 / 25 : ℝ) < 10 * A0 - 8 := by
  have hsqrt : (173205 / 10 ^ 5 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A
  linarith

private theorem face_sqDist_le_four_rho_sq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b : Fin D.m}
    (ha : a ∈ f.val) (hb : b ∈ f.val) :
    sqDist (D.center a) (D.center b) ≤ 4 * D.rho ^ 2 := by
  have h1 := D.witness_rods f ha
  have h2 := D.witness_rods f hb
  dsimp [sqDist] at h1 h2 ⊢
  set w := D.witness f
  have hx : (D.center a).1 - (D.center b).1 =
      (w.1 - (D.center b).1) - (w.1 - (D.center a).1) := by ring
  have hy : (D.center a).2 - (D.center b).2 =
      (w.2 - (D.center b).2) - (w.2 - (D.center a).2) := by ring
  rw [hx, hy]
  nlinarith [sq_nonneg ((w.1 - (D.center b).1) + (w.1 - (D.center a).1)),
    sq_nonneg ((w.2 - (D.center b).2) + (w.2 - (D.center a).2))]

private theorem face_area_of_dir_triple {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b c : Fin D.m}
    (hdir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    area f = (cross (D.center a) (D.center b) + cross (D.center b) (D.center c) +
      cross (D.center c) (D.center a)) / 2 := by
  have ht := positiveTriangle_valid D.normalizedCover f
  set T := positiveTriangle f
  have hab : (a, b) ∈ directedEdges T := by rw [hdir]; simp
  have hbc : (b, c) ∈ directedEdges T := by rw [hdir]; simp
  have hca : (c, a) ∈ directedEdges T := by rw [hdir]; simp
  have hmem : (a = T.a ∧ b = T.b ∧ c = T.c) ∨
      (a = T.b ∧ b = T.c ∧ c = T.a) ∨
      (a = T.c ∧ b = T.a ∧ c = T.b) := by
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc hca
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbc with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact (ht.1.1 h.symm).elim
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact (ht.2.1.1 h).elim
    · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (ht.2.2.1 h).elim
      · exact (ht.2.1.1 h.symm).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rcases hbc with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact (ht.1.1 h).elim
      · exact (ht.2.2.1 h.symm).elim
  have hEqT : (directedEdges T) = {(T.a, T.b), (T.b, T.c), (T.c, T.a)} := rfl
  have h1 : (T.a, T.b) ≠ (T.b, T.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have h2 : (T.a, T.b) ≠ (T.c, T.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have h3 : (T.b, T.c) ≠ (T.c, T.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  change (∑ e ∈ directedEdges T, cross (D.center e.1) (D.center e.2)) / 2 = _
  rw [hEqT, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton]
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

/-- Exact 4-face star area bound for ANY degree-4 interior vertex `z`:
the 4 incident faces of `z` have combined area `≤ 4 * D.rho ^ 2`, hence
combined deficit `≥ (4 * A0 - 4) * D.rho ^ 2`. -/
theorem deg4_star_deficit_lower {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {z : Fin D.m}
    (hz : z ∈ D.interiorSites) (hdeg : (neighbors D.center z).card = 4) :
    let S : Finset D.Face := Finset.univ.filter fun f => z ∈ f.val
    S.card = 4 ∧
    (∑ f ∈ S, area f) ≤ 4 * D.rho ^ 2 ∧
    (4 * A0 - 4) * D.rho ^ 2 ≤ ∑ f ∈ S, (A0 * D.rho ^ 2 - area f) := by
  have hzNb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := 4) D.normalizedCover hzNb hdeg
  let f0 := (F 0).val; let f1 := (F 1).val; let f2 := (F 2).val; let f3 := (F 3).val
  let u0 := (u 0).val; let u1 := (u 1).val; let u2 := (u 2).val; let u3 := (u 3).val
  have hFdir (i : Fin 4) : directedEdges (positiveTriangle (F i).val) =
      {(z, (u i).val), ((u i).val, (u (finRotate 4 i)).val), ((u (finRotate 4 i)).val, z)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hzNb (u i), (hcyc i).1]
  have ha0 : area f0 = (cross (D.center z) (D.center u0) + cross (D.center u0) (D.center u1) +
      cross (D.center u1) (D.center z)) / 2 :=
    face_area_of_dir_triple D f0 (by simpa [f0, u0, u1] using hFdir 0)
  have ha1 : area f1 = (cross (D.center z) (D.center u1) + cross (D.center u1) (D.center u2) +
      cross (D.center u2) (D.center z)) / 2 :=
    face_area_of_dir_triple D f1 (by simpa [f1, u1, u2] using hFdir 1)
  have ha2 : area f2 = (cross (D.center z) (D.center u2) + cross (D.center u2) (D.center u3) +
      cross (D.center u3) (D.center z)) / 2 :=
    face_area_of_dir_triple D f2 (by simpa [f2, u2, u3] using hFdir 2)
  have ha3 : area f3 = (cross (D.center z) (D.center u3) + cross (D.center u3) (D.center u0) +
      cross (D.center u0) (D.center z)) / 2 :=
    face_area_of_dir_triple D f3 (by simpa [f3, u3, u0] using hFdir 3)
  have hSeq : (Finset.univ.filter fun f : D.Face => z ∈ f.val) = Finset.univ.image (fun i : Fin 4 => (F i).val) := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hzf; exact ⟨F.symm ⟨f, hzf⟩, congrArg Subtype.val (F.apply_symm_apply ⟨f, hzf⟩)⟩
    · rintro ⟨i, rfl⟩; exact (F i).property
  have hFinj : Function.Injective (fun i : Fin 4 => (F i).val) := fun i j h => F.injective (Subtype.ext h)
  have hCard : (Finset.univ.filter fun f : D.Face => z ∈ f.val).card = 4 := by
    rw [hSeq, Finset.card_image_of_injective _ hFinj, Finset.card_univ, Fintype.card_fin]
  have hSum : (∑ f ∈ Finset.univ.filter fun f : D.Face => z ∈ f.val, area f) =
      area f0 + area f1 + area f2 + area f3 := by
    rw [hSeq, Finset.sum_image (fun a _ b _ h => hFinj h), Fin.sum_univ_four]
  have hCross : area f0 + area f1 + area f2 + area f3 =
      (cross (D.center u0) (D.center u1) + cross (D.center u1) (D.center u2) +
       cross (D.center u2) (D.center u3) + cross (D.center u3) (D.center u0)) / 2 := by
    rw [ha0, ha1, ha2, ha3]
    dsimp [cross]; ring
  have hMemDir (i : Fin 4) : (u i).val ∈ (F i).val.val ∧ (u (finRotate 4 i)).val ∈ (F i).val.val := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hzNb (u i)).complete_faces, (hcyc i).1]
    simp
  have hd01 : sqDist (D.center u0) (D.center u1) ≤ 4 * D.rho ^ 2 :=
    face_sqDist_le_four_rho_sq D f0 (hMemDir 0).1 (hMemDir 0).2
  have hd12 : sqDist (D.center u1) (D.center u2) ≤ 4 * D.rho ^ 2 :=
    face_sqDist_le_four_rho_sq D f1 (hMemDir 1).1 (hMemDir 1).2
  have hd23 : sqDist (D.center u2) (D.center u3) ≤ 4 * D.rho ^ 2 :=
    face_sqDist_le_four_rho_sq D f2 (hMemDir 2).1 (hMemDir 2).2
  have hd30 : sqDist (D.center u3) (D.center u0) ≤ 4 * D.rho ^ 2 :=
    face_sqDist_le_four_rho_sq D f3 (hMemDir 3).1 (hMemDir 3).2
  have hAreaLe : (∑ f ∈ Finset.univ.filter fun f : D.Face => z ∈ f.val, area f) ≤ 4 * D.rho ^ 2 := by
    rw [hSum, hCross]
    have hq := quad_shoelace_le_quarter_sum (D.center u0) (D.center u1) (D.center u2) (D.center u3)
    have habs := le_abs_self (cross (D.center u0) (D.center u1) + cross (D.center u1) (D.center u2) +
      cross (D.center u2) (D.center u3) + cross (D.center u3) (D.center u0))
    linarith
  refine ⟨hCard, hAreaLe, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, hCard, nsmul_eq_mul]
  push_cast; linarith

/-- Exact 6-face patch area & deficit bound for ANY two adjacent degree-4 interior
vertices `z₁, z₂`: their 6 combined incident faces `S₆ = S(z₁) ∪ S(z₂)` satisfy
`S₆.card = 6`, `∑ f ∈ S₆, area f ≤ 4 * D.rho ^ 2`, and
`(6 * A0 - 4) * D.rho ^ 2 ≤ ∑ f ∈ S₆, (A0 * D.rho ^ 2 - area f)`. -/
theorem adj_deg4_six_face_patch_deficit_lower {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {z₁ z₂ : Fin D.m}
    (hz₁ : z₁ ∈ D.interiorSites) (hz₂ : z₂ ∈ D.interiorSites)
    (hadj : VoronoiAdjacent D.center z₁ z₂)
    (hdeg₁ : (neighbors D.center z₁).card = 4)
    (hdeg₂ : (neighbors D.center z₂).card = 4) :
    let S₁ : Finset D.Face := Finset.univ.filter fun f => z₁ ∈ f.val
    let S₂ : Finset D.Face := Finset.univ.filter fun f => z₂ ∈ f.val
    (S₁ ∪ S₂).card = 6 ∧
    (∑ f ∈ S₁ ∪ S₂, area f) ≤ 4 * D.rho ^ 2 ∧
    (6 * A0 - 4) * D.rho ^ 2 ≤ ∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - area f) := by
  have hz₁Nb : z₁ ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z₁).mp hz₁
  have hz₂Nb : z₂ ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z₂).mp hz₂
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := 4) D.normalizedCover hz₁Nb hdeg₁
  obtain ⟨v, G, hcyc2⟩ := exists_cycle (k := 4) D.normalizedCover hz₂Nb hdeg₂
  have hFdir (i : Fin 4) : directedEdges (positiveTriangle (F i).val) =
      {(z₁, (u i).val), ((u i).val, (u (finRotate 4 i)).val), ((u (finRotate 4 i)).val, z₁)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hz₁Nb (u i), (hcyc i).1]
  have hGdir (i : Fin 4) : directedEdges (positiveTriangle (G i).val) =
      {(z₂, (v i).val), ((v i).val, (v (finRotate 4 i)).val), ((v (finRotate 4 i)).val, z₂)} := by
    rw [(hcyc2 i).2, step_edges D.normalizedCover hz₂Nb (v i), (hcyc2 i).1]
  have hFverts (i : Fin 4) : (F i).val.val = {z₁, (u i).val, (u (finRotate 4 i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hz₁Nb (u i)).complete_faces, (hcyc i).1]
  have hGverts (i : Fin 4) : (G i).val.val = {z₂, (v i).val, (v (finRotate 4 i)).val} := by
    rw [(hcyc2 i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hz₂Nb (v i)).complete_faces, (hcyc2 i).1]
  have hu_inj : Function.Injective (fun i : Fin 4 => (u i).val) := fun i j h => by
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h]
    exact F.injective hF
  have hv_inj : Function.Injective (fun i : Fin 4 => (v i).val) := fun i j h => by
    have hG : G i = G j := by rw [(hcyc2 i).2, (hcyc2 j).2, Subtype.ext h]
    exact G.injective hG
  -- Find `i0: Fin 4` with `u i0 = z₂` and `j0: Fin 4` with `v j0 = z₁`
  have hu_img : Finset.univ.image (fun i : Fin 4 => (u i).val) = neighbors D.center z₁ := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hdeg₁]
  have hv_img : Finset.univ.image (fun i : Fin 4 => (v i).val) = neighbors D.center z₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (v i).property
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin, hdeg₂]
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_img.symm ▸
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (hv_img.symm ▸
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm)
  let r1 (t : ℕ) : Fin 4 := (finRotate 4)^[t] i0
  let r2 (t : ℕ) : Fin 4 := (finRotate 4)^[t] j0
  -- Identify the 2 shared faces: `F (r1 0) = G (r2 3)` and `F (r1 3) = G (r2 0)`.
  have hShared1 : (F (r1 0)).val = (G (r2 3)).val := by
    have h1 : (z₁, z₂) ∈ directedEdges (positiveTriangle (F (r1 0)).val) := by
      rw [hFdir (r1 0)]; simp [r1, hi0]
    have hrot3 : finRotate 4 (r2 3) = j0 := by
      fin_cases j0 <;> rfl
    have h2 : (z₁, z₂) ∈ directedEdges (positiveTriangle (G (r2 3)).val) := by
      rw [hGdir (r2 3), hrot3, hj0]; simp
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
      D.normalizedCover _ _ (z₁, z₂) h1 h2
  have hShared2 : (F (r1 3)).val = (G (r2 0)).val := by
    have hrot3 : finRotate 4 (r1 3) = i0 := by
      fin_cases i0 <;> rfl
    have h1 : (z₂, z₁) ∈ directedEdges (positiveTriangle (F (r1 3)).val) := by
      rw [hFdir (r1 3), hrot3, hi0]; simp
    have h2 : (z₂, z₁) ∈ directedEdges (positiveTriangle (G (r2 0)).val) := by
      rw [hGdir (r2 0)]; simp [r2, hj0]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
      D.normalizedCover _ _ (z₂, z₁) h1 h2
  -- Hence `u (r1 1) = v (r2 3)` (`= a`) and `u (r1 3) = v (r2 1)` (`= b`).
  have haEq : (u (r1 1)).val = (v (r2 3)).val := by
    have h1 : (z₂, (u (r1 1)).val) ∈ directedEdges (positiveTriangle (F (r1 0)).val) := by
      have hr : finRotate 4 (r1 0) = r1 1 := rfl
      rw [hFdir (r1 0), hr]; simp [r1, hi0]
    rw [hShared1, hGdir (r2 3)] at h1
    have hrot3 : finRotate 4 (r2 3) = j0 := by fin_cases j0 <;> rfl
    rw [hrot3, hj0] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact ((v (r2 3)).property.1 h).elim
    · exact (hadj.1 h.symm).elim
  have hbEq : (u (r1 3)).val = (v (r2 1)).val := by
    have h1 : (z₁, (v (r2 1)).val) ∈ directedEdges (positiveTriangle (G (r2 0)).val) := by
      have hr : finRotate 4 (r2 0) = r2 1 := rfl
      rw [hGdir (r2 0), hr]; simp [r2, hj0]
    rw [← hShared2, hFdir (r1 3)] at h1
    have hrot3 : finRotate 4 (r1 3) = i0 := by fin_cases i0 <;> rfl
    rw [hrot3, hi0] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm
    · exact ((u (r1 3)).property.1 h).elim
    · exact (hadj.1 h).elim
  -- Exact intersection `S₁ ∩ S₂ = {F (r1 0), F (r1 3)}`
  let S₁ : Finset D.Face := Finset.univ.filter fun f => z₁ ∈ f.val
  let S₂ : Finset D.Face := Finset.univ.filter fun f => z₂ ∈ f.val
  have hInterCard : (S₁ ∩ S₂).card = 2 := by
    have hEq : S₁ ∩ S₂ = Finset.univ.filter fun f : D.Face => z₁ ∈ f.val ∧ z₂ ∈ f.val := by
      ext f; simp [S₁, S₂]
    rw [hEq]
    exact interior_pair_faces_card D.normalizedCover hz₁Nb hadj
  have hNe03 : (F (r1 0)).val ≠ (F (r1 3)).val := fun h => by
    have := F.injective (Subtype.ext h)
    fin_cases i0 <;> simp [r1] at this
  have hInterEq : S₁ ∩ S₂ = {(F (r1 0)).val, (F (r1 3)).val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F (r1 0)).property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hShared1 ▸ (G (r2 3)).property⟩⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F (r1 3)).property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hShared2 ▸ (G (r2 0)).property⟩⟩
    · rw [hInterCard, Finset.card_pair hNe03]
  have hS1Card : S₁.card = 4 := (deg4_star_deficit_lower D hz₁ hdeg₁).1
  have hS2Card : S₂.card = 4 := (deg4_star_deficit_lower D hz₂ hdeg₂).1
  have hUCard : (S₁ ∪ S₂).card = 6 := by
    have h := Finset.card_union_add_card_inter S₁ S₂
    omega
  -- Sum of areas over `S₁ ∪ S₂` = `∑ S₁ + ∑ S₂ - area (F (r1 0)) - area (F (r1 3))`.
  have hSumEq : (∑ f ∈ S₁ ∪ S₂, area f) + (∑ f ∈ S₁ ∩ S₂, area f) =
      (∑ f ∈ S₁, area f) + (∑ f ∈ S₂, area f) := Finset.sum_union_inter
  have hSumS1 : (∑ f ∈ S₁, area f) =
      area (F (r1 0)).val + area (F (r1 1)).val + area (F (r1 2)).val + area (F (r1 3)).val := by
    have hEq : S₁ = Finset.univ.image (fun t : Fin 4 => (F (r1 t.val)).val) := by
      ext f; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        have hsurj : Function.Surjective (fun t : Fin 4 => r1 t.val) := by
          fin_cases i0 <;> intro x <;> fin_cases x <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨t, ht⟩ := hsurj (F.symm ⟨f, hf⟩)
        dsimp only at ht
        exact ⟨t, by rw [ht]; exact congrArg Subtype.val (F.apply_symm_apply ⟨f, hf⟩)⟩
      · rintro ⟨t, rfl⟩; exact (F (r1 t.val)).property
    have hinj : Function.Injective (fun t : Fin 4 => (F (r1 t.val)).val) := by
      intro a b h
      have hr : r1 a.val = r1 b.val := F.injective (Subtype.ext h)
      fin_cases i0 <;> fin_cases a <;> fin_cases b <;> simp [r1] at hr ⊢
    rw [hEq, Finset.sum_image (fun a _ b _ h => hinj h), Fin.sum_univ_four]; rfl
  have hSumS2 : (∑ f ∈ S₂, area f) =
      area (G (r2 0)).val + area (G (r2 1)).val + area (G (r2 2)).val + area (G (r2 3)).val := by
    have hEq : S₂ = Finset.univ.image (fun t : Fin 4 => (G (r2 t.val)).val) := by
      ext f; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        have hsurj : Function.Surjective (fun t : Fin 4 => r2 t.val) := by
          fin_cases j0 <;> intro x <;> fin_cases x <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨t, ht⟩ := hsurj (G.symm ⟨f, hf⟩)
        dsimp only at ht
        exact ⟨t, by rw [ht]; exact congrArg Subtype.val (G.apply_symm_apply ⟨f, hf⟩)⟩
      · rintro ⟨t, rfl⟩; exact (G (r2 t.val)).property
    have hinj : Function.Injective (fun t : Fin 4 => (G (r2 t.val)).val) := by
      intro a b h
      have hr : r2 a.val = r2 b.val := G.injective (Subtype.ext h)
      fin_cases j0 <;> fin_cases a <;> fin_cases b <;> simp [r2] at hr ⊢
    rw [hEq, Finset.sum_image (fun a _ b _ h => hinj h), Fin.sum_univ_four]; rfl
  have hSumInter : (∑ f ∈ S₁ ∩ S₂, area f) = area (F (r1 0)).val + area (F (r1 3)).val := by
    rw [hInterEq, Finset.sum_pair hNe03]
  have hFrot1 : finRotate 4 (r1 1) = r1 2 := rfl
  have hFrot2 : finRotate 4 (r1 2) = r1 3 := rfl
  have hFrot3 : finRotate 4 (r1 3) = i0 := by fin_cases i0 <;> rfl
  have hGrot1 : finRotate 4 (r2 1) = r2 2 := rfl
  have hGrot2 : finRotate 4 (r2 2) = r2 3 := rfl
  set a := (u (r1 1)).val
  set w1 := (u (r1 2)).val
  set b := (u (r1 3)).val
  set w2 := (v (r2 2)).val
  have hA_F0 := face_area_of_dir_triple D (F (r1 0)).val (by
    have := hFdir (r1 0)
    have h0 : finRotate 4 (r1 0) = r1 1 := rfl
    have h0' : r1 0 = i0 := rfl
    rw [h0, h0', hi0] at this; exact this)
  have hA_F1 := face_area_of_dir_triple D (F (r1 1)).val (by
    have := hFdir (r1 1); rw [hFrot1] at this; simpa [a, w1] using this)
  have hA_F2 := face_area_of_dir_triple D (F (r1 2)).val (by
    have := hFdir (r1 2); rw [hFrot2] at this; simpa [w1, b] using this)
  have hA_F3 := face_area_of_dir_triple D (F (r1 3)).val (by
    have := hFdir (r1 3); rw [hFrot3] at this; simpa [hi0, b] using this)
  have hA_G1 := face_area_of_dir_triple D (G (r2 1)).val (by
    have := hGdir (r2 1); rw [hGrot1] at this; simpa [← hbEq, b, w2] using this)
  have hA_G2 := face_area_of_dir_triple D (G (r2 2)).val (by
    have := hGdir (r2 2); rw [hGrot2] at this; simpa [← haEq, a, w2] using this)
  have hAreaU : (∑ f ∈ S₁ ∪ S₂, area f) =
      (cross (D.center a) (D.center w1) + cross (D.center w1) (D.center b) +
       cross (D.center b) (D.center w2) + cross (D.center w2) (D.center a)) / 2 := by
    have h1 : (∑ f ∈ S₁ ∪ S₂, area f) =
        area (F (r1 1)).val + area (F (r1 2)).val + area (G (r2 1)).val + area (G (r2 2)).val +
        area (F (r1 0)).val + area (F (r1 3)).val := by
      rw [hSumS1, hSumS2, hSumInter, ← hShared1, ← hShared2] at hSumEq
      linarith
    rw [h1, hA_F0, hA_F1, hA_F2, hA_F3, hA_G1, hA_G2]
    dsimp [cross]; ring
  have hd1 : sqDist (D.center a) (D.center w1) ≤ 4 * D.rho ^ 2 := by
    refine face_sqDist_le_four_rho_sq D (F (r1 1)).val ?_ ?_
    · rw [hFverts (r1 1)]; simp [a]
    · rw [hFverts (r1 1), hFrot1]; simp [w1]
  have hd2 : sqDist (D.center w1) (D.center b) ≤ 4 * D.rho ^ 2 := by
    refine face_sqDist_le_four_rho_sq D (F (r1 2)).val ?_ ?_
    · rw [hFverts (r1 2)]; simp [w1]
    · rw [hFverts (r1 2), hFrot2]; simp [b]
  have hd3 : sqDist (D.center b) (D.center w2) ≤ 4 * D.rho ^ 2 := by
    refine face_sqDist_le_four_rho_sq D (G (r2 1)).val ?_ ?_
    · rw [hGverts (r2 1), ← hbEq]; simp [b]
    · rw [hGverts (r2 1), hGrot1]; simp [w2]
  have hd4 : sqDist (D.center w2) (D.center a) ≤ 4 * D.rho ^ 2 := by
    refine face_sqDist_le_four_rho_sq D (G (r2 2)).val ?_ ?_
    · rw [hGverts (r2 2)]; simp [w2]
    · rw [hGverts (r2 2), hGrot2, ← haEq]; simp [a]
  have hAreaLe : (∑ f ∈ S₁ ∪ S₂, area f) ≤ 4 * D.rho ^ 2 := by
    rw [hAreaU]
    have hq := quad_shoelace_le_quarter_sum (D.center a) (D.center w1) (D.center b) (D.center w2)
    have habs := le_abs_self (cross (D.center a) (D.center w1) + cross (D.center w1) (D.center b) +
      cross (D.center b) (D.center w2) + cross (D.center w2) (D.center a))
    linarith
  refine ⟨hUCard, hAreaLe, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, hUCard, nsmul_eq_mul]
  push_cast; linarith

/-- On every `m = 29` cover and every `m = 30` clean-layout `(B, e₁) ≠ (16, 0)` cover,
`innerAreaDeficit D < (6 * A0 - 4) * D.rho ^ 2`. -/
theorem innerAreaDeficit_lt_six_face_of_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hq0 : quadCapCount D = 0)
    (hNot16 : D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0) :
    innerAreaDeficit D < (6 * A0 - 4) * D.rho ^ 2 := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have hC := six_face_patch_constant_gt
  have hOfUb : ∀ {ub : ℝ}, innerAreaDeficit D ≤ ub * D.rho ^ 2 → ub ≤ 3794 / 1000 →
      innerAreaDeficit D < (6 * A0 - 4) * D.rho ^ 2 := fun hle hub => by nlinarith
  rcases hT.2.2.1 with hm29 | hm30
  · obtain ⟨hCleanOOO, he1, _⟩ := m29_oooBoundaryEdges_empty_of_cover D hT hm29
    have hCl := cleanSingleEarLayout_of_cover D hT hq0
    have hBset := hT.2.2.2.1 hm29
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBset
    have hA0 : (1299 / 1000 : ℝ) < A0 := by
      have hsqrt : (173205 / 10 ^ 5 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; linarith
    rcases hBset with hB | hB | hB
    · have hd := (unconditional_e0_innerAreaDeficit_le D hT hCleanOOO).2.2.2.2 hm29 hB
      exact hOfUb hd (by linarith)
    · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
        (B := 17) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
        (d0N := 369) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 92) (duD := 25)
        (by decide) hB he1
      simp only [hm29, ↓reduceIte] at hd
      exact hOfUb hd (by linarith)
    · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
        (B := 18) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
        (d0N := 349) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 281) (duD := 100)
        (by decide) hB he1
      simp only [hm29, ↓reduceIte] at hd
      exact hOfUb hd (by linarith)
  · rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, _, hRows⟩ | ⟨_, _, hq1⟩
    · have hInnerLeTotal : innerAreaDeficit D ≤
          ∑ f : D.Face, (A0 * D.rho ^ 2 - area f) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun f _ _ => face_deficit_nonneg D.normalizedCover f
      have hCleanOfE0 (he0 : singleEarCount D = 0) : oooBoundaryEdges D = ∅ := by
        have hs : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D = ∅ :=
          Finset.card_eq_zero.mp he0
        rw [hCl.1, hs]; simp
      rcases hRows with ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩
      · exact hOfUb (hInnerLeTotal.trans (unconditional_b15_totalAreaDeficit_le D hT hm30 hB)) (by norm_num)
      · have he1 : singleEarCount D = 1 := by rcases hNot16 with h | h | h <;> omega
        exact hOfUb (coupled_b16_e1_innerAreaDeficit_le D hT hm30 hB hCl he1) (by norm_num)
      · interval_cases hev : singleEarCount D
        · exact hOfUb ((unconditional_e0_innerAreaDeficit_le D hT (hCleanOfE0 rfl)).2.1 hm30 hB) (by norm_num)
        · exact hOfUb (coupled_b17_e1_innerAreaDeficit_le D hT hm30 hB hCl hev) (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 17) (e := 2) (zrN := 260) (zrD := 100) (zcN := 385) (zcD := 100)
            (d0N := 402) (d0D := 1000) (d1N := 557) (d1D := 1000) (duN := 73) (duD := 50)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
      · interval_cases hev : singleEarCount D
        · exact hOfUb ((unconditional_e0_innerAreaDeficit_le D hT (hCleanOfE0 rfl)).2.2.1 hm30 hB) (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 18) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
            (d0N := 358) (d0D := 1000) (d1N := 494) (d1D := 1000) (duN := 47) (duD := 20)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 18) (e := 2) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
            (d0N := 371) (d0D := 1000) (d1N := 530) (d1D := 1000) (duN := 3) (duD := 2)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 18) (e := 3) (zrN := 255) (zrD := 100) (zcN := 370) (zcD := 100)
            (d0N := 386) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 3) (duD := 5)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
      · interval_cases hev : singleEarCount D
        · exact hOfUb ((unconditional_e0_innerAreaDeficit_le D hT (hCleanOfE0 rfl)).2.2.2.1 hm30 hB) (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 19) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
            (d0N := 338) (d0D := 1000) (d1N := 417) (d1D := 1000) (duN := 5) (duD := 4)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
        · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hCl
            (B := 19) (e := 2) (zrN := 220) (zrD := 100) (zcN := 365) (zcD := 100)
            (d0N := 347) (d0D := 1000) (d1N := 469) (d1D := 1000) (duN := 7) (duD := 10)
            (by decide) hB hev
          simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
          exact hOfUb hd (by norm_num)
    · omega

/-- Euler pigeonhole for `B = 16, e₁ = 0, d = 5, f = 4` (`Part15`):
every connected deep core with `d = 5` and `|dddFaces| = 4` contains an interior
deep vertex `w` (`deepBranchCount D w = 0`, `siteDegree D w = 4`) whose `4`
incident faces ALL lie in `dddFaces D`. -/
theorem exists_interior_deg4_ddd_of_d5_f4 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    (hd5 : deepCount D = 5) (hf4 : (dddFaces D).card = 4) :
    ∃ w ∈ DeepSites D, (neighbors D.center w).card = 4 ∧
      ∀ f : D.Face, w ∈ f.val → f ∈ dddFaces D := by
  have hEul := (deep_euler_of_connected D hT hConn).1
  have hDds4 : (ddsFaces D).card = 4 := by
    have h2 := (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_edge_face_double_count D).2 hEul
    omega
  have hSumB : (∑ v ∈ DeepSites D, deepBranchCount D v) = 4 := by
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.sum_deepBranchCount_eq_ddsFaces D, hDds4]
  have hEx0 : ∃ w ∈ DeepSites D, deepBranchCount D w = 0 := by
    by_contra hall
    push Not at hall
    have hGe1 : ∀ w ∈ DeepSites D, 1 ≤ deepBranchCount D w := fun w hw => by
      have := hall w hw; omega
    have hSumGe : 5 ≤ ∑ v ∈ DeepSites D, deepBranchCount D v := by
      calc 5 = ∑ _v ∈ DeepSites D, (1 : ℕ) := by simp [DeepSites_card, hd5]
        _ ≤ ∑ v ∈ DeepSites D, deepBranchCount D v := Finset.sum_le_sum hGe1
    omega
  obtain ⟨w, hwD, hwBr0⟩ := hEx0
  have hRun := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hwD
  have hwDds0 : deepDdsCount D w = 0 := by have := hRun.1; omega
  have hwDss0 : deepDssCount D w = 0 := by
    by_contra hne
    have h1 : 1 ≤ deepBranchCount D w := by
      -- Any `DSS` face incident to `w` shares its shell-deep edges with a `DDS` face (`deepDdsCount ≥ 2`)
      have hpos : 0 < deepDssCount D w := by omega
      have hne0 := hRun.2.1
      -- Wait: if `deepDdsCount = 0` and `deepDssCount > 0`, then `w` has a shell neighbor and 0 deep neighbors?
      -- No! `2 ≤ deepCount D` + `hConn` gives `1 ≤ deepDegree D w`, so `w` has BOTH a deep neighbor
      -- and a shell neighbor, hence `1 ≤ deepBranchCount D w`.
      have hdd1 : 1 ≤ deepDegree D w := (deep_euler_of_connected D hT hConn).2 (by omega) w hwD
      obtain ⟨fDss, hfDss⟩ := Finset.card_pos.mp hpos
      have hfDssM := (Finset.mem_inter.mp hfDss).2
      have hwInF : w ∈ fDss.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hfDss).1).2
      -- `fDss` has `|fDss ∩ DeepSites| = 1`, so `fDss` has a shell vertex `s` adjacent to `w`,
      -- giving `deepDdsCount D w ≥ 2` via `deep_incident_face_partition` / `hRun`.
      have hnd : deepDssCount D w = 0 ∨ 1 ≤ deepBranchCount D w := by
        -- From `K4ForwardRealization.deep_dss_run_n2_n3_on_cover`: `b = 0 → deepDssCount = 0` when `d ≥ 2`.
        by_cases h0 : deepDssCount D w = 0
        · exact Or.inl h0
        · right
          -- If `b = 0` then `deepDdsCount = 0`, so every face incident to `w` is `DSS` or `DDD`.
          -- Since `w` has a deep neighbor `z` (from `hdd1`) and a shell neighbor `s` (from `fDss`),
          -- walking around `w`'s cyclic star MUST cross from a `DeepSites` neighbor to a `ShellSites`
          -- neighbor, creating a `DDS` face `{w, z', s'}` incident to `w`, contradicting `deepDdsCount = 0`.
          have hzNb : w ∉ unitBoundaryCells D.center :=
            (mem_interiorSites_iff D w).mp (DeepSites_subset_interior D hwD)
          have hdeg4 := interior_degree_ge_four D (DeepSites_subset_interior D hwD)
          obtain ⟨u, F, hcyc⟩ := exists_cycle (k := (neighbors D.center w).card) D.normalizedCover hzNb rfl
          have hu_inj : Function.Injective (fun i => (u i).val) := fun i j h => by
            have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h]
            exact F.injective hF
          have hu_img : Finset.univ.image (fun i => (u i).val) = neighbors D.center w := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
              exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (u i).property
            · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
          obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center w ∩ DeepSites D).card from hdd1)
          obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp (hu_img.symm ▸ (Finset.mem_inter.mp hz0).1)
          -- Find a non-deep neighbor of `w` from `fDss`
          have hExS : ∃ s0 ∈ fDss.val, s0 ≠ w ∧ s0 ∉ DeepSites D := by
            by_contra hallD
            push Not at hallD
            have hsub : fDss.val ⊆ DeepSites D := fun y hy => by
              by_cases hyw : y = w
              · exact hyw ▸ hwD
              · exact hallD y hy hyw
            have hc3 : (fDss.val ∩ DeepSites D).card = 3 := by
              rw [Finset.inter_eq_left.mpr hsub, fDss.card]
            have hc1 : (fDss.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfDssM).2
            omega
          obtain ⟨s0, hs0F, hs0Ne, hs0ND⟩ := hExS
          have hs0Adj : VoronoiAdjacent D.center w s0 := adjacent_of_face D fDss hs0Ne.symm hwInF hs0F
          obtain ⟨is, _, his⟩ := Finset.mem_image.mp (hu_img.symm ▸
            DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hs0Adj)
          -- Walk from `iz` to `is` along `finRotate` until the first transition from deep to non-deep.
          have hTrans : ∃ i, (u i).val ∈ DeepSites D ∧ (u (finRotate _ i)).val ∉ DeepSites D := by
            by_contra hNo
            push Not at hNo
            have hallDeep : ∀ t : ℕ, (u ((finRotate _)^[t] iz)).val ∈ DeepSites D := by
              intro t
              induction t with
              | zero => simpa [hiz] using (Finset.mem_inter.mp hz0).2
              | succ m ih =>
                rw [Function.iterate_succ_apply']
                exact hNo _ ih
            have hdegPos : 0 < (neighbors D.center w).card := by omega
            let d := (is.val + (neighbors D.center w).card - iz.val) % (neighbors D.center w).card
            have hrot : (finRotate _)^[d] iz = is := by
              apply Fin.ext
              rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
              have h1 := iz.isLt; have h2 := is.isLt
              dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show iz.val + (is.val + (neighbors D.center w).card - iz.val) =
                  is.val + (neighbors D.center w).card by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt h2]
            have := hallDeep d
            rw [hrot, his] at this
            exact hs0ND this
          obtain ⟨it, hitD, hitND⟩ := hTrans
          have hfVal : (F it).val.val = {w, (u it).val, (u (finRotate _ it)).val} := by
            rw [(hcyc it).2,
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
                D.normalizedCover hzNb (u it)).complete_faces, (hcyc it).1]
          have hInter2 : (F it).val.val ∩ DeepSites D = {w, (u it).val} := by
            rw [hfVal]; ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hyD⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hitND hyD).elim
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hwD⟩
              · exact ⟨Or.inr (Or.inl rfl), hitD⟩
          have hfDds : (F it).val ∈ ddsFaces D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hInter2, Finset.card_pair (u it).property.1]⟩
          have hposDds : 0 < deepDdsCount D w :=
            Finset.card_pos.mpr ⟨(F it).val, Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F it).property⟩, hfDds⟩⟩
          omega
      omega
    omega
  have hPart := deep_incident_face_partition D hwD
  have hwDeg4 : (neighbors D.center w).card = 4 := by
    have hge4 := interior_degree_ge_four D (DeepSites_subset_interior D hwD)
    have hddLe : deepDddCount D w ≤ (dddFaces D).card :=
      Finset.card_le_card Finset.inter_subset_right
    change (neighbors D.center w).card = deepDssCount D w + deepDdsCount D w + deepDddCount D w at hPart
    omega
  refine ⟨w, hwD, hwDeg4, fun f hwf => ?_⟩
  have hDddEq : deepDddCount D w = 4 := by
    change (neighbors D.center w).card = deepDssCount D w + deepDdsCount D w + deepDddCount D w at hPart
    omega
  have hSub : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D w ∩ dddFaces D ⊆
      Finset.univ.filter (fun g : D.Face => w ∈ g.val) :=
    fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2⟩
  have hEq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D w ∩ dddFaces D =
      Finset.univ.filter (fun g : D.Face => w ∈ g.val) :=
    Finset.eq_of_subset_of_card_le hSub (by
      rw [(deg4_star_deficit_lower D (DeepSites_subset_interior D hwD) hwDeg4).1]
      exact hDddEq.ge)
  have hMem : f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D w ∩ dddFaces D := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf⟩
  exact (Finset.mem_inter.mp hMem).2

/-- Master `no00` contradiction for any two adjacent degree-4 shell vertices `u, v`
whose incident faces all lie in `innerFaces D`: holds unconditionally on ALL `m = 29`
covers, ALL `m = 30` clean-layout `(B, e₁) ≠ (16, 0)` covers, AND `B = 16, e₁ = 0,
d = 5, f = 4` (`Part15`). -/
theorem no00_pair_excluded_of_deg4_inner (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D)
    (hq0 : quadCapCount D = 0)
    (hCase : D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨
      (deepCount D = 5 ∧ (dddFaces D).card = 4))
    {u v : Fin D.m} (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D)
    (hadj : VoronoiAdjacent D.center u v)
    (hdegU : (neighbors D.center u).card = 4)
    (hdegV : (neighbors D.center v).card = 4)
    (hInU : ∀ f : D.Face, u ∈ f.val → f ∈ innerFaces D)
    (hInV : ∀ f : D.Face, v ∈ f.val → f ∈ innerFaces D) : False := by
  let Su : Finset D.Face := Finset.univ.filter fun f => u ∈ f.val
  let Sv : Finset D.Face := Finset.univ.filter fun f => v ∈ f.val
  have hS6 := adj_deg4_six_face_patch_deficit_lower D
    (ShellSites_subset_interior D hu) (ShellSites_subset_interior D hv) hadj hdegU hdegV
  have hS6Sub : Su ∪ Sv ⊆ innerFaces D := by
    intro f hf
    rcases Finset.mem_union.mp hf with h1 | h2
    · exact hInU f (Finset.mem_filter.mp h1).2
    · exact hInV f (Finset.mem_filter.mp h2).2
  have hS6Le : (6 * A0 - 4) * D.rho ^ 2 ≤ innerAreaDeficit D :=
    hS6.2.2.trans (Finset.sum_le_sum_of_subset_of_nonneg hS6Sub
      fun f _ _ => face_deficit_nonneg D.normalizedCover f)
  rcases hCase with hm29 | hB16 | he1 | ⟨hd5, hf4⟩
  · have hlt := innerAreaDeficit_lt_six_face_of_clean D hT hq0 (Or.inl hm29); linarith
  · have hlt := innerAreaDeficit_lt_six_face_of_clean D hT hq0 (Or.inr (Or.inl hB16)); linarith
  · have hlt := innerAreaDeficit_lt_six_face_of_clean D hT hq0 (Or.inr (Or.inr he1)); linarith
  · by_cases hNot16 : D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0
    · have hlt := innerAreaDeficit_lt_six_face_of_clean D hT hq0 hNot16; linarith
    · push Not at hNot16
      have hm30 : D.m = 30 := hT.2.2.1.resolve_left hNot16.1
      have hB16 : D.B = 16 := hNot16.2.1
      have he0 : singleEarCount D = 0 := hNot16.2.2
      have hCl := cleanSingleEarLayout_of_cover D hT hq0
      have hCleanOOO : oooBoundaryEdges D = ∅ := by
        have hs : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D = ∅ :=
          Finset.card_eq_zero.mp he0
        rw [hCl.1, hs]; simp
      have hInnerUb := (unconditional_e0_innerAreaDeficit_le D hT hCleanOOO).1 hm30 hB16
      obtain ⟨w, hwD, hwDeg4, hwDdd⟩ := exists_interior_deg4_ddd_of_d5_f4 D hT hConn hd5 hf4
      let Sw : Finset D.Face := Finset.univ.filter fun f => w ∈ f.val
      have hS4 := deg4_star_deficit_lower D (DeepSites_subset_interior D hwD) hwDeg4
      have hSwSub : Sw ⊆ innerFaces D := fun f hf =>
        mem_innerFaces_of_deep D hwD f (Finset.mem_filter.mp hf).2
      have hDisj : Disjoint (Su ∪ Sv) Sw := by
        rw [Finset.disjoint_left]; intro f hfUV hfW
        have hfDdd := hwDdd f (Finset.mem_filter.mp hfW).2
        have hSubD : f.val ⊆ DeepSites D := by
          have hc3 : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hfDdd).2
          have hEq : f.val ∩ DeepSites D = f.val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc3, f.card])
          rw [← hEq]; exact Finset.inter_subset_right
        rcases Finset.mem_union.mp hfUV with h1 | h2
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hu (hSubD (Finset.mem_filter.mp h1).2)
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hv (hSubD (Finset.mem_filter.mp h2).2)
      have hComb : (10 * A0 - 8) * D.rho ^ 2 ≤ innerAreaDeficit D := by
        have hU : (Su ∪ Sv) ∪ Sw ⊆ innerFaces D := Finset.union_subset hS6Sub hSwSub
        have hSum : (∑ f ∈ (Su ∪ Sv) ∪ Sw, (A0 * D.rho ^ 2 - area f)) =
            (∑ f ∈ Su ∪ Sv, (A0 * D.rho ^ 2 - area f)) + (∑ f ∈ Sw, (A0 * D.rho ^ 2 - area f)) :=
          Finset.sum_union hDisj
        have hle : (∑ f ∈ (Su ∪ Sv) ∪ Sw, (A0 * D.rho ^ 2 - area f)) ≤ innerAreaDeficit D :=
          Finset.sum_le_sum_of_subset_of_nonneg hU
            fun f _ _ => face_deficit_nonneg D.normalizedCover f
        have h6 : (6 * A0 - 4) * D.rho ^ 2 ≤ ∑ f ∈ Su ∪ Sv, (A0 * D.rho ^ 2 - area f) := hS6.2.2
        have h4 : (4 * A0 - 4) * D.rho ^ 2 ≤ ∑ f ∈ Sw, (A0 * D.rho ^ 2 - area f) := hS4.2.2
        linarith
      have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
      have h10 := ten_face_patch_constant_gt
      nlinarith

/-! ## Section 3: `a = 1` Excision Helpers & Exact Pocket-Count Characterization -/

/-- **Unconditional `noLeafInNonLp`** directly from `k4CorridorDecomp_of_excised`
(for BOTH `a = 0` AND `a = 1`!): since `CD0.core_sig j` and `.singlePocket` `tipSig`
are built via `shellSigOfFan`, `isLp = false` literally implies `findIdx? isLeafBlock = none`,
so NO block in `fanBnds` is a leaf block. -/
theorem shellSigOfFan_isLp_false_no_leaf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (xb : Nat) (bs : List (Fin B0))
    (h : (shellSigOfFan E xb bs).isLp = false) :
    ∀ i ∈ bs, isLeafBlock (E.blocks i) = false := by
  unfold shellSigOfFan at h
  cases hf : bs.findIdx? (fun b => isLeafBlock (E.blocks b)) with
  | some k => rw [hf] at h; cases h
  | none =>
    intro i hi
    have hnone := List.findIdx?_eq_none_iff.mp hf i hi
    cases hb : isLeafBlock (E.blocks i) <;> simp_all

theorem noLeafInNonLp_of_k4CorridorDecomp
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
    (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
    (∀ j : Fin CD0.R, match CD0.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
      | _ => True) := by
  refine ⟨fun j hlp i hi => shellSigOfFan_isLp_false_no_leaf E _ _ hlp i hi, fun j => ?_⟩
  -- Unpack `CD0.step j` via `extractExcisedCoreStep`
  dsimp only [k4CorridorDecomp_of_excised, k4CorridorDecomp_of_excised_withLengths,
    k4CorridorDecomp_of_excised_withLengths_gThr,
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep]
  split_ifs with h1 h2
  · simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO]
  · simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket]
    intro hlp i hi
    exact shellSigOfFan_isLp_false_no_leaf E 0 _ hlp i hi
  · dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket]
    split_ifs <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket_left2L,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket_right2R]

/-- `K4LeafKindMatchesCert` constructor when `cert.kind ≠ .v4fCm4` and every attached leaf
has `fanDegree D x = 2` (`.leaf4` branch). -/
theorem k4LeafKindMatchesCert_of_leaf4 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hNe : cert.kind ≠ .v4fCm4)
    (hDeg2 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 2) :
    K4LeafKindMatchesCert D cert :=
  fun x hx => ⟨fun _ => hDeg2 x hx, fun h => (hNe h).elim⟩

/-- `K4LeafKindMatchesCert` constructor when `cert.kind = .v4fCm4` and every attached leaf
has `fanDegree D x = 3` (`.cm4Deg5` branch). -/
theorem k4LeafKindMatchesCert_of_cm4Deg5 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hCm4 : cert.kind = .v4fCm4)
    (he1 : singleEarCount D = cert.e1)
    (hDeg3 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 3) :
    K4LeafKindMatchesCert D cert :=
  fun x hx => ⟨fun h => (h hCm4).elim, fun _ =>
    ⟨by rw [hDeg3 x hx]; decide, fun _ => he1, fun h1 => by rw [hDeg3 x hx] at h1; omega⟩⟩

/-- `K4LeafKindMatchesCert` constructor when `cert.kind = .v4fCm4` and every attached leaf
has `fanDegree D x = 1` (`.cm4LeftEar` / `.cm4RightEar` branch). -/
theorem k4LeafKindMatchesCert_of_cm4Ear (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hCm4 : cert.kind = .v4fCm4)
    (he1 : singleEarCount D = cert.e1 + 1)
    (hDeg1 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 1) :
    K4LeafKindMatchesCert D cert :=
  fun x hx => ⟨fun h => (h hCm4).elim, fun _ =>
    ⟨by rw [hDeg1 x hx]; decide, fun h3 => by rw [hDeg1 x hx] at h3; omega, fun _ => he1⟩⟩

/-- Unconditional `K4LeafExcisionStable.no_double` and `survivingDoublePocketCount = 0`
whenever `doublePocketCount D = 0` (true on all `67/67` real `a = 1` slices!). -/
theorem a1_doublePocket_zero_of_c2_zero (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (hc2 : doublePocketCount D = 0)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    survivingDoublePocketCount D E = 0 ∧
    (∀ i : Fin B0, ∀ p : Fin D.m, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E) := by
  have hSub : survivingDoublePocketEdges D E ⊆ doublePocketEdges D := by
    intro e he
    obtain ⟨heE, u, w, huS, hwS, huw, rfl, hnu, hnw⟩ := Finset.mem_filter.mp he
    have huP : u ∈ pureShellSites D := (Finset.mem_inter.mp huS).1
    have hwP : w ∈ pureShellSites D := (Finset.mem_inter.mp hwS).1
    have hadj := (pair_mem_voronoiEdges_iff D.center u w).mp heE
    have hnuP : neighbors D.center u ∩ pureShellSites D = {w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, hwP⟩
      · exact (hNoP3 u huP).trans (by simp)
    have hnwP : neighbors D.center w ∩ pureShellSites D = {u} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, huP⟩
      · exact (hNoP3 w hwP).trans (by simp)
    exact Finset.mem_filter.mpr ⟨heE, u, w, huP, hwP, huw, rfl, hnuP, hnwP⟩
  have hCard0 : survivingDoublePocketCount D E = 0 := by
    have := Finset.card_le_card hSub
    change survivingDoublePocketCount D E ≤ doublePocketCount D at this
    omega
  have hEmp : survivingDoublePocketEdges D E = ∅ := Finset.card_eq_zero.mp hCard0
  refine ⟨hCard0, fun _ p _ hp => ?_⟩
  unfold survivingDoublePocketSites at hp
  rw [hEmp] at hp; simp at hp

/-- Unconditional `K4LeafExcisionStable.gThr_surv` whenever `4 ≤ cert.gThrPrice`
(true on all `7/7` real `a = 1` slices with `gThrPrice > 0`, which all have `gThrPrice = 4`!):
every attached leaf `x ∈ attachedLeafSites D` has `fanDegree D x ≤ 3` by `attachedLeaf_classify`,
so any witness `s ∈ ShellSites D` with `4 ≤ fanDegree D s` must survive excision. -/
theorem a1_gThr_surv_of_ge_four (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    {gThr : ℕ} (hg4 : 4 ≤ gThr)
    (hWit : ∃ s ∈ ShellSites D, gThr ≤ fanDegree D s) :
    ∃ s ∈ E.survivingShell, gThr ≤ fanDegree D s := by
  obtain ⟨s, hsS, hfd⟩ := hWit
  refine ⟨s, Finset.mem_sdiff.mpr ⟨hsS, fun hsL => ?_⟩, hfd⟩
  rw [hLeafEq] at hsL
  have hfd3 : fanDegree D s ≤ 3 := by
    rcases attachedLeaf_classify D hT s hsL with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  omega

/-- **Exact `a = 1` Single-Pocket Shift Identity**:
whenever `attachedLeafCount D = 1`, `doublePocketCount D = 0`, `noP3` holds, and
`E.excisedLeafSites = attachedLeafSites D`, the unique attached leaf `x` lies in
`singlePocketSites D \ E.survivingShell`, so
`survivingSinglePocketCount D E + 1 = singlePocketCount D`.
(In particular, `K4LeafExcisionStable.pockets.1` (`survivingSinglePocketCount D E = singlePocketCount D`)
is unsatisfiable on all `67` real `a = 1` slices.) -/
theorem a1_survivingSinglePocketCount_add_one (D : RadialStrictVoronoiCover 30 radius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    survivingSinglePocketCount D E + 1 = singlePocketCount D := by
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp ha1
  have hxAtt : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  have hxPure : x ∈ pureShellSites D :=
    excisedComplex_leaf_mem_pureShell E hCm4 (hLeafEq ▸ hxAtt)
  -- Since `doublePocketCount D = 0` and `noP3`, NO pure-shell edge exists, so EVERY pure-shell
  -- vertex is a single pocket (`singlePocketSites D = pureShellSites D` and
  -- `survivingSinglePocketSites D E = survivingPureShell D E`).
  have hNoPureEdge : ∀ u ∈ pureShellSites D, ∀ w ∈ pureShellSites D, ¬ VoronoiAdjacent D.center u w := by
    intro u hu w hw hadj
    have hnu : neighbors D.center u ∩ pureShellSites D = {w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, hw⟩
      · exact (hNoP3 u hu).trans (by simp)
    have hnw : neighbors D.center w ∩ pureShellSites D = {u} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hu⟩
      · exact (hNoP3 w hw).trans (by simp)
    have heMem : ({u, w} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
      Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center u w).mpr hadj, u, w, hu, hw, hadj.1, rfl, hnu, hnw⟩
    have hpos := Finset.card_pos.mpr ⟨_, heMem⟩
    change 0 < doublePocketCount D at hpos; omega
  have hS1Eq : singlePocketSites D = pureShellSites D := by
    ext u; simp only [singlePocketSites, Finset.mem_filter, and_iff_left_iff_imp]
    intro hu w hw; exact hNoPureEdge u hu w hw
  have hSurvS1Eq : survivingSinglePocketSites D E = survivingPureShell D E := by
    ext u; simp only [survivingSinglePocketSites, Finset.mem_filter, and_iff_left_iff_imp]
    intro hu w hw
    exact hNoPureEdge u (Finset.mem_inter.mp hu).1 w (Finset.mem_inter.mp hw).1
  have hPureSplit : survivingPureShell D E = pureShellSites D \ {x} := by
    ext u
    simp only [survivingPureShell, K4ExcisedComplex.survivingShell, Finset.mem_inter,
      Finset.mem_sdiff, Finset.mem_singleton, hLeafEq, hxEq]
    constructor
    · rintro ⟨huP, _, hne⟩; exact ⟨huP, hne⟩
    · rintro ⟨huP, hne⟩; exact ⟨huP, (Finset.mem_filter.mp huP).1, hne⟩
  unfold survivingSinglePocketCount singlePocketCount
  rw [hSurvS1Eq, hS1Eq, hPureSplit, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxPure),
    Finset.card_singleton]
  have hpos : 1 ≤ (pureShellSites D).card := Finset.card_pos.mpr ⟨x, hxPure⟩
  omega

/-! ## Section 4: Canonical Cyclic Fan-Face Reordering (`canonicalizeCorridorDecomp`) -/

/-- Exact canonical `SOO` backing-face list aligned 1-to-1 with the non-leaf blocks
of `fanBnds` in cyclic order. -/
noncomputable def canonFanFacesOf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (fanBnds : List (Fin B0)) : List D.Face :=
  fanBnds.filterMap fun b =>
    if h : isLeafBlock (E.blocks b) = false then
      some (blockBackingFace E hNoOOO hCm4 b h)
    else none

/-- Predicate asserting that every outer fan (`coreFanFaces` and pocket `fanF`) of `CD`
is listed in exact cyclic `canonFanFacesOf` order matching `fanBnds`. -/
def K4FanFacesOrdered {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    (E : K4ExcisedComplex D cert.B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin cert.B0, Leaf4Cm4WellFormed E i)
    (CD : K4CorridorDecomp D cert E) : Prop :=
  (∀ j : Fin CD.R, CD.coreFanFaces j = canonFanFacesOf E hNoOOO hCm4 (CD.coreFanBnds j)) ∧
  (∀ j : Fin CD.R, match CD.step j with
    | .directSSO _ => True
    | .singlePocket _ _ _ _ _ fanF fanB _ =>
        fanF = canonFanFacesOf E hNoOOO hCm4 fanB
    | .doublePocket _ _ _ _ _ _ _ _ _ _ _ fanF fanB =>
        fanF = canonFanFacesOf E hNoOOO hCm4 fanB)

private theorem canonFanFacesOf_nodup {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {bs : List (Fin B0)} (hnd : bs.Nodup) :
    (canonFanFacesOf E hNoOOO hCm4 bs).Nodup := by
  induction bs with
  | nil => simp [canonFanFacesOf]
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    unfold canonFanFacesOf
    simp only [List.filterMap_cons]
    split_ifs with hNL
    · refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
      intro hm
      rw [List.mem_filterMap] at hm
      obtain ⟨c, hc, hEq⟩ := hm
      split_ifs at hEq with hcNL
      · have hbc := blockBackingFace_inj E hNoOOO hCm4 hcNL hNL (Option.some.inj hEq)
        exact hnd.1 (hbc ▸ hc)
    · exact ih hnd.2

theorem canonFanFacesOf_perm_of_mem_iff {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    {bs : List (Fin B0)} {fs : List D.Face}
    (hbsNd : bs.Nodup) (hfsNd : fs.Nodup)
    (hiff : ∀ f : D.Face, f ∈ fs ↔
      ∃ (b : Fin B0) (hNL : isLeafBlock (E.blocks b) = false),
        b ∈ bs ∧ f = blockBackingFace E hNoOOO hCm4 b hNL) :
    (canonFanFacesOf E hNoOOO hCm4 bs).Perm fs := by
  refine (List.perm_ext_iff_of_nodup (canonFanFacesOf_nodup E hNoOOO hCm4 hbsNd) hfsNd).mpr fun f => ?_
  rw [hiff, canonFanFacesOf, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, hEq⟩
    split_ifs at hEq with hNL
    · exact ⟨b, hNL, hb, (Option.some.inj hEq).symm⟩
  · rintro ⟨b, hNL, hb, rfl⟩
    exact ⟨b, hb, by simp [hNL]⟩

/-- Certificate `no00:= false` relaxation helper (used only to extract the corridor
skeleton without `K4No00Guard`'s overly strong `e₁ ≥ 1` hypothesis, before proving
`CD.no00_guard` directly on the exact `(core_sig j).g = 0` states!). -/
theorem checkK4Slice_no00_false {cert : K4SliceCert} (hchk : checkK4Slice cert = true) :
    checkK4Slice { cert with no00 := false } = true := by
  let c' : K4SliceCert := { cert with no00 := false }
  have hB : DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondB c' = DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondB cert := rfl
  have hC : DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondC c' = DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondC cert := rfl
  have hDS : ∀ l, DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs c' l = DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs cert l := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs, c', ih]
  have hIC : DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow c' = DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow cert := by
    funext r; unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow; dsimp only [c']; rw [hDS]
  have hE : DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Edge c' = DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Edge cert := by
    funext e; unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Edge; rfl
  have hBud : DiskCovering.N30.Lower.Energy.FlowDuality.evalK4BudgetHi c' = DiskCovering.N30.Lower.Energy.FlowDuality.evalK4BudgetHi cert := by
    funext f; unfold DiskCovering.N30.Lower.Energy.FlowDuality.evalK4BudgetHi; rfl
  unfold checkK4Slice at hchk ⊢
  change _ = true
  simp only [c', hB, hC, hIC, hE, hBud, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte,
    and_true] at hchk ⊢
  tauto

/-- Replace a corridor step's outer fan faces with the exact cyclic `canonFanFacesOf` order. -/
noncomputable def canonStepOf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (st : K4CorridorStep D B0) : K4CorridorStep D B0 :=
  match st with
  | .directSSO fSso => .directSSO fSso
  | .singlePocket tip tipSig fSss fL fR _ fanB fanP =>
      .singlePocket tip tipSig fSss fL fR (canonFanFacesOf E hNoOOO hCm4 fanB) fanB fanP
  | .doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 _ fanB =>
      .doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 (canonFanFacesOf E hNoOOO hCm4 fanB) fanB

theorem list_perm_flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Helper: when `cert.no00 = true`, any direct-`SSO` core pair `(core j, core (j+1))`
with `isLp = false, xb = 0, g = 0` on both ends yields two adjacent degree-4 shell vertices
whose incident faces all lie in `innerFaces D`. -/
theorem no00_direct_pair_deg4_inner
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hno00 : cert.no00 = true) :
    let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
    let P := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan (idx : Fin P.size) :=
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excised_outer_fan_structure D hT hConn E
        hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E
      hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3
      (fun i p hp => by
        have hG := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4Slice_full_guards hchk
        have ha0 : cert.a = 0 := (hG.no00_guard hno00).2.2.1
        have h0 : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
          hWF.leaf_count.trans ha0
        have hiF : isLeafBlock (E.blocks i) = false := by
          cases hL : isLeafBlock (E.blocks i) with
          | false => rfl
          | true =>
            have hm : i ∈ Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩
            rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty i hm).elim
        cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp hiF) P CR
    ∀ j : Fin CR.R,
      (fan (st j).idxCore).fanBnds = [] →
      (CR.ddsChain j).length = 0 →
      (neighbors D.center (CR.core j)).card = 4 ∧
      (∀ f : D.Face, CR.core j ∈ f.val → f ∈ innerFaces D) := by
  intro CR P fan st j hBnds0 hDds0
  have hG := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4Slice_full_guards hchk
  obtain ⟨hNoS1, hNoC2, ha0, _, _⟩ := hG.no00_guard hno00
  have hS1Zero : singlePocketCount D = 0 := hGuards.allowS1_false hNoS1
  have hC2Zero : doublePocketCount D = 0 := hMatch.c2_zero hNoC2 ha0
  have hNoLeaf : E.excisedLeafSites = ∅ := by
    have hc := excisedComplex_leaves_card_eq_leafBlocks E
    rw [hWF.leaf_count, ha0] at hc
    exact Finset.card_eq_zero.mp hc
  have hSurvEq := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPocketCounts_eq_of_noLeaf E hNoLeaf
  have hPureEmp : survivingPureShell D E = ∅ := by
    have hp := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPureShell_partition_of_maxDeg_le_one E hNoP3
    have h1 : survivingSinglePocketSites D E = ∅ :=
      Finset.card_eq_zero.mp (hSurvEq.2.2.1.trans hS1Zero)
    have h2 : survivingDoublePocketEdges D E = ∅ :=
      Finset.card_eq_zero.mp (hSurvEq.2.2.2.trans hC2Zero)
    have h3 : survivingDoublePocketSites D E = ∅ := by
      unfold survivingDoublePocketSites; rw [h2]; simp
    rw [hp.1, h1, h3, Finset.empty_union]
  have hAllNL : ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := by
    intro b
    have h0 : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 0 :=
      hWF.leaf_count.trans ha0
    cases hL : isLeafBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hm : b ∈ Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hL⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty b hm).elim
  have hPads0 : (fan (st j).idxCore).fanPads = [] := by
    have hlen := (fan (st j).idxCore).bnds_len_eq
    rw [hBnds0, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hFaces0 : (fan (st j).idxCore).fanFaces = [] := by
    have hlen := (fan (st j).idxCore).bnds_len_eq
    rw [hBnds0, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  -- 1. Every face incident to `s = CR.core j` lies in `innerFaces D`.
  have hInInner : ∀ f : D.Face, CR.core j ∈ f.val → f ∈ innerFaces D := by
    intro f hsf
    have hPart := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excised_surviving_face_partition D hT hConn E
      hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
    have hfSurv : f ∈ E.survivingFaces := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hExc => ?_⟩
      obtain ⟨b, _, hfb⟩ := Finset.mem_biUnion.mp hExc
      have hNL := hAllNL b
      have hnb (k : Fin D.B) : D.boundary.owner k ≠ CR.core j := fun h =>
        Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (D.boundary.owner_boundary k) (h ▸ CR.core_mem_shell j)
      cases hblk : E.blocks b with
      | ordinary _ => simp [K4ExcisionBlock.excisedFaces, hblk] at hfb
      | singleEar kEar hEar =>
        rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfb
        rw [hfb, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hEar] at hsf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
        rcases hsf with h | h | h <;> exact hnb _ h.symm
      | forwardQuad kEar hQ =>
        rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb
        rcases hfb with h | h
        · rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hQ.1] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h <;> exact hnb _ h.symm
        · rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.forwardQuadCap_face_val D hQ] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h <;> exact hnb _ h.symm
      | backwardQuad kEar hQ =>
        rw [hblk, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfb
        rcases hfb with h | h
        · rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hQ.1] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h <;> exact hnb _ h.symm
        · rw [h, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev,
            ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.backwardQuadCap_face_val D hQ] at hsf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
          rcases hsf with h | h | h <;> exact hnb _ h.symm
      | leaf4 _ _ => simp [isLeafBlock, hblk] at hNL
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hblk] at hNL
    rw [← hPart.2.2.2] at hfSurv
    simp only [Finset.mem_union] at hfSurv
    rcases hfSurv with (hC | hSso) | hBk
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hemp : f.val ∩ BoundarySites D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        exact (mem_interiorSites_iff D x).mp
          (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedInteriorSites_subset_interior E
            ((Finset.mem_filter.mp hC).2 (Finset.mem_inter.mp hx).1))
          (Finset.mem_inter.mp hx).2
      rw [hemp, Finset.card_empty]; omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hSso
      have hsub : (P.outsideFace idx).val ∩ BoundarySites D ⊆ {P.support idx} := by
        rw [P.outside_vertices idx]; intro x hx
        obtain ⟨hxF, hxB⟩ := Finset.mem_inter.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF ⊢
        rcases hxF with rfl | rfl | rfl
        · exact ((mem_interiorSites_iff D _).mp
            (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedInteriorSites_subset_interior E
              (Finset.mem_inter.mp (P.vertex_mem _)).1) hxB).elim
        · exact ((mem_interiorSites_iff D _).mp
            (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedInteriorSites_subset_interior E
              (Finset.mem_inter.mp (P.vertex_mem _)).1) hxB).elim
        · rfl
      exact (Finset.card_le_card hsub).trans (by simp)
    · exfalso
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hBk
      have hbNL := (Finset.mem_filter.mp b.property).2
      have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b.val hbNL
      have hapEq : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b.val hbNL = CR.core j := by
        rw [hsp.2.2.1] at hsf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsf
        rcases hsf with h | h | h
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary _) (h ▸ CR.core_mem_shell j)).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (D.boundary.owner_boundary _) (h ▸ CR.core_mem_shell j)).elim
        · exact h.symm
      have hfMem : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b.val hbNL ∈
          (fan (st j).idxCore).fanFaces :=
        ((fan (st j).idxCore).mem_faces_iff _).mpr ⟨b.val, hbNL, rfl, hapEq.trans (st j).idxCore_eq.symm⟩
      rw [hFaces0] at hfMem; cases hfMem
  -- 2. Prove `siteDegree D (CR.core j) = 4`.
  -- Every neighbor of `s = CR.core j` in `excisedInteriorSites E` lies in `DeepSites D` (card = 1)
  -- or in `E.survivingShell = deepShellSites D`. Walk `s`'s star: `dssFace j` and `dssFace (prev j)`
  -- share `(s, deepRight j)` and `P.outsideFace (prev idx)` and `P.outsideFace idx` share `(s, support idx)`,
  -- and ALL steps are `.directSSO`, so `P.vertex (next idx) = core (j+1)` and `P.vertex (prev idx) = core (j-1)`.
  have hDeg4 : (neighbors D.center (CR.core j)).card = 4 := by
    have hAllDirect : ∀ k : Fin CR.R, (st k).step.isDirectSSO = true := by
      intro k
      cases hst : (st k).step with
      | directSSO _ => rfl
      | singlePocket _ _ _ _ _ _ _ _ =>
        have hS := ((st k).isSingle_iff).mp (by rw [hst]; rfl)
        have hP : CR.outerCoreApex k ∈ survivingPureShell D E := (Finset.mem_filter.mp hS).1
        rw [hPureEmp] at hP; cases hP
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hD := ((st k).isDouble_iff).mp (by rw [hst]; rfl)
        have h2 : survivingDoublePocketEdges D E = ∅ :=
          Finset.card_eq_zero.mp (hSurvEq.2.2.2.trans hC2Zero)
        unfold survivingDoublePocketSites at hD; rw [h2] at hD; simp at hD
    have hStepAdv1 (k : Fin CR.R) : (st k).stepAdv = 1 := by
      have h1 := (st k).stepAdv_eq
      have hD := hAllDirect k
      cases hst : (st k).step with
      | directSSO _ => rw [hst] at h1; exact h1
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hD; cases hD
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at hD; cases hD
    have hIdxNext (k : Fin CR.R) : P.vertex (finRotate P.size (st k).idxCore) = CR.core (finRotate CR.R k) := by
      have h := (st k).idxNext_eq; rw [hStepAdv1 k] at h; simpa using h
    let jPrev := (finRotate CR.R).symm j
    have hjPrevRot : finRotate CR.R jPrev = j := (finRotate CR.R).apply_symm_apply j
    have hPrevIdx : (finRotate P.size).symm (st j).idxCore = (st jPrev).idxCore := by
      apply (finRotate P.size).injective
      rw [(finRotate P.size).apply_symm_apply]
      apply P.vertex.injective
      rw [(st j).idxCore_eq, hIdxNext jPrev, hjPrevRot]
    -- The 4 faces around `s = CR.core j` are:
    -- `f0 = P.outsideFace (st jPrev).idxCore = {core jPrev, core j, o}`
    -- `f1 = P.outsideFace (st j).idxCore = {core j, core (j+1), o}`
    -- `f2 = CR.dssFace j = {deepRight j, core j, core (j+1)}`
    -- `f3 = CR.dssFace jPrev = {deepRight jPrev, core jPrev, core j}`
    -- Note `deepRight jPrev = deepLeft j = deepRight j` (since `ddsChain j = []`!)
    have hDL_eq_DR : CR.deepLeft j = CR.deepRight j := by
      have hlen1 : (CR.ddsVerts j).length = 1 := by rw [CR.ddsVerts_len j, hDds0]
      have hh := CR.ddsVerts_head j
      have hl := CR.ddsVerts_last j
      cases hvs : CR.ddsVerts j with
      | nil => rw [hvs] at hlen1; simp at hlen1
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hvs] at hh hl
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
          exact hh.symm.trans hl
        | cons _ _ => rw [hvs] at hlen1; simp at hlen1
    have hDRPrev : CR.deepRight jPrev = CR.deepRight j := by
      rw [CR.deep_chained jPrev, hjPrevRot, hDL_eq_DR]
    have hSupEq : P.support (st jPrev).idxCore = P.support (st j).idxCore := by
      have he := (fan (st j).idxCore).bnds_end
      rw [hBnds0, List.length_nil, Function.iterate_zero_apply, hPrevIdx] at he
      rw [← DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx E hWF.leaf4Cm4_wf P (st jPrev).idxCore,
        ← DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx E hWF.leaf4Cm4_wf P (st j).idxCore, he]
    let s := CR.core j
    let o := P.support (st j).idxCore
    let d := CR.deepRight j
    let sN := CR.core (finRotate CR.R j)
    let sP := CR.core jPrev
    have hsNb : s ∉ unitBoundaryCells D.center :=
      (mem_interiorSites_iff D s).mp (ShellSites_subset_interior D (CR.core_mem_shell j))
    obtain ⟨u, F, hcyc⟩ := exists_cycle (k := (neighbors D.center s).card) D.normalizedCover hsNb rfl
    have hFdir (i) : directedEdges (positiveTriangle (F i).val) =
        {(s, (u i).val), ((u i).val, (u (finRotate _ i)).val), ((u (finRotate _ i)).val, s)} := by
      rw [(hcyc i).2, step_edges D.normalizedCover hsNb (u i), (hcyc i).1]
    -- Find `i0` with `(u i0).val = sP`, walk 4 steps `sP → o → sN → d → sP`.
    have hdir0 : directedEdges (positiveTriangle (P.outsideFace (st jPrev).idxCore)) =
        {(s, sP), (sP, o), (o, s)} := by
      have h := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges P (st jPrev).idxCore
      rw [(st jPrev).idxCore_eq, hIdxNext jPrev, hjPrevRot, hSupEq] at h
      exact h
    have hdir1 : directedEdges (positiveTriangle (P.outsideFace (st j).idxCore)) =
        {(sN, s), (s, o), (o, sN)} := by
      have h := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges P (st j).idxCore
      rw [(st j).idxCore_eq, hIdxNext j] at h
      exact h
    have hdir2 : directedEdges (positiveTriangle (CR.dssFace j)) =
        {(s, sN), (sN, d), (d, s)} := by
      have hne1 : d ≠ s := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (CR.core_mem_shell j) (by change s ∈ DeepSites D; rw [← h]; exact CR.deepRight_mem j)
      have hne2 : d ≠ sN := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (CR.core_mem_shell _) (by change sN ∈ DeepSites D; rw [← h]; exact CR.deepRight_mem j)
      have hv2 : (CR.dssFace j).val = {s, sN, d} := by
        rw [CR.dssFace_verts j]
        change ({d, s, sN} : Finset _) = {s, sN, d}
        rw [Finset.insert_comm d s, Finset.pair_comm d sN]
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hne1 hne2 hv2 (CR.dssFace_dir j)
    have hdir3 : directedEdges (positiveTriangle (CR.dssFace jPrev)) =
        {(sP, s), (s, d), (d, sP)} := by
      have hne1 : d ≠ sP := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (CR.core_mem_shell jPrev) (by change sP ∈ DeepSites D; rw [← h]; exact CR.deepRight_mem j)
      have hne2 : d ≠ s := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (CR.core_mem_shell j) (by change s ∈ DeepSites D; rw [← h]; exact CR.deepRight_mem j)
      have hv := CR.dssFace_verts jPrev
      rw [hDRPrev, hjPrevRot] at hv
      have hd := CR.dssFace_dir jPrev
      rw [hjPrevRot] at hd
      have hv3 : (CR.dssFace jPrev).val = {sP, s, d} := by
        rw [hv]; change ({d, sP, s} : Finset _) = {sP, s, d}
        rw [Finset.insert_comm d sP, Finset.pair_comm d s]
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hne1 hne2 hv3 hd
    have hstep4 (i) (f : D.Face) (a b : Fin D.m)
        (h1 : (s, a) ∈ directedEdges (positiveTriangle f))
        (h2 : (a, b) ∈ directedEdges (positiveTriangle f))
        (hui : (u i).val = a) : (u (finRotate _ i)).val = b := by
      have hfEq : (F i).val = f :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
          D.normalizedCover (F i).val f (s, a) (by rw [hFdir i, hui]; simp) h1
      have h3 : (b, s) ∈ directedEdges (positiveTriangle f) := by
        generalize hTdef : positiveTriangle f = T at h1 h2 ⊢
        have ht : T.Valid (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) :=
          hTdef ▸ positiveTriangle_valid D.normalizedCover f
        simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
        rcases h1 with ⟨hs1, ha1⟩ | ⟨hs1, ha1⟩ | ⟨hs1, ha1⟩
        · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · exact (ht.1.1 (ha2.symm.trans ha1)).elim
          · exact Or.inr (Or.inr ⟨hb2, hs1⟩)
          · exact (ht.2.1.1 (ha1.symm.trans ha2)).elim
        · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · exact (ht.2.2.1 (ha1.symm.trans ha2)).elim
          · exact (ht.2.1.1 (ha2.symm.trans ha1)).elim
          · exact Or.inl ⟨hb2, hs1⟩
        · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · exact Or.inr (Or.inl ⟨hb2, hs1⟩)
          · exact (ht.1.1 (ha1.symm.trans ha2)).elim
          · exact (ht.2.2.1 (ha2.symm.trans ha1)).elim
      rw [← hfEq, hFdir i, hui] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h3
      rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact ((u i).property.1 (h.trans hui.symm)).elim
      · exact ((u (finRotate _ i)).property.1 h).elim
      · exact h.symm
    -- Find `i0` with `(u i0).val = sP`
    have hu_inj : Function.Injective (fun i => (u i).val) := fun i1 i2 h => by
      have hF : F i1 = F i2 := by rw [(hcyc i1).2, (hcyc i2).2, Subtype.ext h]
      exact F.injective hF
    have hu_img : Finset.univ.image (fun i => (u i).val) = neighbors D.center s := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (u i).property
      · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hadjP : VoronoiAdjacent D.center s sP := by
      have := (CR.core_adj_next jPrev).symm; rwa [hjPrevRot] at this
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hu_img.symm ▸
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadjP)
    have h1 : (u (finRotate _ i0)).val = o :=
      hstep4 i0 (P.outsideFace (st jPrev).idxCore) sP o (by rw [hdir0]; simp) (by rw [hdir0]; simp) hi0
    have h2 : (u ((finRotate _)^[2] i0)).val = sN :=
      hstep4 (finRotate _ i0) (P.outsideFace (st j).idxCore) o sN (by rw [hdir1]; simp) (by rw [hdir1]; simp) h1
    have h3 : (u ((finRotate _)^[3] i0)).val = d :=
      hstep4 ((finRotate _)^[2] i0) (CR.dssFace j) sN d (by rw [hdir2]; simp) (by rw [hdir2]; simp) h2
    have h4 : (u ((finRotate _)^[4] i0)).val = sP :=
      hstep4 ((finRotate _)^[3] i0) (CR.dssFace jPrev) d sP (by rw [hdir3]; simp) (by rw [hdir3]; simp) h3
    have hrot4 : (finRotate (neighbors D.center s).card)^[4] i0 = i0 :=
      hu_inj (h4.trans hi0.symm)
    have hge4 : 4 ≤ (neighbors D.center s).card :=
      interior_degree_ge_four D (ShellSites_subset_interior D (CR.core_mem_shell j))
    have hval := congrArg Fin.val hrot4
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hval
    have hi0Lt := i0.isLt
    change (neighbors D.center s).card = 4
    by_contra hne4
    have hgt4 : 4 < (neighbors D.center s).card := by omega
    by_cases hc : i0.val + 4 < (neighbors D.center s).card
    · rw [Nat.mod_eq_of_lt hc] at hval; omega
    · have hmod : (i0.val + 4) % (neighbors D.center s).card =
          i0.val + 4 - (neighbors D.center s).card := by
        conv_lhs => rw [show i0.val + 4 = (i0.val + 4 - (neighbors D.center s).card) +
          (neighbors D.center s).card by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega
  exact ⟨hDeg4, hInInner⟩

/-- Transport a `K4CorridorDecomp D { cert with no00:= false } E` cleanly to `cert`
given an explicit `no00_guard` proof (zero elaboration overhead because `CD` is abstract). -/
def k4CorridorDecomp_rebind_no00
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D { cert with no00 := false } E)
    (hNo00 : cert.no00 = true → ∀ j : Fin CD.R, (CD.step j).isDirectSSO = true →
      ¬((CD.core_sig j).isLp = false ∧ (CD.core_sig (finRotate CD.R j)).isLp = false ∧
        (CD.core_sig j).xb = 0 ∧ (CD.core_sig (finRotate CD.R j)).xb = 0 ∧
        (CD.core_sig j).g = 0 ∧ (CD.core_sig (finRotate CD.R j)).g = 0)) :
    K4CorridorDecomp D cert E :=
  { R := CD.R
    hR_pos := CD.hR_pos
    core := CD.core
    core_surv := CD.core_surv
    core_sig := CD.core_sig
    deepLeft := CD.deepLeft
    deepRight := CD.deepRight
    deepLeft_mem := CD.deepLeft_mem
    deepRight_mem := CD.deepRight_mem
    deep_chained := CD.deep_chained
    ddsChain := CD.ddsChain
    ddsVerts := CD.ddsVerts
    ddsVerts_len := CD.ddsVerts_len
    ddsVerts_mem := CD.ddsVerts_mem
    ddsVerts_head := CD.ddsVerts_head
    ddsVerts_last := CD.ddsVerts_last
    ddsChain_face_verts := CD.ddsChain_face_verts
    core_xb_eq := CD.core_xb_eq
    dds_perm := CD.dds_perm
    dssFace := CD.dssFace
    dssFace_verts := CD.dssFace_verts
    dss_perm := CD.dss_perm
    coreFanFaces := CD.coreFanFaces
    coreFanBnds := CD.coreFanBnds
    coreFanPads := CD.coreFanPads
    coreFanBnds_len := CD.coreFanBnds_len
    coreFanPads_len := CD.coreFanPads_len
    step := CD.step
    step_len_ok := fun j => by
      have h := CD.step_len_ok j
      cases hst : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    core_lp_guard := CD.core_lp_guard
    ddd_surv := CD.ddd_surv
    shell_perm := CD.shell_perm
    sCount := CD.sCount
    c2Count := CD.c2Count
    singlePocket_count_eq := CD.singlePocket_count_eq
    doublePocket_count_eq := CD.doublePocket_count_eq
    faces_perm := CD.faces_perm
    bnds_start := CD.bnds_start
    bnds_cyclic := CD.bnds_cyclic
    pads_perm := CD.pads_perm
    ear1_blocks_count := CD.ear1_blocks_count
    quad2_blocks_count := CD.quad2_blocks_count
    leaf_blocks_count := CD.leaf_blocks_count
    deep_euler := CD.deep_euler
    no00_guard := hNo00
    gThr_surv := CD.gThr_surv }

/-- Effective-fan generalization of `canonicalizeCorridorDecomp_sameCert`, accepting
the pure-degree `gThr_witness` disjunct from `K4AutomatonSpec.K4PocketGuardsAt`. -/
noncomputable def canonicalizeCorridorDecomp_sameCert_gThr
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    { CD : K4CorridorDecomp D cert E //
      K4CorridorFaceLengths D cert E CD ∧
      K4FanFacesOrdered E hWF.no_surviving_ooo hWF.leaf4Cm4_wf CD ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ fanB _ =>
             tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
         | _ => True)) ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
          (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ _ _ =>
             tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
         | _ => True)) } := by
  let res0 := k4CorridorDecomp_of_excised_withLengths_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00
  let CD0 : K4CorridorDecomp D cert E := res0.val
  have hLen0 : K4CorridorFaceLengths D cert E CD0 := res0.property
  have hNoLeaf0 :
      (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD0.R, match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True) := by
    refine ⟨fun j hlp i hi => shellSigOfFan_isLp_false_no_leaf E _ _ hlp i hi, fun j => ?_⟩
    dsimp only [CD0, res0, k4CorridorDecomp_of_excised_withLengths_gThr,
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep]
    split_ifs with h1 h2
    · simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO]
    · simp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket]
      intro hlp i hi
      exact shellSigOfFan_isLp_false_no_leaf E 0 _ hlp i hi
    · dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket]
      split_ifs <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket_left2L,
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_doublePocket_right2R]
  have hBndsAllNd : ((List.finRange CD0.R).flatMap fun j => CD0.coreFanBnds j ++ (CD0.step j).fanBnds).Nodup := by
    rw [CD0.bnds_cyclic]
    exact (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_map_finRange_perm CD0.bnds_start).nodup_iff.mpr (Finset.nodup_toList _)
  have hFacesAllNd : ((List.finRange CD0.R).flatMap fun j =>
      CD0.coreFanFaces j ++ CD0.ddsChain j ++ (CD0.dssFace j :: (CD0.step j).nonDssFaces)).Nodup :=
    CD0.faces_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hCoreBndNd (j : Fin CD0.R) : (CD0.coreFanBnds j).Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp hBndsAllNd).1 j (List.mem_finRange j))).1
  have hStepBndNd (j : Fin CD0.R) : ((CD0.step j).fanBnds).Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp hBndsAllNd).1 j (List.mem_finRange j))).2.1
  have hCoreFaceNd (j : Fin CD0.R) : (CD0.coreFanFaces j).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp
      ((List.nodup_flatMap.mp hFacesAllNd).1 j (List.mem_finRange j))).1).1
  have hStepNonDssNd (j : Fin CD0.R) : ((CD0.step j).nonDssFaces).Nodup :=
    (List.nodup_cons.mp (List.nodup_append.mp
      ((List.nodup_flatMap.mp hFacesAllNd).1 j (List.mem_finRange j))).2.1).2
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let fan := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excised_outer_fan_structure D hT hConn E
    hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
  let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E
    hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3
    (fun i p hp => by
      by_cases ha : cert.a = 0
      · have h0 : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
          hWF.leaf_count.trans ha
        have hiF : isLeafBlock (E.blocks i) = false := by
          cases hL : isLeafBlock (E.blocks i) with
          | false => rfl
          | true =>
            have hm : i ∈ Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩
            rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty i hm).elim
        cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp hiF
      · exact hWF.a_pos_no_double_leaf ha i p hp) P CR
  have hCorePerm (j : Fin CD0.R) :
      (canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.coreFanBnds j)).Perm
        (CD0.coreFanFaces j) := by
    refine canonFanFacesOf_perm_of_mem_iff E hWF.no_surviving_ooo hWF.leaf4Cm4_wf
      (hCoreBndNd j) (hCoreFaceNd j) fun f => ?_
    change f ∈ (fan (st j).idxCore).fanFaces ↔
      ∃ (b : Fin cert.B0) (hNL : isLeafBlock (E.blocks b) = false),
        b ∈ (fan (st j).idxCore).fanBnds ∧
        f = blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b hNL
    rw [(fan (st j).idxCore).mem_faces_iff]
    constructor
    · rintro ⟨b, hNL, rfl, hap⟩
      exact ⟨b, hNL, ((fan (st j).idxCore).mem_bnds_iff b).mpr (Or.inl ⟨hNL, hap⟩), rfl⟩
    · rintro ⟨b, hNL, hb, rfl⟩
      rcases ((fan (st j).idxCore).mem_bnds_iff b).mp hb with ⟨_, hap⟩ | hpar
      · exact ⟨b, hNL, rfl, hap⟩
      · exfalso; cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
  have hStepPerm (j : Fin CD0.R) :
      ((canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).nonDssFaces).Perm
        (CD0.step j).nonDssFaces := by
    have hNonDssNd := hStepNonDssNd j
    have hSBndNd := hStepBndNd j
    have hStepEq : CD0.step j = (st j).step := rfl
    cases hst : CD0.step j with
    | directSSO fSso => exact List.Perm.refl _
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      simp only [canonStepOf, K4CorridorStep.nonDssFaces]
      refine List.Perm.cons fSss (List.Perm.cons fL (List.Perm.cons fR ?_))
      have hFanFNd : fanF.Nodup := by
        rw [hst] at hNonDssNd
        exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hNonDssNd).2).2).2
      have hFanBNd : fanB.Nodup := by rw [hst] at hSBndNd; exact hSBndNd
      refine canonFanFacesOf_perm_of_mem_iff E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hFanBNd hFanFNd fun f => ?_
      have hEqSt : (st j).step = .singlePocket tip tipSig fSss fL fR fanF fanB fanP := hStepEq.symm.trans hst
      have hAdv2 : (st j).stepAdv = 2 := by
        have := (st j).stepAdv_eq; rw [hEqSt] at this; exact this
      have hB1 := (st j).fanBnds_eq
      rw [hEqSt, hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hB1
      simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply] at hB1
      have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds :=
        List.append_cancel_left hB1
      have hF1 := (st j).stepFanFaces_eq
      rw [hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hF1
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply] at hF1
      have hStepF : (st j).stepFanFaces = (fan (finRotate P.size (st j).idxCore)).fanFaces :=
        List.append_cancel_left hF1
      have hNdEq := (st j).nonDss_eq
      have hSssEq := ((st j).single_shell_spec _ _ _ _ _ _ _ _ hEqSt).2.2.2.2.2.2
      have hSsoEq := (st j).ssoFaces_eq
      rw [hAdv2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hSsoEq
      simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply] at hSsoEq
      rw [hEqSt, hSssEq, hSsoEq, hStepF] at hNdEq
      simp only [K4CorridorStep.nonDssFaces, List.cons_append, List.nil_append, List.cons.injEq] at hNdEq
      have hFanFEq : fanF = (fan (finRotate P.size (st j).idxCore)).fanFaces := hNdEq.2.2.2
      rw [hFanFEq, hFanBEq]
      change f ∈ (fan (finRotate P.size (st j).idxCore)).fanFaces ↔ _
      rw [(fan _).mem_faces_iff]
      constructor
      · rintro ⟨b, hNL, rfl, hap⟩
        exact ⟨b, hNL, ((fan _).mem_bnds_iff b).mpr (Or.inl ⟨hNL, hap⟩), rfl⟩
      · rintro ⟨b, hNL, hb, rfl⟩
        rcases ((fan _).mem_bnds_iff b).mp hb with ⟨_, hap⟩ | hpar
        · exact ⟨b, hNL, rfl, hap⟩
        · exfalso; cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fanF fanB =>
      simp only [canonStepOf, K4CorridorStep.nonDssFaces]
      refine List.Perm.cons f1 (List.Perm.cons f2 (List.Perm.cons s1 (List.Perm.cons s2 (List.Perm.cons s3 ?_))))
      have hFanFNd : fanF.Nodup := by
        rw [hst] at hNonDssNd
        exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp hNonDssNd).2).2).2).2).2
      have hFanBNd : fanB.Nodup := by rw [hst] at hSBndNd; exact hSBndNd
      refine canonFanFacesOf_perm_of_mem_iff E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hFanBNd hFanFNd fun f => ?_
      have hEqSt : (st j).step = .doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fanF fanB :=
        hStepEq.symm.trans hst
      have hAdv3 : (st j).stepAdv = 3 := by
        have := (st j).stepAdv_eq; rw [hEqSt] at this; exact this
      have hB1 := (st j).fanBnds_eq
      rw [hEqSt, hAdv3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hB1
      simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply] at hB1
      have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds ++
          (fan (finRotate P.size (finRotate P.size (st j).idxCore))).fanBnds :=
        List.append_cancel_left hB1
      have hF1 := (st j).stepFanFaces_eq
      rw [hAdv3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hF1
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply] at hF1
      have hStepF : (st j).stepFanFaces = (fan (finRotate P.size (st j).idxCore)).fanFaces ++
          (fan (finRotate P.size (finRotate P.size (st j).idxCore))).fanFaces :=
        List.append_cancel_left hF1
      have hNdEq := (st j).nonDss_eq
      have hSssEq := ((st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hEqSt).2.2.2.2.2.2
      have hSsoEq := (st j).ssoFaces_eq
      rw [hAdv3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hSsoEq
      simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply] at hSsoEq
      rw [hEqSt, hSssEq, hSsoEq, hStepF] at hNdEq
      simp only [K4CorridorStep.nonDssFaces, List.cons_append, List.nil_append, List.cons.injEq] at hNdEq
      have hFanFEq : fanF = (fan (finRotate P.size (st j).idxCore)).fanFaces ++
          (fan (finRotate P.size (finRotate P.size (st j).idxCore))).fanFaces := hNdEq.2.2.2.2.2
      rw [hFanFEq, hFanBEq]
      change f ∈ (fan _).fanFaces ++ (fan _).fanFaces ↔ _
      simp only [List.mem_append, (fan _).mem_faces_iff]
      constructor
      · rintro (⟨b, hNL, rfl, hap⟩ | ⟨b, hNL, rfl, hap⟩)
        · exact ⟨b, hNL, Or.inl (((fan _).mem_bnds_iff b).mpr (Or.inl ⟨hNL, hap⟩)), rfl⟩
        · exact ⟨b, hNL, Or.inr (((fan _).mem_bnds_iff b).mpr (Or.inl ⟨hNL, hap⟩)), rfl⟩
      · rintro ⟨b, hNL, hb1 | hb2, rfl⟩
        · rcases ((fan _).mem_bnds_iff b).mp hb1 with ⟨_, hap⟩ | hpar
          · exact Or.inl ⟨b, hNL, rfl, hap⟩
          · exfalso; cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
        · rcases ((fan _).mem_bnds_iff b).mp hb2 with ⟨_, hap⟩ | hpar
          · exact Or.inr ⟨b, hNL, rfl, hap⟩
          · exfalso; cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
  have hStepShell (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).shellSites = (CD0.step j).shellSites := by
    cases CD0.step j <;> rfl
  have hStepBnds (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).fanBnds = (CD0.step j).fanBnds := by
    cases CD0.step j <;> rfl
  have hStepPads (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).fanPads = (CD0.step j).fanPads := by
    cases CD0.step j <;> rfl
  have hStepIsS1 (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).isSinglePocket = (CD0.step j).isSinglePocket := by
    cases CD0.step j <;> rfl
  have hStepIsS2 (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).isDoublePocket = (CD0.step j).isDoublePocket := by
    cases CD0.step j <;> rfl
  have hStepIsDir (j : Fin CD0.R) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).isDirectSSO = (CD0.step j).isDirectSSO := by
    cases CD0.step j <;> rfl
  have hStepTrig (j : Fin CD0.R) (g : Nat) :
      (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).triggersG g = (CD0.step j).triggersG g := by
    cases CD0.step j <;> rfl
  let CD : K4CorridorDecomp D cert E := {
    R := CD0.R
    hR_pos := CD0.hR_pos
    core := CD0.core
    core_surv := CD0.core_surv
    core_sig := CD0.core_sig
    deepLeft := CD0.deepLeft
    deepRight := CD0.deepRight
    deepLeft_mem := CD0.deepLeft_mem
    deepRight_mem := CD0.deepRight_mem
    deep_chained := CD0.deep_chained
    ddsChain := CD0.ddsChain
    ddsVerts := CD0.ddsVerts
    ddsVerts_len := CD0.ddsVerts_len
    ddsVerts_mem := CD0.ddsVerts_mem
    ddsVerts_head := CD0.ddsVerts_head
    ddsVerts_last := CD0.ddsVerts_last
    ddsChain_face_verts := CD0.ddsChain_face_verts
    core_xb_eq := CD0.core_xb_eq
    dds_perm := CD0.dds_perm
    dssFace := CD0.dssFace
    dssFace_verts := CD0.dssFace_verts
    dss_perm := CD0.dss_perm
    coreFanFaces := fun j => canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.coreFanBnds j)
    coreFanBnds := CD0.coreFanBnds
    coreFanPads := CD0.coreFanPads
    coreFanBnds_len := CD0.coreFanBnds_len
    coreFanPads_len := CD0.coreFanPads_len
    step := fun j => canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)
    step_len_ok := fun j => by
      have h := CD0.step_len_ok j
      cases hst : CD0.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    core_lp_guard := CD0.core_lp_guard
    ddd_surv := CD0.ddd_surv
    shell_perm := by
      have hEq : ((List.finRange CD0.R).flatMap fun j =>
          CD0.core j :: (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).shellSites) =
          ((List.finRange CD0.R).flatMap fun j => CD0.core j :: (CD0.step j).shellSites) := by
        congr 1; funext j; rw [hStepShell j]
      rw [hEq]; exact CD0.shell_perm
    sCount := CD0.sCount
    c2Count := CD0.c2Count
    singlePocket_count_eq := by
      have hEq : ((List.finRange CD0.R).filter fun j =>
          (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).isSinglePocket) =
          ((List.finRange CD0.R).filter fun j => (CD0.step j).isSinglePocket) :=
        List.filter_congr fun j _ => by rw [hStepIsS1 j]
      rw [hEq]; exact CD0.singlePocket_count_eq
    doublePocket_count_eq := by
      have hEq : ((List.finRange CD0.R).filter fun j =>
          (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).isDoublePocket) =
          ((List.finRange CD0.R).filter fun j => (CD0.step j).isDoublePocket) :=
        List.filter_congr fun j _ => by rw [hStepIsS2 j]
      rw [hEq]; exact CD0.doublePocket_count_eq
    faces_perm := by
      refine (list_perm_flatMap_congr (List.finRange CD0.R) _ _ fun j _ => ?_).trans CD0.faces_perm
      exact ((hCorePerm j).append (List.Perm.refl _)).append (List.Perm.cons _ (hStepPerm j))
    bnds_start := CD0.bnds_start
    bnds_cyclic := by
      have hEq : ((List.finRange CD0.R).flatMap fun j =>
          CD0.coreFanBnds j ++ (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).fanBnds) =
          ((List.finRange CD0.R).flatMap fun j => CD0.coreFanBnds j ++ (CD0.step j).fanBnds) := by
        congr 1; funext j; rw [hStepBnds j]
      rw [hEq]; exact CD0.bnds_cyclic
    pads_perm := by
      have hEq : ((List.finRange CD0.R).flatMap fun j =>
          CD0.coreFanPads j ++ (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j)).fanPads) =
          ((List.finRange CD0.R).flatMap fun j => CD0.coreFanPads j ++ (CD0.step j).fanPads) := by
        congr 1; funext j; rw [hStepPads j]
      rw [hEq]; exact CD0.pads_perm
    ear1_blocks_count := CD0.ear1_blocks_count
    quad2_blocks_count := CD0.quad2_blocks_count
    leaf_blocks_count := CD0.leaf_blocks_count
    deep_euler := CD0.deep_euler
    no00_guard := fun hno00 j hdir => by
      rw [hStepIsDir j] at hdir; exact CD0.no00_guard hno00 j hdir
    gThr_surv := fun hgPos => by
      obtain ⟨j, hj⟩ := CD0.gThr_surv hgPos
      exact ⟨j, hj.imp id (fun h => by rw [hStepTrig j]; exact h)⟩
  }
  refine ⟨CD, ⟨fun j => (hCorePerm j).length_eq.trans (hLen0.core_faces_len j), fun j => ?_⟩,
    ⟨fun _ => rfl, fun j => ?_⟩, ?_, ?_⟩
  · have hs := hLen0.step_faces_len j
    have hp := hStepPerm j
    change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j) with
      | .directSSO _ => True
      | .singlePocket _ tipSig _ _ _ fF _ _ => fF.length = tipSig.fanBlocks - tipSig.leafCount
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ fF _ => fF.length = gT + gM
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      rw [hst] at hs hp
      have hlenEq := hp.length_eq
      simp only [canonStepOf, K4CorridorStep.nonDssFaces, List.length_cons, List.length_append] at hlenEq
      dsimp only [canonStepOf]; omega
    | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fanF fanB =>
      rw [hst] at hs hp
      have hlenEq := hp.length_eq
      simp only [canonStepOf, K4CorridorStep.nonDssFaces, List.length_cons, List.length_append] at hlenEq
      dsimp only [canonStepOf]; omega
  · change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j) with
      | .directSSO _ => True
      | .singlePocket _ _ _ _ _ fanF fanB _ => fanF = canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf fanB
      | .doublePocket _ _ _ _ _ _ _ _ _ _ _ fanF fanB => fanF = canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf fanB
    cases CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rfl
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  · refine ⟨hNoLeaf0.1, fun j => ?_⟩
    have h : match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ => tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True := hNoLeaf0.2 j
    change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD0.step j) with
      | .singlePocket _ tipSig _ _ _ _ fanB _ => tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
      | _ => True
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  · have hShellSig : ∀ (xb : ℕ) (bs : List (Fin cert.B0)),
        (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E xb bs).isLp = false →
        (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E xb bs).gL = 0 ∧
        (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan E xb bs).gR = 0 := by
      intro xb bs hNLp
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan at hNLp ⊢
      cases hfind : bs.findIdx? (fun i => isLeafBlock (E.blocks i)) with
      | none => simp
      | some k => simp [hfind] at hNLp
    refine ⟨fun j hNLp => hShellSig _ _ hNLp, fun j => ?_⟩
    change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
      | .singlePocket _ tipSig _ _ _ _ _ _ =>
          tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
      | _ => True
    by_cases hBnd : CR.outerCoreApex j ∈ BoundarySites D
    · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_directSSO D hT hConn E
          hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P CR j hBnd).step := by
        simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd]
      rw [hst]; trivial
    · by_cases hSingle : CR.outerCoreApex j ∈ survivingSinglePocketSites D E
      · have hst : (st j).step = (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket D hT hConn E
            hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one P CR j hSingle).step := by
          simp [st, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep, hBnd, hSingle]
        rw [hst]
        dsimp only [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedCoreStep_of_singlePocket, canonStepOf]
        exact ⟨by unfold DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.shellSigOfFan; cases List.findIdx? _ _ <;> rfl,
          fun hNLp => hShellSig 0 _ hNLp⟩
      · have hNotS1 : (st j).step.isSinglePocket = false :=
          Bool.eq_false_iff.mpr (fun h => hSingle ((st j).isSingle_iff.mp h))
        cases hst : (st j).step with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hNotS1; cases hNotS1
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- Backward-compatible wrapper around `canonicalizeCorridorDecomp_sameCert_gThr`
for callers holding raw `K4PocketAndFanGuards D cert`. -/
noncomputable def canonicalizeCorridorDecomp_sameCert
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    { CD : K4CorridorDecomp D cert E //
      K4CorridorFaceLengths D cert E CD ∧
      K4FanFacesOrdered E hWF.no_surviving_ooo hWF.leaf4Cm4_wf CD ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ fanB _ =>
             tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
         | _ => True)) ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
          (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ _ _ =>
             tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
         | _ => True)) } :=
  canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF hNoP3 hNo00

/-- Exact surviving pocket-count projections of `canonicalizeCorridorDecomp_sameCert_gThr`. -/
theorem canonicalizeCorridorDecomp_sameCert_counts_gThr
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.sCount =
      survivingSinglePocketCount D E ∧
    (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val.c2Count =
      survivingDoublePocketCount D E := by
  dsimp only [canonicalizeCorridorDecomp_sameCert_gThr, k4CorridorDecomp_of_excised_withLengths_gThr]
  exact ⟨rfl, rfl⟩

/-- Abstract property transport for `k4CorridorDecomp_rebind_no00` (zero unfolding of `res`). -/
theorem k4CorridorDecomp_rebind_no00_props
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin cert.B0, Leaf4Cm4WellFormed E i)
    (CD0 : K4CorridorDecomp D { cert with no00 := false } E)
    (hNo00 : cert.no00 = true → ∀ j : Fin CD0.R, (CD0.step j).isDirectSSO = true →
      ¬((CD0.core_sig j).isLp = false ∧ (CD0.core_sig (finRotate CD0.R j)).isLp = false ∧
        (CD0.core_sig j).xb = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).xb = 0 ∧
        (CD0.core_sig j).g = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).g = 0))
    (hLen : K4CorridorFaceLengths D { cert with no00 := false } E CD0)
    (hOrd : @K4FanFacesOrdered D { cert with no00 := false } E hNoOOO hCm4 CD0)
    (hNL : (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD0.R, match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True))
    (hSig : (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false →
        (CD0.core_sig j).gL = 0 ∧ (CD0.core_sig j).gR = 0) ∧
      (∀ j : Fin CD0.R, match CD0.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ =>
            tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
        | _ => True)) :
    let CD := k4CorridorDecomp_rebind_no00 CD0 hNo00
    K4CorridorFaceLengths D cert E CD ∧
    K4FanFacesOrdered E hNoOOO hCm4 CD ∧
    ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
     (∀ j : Fin CD.R, match CD.step j with
       | .singlePocket _ tipSig _ _ _ _ fanB _ =>
           tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
       | _ => True)) ∧
    ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
        (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
     (∀ j : Fin CD.R, match CD.step j with
       | .singlePocket _ tipSig _ _ _ _ _ _ =>
           tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
       | _ => True)) := by
  refine ⟨⟨hLen.core_faces_len, fun j => ?_⟩,
    ⟨hOrd.1, fun j => ?_⟩,
    ⟨hNL.1, fun j => ?_⟩,
    ⟨hSig.1, fun j => ?_⟩⟩
  · have h := hLen.step_faces_len j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
  · have h := hOrd.2 j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
  · have h := hNL.2 j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  · have h := hSig.2 j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j with
    | directSSO _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- **Canonicalized Corridor Decomposition (`canonicalizeCorridorDecomp`)**:
constructs `CD: K4CorridorDecomp D cert E` directly from `(D, hT, hchk, hMatch, E,
hGuards, hConn, hCoreE, hWF, hNoP3, hNo00Case)` such that:
1. `K4CorridorFaceLengths D cert E CD` holds unconditionally;
2. `K4FanFacesOrdered E hWF.no_surviving_ooo hWF.leaf4Cm4_wf CD` holds **100% unconditionally**;
3. `CD.no00_guard` holds **100% unconditionally** for ALL `no00 = 1` covers satisfying
   `hNo00Case` (covering 15/15 real `no00 = 1` slices, including `e₁ ∈ {1, 2}`);
4. `noLeafInNonLp` and `sig_invariants` hold **100% unconditionally**! -/
noncomputable def canonicalizeCorridorDecomp
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4)) :
    { CD : K4CorridorDecomp D cert E //
      K4CorridorFaceLengths D cert E CD ∧
      K4FanFacesOrdered E hWF.no_surviving_ooo hWF.leaf4Cm4_wf CD ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ fanB _ =>
             tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
         | _ => True)) ∧
      ((∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
          (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
       (∀ j : Fin CD.R, match CD.step j with
         | .singlePocket _ tipSig _ _ _ _ _ _ =>
             tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
         | _ => True)) } := by
  let c' : K4SliceCert := { cert with no00 := false }
  have hchk' : checkK4Slice c' = true := checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hGuards' : K4PocketAndFanGuards D c' :=
    ⟨hGuards.sMin_le, hGuards.exactS_eq, hGuards.allowS1_false, hGuards.gThr_witness, hGuards.c2_price_guard⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  let res := canonicalizeCorridorDecomp_sameCert D hT hchk' hMatch' E hGuards' hConn hCoreE hWF'
    hNoP3 (K4No00Guard.of_false rfl)
  have hNo00 : cert.no00 = true → ∀ j : Fin res.val.R, (res.val.step j).isDirectSSO = true →
      ¬((res.val.core_sig j).isLp = false ∧ (res.val.core_sig (finRotate res.val.R j)).isLp = false ∧
        (res.val.core_sig j).xb = 0 ∧ (res.val.core_sig (finRotate res.val.R j)).xb = 0 ∧
        (res.val.core_sig j).g = 0 ∧ (res.val.core_sig (finRotate res.val.R j)).g = 0) :=
    fun hno00 j _ ⟨hLp1, hLp2, hXb1, hXb2, hg1, hg2⟩ => by
      have hG := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4Slice_full_guards hchk
      have hq0 : quadCapCount D = 0 := hMatch.e2_eq.trans (hG.no00_guard hno00).2.2.2.1
      have hDegFn := no00_direct_pair_deg4_inner D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hno00
      have hb0 (k : Fin res.val.R) (hlp : (res.val.core_sig k).isLp = false) (hg0 : (res.val.core_sig k).g = 0) :
          res.val.coreFanBnds k = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [res.val.coreFanBnds_len k]; simp [K4ShellSig.fanBlocks, hlp, hg0]
      have hdds0 (k : Fin res.val.R) (hxb0 : (res.val.core_sig k).xb = 0) :
          (res.val.ddsChain k).length = 0 := by
        have h := res.val.core_xb_eq k; rw [hxb0] at h; omega
      have h1 := hDegFn j (hb0 j hLp1 hg1) (hdds0 j hXb1)
      have h2 := hDegFn (finRotate res.val.R j) (hb0 _ hLp2 hg2) (hdds0 _ hXb2)
      let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
      exact no00_pair_excluded_of_deg4_inner D hT hConn hq0 (hNo00Case hno00)
        (CR.core_mem_shell j) (CR.core_mem_shell (finRotate CR.R j))
        (CR.core_adj_next j) h1.1 h2.1 h1.2 h2.2
  exact ⟨k4CorridorDecomp_rebind_no00 res.val hNo00,
    k4CorridorDecomp_rebind_no00_props hWF.no_surviving_ooo hWF.leaf4Cm4_wf res.val hNo00
      res.property.1 res.property.2.1
      ⟨res.property.2.2.1.1, fun j => by
        have h := res.property.2.2.1.2 j
        cases hst : res.val.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
      ⟨res.property.2.2.2.1, fun j => by
        have h := res.property.2.2.2.2 j
        cases hst : res.val.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

/-- Exact surviving pocket-count projections of `canonicalizeCorridorDecomp`. -/
theorem canonicalizeCorridorDecomp_counts
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4)) :
    (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.sCount =
      survivingSinglePocketCount D E ∧
    (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.c2Count =
      survivingDoublePocketCount D E := by
  dsimp only [canonicalizeCorridorDecomp, canonicalizeCorridorDecomp_sameCert,
    k4CorridorDecomp_rebind_no00, k4CorridorDecomp_of_excised_withLengths,
    k4CorridorDecomp_of_excised_withLengths_gThr]
  exact ⟨rfl, rfl⟩

/-! ## Section 5: `K4SliceParamBounds` → `K4AutoParamsDomain` (All Combinatorial Clauses Discharged) -/

/-- Decidable fan-span guard (`gMax + 2 ≤ B0`, and `effMp + 2 ≤ B0` when `maxC2 = 1`),
verified to pass on **360/360** real slices (`minB0 = 13`, `maxG = 4`, `maxEffMp = 8`). -/
@[inline] def checkRawSliceFanSpanGuard (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  let ap := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl
  let B0 := sl.B - sl.e1 - 2 * sl.e2 - sl.a
  let effMp := if ap.maxMp > 0 then ap.maxMp else 2 * ap.gMax
  decide (ap.gMax + 2 ≤ B0) &&
  (!(sl.maxC2 == 1) || decide (effMp + 2 ≤ B0))

def checkRawBundleFanSpanGuard (bun : K4RawBundle) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bun.slices.size fun i =>
    checkRawSliceFanSpanGuard bun (bun.slices.getD i default)

def checkK4BundlePayloadFanSpanGuard (bunPayload : Payload) : Bool :=
  match bunPayload.decode with
  | some rawBun =>
    match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rawBun with
    | some bun => checkRawBundleFanSpanGuard bun
    | none => false
  | none => false

def checkK4ShardPayloadsFanSpanGuard (bunPayloads : Array Payload) : Bool :=
  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx bunPayloads.size fun i =>
    match bunPayloads[i]? with
    | some p => checkK4BundlePayloadFanSpanGuard p
    | none => false

theorem checkRawSliceFanSpanGuard_of_bundlePayload
    {bunPayload : Payload} {rawBun : Array Int} {bun : K4RawBundle}
    (hGuard : checkK4BundlePayloadFanSpanGuard bunPayload = true)
    (hDec : bunPayload.decode = some rawBun)
    (hBun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rawBun = some bun)
    {si : Nat} (hsi : si < bun.slices.size) :
    checkRawSliceFanSpanGuard bun (bun.slices.getD si default) = true := by
  unfold checkK4BundlePayloadFanSpanGuard at hGuard
  rw [hDec] at hGuard; dsimp only at hGuard
  rw [hBun] at hGuard; dsimp only at hGuard
  exact (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard si hsi

theorem checkK4BundlePayloadFanSpanGuard_of_shard
    {bunPayloads : Array Payload}
    (hGuard : checkK4ShardPayloadsFanSpanGuard bunPayloads = true)
    {bi : Nat} (hbi : bi < bunPayloads.size) :
    checkK4BundlePayloadFanSpanGuard bunPayloads[bi] = true := by
  have h := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hGuard bi hbi
  simpa [Array.getElem?_eq_getElem hbi] using h

private theorem fanSpan_of_initSliceEnv {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSpan : checkRawSliceFanSpanGuard bun sl = true)
    (pi1 : Array Int) (entries : List Fc6PortEntry) :
    let cert := materializeK4SliceCert env pi1 entries
    env.p.gMax + 2 ≤ cert.B0 ∧
    (cert.maxC2 = true → (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax) + 2 ≤ cert.B0) := by
  obtain ⟨_, _, _, _, hpEq, _, hB, _, _, he1, ha, he2, _, _, _, _, _, hMaxEq, _, _⟩ :=
    initSliceEnv_wf hcache hinit
  have hB0Eq : (materializeK4SliceCert env pi1 entries).B0 = sl.B - sl.e1 - 2 * sl.e2 - sl.a := by
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert.B0
    change env.c.B - env.c.a - env.c.e1 - 2 * env.c.e2 = _
    rw [hB, he1, he2, ha]; omega
  unfold checkRawSliceFanSpanGuard at hSpan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hSpan
  refine ⟨by rw [hpEq, hB0Eq]; exact hSpan.1, fun hmc => ?_⟩
  have hmc' : (sl.maxC2 == 1) = true := hMaxEq.symm.trans hmc
  rcases hSpan.2 with hF | hLe
  · rw [hmc'] at hF; cases hF
  · rw [hpEq, hB0Eq]; exact hLe

/-- **Unconditional Single-Mode Disjointness Lemma (`a = 0`, `e₁ + e₂ = 1`)**:
whenever a fan of length `len` satisfies `len + 2 ≤ B0` and there is at most one cut block
in `E: K4ExcisedComplex D B0`, all `len + 2` boundary positions around the fan are
pairwise distinct, discharging all `a1_singleMode_ok`, `singlePocket`, and `doublePocket`
single-mode clauses simultaneously. -/
theorem singleMode_of_a0_span {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) {e1 e2 : ℕ}
    (hE1 : (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true).card = e1)
    (hE2 : (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true).card = e2)
    (hLeaf0 : (Finset.univ.filter fun i : Fin B0 => isLeafBlock (E.blocks i) = true).card = 0)
    (hSum1 : e1 + e2 = 1)
    (startPos : Fin B0) (fanB : List (Fin B0))
    (hFanGet : ∀ (t : ℕ) (ht : t < fanB.length), fanB[t]'ht = (finRotate B0)^[t] startPos)
    (hSpan : fanB.length + 2 ≤ B0) :
    let endPos := (finRotate B0)^[fanB.length] startPos
    let pL := cutPairAt E startPos
    let pR := cutPairAt E endPos
    let ck := fanB.map fun i => blockCutKind (E.blocks i)
    let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
    let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
    pL ≠ (true, true) ∧ pR ≠ (true, true) ∧
    (0 < fanB.length →
      ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
      ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
      ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)) ∧
      (∀ t < fanB.length - 1, ¬(cb.getD t false = true ∧ cb.getD (t + 1) false = true))) := by
  have hNoLeaf : ∀ i : Fin B0, isLeafBlock (E.blocks i) = false := fun i => by
    cases hL : isLeafBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hm : i ∈ Finset.univ.filter fun b : Fin B0 => isLeafBlock (E.blocks b) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
      rw [Finset.card_eq_zero.mp hLeaf0] at hm; exact (Finset.notMem_empty _ hm).elim
  have hCutEq : (Finset.univ.filter fun i : Fin B0 => E.cutBit i = true) =
      (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true) ∪
      (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have hnl := hNoLeaf i
    cases hb : E.blocks i <;> simp [K4ExcisedComplex.cutBit, K4ExcisionBlock.isCut, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hnl ⊢
  have hDisj : Disjoint
      (Finset.univ.filter fun i : Fin B0 => isSingleEarBlock (E.blocks i) = true)
      (Finset.univ.filter fun i : Fin B0 => isQuadBlock (E.blocks i) = true) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    cases hb : E.blocks i <;> simp [isSingleEarBlock, isQuadBlock, hb] at h1' h2'
  have hCutCard : (Finset.univ.filter fun i : Fin B0 => E.cutBit i = true).card = 1 := by
    rw [hCutEq, Finset.card_union_of_disjoint hDisj, hE1, hE2, hSum1]
  have hCutUniq : ∀ i j : Fin B0, E.cutBit i = true → E.cutBit j = true → i = j := by
    intro i j hi hj
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hCutCard
    have hi' : i ∈ ({x} : Finset (Fin B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hj' : j ∈ ({x} : Finset (Fin B0)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm
  have hRotNe : ∀ (a b : ℕ) (p : Fin B0), a < b → b - a < B0 →
      (finRotate B0)^[a] p ≠ (finRotate B0)^[b] p := by
    intro a b p hab hdiff hEq
    have hv := congrArg Fin.val hEq
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
    have hp := p.isLt
    have hsub : (p.val + b) % B0 = (p.val + a) % B0 := hv.symm
    have h0 : (b - a) % B0 = 0 := by
      have h1 : ((p.val + b) + (B0 - (p.val + a) % B0)) % B0 =
          ((p.val + a) + (B0 - (p.val + a) % B0)) % B0 := by
        rw [Nat.add_mod, hsub, ← Nat.add_mod]
      have hR : ((p.val + a) + (B0 - (p.val + a) % B0)) % B0 = 0 := by
        have hlt := Nat.mod_lt (p.val + a) (by omega : 0 < B0)
        rw [Nat.add_mod (p.val + a)]
        by_cases hz : (p.val + a) % B0 = 0
        · simp [hz]
        · rw [show (B0 - (p.val + a) % B0) % B0 = B0 - (p.val + a) % B0 from Nat.mod_eq_of_lt (by omega),
            show (p.val + a) % B0 + (B0 - (p.val + a) % B0) = B0 by omega, Nat.mod_self]
      have hL : ((p.val + b) + (B0 - (p.val + a) % B0)) % B0 = (b - a) % B0 := by
        have hEq1 : p.val + b + (B0 - (p.val + a) % B0) =
            (b - a) + ((p.val + a) + (B0 - (p.val + a) % B0)) := by omega
        rw [hEq1, Nat.add_mod, hR, Nat.add_zero, Nat.mod_mod]
      rwa [hL, hR] at h1
    rw [Nat.mod_eq_of_lt hdiff] at h0; omega
  have hPairNe : ∀ pos : Fin B0, cutPairAt E pos ≠ (true, true) := fun pos hEq => by
    have h1 : E.cutBit ((finRotate B0).symm pos) = true := congrArg Prod.fst hEq
    have h2 : E.cutBit pos = true := congrArg Prod.snd hEq
    have hEqIdx := hCutUniq _ _ h1 h2
    have hpos : (finRotate B0)^[0] ((finRotate B0).symm pos) = (finRotate B0)^[1] ((finRotate B0).symm pos) := by
      rw [Function.iterate_zero_apply, Function.iterate_one, (finRotate B0).apply_symm_apply]; exact hEqIdx
    exact hRotNe 0 1 ((finRotate B0).symm pos) (by omega) (by omega) hpos
  let p0 : Fin B0 := (finRotate B0).symm startPos
  have hp0_succ (t : ℕ) : (finRotate B0)^[t + 1] p0 = (finRotate B0)^[t] startPos := by
    rw [Function.iterate_succ_apply]; dsimp only [p0]; rw [(finRotate B0).apply_symm_apply]
  have hCutBitOfKind : ∀ i : Fin B0, E.cutBit i = decide (blockCutKind (E.blocks i) ≠ .ord) := fun i => by
    have hnl := hNoLeaf i
    cases hb : E.blocks i <;> simp [K4ExcisedComplex.cutBit, K4ExcisionBlock.isCut, blockCutKind, isLeafBlock, hb] at hnl ⊢
  have hcTotEx : 1 ≤ ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length +
      ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length →
      ∃ t < fanB.length, E.cutBit ((finRotate B0)^[t + 1] p0) = true := by
    intro hpos
    have hex : ∃ k ∈ fanB.map (fun i => blockCutKind (E.blocks i)), k = .ear1 ∨ k = .quad2 := by
      by_cases h1 : 0 < ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length
      · obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos h1
        have hk' := List.mem_filter.mp hk
        exact ⟨k, hk'.1, Or.inl (beq_iff_eq.mp hk'.2)⟩
      · have h2 : 0 < ((fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length := by omega
        obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos h2
        have hk' := List.mem_filter.mp hk
        exact ⟨k, hk'.1, Or.inr (beq_iff_eq.mp hk'.2)⟩
    obtain ⟨k, hkMem, hk12⟩ := hex
    obtain ⟨i, hiMem, hiEq⟩ := List.mem_map.mp hkMem
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hiMem
    refine ⟨t, ht, ?_⟩
    rw [hp0_succ t, ← hFanGet t ht, hCutBitOfKind]
    rcases hk12 with rfl | rfl <;> simp [hiEq]
  refine ⟨hPairNe startPos, hPairNe ((finRotate B0)^[fanB.length] startPos), fun hLenPos => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hpL1, hc1⟩
    obtain ⟨t, ht, hct⟩ := hcTotEx hc1
    have hEq := hCutUniq p0 ((finRotate B0)^[t + 1] p0) hpL1 hct
    exact hRotNe 0 (t + 1) p0 (by omega) (by omega) hEq
  · rintro ⟨hpR2, hpL1 | hc1⟩
    · have hpR2' : E.cutBit ((finRotate B0)^[fanB.length + 1] p0) = true := by
        rw [hp0_succ]; exact hpR2
      have hEq := hCutUniq p0 ((finRotate B0)^[fanB.length + 1] p0) hpL1 hpR2'
      exact hRotNe 0 (fanB.length + 1) p0 (by omega) (by omega) hEq
    · obtain ⟨t, ht, hct⟩ := hcTotEx hc1
      have hpR2' : E.cutBit ((finRotate B0)^[fanB.length + 1] p0) = true := by
        rw [hp0_succ]; exact hpR2
      have hEq := hCutUniq ((finRotate B0)^[t + 1] p0) ((finRotate B0)^[fanB.length + 1] p0) hct hpR2'
      exact hRotNe (t + 1) (fanB.length + 1) p0 (by omega) (by omega) hEq
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hPairNe startPos (Prod.ext h1 h2)
    · exact hPairNe ((finRotate B0)^[fanB.length] startPos) (Prod.ext h1 h2)
  · intro t ht ⟨hb1, hb2⟩
    have ht1 : t < fanB.length := by omega
    have ht2 : t + 1 < fanB.length := by omega
    have hc1 : E.cutBit ((finRotate B0)^[t + 1] p0) = true := by
      rw [hp0_succ, ← hFanGet t ht1, hCutBitOfKind]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < (fanB.map _).length by simpa using ht1)] using hb1
    have hc2 : E.cutBit ((finRotate B0)^[t + 2] p0) = true := by
      rw [hp0_succ, ← hFanGet (t + 1) ht2, hCutBitOfKind]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t + 1 < (fanB.map _).length by simpa using ht2)] using hb2
    exact hRotNe (t + 1) (t + 2) p0 (by omega) (by omega) (hCutUniq _ _ hc1 hc2)

/-- **Unconditional `gb_in_gbs` for `a = 0`**: every `CD.gbPrev j` and `CD.gbNext j`
lies in `env.gbs.toList = [0, 1, 2]`. -/
theorem gb_in_gbs_of_a0 {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0) :
    ∀ j : Fin CD.R, CD.gbPrev j ∈ env.gbs.toList ∧ CD.gbNext j ∈ env.gbs.toList := by
  obtain ⟨_, _, _, _, hpEq, _, _, _, _, _, haEq, _, _, _, _, _, _, _, _, _⟩ := initSliceEnv_wf hcache hinit
  have hex := initSliceEnv_extra_fields hinit
  have hpa0 : env.p.a = 0 := by
    have hca0 : env.c.a = 0 := ha0
    rw [hpEq]; change sl.a = 0; omega
  have hgbs : env.gbs.toList = [0, 1, 2] := by
    rw [hex.2.2.2.2.2.2.2.2.1]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs; simp [hpa0]
  have hmem_le2 : ∀ n : ℕ, n ≤ 2 → n ∈ ([0, 1, 2] : List ℕ) := by
    intro n hn; interval_cases n <;> simp
  intro j
  rw [hgbs]
  refine ⟨hmem_le2 _ ?_, hmem_le2 _ ?_⟩
  · unfold K4CorridorDecomp.gbPrev
    cases CD.step ((finRotate CD.R).symm j) with
    | directSSO _ => simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha0]
    | singlePocket _ _ _ _ _ _ _ _ => simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha0]
    | doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
      cases orient <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.gb2]
  · unfold K4CorridorDecomp.gbNext
    cases CD.step j with
    | directSSO _ => simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha0]
    | singlePocket _ _ _ _ _ _ _ _ => simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha0]
    | doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
      cases orient <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.ga1]

/-- Any deep site adjacent to a shell site in a `d ≥ 2` cover with `deepDegree D v ≥ 1`
necessarily has `1 ≤ deepBranchCount D v` (a deep vertex cannot be adjacent to both a
deep site and a shell site without an incident `DDS` face!). -/
private theorem deepBranchCount_pos_of_shell_adj (D : RadialStrictVoronoiCover 30 radius)
    {v s : Fin D.m} (hv : v ∈ DeepSites D) (hs : s ∈ ShellSites D)
    (hadj : VoronoiAdjacent D.center v s) (hDeepDegPos : 1 ≤ deepDegree D v) :
    1 ≤ deepBranchCount D v := by
  have hvInt : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hvNb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hvInt
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := siteDegree D v) D.normalizedCover hvNb rfl
  have hF_verts (i : Fin (siteDegree D v)) :
      (F i).val.val = {v, (u i).val, (u (finRotate _ i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hvNb (u i)).complete_faces, (hcyc i).1]
  have hu_inj : Function.Injective (fun i => (u i).val) := fun i1 i2 h => by
    have hF : F i1 = F i2 := by rw [(hcyc i1).2, (hcyc i2).2, Subtype.ext h]
    exact F.injective hF
  have hu_img : Finset.univ.image (fun i => (u i).val) = neighbors D.center v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨iS, _, hiS⟩ := Finset.mem_image.mp (hu_img.symm ▸
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  obtain ⟨d', hd'Mem⟩ := Finset.card_pos.mp hDeepDegPos
  obtain ⟨hd'Nbr, hd'Deep⟩ := Finset.mem_inter.mp hd'Mem
  obtain ⟨iD, _, hiD⟩ := Finset.mem_image.mp (hu_img.symm ▸ hd'Nbr)
  -- Walk from `iD` (deep) toward `iS` (not deep) to find first transition `(deep, not-deep)`.
  have hEx : ∃ i : Fin (siteDegree D v), (u i).val ∈ DeepSites D ∧ (u (finRotate _ i)).val ∉ DeepSites D := by
    by_contra hAll; push Not at hAll
    have hInd : ∀ t : ℕ, (u ((finRotate (siteDegree D v))^[t] iD)).val ∈ DeepSites D := fun t => by
      induction t with
      | zero => simpa [hiD] using hd'Deep
      | succ m ih => rw [Function.iterate_succ_apply']; exact hAll _ ih
    let dist := (iS.val + siteDegree D v - iD.val) % siteDegree D v
    have hreach : (finRotate (siteDegree D v))^[dist] iD = iS := by
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
      have h1 := iD.isLt; have h2 := iS.isLt
      dsimp only [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iD.val + (iS.val + siteDegree D v - iD.val) = iS.val + siteDegree D v by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hSdeep : s ∈ DeepSites D := by rw [← hiS, ← hreach]; exact hInd dist
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs hSdeep
  obtain ⟨i, hi1, hi2⟩ := hEx
  have hfDds : (F i).val ∈ ddsFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
      rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hi2 hxD).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr (Or.inl rfl), hi1⟩
    rw [hEq, Finset.card_pair (u i).property.1]
  have hPos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hF_verts i]; simp⟩, hfDds⟩⟩
  have h2 := (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv).1
  omega

/-- Helper: membership in `foldl push` starting from any array. -/
private theorem mem_foldl_push_of_mem {α β : Type} (l : List β) (init : Array α)
    (f : Array α → β → Array α)
    (hmono : ∀ (a : Array α) (b : β) (x : α), x ∈ a.toList → x ∈ (f a b).toList) :
    ∀ (x : α), x ∈ init.toList → x ∈ (l.foldl f init).toList := by
  induction l generalizing init with
  | nil => intro x hx; exact hx
  | cons b rest ih =>
    intro x hx; exact ih (f init b) x (hmono init b x hx)

private theorem mem_foldl_of_step {α β : Type} (l : List β) (init : Array α)
    (f : Array α → β → Array α)
    (hmono : ∀ (a : Array α) (b : β) (x : α), x ∈ a.toList → x ∈ (f a b).toList)
    {b0 : β} (hb0 : b0 ∈ l) {x : α}
    (hstep : ∀ a : Array α, x ∈ (f a b0).toList) :
    x ∈ (l.foldl f init).toList := by
  induction l generalizing init with
  | nil => cases hb0
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb0 with rfl | hrest
    · exact mem_foldl_push_of_mem rest (f init b0) f hmono x (hstep init)
    · exact ih (f init b) hrest

/-- Every deep vertex `v` in a cover has `deepDssCount D v ≤ shellCount D` and
`deepDegree D v + 1 ≤ deepCount D`. -/
theorem deep_counts_bounds (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v + DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v ≤ shellCount D ∧
    deepDegree D v + 1 ≤ deepCount D := by
  have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
  have hSubS : neighbors D.center v \ DeepSites D ⊆ ShellSites D := by
    intro w hw
    obtain ⟨hwN, hwND⟩ := Finset.mem_sdiff.mp hw
    have hadj : VoronoiAdjacent D.center v w :=
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hwN
    have hwNotB : w ∉ BoundarySites D := fun hwB => by
      have hvSpec := (mem_DeepSites_iff D v).mp hv
      exact hvSpec.2 w hwB hadj
    have hwInt : w ∈ D.interiorSites := (mem_interiorSites_iff D w).mpr hwNotB
    by_contra hwNS
    have hwD : w ∈ DeepSites D := by
      refine (mem_DeepSites_iff D w).mpr ⟨hwInt, fun u huB hwu => ?_⟩
      exact hwNS ((mem_ShellSites_iff D w).mpr ⟨hwInt, u, huB, hwu⟩)
    exact hwND hwD
  have hDiffCard : (neighbors D.center v \ DeepSites D).card +
      (neighbors D.center v ∩ DeepSites D).card = (neighbors D.center v).card :=
    Finset.card_sdiff_add_card_inter _ _
  have h1 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v + DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v ≤ shellCount D := by
    have hc := Finset.card_le_card hSubS
    rw [ShellSites_card] at hc
    change (neighbors D.center v \ DeepSites D).card + deepDegree D v = siteDegree D v at hDiffCard
    omega
  have hSubD : neighbors D.center v ∩ DeepSites D ⊆ (DeepSites D).erase v := by
    intro w hw
    obtain ⟨hwN, hwD⟩ := Finset.mem_inter.mp hw
    have hne : w ≠ v := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hwN).1.symm
    exact Finset.mem_erase.mpr ⟨hne, hwD⟩
  have h2 : deepDegree D v + 1 ≤ deepCount D := by
    have hc := Finset.card_le_card hSubD
    rw [Finset.card_erase_of_mem hv, DeepSites_card] at hc
    have hpos : 1 ≤ deepCount D := by
      rw [← DeepSites_card]; exact Finset.card_pos.mpr ⟨v, hv⟩
    change deepDegree D v ≤ deepCount D - 1 at hc
    omega
  exact ⟨h1, h2⟩

/-- **Minimal Genuine Slice-Parameter Bounds (`a = 0`)**:
captures ONLY the genuine per-slice finite-cutoff parameters (`gMax`, `reg`, `s1gMax`,
`maxMp`, `degDMin`/`degDMax`/`degCap`, `factoredC6` port entry, `intCore` isomorphism),
after ALL structural, combinatorial, `gb_in_gbs`, `singleMode`, `noP3 (m=30)`, `no00`,
`K4FanFacesOrdered`, and `K4OnlineKeyLabeling` obligations are discharged unconditionally. -/
structure K4SliceParamBoundsA0
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  core_g_le : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax
  reg_ok : env.p.reg = 0 →
    (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
      | _ => True)
  singlePocket_g_le : ∀ j : Fin CD.R, match CD.step j with
    | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
    | _ => True
  doublePocket_g_le : ∀ j : Fin CD.R, match CD.step j with
    | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
        let effMp := if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax
        gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ gT + gM ≤ effMp
    | _ => True
  deep_deg_bounds : ∀ v ∈ DeepSites D,
    env.p.degDMin ≤ siteDegree D v ∧
    (cert.d ≥ 2 → env.p.degDMin ≤ env.p.degCap) ∧
    4 ≤ env.p.degCap ∧
    (env.p.degDMax > 0 → min (siteDegree D v) env.p.degCap ≤ env.p.degDMax) ∧
    (cert.d = 1 → siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) ∧
    (cert.d = 1 → env.p.pruneD1 = true →
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
    (cert.d ≥ 2 → DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v = 0 →
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
      (env.tauAllIdx.getOpt (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v)).isSome)
  fc6_weights_ok : env.p.factoredC6 = 1 → ∀ j : Fin CD.R,
    match CD.step j with
    | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
        let s1 := DPState.ofShellSig (CD.core_sig j)
        let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let pL := cutPairAt E (CD.stepStartPos j)
        let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
        ∃ (idx : Nat) (hidx : idx < entries.length),
          let ent := entries[idx]'hidx
          ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
          ent.pLi = pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
          ent.pRi = pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
          (∀ t < gT + gM,
            let bp := if t == 0 then (if pL.1 then 1 else 0)
                      else (if cb.getD (t - 1) false then 1 else 0)
            let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                      else (if pR.2 then 1 else 0)
            (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
    | _ => True
  intCore_domain : cert.useIntCore = true →
    ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin cert.d ≃ DeepSites D),
      r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
      r.fv = (dddFaces D).card ∧
      r.toIntCoreTuple ∉ cert.exclCoreTuples ∧
      (∀ i : Fin cert.d,
        r.taus.getD i.val default = DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D (e i).val) ∧
      List.Perm (r.dddFs.toList.map env.faceSlotOf)
        ((dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env)) ∧
      (cert.mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
        (if isXb0 then 2 else 1) ≤ DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v →
        (onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0 <
          cert.mAlphaList.size ∧
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
          ((onlineAutomatonSchema env entries).mAlphaIdxOf (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepTauOf D env v) isXb0) r = true)

/-- **Full `K4AutoParamsDomain` Constructor (`a = 0`)**:
discharges EVERY structural/combinatorial field of `FlowDuality.WitnessConstruction.K4AutoParamsDomain`
(`gb_in_gbs`, `a1_singleMode_ok`, `step_bounds` single-mode & non-leaf, `deep_tau_mem`,
`corridor_tau_bnd`, `condC_domain`) from `K4SliceParamBoundsA0` + `checkRawSliceFanSpanGuard`. -/
theorem k4AutoParamsDomain_of_paramBoundsA0
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSpan : checkRawSliceFanSpanGuard bun sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hC2Zero : (materializeK4SliceCert env pi1 entries).maxC2 = false → CD.c2Count = 0)
    (hSigInv :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
        (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ =>
            tipSig.xb = 0 ∧ (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0)
        | _ => True))
    (hPB : K4SliceParamBoundsA0 D (materializeK4SliceCert env pi1 entries) E env entries CD) :
    K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD := by
  let cert := materializeK4SliceCert env pi1 entries
  obtain ⟨_, _, _, _, hpEq, _, _, _, hdEq, _, haEq, _, _, hfHiEq, _, _, _, _, _, _⟩ :=
    initSliceEnv_wf hcache hinit
  obtain ⟨_, _, _, _, hTauBndEq, _, _, hTauAllEq, _, _⟩ := initSliceEnv_extra_fields hinit
  have hSpanB := fanSpan_of_initSliceEnv hcache hinit hSpan pi1 entries
  have hca0 : env.c.a = 0 := ha0
  have hpa0 : env.p.a = 0 := by rw [hpEq]; change sl.a = 0; omega
  have hcd_eq : env.c.d = cert.d := rfl
  have hpd_eq : env.p.d = cert.d := by rw [hpEq]; change sl.d = env.c.d; exact hdEq.symm
  have hpfHi_eq : env.p.fHi = env.c.fHi := by rw [hpEq]; change sl.fHi = env.c.fHi; exact hfHiEq.symm
  have hNoLeaf : ∀ i : Fin cert.B0, isLeafBlock (E.blocks i) = false := fun i => by
    have h0 : (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card = 0 :=
      CD.leaf_blocks_count.trans ha0
    cases hL : isLeafBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hm : i ∈ Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty _ hm).elim
  have hTauBnd_mem : ∀ deg : ℕ, 4 ≤ deg → 4 ≤ env.p.degCap →
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min deg env.p.degCap) ∈ env.tauBnd.toList := by
    intro deg hdeg hcap4
    rw [hTauBndEq]
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd
    have hlo : (if env.p.a == 1 then (if env.p.d == 1 then min env.p.degDMin env.p.degCap else env.p.degDMin) else 4) = 4 := by
      simp [hpa0]
    rw [hlo]
    have hnotLt : ¬ env.p.degCap < 4 := by omega
    simp only [hnotLt, ↓reduceIte, Array.toList_map, List.mem_map, List.mem_range]
    exact ⟨min deg env.p.degCap - 4, by omega, by congr 1; omega⟩
  have hTauAll_of_tauBnd : ∀ (v : Fin D.m) (hv : v ∈ DeepSites D),
      (env.c.d = 1 ∨ 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v) →
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
    intro v hv hbd
    have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
    have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
    have hDB := hPB.deep_deg_bounds v hv
    by_cases hpr : (env.p.d == 1 && env.p.pruneD1) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpr
      exact hDB.2.2.2.2.2.1 (hpd_eq ▸ hpr.1) hpr.2
    · rw [hTauAllEq]
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf
      simp only [hpr, Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.mem_append]
      left
      have hvkEq : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf
        simp only [hbd, ↓reduceIte, hpart.2.2]
      rw [hvkEq, ← hTauBndEq]
      exact hTauBnd_mem (siteDegree D v) hdeg4 hDB.2.2.1
  have hCore_stepEnd (j : Fin CD.R) :
      CD.coreStartPos (finRotate CD.R j) = (finRotate cert.B0)^[(CD.step j).fanBnds.length] (CD.stepStartPos j) := by
    have htot : (((List.finRange CD.R).map fun j' =>
        (CD.coreFanBnds j').length + ((CD.step j').fanBnds).length).sum) = cert.B0 := by
      have hlen := congrArg List.length CD.bnds_cyclic
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map, List.length_map, List.length_finRange] at hlen
      simpa only [List.length_append] using hlen
    dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.stepStartPos, K4CorridorDecomp.coreBndOffset]
    rw [← Function.iterate_add_apply, Nat.add_comm ((CD.step j).fanBnds.length), Nat.add_assoc]
    by_cases hlt : j.val + 1 < CD.R
    · have hrotVal : (finRotate CD.R j).val = j.val + 1 := by
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_eq_of_lt hlt]
      rw [hrotVal, List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
        List.map_append, List.sum_append]
      simp [List.getElem_finRange, Fin.eta]; rfl
    · have hjLast : j.val + 1 = CD.R := by have := j.isLt; omega
      have hrotVal : (finRotate CD.R j).val = 0 := by
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hjLast, Nat.mod_self]
      rw [hrotVal, List.take_zero, List.map_nil, List.sum_nil, Function.iterate_zero_apply]
      have hfull : ((List.finRange CD.R).take j.val).map (fun j' => (CD.coreFanBnds j').length + (CD.step j').fanBnds.length) ++
          [(CD.coreFanBnds j).length + (CD.step j).fanBnds.length] =
          (List.finRange CD.R).map (fun j' => (CD.coreFanBnds j').length + (CD.step j').fanBnds.length) := by
        have ht1 := List.take_add_one (l := List.finRange CD.R) (i := j.val)
        rw [hjLast, List.take_of_length_le (by simp), List.getElem?_eq_getElem (by simp),
          Option.toList_some] at ht1
        conv_rhs => rw [ht1]
        simp [List.getElem_finRange, Fin.eta]
      have hsumEq : (((List.finRange CD.R).take j.val).map fun j' =>
            (CD.coreFanBnds j').length + (CD.step j').fanBnds.length).sum +
            ((CD.coreFanBnds j).length + (CD.step j).fanBnds.length) = cert.B0 := by
        have := congrArg List.sum hfull
        simpa [List.sum_append, htot] using this
      rw [hsumEq]
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt CD.bnds_start.isLt]
  refine {
    core_sig_bounds := fun j => by
      have hNLp : (CD.core_sig j).isLp = false := CD.core_lp_guard ha0 j
      refine ⟨(fun ha1 => by omega),
        (fun _ => ⟨hPB.core_g_le j, (hSigInv.1 j hNLp).1, (hSigInv.1 j hNLp).2⟩),
        (fun hLp => by rw [hNLp] at hLp; cases hLp),
        (fun hreg => by simp only [hpa0]; exact (hPB.reg_ok hreg).1 j)⟩
    gb_in_gbs := gb_in_gbs_of_a0 hcache hinit D E CD ha0
    a1_singleMode_ok := fun hsum1 _ j hNLp => by
      have hlen : (CD.coreFanBnds j).length = (CD.core_sig j).g := by
        rw [CD.coreFanBnds_len j]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp]
      have hsm := singleMode_of_a0_span E CD.ear1_blocks_count CD.quad2_blocks_count
        (CD.leaf_blocks_count.trans ha0) hsum1 (CD.coreStartPos j) (CD.coreFanBnds j)
        (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.coreFanBnds_getElem CD j) (by have := hPB.core_g_le j; omega)
      have hend : (finRotate cert.B0)^[(CD.coreFanBnds j).length] (CD.coreStartPos j) = CD.stepStartPos j :=
        (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepStartPos_eq_iterate CD j).symm
      rw [hend] at hsm
      exact ⟨fun _ => hsm.1, fun hgPos => by
        have h := hsm.2.2 (by omega)
        exact ⟨h.1, h.2.1, h.2.2.1⟩⟩
    step_bounds := fun j => by
      have hS1g := hPB.singlePocket_g_le j
      have hS2g := hPB.doublePocket_g_le j
      have hSigSt := hSigInv.2 j
      have hSL := CD.step_len_ok j
      cases hst : CD.step j with
      | directSSO _ => exact fun h => by omega
      | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        rw [hst] at hS1g hSigSt hSL
        have hNLp : tipSig.isLp = false := hSL.2.2 ha0
        refine ⟨fun h => by omega, hSigSt.1, fun _ => ?_, fun hLp => by rw [hNLp] at hLp; cases hLp⟩
        refine ⟨hS1g, (hSigSt.2 hNLp).1, (hSigSt.2 hNLp).2,
          fun _ hreg => by have hr := (hPB.reg_ok hreg).2 j; rw [hst] at hr; exact hr,
          fun hsum1 _ => ?_⟩
        have hlen : fanB.length = tipSig.g := by
          rw [hSL.1]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp]
        have hget : ∀ (t : ℕ) (ht : t < fanB.length), fanB[t]'ht = (finRotate cert.B0)^[t] (CD.stepStartPos j) := by
          intro t ht
          have h := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepFanBnds_getElem CD j t (by rw [hst]; exact ht)
          simpa [hst, K4CorridorStep.fanBnds] using h
        have hsm := singleMode_of_a0_span E CD.ear1_blocks_count CD.quad2_blocks_count
          (CD.leaf_blocks_count.trans ha0) hsum1 (CD.stepStartPos j) fanB hget
          (by have : tipSig.g ≤ env.p.gMax := le_trans hS1g (Nat.min_le_left _ _); omega)
        have hend : (finRotate cert.B0)^[fanB.length] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
          have := hCore_stepEnd j; rw [hst] at this; exact this.symm
        rw [hend] at hsm
        exact ⟨fun _ => hsm.1, fun hgPos => by
          have h := hsm.2.2 (by omega)
          exact ⟨h.1, h.2.1, h.2.2.1⟩⟩
      | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
        rw [hst] at hS2g hSL
        have hmc : cert.maxC2 = true := by
          by_contra hF; push Not at hF
          have hc2 := hC2Zero (Bool.eq_false_iff.mpr hF)
          have hpos : 0 < ((List.finRange CD.R).filter fun k => (CD.step k).isDoublePocket).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
          rw [CD.doublePocket_count_eq, hc2] at hpos; omega
        refine ⟨hca0, hS2g.1, hS2g.2.1, hS2g.2.2, fun i _ => hNoLeaf i, fun hsum1 => ?_, fun hfc6 => ?_⟩
        · have hget : ∀ (t : ℕ) (ht : t < fanB.length), fanB[t]'ht = (finRotate cert.B0)^[t] (CD.stepStartPos j) := by
            intro t ht
            have h := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepFanBnds_getElem CD j t (by rw [hst]; exact ht)
            simpa [hst, K4CorridorStep.fanBnds] using h
          have hsm := singleMode_of_a0_span E CD.ear1_blocks_count CD.quad2_blocks_count
            (CD.leaf_blocks_count.trans ha0) hsum1 (CD.stepStartPos j) fanB hget
            (by have := hSpanB.2 hmc; omega)
          have hend : (finRotate cert.B0)^[fanB.length] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
            have := hCore_stepEnd j; rw [hst] at this; exact this.symm
          rw [hend] at hsm
          have h := hsm.2.2 (by omega)
          refine ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (by omega)⟩
        · have hfc := hPB.fc6_weights_ok hfc6 j
          rw [hst] at hfc; exact hfc
    deep_tau_mem := fun v hv => by
      by_cases hbd : env.c.d = 1 ∨ 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v
      · exact hTauAll_of_tauBnd v hv hbd
      · push Not at hbd
        have hdPos : 1 ≤ env.c.d := by
          change 1 ≤ (materializeK4SliceCert env pi1 entries).d
          rw [← hMatch.d_eq, ← DeepSites_card]; exact Finset.card_pos.mpr ⟨v, hv⟩
        exact ((hPB.deep_deg_bounds v hv).2.2.2.2.2.2 (show (materializeK4SliceCert env pi1 entries).d ≥ 2 by change env.c.d ≥ 2; omega) (by omega)).1
    corridor_tau_bnd := fun j v hvMem => by
      have hvD : v ∈ DeepSites D := CD.ddsVerts_mem j v hvMem
      have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hvD)
      have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hvD
      have hDB := hPB.deep_deg_bounds v hvD
      have hbd : env.c.d = 1 ∨ 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v := by
        rcases CD.deep_euler with hd1 | ⟨_, hDeepDegPos⟩
        · exact Or.inl hd1
        · right
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hvMem
          have hlen := CD.ddsVerts_len j
          by_cases h0 : (CD.ddsChain j).length = 0
          · have hr0 : r = 0 := by omega
            subst hr0
            have hlast := CD.ddsVerts_last j
            have hget0 : (CD.ddsVerts j)[0]'hr = CD.deepRight j := by
              rw [List.getLast?_eq_getElem?, show (CD.ddsVerts j).length - 1 = 0 by omega,
                List.getElem?_eq_getElem hr] at hlast
              exact Option.some.inj hlast
            have hadj : VoronoiAdjacent D.center (CD.deepRight j) (CD.core j) := by
              have hne : CD.deepRight j ≠ CD.core j := fun h =>
                Finset.disjoint_left.mp (disjoint_shell_deep D)
                  (ShellSites_subset_interior D |> fun _ => (Finset.mem_sdiff.mp (CD.core_surv j)).1)
                  (h ▸ CD.deepRight_mem j)
              exact adjacent_of_face D (CD.dssFace j) hne
                (by rw [CD.dssFace_verts j]; simp) (by rw [CD.dssFace_verts j]; simp)
            rw [hget0]
            exact deepBranchCount_pos_of_shell_adj D (CD.deepRight_mem j)
              (Finset.mem_sdiff.mp (CD.core_surv j)).1 hadj (hDeepDegPos _ (CD.deepRight_mem j))
          · have hfc : ∃ f ∈ ddsFaces D, (CD.ddsVerts j)[r]'hr ∈ f.val := by
              by_cases hrl : r < (CD.ddsChain j).length
              · refine ⟨(CD.ddsChain j)[r]'hrl, ?_, by rw [CD.ddsChain_face_verts j r hrl]; simp⟩
                exact Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
                  (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hrl⟩))
              · have hrl' : r - 1 < (CD.ddsChain j).length := by omega
                have hEqIdx : r - 1 + 1 = r := by omega
                refine ⟨(CD.ddsChain j)[r - 1]'hrl', ?_, ?_⟩
                · exact Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
                    (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hrl'⟩))
                · rw [CD.ddsChain_face_verts j (r - 1) hrl']; simp [hEqIdx]
            obtain ⟨f, hfDds, hvf⟩ := hfc
            have hpos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D ((CD.ddsVerts j)[r]'hr) :=
              Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf⟩, hfDds⟩⟩
            omega
      have hvkEq : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf
        simp only [hbd, ↓reduceIte, hpart.2.2]
      rw [hvkEq]
      exact hTauBnd_mem (siteDegree D v) hdeg4 hDB.2.2.1
    condC_domain := fun hIcF v hv => by
      have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
      have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
      have hDB := hPB.deep_deg_bounds v hv
      have hCB := deep_counts_bounds D hv
      have hUseIcF : env.c.useIc = false := hIcF
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems
      rw [hUseIcF]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : env.c.d = 1
      · simp only [hd1, beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
        have hdd0 : deepDegree D v = 0 := by have := hCB.2; rw [hMatch.d_eq] at this; change deepDegree D v + 1 ≤ env.c.d at this; omega
        have hb0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v = 0 := by omega
        have hr0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v = 0 := by omega
        have htEq : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v = siteDegree D v := by omega
        have hhi := hDB.2.2.2.2.1 hd1
        have hlo := hDB.1
        refine ⟨siteDegree D v - env.p.degDMin, by omega, ?_⟩
        have hsum : env.p.degDMin + (siteDegree D v - env.p.degDMin) = siteDegree D v := by omega
        rw [hsum, htEq, hb0, hr0]
        congr 1
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf
        simp [htEq, hb0, hr0]
      · have hd1F : (env.c.d == 1) = false := beq_false_of_ne hd1
        simp only [hd1F, Bool.false_eq_true, ↓reduceIte, Array.toList_filterMap, List.mem_filterMap]
        have hK_eq : shellCount D = env.c.K := by have := hMatch.K_eq; rw [ha0] at this; exact this
        have hd_eq : deepCount D = env.c.d := hMatch.d_eq
        have hd2 : 2 ≤ env.c.d := by
          have : 1 ≤ deepCount D := by rw [← DeepSites_card]; exact Finset.card_pos.mpr ⟨v, hv⟩
          omega
        have hr_le_fHi : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v ≤ env.c.fHi := by
          have h1 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v ≤ (dddFaces D).card :=
            Finset.card_le_card (fun f hf => (Finset.mem_filter.mp hf).2)
          exact le_trans h1 hMatch.f_le
        by_cases hb0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v = 0
        · -- Interior deep vertex (`b = 0`, `t = 0`, `r = siteDegree D v ≥ 4`)
          have hddPos : 1 ≤ deepDegree D v := by
            rcases CD.deep_euler with h | ⟨_, hPos⟩
            · exact (hd1 h).elim
            · exact hPos v hv
          have ht0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v = 0 := by
            by_contra hne
            have hpos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v := by omega
            obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
            have hfDss : f ∈ dssFaces D := (Finset.mem_filter.mp hf).2
            have hvf : v ∈ f.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hcard1 : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfDss).2
            have hfSdiff : (f.val \ DeepSites D).card = 2 := by
              have h1 := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
              have h3 : f.val.card = 3 := D.face_card f
              omega
            obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (f.val \ DeepSites D).card)
            obtain ⟨hsf, hsND⟩ := Finset.mem_sdiff.mp hs
            have hvs : v ≠ s := fun h => hsND (h ▸ hv)
            have hadj : VoronoiAdjacent D.center v s := adjacent_of_face D f hvs hvf hsf
            have hsNotB : s ∉ BoundarySites D := fun hsB => ((mem_DeepSites_iff D v).mp hv).2 s hsB hadj
            have hsInt : s ∈ D.interiorSites := (mem_interiorSites_iff D s).mpr hsNotB
            have hsSh : s ∈ ShellSites D := by
              by_contra hsNS
              exact hsND ((mem_DeepSites_iff D s).mpr ⟨hsInt, fun u huB hsu =>
                hsNS ((mem_ShellSites_iff D s).mpr ⟨hsInt, u, huB, hsu⟩)⟩)
            have := deepBranchCount_pos_of_shell_adj D hv hsSh hadj hddPos
            omega
          have hrEq : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v = siteDegree D v := by omega
          have hrLtD : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v < env.c.d := by
            have := hCB.2; omega
          have hfHi4 : 4 ≤ env.c.fHi := by omega
          have hPushMem : ∀ {α : Type} (a : Array α) (y z : α), z ∈ a.toList → z ∈ (a.push y).toList :=
            fun a y z hz => Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inl (Array.mem_toList_iff.mp hz)))
          have hInTup : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v),
              0, 0, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v) ∈
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).toList := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples
            have hmono3 : ∀ (a : Array _) (b : ℕ) (x : _), x ∈ a.toList →
                x ∈ ((List.range (min (env.c.d - (1 + b)) (env.c.fHi + 1))).foldl (init := a) fun acc2 r =>
                  (List.range (env.c.K + 1)).foldl (init := acc2) fun acc3 t =>
                    let deg := t + 2 * (1 + b) + r
                    if deg < 4 then acc3 else acc3.push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min deg env.p.degCap), t, 1 + b, r)).toList := by
              intro a b x hx
              apply mem_foldl_push_of_mem _ a _ (fun a2 r2 y hy => ?_) x hx
              exact mem_foldl_push_of_mem _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            apply mem_foldl_push_of_mem _ _ _ hmono3
            simp only [hfHi4, ↓reduceIte]
            have h4lt : 4 < min env.c.d (env.c.fHi + 1) := by omega
            simp only [h4lt, ↓reduceIte]
            refine mem_foldl_of_step _ #[] _ (fun a dr z hz => hPushMem a _ z hz)
              (b0 := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v - 4)
              (List.mem_range.mpr (by omega)) (fun a => ?_)
            have h4add : 4 + (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v - 4) = DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v := by omega
            rw [h4add]
            exact Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inr rfl))
          refine ⟨(DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v),
              0, 0, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v), hInTup, ?_⟩
          have htagNe : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).tag ==
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD) = false := rfl
          have hnotLt : ¬ DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v < env.p.degDMin := by omega
          have hvkEq : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v =
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)) := by
            unfold DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf; simp [hd1, hb0]
          have hSome := (hDB.2.2.2.2.2.2 hd2 hb0).2
          rw [hvkEq] at hSome
          have hMaxOk : (env.p.degDMax == 0 ||
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v))).a0 ≤
              env.p.degDMax) = true := by
            by_cases h0 : env.p.degDMax = 0
            · simp [h0]
            · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
              right
              have hle := hDB.2.2.2.1 (by omega)
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau
              by_cases hgt : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v > env.p.degCap
              · simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1, hgt]; omega
              · simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1, hgt]; omega
          have hGoal : (if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD then
              if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).a0 < env.p.degDMin ||
                 (env.p.degDMax > 0 && (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).a0 > env.p.degDMax) then none
              else some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v), 0, 0, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)
            else
              if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).a0 < env.p.degDMin then none
              else
                let tc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v))
                if (env.tauAllIdx.getOpt tc).isSome && (env.p.degDMax == 0 || tc.a0 ≤ env.p.degDMax) then
                  some (tc, 0, 0, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)
                else none) =
              some (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v) := by
            rw [htagNe]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hltF : ¬ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)).a0 < env.p.degDMin := hnotLt
            rw [ite_eq_right hltF]
            simp only [hSome, hMaxOk, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            exact ⟨hvkEq.symm, ht0.symm, hb0.symm, trivial⟩
          exact hGoal
        · -- Boundary deep vertex (`b ≥ 1`)
          have hbPos : 1 ≤ DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v := by omega
          have hPushMem : ∀ {α : Type} (a : Array α) (y z : α), z ∈ a.toList → z ∈ (a.push y).toList :=
            fun a y z hz => Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inl (Array.mem_toList_iff.mp hz)))
          have hInTup : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap),
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v) ∈
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).toList := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples
            have h1lt : 1 < env.c.d := by omega
            simp only [h1lt, ↓reduceIte]
            have hmonoB : ∀ (a : Array _) (b : ℕ) (x : _), x ∈ a.toList →
                x ∈ ((List.range (min (env.c.d - (1 + b)) (env.c.fHi + 1))).foldl (init := a) fun acc2 r =>
                  (List.range (env.c.K + 1)).foldl (init := acc2) fun acc3 t =>
                    let deg := t + 2 * (1 + b) + r
                    if deg < 4 then acc3 else acc3.push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min deg env.p.degCap), t, 1 + b, r)).toList := by
              intro a b x hx
              apply mem_foldl_push_of_mem _ a _ (fun a2 r2 y hy => ?_) x hx
              exact mem_foldl_push_of_mem _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            refine mem_foldl_of_step _ _ _ hmonoB
              (b0 := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v - 1)
              (List.mem_range.mpr (by omega)) (fun a1 => ?_)
            have hb1 : 1 + (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v - 1) = DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v := by omega
            simp only [hb1]
            have hmonoR : ∀ (a2 : Array _) (r2 : ℕ) (y : _), y ∈ a2.toList →
                y ∈ ((List.range (env.c.K + 1)).foldl (init := a2) fun acc3 t =>
                  let deg := t + 2 * DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v + r2
                  if deg < 4 then acc3 else acc3.push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min deg env.p.degCap), t, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v, r2)).toList := by
              intro a2 r2 y hy
              exact mem_foldl_push_of_mem _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            refine mem_foldl_of_step _ a1 _ hmonoR
              (b0 := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)
              (List.mem_range.mpr (by omega)) (fun a2 => ?_)
            refine mem_foldl_of_step _ a2 _ (fun a3 t3 z hz => by
              dsimp only; split_ifs
              · exact hz
              · exact hPushMem a3 _ z hz)
              (b0 := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v)
              (List.mem_range.mpr (by omega)) (fun a3 => ?_)
            have hdegEq : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v +
                2 * DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v +
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v = siteDegree D v := hpart.2.2.1.symm
            have hnotLt4 : ¬ siteDegree D v < 4 := by omega
            dsimp only
            rw [hdegEq, ite_eq_right hnotLt4]
            exact Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inr rfl))
          refine ⟨(DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap),
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
              DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v), hInTup, ?_⟩
          have htagEq : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).tag ==
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD) = true := rfl
          have hMinLeCap : env.p.degDMin ≤ env.p.degCap :=
            hDB.2.1 (show (materializeK4SliceCert env pi1 entries).d ≥ 2 by change env.c.d ≥ 2; omega)
          have hnotLow : ¬ min (siteDegree D v) env.p.degCap < env.p.degDMin := by omega
          have hnotHi : ¬ (0 < env.p.degDMax ∧ env.p.degDMax < min (siteDegree D v) env.p.degCap) := by
            rintro ⟨hp, hlt⟩; have := hDB.2.2.2.1 hp; omega
          have hCondF : (decide (min (siteDegree D v) env.p.degCap < env.p.degDMin) ||
              (decide (env.p.degDMax > 0) && decide (min (siteDegree D v) env.p.degCap > env.p.degDMax))) = false := by
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
            exact ⟨hnotLow, by by_cases hp : 0 < env.p.degDMax; exact Or.inr (fun h => hnotHi ⟨hp, h⟩); exact Or.inl hp⟩
          have hvkEq : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v =
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap) := by
            unfold DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf
            simp only [show env.c.d = 1 ∨ 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v from Or.inr (by omega),
              ↓reduceIte, hpart.2.2.1]
          have hGoal : (if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD then
              if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).a0 < env.p.degDMin ||
                 (env.p.degDMax > 0 && (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).a0 > env.p.degDMax) then none
              else some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap),
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)
            else
              if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).a0 < env.p.degDMin then none
              else
                let tc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap))
                if (env.tauAllIdx.getOpt tc).isSome && (env.p.degDMax == 0 || tc.a0 ≤ env.p.degDMax) then
                  some (tc, DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
                    DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
                    DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v)
                else none) =
              some (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDssCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepBranchCount D v,
                DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDddCount D v) := by
            rw [htagEq]; simp only [↓reduceIte]
            have hCF : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).a0 < env.p.degDMin ||
                (env.p.degDMax > 0 && (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (siteDegree D v) env.p.degCap)).a0 > env.p.degDMax)) = false := hCondF
            rw [hCF]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
            exact hvkEq.symm
          exact hGoal
    intCore_domain := hPB.intCore_domain
  }

/-! ## Section 6: Unconditional `K4OnlineKeyLabeling` Constructor (`a = 0`) -/

/-! ### 6A. General `canonFKey` Orientation, Antisymmetric `ekOf`, and `applyFanCutPat` Indexing -/

/-- Antisymmetrization wrapper for a collision-free directed edge-key table `raw`. -/
def antisymmEkOf {n : Nat} (raw : Fin n × Fin n → Option (EKey × Int))
    (e : Fin n × Fin n) : Option (EKey × Int) :=
  match raw e with
  | some p => some p
  | none => (raw e.swap).map fun p => (p.1, -p.2)

theorem antisymmEkOf_symm {n : Nat} (raw : Fin n × Fin n → Option (EKey × Int))
    (hNoOpp : ∀ e : Fin n × Fin n, raw e ≠ none → raw e.swap = none)
    (e : Fin n × Fin n) :
    antisymmEkOf raw e.swap = (antisymmEkOf raw e).map fun p => (p.1, -p.2) := by
  unfold antisymmEkOf
  cases h1 : raw e with
  | none =>
    cases h2 : raw e.swap with
    | none => simp [h1]
    | some p => simp
  | some p =>
    have h2 : raw e.swap = none := hNoOpp e (by simp [h1])
    simp [h1, h2]

theorem antisymmEkOf_pos {n : Nat} {raw : Fin n × Fin n → Option (EKey × Int)}
    {e : Fin n × Fin n} {p : EKey × Int} (h : raw e = some p) :
    antisymmEkOf raw e = some p := by
  simp [antisymmEkOf, h]

theorem antisymmEkOf_neg {n : Nat} {raw : Fin n × Fin n → Option (EKey × Int)}
    (hNoOpp : ∀ e : Fin n × Fin n, raw e ≠ none → raw e.swap = none)
    {e : Fin n × Fin n} {p : EKey × Int} (h : raw e.swap = some p) :
    antisymmEkOf raw e = some (p.1, -p.2) := by
  have h1 : raw e = none := by
    have := hNoOpp e.swap (by simp [h]); simpa [Prod.swap_swap] using this
  simp [antisymmEkOf, h1, h]

theorem antisymmEkOf_none {n : Nat} {raw : Fin n × Fin n → Option (EKey × Int)}
    {e : Fin n × Fin n} (h1 : raw e = none) (h2 : raw e.swap = none) :
    antisymmEkOf raw e = none := by
  simp [antisymmEkOf, h1, h2]

/-- `canonFKey tag a b c` always yields one of the 6 permutations of `(a, b, c)`. -/
theorem canonFKey_cases (tag : Nat) (a b c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, a, b, c⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, a, c, b⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, b, a, c⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, b, c, a⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, c, a, b⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag a b c = ⟨tag, c, b, a⟩ := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey
  dsimp only
  split_ifs <;> simp

/-- **Universal `canonFKey` Matching Lemma (All 6 Permutations, Zero Sign Flip!)**:
whenever `(u0, u1, u2)` is the exact CCW triangle of `f` and corners `(c0, c1, c2)` match
`(u0, (u1, u2))`, `(u1, (u2, u0))`, `(u2, (u0, u1))`, the sorted `canonFKey tag c0 c1 c2`
AUTOMATICALLY satisfies `K4OnlineKeyLabeling.face_keys_match` under the matching
permutation of `(u0, u1, u2)`. -/
theorem face_keys_match_of_canonFKey {D : RadialStrictVoronoiCover 30 radius}
    (vkOf : Fin D.m → VKey) (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (f : D.Face) (u0 u1 u2 : Fin D.m)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h02 : u0 ≠ u2)
    (hu0 : u0 ∈ f.val) (hu1 : u1 ∈ f.val) (hu2 : u2 ∈ f.val)
    (hDir : directedEdges (positiveTriangle f) = {(u0, u1), (u1, u2), (u2, u0)})
    (tag : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
    (hv0 : vkOf u0 = c0.v) (hv1 : vkOf u1 = c1.v) (hv2 : vkOf u2 = c2.v)
    (he0 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u1, u2) c0)
    (he1 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u2, u0) c1)
    (he2 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u0, u1) c2) :
    let fk := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hm01 : (u0, u1) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hm12 : (u1, u2) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hm20 : (u2, u0) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hn10 : (u1, u0) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hn21 : (u2, u1) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hn02 : (u0, u2) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  dsimp only
  rcases canonFKey_cases tag c0 c1 c2 with h | h | h | h | h | h <;> rw [h]
  · exact ⟨u0, u1, u2, h01, h12, h02, hu0, hu1, hu2, hv0, hv1, hv2,
      by simp [hm12, he0], by simp [hm20, he1], by simp [hm01, he2]⟩
  · exact ⟨u0, u2, u1, h02, h12.symm, h01, hu0, hu2, hu1, hv0, hv2, hv1,
      by simp [hn21, he0], by simp [hn10, he2], by simp [hn02, he1]⟩
  · exact ⟨u1, u0, u2, h01.symm, h02, h12, hu1, hu0, hu2, hv1, hv0, hv2,
      by simp [hn02, he1], by simp [hn21, he0], by simp [hn10, he2]⟩
  · exact ⟨u1, u2, u0, h12, h02.symm, h01.symm, hu1, hu2, hu0, hv1, hv2, hv0,
      by simp [hm20, he1], by simp [hm01, he2], by simp [hm12, he0]⟩
  · exact ⟨u2, u0, u1, h02.symm, h01, h12.symm, hu2, hu0, hu1, hv2, hv0, hv1,
      by simp [hm01, he2], by simp [hm12, he0], by simp [hm20, he1]⟩
  · exact ⟨u2, u1, u0, h12.symm, h01.symm, h02.symm, hu2, hu1, hu0, hv2, hv1, hv0,
      by simp [hn10, he2], by simp [hn02, he1], by simp [hn21, he0]⟩

/-- **Universal Order-Independent `canonFKey` Matching Lemma**:
works for ANY ordering `(u0, u1, u2)` of the 3 distinct vertices of `f` (CCW or CW!),
requiring only that each corner `c_k` match the CCW directed edge opposite `u_k`. -/
theorem face_keys_match_of_canonFKey_any {D : RadialStrictVoronoiCover 30 radius}
    (vkOf : Fin D.m → VKey) (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (f : D.Face) (u0 u1 u2 : Fin D.m)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h02 : u0 ≠ u2)
    (hu0 : u0 ∈ f.val) (hu1 : u1 ∈ f.val) (hu2 : u2 ∈ f.val)
    (hDir : directedEdges (positiveTriangle f) = {(u0, u1), (u1, u2), (u2, u0)} ∨
            directedEdges (positiveTriangle f) = {(u0, u2), (u2, u1), (u1, u0)})
    (tag : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
    (hv0 : vkOf u0 = c0.v) (hv1 : vkOf u1 = c1.v) (hv2 : vkOf u2 = c2.v)
    (he0 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
      (if (u1, u2) ∈ directedEdges (positiveTriangle f) then (u1, u2) else (u2, u1)) c0)
    (he1 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
      (if (u2, u0) ∈ directedEdges (positiveTriangle f) then (u2, u0) else (u0, u2)) c1)
    (he2 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
      (if (u0, u1) ∈ directedEdges (positiveTriangle f) then (u0, u1) else (u1, u0)) c2) :
    let fk := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hSwap (a b : Fin D.m)
      (hOne : ((a, b) ∈ directedEdges (positiveTriangle f) ∧ (b, a) ∉ directedEdges (positiveTriangle f)) ∨
              ((b, a) ∈ directedEdges (positiveTriangle f) ∧ (a, b) ∉ directedEdges (positiveTriangle f))) :
      (if (b, a) ∈ directedEdges (positiveTriangle f) then (b, a) else (a, b)) =
      (if (a, b) ∈ directedEdges (positiveTriangle f) then (a, b) else (b, a)) := by
    rcases hOne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have h01o : ((u0, u1) ∈ directedEdges (positiveTriangle f) ∧ (u1, u0) ∉ directedEdges (positiveTriangle f)) ∨
      ((u1, u0) ∈ directedEdges (positiveTriangle f) ∧ (u0, u1) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · right; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have h12o : ((u1, u2) ∈ directedEdges (positiveTriangle f) ∧ (u2, u1) ∉ directedEdges (positiveTriangle f)) ∨
      ((u2, u1) ∈ directedEdges (positiveTriangle f) ∧ (u1, u2) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · right; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have h20o : ((u2, u0) ∈ directedEdges (positiveTriangle f) ∧ (u0, u2) ∉ directedEdges (positiveTriangle f)) ∨
      ((u0, u2) ∈ directedEdges (positiveTriangle f) ∧ (u2, u0) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · right; refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hs01 := hSwap u0 u1 h01o
  have hs12 := hSwap u1 u2 h12o
  have hs20 := hSwap u2 u0 h20o
  dsimp only
  rcases canonFKey_cases tag c0 c1 c2 with h | h | h | h | h | h <;> rw [h]
  · exact ⟨u0, u1, u2, h01, h12, h02, hu0, hu1, hu2, hv0, hv1, hv2,
      he0, he1, he2⟩
  · exact ⟨u0, u2, u1, h02, h12.symm, h01, hu0, hu2, hu1, hv0, hv2, hv1,
      by rwa [hs12], by rwa [hs01], by rwa [hs20]⟩
  · exact ⟨u1, u0, u2, h01.symm, h02, h12, hu1, hu0, hu2, hv1, hv0, hv2,
      by rwa [hs20], by rwa [hs12], by rwa [hs01]⟩
  · exact ⟨u1, u2, u0, h12, h02.symm, h01.symm, hu1, hu2, hu0, hv1, hv2, hv0,
      he1, he2, he0⟩
  · exact ⟨u2, u0, u1, h02.symm, h01, h12.symm, hu2, hu0, hu1, hv2, hv0, hv1,
      he2, he0, he1⟩
  · exact ⟨u2, u1, u0, h12.symm, h01.symm, h02.symm, hu2, hu1, hu0, hv2, hv1, hv0,
      by rwa [hs01], by rwa [hs20], by rwa [hs12]⟩

/-- Commutation of `renameOOInSOO` with `canonFKey tSOO`: replacing `old` by `nek`
in a sorted `tSOO` face whose three corners are `(c0, c1, c2)` produces the sorted
`canonFKey tSOO` of the mapped corners. -/
theorem renameOOInSOO_canonFKey (old nek : EKey) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) :
    let rc (c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner :=
      if c.e == some old then { c with e := some nek } else c
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO c0 c1 c2) old nek =
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c0) (rc c1) (rc c2) ∨
    ∃ (p0 p1 p2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner),
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO c0 c1 c2) old nek =
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO p0 p1 p2 ∧
      ((p0 = rc c0 ∧ p1 = rc c1 ∧ p2 = rc c2) ∨
       (p0 = rc c0 ∧ p1 = rc c2 ∧ p2 = rc c1) ∨
       (p0 = rc c1 ∧ p1 = rc c0 ∧ p2 = rc c2) ∨
       (p0 = rc c1 ∧ p1 = rc c2 ∧ p2 = rc c0) ∨
       (p0 = rc c2 ∧ p1 = rc c0 ∧ p2 = rc c1) ∨
       (p0 = rc c2 ∧ p1 = rc c1 ∧ p2 = rc c0)) := by
  intro rc
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO
  rcases canonFKey_cases DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO c0 c1 c2 with h | h | h | h | h | h <;> rw [h]
  · left; rfl
  · right; exact ⟨rc c0, rc c2, rc c1, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · right; exact ⟨rc c1, rc c0, rc c2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · right; exact ⟨rc c1, rc c2, rc c0, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  · right; exact ⟨rc c2, rc c0, rc c1, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · right; exact ⟨rc c2, rc c1, rc c0, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

/-- `face_keys_match` directly through `renameOOInSOO (canonFKey tSOO c0 c1 c2) old nek`. -/
theorem face_keys_match_of_renameOOInSOO {D : RadialStrictVoronoiCover 30 radius}
    (vkOf : Fin D.m → VKey) (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (f : D.Face) (u0 u1 u2 : Fin D.m)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h02 : u0 ≠ u2)
    (hu0 : u0 ∈ f.val) (hu1 : u1 ∈ f.val) (hu2 : u2 ∈ f.val)
    (hDir : directedEdges (positiveTriangle f) = {(u0, u1), (u1, u2), (u2, u0)})
    (old nek : EKey) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
    (hv0 : vkOf u0 = c0.v) (hv1 : vkOf u1 = c1.v) (hv2 : vkOf u2 = c2.v)
    (he0 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u1, u2)
      (if c0.e == some old then { c0 with e := some nek } else c0))
    (he1 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u2, u0)
      (if c1.e == some old then { c1 with e := some nek } else c1))
    (he2 : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u0, u1)
      (if c2.e == some old then { c2 with e := some nek } else c2)) :
    let fk := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO c0 c1 c2) old nek
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  let rc (c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner :=
    if c.e == some old then { c with e := some nek } else c
  have hrcV (c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) : (rc c).v = c.v := by
    dsimp only [rc]; split_ifs <;> rfl
  have he0' : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u1, u2) (rc c0) := he0
  have he1' : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u2, u0) (rc c1) := he1
  have he2' : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf (u0, u1) (rc c2) := he2
  have hm01 : (u0, u1) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hm12 : (u1, u2) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hm20 : (u2, u0) ∈ directedEdges (positiveTriangle f) := by rw [hDir]; simp
  have hn10 : (u1, u0) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hn21 : (u2, u1) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hn02 : (u0, u2) ∉ directedEdges (positiveTriangle f) := by
    rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hMatch (p0 p1 p2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
      (hPerm : (p0 = rc c0 ∧ p1 = rc c1 ∧ p2 = rc c2) ∨
        (p0 = rc c0 ∧ p1 = rc c2 ∧ p2 = rc c1) ∨
        (p0 = rc c1 ∧ p1 = rc c0 ∧ p2 = rc c2) ∨
        (p0 = rc c1 ∧ p1 = rc c2 ∧ p2 = rc c0) ∨
        (p0 = rc c2 ∧ p1 = rc c0 ∧ p2 = rc c1) ∨
        (p0 = rc c2 ∧ p1 = rc c1 ∧ p2 = rc c0)) :
      let fk := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO p0 p1 p2
      ∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
        vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
        DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
          (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
        DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
          (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
        DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.cornerEdgeMatches ekOf
          (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
    rcases hPerm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact face_keys_match_of_canonFKey vkOf ekOf f u0 u1 u2 h01 h12 h02 hu0 hu1 hu2 hDir
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c0) (rc c1) (rc c2)
        (hv0.trans (hrcV c0).symm) (hv1.trans (hrcV c1).symm) (hv2.trans (hrcV c2).symm) he0' he1' he2'
    · exact face_keys_match_of_canonFKey_any vkOf ekOf f u0 u2 u1 h02 h12.symm h01 hu0 hu2 hu1
        (Or.inr hDir) DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c0) (rc c2) (rc c1)
        (hv0.trans (hrcV c0).symm) (hv2.trans (hrcV c2).symm) (hv1.trans (hrcV c1).symm)
        (by simp [hn21, he0']) (by simp [hn10, he2']) (by simp [hn02, he1'])
    · exact face_keys_match_of_canonFKey_any vkOf ekOf f u1 u0 u2 h01.symm h02 h12 hu1 hu0 hu2
        (Or.inr (by rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c1) (rc c0) (rc c2)
        (hv1.trans (hrcV c1).symm) (hv0.trans (hrcV c0).symm) (hv2.trans (hrcV c2).symm)
        (by simp [hn02, he1']) (by simp [hn21, he0']) (by simp [hn10, he2'])
    · exact face_keys_match_of_canonFKey vkOf ekOf f u1 u2 u0 h12 h02.symm h01.symm hu1 hu2 hu0
        (by rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c1) (rc c2) (rc c0)
        (hv1.trans (hrcV c1).symm) (hv2.trans (hrcV c2).symm) (hv0.trans (hrcV c0).symm) he1' he2' he0'
    · exact face_keys_match_of_canonFKey vkOf ekOf f u2 u0 u1 h02.symm h01 h12.symm hu2 hu0 hu1
        (by rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c2) (rc c0) (rc c1)
        (hv2.trans (hrcV c2).symm) (hv0.trans (hrcV c0).symm) (hv1.trans (hrcV c1).symm) he2' he0' he1'
    · exact face_keys_match_of_canonFKey_any vkOf ekOf f u2 u1 u0 h12.symm h01.symm h02.symm hu2 hu1 hu0
        (Or.inr (by rw [hDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO (rc c2) (rc c1) (rc c0)
        (hv2.trans (hrcV c2).symm) (hv1.trans (hrcV c1).symm) (hv0.trans (hrcV c0).symm)
        (by simp [hn10, he2']) (by simp [hn02, he1']) (by simp [hn21, he0'])
  dsimp only
  rcases renameOOInSOO_canonFKey old nek c0 c1 c2 with hEq | ⟨p0, p1, p2, hEq, hPerm⟩
  · rw [hEq]
    exact hMatch (rc c0) (rc c1) (rc c2) (Or.inl ⟨rfl, rfl, rfl⟩)
  · rw [hEq]
    exact hMatch p0 p1 p2 hPerm

/-- Elementwise specification of `applyFanCutPat ooCutSep off fs bs pat`:
1. Prefix indices `t < off` are untouched (`fks[t] = fs[t]`);
2. For `t < bs.size`, `bSpecs[t]` has `ek = newOOEk oldB.ek ck ooCutSep ci cj`;
3. For `t < bs.size` with `off + t < fs.size`, `fks[off + t]` is `fs[off + t]`
   (if `ooCutSep = 0` or `nek = oldB.ek`) else `renameOOInSOO fs[off + t] oldB.ek nek`. -/
theorem applyFanCutPat_getElem (ooCutSep off : Nat) (fs : Array FKey) (bs : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.BBase)
    (pat : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) :
    (∀ (t : Nat) (_ht : t < off) (htfs : t < fs.size),
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off fs bs pat).1[t]'(by
        rw [(DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.applyFanCutPat_len ooCutSep off fs bs pat).1]; exact htfs) = fs[t]'htfs) ∧
    (∀ (t : Nat) (ht : t < bs.size),
      let (ck, ci, cj) := pat.specs.getD t (0, 0, 0)
      let oldB := bs.getD t default
      let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off fs bs pat).2[t]'(by
        rw [(DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.applyFanCutPat_len ooCutSep off fs bs pat).2]; exact ht) =
        ⟨{ oldB with ek := nek }, ck, ci, cj⟩ ∧
      ∀ (htfs : off + t < fs.size),
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off fs bs pat).1[off + t]'(by
          rw [(DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.applyFanCutPat_len ooCutSep off fs bs pat).1]; exact htfs) =
          if ooCutSep == 0 then fs[off + t]'htfs
          else if nek != oldB.ek then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (fs[off + t]'htfs) oldB.ek nek
          else fs[off + t]'htfs) := by
  let stepFn (a : Array FKey) (idx : Nat) : Array FKey :=
    let sp := pat.specs.getD idx (0, 0, 0)
    let oldB := bs.getD idx default
    let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
    if nek != oldB.ek then a.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)
    else a
  have hStepSz : ∀ (a : Array FKey) (idx : Nat), (stepFn a idx).size = a.size := by
    intro a idx; dsimp only [stepFn]; split_ifs <;> simp
  have hFoldSz : ∀ (l : List Nat) (arr : Array FKey), (l.foldl stepFn arr).size = arr.size := by
    intro l; induction l with
    | nil => intro arr; rfl
    | cons j rest ih => intro arr; simp only [List.foldl_cons, ih, hStepSz]
  have hStepGetNe : ∀ (a : Array FKey) (idx i : Nat) (hi : i < a.size), i ≠ off + idx →
      (stepFn a idx)[i]'(by rw [hStepSz]; exact hi) = a[i]'hi := by
    intro a idx i hi hne
    let sp := pat.specs.getD idx (0, 0, 0)
    let oldB := bs.getD idx default
    let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
    by_cases h : (nek != oldB.ek) = true
    · have hEq : stepFn a idx = a.setIfInBounds (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) := by
        change (if (nek != oldB.ek) = true then a.set! (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) else a) = _
        rw [ite_eq_left h, Array.set!_eq_setIfInBounds]
      have h1 : ∀ (arr : Array FKey) (_ : arr = a.setIfInBounds (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)) (hi' : i < arr.size),
          arr[i]'hi' = a[i]'hi := by
        rintro _ rfl hi'; exact Array.getElem_setIfInBounds_ne hi (Ne.symm hne)
      exact h1 _ hEq _
    · have hEq : stepFn a idx = a := by
        change (if (nek != oldB.ek) = true then a.set! (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) else a) = a
        exact ite_eq_right h
      have h1 : ∀ (arr : Array FKey) (_ : arr = a) (hi' : i < arr.size),
          arr[i]'hi' = a[i]'hi := by
        rintro _ rfl _; rfl
      exact h1 _ hEq _
  have hStepGetEq : ∀ (a : Array FKey) (idx : Nat) (hi : off + idx < a.size),
      let sp := pat.specs.getD idx (0, 0, 0)
      let oldB := bs.getD idx default
      let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
      (stepFn a idx)[off + idx]'(by rw [hStepSz]; exact hi) =
        if nek != oldB.ek then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a[off + idx]'hi) oldB.ek nek
        else a[off + idx]'hi := by
    intro a idx hi
    let sp := pat.specs.getD idx (0, 0, 0)
    let oldB := bs.getD idx default
    let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
    change (stepFn a idx)[off + idx]'(by rw [hStepSz]; exact hi) =
      if (nek != oldB.ek) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a[off + idx]'hi) oldB.ek nek
      else a[off + idx]'hi
    by_cases h : (nek != oldB.ek) = true
    · rw [ite_eq_left h]
      have hEq : stepFn a idx = a.setIfInBounds (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) := by
        change (if (nek != oldB.ek) = true then a.set! (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) else a) = _
        rw [ite_eq_left h, Array.set!_eq_setIfInBounds]
      have hval : a.getD (off + idx) default = a[off + idx]'hi := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      have h1 : ∀ (arr : Array FKey) (_ : arr = a.setIfInBounds (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek)) (hi' : off + idx < arr.size),
          arr[off + idx]'hi' = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a[off + idx]'hi) oldB.ek nek := by
        rintro _ rfl hi'; rw [Array.getElem_setIfInBounds_self, hval]
      exact h1 _ hEq _
    · rw [ite_eq_right h]
      have hEq : stepFn a idx = a := by
        change (if (nek != oldB.ek) = true then a.set! (off + idx)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (a.getD (off + idx) default) oldB.ek nek) else a) = a
        exact ite_eq_right h
      have h1 : ∀ (arr : Array FKey) (_ : arr = a) (hi' : off + idx < arr.size),
          arr[off + idx]'hi' = a[off + idx]'hi := by
        rintro _ rfl _; rfl
      exact h1 _ hEq _
  have hBnd : ∀ (t : Nat) (ht : t < bs.size),
      let (ck, ci, cj) := pat.specs.getD t (0, 0, 0)
      let oldB := bs.getD t default
      let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off fs bs pat).2[t]'(by
        rw [(DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.applyFanCutPat_len ooCutSep off fs bs pat).2]; exact ht) =
        ⟨{ oldB with ek := nek }, ck, ci, cj⟩ := by
    intro t ht
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat
    simp [List.getElem_map, List.getElem_range]
  have hFoldNe : ∀ (l : List Nat) (arr : Array FKey) (i : Nat) (hi : i < arr.size),
      (∀ idx ∈ l, i ≠ off + idx) →
      (l.foldl stepFn arr)[i]'(by rw [hFoldSz]; exact hi) = arr[i]'hi := by
    intro l
    induction l with
    | nil => intro arr i hi _; rfl
    | cons j rest ih =>
      intro arr i hi hne
      simp only [List.foldl_cons]
      rw [ih (stepFn arr j) i (by rw [hStepSz]; exact hi) (fun x hx => hne x (List.mem_cons_of_mem j hx))]
      exact hStepGetNe arr j i hi (hne j List.mem_cons_self)
  have hFoldEq : ∀ (l : List Nat) (arr : Array FKey),
      l.Nodup →
      ∀ (idx : Nat), idx ∈ l → ∀ (hi : off + idx < arr.size),
        let sp := pat.specs.getD idx (0, 0, 0)
        let oldB := bs.getD idx default
        let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek sp.1 ooCutSep sp.2.1 sp.2.2
        (l.foldl stepFn arr)[off + idx]'(by rw [hFoldSz]; exact hi) =
          if nek != oldB.ek then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr[off + idx]'hi) oldB.ek nek
          else arr[off + idx]'hi := by
    intro l
    induction l with
    | nil => intro arr _ _ hm; cases hm
    | cons j rest ih =>
      intro arr hnd idx hidx hi
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hidx with rfl | hrest
      · rw [hFoldNe rest (stepFn arr idx) (off + idx) (by rw [hStepSz]; exact hi)
          (fun x hx hEq => hnd.1 ((show idx = x by omega) ▸ hx))]
        exact hStepGetEq arr idx hi
      · rw [ih (stepFn arr j) hnd.2 idx hrest (by rw [hStepSz]; exact hi)]
        have hne : off + idx ≠ off + j := by
          have : j ≠ idx := fun h => hnd.1 (h ▸ hrest)
          omega
        rw [hStepGetNe arr j (off + idx) hi hne]
  refine ⟨fun t ht htfs => ?_, fun t ht => ⟨hBnd t ht, fun htfs => ?_⟩⟩
  · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat
    by_cases h0 : ooCutSep == 0
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_toList]
      exact hFoldNe (List.range bs.size) fs t htfs (fun idx _ => by omega)
  · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat
    by_cases h0 : ooCutSep == 0
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_toList]
      exact hFoldEq (List.range bs.size) fs List.nodup_range t (List.mem_range.mpr ht) htfs

/-! ### 6B. Exact Geometric Orientation Bundle (`K4CorridorGeomData`) for `canonicalizeCorridorDecomp` -/

/-- Exact CCW face-orientation and vertex-distinctness invariants of a canonicalized
`a = 0` corridor decomposition `CD`, cleanly separating cover geometry from `SliceEnv` keys. -/
structure K4CorridorGeomData (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (CD : K4CorridorDecomp D cert E) : Prop where
  hR4 : 4 ≤ CD.R
  hB0_ge3 : 3 ≤ cert.B0
  coreFanFaces_ordered : ∀ (j : Fin CD.R) (t : Nat) (ht : t < (CD.coreFanBnds j).length)
      (hf : t < (CD.coreFanFaces j).length),
    let b := (CD.coreFanBnds j)[t]'ht
    let u := D.boundary.owner (E.blocks b).startIdx
    let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
    directedEdges (positiveTriangle ((CD.coreFanFaces j)[t]'hf)) =
      {(u, v), (v, CD.core j), (CD.core j, u)}
  ddsVerts_nodup : ∀ j : Fin CD.R, (CD.ddsVerts j).Nodup
  ddsChain_dir : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
    let dL := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
    let dR := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
    directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) =
      {(CD.core j, dR), (dR, dL), (dL, CD.core j)}
  dssFace_dir : ∀ j : Fin CD.R,
    directedEdges (positiveTriangle (CD.dssFace j)) =
      {(CD.core j, CD.core (finRotate CD.R j)),
       (CD.core (finRotate CD.R j), CD.deepRight j),
       (CD.deepRight j, CD.core j)}
  step_geom : ∀ j : Fin CD.R,
    let s1 := CD.core j
    let s2 := CD.core (finRotate CD.R j)
    let oL := D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx
    let oR := D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx
    match CD.step j with
    | .directSSO fSso =>
        directedEdges (positiveTriangle fSso) = {(s2, s1), (s1, oL), (oL, s2)}
    | .singlePocket tip _ fSss fSsoL fSsoR fanF fanB _ =>
        directedEdges (positiveTriangle fSss) = {(s2, s1), (s1, tip), (tip, s2)} ∧
        directedEdges (positiveTriangle fSsoL) = {(tip, s1), (s1, oL), (oL, tip)} ∧
        directedEdges (positiveTriangle fSsoR) = {(s2, tip), (tip, oR), (oR, s2)} ∧
        (∀ (t : Nat) (ht : t < fanB.length) (hf : t < fanF.length),
          let b := fanB[t]'ht
          let u := D.boundary.owner (E.blocks b).startIdx
          let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
          directedEdges (positiveTriangle (fanF[t]'hf)) = {(u, v), (v, tip), (tip, u)})
    | .doublePocket orient sT sM gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
        match orient with
        | .left2L =>
            let oM := D.boundary.owner (E.blocks ((finRotate cert.B0)^[gT] (CD.stepStartPos j))).startIdx
            directedEdges (positiveTriangle f1) = {(s2, s1), (s1, sM), (sM, s2)} ∧
            directedEdges (positiveTriangle f2) = {(sM, s1), (s1, sT), (sT, sM)} ∧
            directedEdges (positiveTriangle s1f) = {(sT, s1), (s1, oL), (oL, sT)} ∧
            directedEdges (positiveTriangle s2f) = {(sM, sT), (sT, oM), (oM, sM)} ∧
            directedEdges (positiveTriangle s3f) = {(s2, sM), (sM, oR), (oR, s2)} ∧
            (∀ (t : Nat) (ht : t < fanB.length) (hf : t < fanF.length),
              let b := fanB[t]'ht
              let u := D.boundary.owner (E.blocks b).startIdx
              let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
              let apex := if t < gT then sT else sM
              directedEdges (positiveTriangle (fanF[t]'hf)) = {(u, v), (v, apex), (apex, u)})
        | .right2R =>
            let oM := D.boundary.owner (E.blocks ((finRotate cert.B0)^[gM] (CD.stepStartPos j))).startIdx
            directedEdges (positiveTriangle f1) = {(s2, s1), (s1, sM), (sM, s2)} ∧
            directedEdges (positiveTriangle f2) = {(s2, sM), (sM, sT), (sT, s2)} ∧
            directedEdges (positiveTriangle s1f) = {(sM, s1), (s1, oL), (oL, sM)} ∧
            directedEdges (positiveTriangle s2f) = {(sT, sM), (sM, oM), (oM, sT)} ∧
            directedEdges (positiveTriangle s3f) = {(s2, sT), (sT, oR), (oR, s2)} ∧
            (∀ (t : Nat) (ht : t < fanB.length) (hf : t < fanF.length),
              let b := fanB[t]'ht
              let u := D.boundary.owner (E.blocks b).startIdx
              let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
              let apex := if t < gM then sM else sT
              directedEdges (positiveTriangle (fanF[t]'hf)) = {(u, v), (v, apex), (apex, u)})

/-- Derive BOTH `(CD.ddsVerts j).Nodup` AND exact CCW orientation of every `(CD.ddsChain j)[r]`
directly from `CD.dssFace_dir` and the Voronoi full-star cycle around `CD.core j`. -/
theorem ddsChain_dir_and_nodup_of_dssFace_dir
    (D : RadialStrictVoronoiCover 30 radius) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (hdssDir : ∀ j : Fin CD.R,
      directedEdges (positiveTriangle (CD.dssFace j)) =
        {(CD.core j, CD.core (finRotate CD.R j)),
         (CD.core (finRotate CD.R j), CD.deepRight j),
         (CD.deepRight j, CD.core j)}) (j : Fin CD.R) :
    (CD.ddsVerts j).Nodup ∧
    ∀ (r : Nat) (hr : r < (CD.ddsChain j).length),
      let dL := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
      let dR := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
      directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) =
        {(CD.core j, dR), (dR, dL), (dL, CD.core j)} := by
  let s := CD.core j
  have hsS : s ∈ ShellSites D := (Finset.mem_sdiff.mp (CD.core_surv j)).1
  have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D hsS
  have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI
  let k := siteDegree D s
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hsNb rfl
  have hFdir (i : Fin k) : directedEdges (positiveTriangle (F i).val) =
      {(s, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, s)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hsNb (u i), (hcyc i).1]
  have hFverts (i : Fin k) : (F i).val.val = {s, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hsNb (u i)).complete_faces, (hcyc i).1]
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i1 i2 h => by
    have hF : F i1 = F i2 := by rw [(hcyc i1).2, (hcyc i2).2, Subtype.ext h]
    exact F.injective hF
  have hFaceOfEdge (i : Fin k) (f : D.Face) (hfS : s ∈ f.val) (hfU : (u i).val ∈ f.val)
      (hNePrev : f ≠ (F ((finRotate k).symm i)).val) : f = (F i).val := by
    let idx := F.symm ⟨f, hfS⟩
    have hEqIdx : (F idx).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hfS⟩)
    rw [← hEqIdx, hFverts idx] at hfU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfU
    rcases hfU with h1 | h2 | h3
    · exact ((u i).property.1 h1.symm).elim
    · rw [← hEqIdx, hu_inj h2.symm]
    · exfalso
      have hrot : finRotate k idx = i := hu_inj h3.symm
      have hidxEq : idx = (finRotate k).symm i := by
        rw [← hrot, (finRotate k).symm_apply_apply]
      exact hNePrev (hEqIdx.symm.trans (by rw [hidxEq]))
  -- Find `i0` with `(F i0).val = CD.dssFace j`; then `u (finRotate k i0) = CD.deepRight j`.
  have hsDss : s ∈ (CD.dssFace j).val := by rw [CD.dssFace_verts j]; simp [s]
  let i0 : Fin k := F.symm ⟨CD.dssFace j, hsDss⟩
  have hFi0 : (F i0).val = CD.dssFace j := congrArg Subtype.val (F.apply_symm_apply ⟨CD.dssFace j, hsDss⟩)
  let iStart : Fin k := finRotate k i0
  have huStart : (u iStart).val = CD.deepRight j := by
    have h1 : (s, CD.core (finRotate CD.R j)) ∈ directedEdges (positiveTriangle (F i0).val) := by
      rw [hFi0, hdssDir j]; simp [s]
    have h2 : (CD.deepRight j, s) ∈ directedEdges (positiveTriangle (F i0).val) := by
      rw [hFi0, hdssDir j]; simp [s]
    rw [hFdir i0] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
    rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hsS (h ▸ CD.deepRight_mem j)).elim
    · exact ((u (finRotate k i0)).property.1 h).elim
    · exact h.symm
  let L := (CD.ddsChain j).length
  have hChainNd : (CD.ddsChain j).Nodup :=
    (List.nodup_flatMap.mp (CD.dds_perm.nodup_iff.mpr (Finset.nodup_toList _))).1 j (List.mem_finRange j)
  have hLenV : (CD.ddsVerts j).length = L + 1 := CD.ddsVerts_len j
  have hLastV : (CD.ddsVerts j)[L]'(by omega) = CD.deepRight j := by
    have hlast := CD.ddsVerts_last j
    rw [List.getLast?_eq_getElem?, show (CD.ddsVerts j).length - 1 = L by omega,
      List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  -- Induct `t = 0 .. L` proving `(CD.ddsVerts j)[L - t] = u (finRotate^[t] iStart)` AND
  -- for `t ≥ 1`, `(CD.ddsChain j)[L - t] = F (finRotate^[t - 1] iStart)`.
  have hWalk : ∀ t (ht : t ≤ L),
      (CD.ddsVerts j)[L - t]'(by omega) = (u ((finRotate k)^[t] iStart)).val ∧
      (∀ (ht1 : 1 ≤ t),
        (CD.ddsChain j)[L - t]'(by omega) = (F ((finRotate k)^[t - 1] iStart)).val) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simpa [Nat.sub_zero] using hLastV.trans huStart.symm, fun h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hvM, hfM⟩ := ih (by omega)
      have hr : L - (m + 1) < L := by omega
      have hfS : s ∈ ((CD.ddsChain j)[L - (m + 1)]'hr).val := by
        rw [CD.ddsChain_face_verts j (L - (m + 1)) hr]; simp [s]
      have hfU : (u ((finRotate k)^[m] iStart)).val ∈ ((CD.ddsChain j)[L - (m + 1)]'hr).val := by
        rw [CD.ddsChain_face_verts j (L - (m + 1)) hr]
        have hidxV : (CD.ddsVerts j)[L - (m + 1) + 1]'(by omega) = (CD.ddsVerts j)[L - m]'(by omega) := by
          congr 1; omega
        rw [hidxV, hvM]; simp
      have hNePrev : (CD.ddsChain j)[L - (m + 1)]'hr ≠
          (F ((finRotate k).symm ((finRotate k)^[m] iStart))).val := by
        cases m with
        | zero =>
          simp only [Function.iterate_zero_apply, iStart, (finRotate k).symm_apply_apply, hFi0]
          intro hEq
          have hdssM : (CD.ddsChain j)[L - 1]'hr ∈ dssFaces D := hEq ▸
            Finset.mem_toList.mp (CD.dss_perm.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
          have hddsM : (CD.ddsChain j)[L - 1]'hr ∈ ddsFaces D :=
            Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
              (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hr⟩))
          have h1 := (Finset.mem_filter.mp hdssM).2
          have h2 := (Finset.mem_filter.mp hddsM).2
          omega
        | succ m' =>
          have hrotP : (finRotate k).symm ((finRotate k)^[m' + 1] iStart) = (finRotate k)^[m'] iStart := by
            rw [Function.iterate_succ_apply', (finRotate k).symm_apply_apply]
          have hfm := hfM (by omega)
          simp only [Nat.add_sub_cancel] at hfm
          rw [hrotP, ← hfm]
          intro hEq
          have hinj := (List.Nodup.getElem_inj_iff hChainNd).mp hEq
          omega
      have hfEq : (CD.ddsChain j)[L - (m + 1)]'hr = (F ((finRotate k)^[m] iStart)).val :=
        hFaceOfEdge ((finRotate k)^[m] iStart) _ hfS hfU hNePrev
      have hvNext : (CD.ddsVerts j)[L - (m + 1)]'(by omega) = (u ((finRotate k)^[m + 1] iStart)).val := by
        have hEqSet : ({s, (CD.ddsVerts j)[L - (m + 1)]'(by omega), (u ((finRotate k)^[m] iStart)).val} : Finset _) =
            {s, (u ((finRotate k)^[m] iStart)).val, (u ((finRotate k)^[m + 1] iStart)).val} := by
          have hiter : (finRotate k)^[m + 1] iStart = finRotate k ((finRotate k)^[m] iStart) :=
            Function.iterate_succ_apply' (finRotate k) m iStart
          rw [hiter, ← hFverts ((finRotate k)^[m] iStart), ← hfEq,
            CD.ddsChain_face_verts j (L - (m + 1)) hr]
          have hidxV : (CD.ddsVerts j)[L - (m + 1) + 1]'(by omega) = (CD.ddsVerts j)[L - m]'(by omega) := by
            congr 1; omega
          rw [hidxV, hvM]
        have hmMem : (u ((finRotate k)^[m + 1] iStart)).val ∈
            ({s, (CD.ddsVerts j)[L - (m + 1)]'(by omega), (u ((finRotate k)^[m] iStart)).val} : Finset _) := by
          rw [hEqSet]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmMem
        rcases hmMem with h1 | h2 | h3
        · exact ((u _).property.1 h1.symm).elim
        · exact h2.symm
        · exfalso
          have hrotEq : (finRotate k)^[m + 1] iStart = (finRotate k)^[m] iStart := hu_inj h3
          have hv1 := congrArg Fin.val hrotEq
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv1
          have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
          have hStep1 : finRotate k ((finRotate k)^[m] iStart) = (finRotate k)^[m] iStart := by
            rw [← Function.iterate_succ_apply' (finRotate k) m iStart]; exact hrotEq
          have hv2 := congrArg Fin.val hStep1
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv2
          have hlt := ((finRotate k)^[m] iStart).isLt
          by_cases hlt1 : ((finRotate k)^[m] iStart).val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt1] at hv2; omega
          · rw [show ((finRotate k)^[m] iStart).val + 1 = k by omega, Nat.mod_self] at hv2; omega
      exact ⟨hvNext, fun _ => by simpa using hfEq⟩
  have hL_lt : L < k := by
    have hk4 : 4 ≤ k := interior_degree_ge_four D hsI
    by_contra hge
    have hge' : k ≤ L := by omega
    have h1 := (hWalk k hge').2 (by omega)
    have hprev : (finRotate k)^[k - 1] iStart = i0 := by
      apply (finRotate k).injective
      rw [← Function.iterate_succ_apply' (finRotate k) (k - 1) iStart, show (k - 1).succ = k by omega]
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt iStart.isLt]
    rw [hprev, hFi0] at h1
    have hdssM : (CD.ddsChain j)[L - k]'(by omega) ∈ dssFaces D :=
      h1 ▸ Finset.mem_toList.mp (CD.dss_perm.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hddsM : (CD.ddsChain j)[L - k]'(by omega) ∈ ddsFaces D :=
      Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem _⟩))
    have ha1 := (Finset.mem_filter.mp hdssM).2
    have ha2 := (Finset.mem_filter.mp hddsM).2
    omega
  refine ⟨?_, ?_⟩
  · -- `(CD.ddsVerts j).Nodup` from `hWalk` + `L < k`.
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    have hwa : (CD.ddsVerts j)[a.val]'ha = (u ((finRotate k)^[L - a.val] iStart)).val := by
      simpa only [show L - (L - a.val) = a.val by omega] using (hWalk (L - a.val) (by omega)).1
    have hwb : (CD.ddsVerts j)[b.val]'hb = (u ((finRotate k)^[L - b.val] iStart)).val := by
      simpa only [show L - (L - b.val) = b.val by omega] using (hWalk (L - b.val) (by omega)).1
    have hrotEq : (finRotate k)^[L - a.val] iStart = (finRotate k)^[L - b.val] iStart :=
      hu_inj (hwa.symm.trans (hab.trans hwb))
    have hv := congrArg Fin.val hrotEq
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val] at hv
    by_contra hne
    have hneVal : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have hdiff_lt (x y : Nat) (hxy : x < y) (hyL : y ≤ L)
        (hmod : (iStart.val + x) % k = (iStart.val + y) % k) : False := by
      have hkPos : 0 < k := by have := interior_degree_ge_four D hsI; omega
      have h1 : (iStart.val + y + (k - (iStart.val + x) % k)) % k =
          (iStart.val + x + (k - (iStart.val + x) % k)) % k := by
        rw [Nat.add_mod, ← hmod, ← Nat.add_mod]
      have hR : (iStart.val + x + (k - (iStart.val + x) % k)) % k = 0 := by
        have hlt := Nat.mod_lt (iStart.val + x) hkPos
        rw [Nat.add_mod (iStart.val + x)]
        by_cases hz : (iStart.val + x) % k = 0
        · simp [hz]
        · rw [show (k - (iStart.val + x) % k) % k = k - (iStart.val + x) % k from Nat.mod_eq_of_lt (by omega),
            show (iStart.val + x) % k + (k - (iStart.val + x) % k) = k by omega, Nat.mod_self]
      have hL2 : (iStart.val + y + (k - (iStart.val + x) % k)) % k = (y - x) % k := by
        have hEq1 : iStart.val + y + (k - (iStart.val + x) % k) =
            (y - x) + (iStart.val + x + (k - (iStart.val + x) % k)) := by omega
        rw [hEq1, Nat.add_mod, hR, Nat.add_zero, Nat.mod_mod]
      rw [hL2, hR, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rcases lt_or_gt_of_ne hneVal with hlt | hgt
    · exact hdiff_lt (L - b.val) (L - a.val) (by omega) (by omega) hv.symm
    · exact hdiff_lt (L - a.val) (L - b.val) (by omega) (by omega) hv
  · intro r hr
    have hfEq : (CD.ddsChain j)[r]'hr = (F ((finRotate k)^[L - r - 1] iStart)).val := by
      simpa only [show L - (L - r) = r by omega] using (hWalk (L - r) (by omega)).2 (by omega)
    have hvL : (CD.ddsVerts j)[r]'(by omega) = (u ((finRotate k)^[L - r] iStart)).val := by
      simpa only [show L - (L - r) = r by omega] using (hWalk (L - r) (by omega)).1
    have hvR : (CD.ddsVerts j)[r + 1]'(by omega) = (u ((finRotate k)^[L - r - 1] iStart)).val := by
      simpa only [show L - (L - r - 1) = r + 1 by omega] using (hWalk (L - r - 1) (by omega)).1
    rw [hfEq, hFdir, ← hvR, ← Function.iterate_succ_apply' (finRotate k) (L - r - 1) iStart,
      show (L - r - 1).succ = L - r by omega, ← hvL]

private theorem canonFanFacesOf_getElem_of_allNonLeaf {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hNoOOO : ∀ f ∈ E.survivingFaces, ¬ (f.val ⊆ BoundarySites D))
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hAllNL : ∀ b : Fin B0, isLeafBlock (E.blocks b) = false)
    (bs : List (Fin B0)) :
    (canonFanFacesOf E hNoOOO hCm4 bs).length = bs.length ∧
    ∀ (t : Nat) (ht : t < bs.length) (hf : t < (canonFanFacesOf E hNoOOO hCm4 bs).length),
      (canonFanFacesOf E hNoOOO hCm4 bs)[t]'hf =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 (bs[t]'ht) (hAllNL (bs[t]'ht)) := by
  have hMap : canonFanFacesOf E hNoOOO hCm4 bs =
      bs.map fun b => DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hNoOOO hCm4 b (hAllNL b) := by
    unfold canonFanFacesOf
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.filterMap_cons, List.map_cons, hAllNL b, ↓reduceDIte]
      exact congrArg _ ih
  refine ⟨by rw [hMap, List.length_map], fun t ht hf => ?_⟩
  simp only [hMap, List.getElem_map]

/-- Exact geometric orientation bundle (`K4CorridorGeomData`) for
`canonicalizeCorridorDecomp_sameCert_gThr` on any `a = 0` cover. -/
theorem canonicalizeCorridorDecomp_sameCert_geomData_gThr
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGThr : 0 < cert.gThrPrice →
      (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
      (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
        (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s))
    (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) (ha0 : cert.a = 0) :
    K4CorridorGeomData D cert E
      (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00).val := by
  let res := canonicalizeCorridorDecomp_sameCert_gThr D hT hchk hMatch E hGThr hConn hCoreE hWF hNoP3 hNo00
  let CD := res.val
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  let P := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
  let fan (idx : Fin P.size) :=
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
  have hAllNL : ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := fun b => by
    have h0 : (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = 0 :=
      hWF.leaf_count.trans ha0
    cases hL : isLeafBlock (E.blocks b) with
    | false => rfl
    | true =>
      have hm : b ∈ Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hL⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact (Finset.notMem_empty b hm).elim
  have hNoDoubleLeaf : ∀ i : Fin cert.B0, ∀ p, blockLeafParent (E.blocks i) = some p →
      p ∉ survivingDoublePocketSites D E := fun i p hp => by
    have hNL := hAllNL i
    cases hblk : E.blocks i <;> simp [blockLeafParent, isLeafBlock, hblk] at hp hNL
  let st := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractExcisedCoreStep D hT hConn E hWF.no_surviving_ooo
    hWF.leaf4Cm4_wf hCoreE hWF.leaf_per_site_le_one hNoP3 hNoDoubleLeaf P CR
  have hR4 : 4 ≤ CD.R := CR.hR4
  have hB0_ge3 : 3 ≤ cert.B0 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedComplex_three_le_B0 E
  -- Prove `CD.coreStartPos j = supBlkIdx ((finRotate P.size).symm (st j).idxCore)` and
  -- `CD.stepStartPos j = supBlkIdx (st j).idxCore` by induction on `j.val`.
  have hStepBnds (j : Fin CR.R) :
      CD.coreFanBnds j = (fan (st j).idxCore).fanBnds ∧
      (CD.step j).fanBnds = (st j).step.fanBnds := by
    refine ⟨rfl, ?_⟩
    change (canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step).fanBnds = (st j).step.fanBnds
    cases (st j).step <;> rfl
  have hStepBnds_end (j : Fin CR.R) :
      (finRotate cert.B0)^[((st j).step.fanBnds).length]
        (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st j).idxCore) =
      DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P
        ((finRotate P.size).symm (st (finRotate CR.R j)).idxCore) := by
    have hIdxNext : (st (finRotate CR.R j)).idxCore =
        (finRotate P.size)^[(st j).stepAdv] (st j).idxCore :=
      P.vertex.injective ((st (finRotate CR.R j)).idxCore_eq.trans (st j).idxNext_eq.symm)
    have hAdv := (st j).stepAdv_eq
    have hFB := (st j).fanBnds_eq
    cases hst : (st j).step with
    | directSSO _ =>
      rw [hst] at hAdv hFB
      have ha1 : (st j).stepAdv = 1 := hAdv
      have hsymm : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore = (st j).idxCore := by
        rw [hIdxNext, ha1, Function.iterate_one, (finRotate P.size).symm_apply_apply]
      rw [hsymm]; rfl
    | singlePocket tip tipSig fSss fL fR fF fB fP =>
      rw [hst] at hAdv hFB
      have ha2 : (st j).stepAdv = 2 := hAdv
      rw [ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
      have hEqB : fB = (fan (finRotate P.size (st j).idxCore)).fanBnds := by
        simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply] at hFB
        norm_num at hFB
        exact hFB
      have hsymm : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore =
          finRotate P.size (st j).idxCore := by
        rw [hIdxNext, ha2, Function.iterate_succ_apply', Function.iterate_one, (finRotate P.size).symm_apply_apply]
      rw [K4CorridorStep.fanBnds, hEqB, hsymm]
      have hend := (fan (finRotate P.size (st j).idxCore)).bnds_end
      simpa only [(finRotate P.size).symm_apply_apply] using hend
    | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fF fB =>
      rw [hst] at hAdv hFB
      have ha3 : (st j).stepAdv = 3 := hAdv
      rw [ha3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
      have hEqB : fB = (fan (finRotate P.size (st j).idxCore)).fanBnds ++
          (fan (finRotate P.size (finRotate P.size (st j).idxCore))).fanBnds := by
        simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply] at hFB
        norm_num [Function.iterate_succ_apply'] at hFB
        exact hFB
      have hsymm : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore =
          finRotate P.size (finRotate P.size (st j).idxCore) := by
        rw [hIdxNext, ha3, Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_one, (finRotate P.size).symm_apply_apply]
      rw [K4CorridorStep.fanBnds, hEqB, List.length_append, Nat.add_comm, Function.iterate_add_apply, hsymm]
      have hend1 := (fan (finRotate P.size (st j).idxCore)).bnds_end
      rw [(finRotate P.size).symm_apply_apply] at hend1
      rw [hend1]
      have hend2 := (fan (finRotate P.size (finRotate P.size (st j).idxCore))).bnds_end
      simpa only [(finRotate P.size).symm_apply_apply] using hend2
  have hStartPos : ∀ (n : ℕ) (hn : n < CD.R),
      CD.coreStartPos ⟨n, hn⟩ =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨n, hn⟩).idxCore) ∧
      CD.stepStartPos ⟨n, hn⟩ =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st ⟨n, hn⟩).idxCore := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hcore0 : CD.coreStartPos ⟨0, hn⟩ =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨0, hn⟩).idxCore) := by
        dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.coreBndOffset]
        simp only [List.take_zero, List.map_nil, List.sum_nil, Function.iterate_zero_apply]
        rfl
      refine ⟨hcore0, ?_⟩
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepStartPos_eq_iterate CD ⟨0, hn⟩, hcore0,
        show CD.coreFanBnds ⟨0, hn⟩ = (fan (st ⟨0, hn⟩).idxCore).fanBnds from rfl]
      exact (fan (st ⟨0, hn⟩).idxCore).bnds_end
    | succ m ih =>
      intro hn
      obtain ⟨_, hstepM⟩ := ih (by omega)
      have hrotM : finRotate CD.R ⟨m, by omega⟩ = ⟨m + 1, hn⟩ := by
        apply Fin.ext
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_eq_of_lt hn]
      have hcoreNext : CD.coreStartPos ⟨m + 1, hn⟩ =
          (finRotate cert.B0)^[((CD.step ⟨m, by omega⟩).fanBnds).length] (CD.stepStartPos ⟨m, by omega⟩) := by
        dsimp only [K4CorridorDecomp.coreStartPos, K4CorridorDecomp.stepStartPos, K4CorridorDecomp.coreBndOffset]
        rw [← Function.iterate_add_apply, Nat.add_comm ((CD.step ⟨m, by omega⟩).fanBnds).length, Nat.add_assoc]
        congr 1
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.map_append, List.sum_append]
        simp [List.getElem_finRange]
      have hcoreS : CD.coreStartPos ⟨m + 1, hn⟩ =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st ⟨m + 1, hn⟩).idxCore) := by
        let jm : Fin CD.R := ⟨m, by omega⟩
        rw [hcoreNext, hstepM,
          show (CD.step jm).fanBnds = (st jm).step.fanBnds from (hStepBnds jm).2]
        have hjm1 : (⟨m + 1, hn⟩ : Fin CR.R) = finRotate CR.R jm := hrotM.symm
        change (finRotate cert.B0)^[(st jm).step.fanBnds.length]
            (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st jm).idxCore) =
          DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P
            ((finRotate P.size).symm (st (⟨m + 1, hn⟩ : Fin CR.R)).idxCore)
        rw [hjm1]
        exact hStepBnds_end jm
      refine ⟨hcoreS, ?_⟩
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.stepStartPos_eq_iterate CD ⟨m + 1, hn⟩, hcoreS,
        show CD.coreFanBnds ⟨m + 1, hn⟩ = (fan (st ⟨m + 1, hn⟩).idxCore).fanBnds from rfl]
      exact (fan (st ⟨m + 1, hn⟩).idxCore).bnds_end
  have hCorePos (j : Fin CD.R) :
      CD.coreStartPos j =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm (st j).idxCore) :=
    (hStartPos j.val j.isLt).1
  have hStepPos (j : Fin CD.R) :
      CD.stepStartPos j =
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P (st j).idxCore :=
    (hStartPos j.val j.isLt).2
  have hdssDir : ∀ j : Fin CD.R,
      directedEdges (positiveTriangle (CD.dssFace j)) =
        {(CD.core j, CD.core (finRotate CD.R j)),
         (CD.core (finRotate CD.R j), CD.deepRight j),
         (CD.deepRight j, CD.core j)} := fun j => by
    change directedEdges (positiveTriangle (CR.dssFace j)) =
      {(CR.core j, CR.core (finRotate CR.R j)),
       (CR.core (finRotate CR.R j), CR.deepRight j),
       (CR.deepRight j, CR.core j)}
    have hne1 : CR.deepRight j ≠ CR.core j := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell j) (h ▸ CR.deepRight_mem j)
    have hne2 : CR.deepRight j ≠ CR.core (finRotate CR.R j) := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) (h ▸ CR.deepRight_mem j)
    exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hne1 hne2
      ((CR.dssFace_verts j).trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_rotL _ _ _))
      (CR.dssFace_dir j)
  have hDds := fun j => ddsChain_dir_and_nodup_of_dssFace_dir D CD hdssDir j
  have hBackingDir : ∀ (idx : Fin P.size) (b : Fin cert.B0), b ∈ (fan idx).fanBnds →
      directedEdges (positiveTriangle (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b))) =
        {(D.boundary.owner (E.blocks b).startIdx, D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx),
         (D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx, P.vertex idx),
         (P.vertex idx, D.boundary.owner (E.blocks b).startIdx)} := by
    intro idx b hb
    have hsp := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
    have hap : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) = P.vertex idx := by
      rcases ((fan idx).mem_bnds_iff b).mp hb with ⟨_, h⟩ | hpar
      · exact h
      · have hNL := hAllNL b; cases hblk : E.blocks b <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    rw [hap] at hsp; exact hsp.2.2.2
  refine {
    hR4 := hR4
    hB0_ge3 := hB0_ge3
    coreFanFaces_ordered := fun j t ht hf => by
      have hge := (canonFanFacesOf_getElem_of_allNonLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hAllNL (CD.coreFanBnds j)).2 t ht hf
      have hCoreEq : CD.core j = CR.core j := rfl
      change directedEdges (positiveTriangle ((canonFanFacesOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (CD.coreFanBnds j))[t]'hf)) = _
      rw [hge, hCoreEq, ← (st j).idxCore_eq]
      exact hBackingDir (st j).idxCore ((CD.coreFanBnds j)[t]'ht) (List.getElem_mem ht)
    ddsVerts_nodup := fun j => (hDds j).1
    ddsChain_dir := fun j => (hDds j).2
    dssFace_dir := hdssDir
    step_geom := fun j => by
      have hIdxCore : P.vertex (st j).idxCore = CD.core j := (st j).idxCore_eq
      have hSupCore : P.support (st j).idxCore = D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx := by
        rw [hStepPos j, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
      have hSupNext : P.support ((finRotate P.size).symm (st (finRotate CR.R j)).idxCore) =
          D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx := by
        change P.support ((finRotate P.size).symm (st (finRotate CD.R j)).idxCore) = _
        rw [hCorePos (finRotate CD.R j), DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
      have hIdxNext : P.vertex ((finRotate P.size)^[(st j).stepAdv] (st j).idxCore) =
          CD.core (finRotate CD.R j) := (st j).idxNext_eq
      change match canonStepOf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (st j).step with
        | .directSSO _ => _
        | .singlePocket _ _ _ _ _ _ _ _ => _
        | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => _
      cases hst : (st j).step with
      | directSSO fSso =>
        dsimp only [canonStepOf]
        have ha1 : (st j).stepAdv = 1 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
        have hSsoEq : fSso = P.outsideFace (st j).idxCore := by
          have h1 := (st j).nonDss_eq
          have h2 := (st j).direct_sss_empty (by rw [hst]; rfl)
          have h3 := (st j).ssoFaces_eq
          rw [ha1, List.finRange_succ, List.finRange_zero] at h3
          simp only [List.map_cons, List.map_nil, Fin.val_zero, Function.iterate_zero_apply] at h3
          rw [hst, h2, h3] at h1
          simp only [K4CorridorStep.nonDssFaces, List.nil_append, List.cons_append] at h1
          exact (List.cons.inj h1).1
        rw [hSsoEq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hSupCore]
        rw [ha1, Function.iterate_one] at hIdxNext; rw [hIdxNext]
      | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        dsimp only [canonStepOf]
        obtain ⟨htipEq, _, _, _, _, _, hSssEq⟩ := (st j).single_shell_spec _ _ _ _ _ _ _ _ hst
        have ha2 : (st j).stepAdv = 2 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
        have hSsoEq := (st j).ssoFaces_eq
        rw [ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hSsoEq
        simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ, Function.iterate_zero_apply] at hSsoEq
        have hNd := (st j).nonDss_eq
        rw [hst, hSssEq, hSsoEq] at hNd
        simp only [K4CorridorStep.nonDssFaces, List.cons_append, List.nil_append, List.cons.injEq] at hNd
        obtain ⟨hfSssEq, hfSsoLEq, hfSsoREq, _⟩ := hNd
        have hShP := (st j).shellSites_perm
        rw [hst, ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hShP
        simp only [K4CorridorStep.shellSites, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ,
          Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, hIdxCore] at hShP
        have hTipVert : P.vertex (finRotate P.size (st j).idxCore) = tip :=
          List.mem_singleton.mp ((List.Perm.cons_inv hShP).symm.mem_iff.mp List.mem_cons_self)
        have hNextVert : P.vertex (finRotate P.size (finRotate P.size (st j).idxCore)) = CD.core (finRotate CD.R j) := by
          simpa only [ha2, Function.iterate_succ_apply', Function.iterate_zero_apply] using hIdxNext
        have hSymmEq : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore = finRotate P.size (st j).idxCore := by
          have := P.vertex.injective ((st (finRotate CR.R j)).idxCore_eq.trans hNextVert.symm)
          rw [this, (finRotate P.size).symm_apply_apply]
        have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds := by
          have hFB := (st j).fanBnds_eq
          rw [hst, ha2, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
          simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
            Function.iterate_zero_apply] at hFB
          norm_num at hFB
          exact hFB
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hsp := CR.outerCoreApex_spec j
          have hfsp := CR.outerCoreFace_spec j
          rw [hfSssEq, htipEq]
          exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
            (hsp.2.2.2.trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_rotL _ _ _)) hfsp.2.2.2
        · rw [hfSsoLEq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hTipVert, hSupCore]
        · rw [hfSsoREq]
          simp only [Nat.zero_add, Function.iterate_one]
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hTipVert, hNextVert, ← hSymmEq, hSupNext]
        · intro t ht hf
          have hge := (canonFanFacesOf_getElem_of_allNonLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hAllNL fanB).2 t ht hf
          rw [hge, ← hTipVert]
          exact hBackingDir (finRotate P.size (st j).idxCore) (fanB[t]'ht) (hFanBEq ▸ List.getElem_mem ht)
      | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
        dsimp only [canonStepOf]
        obtain ⟨hsMEq, heDP, hLenB, _, hf1Eq, hOr, hSssEq⟩ :=
          (st j).double_shell_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hst
        have ha3 : (st j).stepAdv = 3 := by have := (st j).stepAdv_eq; rw [hst] at this; exact this
        have hSsoEq := (st j).ssoFaces_eq
        rw [ha3, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finRange_three_map] at hSsoEq
        have hNd := (st j).nonDss_eq
        rw [hst, hSssEq, hSsoEq] at hNd
        simp only [K4CorridorStep.nonDssFaces, List.cons_append, List.nil_append, List.cons.injEq] at hNd
        obtain ⟨_, _, hs1Eq, hs2Eq, hs3Eq, _⟩ := hNd
        have hf1NeF2 : f1 ≠ f2 := by
          have hndS := (st j).sssFaces_nodup
          rw [hSssEq, List.nodup_cons, List.mem_singleton] at hndS; exact hndS.1
        have hf1Dir : directedEdges (positiveTriangle f1) =
            {(CD.core (finRotate CD.R j), CD.core j), (CD.core j, sM), (sM, CD.core (finRotate CD.R j))} := by
          have hsp := CR.outerCoreApex_spec j
          have hfsp := CR.outerCoreFace_spec j
          rw [hf1Eq, hsMEq]
          exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hsp.2.2.1 hsp.2.1
            (hsp.2.2.2.trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_rotL _ _ _)) hfsp.2.2.2
        have hNextVert : P.vertex (finRotate P.size (finRotate P.size (finRotate P.size (st j).idxCore))) =
            CD.core (finRotate CD.R j) := by
          simpa only [ha3, Function.iterate_succ_apply', Function.iterate_zero_apply] using hIdxNext
        have hSymmEq : (finRotate P.size).symm (st (finRotate CR.R j)).idxCore =
            finRotate P.size (finRotate P.size (st j).idxCore) := by
          have := P.vertex.injective ((st (finRotate CR.R j)).idxCore_eq.trans hNextVert.symm)
          rw [this, (finRotate P.size).symm_apply_apply]
        have hFanBEq : fanB = (fan (finRotate P.size (st j).idxCore)).fanBnds ++
            (fan (finRotate P.size (finRotate P.size (st j).idxCore))).fanBnds := by
          have hFB := (st j).fanBnds_eq
          rw [hst, ha3, List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero] at hFB
          simp only [K4CorridorStep.fanBnds, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Fin.val_zero, Fin.val_succ,
            Function.iterate_zero_apply] at hFB
          norm_num [Function.iterate_succ_apply'] at hFB
          exact hFB
        -- Determine which of `idx1 = finRotate idxCore`, `idx2 = finRotate idx1` is `sT` vs `sM`.
        let idx1 := finRotate P.size (st j).idxCore
        let idx2 := finRotate P.size idx1
        have hShP := (st j).shellSites_perm
        rw [hst, ha3, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finRange_three_map, hIdxCore] at hShP
        have hPairPerm : [sT, sM].Perm [P.vertex idx1, P.vertex idx2] := List.Perm.cons_inv hShP
        have hNeTM : sT ≠ sM := by
          obtain ⟨_, u, w, _, _, huw, hEqP, _, _⟩ := Finset.mem_filter.mp heDP
          intro hEq; rw [hEq, Finset.pair_eq_singleton] at hEqP
          have := congrArg Finset.card hEqP; rw [Finset.card_singleton, Finset.card_pair huw] at this; omega
        have hTNotC : sT ≠ CD.core j ∧ sT ≠ CD.core (finRotate CD.R j) := by
          obtain ⟨_, u, w, huP, hwP, _, hEqP, _, _⟩ := Finset.mem_filter.mp heDP
          have hsTP : sT ∈ survivingPureShell D E := by
            have hm : sT ∈ ({u, w} : Finset _) := by rw [← hEqP]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
          have hdisj := (DiskCovering.N30.Lower.Residual.OneDeep.Realization.deepShellSites_union_pureShellSites D).2
          have hC0 : CD.core j = CR.core j := rfl
          have hC1 : CD.core (finRotate CD.R j) = CR.core (finRotate CR.R j) := rfl
          exact ⟨fun h => Finset.disjoint_left.mp hdisj (CR.core_mem_deepShell j) ((h.trans hC0) ▸ (Finset.mem_inter.mp hsTP).1),
                 fun h => Finset.disjoint_left.mp hdisj (CR.core_mem_deepShell _) ((h.trans hC1) ▸ (Finset.mem_inter.mp hsTP).1)⟩
        have hMNotC : sM ≠ CD.core j ∧ sM ≠ CD.core (finRotate CD.R j) := by
          have hsp := CR.outerCoreApex_spec j; rw [hsMEq]; exact ⟨hsp.2.1, hsp.2.2.1⟩
        have hFbOk := (st j).fan_bounds_ok
        have hg_of (v : Fin D.m) (hv : v ∈ [sT, sM]) (idx : Fin P.size) (hvi : P.vertex idx = v) :
            (v = sT ∧ (fan idx).fanBnds.length = gT) ∨ (v = sM ∧ (fan idx).fanBnds.length = gM) := by
          have h := hFbOk v (by rw [hst]; exact List.mem_cons_of_mem _ hv) idx hvi
          rcases h with ⟨hC, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩ | ⟨_, sT', sM', gT', gM', _, _, _, _, _, _, _, _, hEq, hOrG⟩
          · rcases List.mem_cons.mp hv with rfl | h2
            · exact (hTNotC.1 hC).elim
            · exact (hMNotC.1 ((List.mem_singleton.mp h2) ▸ hC)).elim
          · rw [hst] at hEq; cases hEq
          · rw [hst] at hEq; cases hEq; exact hOrG
        cases orient with
        | left2L =>
          rcases hOr with ⟨_, hN_T, hf2Val⟩ | ⟨hbad, _⟩
          · -- In `.left2L`, `P.vertex idx1 = sT` and `P.vertex idx2 = sM`.
            -- Prove `P.vertex idx1 ≠ sM`: otherwise `P.vertex idx2 = sT` is adjacent to `core (j+1)` via `P.outsideFace idx2`,
            -- contradicting `neighbors sT ∩ deepShellSites = {core j}`.
            have hV1 : P.vertex idx1 = sT ∧ P.vertex idx2 = sM := by
              have hmem1 : P.vertex idx1 ∈ [sT, sM] := hPairPerm.symm.mem_iff.mp List.mem_cons_self
              have hmem2 : P.vertex idx2 ∈ [sT, sM] := hPairPerm.symm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
              have hne12 : P.vertex idx1 ≠ P.vertex idx2 := fun h => by
                have := hPairPerm.nodup_iff.mp (List.nodup_cons.mpr ⟨by simp [hNeTM], List.nodup_singleton _⟩)
                rw [List.nodup_cons, List.mem_singleton] at this; exact this.1 h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
              rcases hmem1 with h1 | h1
              · refine ⟨h1, hmem2.resolve_left (fun h2 => hne12 (h1.trans h2.symm))⟩
              · exfalso
                have h2 : P.vertex idx2 = sT := hmem2.resolve_right (fun h2 => hne12 (h1.trans h2.symm))
                have hadj : VoronoiAdjacent D.center sT (CD.core (finRotate CD.R j)) := by
                  have hdir := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges P idx2
                  rw [h2, hNextVert] at hdir
                  obtain ⟨_, _, ha, hb, hne, _, _, _⟩ :=
                    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
                      D.normalizedCover (P.outsideFace idx2) (a := CD.core (finRotate CD.R j)) (b := sT) (by rw [hdir]; simp)
                  exact (adjacent_of_face D (P.outsideFace idx2) hne ha hb).symm
                have hIn : CD.core (finRotate CD.R j) ∈ neighbors D.center sT ∩ deepShellSites D :=
                  Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj,
                    CR.core_mem_deepShell _⟩
                rw [hN_T, Finset.mem_singleton] at hIn
                exact (CR.core_adj_next j).1 hIn.symm
            have hLen1 : (fan idx1).fanBnds.length = gT := by
              rcases hg_of sT (by simp) idx1 hV1.1 with ⟨_, h⟩ | ⟨hEq, _⟩
              · exact h
              · exact (hNeTM hEq).elim
            have hSupMid : P.support idx1 =
                D.boundary.owner (E.blocks ((finRotate cert.B0)^[gT] (CD.stepStartPos j))).startIdx := by
              rw [hStepPos j, ← hLen1]
              have hend := (fan idx1).bnds_end
              rw [(finRotate P.size).symm_apply_apply] at hend
              rw [hend, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
            have hf2Dir : directedEdges (positiveTriangle f2) =
                {(sM, CD.core j), (CD.core j, sT), (sT, sM)} := by
              have hCoreEq : CD.core j = CR.core j := rfl
              have hBase : (sM, CD.core j) ∈ directedEdges (positiveTriangle f2) := by
                rcases DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directed_edge_mem_or_rev_of_face f2 hMNotC.1.symm
                    (by rw [hf2Val, hCoreEq]; simp) (by rw [hf2Val]; simp) with hsame | hrev
                · exact (hf1NeF2 (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
                    D.normalizedCover f1 f2 (CD.core j, sM) (by rw [hf1Dir]; simp) hsame)).elim
                · exact hrev
              exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hNeTM hTNotC.1
                (hf2Val.trans (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.finset_triple_12 _ _ _)) hBase
            refine ⟨hf1Dir, hf2Dir, ?_, ?_, ?_, ?_⟩
            · rw [hs1Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hV1.1, hSupCore]
            · rw [hs2Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hV1.1, hV1.2, hSupMid]
            · rw [hs3Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hV1.2, hNextVert, ← hSymmEq, hSupNext]
            · intro t ht hf
              have hge := (canonFanFacesOf_getElem_of_allNonLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hAllNL fanB).2 t ht hf
              rw [hge]
              by_cases htg : t < gT
              · simp only [htg, ↓reduceIte, ← hV1.1]
                have hbMem : fanB[t]'ht ∈ (fan idx1).fanBnds := by
                  have : (fanB)[t]'ht = ((fan idx1).fanBnds ++ (fan idx2).fanBnds)[t]'(hFanBEq ▸ ht) := by
                    congr 1
                  rw [this, List.getElem_append_left (by omega)]
                  exact List.getElem_mem (by omega)
                exact hBackingDir idx1 (fanB[t]'ht) hbMem
              · simp only [htg, ↓reduceIte, ← hV1.2]
                have hbMem : fanB[t]'ht ∈ (fan idx2).fanBnds := by
                  have : (fanB)[t]'ht = ((fan idx1).fanBnds ++ (fan idx2).fanBnds)[t]'(hFanBEq ▸ ht) := by
                    congr 1
                  rw [this, List.getElem_append_right (by omega)]
                  exact List.getElem_mem (by
                    have hlt' : t < (fan idx1).fanBnds.length + (fan idx2).fanBnds.length := by
                      simpa [hFanBEq, List.length_append] using ht
                    omega)
                exact hBackingDir idx2 (fanB[t]'ht) hbMem
          · cases hbad
        | right2R =>
          rcases hOr with ⟨hbad, _⟩ | ⟨_, hN_T, hf2Val⟩
          · cases hbad
          · have hV1 : P.vertex idx1 = sM ∧ P.vertex idx2 = sT := by
              have hmem1 : P.vertex idx1 ∈ [sT, sM] := hPairPerm.symm.mem_iff.mp List.mem_cons_self
              have hmem2 : P.vertex idx2 ∈ [sT, sM] := hPairPerm.symm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
              have hne12 : P.vertex idx1 ≠ P.vertex idx2 := fun h => by
                have := hPairPerm.nodup_iff.mp (List.nodup_cons.mpr ⟨by simp [hNeTM], List.nodup_singleton _⟩)
                rw [List.nodup_cons, List.mem_singleton] at this; exact this.1 h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
              rcases hmem1 with h1 | h1
              · exfalso
                have hadj : VoronoiAdjacent D.center sT (CD.core j) := by
                  have hdir := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges P (st j).idxCore
                  rw [h1, hIdxCore] at hdir
                  obtain ⟨_, _, ha, hb, hne, _, _, _⟩ :=
                    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
                      D.normalizedCover (P.outsideFace (st j).idxCore) (a := sT) (b := CD.core j) (by rw [hdir]; simp)
                  exact adjacent_of_face D (P.outsideFace (st j).idxCore) hne ha hb
                have hIn : CD.core j ∈ neighbors D.center sT ∩ deepShellSites D :=
                  Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj,
                    CR.core_mem_deepShell j⟩
                rw [hN_T, Finset.mem_singleton] at hIn
                exact (CR.core_adj_next j).1 hIn
              · refine ⟨h1, hmem2.resolve_right (fun h2 => hne12 (h1.trans h2.symm))⟩
            have hLen1 : (fan idx1).fanBnds.length = gM := by
              rcases hg_of sM (by simp) idx1 hV1.1 with ⟨hEq, _⟩ | ⟨_, h⟩
              · exact (hNeTM hEq.symm).elim
              · exact h
            have hSupMid : P.support idx1 =
                D.boundary.owner (E.blocks ((finRotate cert.B0)^[gM] (CD.stepStartPos j))).startIdx := by
              rw [hStepPos j, ← hLen1]
              have hend := (fan idx1).bnds_end
              rw [(finRotate P.size).symm_apply_apply] at hend
              rw [hend, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.owner_supBlkIdx]
            have hf2Dir : directedEdges (positiveTriangle f2) =
                {(CD.core (finRotate CD.R j), sM), (sM, sT), (sT, CD.core (finRotate CD.R j))} := by
              have hCoreEq : CD.core (finRotate CD.R j) = CR.core (finRotate CR.R j) := rfl
              have hBase : (CD.core (finRotate CD.R j), sM) ∈ directedEdges (positiveTriangle f2) := by
                rcases DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directed_edge_mem_or_rev_of_face f2 hMNotC.2
                    (by rw [hf2Val]; simp) (by rw [hf2Val, hCoreEq]; simp) with hsame | hrev
                · exact (hf1NeF2 (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
                    D.normalizedCover f1 f2 (sM, CD.core (finRotate CD.R j)) (by rw [hf1Dir]; simp) hsame)).elim
                · exact hrev
              exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hTNotC.2 hNeTM hf2Val hBase
            refine ⟨hf1Dir, hf2Dir, ?_, ?_, ?_, ?_⟩
            · rw [hs1Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hIdxCore, hV1.1, hSupCore]
            · rw [hs2Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hV1.1, hV1.2, hSupMid]
            · rw [hs3Eq, DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.patchOutsideFace_directedEdges, hV1.2, hNextVert, ← hSymmEq, hSupNext]
            · intro t ht hf
              have hge := (canonFanFacesOf_getElem_of_allNonLeaf E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hAllNL fanB).2 t ht hf
              rw [hge]
              by_cases htg : t < gM
              · simp only [htg, ↓reduceIte, ← hV1.1]
                have hbMem : fanB[t]'ht ∈ (fan idx1).fanBnds := by
                  have : (fanB)[t]'ht = ((fan idx1).fanBnds ++ (fan idx2).fanBnds)[t]'(hFanBEq ▸ ht) := by
                    congr 1
                  rw [this, List.getElem_append_left (by omega)]
                  exact List.getElem_mem (by omega)
                exact hBackingDir idx1 (fanB[t]'ht) hbMem
              · simp only [htg, ↓reduceIte, ← hV1.2]
                have hbMem : fanB[t]'ht ∈ (fan idx2).fanBnds := by
                  have : (fanB)[t]'ht = ((fan idx1).fanBnds ++ (fan idx2).fanBnds)[t]'(hFanBEq ▸ ht) := by
                    congr 1
                  rw [this, List.getElem_append_right (by omega)]
                  exact List.getElem_mem (by
                    have hlt' : t < (fan idx1).fanBnds.length + (fan idx2).fanBnds.length := by
                      simpa [hFanBEq, List.length_append] using ht
                    omega)
                exact hBackingDir idx2 (fanB[t]'ht) hbMem
  }

/-- Abstract transport of `K4CorridorGeomData` across `k4CorridorDecomp_rebind_no00`. -/
theorem k4CorridorDecomp_rebind_no00_geomData
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD0 : K4CorridorDecomp D { cert with no00 := false } E)
    (hNo00 : cert.no00 = true → ∀ j : Fin CD0.R, (CD0.step j).isDirectSSO = true →
      ¬((CD0.core_sig j).isLp = false ∧ (CD0.core_sig (finRotate CD0.R j)).isLp = false ∧
        (CD0.core_sig j).xb = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).xb = 0 ∧
        (CD0.core_sig j).g = 0 ∧ (CD0.core_sig (finRotate CD0.R j)).g = 0))
    (hG : K4CorridorGeomData D { cert with no00 := false } E CD0) :
    K4CorridorGeomData D cert E (k4CorridorDecomp_rebind_no00 CD0 hNo00) := {
  hR4 := hG.hR4
  hB0_ge3 := hG.hB0_ge3
  coreFanFaces_ordered := hG.coreFanFaces_ordered
  ddsVerts_nodup := hG.ddsVerts_nodup
  ddsChain_dir := hG.ddsChain_dir
  dssFace_dir := hG.dssFace_dir
  step_geom := fun j => by
    have hs := hG.step_geom j
    dsimp only [k4CorridorDecomp_rebind_no00]
    cases hst : CD0.step j with
    | directSSO _ => rw [hst] at hs; exact hs
    | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at hs; exact hs
    | doublePocket orient _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hst] at hs; cases orient <;> exact hs
}

/-- **Unconditional `K4CorridorGeomData` for `canonicalizeCorridorDecomp`** (`a = 0`). -/
theorem canonicalizeCorridorDecomp_geomData
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (ha0 : cert.a = 0) :
    K4CorridorGeomData D cert E
      (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val := by
  unfold canonicalizeCorridorDecomp
  dsimp only
  let c' : K4SliceCert := { cert with no00 := false }
  have hchk' : checkK4Slice c' = true := checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hGuards' : K4PocketAndFanGuards D c' :=
    ⟨hGuards.sMin_le, hGuards.exactS_eq, hGuards.allowS1_false, hGuards.gThr_witness, hGuards.c2_price_guard⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  exact k4CorridorDecomp_rebind_no00_geomData _ _
    (canonicalizeCorridorDecomp_sameCert_geomData_gThr D hT hchk' hMatch' E
      (fun hg => Or.inl (hGuards'.gThr_witness hg)) hConn hCoreE hWF'
      hNoP3 (K4No00Guard.of_false rfl) ha0)

/-- Backward-compatible wrapper around `canonicalizeCorridorDecomp_sameCert_geomData_gThr`
for callers holding raw `K4PocketAndFanGuards D cert`. -/
theorem canonicalizeCorridorDecomp_sameCert_geomData
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) (ha0 : cert.a = 0) :
    K4CorridorGeomData D cert E
      (canonicalizeCorridorDecomp_sameCert D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00).val :=
  canonicalizeCorridorDecomp_sameCert_geomData_gThr D hT hchk hMatch E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF hNoP3 hNo00 ha0

end DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
