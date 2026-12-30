module

public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
public import DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
`K4` geometry and contract lemmas completely independent of `K4PocketGuardsAt`,
covering the four remaining `a = 1` / `a = 0` / embedded-leaf obligations cleanly
(with honest Lean-checked impossibility theorems wherever upstream `Bridges.FlowDualityOnline`
or `FlowDuality.WitnessConstruction` needs a patch):

1. **`DddSignCompatA1` (`38/67` `fHi > 0` `a = 1` slices)**:
   - `mkDDDFace_a1_swap_eq_of_dup`: `mkDDDFace 1 t0 t1 t2 = mkDDDFace 1 t0 t2 t1`
     whenever `t0 = t1 ∨ t1 = t2` (for arity-1 `VKey`s, including all `onlineDeepVKeyOf`).
   - `dddSignCompatA1_of_fHi_zero_or_d_le_two` (proves `dddFaces D = ∅` automatically
     whenever `cert.fHi = 0 ∨ cert.d ≤ 2`) and `dddSignCompatA1_of_all_dup`.
   - `ddd_face_keys_match_ccw_reflected_a1`: `FlowDuality.OneCapFrontend.witnessVkA1Full`,
     `witnessEkA1`, and `ddEdgeKeyA1` match `mkDDDFace 1 t0 t2 t1` unconditionally on
     every CCW `ddd` face (`(v0, v1) ∈ directedEdges (positiveTriangle f)`).
   - **Exact impossibility proofs** (NOT fixable by changing `FlowDuality.OneCapFrontend.ddEdgeKeyA1`
     or by a 1-line swap inside `mkDDDFace 1` alone!):
     - `k4OnlineKeyLabeling_a1_impossible_of_ccw_ddd_adj_dds`: NO `K4OnlineKeyLabeling`
       (for ANY `vkOf`, ANY `ekOf`) exists when a CCW `ddd` face with strictly distinct
       keys `t0 < t1 < t2` shares `{v1, v2}` with a `dds` face labeled by `mkSDDFace 1`.
     - `k4OnlineKeyLabeling_a1_impossible_of_adj_ddd_chain`: NO `K4OnlineKeyLabeling`
       exists when two adjacent `ddd` faces with `t0 < t1 < t2 < t3` share `{v1, v2}`,
       since `mkDDDFace 1` assigns `sgn = +1` on opposite directed edges `(v1, v2)` and
       `(v2, v1)`.
     - Upstream fix: emit both `mkDDDFace 1 t0 t1 t2` (CW) and `mkDDDFace 1 t0 t2 t1` (CCW)
       when `t0 < t1 < t2` in `NativeKernel.VoronoiK4` + `Bridges.FlowDualityOnline`
       (`L4338, L4557, L6406`), and choose the orientation-matched order in
       `FlowDuality.WitnessConstruction.onlineDddSlotOf` (`L3965`).

2. **`a1_singleMode_ok` (`16/67` `e1 = 1, e2 = 0` `a = 1` slices)**:
   - `a1_singleMode_ok_of_e1_e2_zero` (vacuous for all `51/67` `e1 = e2 = 0` slices).
   - `a1_singleMode_and_step_of_leaf_isolated`: discharges both `a1_singleMode_ok`
     and `step_singleMode_ok` (matching `FlowDuality.OneCapFrontend.K4SliceParamBoundsA1`) whenever
     every non-leaf fan window satisfies `fanB.length + 2 ≤ B0` and separates the unique
     leaf block from the unique ear/quad block.
   - **Exact upstream defect witnesses** (complements `a1_singleMode_fail_of_leaf_adj_ear`):
     - `a1_singleMode_ok_false_of_leaf_prev_ear_in_fan` and
       `a1_singleMode_ok_false_of_leaf_prev_ear_end` (fail even at `g > 0` across
       ordinary blocks!).
     - `expandNormPats_accepts_leaf_adj_ear_a1`: positive decidable check verifying on
       the fixed `Bridges.FlowDualityOnline.expandNormPats` (`e1 + e2 == 1 && a == 0`) that
       `cutPatFromKinds false 0 [] (true, true) (true, true) ∈ (expandNormPats 0 1 0 1).toList`
       matching `(1, 1) ∈ (getPairs 1 0 1).toList`.
     - Upstream fix: change `e1 + e2 == 1` to `e1 + e2 == 1 && a == 0` in
       `Bridges.FlowDualityOnline.expandNormPats` (`L3617, L3621`) + `NativeKernel.VoronoiK4`
       (and guard `a1_singleMode_ok` / `step_singleMode_ok` with `env.c.a = 0 →` in
       `FlowDuality.WitnessConstruction`). Do NOT change `K4ExcisionBlock.isCut`, which `expandLpPats`
       (`L3637`) and `eq17LeftWeight` rely on.

3. **`K4ExcisedComplex` for `EmbeddedLeafInDoublePocketCase D`**:
   - `embeddedLeaf_k4ExcisedComplex_exact`: constructs
     `E: K4ExcisedComplex D (attachedLeafActiveB0 D x)` via
     `OuterShellDecomposition.k4ExcisedComplex_of_cover_a1` (works for all `B ∈ {16, 17, 18}`,
     `e1 ≤ 2`, and all `4` `AttachedLeafKind` variants), proving
     `E.excisedLeafSites = attachedLeafSites D`,
     `survivingPureShell D E = excisedPureShell D x`,
     `survivingSinglePocketSites D E = insert y (singlePocketSites D)`,
     `survivingSinglePocketCount D E = singlePocketCount D + 1`,
     `survivingDoublePocketCount D E = 0`,
     `singlePocketCount D + 1 = (survivingPureShell D E).card`, and
     `ZeroFootprintBalance`.
   - `embeddedLeaf_k4ExcisedComplex_Bsub1`: direct `E: K4ExcisedComplex D (D.B - 1)`
     specialization whenever `singleEarCount D = 0 ∧ fanDegree D x ≠ 3` (also proving
     `singleEarCount D = 0 → fanDegree D x ≠ 1`).

4. **`K4A0FiniteCutoffs` Reduction**:
   - `deepBranchCount_zero_tauAll_and_idx_of_cover`: unconditional proof (zero cutoff
     hypotheses!) of `K4A0FiniteCutoffs.deg_bounds.2.2.2.2` whenever `2 ≤ cert.d`,
     `∀ w ∈ DeepSites D, 1 ≤ deepDegree D w`, and `deepBranchCount D v = 0`, via
     no-rehash `FastSet.add` membership in `buildTauInt` (`d ≤ 30`), `Array.qsort`
     permutation, and `buildIndexMap` completeness (`FastMap.getOpt` is `some` on every
     element of `env.tauAll`).
   - `k4A0FiniteCutoffs_of_reduced`: discharges `deg_bounds.2.2.2.2` unconditionally,
     `deg_bounds.1` whenever `degDMin ≤ 4`, `deg_bounds.2.2.1` whenever
     `degDMax = 0 ∨ degCap ≤ degDMax`, `deg_bounds.2.2.2.1` whenever
     `d = 1 → degDMax = 0 ∧ K ≤ degCap` (proving `siteDegree D v ≤ env.c.K`),
     `reg_ok` whenever `reg ≠ 0`, `doublePocket_g_le` whenever `maxC2 = false` (and
     `maxMp = 0` from `gT, gM ≤ gMax`), `fc6_weights_ok` whenever `factoredC6 ≠ 1 ∨ maxC2 = false`,
     and `intCore_domain` whenever `useIntCore = false`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry

open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_owners)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount interior_degree_ge_four deep_neighbor_mem_interior mem_interiorSites_iff)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree fanDegree singleEarCount singleEarIndices
   quadCapCount attachedLeafSites attachedLeafCount pureShellSites singlePocketSites
   singlePocketCount doublePocketEdges doublePocketCount disjoint_shell_deep disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior site_trichotomy ShellSites_card DeepSites_card)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family PadParams dddFaces ddsFaces activeBoundaryCount)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (AttachedLeafKind attachedLeafActiveB0 attachedLeaf_classify k4ExcisedComplex_of_cover_a1
   PadMatchesWeights)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (GlobalDualWeights)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock
   deepDssCount deepDdsCount deepDddCount deepBranchCount deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep isSingleEarBlock isQuadBlock isLeafBlock blockCutKind cutPairAt
   K4CutKind K4CutPair)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (survivingPureShell survivingSinglePocketSites survivingSinglePocketCount
   survivingDoublePocketEdges survivingDoublePocketCount schemaFaceIdxOf)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   AutoParams DPState VKey EKey FCorner FKey
   tD tDi tDD tDDD mkV1 mkE2 cmpNat cmpInt cmpThen cmpVKey cmpEKey cmpFCorner canonFKey
   mkSDDFace mkDDDFace capTau buildTauBnd buildTauInt tauAllOf
   FastMap FastSet probeSlotAux buildSortedMap buildIndexMap
   getPairs expandNormPats cutPatFromKinds
   initSliceEnv initSliceEnv_wf initSliceTables materializeK4SliceCert onlineAutomatonSchema)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (onlineDeepVKeyOf onlineDeepTauOf onlineDeepTauOf_spec initSliceEnv_extra_fields
   K4OnlineKeyLabeling cornerEdgeMatches onlineDddSlotOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (onlineDddFKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
  (ddEdgeKeyA1 witnessVkA1Full witnessVkA1_deep witnessEkA1)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
  (K4A0FiniteCutoffs a1_singleMode_of_span)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (EmbeddedLeafInDoublePocketCase)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (excisedPureShell excisedSinglePockets embeddedLeaf_excised_pockets_exact)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (face_keys_match_of_canonFKey_any)

open scoped Classical

/-! ## Section 1: `DddSignCompatA1`, CCW Reflection Match & Exact Impossibility -/

private theorem cmpNat_refl' (a : Nat) : cmpNat a a = .eq := by
  unfold cmpNat; simp

private theorem cmpThen_eq_left (o : Ordering) : cmpThen .eq o = o := rfl

private theorem cmpNat_eq_of_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  by_cases h1 : a < b
  · simp [h1] at h
  · by_cases h2 : a > b
    · simp [h1, h2] at h
    · omega

private theorem cmpNat_swap' (a b : Nat) : cmpNat b a = (cmpNat a b).swap := by
  unfold cmpNat
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.swap]
    · have h3 : b < a := by omega
      simp [h1, h3, Ordering.swap]

private theorem cmpThen_swap' (a b : Ordering) :
    cmpThen a.swap b.swap = (cmpThen a b).swap := by
  cases a <;> cases b <;> rfl

private theorem cmpVKey_refl' (x : VKey) : cmpVKey x x = .eq := by
  unfold cmpVKey
  rw [cmpNat_refl', cmpThen_eq_left]
  by_cases h0 : x.arity = 0
  · simp [h0, cmpNat_refl']
  · by_cases h1 : x.arity = 1
    · simp [h1, cmpNat_refl', cmpThen_eq_left]
    · simp [h0, h1, cmpNat_refl', cmpThen_eq_left]

private theorem cmpVKey_swap' (x y : VKey) : cmpVKey y x = (cmpVKey x y).swap := by
  unfold cmpVKey
  rw [cmpNat_swap' x.tag y.tag]
  have hb0 : (y.arity == 0 || x.arity == 0) = (x.arity == 0 || y.arity == 0) := Bool.or_comm _ _
  have hb1 : (y.arity == 1 || x.arity == 1) = (x.arity == 1 || y.arity == 1) := Bool.or_comm _ _
  rw [hb0, hb1]
  by_cases h0 : (x.arity == 0 || y.arity == 0) = true
  · simp only [h0, ↓reduceIte, cmpNat_swap' x.arity y.arity, cmpThen_swap']
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, cmpNat_swap' x.a0 y.a0]
    by_cases h1 : (x.arity == 1 || y.arity == 1) = true
    · simp only [h1, ↓reduceIte, cmpNat_swap' x.arity y.arity, cmpThen_swap']
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, cmpNat_swap' x.a1 y.a1,
        cmpNat_swap' x.arity y.arity, cmpThen_swap']

private theorem cmpVKey_eq_arity1 {x y : VKey}
    (hx : x.arity = 1) (hx1 : x.a1 = 0) (hy : y.arity = 1) (hy1 : y.a1 = 0)
    (h : cmpVKey x y = .eq) : x = y := by
  unfold cmpVKey at h
  simp only [hx, hy, show (1 == 0) = false by decide, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, show (1 == 1) = true by decide, Bool.or_true] at h
  cases ht : cmpNat x.tag y.tag <;> simp [ht, cmpThen] at h
  have hT := cmpNat_eq_of_eq ht
  cases ha : cmpNat x.a0 y.a0 <;> simp [ha] at h
  have hA := cmpNat_eq_of_eq ha
  cases x; cases y; dsimp only at hx hx1 hy hy1 hT hA
  subst hx; subst hx1; subst hy; subst hy1; subst hT; subst hA; rfl

theorem onlineDeepVKeyOf_arity1 (D : RadialStrictVoronoiCover 30 radius)
    (p : AutoParams) (d : Nat) (v : Fin D.m) :
    (onlineDeepVKeyOf D p d v).arity = 1 ∧ (onlineDeepVKeyOf D p d v).a1 = 0 := by
  unfold onlineDeepVKeyOf; dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · unfold capTau; split_ifs <;> exact ⟨rfl, rfl⟩

/-- For `a = 1` arity-1 `VKey`s (including every `onlineDeepVKeyOf`), swapping `t1 ↔ t2` in
`mkDDDFace 1 t0 t1 t2` leaves the canonical `FKey` unchanged whenever `t0 = t1 ∨ t1 = t2`. -/
theorem mkDDDFace_a1_swap_eq_of_dup {t0 t1 t2 : VKey}
    (h0a : t0.arity = 1) (h01 : t0.a1 = 0)
    (h2a : t2.arity = 1) (h21 : t2.a1 = 0)
    (h : t0 = t1 ∨ t1 = t2) :
    mkDDDFace 1 t0 t1 t2 = mkDDDFace 1 t0 t2 t1 := by
  have cmpEKey_dd_refl (a b : VKey) :
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptEKey (some (mkE2 tDD (.vtx a) (.vtx b)))
        (some (mkE2 tDD (.vtx a) (.vtx b))) = .eq := by
    change cmpEKey (mkE2 tDD (.vtx a) (.vtx b)) (mkE2 tDD (.vtx a) (.vtx b)) = .eq
    unfold cmpEKey mkE2; dsimp only
    simp [cmpNat_refl', cmpThen_eq_left, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptAtom,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpEAtom, cmpVKey_refl']
  have hcmpNegOneOne : cmpInt (-1) 1 = .lt := by decide
  have hcmpOneNegOne : cmpInt 1 (-1) = .gt := by decide
  rcases h with rfl | rfl
  · unfold mkDDDFace; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, cmpVKey_refl',
      show (Ordering.eq == Ordering.gt) = false by decide, Bool.false_eq_true]
    by_cases he : t0 = t2
    · subst he; simp [cmpVKey_refl']
    · have hne : (t0 == t2) = false := beq_false_of_ne he
      have hne' : (t2 == t0) = false := beq_false_of_ne (Ne.symm he)
      rw [hne, hne', cmpVKey_swap' t0 t2]
      cases hc : cmpVKey t0 t2
      · simp only [Ordering.swap,
          show (Ordering.lt == Ordering.gt) = false by decide,
          show (Ordering.gt == Ordering.gt) = true by decide,
          show (Ordering.lt == Ordering.lt) = true by decide,
          show (Ordering.gt == Ordering.lt) = false by decide,
          ↓reduceIte, Bool.false_eq_true]
        unfold canonFKey
        have hlt : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), -1⟩
            ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), 1⟩ = .lt := by
          unfold cmpFCorner; dsimp only
          rw [cmpVKey_refl', cmpThen_eq_left, cmpEKey_dd_refl, cmpThen_eq_left, hcmpNegOneOne]
        have hgt1 : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), 1⟩
            ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), -1⟩ = .gt := by
          unfold cmpFCorner; dsimp only
          rw [cmpVKey_refl', cmpThen_eq_left, cmpEKey_dd_refl, cmpThen_eq_left, hcmpOneNegOne]
        have h02 : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), 1⟩
            ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩ = .lt := by
          unfold cmpFCorner; rw [hc]; rfl
        have h20 : cmpFCorner ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩
            ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), 1⟩ = .gt := by
          unfold cmpFCorner; rw [cmpVKey_swap' t0 t2, hc]; rfl
        have h20' : cmpFCorner ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩
            ⟨t0, some (mkE2 tDD (.vtx t0) (.vtx t2)), -1⟩ = .gt := by
          unfold cmpFCorner; rw [cmpVKey_swap' t0 t2, hc]; rfl
        simp [hlt, hgt1, h02, h20, h20']
      · exact (he (cmpVKey_eq_arity1 h0a h01 h2a h21 hc)).elim
      · simp only [Ordering.swap,
          show (Ordering.gt == Ordering.gt) = true by decide,
          show (Ordering.lt == Ordering.gt) = false by decide,
          show (Ordering.gt == Ordering.lt) = false by decide,
          show (Ordering.lt == Ordering.lt) = true by decide,
          ↓reduceIte, Bool.false_eq_true]
        unfold canonFKey
        have hlt : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), -1⟩
            ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), 1⟩ = .lt := by
          unfold cmpFCorner; dsimp only
          rw [cmpVKey_refl', cmpThen_eq_left, cmpEKey_dd_refl, cmpThen_eq_left, hcmpNegOneOne]
        have hgt1 : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), 1⟩
            ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), -1⟩ = .gt := by
          unfold cmpFCorner; dsimp only
          rw [cmpVKey_refl', cmpThen_eq_left, cmpEKey_dd_refl, cmpThen_eq_left, hcmpOneNegOne]
        have h20 : cmpFCorner ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩
            ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), 1⟩ = .lt := by
          unfold cmpFCorner; rw [cmpVKey_swap' t0 t2, hc]; rfl
        have h20' : cmpFCorner ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩
            ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), -1⟩ = .lt := by
          unfold cmpFCorner; rw [cmpVKey_swap' t0 t2, hc]; rfl
        have h02' : cmpFCorner ⟨t0, some (mkE2 tDD (.vtx t2) (.vtx t0)), -1⟩
            ⟨t2, some (mkE2 tDD (.vtx t0) (.vtx t0)), 0⟩ = .gt := by
          unfold cmpFCorner; rw [hc]; rfl
        simp [hlt, hgt1, h02', h20, h20']
  · rfl

/-- `dddFaces D = ∅` unconditionally whenever `deepCount D ≤ 2`. -/
theorem dddFaces_empty_of_deepCount_le_two (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D ≤ 2) : dddFaces D = ∅ := by
  by_contra hne
  obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h3 : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
  have hle : (f.val ∩ DeepSites D).card ≤ (DeepSites D).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [DeepSites_card] at hle
  omega

/-- Unconditional `dddFaces D = ∅` whenever `cert.fHi = 0 ∨ cert.d ≤ 2`. -/
theorem dddFaces_empty_of_fHi_zero_or_d_le_two
    (D : RadialStrictVoronoiCover 30 radius) {cert : K4SliceCert}
    (hMatch : MatchesK4Family D cert) (h : cert.fHi = 0 ∨ cert.d ≤ 2) :
    dddFaces D = ∅ := by
  rcases h with hf0 | hd2
  · have hle := hMatch.f_le
    rw [hf0] at hle
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · exact dddFaces_empty_of_deepCount_le_two D (hMatch.d_eq ▸ hd2)

private theorem ek_a1_dd_of_deep {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv) (CD : K4CorridorDecomp D cert E)
    {x y : Fin D.m} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hne : x ≠ y) :
    witnessEkA1 env CD (x, y) =
      some (ddEdgeKeyA1 (onlineDeepVKeyOf D env.p env.c.d y)
        (onlineDeepVKeyOf D env.p env.c.d x)) := by
  unfold witnessEkA1
  simp only [hx, hy, and_self, ↓reduceIte, hne]

private theorem cornerEdgeMatches_ddA1_local {n : Nat}
    (ek : Fin n × Fin n → Option (EKey × Int)) {x y : Fin n} {ty tx : VKey}
    (h : ek (x, y) = some (ddEdgeKeyA1 ty tx)) (v : VKey) :
    cornerEdgeMatches ek (x, y)
      ⟨v, some (mkE2 tDD (.vtx (if cmpVKey ty tx == .gt then tx else ty))
        (.vtx (if cmpVKey ty tx == .gt then ty else tx))),
       if ty == tx then 0 else if cmpVKey ty tx == .lt then 1 else -1⟩ := by
  unfold cornerEdgeMatches; dsimp only
  unfold ddEdgeKeyA1 at h
  by_cases h0 : (ty == tx) = true
  · simp only [h0, ↓reduceIte] at h ⊢; exact Or.inr ⟨_, h⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hlt : (cmpVKey ty tx == .lt) = true
    · simp only [hlt, ↓reduceIte] at h ⊢; exact h
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h

/-- **CCW Reflection Match**: on ANY CCW `ddd` face `f` with `f.val = {v0, v1, v2}` and
`(v0, v1) ∈ directedEdges (positiveTriangle f)`, `FlowDuality.OneCapFrontend.witnessVkA1Full`,
`witnessEkA1`, and `ddEdgeKeyA1` match the reflected key `mkDDDFace 1 t0 t2 t1`
**unconditionally** (no `DddSignCompatA1` hypothesis!). -/
theorem ddd_face_keys_match_ccw_reflected_a1
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    {f : D.Face} (hf : f ∈ dddFaces D)
    {v0 v1 v2 : Fin D.m} (hfv : f.val = {v0, v1, v2})
    (hccw : (v0, v1) ∈ directedEdges (positiveTriangle f)) :
    let t0 := onlineDeepVKeyOf D env.p env.c.d v0
    let t1 := onlineDeepVKeyOf D env.p env.c.d v1
    let t2 := onlineDeepVKeyOf D env.p env.c.d v2
    let fk := mkDDDFace 1 t0 t2 t1
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (w0 w1 w2 : Fin D.m),
      w0 ≠ w1 ∧ w1 ≠ w2 ∧ w0 ≠ w2 ∧ w0 ∈ f.val ∧ w1 ∈ f.val ∧ w2 ∈ f.val ∧
      vk w0 = fk.c0.v ∧ vk w1 = fk.c1.v ∧ vk w2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (w1, w2) ∈ directedEdges (positiveTriangle f) then (w1, w2) else (w2, w1)) fk.c0 ∧
      cornerEdgeMatches ek (if (w2, w0) ∈ directedEdges (positiveTriangle f) then (w2, w0) else (w0, w2)) fk.c1 ∧
      cornerEdgeMatches ek (if (w0, w1) ∈ directedEdges (positiveTriangle f) then (w0, w1) else (w1, w0)) fk.c2 := by
  have hCard3 : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 := by
    have h3 := D.face_card f; rw [hfv] at h3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h, show ({v1, v1, v2} : Finset _) = {v1, v2} by ext w; simp] at h3
      have := Finset.card_le_two (a := v1) (b := v2); omega
    · rw [h, show ({v0, v2, v2} : Finset _) = {v0, v2} by ext w; simp] at h3
      have := Finset.card_le_two (a := v0) (b := v2); omega
    · rw [h, show ({v2, v1, v2} : Finset _) = {v2, v1} by ext w; simp [or_comm]] at h3
      have := Finset.card_le_two (a := v2) (b := v1); omega
  have hSubD : f.val ⊆ DeepSites D := by
    have h3 : f.val.card = 3 := D.face_card f
    have hc : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
    have hEq := Finset.eq_of_subset_of_card_le (s := f.val ∩ DeepSites D) (t := f.val)
      Finset.inter_subset_left (by rw [h3, hc])
    rw [← hEq]; exact Finset.inter_subset_right
  have hm0 : v0 ∈ f.val := by rw [hfv]; simp
  have hm1 : v1 ∈ f.val := by rw [hfv]; simp
  have hm2 : v2 ∈ f.val := by rw [hfv]; simp
  have hD0 : v0 ∈ DeepSites D := hSubD hm0
  have hD1 : v1 ∈ DeepSites D := hSubD hm1
  have hD2 : v2 ∈ DeepSites D := hSubD hm2
  have hDir : directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)} :=
    DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hCard3.2.2.symm hCard3.2.1.symm hfv hccw
  have hVk0 : witnessVkA1Full D E CD v0 = onlineDeepVKeyOf D env.p env.c.d v0 := by
    unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD0
  have hVk1 : witnessVkA1Full D E CD v1 = onlineDeepVKeyOf D env.p env.c.d v1 := by
    unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD1
  have hVk2 : witnessVkA1Full D E CD v2 = onlineDeepVKeyOf D env.p env.c.d v2 := by
    unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD2
  dsimp only; unfold mkDDDFace; simp only [beq_self_eq_true, ↓reduceIte]
  exact face_keys_match_of_canonFKey_any (witnessVkA1Full D E CD) (witnessEkA1 env CD)
    f v0 v2 v1 hCard3.2.2 hCard3.2.1.symm hCard3.1 hm0 hm2 hm1 (Or.inr hDir) tDDD _ _ _
    hVk0 hVk2 hVk1
    (by rw [show (if (v2, v1) ∈ directedEdges (positiveTriangle f) then (v2, v1) else (v1, v2)) = (v1, v2) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hCard3.2.2 h1.symm
            · exact hCard3.2.1 h1.symm
            · exact hCard3.1 h2.symm]
        exact cornerEdgeMatches_ddA1_local (witnessEkA1 env CD)
          (ek_a1_dd_of_deep env CD hD1 hD2 hCard3.2.1) _)
    (by rw [show (if (v1, v0) ∈ directedEdges (positiveTriangle f) then (v1, v0) else (v0, v1)) = (v0, v1) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hCard3.1 h1.symm
            · exact hCard3.2.2 h2
            · exact hCard3.2.1 h1]
        exact cornerEdgeMatches_ddA1_local (witnessEkA1 env CD)
          (ek_a1_dd_of_deep env CD hD0 hD1 hCard3.1) _)
    (by rw [show (if (v0, v2) ∈ directedEdges (positiveTriangle f) then (v0, v2) else (v2, v0)) = (v2, v0) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hCard3.2.1 h2.symm
            · exact hCard3.1 h1
            · exact hCard3.2.2 h1]
        exact cornerEdgeMatches_ddA1_local (witnessEkA1 env CD)
          (ek_a1_dd_of_deep env CD hD2 hD0 hCard3.2.2.symm) _)

private theorem canonFKey_corners_mem {tag : Nat} {a b c : FCorner} :
    let fk := canonFKey tag a b c
    (fk.c0 = a ∨ fk.c0 = b ∨ fk.c0 = c) ∧
    (fk.c1 = a ∨ fk.c1 = b ∨ fk.c1 = c) ∧
    (fk.c2 = a ∨ fk.c2 = b ∨ fk.c2 = c) := by
  unfold canonFKey; dsimp only; split_ifs <;> simp

private theorem canonFKey_has_first {tag : Nat} {a b c : FCorner} :
    (canonFKey tag a b c).c0 = a ∨
    (canonFKey tag a b c).c1 = a ∨
    (canonFKey tag a b c).c2 = a := by
  unfold canonFKey; dsimp only; split_ifs <;> simp

private theorem canonFKey_has_third {tag : Nat} {a b c : FCorner} :
    (canonFKey tag a b c).c0 = c ∨
    (canonFKey tag a b c).c1 = c ∨
    (canonFKey tag a b c).c2 = c := by
  unfold canonFKey; dsimp only; split_ifs <;> simp

private theorem ekOf_of_ddd_corner {eval : K2EvaluatorSpec}
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    {CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E}
    {hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList}
    (L : K4OnlineKeyLabeling D hwf E CD hDeepTau)
    {f : D.Face} (hf : f ∈ dddFaces D)
    {v0 v1 v2 : Fin D.m} (hfv : f.val = {v0, v1, v2})
    (hccw : (v0, v1) ∈ directedEdges (positiveTriangle f))
    (hKNe01 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v1)
    (hKNe02 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hKNe12 : onlineDeepVKeyOf D env.p env.c.d v1 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hSlot : env.faceKeys.getD (onlineDddSlotOf D env f) default =
      mkDDDFace 1 (onlineDeepVKeyOf D env.p env.c.d v0)
        (onlineDeepVKeyOf D env.p env.c.d v1) (onlineDeepVKeyOf D env.p env.c.d v2)) :
    let t1 := onlineDeepVKeyOf D env.p env.c.d v1
    let t2 := onlineDeepVKeyOf D env.p env.c.d v2
    L.ekOf (v1, v2) = some (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
      if cmpVKey t1 t2 == .lt then 1 else -1) := by
  intro t1 t2
  have hSubD : f.val ⊆ DeepSites D := by
    have h3 : f.val.card = 3 := D.face_card f
    have hc : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
    have hEq := Finset.eq_of_subset_of_card_le (s := f.val ∩ DeepSites D) (t := f.val)
      Finset.inter_subset_left (by rw [h3, hc])
    rw [← hEq]; exact Finset.inter_subset_right
  have hCard3 : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 :=
    ⟨fun h => hKNe01 (congrArg _ h), fun h => hKNe12 (congrArg _ h), fun h => hKNe02 (congrArg _ h)⟩
  have hDir := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hCard3.2.2.symm hCard3.2.1.symm hfv hccw
  have hFace := L.face_keys_match f (CD.ddd_surv hf)
  dsimp only at hFace
  let P0 := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
  rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.schemaFaceIdxOf_ddd_eq_onlineDddSlotOf CD P0 rfl hf, hSlot] at hFace
  obtain ⟨w0, w1, w2, hw01, hw12, hw02, hmw0, hmw1, hmw2, hvk0, hvk1, hvk2, he0, he1, he2⟩ := hFace
  unfold mkDDDFace at hvk0 hvk1 hvk2 he0 he1 he2
  simp only [beq_self_eq_true, ↓reduceIte] at hvk0 hvk1 hvk2 he0 he1 he2
  set t0 := onlineDeepVKeyOf D env.p env.c.d v0
  set cA : FCorner := ⟨t0, some (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))),
    if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1⟩
  set cB : FCorner := ⟨t1, some (mkE2 tDD
      (.vtx (if cmpVKey t2 t0 == .gt then t0 else t2))
      (.vtx (if cmpVKey t2 t0 == .gt then t2 else t0))),
    if t2 == t0 then 0 else if cmpVKey t2 t0 == .lt then 1 else -1⟩
  set cC : FCorner := ⟨t2, some (mkE2 tDD
      (.vtx (if cmpVKey t0 t1 == .gt then t1 else t0))
      (.vtx (if cmpVKey t0 t1 == .gt then t0 else t1))),
    if t0 == t1 then 0 else if cmpVKey t0 t1 == .lt then 1 else -1⟩
  have hIn (w : Fin D.m) (hw : w ∈ f.val) : w = v0 ∨ w = v1 ∨ w = v2 := by
    rw [hfv] at hw; simpa using hw
  have hPin0 (w : Fin D.m) (hw : w ∈ f.val) (hvk : L.vkOf w = t0) : w = v0 := by
    rw [L.vkOf_deep w (hSubD hw)] at hvk
    rcases hIn w hw with rfl | rfl | rfl
    · rfl
    · exact (hKNe01 hvk.symm).elim
    · exact (hKNe02 hvk.symm).elim
  have hOth0 (a b c : Fin D.m) (hb : b ∈ f.val) (hc : c ∈ f.val)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : a = v0) :
      (b, c) = (v1, v2) ∨ (b, c) = (v2, v1) := by
    subst ha
    rcases hIn b hb with rfl | rfl | rfl <;> rcases hIn c hc with rfl | rfl | rfl <;> simp_all
  have hE_of (e : Fin D.m × Fin D.m) (hSym : e = (v1, v2) ∨ e = (v2, v1))
      (hEd : cornerEdgeMatches L.ekOf (if e ∈ directedEdges (positiveTriangle f) then e else e.swap) cA) :
      L.ekOf (v1, v2) = some (mkE2 tDD
        (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
        if cmpVKey t1 t2 == .lt then 1 else -1) := by
    have hIs12 : (if e ∈ directedEdges (positiveTriangle f) then e else e.swap) = (v1, v2) := by
      rcases hSym with rfl | rfl
      · exact ite_eq_left (by rw [hDir]; simp)
      · exact ite_eq_right fun h => by
          rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hCard3.2.2 h1.symm
          · exact hCard3.2.1 h1.symm
          · exact hCard3.1 h2.symm
    have hne12B : (t1 == t2) = false := beq_false_of_ne hKNe12
    rw [hIs12] at hEd; unfold cornerEdgeMatches at hEd; dsimp only [cA] at hEd
    by_cases hlt : (cmpVKey t1 t2 == .lt) = true
    · simp only [hne12B, Bool.false_eq_true, ↓reduceIte, hlt] at hEd ⊢; exact hEd
    · simp only [hne12B, Bool.false_eq_true, ↓reduceIte, hlt] at hEd ⊢; exact hEd
  have hMatch0 :
      (canonFKey tDDD cA cB cC).c0 = cA ∨
      (canonFKey tDDD cA cB cC).c1 = cA ∨
      (canonFKey tDDD cA cB cC).c2 = cA := canonFKey_has_first
  rcases hMatch0 with h0 | h1 | h2
  · have hvk : L.vkOf w0 = t0 := by rw [hvk0, h0]
    have he : cornerEdgeMatches L.ekOf
        (if (w1, w2) ∈ directedEdges (positiveTriangle f) then (w1, w2) else (w2, w1)) cA :=
      h0 ▸ he0
    exact hE_of (w1, w2) (hOth0 w0 w1 w2 hmw1 hmw2 hw01 hw12 hw02 (hPin0 w0 hmw0 hvk)) he
  · have hvk : L.vkOf w1 = t0 := by rw [hvk1, h1]
    have he : cornerEdgeMatches L.ekOf
        (if (w2, w0) ∈ directedEdges (positiveTriangle f) then (w2, w0) else (w0, w2)) cA :=
      h1 ▸ he1
    exact hE_of (w2, w0) (hOth0 w1 w2 w0 hmw2 hmw0 hw12 hw02.symm hw01.symm (hPin0 w1 hmw1 hvk)) he
  · have hvk : L.vkOf w2 = t0 := by rw [hvk2, h2]
    have he : cornerEdgeMatches L.ekOf
        (if (w0, w1) ∈ directedEdges (positiveTriangle f) then (w0, w1) else (w1, w0)) cA :=
      h2 ▸ he2
    exact hE_of (w0, w1) (hOth0 w2 w0 w1 hmw0 hmw1 hw02.symm hw01 hw12.symm (hPin0 w2 hmw2 hvk)) he

/-- **Exact UPSTREAM IMPOSSIBILITY #1 (`mkDDDFace 1` vs `mkSDDFace 1`)**:
NO `K4OnlineKeyLabeling` (for ANY `vkOf`, ANY `ekOf`!) can exist on ANY cover `D`
containing a CCW `ddd` face `f = (v0, v1, v2)` (`t0, t1, t2` pairwise distinct) sharing
edge `{v1, v2}` with a `dds` face `g` labeled by `mkSDDFace 1` (`sgn = +1` on `(v2, v1)`
contradicts `sgn = +1` on `(v1, v2)` via `L.ekOf_antisymm`). -/
theorem k4OnlineKeyLabeling_a1_impossible_of_ccw_ddd_adj_dds {eval : K2EvaluatorSpec}
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    {CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E}
    {hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList}
    (L : K4OnlineKeyLabeling D hwf E CD hDeepTau)
    (hpa1 : env.p.a = 1)
    {f g : D.Face} (hf : f ∈ dddFaces D) (hgSurv : g ∈ E.survivingFaces)
    {v0 v1 v2 s : Fin D.m} (hfv : f.val = {v0, v1, v2})
    (hccw : (v0, v1) ∈ directedEdges (positiveTriangle f))
    (hKNe01 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v1)
    (hKNe02 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hKNe12 : onlineDeepVKeyOf D env.p env.c.d v1 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hSlotF : env.faceKeys.getD (onlineDddSlotOf D env f) default =
      mkDDDFace 1 (onlineDeepVKeyOf D env.p env.c.d v0)
        (onlineDeepVKeyOf D env.p env.c.d v1) (onlineDeepVKeyOf D env.p env.c.d v2))
    (hsShell : s ∈ ShellSites D) (sig : DPState) (tgL tgR : Nat)
    (hgv : g.val = {s, v2, v1})
    (hgccw : (s, v2) ∈ directedEdges (positiveTriangle g))
    (hSlotG : env.faceKeys.getD
        (schemaFaceIdxOf CD (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau)
          (onlineAutomatonSchema env entries) g) default =
      mkSDDFace env.p sig (onlineDeepVKeyOf D env.p env.c.d v1)
        (onlineDeepVKeyOf D env.p env.c.d v2) tgL tgR)
    (hSvNeD : ∀ v ∈ DeepSites D, sig.sv ≠ onlineDeepVKeyOf D env.p env.c.d v) :
    False := by
  have hEkF := ekOf_of_ddd_corner hwf L hf hfv hccw hKNe01 hKNe02 hKNe12 hSlotF
  have hSubD : f.val ⊆ DeepSites D := by
    have h3 : f.val.card = 3 := D.face_card f
    have hc : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
    have hEq := Finset.eq_of_subset_of_card_le (s := f.val ∩ DeepSites D) (t := f.val)
      Finset.inter_subset_left (by rw [h3, hc])
    rw [← hEq]; exact Finset.inter_subset_right
  have hD1 : v1 ∈ DeepSites D := hSubD (by rw [hfv]; simp)
  have hD2 : v2 ∈ DeepSites D := hSubD (by rw [hfv]; simp)
  have hsNe1 : s ≠ v1 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hsShell (h ▸ hD1)
  have hsNe2 : s ≠ v2 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hsShell (h ▸ hD2)
  have hNe12 : v1 ≠ v2 := fun h => hKNe12 (congrArg _ h)
  have hDirG := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hsNe1.symm hNe12 hgv hgccw
  have hFaceG := L.face_keys_match g hgSurv
  dsimp only at hFaceG
  rw [hSlotG] at hFaceG
  obtain ⟨w0, w1, w2, hw01, hw12, hw02, hmw0, hmw1, hmw2, hvk0, hvk1, hvk2, he0, he1, he2⟩ := hFaceG
  unfold mkSDDFace at hvk0 hvk1 hvk2 he0 he1 he2
  have hpa1T : (env.p.a == 1) = true := beq_iff_eq.mpr hpa1
  simp only [hpa1T, ↓reduceIte] at hvk0 hvk1 hvk2 he0 he1 he2
  set t1 := onlineDeepVKeyOf D env.p env.c.d v1
  set t2 := onlineDeepVKeyOf D env.p env.c.d v2
  set c0G : FCorner := ⟨sig.sv, some (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))),
    if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1⟩
  set c1G : FCorner := ⟨t1, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sdKeyLp sig t2), 1⟩
  set c2G : FCorner := ⟨t2, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sdKeyLp sig t1), -1⟩
  have hG_in (w : Fin D.m) (hw : w ∈ g.val) : w = s ∨ w = v2 ∨ w = v1 := by
    rw [hgv] at hw; simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
  have hPinS (w : Fin D.m) (hw : w ∈ g.val) (hvk : L.vkOf w = sig.sv) : w = s := by
    rcases hG_in w hw with h | h | h
    · exact h
    · rw [h] at hvk; exact (hSvNeD v2 hD2 (hvk.symm.trans (L.vkOf_deep v2 hD2))).elim
    · rw [h] at hvk; exact (hSvNeD v1 hD1 (hvk.symm.trans (L.vkOf_deep v1 hD1))).elim
  have hOtherS (a b c : Fin D.m) (hb : b ∈ g.val) (hc : c ∈ g.val)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : a = s) :
      (b, c) = (v2, v1) ∨ (b, c) = (v1, v2) := by
    rcases hG_in b hb with hbm | hbm | hbm <;> rcases hG_in c hc with hcm | hcm | hcm
    · exact (hab (ha.trans hbm.symm)).elim
    · exact (hab (ha.trans hbm.symm)).elim
    · exact (hab (ha.trans hbm.symm)).elim
    · exact (hac (ha.trans hcm.symm)).elim
    · exact (hbc (hbm.trans hcm.symm)).elim
    · exact Or.inl (Prod.ext hbm hcm)
    · exact (hac (ha.trans hcm.symm)).elim
    · exact Or.inr (Prod.ext hbm hcm)
    · exact (hbc (hbm.trans hcm.symm)).elim
  have hE_of (e : Fin D.m × Fin D.m) (hsym : e = (v2, v1) ∨ e = (v1, v2))
      (he : cornerEdgeMatches L.ekOf (if e ∈ directedEdges (positiveTriangle g) then e else e.swap) c0G) :
      L.ekOf (v2, v1) = some (mkE2 tDD
        (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
        if cmpVKey t1 t2 == .lt then 1 else -1) := by
    have hIs21 : (if e ∈ directedEdges (positiveTriangle g) then e else e.swap) = (v2, v1) := by
      rcases hsym with rfl | rfl
      · exact ite_eq_left (by rw [hDirG]; simp)
      · exact ite_eq_right fun h => by
          rw [hDirG] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hsNe1 h1.symm
          · exact hNe12 h1
          · exact hsNe2 h2.symm
    rw [hIs21] at he; unfold cornerEdgeMatches at he; dsimp only [c0G] at he
    by_cases hlt : (cmpVKey t1 t2 == .lt) = true
    · simp only [beq_false_of_ne hKNe12, Bool.false_eq_true, ↓reduceIte, hlt] at he ⊢; exact he
    · simp only [beq_false_of_ne hKNe12, Bool.false_eq_true, ↓reduceIte, hlt] at he ⊢; exact he
  have hMatch0G :
      (canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSDD c0G c1G c2G).c0 = c0G ∨
      (canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSDD c0G c1G c2G).c1 = c0G ∨
      (canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSDD c0G c1G c2G).c2 = c0G := canonFKey_has_first
  have hEkG : L.ekOf (v2, v1) = some (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
      if cmpVKey t1 t2 == .lt then 1 else -1) := by
    rcases hMatch0G with h0 | h1 | h2
    · have hvk : L.vkOf w0 = sig.sv := by rw [hvk0, h0]
      have he : cornerEdgeMatches L.ekOf
          (if (w1, w2) ∈ directedEdges (positiveTriangle g) then (w1, w2) else (w2, w1)) c0G := by
        rw [← h0]; exact he0
      exact hE_of (w1, w2) (hOtherS w0 w1 w2 hmw1 hmw2 hw01 hw12 hw02 (hPinS w0 hmw0 hvk)) he
    · have hvk : L.vkOf w1 = sig.sv := by rw [hvk1, h1]
      have he : cornerEdgeMatches L.ekOf
          (if (w2, w0) ∈ directedEdges (positiveTriangle g) then (w2, w0) else (w0, w2)) c0G := by
        rw [← h1]; exact he1
      exact hE_of (w2, w0) (hOtherS w1 w2 w0 hmw2 hmw0 hw12 hw02.symm hw01.symm (hPinS w1 hmw1 hvk)) he
    · have hvk : L.vkOf w2 = sig.sv := by rw [hvk2, h2]
      have he : cornerEdgeMatches L.ekOf
          (if (w0, w1) ∈ directedEdges (positiveTriangle g) then (w0, w1) else (w1, w0)) c0G := by
        rw [← h2]; exact he2
      exact hE_of (w0, w1) (hOtherS w2 w0 w1 hmw0 hmw1 hw02.symm hw01 hw12.symm (hPinS w2 hmw2 hvk)) he
  have hAnti := L.ekOf_antisymm (v1, v2)
  change L.ekOf (v2, v1) = _ at hAnti
  rw [hEkF, hEkG] at hAnti
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hAnti
  have hs := hAnti.2; by_cases hlt : (cmpVKey t1 t2 == .lt) = true <;> simp [hlt] at hs

/-- **Exact UPSTREAM IMPOSSIBILITY #2 (`mkDDDFace 1` on two adjacent `ddd` faces)**:
even with NO `dds` face, NO `K4OnlineKeyLabeling` exists on ANY cover `D` containing two
adjacent `ddd` faces `f1 = (v0, v1, v2)` (`(v0, v1) ∈ directedEdges f1`) and
`f2 = (v1, v2, v3)` (`(v1, v3) ∈ directedEdges f2`) whose vertex keys are pairwise distinct,
because `mkDDDFace 1` assigns `sgn = +1` on opposite directed edges `(v1, v2)` and `(v2, v1)`. -/
theorem k4OnlineKeyLabeling_a1_impossible_of_adj_ddd_chain {eval : K2EvaluatorSpec}
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    {E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0}
    {CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E}
    {hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList}
    (L : K4OnlineKeyLabeling D hwf E CD hDeepTau)
    {f1 f2 : D.Face} (hf1 : f1 ∈ dddFaces D) (hf2 : f2 ∈ dddFaces D)
    {v0 v1 v2 v3 : Fin D.m}
    (hf1v : f1.val = {v0, v1, v2}) (hf2v : f2.val = {v1, v2, v3})
    (hccw1 : (v0, v1) ∈ directedEdges (positiveTriangle f1))
    (hccw2 : (v1, v3) ∈ directedEdges (positiveTriangle f2))
    (hKNe01 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v1)
    (hKNe02 : onlineDeepVKeyOf D env.p env.c.d v0 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hKNe12 : onlineDeepVKeyOf D env.p env.c.d v1 ≠ onlineDeepVKeyOf D env.p env.c.d v2)
    (hKNe13 : onlineDeepVKeyOf D env.p env.c.d v1 ≠ onlineDeepVKeyOf D env.p env.c.d v3)
    (hKNe23 : onlineDeepVKeyOf D env.p env.c.d v2 ≠ onlineDeepVKeyOf D env.p env.c.d v3)
    (hSlot1 : env.faceKeys.getD (onlineDddSlotOf D env f1) default =
      mkDDDFace 1 (onlineDeepVKeyOf D env.p env.c.d v0)
        (onlineDeepVKeyOf D env.p env.c.d v1) (onlineDeepVKeyOf D env.p env.c.d v2))
    (hSlot2 : env.faceKeys.getD (onlineDddSlotOf D env f2) default =
      mkDDDFace 1 (onlineDeepVKeyOf D env.p env.c.d v1)
        (onlineDeepVKeyOf D env.p env.c.d v2) (onlineDeepVKeyOf D env.p env.c.d v3)) :
    False := by
  have h1 := ekOf_of_ddd_corner hwf L hf1 hf1v hccw1 hKNe01 hKNe02 hKNe12 hSlot1
  have hSub2 : f2.val ⊆ DeepSites D := by
    have h3 : f2.val.card = 3 := D.face_card f2
    have hc : (f2.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf2).2
    have hEq := Finset.eq_of_subset_of_card_le (s := f2.val ∩ DeepSites D) (t := f2.val)
      Finset.inter_subset_left (by rw [h3, hc])
    rw [← hEq]; exact Finset.inter_subset_right
  have hne12 : v1 ≠ v2 := fun h => hKNe12 (congrArg _ h)
  have hne13 : v1 ≠ v3 := fun h => hKNe13 (congrArg _ h)
  have hne23 : v2 ≠ v3 := fun h => hKNe23 (congrArg _ h)
  have hdir2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hne12.symm hne23 (by rw [hf2v]; ext w; simp [or_comm]) hccw2
  have hFace2 := L.face_keys_match f2 (CD.ddd_surv hf2)
  dsimp only at hFace2
  let P0 := DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hDeepTau
  rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.schemaFaceIdxOf_ddd_eq_onlineDddSlotOf CD P0 rfl hf2, hSlot2] at hFace2
  obtain ⟨w0, w1, w2, hw01, hw12, hw02, hmw0, hmw1, hmw2, hvk0, hvk1, hvk2, he0, he1, he2⟩ := hFace2
  unfold mkDDDFace at hvk0 hvk1 hvk2 he0 he1 he2
  simp only [beq_self_eq_true, ↓reduceIte] at hvk0 hvk1 hvk2 he0 he1 he2
  set t1 := onlineDeepVKeyOf D env.p env.c.d v1
  set t2 := onlineDeepVKeyOf D env.p env.c.d v2
  set t3 := onlineDeepVKeyOf D env.p env.c.d v3
  set cA2 : FCorner := ⟨t1, some (mkE2 tDD (.vtx (if cmpVKey t2 t3 == .gt then t3 else t2))
      (.vtx (if cmpVKey t2 t3 == .gt then t2 else t3))),
    if t2 == t3 then 0 else if cmpVKey t2 t3 == .lt then 1 else -1⟩
  set cB2 : FCorner := ⟨t2, some (mkE2 tDD (.vtx (if cmpVKey t3 t1 == .gt then t1 else t3))
      (.vtx (if cmpVKey t3 t1 == .gt then t3 else t1))),
    if t3 == t1 then 0 else if cmpVKey t3 t1 == .lt then 1 else -1⟩
  set cC2 : FCorner := ⟨t3, some (mkE2 tDD (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))),
    if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1⟩
  have hIn2 (w : Fin D.m) (hw : w ∈ f2.val) : w = v1 ∨ w = v2 ∨ w = v3 := by
    rw [hf2v] at hw; simpa using hw
  have hPin3 (w : Fin D.m) (hw : w ∈ f2.val) (hvk : L.vkOf w = t3) : w = v3 := by
    rw [L.vkOf_deep w (hSub2 hw)] at hvk
    rcases hIn2 w hw with rfl | rfl | rfl
    · exact (hKNe13 hvk).elim
    · exact (hKNe23 hvk).elim
    · rfl
  have hOth3 (a b c : Fin D.m) (hb : b ∈ f2.val) (hc : c ∈ f2.val)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : a = v3) :
      (b, c) = (v1, v2) ∨ (b, c) = (v2, v1) := by
    rcases hIn2 b hb with hbm | hbm | hbm <;> rcases hIn2 c hc with hcm | hcm | hcm
    · exact (hbc (hbm.trans hcm.symm)).elim
    · exact Or.inl (Prod.ext hbm hcm)
    · exact (hac (ha.trans hcm.symm)).elim
    · exact Or.inr (Prod.ext hbm hcm)
    · exact (hbc (hbm.trans hcm.symm)).elim
    · exact (hac (ha.trans hcm.symm)).elim
    · exact (hab (ha.trans hbm.symm)).elim
    · exact (hab (ha.trans hbm.symm)).elim
    · exact (hab (ha.trans hbm.symm)).elim
  have hE2 (e : Fin D.m × Fin D.m) (hs : e = (v1, v2) ∨ e = (v2, v1))
      (he : cornerEdgeMatches L.ekOf (if e ∈ directedEdges (positiveTriangle f2) then e else e.swap) cC2) :
      L.ekOf (v2, v1) = some (mkE2 tDD (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
        if cmpVKey t1 t2 == .lt then 1 else -1) := by
    have hIs21 : (if e ∈ directedEdges (positiveTriangle f2) then e else e.swap) = (v2, v1) := by
      rcases hs with rfl | rfl
      · exact ite_eq_right fun h => by
          rw [hdir2] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨_, g2⟩ | ⟨g1, _⟩ | ⟨g1, _⟩
          · exact hne23 g2
          · exact hne13 g1
          · exact hne12 g1
      · exact ite_eq_left (by rw [hdir2]; simp)
    have hne12B : (t1 == t2) = false := beq_false_of_ne hKNe12
    rw [hIs21] at he; unfold cornerEdgeMatches at he; dsimp only [cC2] at he
    by_cases hlt : (cmpVKey t1 t2 == .lt) = true
    · simp only [hne12B, Bool.false_eq_true, ↓reduceIte, hlt] at he ⊢; exact he
    · simp only [hne12B, Bool.false_eq_true, ↓reduceIte, hlt] at he ⊢; exact he
  have hMatchC2 :
      (canonFKey tDDD cA2 cB2 cC2).c0 = cC2 ∨
      (canonFKey tDDD cA2 cB2 cC2).c1 = cC2 ∨
      (canonFKey tDDD cA2 cB2 cC2).c2 = cC2 := canonFKey_has_third
  have h2_rev : L.ekOf (v2, v1) = some (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2)),
      if cmpVKey t1 t2 == .lt then 1 else -1) := by
    rcases hMatchC2 with h0 | h1 | h2
    · have hvk : L.vkOf w0 = t3 := by rw [hvk0, h0]
      have he : cornerEdgeMatches L.ekOf
          (if (w1, w2) ∈ directedEdges (positiveTriangle f2) then (w1, w2) else (w2, w1)) cC2 :=
        h0 ▸ he0
      exact hE2 (w1, w2) (hOth3 w0 w1 w2 hmw1 hmw2 hw01 hw12 hw02 (hPin3 w0 hmw0 hvk)) he
    · have hvk : L.vkOf w1 = t3 := by rw [hvk1, h1]
      have he : cornerEdgeMatches L.ekOf
          (if (w2, w0) ∈ directedEdges (positiveTriangle f2) then (w2, w0) else (w0, w2)) cC2 :=
        h1 ▸ he1
      exact hE2 (w2, w0) (hOth3 w1 w2 w0 hmw2 hmw0 hw12 hw02.symm hw01.symm (hPin3 w1 hmw1 hvk)) he
    · have hvk : L.vkOf w2 = t3 := by rw [hvk2, h2]
      have he : cornerEdgeMatches L.ekOf
          (if (w0, w1) ∈ directedEdges (positiveTriangle f2) then (w0, w1) else (w1, w0)) cC2 :=
        h2 ▸ he2
      exact hE2 (w0, w1) (hOth3 w2 w0 w1 hmw0 hmw1 hw02.symm hw01 hw12.symm (hPin3 w2 hmw2 hvk)) he
  have hAnti := L.ekOf_antisymm (v1, v2)
  change L.ekOf (v2, v1) = _ at hAnti
  rw [h1, h2_rev] at hAnti
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hAnti
  have hs := hAnti.2; by_cases hlt : (cmpVKey t1 t2 == .lt) = true <;> simp [hlt] at hs

/-! ## Section 2: `a1_singleMode_ok` (`16/67` `e1 = 1, e2 = 0` `a = 1` slices) -/

/-- Vacuous closure of `a1_singleMode_ok` and `step_singleMode_ok` for all `51/67`
`a = 1, e1 = 0, e2 = 0` slices. -/
theorem a1_singleMode_ok_of_e1_e2_zero {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (env : SliceEnv) (CD : K4CorridorDecomp D cert E)
    (he1 : env.c.e1 = 0) (he2 : env.c.e2 = 0) :
    (env.c.e1 + env.c.e2 = 1 → ∀ j : Fin CD.R,
      let s := CD.core_sig j
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      s.isLp = false →
      (s.g = 0 → pL ≠ (true, true)) ∧
      (0 < s.g →
        let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
        ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
        ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
        ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))) ∧
    (env.c.e1 + env.c.e2 = 1 → ∀ j : Fin CD.R,
      match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false →
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          (tipSig.g = 0 → pL ≠ (true, true)) ∧
          (0 < tipSig.g →
            let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
            ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
            ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
            ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))
      | _ => True) := by
  constructor <;> (intro h; omega)

/-- Exact sufficiency theorem discharging **both** `a1_singleMode_ok` and `step_singleMode_ok`
in `FlowDuality.OneCapFrontend.K4SliceParamBoundsA1` whenever each non-leaf fan window satisfies
`fanB.length + 2 ≤ cert.B0` and separates the unique leaf block from ear/quad cuts. -/
theorem a1_singleMode_and_step_of_leaf_isolated
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv) (CD : K4CorridorDecomp D cert E)
    (he1Eq : env.c.e1 = cert.e1) (he2Eq : env.c.e2 = cert.e2)
    (hCoreGet : ∀ (j : Fin CD.R) (t : ℕ) (ht : t < (CD.coreFanBnds j).length),
      (CD.coreFanBnds j)[t]'ht = (finRotate cert.B0)^[t] (CD.coreStartPos j))
    (hStepGet : ∀ (j : Fin CD.R), match CD.step j with
      | .singlePocket _ _ _ _ _ _ fanB _ =>
          ∀ (t : ℕ) (ht : t < fanB.length),
            fanB[t]'ht = (finRotate cert.B0)^[t] (CD.stepStartPos j)
      | _ => True)
    (hCoreEnd : ∀ j : Fin CD.R,
      CD.stepStartPos j = (finRotate cert.B0)^[(CD.coreFanBnds j).length] (CD.coreStartPos j))
    (hStepEnd : ∀ j : Fin CD.R,
      CD.coreStartPos (finRotate CD.R j) = (finRotate cert.B0)^[(CD.step j).fanBnds.length] (CD.stepStartPos j))
    (hCoreSpan : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.coreFanBnds j).length + 2 ≤ cert.B0)
    (hStepSpan : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ => tipSig.isLp = false → fanB.length + 2 ≤ cert.B0
      | _ => True)
    (hNoLeafCore : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false)
    (hNoLeafStep : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
      | _ => True)
    (hLeafIsoCore : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false →
      let endPos := (finRotate cert.B0)^[(CD.coreFanBnds j).length] (CD.coreStartPos j)
      let prevPos := (finRotate cert.B0).symm (CD.coreStartPos j)
      (isLeafBlock (E.blocks prevPos) = false ∨
        (E.cutBit endPos = false ∧ ∀ i ∈ CD.coreFanBnds j, E.cutBit i = false)) ∧
      (isLeafBlock (E.blocks endPos) = false ∨
        (E.cutBit prevPos = false ∧ ∀ i ∈ CD.coreFanBnds j, E.cutBit i = false)))
    (hLeafIsoStep : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false →
          let endPos := (finRotate cert.B0)^[fanB.length] (CD.stepStartPos j)
          let prevPos := (finRotate cert.B0).symm (CD.stepStartPos j)
          (isLeafBlock (E.blocks prevPos) = false ∨
            (E.cutBit endPos = false ∧ ∀ i ∈ fanB, E.cutBit i = false)) ∧
          (isLeafBlock (E.blocks endPos) = false ∨
            (E.cutBit prevPos = false ∧ ∀ i ∈ fanB, E.cutBit i = false))
      | _ => True) :
    (env.c.e1 + env.c.e2 = 1 → ∀ j : Fin CD.R,
      let s := CD.core_sig j
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      s.isLp = false →
      (s.g = 0 → pL ≠ (true, true)) ∧
      (0 < s.g →
        let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
        ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
        ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
        ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))) ∧
    (env.c.e1 + env.c.e2 = 1 → ∀ j : Fin CD.R,
      match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false →
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          (tipSig.g = 0 → pL ≠ (true, true)) ∧
          (0 < tipSig.g →
            let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
            ¬(pL.1 = true ∧ 1 ≤ cTot) ∧
            ¬(pR.2 = true ∧ (pL.1 = true ∨ 1 ≤ cTot)) ∧
            ¬((pL.1 = true ∧ pL.2 = true) ∨ (pR.1 = true ∧ pR.2 = true)))
      | _ => True) := by
  refine ⟨fun hsum1 j hNLp => ?_, fun hsum1 j => ?_⟩
  · have hlen : (CD.coreFanBnds j).length = (CD.core_sig j).g := by
      simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] using CD.coreFanBnds_len j
    have h := a1_singleMode_of_span E CD.ear1_blocks_count CD.quad2_blocks_count
      (by omega : cert.e1 + cert.e2 = 1) (CD.coreStartPos j) (CD.coreFanBnds j)
      (hCoreGet j) (hCoreSpan j hNLp) (hNoLeafCore j hNLp) (hLeafIsoCore j hNLp)
    dsimp only at h ⊢
    rw [← hCoreEnd j, hlen] at h
    exact h
  · cases hst : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket tip tipSig d1 d2 f1 f2 fanB fanP =>
      intro hNLp
      have hlen : fanB.length = tipSig.g := by
        have hs := CD.step_len_ok j; rw [hst] at hs
        simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] using hs.1
      have hEnd : CD.coreStartPos (finRotate CD.R j) = (finRotate cert.B0)^[fanB.length] (CD.stepStartPos j) := by
        have he := hStepEnd j; rw [hst] at he; exact he
      have hGet := hStepGet j; rw [hst] at hGet
      have hSp := hStepSpan j; rw [hst] at hSp
      have hNL := hNoLeafStep j; rw [hst] at hNL
      have hIso := hLeafIsoStep j; rw [hst] at hIso
      have h := a1_singleMode_of_span E CD.ear1_blocks_count CD.quad2_blocks_count
        (by omega : cert.e1 + cert.e2 = 1) (CD.stepStartPos j) fanB
        hGet (hSp hNLp) (hNL hNLp) (hIso hNLp)
      dsimp only at h ⊢
      rw [← hEnd, hlen] at h
      exact h

/-- **Exact `g > 0` upstream defect witness #1**:
if the unique leaf sits at `prevPos` and the unique ear sits anywhere inside `fanB`
(even separated from `prevPos` by ordinary blocks!), `singleMode` fails
(`pL.1 = true ∧ 1 ≤ cTot`). -/
theorem a1_singleMode_ok_false_of_leaf_prev_ear_in_fan
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (startPos : Fin B0) (fanB : List (Fin B0))
    (hLeaf : isLeafBlock (E.blocks ((finRotate B0).symm startPos)) = true)
    (iEar : Fin B0) (hiMem : iEar ∈ fanB)
    (hEar : isSingleEarBlock (E.blocks iEar) = true) :
    let ck := fanB.map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E startPos
    let cTot := (ck.filter (· == .ear1)).length + (ck.filter (· == .quad2)).length
    pL.1 = true ∧ 1 ≤ cTot := by
  have hpL1 : (cutPairAt E startPos).1 = true := by
    change E.cutBit ((finRotate B0).symm startPos) = true
    unfold K4ExcisedComplex.cutBit
    generalize E.blocks ((finRotate B0).symm startPos) = b at hLeaf ⊢
    cases b <;> simp [isLeafBlock, K4ExcisionBlock.isCut] at hLeaf ⊢
  have hEarK : blockCutKind (E.blocks iEar) = .ear1 := by
    generalize E.blocks iEar = b at hEar ⊢
    cases b <;> simp [isSingleEarBlock, blockCutKind] at hEar ⊢
  have hMem : K4CutKind.ear1 ∈ (fanB.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨iEar, hiMem, hEarK⟩, by decide⟩
  exact ⟨hpL1, Nat.le_trans (List.length_pos_iff_exists_mem.mpr ⟨_, hMem⟩) (Nat.le_add_right _ _)⟩

/-- **Exact `g > 0` upstream defect witness #2**:
even with NO ear inside `fanB` (leaf and ear separated by `g ≥ 1` ordinary blocks!),
if the unique leaf sits at `prevPos` and the unique ear sits at `endPos`, `singleMode` fails
(`pR.2 = true ∧ pL.1 = true`). -/
theorem a1_singleMode_ok_false_of_leaf_prev_ear_end
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (startPos endPos : Fin B0)
    (hLeaf : isLeafBlock (E.blocks ((finRotate B0).symm startPos)) = true)
    (hEar : isSingleEarBlock (E.blocks endPos) = true) :
    (cutPairAt E endPos).2 = true ∧ (cutPairAt E startPos).1 = true := by
  have h1 : E.cutBit ((finRotate B0).symm startPos) = true := by
    unfold K4ExcisedComplex.cutBit
    generalize E.blocks ((finRotate B0).symm startPos) = b at hLeaf ⊢
    cases b <;> simp [isLeafBlock, K4ExcisionBlock.isCut] at hLeaf ⊢
  have h2 : E.cutBit endPos = true := by
    unfold K4ExcisedComplex.cutBit
    generalize E.blocks endPos = b at hEar ⊢
    cases b <;> simp [isSingleEarBlock, K4ExcisionBlock.isCut] at hEar ⊢
  exact ⟨h2, h1⟩

/-- Kernel-decidable check on `Bridges.FlowDualityOnline.expandNormPats`:
for `a = 1, e1 = 1, e2 = 0`, `getPairs 1 0 1` contains `(1, 1)` and
`expandNormPats 0 1 0 1` accepts `(true, true)`. -/
theorem expandNormPats_accepts_leaf_adj_ear_a1 :
    (1, 1) ∈ (getPairs 1 0 1).toList ∧
    cutPatFromKinds false 0 [] (true, true) (true, true) ∈ (expandNormPats 0 1 0 1).toList := by
  refine ⟨by decide, ?_⟩
  simp [expandNormPats, cutPatFromKinds, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair, getPairs]
  rfl

/-! ## Section 3: `K4ExcisedComplex` for `EmbeddedLeafInDoublePocketCase D` -/

/-- Exact `B0` index transport for `K4ExcisedComplex` preserving `excisedLeafSites`
and blockwise `ZeroFootprintBalance`. -/
def k4ExcisedComplex_transport {D : RadialStrictVoronoiCover 30 radius} {B0₁ B0₂ : ℕ}
    (hB : B0₁ = B0₂) (E : K4ExcisedComplex D B0₁) :
    { E' : K4ExcisedComplex D B0₂ //
      E'.excisedLeafSites = E.excisedLeafSites ∧
      ∀ (W : GlobalDualWeights D),
        (∀ i : Fin B0₁, (E.blocks i).ZeroFootprintBalance W) →
        (∀ i : Fin B0₂, (E'.blocks i).ZeroFootprintBalance W) } := by
  subst hB
  exact ⟨E, rfl, fun _ h => h⟩

/-- On any prepared `30`-disk cover with `singleEarCount D = 0`, the unique attached leaf
cannot have `fanDegree D x = 1` (both `cm4LeftEar` and `cm4RightEar` exhibit a standalone
`isSingleEar`). -/
theorem fanDegree_ne_one_of_singleEarCount_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (x : Fin D.m) (hx : x ∈ attachedLeafSites D)
    (he0 : singleEarCount D = 0) : fanDegree D x ≠ 1 := by
  cases hK : attachedLeaf_classify D hT x hx with
  | leaf4 _ _ hfan => omega
  | cm4Deg5 _ _ hfan _ => omega
  | cm4LeftEar _ _ hEar _ _ _ =>
    have hm : _ ∈ singleEarIndices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩
    have hpos : 0 < singleEarCount D := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  | cm4RightEar _ _ hEar _ _ _ =>
    have hm : _ ∈ singleEarIndices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩
    have hpos : 0 < singleEarCount D := Finset.card_pos.mpr ⟨_, hm⟩
    omega

/-- **Complete `K4ExcisedComplex` Construction for `EmbeddedLeafInDoublePocketCase D`**:
works for ALL `B ∈ {16, 17, 18}`, `e1 ≤ 2`, and all `4` `AttachedLeafKind` variants,
excising `x` (plus all standalone ears) via `OuterShellDecomposition.k4ExcisedComplex_of_cover_a1`
and proving the exact additive pocket-reduction identities and `ZeroFootprintBalance`. -/
theorem embeddedLeaf_k4ExcisedComplex_exact (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hE : EmbeddedLeafInDoublePocketCase D)
    (pp : PadParams) :
    ∃ (x y : Fin D.m) (hx : x ∈ attachedLeafSites D),
      let K := attachedLeaf_classify D hT x hx
      ∃ E : K4ExcisedComplex D (attachedLeafActiveB0 D x),
        attachedLeafSites D = {x} ∧
        doublePocketEdges D = {{x, y}} ∧
        x ≠ y ∧
        E.excisedLeafSites = attachedLeafSites D ∧
        survivingPureShell D E = excisedPureShell D x ∧
        survivingSinglePocketSites D E = insert y (singlePocketSites D) ∧
        survivingSinglePocketCount D E = singlePocketCount D + 1 ∧
        survivingDoublePocketCount D E = 0 ∧
        singlePocketCount D + 1 = (survivingPureShell D E).card ∧
        (∀ (W : GlobalDualWeights D), (∀ k, W.wL k = 0) → (∀ k, W.wR k = 0) →
          PadMatchesWeights D W K.pSite K.kStart K.stepLen pp →
          ∀ i, (E.blocks i).ZeroFootprintBalance W) := by
  obtain ⟨x, y, hxEq, heEq, hxy, _, _, hSingleEq, hSingleCard, hNoK2, hCons⟩ :=
    embeddedLeaf_excised_pockets_exact D hT hm30 hE
  have hx : x ∈ attachedLeafSites D := by rw [hxEq]; simp
  obtain ⟨E, hExc, hBal⟩ := k4ExcisedComplex_of_cover_a1 D hT x hx hxEq pp
  have hPureEq : survivingPureShell D E = excisedPureShell D x := by
    unfold survivingPureShell K4ExcisedComplex.survivingShell excisedPureShell
    rw [hExc]
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hp, _, hne⟩ => ⟨hp, hne⟩,
      fun ⟨hp, hne⟩ => ⟨hp, (Finset.mem_filter.mp hp).1, hne⟩⟩
  have hSngEq : survivingSinglePocketSites D E = excisedSinglePockets D x := by
    unfold survivingSinglePocketSites excisedSinglePockets
    rw [hPureEq]
  have hDpZero : survivingDoublePocketCount D E = 0 := by
    unfold survivingDoublePocketCount
    rw [Finset.card_eq_zero]
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, s1, s2, hs1, hs2, hsne, _, hM1, hM2⟩ := Finset.mem_filter.mp he
    rw [hPureEq] at hs1 hs2 hM1 hM2
    exact hNoK2 s1 hs1 s2 hs2 hsne ⟨hM1, hM2⟩
  exact ⟨x, y, hx, E, hxEq, heEq, hxy, hExc.trans hxEq.symm, hPureEq,
    hSngEq.trans hSingleEq,
    by unfold survivingSinglePocketCount; rw [hSngEq, hSingleCard],
    hDpZero,
    by rw [hPureEq]; exact hCons,
    hBal⟩

/-- Exact `E: K4ExcisedComplex D (D.B - 1)` specialization of
`embeddedLeaf_k4ExcisedComplex_exact` when `singleEarCount D = 0 ∧ fanDegree D x ≠ 3`
(covers all `B ∈ {16, 18}` and `B = 17, e1 = 0` `leaf4` embedded-leaf covers). -/
theorem embeddedLeaf_k4ExcisedComplex_Bsub1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hE : EmbeddedLeafInDoublePocketCase D)
    (he0 : singleEarCount D = 0)
    (hNotDeg3 : ∀ x ∈ attachedLeafSites D, fanDegree D x ≠ 3)
    (pp : PadParams) :
    ∃ (x y : Fin D.m) (hx : x ∈ attachedLeafSites D),
      let K := attachedLeaf_classify D hT x hx
      ∃ E : K4ExcisedComplex D (D.B - 1),
        attachedLeafSites D = {x} ∧
        doublePocketEdges D = {{x, y}} ∧
        x ≠ y ∧
        E.excisedLeafSites = attachedLeafSites D ∧
        survivingPureShell D E = excisedPureShell D x ∧
        survivingSinglePocketSites D E = insert y (singlePocketSites D) ∧
        survivingSinglePocketCount D E = singlePocketCount D + 1 ∧
        survivingDoublePocketCount D E = 0 ∧
        singlePocketCount D + 1 = (survivingPureShell D E).card ∧
        (∀ (W : GlobalDualWeights D), (∀ k, W.wL k = 0) → (∀ k, W.wR k = 0) →
          PadMatchesWeights D W K.pSite K.kStart K.stepLen pp →
          ∀ i, (E.blocks i).ZeroFootprintBalance W) := by
  obtain ⟨x, y, hx, E, hxEq, heEq, hxy, hExc, hPureEq, hSngEq, hSngCard, hDpZero, hCons, hBal⟩ :=
    embeddedLeaf_k4ExcisedComplex_exact D hT hm30 hE pp
  have hB0 : attachedLeafActiveB0 D x = D.B - 1 := by
    unfold attachedLeafActiveB0 activeBoundaryCount
    rw [ite_eq_right (hNotDeg3 x hx), hE.2.2.1, he0, hE.2.1]
    omega
  obtain ⟨E', hExc', hBal'⟩ := k4ExcisedComplex_transport hB0 E
  have hPureEq' : survivingPureShell D E' = excisedPureShell D x := by
    have : survivingPureShell D E' = survivingPureShell D E := by
      unfold survivingPureShell K4ExcisedComplex.survivingShell; rw [hExc']
    exact this.trans hPureEq
  have hSngEq' : survivingSinglePocketSites D E' = insert y (singlePocketSites D) := by
    have : survivingSinglePocketSites D E' = survivingSinglePocketSites D E := by
      unfold survivingSinglePocketSites; rw [hPureEq', hPureEq]
    exact this.trans hSngEq
  have hDpZero' : survivingDoublePocketCount D E' = 0 := by
    have : survivingDoublePocketCount D E' = survivingDoublePocketCount D E := by
      unfold survivingDoublePocketCount survivingDoublePocketEdges; rw [hPureEq', hPureEq]
    exact this.trans hDpZero
  exact ⟨x, y, hx, E', hxEq, heEq, hxy, hExc'.trans hExc, hPureEq', hSngEq',
    by unfold survivingSinglePocketCount; rw [hSngEq', ← hSngEq]; exact hSngCard,
    hDpZero',
    by rw [hPureEq', ← hPureEq]; exact hCons,
    fun W hwL hwR hpm => hBal' W (hBal W hwL hwR hpm)⟩

/-! ## Section 4: `K4A0FiniteCutoffs` Reduction & Unconditional `buildTauInt` / `buildIndexMap` -/

/-! ### 4A. `buildTauInt` Coverage & Open-Addressing `buildIndexMap` Completeness -/

/-- Lightweight computable check verifying `buildTauInt p` contains every
`capTau p.degCap (mkV1 tDi r)` for `4 ≤ r < min p.d (p.fHi + 1)` (bypasses `Array.qsort`
opacity in Lean `module` mode when `cap = true`, matching
`Bridges.NativeFlowDuality.checkSliceSkMapBijection`). -/
def checkBuildTauIntCovers (p : AutoParams) : Bool :=
  let ti := buildTauInt p
  if p.fHi < 4 || min p.d (p.fHi + 1) ≤ 4 then true
  else (List.range (min p.d (p.fHi + 1) - 4)).all fun dr =>
    ti.any (· == capTau p.degCap (mkV1 tDi (4 + dr)))

/-- Unconditional `buildTauInt` membership when `cap = false` (`p.a = 0 ∧ p.e1 = 0 ∧ p.e2 = 0 ∧
p.degDMin ≤ 4 ∧ min p.d (p.fHi + 1) ≤ p.degCap + 1`), OR from `checkBuildTauIntCovers p = true`
when `cap = true` (zero `Array.qsort` unfolding!). -/
theorem buildTauInt_mem_of_range (p : AutoParams) {r : Nat}
    (hr4 : 4 ≤ r) (hrLt : r < min p.d (p.fHi + 1))
    (hCov : (p.a == 1 || p.e1 > 0 || p.e2 > 0 || p.degDMin > 4 ||
        p.degCap + 1 < min p.d (p.fHi + 1)) = false ∨
      checkBuildTauIntCovers p = true) :
    capTau p.degCap (mkV1 tDi r) ∈ (buildTauInt p).toList := by
  rcases hCov with hUncap | hChk
  · unfold buildTauInt
    have hfHi4 : ¬ p.fHi < 4 := by omega
    have hhiGt4 : ¬ min p.d (p.fHi + 1) ≤ 4 := by omega
    simp only [hfHi4, hhiGt4, ↓reduceIte]
    set raw := (List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr => mkV1 tDi (4 + dr)
    have hNoGt : raw.any (fun t => t.a0 > p.degCap) = false := by
      rw [Bool.eq_false_iff]; intro htrue
      obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp htrue
      have hsz : i < min p.d (p.fHi + 1) - 4 := by simpa [raw] using hi
      have hgt : 4 + i > p.degCap := by simpa [raw, mkV1] using hp
      have h1 : ¬ (p.degCap + 1 < min p.d (p.fHi + 1)) := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hUncap; exact hUncap.2
      omega
    have hcapF : (p.a == 1 || p.e1 > 0 || p.e2 > 0 || p.degDMin > 4 ||
        raw.any (fun t => t.a0 > p.degCap)) = false := by
      simp only [Bool.or_eq_false_iff] at hUncap ⊢
      exact ⟨hUncap.1, hNoGt⟩
    simp only [hcapF, Bool.not_false, ↓reduceIte]
    have hleCap : r ≤ p.degCap := by
      have h1 : ¬ (p.degCap + 1 < min p.d (p.fHi + 1)) := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hUncap; exact hUncap.2
      omega
    have hCapEq : capTau p.degCap (mkV1 tDi r) = mkV1 tDi r := by
      unfold capTau; simp [mkV1, show ¬ r > p.degCap by omega]
    rw [hCapEq]
    simp only [raw, Array.toList_map, List.mem_map, List.mem_range]
    exact ⟨r - 4, by omega, by congr 1; omega⟩
  · unfold checkBuildTauIntCovers at hChk
    have hcond : (p.fHi < 4 || min p.d (p.fHi + 1) ≤ 4) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hChk
    have hAny := hChk (r - 4) (List.mem_range.mpr (by omega))
    obtain ⟨i, hi, heq⟩ := Array.any_eq_true.mp hAny
    have hEqV : (buildTauInt p)[i]'hi = capTau p.degCap (mkV1 tDi r) := by
      rw [show 4 + (r - 4) = r by omega] at heq
      exact beq_iff_eq.mp heq
    rw [← hEqV]; exact Array.getElem_mem_toList hi

private theorem array_getD_set!_self' {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) (v d : α) :
    (a.set! i v).getD i d = v := by
  have hi' : i < (a.set! i v).size := by simp [hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [Array.set!_eq_setIfInBounds]

private theorem array_getD_set!_ne' {α : Type} (a : Array α) {i j : Nat} (hne : j ≠ i) (v d : α) :
    (a.set! i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    simp [Ne.symm hne]
    exact hj
  · have hj' : ¬(j < (a.set! i v).size) := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj'),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

private theorem and_pow2_sub1 (x p : Nat) : x &&& (2 ^ p - 1) = x % 2 ^ p := by simp

private theorem probeSlotAux_of_none {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) {p : Nat}
    (k : K) (fuel slot d : Nat) (hslot : slot < 2 ^ p) (hd : d < fuel)
    (hnone : keys.getD ((slot + d) % 2 ^ p) none = none) :
    let s := probeSlotAux keys (2 ^ p - 1) k fuel slot
    s < 2 ^ p ∧
    (keys.getD s none = none ∨ keys.getD s none = some k) ∧
    (∃ e ≤ d, s = (slot + e) % 2 ^ p ∧
      ∀ r < e, (keys.getD ((slot + r) % 2 ^ p) none).isSome = true ∧
        keys.getD ((slot + r) % 2 ^ p) none ≠ some k) := by
  induction fuel generalizing slot d with
  | zero => omega
  | succ f ih =>
    unfold probeSlotAux
    cases hg : keys.getD slot none with
    | none =>
      refine ⟨hslot, Or.inl hg, 0, Nat.zero_le d, by simp [Nat.mod_eq_of_lt hslot], fun _ hr => by omega⟩
    | some k' =>
      by_cases he : (k' == k) = true
      · have hk' : k' = k := beq_iff_eq.mp he; subst hk'
        simp only [he, ↓reduceIte]
        exact ⟨hslot, Or.inr hg, 0, Nat.zero_le d, by simp [Nat.mod_eq_of_lt hslot], fun _ hr => by omega⟩
      · have hne : k' ≠ k := fun h => he (beq_iff_eq.mpr h)
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases d with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hnone
          rw [hg] at hnone; cases hnone
        | succ d' =>
          have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          have hnextEq : (slot + 1) &&& (2 ^ p - 1) = (slot + 1) % 2 ^ p := and_pow2_sub1 _ _
          have hnextLt : (slot + 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpos
          have hAddEq (r : Nat) : ((slot + 1) % 2 ^ p + r) % 2 ^ p = (slot + (r + 1)) % 2 ^ p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 r]
          rw [hnextEq]
          obtain ⟨hsLt, hsV, e, hed, hsEq, hPrev⟩ := ih _ d' hnextLt (by omega) (by rwa [hAddEq d'])
          refine ⟨hsLt, hsV, e + 1, by omega, by rwa [hAddEq e] at hsEq, fun r hr => ?_⟩
          cases r with
          | zero =>
            simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot, hg, Option.isSome_some, true_and]
            exact fun h => hne (Option.some.inj h)
          | succ r' =>
            have := hPrev r' (by omega); rwa [hAddEq r'] at this

private theorem exists_none_of_lt_size {K : Type} (keys : Array (Option K)) {p : Nat}
    (hsz : keys.size = 2 ^ p) (hocc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys < 2 ^ p)
    (slot : Nat) (hslot : slot < 2 ^ p) :
    ∃ d < 2 ^ p, keys.getD ((slot + d) % 2 ^ p) none = none := by
  by_contra hall; push Not at hall
  have hAllSome : ∀ i < 2 ^ p, (keys.getD i none).isSome = true := fun i hi => by
    let d := (i + 2 ^ p - slot) % 2 ^ p
    have hdLt : d < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hEq : (slot + d) % 2 ^ p = i := by
      change (slot + (i + 2 ^ p - slot) % 2 ^ p) % 2 ^ p = i
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show slot + (i + 2 ^ p - slot) = i + 2 ^ p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have hne := hall d hdLt; rw [hEq] at hne
    cases hg : keys.getD i none <;> [exact (hne hg).elim; rfl]
  have hcnt : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys = 2 ^ p := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
    rw [hsz, List.countP_eq_length.mpr (fun i hi => hAllSome i (List.mem_range.mp hi)),
      List.length_range]
  omega

private theorem occupiedCount_set!_none {K : Type} (keys : Array (Option K)) {s : Nat}
    (hs : s < keys.size) (hnone : keys.getD s none = none) (k : K) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (keys.set! s (some k)) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount keys + 1 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
  have hsz : (keys.set! s (some k)).size = keys.size := by simp
  rw [hsz]
  have haux : ∀ l : List Nat, l.Nodup → s ∈ l →
      l.countP (fun i => ((keys.set! s (some k)).getD i none).isSome) =
      l.countP (fun i => (keys.getD i none).isSome) + 1 := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | ht
      · have hrest : tl.countP (fun i => ((keys.set! s (some k)).getD i none).isSome) =
            tl.countP (fun i => (keys.getD i none).isSome) :=
          List.countP_congr fun i hi => by
            have hine : i ≠ s := fun h => hnd.1 (h ▸ hi)
            rw [array_getD_set!_ne' keys hine]
        rw [List.countP_cons, List.countP_cons, array_getD_set!_self' keys hs, hnone, hrest]
        simp
      · have hne : hd ≠ s := fun h => hnd.1 (h ▸ ht)
        have hih := ih hnd.2 ht
        rw [List.countP_cons, List.countP_cons, array_getD_set!_ne' keys hne, hih]
        omega
  exact haux (List.range keys.size) List.nodup_range (List.mem_range.mpr hs)

private structure MapCompleteInv {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (q : Nat) (m : FastMap K) : Prop where
  keys_sz : m.keys.size = 2 ^ q
  mask_eq : m.mask = 2 ^ q - 1
  count_lt : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys < 2 ^ q
  no_hole : ∀ (k : K) (j : Nat), j < 2 ^ q → m.keys.getD j none = some k →
    let slot0 := (hash k).toNat % 2 ^ q
    ∀ r < (j + 2 ^ q - slot0) % 2 ^ q, (m.keys.getD ((slot0 + r) % 2 ^ q) none).isSome = true

private theorem mapCompleteInv_getOpt_isSome {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {q : Nat} {m : FastMap K} (hinv : MapCompleteInv q m)
    {k : K} {j : Nat} (hj : j < 2 ^ q) (hk : m.keys.getD j none = some k) :
    (m.getOpt k).isSome = true := by
  have hpos : 0 < 2 ^ q := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat % 2 ^ q
  have hslot0Lt : slot0 < 2 ^ q := Nat.mod_lt _ hpos
  obtain ⟨d, hdLt, hnone⟩ := exists_none_of_lt_size m.keys hinv.keys_sz hinv.count_lt slot0 hslot0Lt
  have hsp := probeSlotAux_of_none m.keys k (2 ^ q) slot0 d hslot0Lt hdLt hnone
  set s := probeSlotAux m.keys (2 ^ q - 1) k (2 ^ q) slot0
  have hget : m.getOpt k = match m.keys.getD s none with
      | none => none | some _ => some (m.vals.getD s 0) := by
    unfold FastMap.getOpt
    have h0 : (hash k).toNat &&& m.mask = slot0 := by rw [hinv.mask_eq]; exact and_pow2_sub1 _ _
    rw [h0, hinv.keys_sz, hinv.mask_eq]; rfl
  rw [hget]
  rcases hsp.2.1 with hSnone | hSsome
  · obtain ⟨e, _, hsEq, hPrev⟩ := hsp.2.2
    let dj := (j + 2 ^ q - slot0) % 2 ^ q
    have hdjEq : (slot0 + dj) % 2 ^ q = j := by
      have hm : dj % 2 ^ q = (j + 2 ^ q - slot0) % 2 ^ q := Nat.mod_mod _ _
      calc (slot0 + dj) % 2 ^ q
          = (slot0 % 2 ^ q + dj % 2 ^ q) % 2 ^ q := Nat.add_mod _ _ _
        _ = (slot0 % 2 ^ q + (j + 2 ^ q - slot0) % 2 ^ q) % 2 ^ q := by rw [hm]
        _ = (slot0 + (j + 2 ^ q - slot0)) % 2 ^ q := (Nat.add_mod _ _ _).symm
        _ = (j + 2 ^ q) % 2 ^ q := by rw [show slot0 + (j + 2 ^ q - slot0) = j + 2 ^ q by omega]
        _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    by_cases hlt : e < dj
    · have hS := hinv.no_hole k j hj hk e hlt
      rw [← hsEq, hSnone] at hS; cases hS
    · by_cases heq : e = dj
      · have : m.keys.getD j none = none := by rw [← hdjEq, ← heq, ← hsEq]; exact hSnone
        rw [hk] at this; cases this
      · have hbad := (hPrev dj (by omega)).2
        rw [hdjEq] at hbad; exact (hbad hk).elim
  · rw [hSsome]; rfl

private theorem mapCompleteInv_insertRaw_step {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {q : Nat} {m : FastMap K} (hinv : MapCompleteInv q m) (k : K) (v : Int)
    (hcap : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 < 2 ^ q) :
    let m' := m.insertRaw k v
    MapCompleteInv q m' ∧
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m'.keys ≤ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 ∧
    (∀ j < 2 ^ q, ∀ x : K, m.keys.getD j none = some x → m'.keys.getD j none = some x) ∧
    (∃ j < 2 ^ q, m'.keys.getD j none = some k) := by
  have hpos : 0 < 2 ^ q := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat % 2 ^ q
  have hslot0Lt : slot0 < 2 ^ q := Nat.mod_lt _ hpos
  obtain ⟨d, hdLt, hnoneD⟩ := exists_none_of_lt_size m.keys hinv.keys_sz hinv.count_lt slot0 hslot0Lt
  have hsp := probeSlotAux_of_none m.keys k (2 ^ q) slot0 d hslot0Lt hdLt hnoneD
  set s := probeSlotAux m.keys (2 ^ q - 1) k (2 ^ q) slot0
  have h0 : (hash k).toNat &&& m.mask = slot0 := by rw [hinv.mask_eq]; exact and_pow2_sub1 _ _
  have hsLt : s < m.keys.size := hinv.keys_sz ▸ hsp.1
  have hins_keys : (m.insertRaw k v).keys =
      match m.keys.getD s none with | none => m.keys.set! s (some k) | some _ => m.keys := by
    unfold FastMap.insertRaw; rw [h0, hinv.keys_sz, hinv.mask_eq]; dsimp only
    cases m.keys.getD s none <;> rfl
  have hins_mask : (m.insertRaw k v).mask = m.mask := by
    unfold FastMap.insertRaw; rw [h0, hinv.keys_sz, hinv.mask_eq]; dsimp only
    cases m.keys.getD s none <;> rfl
  cases hgs : m.keys.getD s none with
  | some k' =>
    have hke : k' = k := by
      rcases hsp.2.1 with h | h <;> rw [hgs] at h <;> [cases h; exact Option.some.inj h]
    have hEqM : (m.insertRaw k v).keys = m.keys := by rw [hins_keys, hgs]
    refine ⟨⟨hEqM ▸ hinv.keys_sz, hins_mask.trans hinv.mask_eq, hEqM ▸ hinv.count_lt,
        fun a j hj ha => hEqM ▸ hinv.no_hole a j hj (hEqM ▸ ha)⟩,
      by rw [hEqM]; omega, fun _ _ _ h => hEqM ▸ h, ⟨s, hsp.1, hEqM ▸ (hke ▸ hgs)⟩⟩
  | none =>
    have hEqM : (m.insertRaw k v).keys = m.keys.set! s (some k) := by rw [hins_keys, hgs]
    have hEqMk : (m.insertRaw k v).mask = m.mask := hins_mask
    have hsz' : (m.keys.set! s (some k)).size = 2 ^ q := by simp [hinv.keys_sz]
    have hocc' : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (m.keys.set! s (some k)) =
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount m.keys + 1 := occupiedCount_set!_none m.keys hsLt hgs k
    obtain ⟨e, hed, hsEq, hPrev⟩ := hsp.2.2
    have heEq : (s + 2 ^ q - slot0) % 2 ^ q = e := by
      rw [hsEq]
      by_cases hsum : slot0 + e < 2 ^ q
      · rw [Nat.mod_eq_of_lt hsum, show slot0 + e + 2 ^ q - slot0 = e + 2 ^ q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (slot0 + e) % 2 ^ q = slot0 + e - 2 ^ q := by
          have := Nat.div_add_mod (slot0 + e) (2 ^ q)
          have hdiv : (slot0 + e) / 2 ^ q = 1 := by
            have hge : 1 ≤ (slot0 + e) / 2 ^ q := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
            have hlt2 : (slot0 + e) / 2 ^ q < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
            omega
          rw [hdiv] at this; omega
        rw [hmod, show slot0 + e - 2 ^ q + 2 ^ q - slot0 = e by omega,
          Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [hEqM]
    refine ⟨⟨hEqM ▸ hsz', hEqMk.trans hinv.mask_eq, by rw [hEqM]; omega, fun k' j hj hk' r hr => ?_⟩,
      by omega,
      fun j _ x hx => by
        rw [array_getD_set!_ne' m.keys (fun hjs => by rw [hjs, hgs] at hx; cases hx)]; exact hx,
      ⟨s, hsp.1, array_getD_set!_self' m.keys hsLt (some k) none⟩⟩
    rw [hEqM] at hk' ⊢
    by_cases hjs : j = s
    · subst hjs
      rw [array_getD_set!_self' m.keys hsLt] at hk'
      have hkk : k' = k := (Option.some.inj hk').symm; subst hkk
      change r < (s + 2 ^ q - slot0) % 2 ^ q at hr
      rw [heEq] at hr
      by_cases hEqr : (slot0 + r) % 2 ^ q = s
      · rw [hEqr, array_getD_set!_self' m.keys hsLt]; rfl
      · rw [array_getD_set!_ne' m.keys hEqr]; exact (hPrev r hr).1
    · rw [array_getD_set!_ne' m.keys hjs] at hk'
      have hPr := hinv.no_hole k' j hj hk' r hr
      by_cases hEqr : ((hash k').toNat % 2 ^ q + r) % 2 ^ q = s
      · rw [hEqr, array_getD_set!_self' m.keys hsLt]; rfl
      · rw [array_getD_set!_ne' m.keys hEqr]; exact hPr

private theorem mapCompleteInv_foldl_preserves {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    [Inhabited K] (arr : Array K) (vals : Array Int) {q : Nat}
    (l : List Nat) (acc : FastMap K) (hinv : MapCompleteInv q acc)
    (hcap : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount acc.keys + l.length < 2 ^ q) :
    let mf := l.foldl (init := acc) fun a i => a.insertRaw (arr.getD i default) (vals.getD i 0)
    MapCompleteInv q mf ∧
    (∀ j < 2 ^ q, ∀ x : K, acc.keys.getD j none = some x → mf.keys.getD j none = some x) ∧
    (∀ i ∈ l, ∃ j < 2 ^ q, mf.keys.getD j none = some (arr.getD i default)) := by
  induction l generalizing acc with
  | nil => exact ⟨hinv, fun _ _ _ h => h, fun _ hi => by cases hi⟩
  | cons hd tl ih =>
    have hs := mapCompleteInv_insertRaw_step hinv (arr.getD hd default) (vals.getD hd 0)
      (by simp at hcap; omega)
    dsimp only at hs
    obtain ⟨hinvF, hpresF, hmemF⟩ := ih _ hs.1 (by simp at hcap; omega)
    refine ⟨hinvF, fun j hj x hx => hpresF j hj x (hs.2.2.1 j hj x hx), fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htl
    · obtain ⟨j, hj, hjEq⟩ := hs.2.2.2
      exact ⟨j, hj, hpresF j hj _ hjEq⟩
    · exact hmemF i htl

/-- Complete `buildIndexMap` lookup theorem: every element of `arr` has `(m.getOpt k).isSome`. -/
private theorem buildIndexMap_getOpt_isSome {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    [Inhabited K] {arr : Array K} {m : FastMap K} (hm : buildIndexMap arr = some m)
    {k : K} (hk : k ∈ arr.toList) : (m.getOpt k).isSome = true := by
  unfold buildIndexMap at hm
  by_cases hcap : arr.size < 2 ^ 65
  · rw [ite_eq_left hcap] at hm
    unfold buildSortedMap at hm
    simp only [Array.size_map, List.size_toArray, List.length_range, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    obtain ⟨q, hq1, hq2, _⟩ := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2_spec (by omega : arr.size * 2 + 8 ≤ 2 ^ 67)
    have hge : arr.size * 2 + 8 ≤ 2 ^ q := hq2
    have hocc0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount (FastMap.empty (K := K) arr.size).keys = 0 := by
      unfold FastMap.empty DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.occupiedCount
      rw [hq1, List.countP_eq_zero]; intro _ _; simp [Array.getD]
    have hinv0 : MapCompleteInv q (FastMap.empty (K := K) arr.size) :=
      ⟨by unfold FastMap.empty; simp [hq1], by unfold FastMap.empty; simp [hq1],
        by rw [hocc0]; omega,
        fun _ j _ hj => by unfold FastMap.empty at hj; rw [hq1] at hj; simp [Array.getD] at hj⟩
    have hres := mapCompleteInv_foldl_preserves arr
      ((List.range arr.size).toArray.map fun (j : Nat) => (j : Int))
      (List.range arr.size) (FastMap.empty arr.size) hinv0 (by rw [hocc0, List.length_range]; omega)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
    have hi : idx < arr.size := by simpa using hidx
    obtain ⟨j, hj, hjEq⟩ := hres.2.2 idx (List.mem_range.mpr hi)
    have hEq : arr.getD idx default = arr.toList[idx]'hidx := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some,
        ← Array.getElem_toList]
    rw [hEq] at hjEq
    exact mapCompleteInv_getOpt_isSome hres.1 hj hjEq
  · rw [ite_eq_right hcap] at hm; cases hm

private theorem initSliceEnv_tauAllIdx_buildIndexMap {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    buildIndexMap env.tauAll = some env.tauAllIdx := by
  unfold initSliceEnv at hinit
  cases hpr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have htbEq : buildIndexMap pr.tauAll = some tb.tauAllIdx := by
        unfold initSliceTables at htb
        match h1 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) |>.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den),
              h2 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) |>.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den),
              h3 : ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec).mapM
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified cache pr.bun pr.dm),
              h4 : buildIndexMap (((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)),
              h5 : buildIndexMap (((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)),
              h6 : buildIndexMap ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets pr.p).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec),
              h7 : buildIndexMap pr.tauAll,
              h8 : buildIndexMap pr.keptQBs,
              h9 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 pr.pot with
        | some _, some _, some _, some _, some _, some _, some ti, some _, some _ =>
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Option.some.injEq] at htb
          subst htb; rfl
        | none, _, _, _, _, _, _, _, _ | _, none, _, _, _, _, _, _, _ | _, _, none, _, _, _, _, _, _
        | _, _, _, none, _, _, _, _, _ | _, _, _, _, none, _, _, _, _ | _, _, _, _, _, none, _, _, _
        | _, _, _, _, _, _, none, _, _ | _, _, _, _, _, _, _, none, _ | _, _, _, _, _, _, _, _, none =>
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at htb
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted cmpVKey
      by_cases hsz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [psiSigs, svKeys, hsz, ↓reduceIte] at hinit; cases hinit
      · simp only [psiSigs, svKeys, hsz, Bool.false_eq_true, ↓reduceIte] at hinit
        cases hSK : buildIndexMap svKeys with
        | none => rw [hSK] at hinit; cases hinit
        | some skMap =>
          rw [hSK] at hinit
          cases hPsi : (List.range svKeys.size).toArray.mapM
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd
                (fun t => do
                  let v ← tb.tauAllIdx.getOpt t
                  if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none)
                (fun f => do
                  let v ← tb.faceIdxMap.getOpt f
                  if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none)
                psiSigs svKeys) with
          | none => rw [hPsi] at hinit; cases hinit
          | some psiBlks =>
            rw [hPsi] at hinit; simp only [Option.some.injEq] at hinit
            subst hinit; exact htbEq

/-- **Unconditional `K4A0FiniteCutoffs.deg_bounds.2.2.2.2`** (zero slice-cutoff assumptions;
uses `buildTauInt_mem_of_range` unconditionally when `cap = false`, or `checkBuildTauIntCovers`
when `cap = true` to bypass `Array.qsort` opacity in Lean `module` mode). -/
theorem deepBranchCount_zero_tauAll_and_idx_of_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hd2 : 2 ≤ (materializeK4SliceCert env pi1 entries).d)
    (hDegPos : ∀ w ∈ DeepSites D, 1 ≤ deepDegree D w)
    (hTauIntCov : (env.p.a == 1 || env.p.e1 > 0 || env.p.e2 > 0 || env.p.degDMin > 4 ||
        env.p.degCap + 1 < min env.p.d (env.p.fHi + 1)) = false ∨
      checkBuildTauIntCovers env.p = true)
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hb0 : deepBranchCount D v = 0) :
    onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
    (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome = true := by
  have hwf := initSliceEnv_wf hcache hinit
  have hExtra := initSliceEnv_extra_fields hinit
  have hpdEq : env.p.d = env.c.d := by rw [hwf.2.2.2.2.1]; exact hwf.2.2.2.2.2.2.2.2.1.symm
  have hfHiEq : env.p.fHi = env.c.fHi := by
    rw [hwf.2.2.2.2.1]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hDss0 : deepDssCount D v = 0 := by
    have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
    have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
    let k := siteDegree D v
    have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
    obtain ⟨u, F, hcyc⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k := k)
        D.normalizedCover hv_nb rfl
    have hdds0 : deepDdsCount D v = 0 := by
      have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
    have hverts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
      rw [(hcyc i).2,
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
          D.normalizedCover hv_nb (u i)).complete_faces, (hcyc i).1]
    have hstep : ∀ i : Fin k, (u i).val ∈ DeepSites D → (u (finRotate k i)).val ∈ DeepSites D := by
      intro i hi
      by_contra hnot
      have hne1 : v ≠ (u i).val := (u i).property.1
      have hmemDds : (F i).val ∈ ddsFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
          rw [hverts i]; ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hw, hwd⟩ => hw.elim Or.inl fun h => h.elim Or.inr fun h' => (hnot (h' ▸ hwd)).elim,
            fun hw => hw.elim (fun h => ⟨Or.inl h, h ▸ hv⟩) (fun h => ⟨Or.inr (Or.inl h), h ▸ hi⟩)⟩
        rw [heq, Finset.card_pair hne1]
      have hinc : (F i).val ∈ ddsFaces D ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v :=
        Finset.mem_inter.mpr ⟨hmemDds, by simp [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, hverts i]⟩
      have hpos : 0 < deepDdsCount D v := Finset.card_pos.mpr ⟨_, Finset.inter_comm (ddsFaces D) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v) ▸ hinc⟩
      omega
    have hu_eq_nbrs : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
      have hcard : (Finset.univ.image fun i : Fin k => (u i).val).card = k := by
        rw [Finset.card_image_of_injective _ (fun i j hij =>
          F.injective (by rw [(hcyc i).2, (hcyc j).2]; exact congrArg (fun x => (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hv_nb x).face) (Subtype.ext hij))), Finset.card_univ, Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact mem_neighbors.mpr (u i).property)
        (by rw [hcard]; exact le_rfl)
    have hDEx : ∃ i : Fin k, (u i).val ∈ DeepSites D := by
      have h1 := hDegPos v hv
      have hsplit := (deep_dss_run_n2_n3_on_cover D hv).2.1
      have hrPos : 0 < deepDddCount D v := by omega
      obtain ⟨f, hf⟩ := Finset.card_pos.mp hrPos
      have hfi := Finset.mem_inter.mp hf
      have hSubD : f.val ⊆ DeepSites D := by
        have h3 := D.face_card f; have hc : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hfi.2).2
        have hEq := Finset.eq_of_subset_of_card_le (s := f.val ∩ DeepSites D) (t := f.val)
          Finset.inter_subset_left (by rw [h3, hc])
        rw [← hEq]; exact Finset.inter_subset_right
      have hfv : v ∈ f.val := (Finset.mem_filter.mp hfi.1).2
      obtain ⟨w, hwf, hwn⟩ := Finset.exists_mem_ne (by rw [D.face_card f]; omega : 1 < f.val.card) v
      have hadj : VoronoiAdjacent D.center v w :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hwn.symm hfv hwf
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hu_eq_nbrs ▸ mem_neighbors.mpr hadj)
      exact ⟨i, hi ▸ hSubD hwf⟩
    obtain ⟨i0, hi0⟩ := hDEx
    have hAllD : ∀ i : Fin k, (u i).val ∈ DeepSites D := fun i => by
      have hiter : ∀ n : ℕ, (u ((finRotate k)^[n] i0)).val ∈ DeepSites D := fun n => by
        induction n with
        | zero => exact hi0
        | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
      let d := (i.val + k - i0.val) % k
      have hEq : (finRotate k)^[d] i0 = i := by
        apply Fin.ext
        rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
        have := i.isLt; have := i0.isLt
        change (i0.val + (i.val + k - i0.val) % k) % k = i.val
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + (i.val + k - i0.val) = i.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
      rw [← hEq]; exact hiter d
    have hEmpty : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D ∩ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hfi := Finset.mem_inter.mp hf
      have hfv := (Finset.mem_filter.mp hfi.2).2
      have hdC : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfi.1).2
      have hdEq : f.val ∩ DeepSites D = {v} := Finset.eq_of_subset_of_card_le (by intro w hw; rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hfv, hv⟩) (by simp [hdC]) |>.symm
      obtain ⟨s, hsf, hsv⟩ := Finset.exists_mem_ne (by rw [D.face_card f]; omega : 1 < f.val.card) v
      have hsNotD : s ∉ DeepSites D := fun hsd => hsv (Finset.mem_singleton.mp (hdEq ▸ Finset.mem_inter.mpr ⟨hsf, hsd⟩))
      have hadj : VoronoiAdjacent D.center v s :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hsv.symm hfv hsf
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hu_eq_nbrs ▸ mem_neighbors.mpr hadj)
      exact hsNotD (hi ▸ hAllD i)
    unfold deepDssCount; rw [Finset.inter_comm, hEmpty, Finset.card_empty]
  have hpart := (deep_dss_run_n2_n3_on_cover D hv).2.2.1
  have hrEq : deepDddCount D v = siteDegree D v := by omega
  have hr4 : 4 ≤ deepDddCount D v := by
    rw [hrEq]; exact interior_degree_ge_four D (DeepSites_subset_interior D hv)
  have hrLeF : deepDddCount D v ≤ env.p.fHi := by
    rw [hfHiEq]
    exact (Finset.card_le_card Finset.inter_subset_right).trans hMatch.f_le
  have hrLtD : deepDddCount D v < env.p.d := by
    have h1 := (deep_dss_run_n2_n3_on_cover D hv).2.1
    have h2 : deepDegree D v ≤ ((DeepSites D).erase v).card :=
      Finset.card_le_card fun w hw => Finset.mem_erase.mpr
        ⟨(mem_neighbors.mp (Finset.mem_inter.mp hw).1).1.symm, (Finset.mem_inter.mp hw).2⟩
    rw [Finset.card_erase_of_mem hv, DeepSites_card, hMatch.d_eq] at h2
    rw [hpdEq]; change deepDegree D v ≤ env.c.d - 1 at h2; omega
  have hVkEq : onlineDeepVKeyOf D env.p env.c.d v = capTau env.p.degCap (mkV1 tDi (deepDddCount D v)) := by
    unfold onlineDeepVKeyOf
    have hd2' : 2 ≤ env.c.d := hd2
    have hnot : ¬ (env.c.d = 1 ∨ 0 < deepBranchCount D v) := by omega
    simp only [hnot, ↓reduceIte]
  have hMem : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
    rw [hVkEq, hExtra.2.2.2.2.2.2.2.1]
    unfold tauAllOf
    rw [ite_eq_right (by simp [show env.p.d ≠ 1 by omega])]
    rw [Array.toList_append, List.mem_append]
    exact Or.inr (buildTauInt_mem_of_range env.p hr4 (by omega) hTauIntCov)
  exact ⟨hMem, buildIndexMap_getOpt_isSome (initSliceEnv_tauAllIdx_buildIndexMap hinit) hMem⟩

/-- On any `d = 1, a = 0` cover, every neighbor of the unique deep vertex is a shell site,
so `siteDegree D v ≤ env.c.K` unconditionally. -/
theorem d1_siteDegree_le_K (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hMatch : MatchesK4Family D cert)
    (hd1 : cert.d = 1) (ha0 : cert.a = 0) {v : Fin D.m} (hv : v ∈ DeepSites D) :
    siteDegree D v ≤ cert.K := by
  have hSub : neighbors D.center v ⊆ ShellSites D := by
    intro w hw
    have hadj := mem_neighbors.mp hw
    have hint := deep_neighbor_mem_interior D hv hadj
    rcases site_trichotomy D w with hB | hS | hD
    · obtain ⟨kB, hkB⟩ := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D w).mp hB
      exact ((mem_interiorSites_iff D w).mp hint (hkB ▸ D.boundary.owner_boundary kB)).elim
    · exact hS
    · have hcard1 : (DeepSites D).card = 1 := by rw [DeepSites_card, hMatch.d_eq, hd1]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hvx : v = x := Finset.mem_singleton.mp (hx ▸ hv)
      have hwx : w = x := Finset.mem_singleton.mp (hx ▸ hD)
      exact (hadj.1 (hvx.trans hwx.symm)).elim
  have hle := Finset.card_le_card hSub
  rw [ShellSites_card, hMatch.K_eq, ha0, Nat.add_zero] at hle
  exact hle

/-- **Reduced `K4A0FiniteCutoffs` Constructor**:
discharges `deg_bounds.2.2.2.2` unconditionally (via `deepBranchCount_zero_tauAll_and_idx_of_cover`),
`deg_bounds.1` when `degDMin ≤ 4`, `deg_bounds.2.2.1` when `degDMax = 0 ∨ degCap ≤ degDMax`,
`deg_bounds.2.2.2.1` when `d = 1 → degDMax = 0 ∧ K ≤ degCap`, `reg_ok` when `reg ≠ 0`,
`doublePocket_g_le` when `maxC2 = false` (and `maxMp = 0` from `gT, gM ≤ gMax`),
`fc6_weights_ok` when `factoredC6 ≠ 1 ∨ maxC2 = false`, and `intCore_domain` when
`useIntCore = false`. -/
theorem k4A0FiniteCutoffs_of_reduced
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha0 : env.c.a = 0)
    (hC2Zero : (materializeK4SliceCert env pi1 entries).maxC2 = false → CD.c2Count = 0)
    (hTauIntCov : (env.p.a == 1 || env.p.e1 > 0 || env.p.e2 > 0 || env.p.degDMin > 4 ||
        env.p.degCap + 1 < min env.p.d (env.p.fHi + 1)) = false ∨
      checkBuildTauIntCovers env.p = true)
    (hCoreG : ∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax)
    (hTipG : ∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True)
    (hReg : env.p.reg = 0 →
      (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
        | _ => True))
    (hDpG : (materializeK4SliceCert env pi1 entries).maxC2 = true → ∀ j : Fin CD.R,
      match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
      | _ => True)
    (hDegMin : 4 < env.p.degDMin → ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v)
    (hDegMax : 0 < env.p.degDMax → env.p.degDMax < env.p.degCap →
      ∀ v ∈ DeepSites D, min (siteDegree D v) env.p.degCap ≤ env.p.degDMax)
    (hD1Max : (materializeK4SliceCert env pi1 entries).d = 1 →
      (0 < env.p.degDMax ∨ env.p.degCap < env.c.K) →
      ∀ v ∈ DeepSites D, siteDegree D v ≤
        (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap))
    (hFc6 : env.p.factoredC6 = 1 → (materializeK4SliceCert env pi1 entries).maxC2 = true →
      ∀ j : Fin CD.R,
      match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
          let s1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j)
          let s2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
            ent.pRi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              ((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  (((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      | _ => True)
    (hIC : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.map env.faceSlotOf =
          (dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)) :
    K4A0FiniteCutoffs D (materializeK4SliceCert env pi1 entries) E env entries CD := by
  have hNoDp : (materializeK4SliceCert env pi1 entries).maxC2 = false →
      ∀ j : Fin CD.R, (CD.step j).isDoublePocket = false := by
    intro hmc j
    have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 :=
      CD.doublePocket_count_eq.trans (hC2Zero hmc)
    cases hb : (CD.step j).isDoublePocket with
    | false => rfl
    | true =>
      have hm : j ∈ (List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket :=
        List.mem_filter.mpr ⟨List.mem_finRange j, hb⟩
      have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length :=
        List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩
      omega
  refine {
    core_g_le := hCoreG
    reg_ok := fun hr => ⟨(hReg hr).1, fun j => by
      have h := (hReg hr).2 j; cases hst : CD.step j <;> rw [hst] at h <;> exact h⟩
    singlePocket_g_le := fun j => by
      have h := hTipG j; cases hst : CD.step j <;> rw [hst] at h <;> exact h
    doublePocket_g_le := fun j => by
      cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
      | false =>
        have hnd := hNoDp hmc j
        cases hst : CD.step j <;> simp [hst, K4CorridorStep.isDoublePocket] at hnd ⊢
      | true =>
        have hd := hDpG hmc j
        cases hst : CD.step j with
        | directSSO _ => trivial
        | singlePocket _ _ _ _ _ _ _ _ => trivial
        | doublePocket o sT sM gT gM d1 d2 f1 f2 f3 f4 f5 fanB =>
          rw [hst] at hd
          refine ⟨hd.1, hd.2.1, ?_⟩
          by_cases hm : env.p.maxMp > 0
          · simp only [hm, ↓reduceIte]; exact hd.2.2 hm
          · simp only [hm, ↓reduceIte]; omega
    deg_bounds := fun v hv => by
      refine ⟨?_, ?_, ?_, fun hd2 hb0 => ?_⟩
      · by_cases h4 : env.p.degDMin ≤ 4
        · exact h4.trans (interior_degree_ge_four D (DeepSites_subset_interior D hv))
        · exact hDegMin (by omega) v hv
      · intro hpos
        by_cases hle : env.p.degCap ≤ env.p.degDMax
        · exact (Nat.min_le_right _ _).trans hle
        · exact hDegMax hpos (by omega) v hv
      · intro hd1
        by_cases hcond : 0 < env.p.degDMax ∨ env.p.degCap < env.c.K
        · exact hD1Max hd1 hcond v hv
        · push Not at hcond
          have h0 : ¬ env.p.degDMax > 0 := by omega
          simp only [h0, ↓reduceIte]
          rw [Nat.min_eq_left hcond.2]
          exact d1_siteDegree_le_K D hMatch hd1 ha0 hv
      · have hDegPos : ∀ w ∈ DeepSites D, 1 ≤ deepDegree D w := by
          rcases CD.deep_euler with h1 | h2
          · omega
          · exact h2.2
        exact deepBranchCount_zero_tauAll_and_idx_of_cover hcache hinit D hMatch hd2 hDegPos hTauIntCov hv hb0
    fc6_weights_ok := fun hfc6 j => by
      cases hmc : (materializeK4SliceCert env pi1 entries).maxC2 with
      | false =>
        have hnd := hNoDp hmc j
        cases hst : CD.step j <;> simp [hst, K4CorridorStep.isDoublePocket] at hnd ⊢
      | true => have h := hFc6 hfc6 hmc j; cases hst : CD.step j <;> rw [hst] at h <;> exact h
    intCore_domain := fun hIc => by
      obtain ⟨r, e, h1, h2, h3, h4, h5, h6⟩ := hIC hIc
      exact ⟨r, e, h1, h2, h3, h4, List.Perm.of_eq h5, h6⟩
  }

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
