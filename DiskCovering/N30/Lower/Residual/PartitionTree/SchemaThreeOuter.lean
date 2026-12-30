module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
public import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
meta import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore

/-!
Generic Schema-3 Outer-Ring Builder (`SkelS3CoreAlign → SkelS3CoverAlign(E3)`) for ALL
`d ∈ {2, 3, 4, 5}`, `cSS ∈ {0, 1}`, `modeId ∈ {0, 1, 4, 5}`, `isZMode ∈ {false, true}`,
`mirror ∈ {false, true}`, plus unconditional `d ∈ {2, 3}` closure across all `29/29`
bundles / `145/145` distinct skeletons of `DPPart00..07`.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent touch_iff)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (SimpleCycle finRotate_val)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3 (V301 decodePartitionTreeBundle)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 SkelMetaS3 DPBundleS3 DPLeafS3 DPTableRefS3 BndTableS3
   mkSkelMetaS3 statesS3 statesForModeS3 nextStatesS3
   compileConstraintsS3 decodeSkelBankS3 decodeDPBundleS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount interior_degree_ge_four adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites pureShellSites deepShellSites
   singlePocketCount doublePocketCount attachedLeafCount oooBoundaryEdges
   siteDegree fanDegree deepDegree shellNeighborDegree boundaryEdgeFace boundaryEdgeApex
   boundaryEdgeApex_mem_boundary_or_shell boundaryEdgeFace_val
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   shell_union_deep_eq_interior site_trichotomy deep_site_degree_split seven_le_boundary)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData centralFaces centralFaces_card_eq ssoFaces sooFacesClean
   clean_face_partition centralPatch_size_eq_shellCount dihedralShellIdx ownerStep_val
   outsideFace_directedEdges boundaryEdgeFace_directedEdges shellRing supIdx)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier (SkelMeta wordInObligation)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deepRingEdges DeepRingStarData deepRingEdges_star_data
   deepRingEdges_balanced_nonempty deepRingEdges_cycle_covers_all deep_euler_of_connected)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deep_edge_face_double_count)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal (ofNKDomainSpec ofNKLeafObligation)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves (NKK2MemoSound)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction (canonicalDihedralWord_getD)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch (rotateWordLeft rotateWordLeft_length rotateWordLeft_getD)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract (sssFaces deepRing_clean_props)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf prev_next_mod add_mod_sub_cancel
   cRing_shell cRing_inj cRing_surj posTri_of_dir sso_dir_eq clean_outer_step
   clean_bnd_partition fanDeg_lt_B owner_next_eq_step owner_ne_next ownerStep_zero_eq)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
  (rotFin rotFin_finRotate rotatePatch optReflectCover)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
  (FaceEmitS3 BndEmitS3 dddFaceEmits sddFaceEmits nodeIntEmits transEmits earCoreEmits
   SkelS3EdgeSpec SkelS3CoverAlign checkK3Schema3Bundle_engine0_excluded_of_align)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
  (skelS3AbstractEdges checkSkelS3WF SkelS3CoverAlignE3 SkelS3CoreAlign
   skelS3CoverAlign_mirror_of_reflect skelS3CoverAlignE3_mirror_of_reflect
   checkK3Schema3BundleFixedWithMemo checkK3Schema3BundleFixed_engine3_excluded_of_align)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Transition-Link Consistency, `checkSkelS3WF` Extractors & Pure-Shell Fan Bound -/

/-- Right-side boundary vertex role `oR` emitted by `transEmits` at step `t`. -/
def oRStep (m : SkelMetaS3) (p : Nat) (sc sn : Nat × Nat) : V301 :=
  if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
  else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
  else m.o4 p (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)

/-- Left-side boundary vertex role `oL` emitted by `transEmits` at step `t` when `sc.1 = 1`. -/
def oLStep (m : SkelMetaS3) (isZMode : Bool) (pPrev : Nat) (sc : Nat × Nat) : V301 :=
  if !isZMode then m.o4 pPrev (Int.ofNat sc.2) 0
  else if m.modeId == 4 then (if sc.2 ≤ 1 then m.o4 pPrev (Int.ofNat sc.2) 0 else m.oWide 0 0)
  else (if sc.2 ≤ 1 then m.o4 pPrev (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)

/-- Intermediate `o3` fan vertex role at position `p`, fan degree `g ≥ 2`, index `r ∈ [1, g - 1]`. -/
def o3MidStep (m : SkelMetaS3) (p g r : Nat) : V301 :=
  m.o3 p (if r - 1 > 0 then 1 else 0) (if r - 1 < g - 2 then 1 else 0)

theorem mem_statesS3_cases {isZMode : Bool} {gMax : Nat} {s : Nat × Nat}
    (hs : s ∈ statesS3 isZMode gMax) :
    (isZMode = false ∧ ((s = (1, 0) ∨ s = (1, 1)) ∨ (2 ≤ s.1 ∧ s.2 = 0))) ∨
    (isZMode = true ∧ ((s.1 = 0 ∧ s.2 < 4) ∨ (s.1 = 1 ∧ s.2 < 4) ∨ (2 ≤ s.1 ∧ s.2 = 0))) := by
  unfold statesS3 at hs
  cases isZMode with
  | false =>
    left; refine ⟨rfl, ?_⟩
    simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range] at hs
    rcases hs with h | ⟨k, _, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, rfl⟩
  | true =>
    right; refine ⟨rfl, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_range] at hs
    rcases hs with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨k, _, rfl⟩
    · exact Or.inl ⟨rfl, hc⟩
    · exact Or.inr (Or.inl ⟨rfl, hc⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

theorem mem_statesForModeS3_cases {isZMode : Bool} {modeId gMax : Nat} {s : Nat × Nat}
    (hs : s ∈ statesForModeS3 isZMode modeId gMax) :
    (modeId = 4 ∧ (s = (0, 0) ∨ s = (1, 0) ∨ s = (1, 1) ∨ s = (1, 2) ∨ (2 ≤ s.1 ∧ s.2 = 0))) ∨
    (modeId ≠ 4 ∧ s ∈ statesS3 isZMode gMax) := by
  unfold statesForModeS3 at hs
  by_cases hm : modeId = 4
  · left; refine ⟨hm, ?_⟩
    simp only [hm, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range] at hs
    rcases hs with h | ⟨k, _, rfl⟩
    · rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))
  · right; refine ⟨hm, ?_⟩
    simpa only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte] using hs

theorem schema3_oL_eq_prev_oR {m : SkelMetaS3} {isZMode : Bool} {gMax p : Nat}
    {sc sn : Nat × Nat} (hModeNo4 : isZMode = false → m.modeId ≠ 4)
    (hSc : sc ∈ statesForModeS3 isZMode m.modeId gMax)
    (hNxt : sn ∈ nextStatesS3 isZMode m.modeId gMax sc)
    (hSn1 : sn.1 = 1) :
    oLStep m isZMode p sn = oRStep m p sc sn := by
  rcases sc with ⟨gi, ti⟩; rcases sn with ⟨gn, tn⟩
  dsimp only at hSn1; subst hSn1
  unfold nextStatesS3 at hNxt; unfold oLStep oRStep
  cases hz : isZMode with
  | false =>
    rw [hz] at hSc hNxt
    simp only [Bool.not_false, ↓reduceIte, List.mem_filter, beq_iff_eq] at hNxt
    have hTn : tn = if gi == 1 then 0 else 1 := by
      have h := hNxt.2; by_cases h1 : gi = 1 <;> simp [h1] at h ⊢ <;> exact h
    rcases mem_statesForModeS3_cases hSc with ⟨hm4, _⟩ | ⟨_, hs⟩
    · exact absurd hm4 (hModeNo4 hz)
    · rcases mem_statesS3_cases hs with ⟨_, hC⟩ | ⟨hBad, _⟩
      · have hGiPos : gi ≠ 0 := by
          rcases hC with (h | h) | ⟨h, _⟩
          · cases h; decide
          · cases h; decide
          · omega
        simp only [Bool.not_false, ↓reduceIte, beq_false_of_ne hGiPos,
          show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, hTn]
        by_cases h1 : gi = 1
        · subst h1; simp
        · have hG2 : gi ≥ 2 := by
            rcases hC with (h | h) | ⟨h, _⟩
            · cases h; exact absurd rfl h1
            · cases h; exact absurd rfl h1
            · exact h
          simp [h1, hG2]
      · cases hBad
  | true =>
    rw [hz] at hSc hNxt
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNxt ⊢
    by_cases hm4 : m.modeId = 4
    · simp only [hm4, beq_self_eq_true, ↓reduceIte] at hNxt ⊢
      by_cases h0 : gi = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, List.mem_range] at hNxt
        rcases hNxt with (h | h) | ⟨k, _, h⟩
        · cases h
        · cases h; simp [SkelMetaS3.oWide, hm4]
        · injection h with h1; omega
      · by_cases h1 : gi = 1
        · subst h1
          simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
            ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hNxt
          rcases hNxt with (h | h) | ⟨k, _, h⟩
          · cases h
          · cases h; simp
          · injection h with h1; omega
        · simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hNxt
          rcases hNxt with (h | h) | ⟨k, _, h⟩
          · cases h
          · cases h
            have hG2 : gi ≥ 2 := by
              rcases mem_statesForModeS3_cases hSc with ⟨_, h4⟩ | ⟨hmne, _⟩
              · rcases h4 with h' | h' | h' | h' | ⟨h', _⟩
                · cases h'; exact absurd rfl h0
                · cases h'; exact absurd rfl h1
                · cases h'; exact absurd rfl h1
                · cases h'; exact absurd rfl h1
                · exact h'
              · exact absurd hm4 hmne
            simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
              show ((1 : Nat) == 0) = false from rfl, hG2]
            rfl
          · injection h with h1; omega
    · simp only [beq_false_of_ne hm4, Bool.false_eq_true, ↓reduceIte] at hNxt ⊢
      by_cases h0 : gi = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_filter, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNxt
        rcases hNxt.2 with (⟨hBad, _⟩ | ⟨hN3, hTn⟩) | ⟨hBad, _⟩
        · omega
        · have hTi : ti < 4 := by
            rcases mem_statesForModeS3_cases hSc with ⟨hm', _⟩ | ⟨_, hs⟩
            · exact absurd hm' hm4
            · rcases mem_statesS3_cases hs with ⟨hb, _⟩ | ⟨_, h'⟩
              · cases hb
              · rcases h' with ⟨_, ht⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
                · exact ht
                · omega
                · omega
          have hP3 : ((ti >>> 1) &&& 1) ≤ 1 := by
            have : ti = 0 ∨ ti = 1 ∨ ti = 2 ∨ ti = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> decide
          have hTnGe : ¬(2 + ((ti >>> 1) &&& 1) ≤ 1) := by omega
          simp only [hTn, hTnGe, ↓reduceIte, show 2 + ((ti >>> 1) &&& 1) - 2 = (ti >>> 1) &&& 1 by omega]
          rw [hN3.2]; rfl
        · omega
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNxt
        rcases hNxt.2 with (⟨hBad, _⟩ | hTn) | ⟨hBad, _⟩
        · omega
        · have hLe1 : (if gi ≥ 2 then 1 else 0) ≤ 1 := by by_cases h2 : gi ≥ 2 <;> simp [h2]
          have hTnEq : tn = if gi ≥ 2 then 1 else 0 := by
            by_cases h2 : gi ≥ 2 <;> simp only [h2, ↓reduceIte] at hTn ⊢
            · exact hTn.2
            · exact hTn.2
          simp only [hTnEq, hLe1, ↓reduceIte, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true]
          by_cases h2 : gi ≥ 2 <;> simp [h2, h0]
        · omega

theorem schema3_oR_eq_next_of_g0 {m : SkelMetaS3} {isZMode : Bool} {gMax p pN : Nat}
    {sc sn s2 : Nat × Nat}
    (hNxt : sn ∈ nextStatesS3 isZMode m.modeId gMax sc)
    (hSn0 : sn.1 = 0) :
    oRStep m pN sn s2 = oRStep m p sc sn := by
  rcases sc with ⟨gi, ti⟩; rcases sn with ⟨gn, tn⟩; rcases s2 with ⟨g2, t2⟩
  dsimp only at hSn0; subst hSn0
  unfold oRStep
  by_cases h0 : gi = 0
  · subst h0
    unfold nextStatesS3 at hNxt
    cases hz : isZMode with
    | false =>
      rw [hz] at hNxt
      simp only [Bool.not_false, ↓reduceIte, List.mem_filter] at hNxt
      rcases mem_statesS3_cases hNxt.1 with ⟨_, (h | h) | ⟨h, _⟩⟩ | ⟨hb, _⟩ <;>
        [cases h; cases h; omega; cases hb]
    | true =>
      rw [hz] at hNxt
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNxt
      by_cases hm4 : m.modeId = 4
      · simp [SkelMetaS3.oWide, hm4]
      · simp only [beq_false_of_ne hm4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hNxt
        rcases hNxt.2 with (⟨_, hEq⟩ | ⟨hB, _⟩) | ⟨hB, _⟩
        · simp [hEq]
        · omega
        · omega
  · simp [beq_false_of_ne h0]

theorem statesForModeS3_fst_pos {isZMode : Bool} {modeId gMax : Nat} {s : Nat × Nat}
    (hz : isZMode = false) (hm : modeId ≠ 4) (hs : s ∈ statesForModeS3 isZMode modeId gMax) :
    1 ≤ s.1 := by
  rcases mem_statesForModeS3_cases hs with ⟨h, _⟩ | ⟨_, h'⟩
  · exact absurd h hm
  · rcases mem_statesS3_cases (hz ▸ h') with ⟨_, (h | h) | ⟨h, _⟩⟩ | ⟨hb, _⟩
    · subst h; omega
    · subst h; omega
    · omega
    · cases hb

theorem exists_pos_after_cyc {K : Nat} (hK : 0 < K) (w : List Nat)
    (hLen : w.length = K) (hSum : 0 < w.sum) (start : Nat) :
    ∃ d < K, 0 < w.getD ((start + d) % K) 0 ∧
      ∀ j < d, w.getD ((start + j) % K) 0 = 0 := by
  have hEx : ∃ d < K, 0 < w.getD ((start + d) % K) 0 := by
    by_contra hAll; push Not at hAll
    have hZero : ∀ p < K, w.getD p 0 = 0 := fun p hp => by
      let d := (p + K - start % K) % K
      have hd : d < K := Nat.mod_lt _ hK
      have hMod : (start + d) % K = p := by
        dsimp only [d]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod start]
        have hs : start % K < K := Nat.mod_lt _ hK
        rw [show start % K + (p + K - start % K) = p + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      have := hAll d hd; rw [hMod] at this; omega
    have hS0 : w.sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := hZero i (hLen ▸ hi)
      simpa [List.getD, List.getElem?_eq_getElem hi] using this
    omega
  refine ⟨Nat.find hEx, (Nat.find_spec hEx).1, (Nat.find_spec hEx).2, fun j hj => ?_⟩
  have hMin := Nat.find_min hEx hj
  by_contra hne; exact hMin ⟨lt_trans hj (Nat.find_spec hEx).1, Nat.pos_of_ne_zero hne⟩

/-- Every clean pure-shell vertex (`interiorNeighborCount D s = 2`) has `fanDegree D s ≥ 1`. -/
theorem earFm_fanDeg_pos_of_hShell2 (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) (sh : Nat)
    (t : Fin K) (h2 : interiorNeighborCount D (cRing D hT ha0 hK sh t) = 2) :
    1 ≤ fanDegree D (cRing D hT ha0 hK sh t) := by
  by_contra h0
  have hZ : fanDegree D (cRing D hT ha0 hK sh t) = 0 := by omega
  set s := cRing D hT ha0 hK sh t
  have hS : s ∈ ShellSites D := cRing_shell D hT ha0 hK sh t
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hK2 : 2 ≤ K := by
    have := (cPatch D hT ha0).size_ge_three
    have := centralPatch_size_eq_shellCount (cPatch D hT ha0); omega
  have hDeg4 : 4 ≤ (neighbors D.center s).card := interior_degree_ge_four D (ShellSites_subset_interior D hS)
  have hBPrev : cBOf D hT ha0 hK sh ((t.val + K - 1) % K) = cBOf D hT ha0 hK sh t.val := by
    have := (clean_outer_step D hT ha0 hClean hK sh t).1
    rw [hZ, ownerStep_zero_eq] at this; exact this
  have hSub : neighbors D.center s ⊆
      (neighbors D.center s ∩ D.interiorSites) ∪ {D.boundary.owner (cBOf D hT ha0 hK sh t.val)} := by
    intro v hv
    by_cases hvI : v ∈ D.interiorSites
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvI⟩)
    · apply Finset.mem_union_right; rw [Finset.mem_singleton]
      have hvB : v ∈ BoundarySites D := by
        rcases site_trichotomy D v with hb | hs' | hd'
        · exact hb
        · exact absurd (ShellSites_subset_interior D hs') hvI
        · exact absurd (DeepSites_subset_interior D hd') hvI
      have hadj := mem_neighbors.mp hv
      let e := edgeOfAdjacent hadj
      obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half e
      have htc := (touch_iff f e).mpr ⟨hf1, hf2⟩
      have hsF : s ∈ f.val := htc (by simp [e, edgeOfAdjacent])
      have hvF : v ∈ f.val := htc (by simp [e, edgeOfAdjacent])
      have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
      have hfMem : f ∈ centralFaces D ∪ ssoFaces (cPatch D hT ha0) ∪ sooFacesClean D := by
        rw [hPart.2.2.2]; exact Finset.mem_univ f
      rcases Finset.mem_union.mp hfMem with h12 | h3
      · rcases Finset.mem_union.mp h12 with hC | hSSO
        · exact absurd ((Finset.mem_filter.mp hC).2 hvF) hvI
        · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hSSO
          have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
          let j : Fin K := ⟨(idxP.val + K - sh % K) % K, Nat.mod_lt _ hKPos⟩
          have hIdx : (dihedralShellIdx hKPos sh false j).cast hSz.symm = idxP := by
            apply Fin.ext; dsimp [dihedralShellIdx, j]
            have hs' : sh % K < K := Nat.mod_lt _ hKPos
            have hsd : sh - sh % K = K * (sh / K) := by have := Nat.div_add_mod sh K; omega
            have hModLe : sh % K ≤ sh := Nat.mod_le sh K
            rw [Nat.add_mod_mod, show sh + (idxP.val + K - sh % K) = idxP.val + (sh - sh % K) + K by omega,
              Nat.add_mod_right, hsd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hSz ▸ idxP.isLt)]
          have hD := sso_dir_eq D hT ha0 hK sh j; dsimp only at hD; rw [hIdx] at hD
          obtain ⟨_, _, _, _, _, _, _, _, _, hV⟩ := posTri_of_dir D hD
          rw [hV] at hsF hvF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsF hvF
          have hvEq : v = D.boundary.owner (cBOf D hT ha0 hK sh j.val) := by
            rcases hvF with h | h | h
            · exact absurd (ShellSites_subset_interior D (h ▸ cRing_shell D hT ha0 hK sh _)) hvI
            · exact absurd (ShellSites_subset_interior D (h ▸ cRing_shell D hT ha0 hK sh _)) hvI
            · exact h
          rcases hsF with h | h | h
          · have hj1 : (j.val + 1) % K = t.val := congrArg Fin.val (cRing_inj D hT ha0 hK sh h.symm)
            have hjm : j.val = (t.val + K - 1) % K := by
              have hP : ((j.val + 1) % K + K - 1) % K = j.val := by
                by_cases c : j.val + 1 < K
                · rw [Nat.mod_eq_of_lt c, show j.val + 1 + K - 1 = j.val + K by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                · rw [show j.val + 1 = K by omega, Nat.mod_self, Nat.zero_add,
                      Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega
              rw [hj1] at hP; exact hP.symm
            rw [hvEq, hjm, hBPrev]
          · have hjt : j.val = t.val := congrArg Fin.val (cRing_inj D hT ha0 hK sh h.symm)
            rw [hvEq, hjt]
          · exfalso
            have hb : s ∈ BoundarySites D := by rw [h]; exact D.boundary.owner_boundary _
            exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hS
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
        have hAp : boundaryEdgeApex D k = s := by
          rw [boundaryEdgeFace_val D k] at hsF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsF
          rcases hsF with h | h | h
          · exact absurd (h ▸ D.boundary.owner_boundary _) (Finset.disjoint_left.mp (disjoint_boundary_shell D) · hS)
          · exact absurd (h ▸ D.boundary.owner_boundary _) (Finset.disjoint_left.mp (disjoint_boundary_shell D) · hS)
          · exact h.symm
        have hPos : 0 < fanDegree D s :=
          Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hAp⟩⟩
        omega
  have hLe := Finset.card_le_card hSub
  have hU := Finset.card_union_le (neighbors D.center s ∩ D.interiorSites)
    {D.boundary.owner (cBOf D hT ha0 hK sh t.val)}
  rw [Finset.card_singleton] at hU
  change (neighbors D.center s ∩ D.interiorSites).card = 2 at h2
  omega

/-- Clean structural consequences of `checkSkelS3WF sk = true`. -/
structure SkelS3WFProps (sk : SkelS3) : Prop where
  hK3 : 3 ≤ sk.K
  hd2 : 2 ≤ sk.d
  hd5 : sk.d ≤ 5
  hCSS1 : sk.cSS ≤ 1
  hI2fSz : sk.i2f.size = sk.Kp
  hHSz : sk.hShell.size = sk.K
  hDegSz : sk.degD.size = sk.d
  hPtSz : sk.portType.size = sk.K
  hDssDSz : sk.dssDeep.size = sk.Kp
  hDssLSz : sk.dssLeftIsSdd.size = sk.Kp
  hDssRSz : sk.dssRightIsSdd.size = sk.Kp
  hSddSz : sk.sddEdgeNbrs.size = sk.K
  hEuler : sk.dddEdgeNbrs.size + (sk.sddEdgeNbrs.toList.map (·.size)).sum + sk.Kp + sk.ears.size =
    2 * sk.d + sk.K - 2
  hDDD_lt : ∀ x ∈ sk.dddEdgeNbrs.toList, x.1 < sk.d ∧ x.2.1 < sk.d ∧ x.2.2.1 < sk.d ∧
    x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.1 ∧
    (x.2.2.2.1 = 1 ∨ x.2.2.2.1 = 3) ∧ (x.2.2.2.2.1 = 1 ∨ x.2.2.2.2.1 = 3) ∧
    (x.2.2.2.2.2 = 1 ∨ x.2.2.2.2.2 = 3)
  hSDD_lt : ∀ i < sk.K, ∀ x ∈ (sk.sddEdgeNbrs.getD i #[]).toList,
    x.1 < sk.d ∧ x.2.1 < sk.d ∧ x.1 ≠ x.2.1 ∧
    (x.2.2.1 = 1 ∨ x.2.2.1 = 3) ∧ (x.2.2.2.1 = 2 ∨ x.2.2.2.1 = 3) ∧
    (x.2.2.2.2 = 2 ∨ x.2.2.2.2 = 3)
  hDSS_lt : ∀ u < sk.Kp, sk.dssDeep.getD u 0 < sk.d
  hCSS0 : sk.cSS = 0 → sk.ears.size = 0 ∧ sk.Kp = sk.K ∧ sk.i2f.toList = List.range sk.K
  hCSS1_ear : sk.cSS = 1 → ∃ rep fm,
    sk.ears.toList = [(rep, fm)] ∧ sk.Kp + 1 = sk.K ∧ rep < sk.Kp ∧
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % sk.Kp) 0
    fm = (fu + 1) % sk.K ∧ fv = (fu + 2) % sk.K ∧
    sk.i2f.toList = (List.range sk.K).filter (· != fm) ∧ sk.hShell.getD fm 0 = 2
  hPair : ∀ e ∈ skelS3AbstractEdges sk,
    let shellCycleEs := (List.range sk.K).map fun i =>
      let ftO := if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
        let fu := sk.i2f.getD r 0; i == fu || i == fm) then 6 else 2
      ((i + 1) % sk.K, i, 5, ftO, (0 : Int))
    if e.2.2.2.1 == 5 then (e.2.1, e.1, 5, e.2.2.1, (0 : Int)) ∈ shellCycleEs
    else (e.2.1, e.1, e.2.2.2.1, e.2.2.1, -e.2.2.2.2) ∈ skelS3AbstractEdges sk ++ shellCycleEs

theorem skelS3WFProps_of_check {sk : SkelS3} (h : checkSkelS3WF sk = true) : SkelS3WFProps sk := by
  unfold checkSkelS3WF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hHdr, hEar⟩, hEul⟩, hDDD⟩, hSDD⟩, hDSS⟩, hPair⟩ := h
  simp only [beq_iff_eq, decide_eq_true_eq] at hHdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK3, hd2⟩, hd5⟩, hc1⟩, hI2f⟩, hHSz⟩, hDegSz⟩, hPtSz⟩, _⟩, hDSz⟩, hLSz⟩, hRSz⟩, hSSz⟩ := hHdr
  refine ⟨hK3, hd2, hd5, hc1, hI2f, hHSz, hDegSz, hPtSz, hDSz, hLSz, hRSz, hSSz,
    beq_iff_eq.mp hEul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have ha := (Array.all_eq_true.mp hDDD) j (by simpa using hj)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ha
    exact ⟨ha.1.1.1.1.1.1.1.1, ha.1.1.1.1.1.1.1.2, ha.1.1.1.1.1.1.2,
      ha.1.1.1.1.1.2, ha.1.1.1.1.2, ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩
  · intro i hi x hx
    have hiS : i < sk.sddEdgeNbrs.size := hSSz.symm ▸ hi
    have hRow := (Array.all_eq_true.mp hSDD) i hiS
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjS : j < (sk.sddEdgeNbrs.getD i #[]).size := by simpa using hj
    have hx' := (Array.all_eq_true.mp hRow) j (by simpa [Array.getD, hiS] using hjS)
    have hEq : (sk.sddEdgeNbrs.getD i #[]).toList[j]'hj = sk.sddEdgeNbrs[i][j]'(by simpa [Array.getD, hiS] using hjS) := by
      simp [Array.getD, hiS]
    rw [hEq]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hx'
    exact ⟨hx'.1.1.1.1.1, hx'.1.1.1.1.2, hx'.1.1.1.2, hx'.1.1.2, hx'.1.2, hx'.2⟩
  · intro u hu
    have huS : u < sk.dssDeep.size := hDSz.symm ▸ hu
    have hAt := (Array.all_eq_true.mp hDSS) u huS
    simpa [Array.getD, huS] using of_decide_eq_true hAt
  · intro h0
    simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hEar
    exact ⟨hEar.1.1, hEar.1.2, hEar.2⟩
  · intro h1
    simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hEar
    generalize hEL : sk.ears.toList = el at hEar
    cases el with
    | nil => simp at hEar
    | cons hd tl =>
      cases tl with
      | cons _ _ => simp at hEar
      | nil =>
        rcases hd with ⟨rep, fm⟩; dsimp only at hEar
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEar
        refine ⟨rep, fm, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto
  · intro e he
    have hAt := List.all_eq_true.mp hPair e he
    dsimp only at hAt ⊢
    by_cases h5 : e.2.2.2.1 = 5
    · rw [h5] at hAt ⊢; simpa only [beq_self_eq_true, ↓reduceIte, List.contains_iff_mem, Bool.and_eq_true] using hAt
    · rw [show (e.2.2.2.1 == 5) = false from beq_false_of_ne h5] at hAt ⊢
      simpa only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem, Bool.and_eq_true] using hAt

/-- Exact `m.dssAtFull` bijection for `cSS = 1` (`modeId ∈ {4, 5}`). -/
theorem dssAtFull_ear_spec {sk : SkelS3} {modeId : Nat}
    (hWF : checkSkelS3WF sk = true) (hCSS1 : sk.cSS = 1) (hMode : modeId = 4 ∨ modeId = 5) :
    let m := mkSkelMetaS3 sk modeId
    (∀ u < sk.Kp, m.dssAtFull.getD (sk.i2f.getD u 0) none = some u) ∧
    m.dssAtFull.getD m.fm none = none ∧
    (∀ i < sk.K, i ≠ m.fm → ∃ u < sk.Kp, sk.i2f.getD u 0 = i ∧ m.dssAtFull.getD i none = some u) ∧
    (∀ u < sk.Kp, u ≠ m.rep → sk.i2f.getD ((u + 1) % sk.Kp) 0 = (sk.i2f.getD u 0 + 1) % sk.K) ∧
    (m.fu = sk.i2f.getD m.rep 0 ∧ m.fm = (m.fu + 1) % sk.K ∧ m.fv = (m.fu + 2) % sk.K ∧
     m.fv = sk.i2f.getD ((m.rep + 1) % sk.Kp) 0 ∧ m.rep < sk.Kp ∧ m.fu < sk.K ∧ m.fm < sk.K) := by
  intro m
  have P := skelS3WFProps_of_check hWF
  obtain ⟨rep, fm, hEL, hKp1, hRepLt, hFmEq, hFvEq, hI2fEq, _⟩ := P.hCSS1_ear hCSS1
  have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hMode with rfl | rfl <;> rfl
  have hRepM : m.rep = rep ∧ m.fu = sk.i2f.getD rep 0 ∧ m.fm = fm ∧
      m.fv = sk.i2f.getD ((rep + 1) % sk.Kp) 0 := by
    dsimp only [m]; unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
    have h0 : sk.ears[0]? = some (rep, fm) := by
      have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
      simpa [Array.getElem?_toList] using this
    rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hI2fND : sk.i2f.toList.Nodup := by rw [hI2fEq]; exact List.nodup_range.filter _
  have hI2fInj : ∀ u1 u2, u1 < sk.Kp → u2 < sk.Kp → sk.i2f.getD u1 0 = sk.i2f.getD u2 0 → u1 = u2 := by
    intro u1 u2 h1 h2 heq
    have h1' : u1 < sk.i2f.size := P.hI2fSz.symm ▸ h1
    have h2' : u2 < sk.i2f.size := P.hI2fSz.symm ▸ h2
    have hL1 : sk.i2f.toList[u1]'(by simpa using h1') = sk.i2f.getD u1 0 := by simp [Array.getD, h1']
    have hL2 : sk.i2f.toList[u2]'(by simpa using h2') = sk.i2f.getD u2 0 := by simp [Array.getD, h2']
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hI2fND)
      (a₁ := ⟨u1, by simpa using h1'⟩) (a₂ := ⟨u2, by simpa using h2'⟩) (hL1.trans (heq.trans hL2.symm)))
  have hI2fMem : ∀ u < sk.Kp, sk.i2f.getD u 0 < sk.K ∧ sk.i2f.getD u 0 ≠ fm := by
    intro u hu
    have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
    have hm : sk.i2f.getD u 0 ∈ (List.range sk.K).filter (· != fm) := by
      rw [← hI2fEq, show sk.i2f.getD u 0 = sk.i2f[u]'hu' by simp [Array.getD, hu']]
      exact List.getElem_mem _
    simp only [List.mem_filter, List.mem_range, bne_iff_ne] at hm; exact hm
  have hFmLt : fm < sk.K := hFmEq ▸ Nat.mod_lt _ (by have := P.hK3; omega)
  have hI2fAt : ∀ u < sk.Kp, sk.i2f.getD u 0 = if u < fm then u else u + 1 := by
    have hFilt : (List.range sk.K).filter (· != fm) =
        List.range fm ++ (List.range (sk.K - fm - 1)).map (fun k => fm + 1 + k) := by
      have hSp : List.range sk.K = List.range fm ++ [fm] ++ (List.range (sk.K - fm - 1)).map (fun k => fm + 1 + k) := by
        apply List.ext_getElem (by simp; omega)
        intro i h1 h2
        rw [List.getElem_range]
        by_cases c1 : i < fm
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [c1]), List.getElem_range]
        · by_cases c2 : i = fm
          · subst c2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
            simp only [List.length_append, List.length_range, List.length_singleton]; omega
      rw [hSp, List.filter_append, List.filter_append]
      have hf1 : (List.range fm).filter (· != fm) = List.range fm :=
        List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr (ne_of_lt (List.mem_range.mp hx))
      have hf2 : [fm].filter (· != fm) = [] := by simp
      have hf3 : ((List.range (sk.K - fm - 1)).map (fun k => fm + 1 + k)).filter (· != fm) =
          (List.range (sk.K - fm - 1)).map (fun k => fm + 1 + k) :=
        List.filter_eq_self.mpr fun x hx => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact bne_iff_ne.mpr (by omega)
      rw [hf1, hf2, hf3]; simp
    intro u hu
    have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
    have hEq := congrArg (fun L => L.getD u 0) (hI2fEq.trans hFilt)
    have hL : sk.i2f.toList.getD u 0 = sk.i2f.getD u 0 := by simp [List.getD, Array.getD, hu']
    rw [hL] at hEq; rw [hEq]
    by_cases hlt : u < fm
    · simp [List.getD, List.getElem?_append_left (show u < (List.range fm).length by simpa using hlt), hlt]
    · simp only [hlt, ↓reduceIte, List.getD,
        List.getElem?_append_right (show (List.range fm).length ≤ u by simpa using Nat.le_of_not_lt hlt),
        List.length_range, List.getElem?_map,
        List.getElem?_range (show u - fm < sk.K - fm - 1 by omega), Option.map_some, Option.getD_some]
      omega
  have hFoldEq : m.dssAtFull = (List.range sk.Kp).foldl
      (fun (acc : Array (Option Nat)) u => acc.set! (sk.i2f.getD u 0) (some u))
      (Array.replicate sk.K none) := by
    dsimp only [m]; unfold mkSkelMetaS3; simp [hIsE]
  have hFoldGet : ∀ (L : List Nat) (acc : Array (Option Nat)) (i : Nat),
      L.Nodup → (∀ u ∈ L, u < sk.Kp) → acc.size = sk.K → i < sk.K →
      (L.foldl (fun (a : Array (Option Nat)) u => a.set! (sk.i2f.getD u 0) (some u)) acc).size = sk.K ∧
      (L.foldl (fun (a : Array (Option Nat)) u => a.set! (sk.i2f.getD u 0) (some u)) acc).getD i none =
        match L.find? (fun u => sk.i2f.getD u 0 == i) with
        | some u => some u
        | none => acc.getD i none := by
    intro L; induction L with
    | nil => intro acc _ _ _ hsz _; exact ⟨hsz, rfl⟩
    | cons u rest ih =>
      intro acc i hnd hLt hsz hi
      rw [List.nodup_cons] at hnd
      have huLt : u < sk.Kp := hLt u List.mem_cons_self
      have hRestLt : ∀ u' ∈ rest, u' < sk.Kp := fun u' hu' => hLt u' (List.mem_cons_of_mem _ hu')
      have hSetSz : (acc.set! (sk.i2f.getD u 0) (some u)).size = sk.K := by
        simp only [Array.set!, Array.setIfInBounds]
        split_ifs
        · rw [Array.size_set]; exact hsz
        · exact hsz
      simp only [List.foldl_cons]
      have hRec := ih _ i hnd.2 hRestLt hSetSz hi
      refine ⟨hRec.1, ?_⟩; rw [hRec.2]
      by_cases hHit : sk.i2f.getD u 0 = i
      · simp only [List.find?_cons, beq_iff_eq.mpr hHit]
        have hNoRest : rest.find? (fun u' => sk.i2f.getD u' 0 == i) = none := by
          apply List.find?_eq_none.mpr; intro u' hu' heq
          have huEq := hI2fInj u' u (hRestLt u' hu') huLt ((beq_iff_eq.mp heq).trans hHit.symm)
          exact hnd.1 (huEq ▸ hu')
        rw [hNoRest, hHit]
        have hIn : i < acc.size := hsz.symm ▸ hi
        simp [Array.set!, Array.setIfInBounds, Array.getD, hIn]
      · simp only [List.find?_cons, beq_false_of_ne hHit]
        cases rest.find? (fun u' => sk.i2f.getD u' 0 == i) with
        | some u' => rfl
        | none =>
          simp only [Array.set!, Array.setIfInBounds, Array.getD]
          by_cases hInB : sk.i2f.getD u 0 < acc.size
          · have hIn : i < acc.size := hsz.symm ▸ hi
            simp only [dite_eq_left hInB, Array.size_set, dite_eq_left hIn]
            exact Array.getElem_set_ne (xs := acc) hInB hIn hHit
          · simp only [dite_eq_right hInB]
  have hDssAt : ∀ u < sk.Kp, m.dssAtFull.getD (sk.i2f.getD u 0) none = some u := by
    intro u hu
    rw [hFoldEq]
    have hFg := (hFoldGet (List.range sk.Kp) (Array.replicate sk.K none) (sk.i2f.getD u 0)
      List.nodup_range (fun x hx => List.mem_range.mp hx) (by simp) (hI2fMem u hu).1).2
    rw [hFg]
    cases hF : (List.range sk.Kp).find? (fun u' => sk.i2f.getD u' 0 == sk.i2f.getD u 0) with
    | none =>
      have hNone := List.find?_eq_none.mp hF u (List.mem_range.mpr hu)
      simp at hNone
    | some u' =>
      have hMem := List.mem_of_find?_eq_some hF
      have hPred := beq_iff_eq.mp (List.find?_some (p := fun u' => sk.i2f.getD u' 0 == sk.i2f.getD u 0) hF)
      have := hI2fInj u' u (List.mem_range.mp hMem) hu hPred
      simp [this]
  have hDssFm : m.dssAtFull.getD m.fm none = none := by
    rw [hRepM.2.2.1, hFoldEq]
    have hFg := (hFoldGet (List.range sk.Kp) (Array.replicate sk.K none) fm
      List.nodup_range (fun x hx => List.mem_range.mp hx) (by simp) hFmLt).2
    rw [hFg]
    have hNone : (List.range sk.Kp).find? (fun u' => sk.i2f.getD u' 0 == fm) = none :=
      List.find?_eq_none.mpr fun u' hu' heq =>
        (hI2fMem u' (List.mem_range.mp hu')).2 (beq_iff_eq.mp heq)
    rw [hNone]; simp [Array.getD, hFmLt]
  refine ⟨hDssAt, hDssFm, ?_, ?_, by rw [hRepM.1]; exact hRepM.2.1,
    by rw [hRepM.2.2.1, hRepM.2.1]; exact hFmEq, ?_, ?_,
    hRepM.1 ▸ hRepLt, hRepM.2.1 ▸ (hI2fMem rep hRepLt).1, hRepM.2.2.1 ▸ hFmLt⟩
  · intro i hi hne
    have hMem : i ∈ sk.i2f.toList := by
      rw [hI2fEq, List.mem_filter]; exact ⟨List.mem_range.mpr hi, bne_iff_ne.mpr (hRepM.2.2.1 ▸ hne)⟩
    obtain ⟨u, hu, hEq⟩ := List.getElem_of_mem hMem
    have huK : u < sk.Kp := by simpa [P.hI2fSz] using hu
    have hI2fU : sk.i2f.getD u 0 = i := by simpa [Array.getD, P.hI2fSz.symm ▸ huK] using hEq
    exact ⟨u, huK, hI2fU, hI2fU ▸ hDssAt u huK⟩
  · intro u hu hne
    have hU := hI2fAt u hu
    have hN := hI2fAt ((u + 1) % sk.Kp) (Nat.mod_lt _ (by omega))
    have hFu := hI2fAt rep hRepLt
    rw [hU, hN]
    by_cases hRepLast : rep = sk.Kp - 1
    · have hne' : u ≠ rep := hRepM.1 ▸ hne
      have huLtRep : u < sk.Kp - 1 := by omega
      rw [Nat.mod_eq_of_lt (by omega : u + 1 < sk.Kp)]
      by_cases hRF : rep < fm
      · have hFmLast : fm = sk.K - 1 := by omega
        have h1 : u < fm := by omega
        have h2 : u + 1 < fm := by omega
        rw [ite_eq_left h1, ite_eq_left h2, Nat.mod_eq_of_lt (by omega)]
      · have hFuLast : sk.i2f.getD rep 0 = sk.K - 1 := by rw [hFu, ite_eq_right hRF]; omega
        have hFm0 : fm = 0 := by rw [hFmEq, hFuLast, show sk.K - 1 + 1 = sk.K by omega, Nat.mod_self]
        rw [hFm0]
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
    · have hFmEq' : fm = rep + 1 := by
        rw [hFmEq, hFu]
        by_cases hRF : rep < fm
        · rw [ite_eq_left hRF, Nat.mod_eq_of_lt (by omega)]
        · have hEq2 : fm = rep + 2 := by
            rw [hFmEq, hFu, ite_eq_right hRF, Nat.mod_eq_of_lt (by omega : rep + 1 + 1 < sk.K)]
          omega
      by_cases hLast : u = sk.Kp - 1
      · subst hLast; rw [show sk.Kp - 1 + 1 = sk.Kp by omega, Nat.mod_self]
        have hNotLt : ¬(sk.Kp - 1 < rep + 1) := by omega
        rw [hFmEq', ite_eq_right hNotLt, ite_eq_left (by omega : 0 < rep + 1)]
        have hEqK : sk.Kp - 1 + 1 = sk.Kp := by omega
        simp only [← hKp1]
        rw [Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : u + 1 < sk.Kp), hFmEq']
        have hne' : u ≠ rep := hRepM.1 ▸ hne
        split_ifs <;> [exact (Nat.mod_eq_of_lt (by omega)).symm; omega; omega;
          exact (Nat.mod_eq_of_lt (by omega)).symm]
  · rw [hRepM.2.2.2, hFvEq, hRepM.2.1]
  · rw [hRepM.2.2.2, hRepM.1]

/-! ## Section 2: Generic Outer-Ring Builder (`SkelS3CoreAlign → SkelS3CoverAlign(E3)`) -/

/-- Exact `dssOdR` / `dssOdL` agreement between `mkSkelMetaS3` and `skelS3AbstractEdges`. -/
theorem mkSkelMetaS3_dssOd_eq {sk : SkelS3} {modeId : Nat}
    (hWF : checkSkelS3WF sk = true)
    (hModeOk : (sk.cSS = 0 ∧ (modeId = 0 ∨ modeId = 1)) ∨ (sk.cSS = 1 ∧ (modeId = 4 ∨ modeId = 5)))
    {u : Nat} (hu : u < sk.Kp) :
    let m := mkSkelMetaS3 sk modeId
    let zp (i : Nat) : Int :=
      if !(sk.cSS == 1) then (if sk.hShell.getD i 0 ≥ 4 then 1 else 0)
      else (if sk.portType.getD i 0 ≥ 1 then 1 else 0)
    m.dssOdR.getD u 0 = (if sk.dssRightIsSdd.getD u false then 0
      else zp (sk.i2f.getD u 0) - zp (sk.i2f.getD ((u + 2) % sk.Kp) 0)) ∧
    m.dssOdL.getD u 0 = (if sk.dssLeftIsSdd.getD u false then 0
      else zp (sk.i2f.getD ((u + 1) % sk.Kp) 0) - zp (sk.i2f.getD ((u + sk.Kp - 1) % sk.Kp) 0)) := by
  intro m zp
  have P := skelS3WFProps_of_check hWF
  rcases hModeOk with ⟨h0, hm⟩ | ⟨h1, hm⟩
  · have hNotE : (modeId == 4 || modeId == 5) = false := by rcases hm with rfl | rfl <;> rfl
    have ⟨_, hKp, hI2f⟩ := P.hCSS0 h0
    have hAt (idx : Nat) (h : idx < sk.K) : sk.i2f.getD idx 0 = idx := by
      have h1' : idx < sk.i2f.size := P.hI2fSz.symm ▸ hKp.symm ▸ h
      have := congrArg (fun L => L.getD idx 0) hI2f
      simpa [List.getD, Array.getD, h1', List.getElem?_range h] using this
    have huK : u < sk.K := hKp ▸ hu
    have hKPos : 0 < sk.K := by omega
    dsimp only [m, zp]; unfold mkSkelMetaS3
    simp only [hNotE, Bool.not_false, ↓reduceIte, Array.getD, Array.size_ofFn,
      show u < sk.K from huK, ↓reduceDIte, h0,
      show ((0 : Nat) == 1) = false from rfl]
    have hD1 := hAt u huK
    have hD2 := hAt ((u + 2) % sk.K) (Nat.mod_lt _ hKPos)
    have hD3 := hAt ((u + 1) % sk.K) (Nat.mod_lt _ hKPos)
    have hD4 := hAt ((u + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos)
    simp only [hKp, hD1, hD2, hD3, hD4, Nat.mod_lt _ hKPos, ↓reduceDIte]
    constructor <;> (by_cases hs1 : u < sk.hShell.size <;> simp [hs1])
  · have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hm with rfl | rfl <;> rfl
    have hKpPos : 0 < sk.Kp := by
      obtain ⟨_, _, _, hKp1, hRep, _⟩ := P.hCSS1_ear h1; omega
    dsimp only [m]; unfold mkSkelMetaS3
    simp only [hIsE, ↓reduceIte, Array.getD, Array.size_ofFn, hu, Nat.mod_lt _ hKpPos,
      ↓reduceDIte, h1, zp, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
    exact ⟨by simp, by simp⟩

/-- Exact `m.dssAtFull` lookup for `cSS = 0` (`modeId ∈ {0, 1}`). -/
theorem dssAtFull_cSS0_spec {sk : SkelS3} {modeId : Nat}
    (_hCSS0 : sk.cSS = 0) (hMode : modeId = 0 ∨ modeId = 1) {i : Nat} (hi : i < sk.K) :
    (mkSkelMetaS3 sk modeId).dssAtFull.getD i none = some i := by
  have hNotE : (modeId == 4 || modeId == 5) = false := by rcases hMode with rfl | rfl <;> rfl
  unfold mkSkelMetaS3
  simp [hNotE, Array.getD, hi]

/-- Abstract edge pool matching `checkSkelS3WF.pairOk`. -/
def skelS3Pool (sk : SkelS3) : List (Nat × Nat × Nat × Nat × Int) :=
  skelS3AbstractEdges sk ++ (List.range sk.K).map fun i =>
    let ftO := if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
      let fu := sk.i2f.getD r 0; i == fu || i == fm) then 6 else 2
    ((i + 1) % sk.K, i, 5, ftO, (0 : Int))

theorem skelS3_ssoInnerFt_eq {sk : SkelS3} {modeId : Nat}
    (hWF : checkSkelS3WF sk = true)
    (hModeOk : (sk.cSS = 0 ∧ (modeId = 0 ∨ modeId = 1)) ∨ (sk.cSS = 1 ∧ (modeId = 4 ∨ modeId = 5)))
    {i : Nat} (hi : i < sk.K) :
    (mkSkelMetaS3 sk modeId).ssoInnerFt.getD i 2 =
      if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
        let fu := sk.i2f.getD r 0; i == fu || i == fm) then 6 else 2 := by
  have P := skelS3WFProps_of_check hWF
  rcases hModeOk with ⟨h0, hm⟩ | ⟨h1, hm⟩
  · have hNotE : (modeId == 4 || modeId == 5) = false := by rcases hm with rfl | rfl <;> rfl
    unfold mkSkelMetaS3; simp [hNotE, h0, Array.getD, hi]
  · have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hm with rfl | rfl <;> rfl
    obtain ⟨rep, fm, hEL, _, _, _, _, _, _⟩ := P.hCSS1_ear h1
    have h0 : sk.ears[0]? = some (rep, fm) := by
      have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
      simpa [Array.getElem?_toList] using this
    unfold mkSkelMetaS3
    simp only [hIsE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1,
      show ((1 : Nat) == 1) = true from rfl, Bool.true_and]
    have hAnyEq : sk.ears.any (fun (r, m) => let fu := sk.i2f.getD r 0; i == fu || i == m) =
        (i == sk.i2f.getD rep 0 || i == fm) := by
      rw [← Array.any_toList, hEL]; simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hAnyEq]
    by_cases hA : (i == sk.i2f.getD rep 0 || i == fm) = true
    · simp only [hA, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
      change (Array.ofFn _)[i]'(by simpa using hi) = 6
      rw [Array.getElem_ofFn]; dsimp only
      have hA' : i = sk.i2f.getD rep 0 ∨ i = fm := by simpa [Bool.or_eq_true, beq_iff_eq] using hA
      have hEq : (if h : rep < sk.i2f.size then sk.i2f.getInternal rep h else 0) = sk.i2f.getD rep 0 := by
        simp [Array.getD, Array.getInternal_eq_getElem]
      have hC : ((i == if h : rep < sk.i2f.size then sk.i2f.getInternal rep h else 0) || i == fm) = true := by
        rw [hEq]; exact hA
      exact ite_eq_left hC
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
      change (Array.ofFn _)[i]'(by simpa using hi) = 2
      rw [Array.getElem_ofFn]; dsimp only
      have hEq : (if h : rep < sk.i2f.size then sk.i2f.getInternal rep h else 0) = sk.i2f.getD rep 0 := by
        simp [Array.getD, Array.getInternal_eq_getElem]
      have hC : ((i == if h : rep < sk.i2f.size then sk.i2f.getInternal rep h else 0) || i == fm) = false := by
        rw [hEq]; exact Bool.eq_false_iff.mpr hA
      exact ite_eq_right (by rw [hC]; decide)

theorem mem_shellCycleEs_iff {sk : SkelS3} {u v ftS ftO : Nat} {od : Int} :
    (u, v, ftS, ftO, od) ∈ (List.range sk.K).map (fun i =>
      let ftO' := if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
        let fu := sk.i2f.getD r 0; i == fu || i == fm) then 6 else 2
      ((i + 1) % sk.K, i, 5, ftO', (0 : Int))) ↔
    v < sk.K ∧ u = (v + 1) % sk.K ∧ ftS = 5 ∧ od = 0 ∧
      ftO = (if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
        let fu := sk.i2f.getD r 0; v == fu || v == fm) then 6 else 2) := by
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, hu, hv, hfS, hfO, hod⟩
    subst hv; exact ⟨hi, hu.symm, hfS.symm, hod.symm, hfO.symm⟩
  · rintro ⟨hv, rfl, rfl, rfl, rfl⟩
    exact ⟨v, hv, rfl, rfl, rfl, rfl, rfl⟩

theorem skelS3AbstractEdges_od_zero_of_ftO5 {sk : SkelS3} (hWF : checkSkelS3WF sk = true)
    {u v ftS : Nat} {od : Int} (hMem : (u, v, ftS, 5, od) ∈ skelS3AbstractEdges sk) : od = 0 := by
  have P := skelS3WFProps_of_check hWF
  unfold skelS3AbstractEdges at hMem
  rcases List.mem_append.mp hMem with h123 | hEar
  · rcases List.mem_append.mp h123 with h12 | hDSS
    · rcases List.mem_append.mp h12 with hDDD | hSDD
      · obtain ⟨x, hx, hxE⟩ := List.mem_flatMap.mp hDDD
        have ⟨_, _, _, _, _, _, h1, h2, h3⟩ := P.hDDD_lt x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxE
        rcases hxE with ⟨_, _, _, hf, ho⟩ | ⟨_, _, _, hf, ho⟩ | ⟨_, _, _, hf, ho⟩ <;> [omega; omega; omega]
      · obtain ⟨i, hiR, hiE⟩ := List.mem_flatMap.mp hSDD
        obtain ⟨x, hx, hxE⟩ := List.mem_flatMap.mp hiE
        have ⟨_, _, _, h1, h2, h3⟩ := P.hSDD_lt i (List.mem_range.mp hiR) x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxE
        rcases hxE with ⟨_, _, _, hf, ho⟩ | ⟨_, _, _, hf, ho⟩ | ⟨_, _, _, hf, ho⟩ <;> [omega; omega; omega]
    · obtain ⟨u', _, huE⟩ := List.mem_flatMap.mp hDSS
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huE
      rcases huE with ⟨_, _, _, hf, _⟩ | ⟨_, _, _, hf, _⟩ | ⟨_, _, _, _, ho⟩
      · split_ifs at hf <;> omega
      · split_ifs at hf <;> omega
      · exact ho
  · obtain ⟨_, _, hxE⟩ := List.mem_flatMap.mp hEar
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxE
    rcases hxE with ⟨_, _, _, _, ho⟩ | ⟨_, _, _, _, ho⟩ | ⟨_, _, _, _, ho⟩ <;> exact ho

theorem skelS3Pool_swap_mem {sk : SkelS3} (hWF : checkSkelS3WF sk = true)
    {u v ftS ftO : Nat} {od : Int} (hMem : (u, v, ftS, ftO, od) ∈ skelS3Pool sk) :
    (v, u, ftO, ftS, -od) ∈ skelS3Pool sk := by
  have P := skelS3WFProps_of_check hWF
  unfold skelS3Pool at hMem ⊢
  rcases List.mem_append.mp hMem with hA | hS
  · have hP := P.hPair (u, v, ftS, ftO, od) hA
    dsimp only at hP
    by_cases h5 : ftO = 5
    · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at hP
      have h0 : od = 0 := skelS3AbstractEdges_od_zero_of_ftO5 hWF hA
      rw [h0, neg_zero]
      exact List.mem_append_right _ hP
    · simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte] at hP
      exact hP
  · obtain ⟨hv, rfl, rfl, rfl, rfl⟩ := mem_shellCycleEs_iff.mp hS
    rw [neg_zero]
    apply List.mem_append_left
    unfold skelS3AbstractEdges
    by_cases h1 : sk.cSS = 1
    · obtain ⟨rep, fm, hEL, hKp1, hRepLt, hFmEq, hFvEq, _, _⟩ := P.hCSS1_ear h1
      have h0 : sk.ears[0]? = some (rep, fm) := by
        have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
        simpa [Array.getElem?_toList] using this
      have hFmM : (mkSkelMetaS3 sk 4).fm = fm := by unfold mkSkelMetaS3; simp [h0]
      have hRepM : (mkSkelMetaS3 sk 4).rep = rep := by unfold mkSkelMetaS3; simp [h0]
      have hAnyEq : sk.ears.any (fun (r, m) => let fu := sk.i2f.getD r 0; v == fu || v == m) =
          (v == sk.i2f.getD rep 0 || v == fm) := by rw [← Array.any_toList, hEL]; simp
      simp only [h1, beq_self_eq_true, Bool.true_and, hAnyEq]
      by_cases hEarV : v = sk.i2f.getD rep 0 ∨ v = fm
      · have hCond : (v == sk.i2f.getD rep 0 || v == fm) = true := by
          rcases hEarV with h | h <;> simp [h]
        rw [hCond, ite_eq_left rfl]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨(rep, fm), by rw [hEL]; exact List.mem_cons_self, ?_⟩
        rcases hEarV with hV1 | hV2
        · subst hV1
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right; right; simp [hFmEq]
        · rw [hV2]
          have hFvM : (fm + 1) % sk.K = sk.i2f.getD ((rep + 1) % sk.Kp) 0 := by
            rw [hFmEq, hFvEq, Nat.mod_add_mod, Nat.add_assoc]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; simp only [Prod.mk.injEq, true_and, and_true]; exact hFvM
      · have hCond : (v == sk.i2f.getD rep 0 || v == fm) = false := by
          push Not at hEarV
          rw [beq_false_of_ne hEarV.1, beq_false_of_ne hEarV.2]; rfl
        rw [hCond, ite_eq_right Bool.false_ne_true]
        have ⟨_, _, hEx, hStep, _⟩ := dssAtFull_ear_spec hWF h1 (Or.inl rfl)
        push Not at hEarV
        obtain ⟨u', hu', hI2fU, _⟩ := hEx v hv (hFmM.symm ▸ hEarV.2)
        have hURep : u' ≠ (mkSkelMetaS3 sk 4).rep := fun heq => hEarV.1 (by rw [← hI2fU, heq, hRepM])
        have hNext := hStep u' hu' hURep
        apply List.mem_append_left; apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨u', List.mem_range.mpr hu', ?_⟩
        have hNoEar : (sk.ears.any fun (r, _) => r == u') = false := by
          rw [← Array.any_toList, hEL]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          exact beq_false_of_ne (Ne.symm (hRepM ▸ hURep))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right
        have hEq1 : (v + 1) % sk.K = sk.i2f.getD ((u' + 1) % sk.Kp) 0 := by rw [← hI2fU, hNext]
        simp [hI2fU, hEq1, hNoEar]
    · have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
      have ⟨_, hKp, hI2f⟩ := P.hCSS0 h0
      have hAt (idx : Nat) (h : idx < sk.K) : sk.i2f.getD idx 0 = idx := by
        have h1' : idx < sk.i2f.size := P.hI2fSz.symm ▸ hKp.symm ▸ h
        have := congrArg (fun L => L.getD idx 0) hI2f
        simpa [List.getD, Array.getD, h1', List.getElem?_range h] using this
      simp only [h0, show ((0 : Nat) == 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_append_left; apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr (hKp.symm ▸ hv), ?_⟩
      simp [hKp, hAt v hv, hAt ((v + 1) % sk.K) (Nat.mod_lt _ (by omega))]

/-- Map `(s, r)` in `0..K-1` and `0..g_s-1` to `(slotT, slotIdx)` in the flat `fanFaces` / `emittedBnds` layout.
Specifically, for each `t: Fin K`, step `t` owns:
- `g_t - 2` `nodeInt` items (if `g_t ≥ 3`) for `r = 1 .. g_t - 2`,
- `1` `bL`/`fL` item (if `g_t ≥ 1`) for `r = g_t - 1`,
- `1` `bR`/`fR` item (if `g_{t+1} ≥ 2`) for `r = 0` of step `(t + 1) % K`. -/
def fanStepCount (g : Nat → Nat) (K t : Nat) : Nat :=
  (if g t ≥ 3 then g t - 2 else 0) + (if g t ≥ 1 then 1 else 0) + (if g ((t + 1) % K) ≥ 2 then 1 else 0)

lemma fanStepCount_sum_eq {K : Nat} (hKPos : 0 < K) (g : Nat → Nat) :
    ((List.range K).map (fanStepCount g K)).sum = ((List.range K).map g).sum := by
  have hSplit : ∀ t, fanStepCount g K t =
      ((if g t ≥ 3 then g t - 2 else 0) + (if g t ≥ 1 then 1 else 0)) + (if g ((t + 1) % K) ≥ 2 then 1 else 0) :=
    fun _ => rfl
  have hSumAdd : ∀ (L : List Nat) (f1 f2 : Nat → Nat),
      (L.map (fun t => f1 t + f2 t)).sum = (L.map f1).sum + (L.map f2).sum := by
    intro L f1 f2; induction L with
    | nil => simp
    | cons a rest ih => simp [ih]; omega
  rw [show (List.range K).map (fanStepCount g K) =
      (List.range K).map (fun t => ((if g t ≥ 3 then g t - 2 else 0) + (if g t ≥ 1 then 1 else 0)) +
        (if g ((t + 1) % K) ≥ 2 then 1 else 0)) from rfl, hSumAdd]
  have hShift : ((List.range K).map (fun t => if g ((t + 1) % K) ≥ 2 then 1 else 0)).sum =
      ((List.range K).map (fun t => if g t ≥ 2 then 1 else 0)).sum := by
    have hP : ((List.range K).map (fun t => (t + 1) % K)).Perm (List.range K) := by
      have hND : ((List.range K).map (fun t => (t + 1) % K)).Nodup := by
        refine List.nodup_range.map_on fun t1 ht1 t2 ht2 heq => ?_
        have h1 := List.mem_range.mp ht1; have h2 := List.mem_range.mp ht2
        have hP := congrArg (fun x => (x + K - 1) % K) heq
        have hP1 (t : Nat) (ht : t < K) : ((t + 1) % K + K - 1) % K = t := by
          by_cases c : t + 1 < K
          · rw [Nat.mod_eq_of_lt c, show t + 1 + K - 1 = t + K by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · rw [show t + 1 = K by omega, Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega
        change ((t1 + 1) % K + K - 1) % K = ((t2 + 1) % K + K - 1) % K at hP
        rw [hP1 t1 h1, hP1 t2 h2] at hP; exact hP
      refine (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun x => ?_
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨t, _, rfl⟩; exact Nat.mod_lt _ hKPos
      · intro hx; refine ⟨(x + K - 1) % K, Nat.mod_lt _ hKPos, ?_⟩
        rw [Nat.mod_add_mod, show x + K - 1 + 1 = x + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hMap := hP.map (fun t => if g t ≥ 2 then 1 else 0)
    rw [List.map_map] at hMap; exact hMap.sum_eq
  rw [hShift, ← hSumAdd]
  congr 1; apply List.map_congr_left; intro t _; by_cases h1 : g t ≥ 3 <;> by_cases h2 : g t ≥ 2 <;> by_cases h3 : g t ≥ 1 <;> simp [h1, h2, h3] <;> omega

/-- Core-data-only helper: proves `List.Perm` against `List.range L` for any `Nodup` list of elements `< L` of length `L`. -/
lemma perm_range_of_nodup_lt {xs : List Nat} {L : Nat}
    (hLen : xs.length = L) (hND : xs.Nodup) (hLt : ∀ x ∈ xs, x < L) :
    xs.Perm (List.range L) := by
  have hSet : xs.toFinset = (List.range L).toFinset :=
    Finset.eq_of_subset_of_card_le (fun x hx => by simpa using hLt x (List.mem_toFinset.mp hx))
      (by rw [List.toFinset_card_of_nodup hND, List.toFinset_card_of_nodup List.nodup_range, hLen, List.length_range])
  exact (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun x => by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hSet x

/-- Convert an injective map `Fin L → α` with `L = Fintype.card α` into an equivalence `α ≃ Fin L`. -/
noncomputable def equivFinOfInjCard {α : Type} [Fintype α] {L : Nat}
    (f : Fin L → α) (hInj : Function.Injective f) (hCard : L = Fintype.card α) :
    α ≃ Fin L :=
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInj, by rw [Fintype.card_fin, hCard]⟩)).symm

lemma equivFin_perm_range {α : Type} [Fintype α] {L : Nat} (e : α ≃ Fin L) :
    ((Finset.univ : Finset α).toList.map fun a => (e a).val).Perm (List.range L) := by
  apply perm_range_of_nodup_lt
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
  · exact (Finset.nodup_toList _).map fun a b h => e.injective (Fin.ext h)
  · intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact (e a).isLt

/-- Face type signature `(deepCount, shellCount, bndCount)` separating all 6 face families. -/
noncomputable def faceSig (D : C30) (f : D.Face) : Nat × Nat × Nat :=
  ((f.val ∩ DeepSites D).card, (f.val ∩ ShellSites D).card, (f.val ∩ BoundarySites D).card)

lemma faceSig_of_three (D : C30) {f : D.Face} {a b c : Fin D.m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hVal : f.val = {a, b, c}) :
    faceSig D f =
      ((if a ∈ DeepSites D then 1 else 0) + (if b ∈ DeepSites D then 1 else 0) + (if c ∈ DeepSites D then 1 else 0),
       (if a ∈ ShellSites D then 1 else 0) + (if b ∈ ShellSites D then 1 else 0) + (if c ∈ ShellSites D then 1 else 0),
       (if a ∈ BoundarySites D then 1 else 0) + (if b ∈ BoundarySites D then 1 else 0) + (if c ∈ BoundarySites D then 1 else 0)) := by
  have hC (S : Finset (Fin D.m)) : ({a, b, c} ∩ S).card =
      (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0) := by
    have h1 : ({a, b, c} ∩ S).card = ∑ x ∈ ({a, b, c} : Finset (Fin D.m)), if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [h1, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    rw [Nat.add_assoc]
  unfold faceSig; rw [hVal, hC, hC, hC]

lemma not_mem_pair_of_disj {α : Type} {S T : Finset α} (h : Disjoint S T) {x : α} (hx : x ∈ S) :
    x ∉ T := Finset.disjoint_left.mp h hx

lemma faceSig_of_dirE (D : C30) {f : D.Face} {a b c : Fin D.m}
    (hD : dirE f = {(a, b), (b, c), (c, a)}) :
    f.val = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hm (p) (hp : p ∈ ({(a, b), (b, c), (c, a)} : Finset _)) :
      p ∈ directedEdges (positiveTriangle f) := by
    have : p ∈ dirE f := hD.symm ▸ hp; simpa [dirE] using this
  have h1 : (a, b) ∈ directedEdges (positiveTriangle f) := hm (a, b) (by simp)
  have h2 : (b, c) ∈ directedEdges (positiveTriangle f) := hm (b, c) (by simp)
  have h3 : (c, a) ∈ directedEdges (positiveTriangle f) := hm (c, a) (by simp)
  have hV := positiveTriangle_vertices f
  have hMem : ∀ p ∈ directedEdges (positiveTriangle f), p.1 ∈ f.val ∧ p.2 ∈ f.val ∧ p.1 ≠ p.2 := by
    intro p hp
    unfold directedEdges at hp
    have hv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f
    have hTMem : ∀ v, v ∈ (positiveTriangle f).vertices ↔ v = (positiveTriangle f).a ∨ v = (positiveTriangle f).b ∨ v = (positiveTriangle f).c := by
      intro v; change v ∈ ({(positiveTriangle f).a, (positiveTriangle f).b, (positiveTriangle f).c} : Finset _) ↔ _
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    have hp' : p = ((positiveTriangle f).a, (positiveTriangle f).b) ∨
        p = ((positiveTriangle f).b, (positiveTriangle f).c) ∨
        p = ((positiveTriangle f).c, (positiveTriangle f).a) := by
      simpa [directedEdges] using hp
    rcases hp' with rfl | rfl | rfl
    · exact ⟨by rw [← hV, hTMem]; exact Or.inl rfl, by rw [← hV, hTMem]; exact Or.inr (Or.inl rfl), hv.1.ne⟩
    · exact ⟨by rw [← hV, hTMem]; exact Or.inr (Or.inl rfl), by rw [← hV, hTMem]; exact Or.inr (Or.inr rfl), hv.2.1.ne⟩
    · exact ⟨by rw [← hV, hTMem]; exact Or.inr (Or.inr rfl), by rw [← hV, hTMem]; exact Or.inl rfl, hv.2.2.ne⟩
  have ⟨ha, hb, hab⟩ := hMem (a, b) h1
  have ⟨_, hc, hbc⟩ := hMem (b, c) h2
  have ⟨_, _, hca⟩ := hMem (c, a) h3
  have hac : a ≠ c := hca.symm
  refine ⟨?_, hab, hbc, hac⟩
  have hSub : ({a, b, c} : Finset (Fin D.m)) ⊆ f.val := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hSub (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, f.card])).symm

lemma dirE_mem_of_eq (D : C30) {f : D.Face} {a b c : Fin D.m}
    (hD : dirE f = {(a, b), (b, c), (c, a)}) :
    (a, b) ∈ directedEdges (positiveTriangle f) ∧
    (b, c) ∈ directedEdges (positiveTriangle f) ∧
    (c, a) ∈ directedEdges (positiveTriangle f) := by
  have hm (p) (hp : p ∈ ({(a, b), (b, c), (c, a)} : Finset _)) :
      p ∈ directedEdges (positiveTriangle f) := by
    have : p ∈ dirE f := hD.symm ▸ hp
    simpa [dirE] using this
  exact ⟨hm (a, b) (by simp), hm (b, c) (by simp), hm (c, a) (by simp)⟩

lemma cRing_shift_eq (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh off t : Nat) :
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    cRing D hT ha0 hK ((sh + off) % K) ⟨t % K, Nat.mod_lt _ hKPos⟩ =
    cRing D hT ha0 hK sh ⟨(off + t) % K, Nat.mod_lt _ hKPos⟩ := by
  intro hKPos
  unfold cRing
  simp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing,
    DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

lemma cRing_inj_val (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) {t1 t2 : Nat} (h1 : t1 < K) (h2 : t2 < K)
    (heq : cRing D hT ha0 hK sh ⟨t1, h1⟩ = cRing D hT ha0 hK sh ⟨t2, h2⟩) : t1 = t2 :=
  congrArg Fin.val (cRing_inj D hT ha0 hK sh heq)

/-- If a `Finset.univ` edge `(u, v)` appears in `pool`, find its first match; because every
active directed interior edge appears at most once in `pool` (verified via real triangulation
uniqueness), `poolFind` is completely independent of list order and satisfies swap symmetry. -/
def poolFind (pool : List (Nat × Nat × Nat × Nat × Int)) (u v : Nat) :
    Option (Nat × Nat × Nat × Nat × Int) :=
  pool.find? fun e => e.1 == u && e.2.1 == v

lemma poolFind_eq_of_unique {pool : List (Nat × Nat × Nat × Nat × Int)}
    {u v ftS ftO : Nat} {od : Int}
    (hMem : (u, v, ftS, ftO, od) ∈ pool)
    (hUniq : ∀ e1 ∈ pool, ∀ e2 ∈ pool, e1.1 = e2.1 → e1.2.1 = e2.2.1 → e1 = e2) :
    poolFind pool u v = some (u, v, ftS, ftO, od) := by
  unfold poolFind
  cases hF : pool.find? (fun e => e.1 == u && e.2.1 == v) with
  | none =>
    have := List.find?_eq_none.mp hF (u, v, ftS, ftO, od) hMem
    simp at this
  | some e =>
    have hEM := List.mem_of_find?_eq_some hF
    have hP := Bool.and_eq_true _ _ |>.mp (List.find?_some (p := fun e : Nat × Nat × Nat × Nat × Int => e.1 == u && e.2.1 == v) hF)
    rw [hUniq e hEM (u, v, ftS, ftO, od) hMem (beq_iff_eq.mp hP.1) (beq_iff_eq.mp hP.2)]

/-- `skelS3` pool lookup for a `Fin D.m × Fin D.m` edge where `f1, f2` classify interior sites. -/
def poolFT (pool : List (Nat × Nat × Nat × Nat × Int)) (u v : Nat) : Nat × Nat × Int :=
  match poolFind pool u v with
  | some (_, _, ftS, ftO, od) => (ftS, ftO, od)
  | none => (0, 0, 0)

lemma poolFT_swap {sk : SkelS3} (hWF : checkSkelS3WF sk = true)
    (hUniq : ∀ e1 ∈ skelS3Pool sk, ∀ e2 ∈ skelS3Pool sk, e1.1 = e2.1 → e1.2.1 = e2.2.1 → e1 = e2)
    (u v : Nat) :
    poolFT (skelS3Pool sk) v u =
      ((poolFT (skelS3Pool sk) u v).2.1, (poolFT (skelS3Pool sk) u v).1,
       -(poolFT (skelS3Pool sk) u v).2.2) := by
  unfold poolFT
  cases hF : poolFind (skelS3Pool sk) u v with
  | some e =>
    rcases e with ⟨u', v', ftS, ftO, od⟩
    have hM := List.mem_of_find?_eq_some hF
    have hP := Bool.and_eq_true _ _ |>.mp (List.find?_some (p := fun e : Nat × Nat × Nat × Nat × Int => e.1 == u && e.2.1 == v) hF)
    have hu : u' = u := beq_iff_eq.mp hP.1
    have hv : v' = v := beq_iff_eq.mp hP.2
    subst hu hv
    have hSw := skelS3Pool_swap_mem hWF hM
    rw [poolFind_eq_of_unique hSw hUniq]
  | none =>
    cases hG : poolFind (skelS3Pool sk) v u with
    | none => simp
    | some e =>
      rcases e with ⟨v', u', ftS, ftO, od⟩
      have hM := List.mem_of_find?_eq_some hG
      have hP := Bool.and_eq_true _ _ |>.mp (List.find?_some (p := fun e : Nat × Nat × Nat × Nat × Int => e.1 == v && e.2.1 == u) hG)
      have hv : v' = v := beq_iff_eq.mp hP.1
      have hu : u' = u := beq_iff_eq.mp hP.2
      subst hv hu
      have hSw := skelS3Pool_swap_mem hWF hM
      rw [poolFind_eq_of_unique hSw hUniq] at hF; cases hF

/-- Consistency of boundary vertex role assignment across ALL `g = 0` runs and `g = 1` steps:
if `owner (cBOf t1) = owner (cBOf t2)` then `oRStep` agrees at `t1` and `t2`. -/
lemma oRStep_eq_of_cBOf_eq
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {sk : SkelS3} {modeId gMax : Nat} {isZMode : Bool}
    {execWord : List Nat} {path : Nat → Nat × Nat}
    (hK : shellCount D = sk.K) (hK3 : 3 ≤ sk.K) (shExec : Nat)
    (off : Nat) (hWSum : 0 < execWord.sum) (hWLen : execWord.length = sk.K)
    (hWord : ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK shExec t) = execWord.getD t.val 0)
    (hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t))
    {t1 t2 : Nat} (ht1 : t1 < sk.K) (ht2 : t2 < sk.K)
    (hBEq : cBOf D hT ha0 hK shExec t1 = cBOf D hT ha0 hK shExec t2) :
    let m := mkSkelMetaS3 sk modeId
    oRStep m ((off + t1) % sk.K) (path t1) (path ((t1 + 1) % sk.K)) =
    oRStep m ((off + t2) % sk.K) (path t2) (path ((t2 + 1) % sk.K)) := by
  intro m
  have hKPos : 0 < sk.K := by omega
  -- Find the unique step `s` whose fan ends at `cBOf t` (the first `d ≥ 0` going forward with `g(t+1+d) ≥ 1`, or backward to `g ≥ 1`).
  have hBack : ∀ t < sk.K, ∃ d < sk.K,
      0 < execWord.getD ((t + sk.K - d) % sk.K) 0 ∧
      (∀ j, 0 < j → j ≤ d → execWord.getD ((t + sk.K - d + j) % sk.K) 0 = 0) ∧
      cBOf D hT ha0 hK shExec ((t + sk.K - d) % sk.K) = cBOf D hT ha0 hK shExec t ∧
      oRStep m ((off + (t + sk.K - d) % sk.K) % sk.K)
        (path ((t + sk.K - d) % sk.K)) (path (((t + sk.K - d) % sk.K + 1) % sk.K)) =
      oRStep m ((off + t) % sk.K) (path t) (path ((t + 1) % sk.K)) := by
    intro t ht
    -- Search backward from `t` via `exists_pos_after_cyc` on reversed word or directly by induction on `d`.
    have hEx : ∃ d < sk.K, 0 < execWord.getD ((t + sk.K - d) % sk.K) 0 := by
      obtain ⟨d0, hd0, hpos, _⟩ := exists_pos_after_cyc hKPos execWord hWLen hWSum 0
      refine ⟨(t + sk.K - d0) % sk.K, Nat.mod_lt _ hKPos, ?_⟩
      have hM : (t + sk.K - (t + sk.K - d0) % sk.K) % sk.K = d0 := by
        by_cases c : d0 ≤ t
        · rw [Nat.mod_eq_of_lt (by omega : t - d0 < sk.K) |> fun _ =>
            show t + sk.K - d0 = (t - d0) + sk.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t - d0 < sk.K),
            show t + sk.K - (t - d0) = d0 + sk.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hd0]
        · rw [Nat.mod_eq_of_lt (by omega : t + sk.K - d0 < sk.K),
            show t + sk.K - (t + sk.K - d0) = d0 by omega, Nat.mod_eq_of_lt hd0]
      rw [hM]; simpa [Nat.zero_add, Nat.mod_eq_of_lt hd0] using hpos
    let d := Nat.find hEx
    have hdLt : d < sk.K := (Nat.find_spec hEx).1
    have hdPos : 0 < execWord.getD ((t + sk.K - d) % sk.K) 0 := (Nat.find_spec hEx).2
    have hZero : ∀ j, 0 < j → j ≤ d → execWord.getD ((t + sk.K - d + j) % sk.K) 0 = 0 := by
      intro j hj1 hj2
      have hMin := Nat.find_min hEx (show d - j < d by omega)
      have hIdx : (t + sk.K - d + j) % sk.K = (t + sk.K - (d - j)) % sk.K := by congr 1; omega
      rw [hIdx]; by_contra hne; exact hMin ⟨by omega, Nat.pos_of_ne_zero hne⟩
    have hStep : ∀ k, k ≤ d →
        cBOf D hT ha0 hK shExec ((t + sk.K - d) % sk.K) = cBOf D hT ha0 hK shExec ((t + sk.K - d + k) % sk.K) ∧
        oRStep m ((off + (t + sk.K - d) % sk.K) % sk.K)
          (path ((t + sk.K - d) % sk.K)) (path (((t + sk.K - d) % sk.K + 1) % sk.K)) =
        oRStep m ((off + (t + sk.K - d + k) % sk.K) % sk.K)
          (path ((t + sk.K - d + k) % sk.K)) (path (((t + sk.K - d + k) % sk.K + 1) % sk.K)) := by
      intro k hk; induction k with
      | zero => simp
      | succ k' ih =>
        obtain ⟨ihB, ihO⟩ := ih (by omega)
        set q := (t + sk.K - d + k') % sk.K
        have hqLt : q < sk.K := Nat.mod_lt _ hKPos
        have hqN : (q + 1) % sk.K = (t + sk.K - d + (k' + 1)) % sk.K := by
          dsimp only [q]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hGN0 : execWord.getD ((q + 1) % sk.K) 0 = 0 := by rw [hqN]; exact hZero (k' + 1) (by omega) hk
        have hBStep : cBOf D hT ha0 hK shExec ((q + 1) % sk.K) = cBOf D hT ha0 hK shExec q := by
          have h := (clean_outer_step D hT ha0 hClean hK shExec ⟨(q + 1) % sk.K, Nat.mod_lt _ hKPos⟩).1
          dsimp only at h
          have hQ0 : fanDegree D (cRing D hT ha0 hK shExec ⟨(q + 1) % sk.K, Nat.mod_lt _ hKPos⟩) = 0 := by
            rw [hWord ⟨(q + 1) % sk.K, Nat.mod_lt _ hKPos⟩]; exact hGN0
          rw [hQ0, ownerStep_zero_eq] at h
          have hPrevQ : ((q + 1) % sk.K + sk.K - 1) % sk.K = q := by
            by_cases c : q + 1 < sk.K
            · rw [Nat.mod_eq_of_lt c, show q + 1 + sk.K - 1 = q + sk.K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hqLt]
            · rw [show q + 1 = sk.K by omega, Nat.mod_self, Nat.zero_add,
                  Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)]; omega
          rw [hPrevQ] at h
          exact h.symm
        have hOStep : oRStep m ((off + (q + 1) % sk.K) % sk.K)
            (path ((q + 1) % sk.K)) (path (((q + 1) % sk.K + 1) % sk.K)) =
            oRStep m ((off + q) % sk.K) (path q) (path ((q + 1) % sk.K)) :=
          schema3_oR_eq_next_of_g0 (m := m) (isZMode := isZMode) (gMax := gMax)
            (by
              have hMM : m.modeId = modeId := by dsimp only [m]; unfold mkSkelMetaS3; by_cases hE : (modeId == 4 || modeId == 5) = true <;> simp [hE]
              rw [hMM]; exact hPathNxt q)
            (by rw [hPathFst _ (Nat.mod_lt _ hKPos), hGN0])
        exact ⟨ihB.trans (hqN ▸ hBStep.symm), ihO.trans (hqN ▸ hOStep.symm)⟩
    have hEnd := hStep d le_rfl
    have hModEnd : (t + sk.K - d + d) % sk.K = t := by
      rw [show t + sk.K - d + d = t + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    rw [hModEnd] at hEnd
    exact ⟨d, hdLt, hdPos, hZero, hEnd.1, hEnd.2⟩
  obtain ⟨d1, _, hp1, _, hb1, ho1⟩ := hBack t1 ht1
  obtain ⟨d2, _, hp2, _, hb2, ho2⟩ := hBack t2 ht2
  set s1 := (t1 + sk.K - d1) % sk.K
  set s2 := (t2 + sk.K - d2) % sk.K
  have hs1 : s1 < sk.K := Nat.mod_lt _ hKPos
  have hs2 : s2 < sk.K := Nat.mod_lt _ hKPos
  -- Both `s1` and `s2` have `g ≥ 1` and `cBOf s1 = cBOf s2`, so `s1 = s2` by `clean_bnd_partition`.
  have hS1EqS2 : s1 = s2 := by
    have hPart := (clean_bnd_partition D hT ha0 hClean hK shExec (by omega)).2
    have hB12 : cBOf D hT ha0 hK shExec s1 = cBOf D hT ha0 hK shExec s2 := hb1.trans (hBEq.trans hb2.symm)
    let k0 := ownerStep D (fanDegree D (cRing D hT ha0 hK shExec ⟨s1, hs1⟩) - 1)
        (cBOf D hT ha0 hK shExec ((s1 + sk.K - 1) % sk.K))
    have hk1 : D.boundary.next k0 = cBOf D hT ha0 hK shExec s1 := by
      have hfg1 : 1 ≤ fanDegree D (cRing D hT ha0 hK shExec ⟨s1, hs1⟩) := by
        rw [hWord ⟨s1, hs1⟩]; exact hp1
      rw [owner_next_eq_step, Nat.sub_add_cancel hfg1]
      exact (clean_outer_step D hT ha0 hClean hK shExec ⟨s1, hs1⟩).1
    let k2 := ownerStep D (fanDegree D (cRing D hT ha0 hK shExec ⟨s2, hs2⟩) - 1)
      (cBOf D hT ha0 hK shExec ((s2 + sk.K - 1) % sk.K))
    have hk2 : D.boundary.next k2 = cBOf D hT ha0 hK shExec s2 := by
      have hfg2 : 1 ≤ fanDegree D (cRing D hT ha0 hK shExec ⟨s2, hs2⟩) := by
        rw [hWord ⟨s2, hs2⟩]; exact hp2
      rw [owner_next_eq_step, Nat.sub_add_cancel hfg2]
      exact (clean_outer_step D hT ha0 hClean hK shExec ⟨s2, hs2⟩).1
    have hkEq : k0 = k2 := D.boundary.next_injective (hk1.trans (hB12.trans hk2.symm))
    have hfg1 : 0 < fanDegree D (cRing D hT ha0 hK shExec ⟨s1, hs1⟩) := by
      rw [hWord ⟨s1, hs1⟩]; exact hp1
    have hfg2 : 0 < fanDegree D (cRing D hT ha0 hK shExec ⟨s2, hs2⟩) := by
      rw [hWord ⟨s2, hs2⟩]; exact hp2
    have hUniq := (hPart k0).unique
      (y₁ := ⟨⟨s1, hs1⟩, ⟨fanDegree D (cRing D hT ha0 hK shExec ⟨s1, hs1⟩) - 1, Nat.sub_lt hfg1 Nat.zero_lt_one⟩⟩)
      (y₂ := ⟨⟨s2, hs2⟩, ⟨fanDegree D (cRing D hT ha0 hK shExec ⟨s2, hs2⟩) - 1, Nat.sub_lt hfg2 Nat.zero_lt_one⟩⟩)
      rfl hkEq.symm
    exact congrArg (fun p => p.1.val) hUniq
  rw [← ho1, ← ho2, hS1EqS2]

/-- Core packaged outer-ring output shared identically by Engine-0 (`cSS = 0`) and Engine-3 (`cSS = 1`). -/
structure S3OuterCore
    (D : C30) (sk : SkelS3) (modeId : Nat) (isZMode : Bool)
    (execWord : List Nat) (path : Nat → Nat × Nat) (off : Nat) where
  eSpec : SkelS3EdgeSpec D sk modeId
  emittedFaces : List FaceEmitS3
  emittedBnds : List BndEmitS3
  hFacesEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (off + t) % sk.K
    let ecFs := if sk.cSS == 1 then earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0) else []
    emittedFaces.Perm (dddFaceEmits sk m ++
      ((List.range sk.K).flatMap fun t =>
        let p := ring t
        sddFaceEmits sk m p (execWord.getD t 0) ++ (nodeIntEmits m p (execWord.getD t 0)).1 ++
        (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).1) ++ ecFs)
  hBndsEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (off + t) % sk.K
    emittedBnds.Perm ((List.range sk.K).flatMap fun t =>
      let p := ring t
      (nodeIntEmits m p (execWord.getD t 0)).2 ++
      (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).2)
  faceIdxOf : D.Face → Nat
  faceIdx_lt : ∀ f : D.Face, faceIdxOf f < emittedFaces.length
  faceIdx_perm : ((Finset.univ : Finset D.Face).toList.map faceIdxOf).Perm (List.range emittedFaces.length)
  face_match : ∀ f : D.Face,
    let d := emittedFaces[faceIdxOf f]'(faceIdx_lt f)
    ∃ v0 v1 v2 : Fin D.m,
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      eSpec.vRole v0 = d.v0 ∧ eSpec.vRole v1 = d.v1 ∧ eSpec.vRole v2 = d.v2 ∧
      (let p0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)
       let p1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)
       let p2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)
       ((eSpec.edgeFT p0 = (d.ft0S, d.ft0O, d.od0) ∧ eSpec.vRole p0.1 = d.e0u ∧ eSpec.vRole p0.2 = d.e0v) ∧
        (eSpec.edgeFT p1 = (d.ft1S, d.ft1O, d.od1) ∧ eSpec.vRole p1.1 = d.e1u ∧ eSpec.vRole p1.2 = d.e1v) ∧
        (eSpec.edgeFT p2 = (d.ft2S, d.ft2O, d.od2) ∧ eSpec.vRole p2.1 = d.e2u ∧ eSpec.vRole p2.2 = d.e2v)) ∧
       (d.ft0O = 0 → d.ft0S ≠ 0 ∧ d.od0 = 0) ∧
       (d.ft1O = 0 → d.ft1S ≠ 0 ∧ d.od1 = 0) ∧
       (d.ft2O = 0 → d.ft2S ≠ 0 ∧ d.od2 = 0) ∧
       d.ft0S ≠ 0 ∧ d.ft1S ≠ 0 ∧ d.ft2S ≠ 0)
  bndIdxOf : Fin D.B → Nat
  bndIdx_lt : ∀ k : Fin D.B, bndIdxOf k < emittedBnds.length
  bndIdx_perm : ((Finset.univ : Finset (Fin D.B)).toList.map bndIdxOf).Perm (List.range emittedBnds.length)
  bnd_match : ∀ k : Fin D.B,
    let d := emittedBnds[bndIdxOf k]'(bndIdx_lt k)
    let ui := D.boundary.owner k; let uj := D.boundary.owner (D.boundary.next k)
    d.oa = eSpec.vRole ui ∧ d.ob = eSpec.vRole uj ∧ eSpec.edgeFT (ui, uj) = (4, 0, 0)
  hIntVerts :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (off + t) % sk.K
    ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map eSpec.vRole).Perm
      ((List.range sk.d).map (fun dj => m.dv.getD dj default) ++
       (List.range sk.K).map (fun t => m.sv (ring t) (execWord.getD t 0)))

/-- Helper proving uniqueness of `(u, v)` keys in `skelS3Pool sk` from the real face embedding. -/
lemma pool_unique_of_real_faces
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {sk : SkelS3} {modeId : Nat}
    (hWF : checkSkelS3WF sk = true)
    (_hModeOk : (sk.cSS = 0 ∧ (modeId = 0 ∨ modeId = 1)) ∨ (sk.cSS = 1 ∧ (modeId = 4 ∨ modeId = 5)))
    (hK : shellCount D = sk.K) (sh : Nat)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF) :
    ∀ e1 ∈ skelS3Pool sk, ∀ e2 ∈ skelS3Pool sk, e1.1 = e2.1 → e1.2.1 = e2.2.1 → e1 = e2 := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  let m := mkSkelMetaS3 sk modeId
  let sAt (idx : Nat) := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩
  let zAt (k : Nat) := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val
  let vOf (id : Nat) : Fin D.m := if id < sk.K then sAt id else zAt (id - sk.K)
  have hVOf_inj : ∀ i1 i2, i1 < sk.K + sk.d → i2 < sk.K + sk.d → vOf i1 = vOf i2 → i1 = i2 := by
    intro i1 i2 h1 h2 heq
    unfold vOf at heq
    by_cases c1 : i1 < sk.K <;> by_cases c2 : i2 < sk.K
    · simp only [c1, c2, ↓reduceIte, sAt] at heq
      have := cRing_inj_val D hT ha0 hK sh (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) heq
      rwa [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at this
    · simp only [c1, c2, ↓reduceIte] at heq
      have hs := cRing_shell D hT ha0 hK sh ⟨i1 % sk.K, Nat.mod_lt _ hKPos⟩
      exact absurd (by change sAt i1 ∈ ShellSites D at hs; rw [heq] at hs; exact hs)
        (not_mem_pair_of_disj (disjoint_shell_deep D).symm (core.deepBij _).property)
    · simp only [c1, c2, ↓reduceIte] at heq
      have hs := cRing_shell D hT ha0 hK sh ⟨i2 % sk.K, Nat.mod_lt _ hKPos⟩
      exact absurd (by change sAt i2 ∈ ShellSites D at hs; rw [heq.symm] at hs; exact hs)
        (not_mem_pair_of_disj (disjoint_shell_deep D).symm (core.deepBij _).property)
    · simp only [c1, c2, ↓reduceIte, zAt] at heq
      have hv := congrArg Fin.val (core.deepBij.injective (Subtype.ext heq))
      dsimp only at hv
      rw [Nat.mod_eq_of_lt (by omega : i1 - sk.K < sk.d), Nat.mod_eq_of_lt (by omega : i2 - sk.K < sk.d)] at hv
      omega
  have hSsoDir (i : Nat) (hi : i < sk.K) :
      let sz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
      let f := (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i, hi⟩).cast sz.symm)
      dirE f = {(sAt ((i + 1) % sk.K), sAt i), (sAt i, D.boundary.owner (cBOf D hT ha0 hK sh i)),
                (D.boundary.owner (cBOf D hT ha0 hK sh i), sAt ((i + 1) % sk.K))} := by
    have h := sso_dir_eq D hT ha0 hK sh ⟨i, hi⟩
    have hiMod : i % sk.K = i := Nat.mod_eq_of_lt hi
    simpa [sAt, hiMod] using h
  have hSsoInj (i1 i2 : Nat) (h1 : i1 < sk.K) (h2 : i2 < sk.K) :
      let sz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
      (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i1, h1⟩).cast sz.symm) =
      (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i2, h2⟩).cast sz.symm) →
      i1 = i2 := by
    intro sz heq
    have hd1 := hSsoDir i1 h1; have hd2 := hSsoDir i2 h2
    dsimp only at hd1 hd2
    have hM : (sAt ((i1 + 1) % sk.K), sAt i1) ∈ dirE ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i1, h1⟩).cast sz.symm)) := by
      rw [hd1]; simp
    have hM2 : (sAt ((i1 + 1) % sk.K), sAt i1) ∈ dirE ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i2, h2⟩).cast sz.symm)) := by
      rw [← heq]; exact hM
    rw [hd2] at hM2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM2
    rcases hM2 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
    · have := cRing_inj_val D hT ha0 hK sh (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) hb
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    · exact absurd (hb ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK sh _))
    · exact absurd (ha ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK sh _))
  -- Exact face-signature helper for `(sAt i)`, `(zAt k)`, `(owner b)`.
  have hSD_s (i : Nat) : sAt i ∈ ShellSites D ∧ sAt i ∉ DeepSites D ∧ sAt i ∉ BoundarySites D :=
    have hs := cRing_shell D hT ha0 hK sh ⟨i % sk.K, Nat.mod_lt _ hKPos⟩
    ⟨hs, not_mem_pair_of_disj (disjoint_shell_deep D) hs, not_mem_pair_of_disj (disjoint_boundary_shell D).symm hs⟩
  have hSD_z (k : Nat) : zAt k ∉ ShellSites D ∧ zAt k ∈ DeepSites D ∧ zAt k ∉ BoundarySites D :=
    have hd := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
    ⟨not_mem_pair_of_disj (disjoint_shell_deep D).symm hd, hd, not_mem_pair_of_disj (disjoint_boundary_deep D).symm hd⟩
  have hSD_b (b : Fin D.B) : D.boundary.owner b ∉ ShellSites D ∧ D.boundary.owner b ∉ DeepSites D ∧
      D.boundary.owner b ∈ BoundarySites D :=
    have hb := D.boundary.owner_boundary b
    ⟨not_mem_pair_of_disj (disjoint_boundary_shell D) hb, not_mem_pair_of_disj (disjoint_boundary_deep D) hb, hb⟩
  have hSigDDD (j : Fin sk.dddEdgeNbrs.size) : faceSig D (core.dddFace j) = (3, 0, 0) := by
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hDDD_dir j)
    dsimp only at hV h1 h2 h3
    rw [faceSig_of_three D h1 h2 h3 hV]; simp [zAt, hSD_z]
  have hSigSDD (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      faceSig D (core.sddFace i j) = (2, 1, 0) := by
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hSDD_dir i j)
    dsimp only at hV h1 h2 h3
    have hsi : cRing D hT ha0 hK sh i = sAt i.val := by simp [sAt, Nat.mod_eq_of_lt i.isLt]
    rw [faceSig_of_three D h1 h2 h3 hV, hsi]; simp [zAt, hSD_s, hSD_z]
  have hSigDSS (u : Fin sk.Kp) : faceSig D (core.dssFace u) = (1, 2, 0) := by
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hDSS_dir u)
    dsimp only at hV h1 h2 h3
    rw [faceSig_of_three D h1 h2 h3 hV]; simp [sAt, zAt, hSD_s, hSD_z]
  have hSigEar (e : Fin sk.ears.size) : faceSig D (core.earFace e) = (0, 3, 0) := by
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hEar_dir e)
    dsimp only at hV h1 h2 h3
    rw [faceSig_of_three D h1 h2 h3 hV]; simp [sAt, hSD_s]
  have hSigSSO (i : Nat) (hi : i < sk.K) :
      let sz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
      faceSig D ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i, hi⟩).cast sz.symm)) = (0, 2, 1) := by
    intro sz; have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (hSsoDir i hi)
    rw [faceSig_of_three D h1 h2 h3 hV]; simp [hSD_s, hSD_b]
  -- Helper: given an entry in `skelS3Pool sk`, classify its `(fam, face)` so `(fam, f, e.1)` uniquely fixes `e`.
  have hTag : ∀ e ∈ skelS3Pool sk, ∃ (f : D.Face),
      e.1 < sk.K + sk.d ∧ e.2.1 < sk.K + sk.d ∧
      (vOf e.1, vOf e.2.1) ∈ directedEdges (positiveTriangle f) ∧
      ((∃ j : Fin sk.dddEdgeNbrs.size, f = core.dddFace j ∧
          let (d0, d1, d2, f12, f20, f01) := sk.dddEdgeNbrs[j]
          e = (sk.K + d1, sk.K + d2, 1, f12, 0) ∨ e = (sk.K + d2, sk.K + d0, 1, f20, 0) ∨
          e = (sk.K + d0, sk.K + d1, 1, f01, 0)) ∨
       (∃ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size), f = core.sddFace i j ∧
          let (du, dv, fd, fsv, fsu) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
          e = (sk.K + du, sk.K + dv, 3, fd, 0) ∨ e = (sk.K + dv, i.val, 3, fsv, 0) ∨
          e = (i.val, sk.K + du, 3, fsu, 0)) ∨
       (∃ (u : Fin sk.Kp), f = core.dssFace u ∧
          let fu := sk.i2f.getD u.val 0; let fv := sk.i2f.getD ((u.val + 1) % sk.Kp) 0
          let fPrev := sk.i2f.getD ((u.val + sk.Kp - 1) % sk.Kp) 0
          let fNext := sk.i2f.getD ((u.val + 2) % sk.Kp) 0
          let zp (i : Nat) : Int := if !(sk.cSS == 1) then (if sk.hShell.getD i 0 ≥ 4 then 1 else 0)
            else (if sk.portType.getD i 0 ≥ 1 then 1 else 0)
          let dj := sk.dssDeep.getD u.val 0
          let ls := sk.dssLeftIsSdd.getD u.val false; let rs := sk.dssRightIsSdd.getD u.val false
          let earHere := (sk.cSS == 1) && (sk.ears.any fun (r, _) => r == u.val)
          e = (fv, sk.K + dj, 2, if rs then 3 else 2, if rs then 0 else zp fu - zp fNext) ∨
          e = (sk.K + dj, fu, 2, if ls then 3 else 2, if ls then 0 else zp fv - zp fPrev) ∨
          e = (fu, fv, 2, if earHere then 6 else 5, 0)) ∨
       (∃ (er : Fin sk.ears.size), f = core.earFace er ∧
          let (rep, fm) := sk.ears[er]
          let fu := sk.i2f.getD rep 0; let fv := sk.i2f.getD ((rep + 1) % sk.Kp) 0
          e = (fm, fv, 6, 5, 0) ∨ e = (fv, fu, 6, 2, 0) ∨ e = (fu, fm, 6, 5, 0)) ∨
       (∃ (i : Nat) (hi : i < sk.K),
          let sz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
          f = (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false ⟨i, hi⟩).cast sz.symm) ∧
          e = ((i + 1) % sk.K, i, 5,
            if sk.cSS == 1 && sk.ears.any (fun (r, fm) => let fu := sk.i2f.getD r 0; i == fu || i == fm)
            then 6 else 2, 0))) := by
    have hI2fLt : ∀ u < sk.Kp, sk.i2f.getD u 0 < sk.K := by
      intro u hu
      by_cases h1 : sk.cSS = 1
      · obtain ⟨_, fm, _, _, _, _, _, hEq, _⟩ := P.hCSS1_ear h1
        have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
        have hm : sk.i2f.getD u 0 ∈ (List.range sk.K).filter (· != fm) := by
          rw [← hEq, show sk.i2f.getD u 0 = sk.i2f[u]'hu' by simp [Array.getD, hu']]; exact List.getElem_mem _
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      · have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
        obtain ⟨_, hKp, hEq⟩ := P.hCSS0 h0
        have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
        have hm : sk.i2f.getD u 0 ∈ List.range sk.K := by
          rw [← hEq, show sk.i2f.getD u 0 = sk.i2f[u]'hu' by simp [Array.getD, hu']]; exact List.getElem_mem _
        exact List.mem_range.mp hm
    have hvS (i : Nat) (hi : i < sk.K) : vOf i = sAt i := ite_eq_left hi
    have hvZ (d : Nat) : vOf (sk.K + d) = zAt d := by simp [vOf]
    intro e he
    unfold skelS3Pool skelS3AbstractEdges at he
    rcases List.mem_append.mp he with hA | hSh
    · rcases List.mem_append.mp hA with h123 | hEar
      · rcases List.mem_append.mp h123 with h12 | hDSS
        · rcases List.mem_append.mp h12 with hDDD | hSDD
          · obtain ⟨x, hx, hxE⟩ := List.mem_flatMap.mp hDDD
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hdt := P.hDDD_lt _ hx
            simp only [Array.getElem_toList] at hdt
            let jF : Fin sk.dddEdgeNbrs.size := ⟨j, by simpa using hj⟩
            have hD := dirE_mem_of_eq D (core.hDDD_dir jF)
            have hdt' : sk.dddEdgeNbrs[jF].1 < sk.d ∧ sk.dddEdgeNbrs[jF].2.1 < sk.d ∧ sk.dddEdgeNbrs[jF].2.2.1 < sk.d :=
              ⟨hdt.1, hdt.2.1, hdt.2.2.1⟩
            have hxE' : e = (sk.K + sk.dddEdgeNbrs[jF].2.1, sk.K + sk.dddEdgeNbrs[jF].2.2.1, 1, sk.dddEdgeNbrs[jF].2.2.2.1, 0) ∨
                e = (sk.K + sk.dddEdgeNbrs[jF].2.2.1, sk.K + sk.dddEdgeNbrs[jF].1, 1, sk.dddEdgeNbrs[jF].2.2.2.2.1, 0) ∨
                e = (sk.K + sk.dddEdgeNbrs[jF].1, sk.K + sk.dddEdgeNbrs[jF].2.1, 1, sk.dddEdgeNbrs[jF].2.2.2.2.2, 0) := by
              simpa [Array.getElem_toList, jF] using hxE
            refine ⟨core.dddFace jF, ?_, ?_, ?_, Or.inl ⟨jF, rfl, ?_⟩⟩
            · rcases hxE' with rfl | rfl | rfl <;> exact (by dsimp only; omega)
            · rcases hxE' with rfl | rfl | rfl <;> exact (by dsimp only; omega)
            · rcases hxE' with rfl | rfl | rfl <;> simp only [hvZ]
              · exact hD.2.1
              · exact hD.2.2
              · exact hD.1
            · exact hxE'
          · obtain ⟨i, hiR, hiE⟩ := List.mem_flatMap.mp hSDD
            have hi : i < sk.K := List.mem_range.mp hiR
            obtain ⟨x, hx, hxE⟩ := List.mem_flatMap.mp hiE
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hst := P.hSDD_lt i hi _ hx
            simp only [Array.getElem_toList] at hst
            let iF : Fin sk.K := ⟨i, hi⟩
            let jF : Fin (sk.sddEdgeNbrs.getD i #[]).size := ⟨j, by simpa using hj⟩
            have hD := dirE_mem_of_eq D (core.hSDD_dir iF jF)
            have hsi : cRing D hT ha0 hK sh iF = sAt i := by simp [sAt, iF, Nat.mod_eq_of_lt hi]
            have hGet : (sk.sddEdgeNbrs.getD i #[]).getD j default = (sk.sddEdgeNbrs.getD i #[])[j]'(by simpa using hj) := by
              simp only [Array.getD, show j < (sk.sddEdgeNbrs.getD i #[]).size by simpa using hj, ↓reduceDIte]; rfl
            have hst' : ((sk.sddEdgeNbrs.getD i #[]).getD j default).1 < sk.d ∧
                ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.1 < sk.d := by
              rw [hGet]; exact ⟨hst.1, hst.2.1⟩
            dsimp only at hD; rw [hsi] at hD
            have hxE' : e = (sk.K + ((sk.sddEdgeNbrs.getD i #[]).getD j default).1,
                  sk.K + ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.1, 3,
                  ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.2.1, 0) ∨
                e = (sk.K + ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.1, i, 3,
                  ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.2.2.1, 0) ∨
                e = (i, sk.K + ((sk.sddEdgeNbrs.getD i #[]).getD j default).1, 3,
                  ((sk.sddEdgeNbrs.getD i #[]).getD j default).2.2.2.2, 0) := by
              rw [hGet]; simpa [Array.getElem_toList] using hxE
            refine ⟨core.sddFace iF jF, ?_, ?_, ?_, Or.inr (Or.inl ⟨iF, jF, rfl, ?_⟩)⟩
            · rcases hxE' with rfl | rfl | rfl <;> exact (by dsimp only; omega)
            · rcases hxE' with rfl | rfl | rfl <;> exact (by dsimp only; omega)
            · rcases hxE' with rfl | rfl | rfl <;> simp only [hvZ, hvS i hi]
              · exact hD.2.1
              · exact hD.2.2
              · exact hD.1
            · exact hxE'
        · obtain ⟨u, huR, huE⟩ := List.mem_flatMap.mp hDSS
          have hu : u < sk.Kp := List.mem_range.mp huR
          have hKpPos : 0 < sk.Kp := by omega
          have hfu : sk.i2f.getD u 0 < sk.K := hI2fLt u hu
          have hfv : sk.i2f.getD ((u + 1) % sk.Kp) 0 < sk.K := hI2fLt _ (Nat.mod_lt _ hKpPos)
          have hdj : sk.dssDeep.getD u 0 < sk.d := P.hDSS_lt u hu
          let uF : Fin sk.Kp := ⟨u, hu⟩
          have hD := dirE_mem_of_eq D (core.hDSS_dir uF)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huE
          refine ⟨core.dssFace uF, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨uF, rfl, ?_⟩))⟩
          · rcases huE with rfl | rfl | rfl <;> dsimp only <;> omega
          · rcases huE with rfl | rfl | rfl <;> dsimp only <;> omega
          · rcases huE with rfl | rfl | rfl <;> simp only [hvZ, hvS _ hfu, hvS _ hfv]
            · exact hD.2.1
            · exact hD.2.2
            · exact hD.1
          · simpa [uF] using huE
      · obtain ⟨x, hx, hxE⟩ := List.mem_flatMap.mp hEar
        obtain ⟨er, her, rfl⟩ := List.getElem_of_mem hx
        have hc1 : sk.cSS = 1 := by
          by_contra hn; have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
          have := (P.hCSS0 h0).1; simp only [Array.length_toList] at her; omega
        obtain ⟨rep, fm, hEL, hKp1, hRepLt, hFmEq, hFvEq, _, _⟩ := P.hCSS1_ear hc1
        have hKpPos : 0 < sk.Kp := by omega
        have hErVal : sk.ears.toList[er] = (rep, fm) := by
          have hl : er = 0 := by
            have : sk.ears.toList.length = 1 := by rw [hEL]; rfl
            omega
          simp [hl, hEL]
        have hErValA : sk.ears[er]'(by simpa using her) = (rep, fm) := by simpa [Array.getElem_toList] using hErVal
        have hfu : sk.i2f.getD rep 0 < sk.K := hI2fLt rep hRepLt
        have hfv : sk.i2f.getD ((rep + 1) % sk.Kp) 0 < sk.K := hI2fLt _ (Nat.mod_lt _ hKpPos)
        have hfm : fm < sk.K := hFmEq ▸ Nat.mod_lt _ hKPos
        let erF : Fin sk.ears.size := ⟨er, by simpa using her⟩
        have hD := dirE_mem_of_eq D (core.hEar_dir erF)
        dsimp only at hD
        have hErFVal : sk.ears[erF] = (rep, fm) := hErValA
        have hErGet : sk.ears.toList.get ⟨erF.val, by simp [erF.isLt]⟩ = (rep, fm) := hErVal
        rw [hErGet] at hD
        simp only [Array.getElem_toList, hErValA] at hxE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxE
        refine ⟨core.earFace erF, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨erF, rfl, ?_⟩)))⟩
        · rcases hxE with rfl | rfl | rfl <;> dsimp only <;> omega
        · rcases hxE with rfl | rfl | rfl <;> dsimp only <;> omega
        · rcases hxE with rfl | rfl | rfl <;> simp only [hvS _ hfu, hvS _ hfv, hvS _ hfm]
          · exact hD.2.1
          · exact hD.2.2
          · exact hD.1
        · simp only [hErFVal]; exact hxE
    · obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hSh
      have hi : i < sk.K := List.mem_range.mp hiR
      have hD := dirE_mem_of_eq D (hSsoDir i hi)
      refine ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ hKPos) (Nat.le_add_right _ _),
        Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _), ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)))⟩
      rw [hvS _ (Nat.mod_lt _ hKPos), hvS i hi]; exact hD.1
  intro e1 he1 e2 he2 h1 h2
  obtain ⟨f1, h1a, h1b, hm1, hc1⟩ := hTag e1 he1
  obtain ⟨f2, h2a, h2b, hm2, hc2⟩ := hTag e2 he2
  rw [h1, h2] at hm1
  have hFEq : f1 = f2 := directed_edge_unique D.normalizedCover f1 f2 (vOf e2.1, vOf e2.2.1) hm1 hm2
  have hSigEq : faceSig D f1 = faceSig D f2 := congrArg (faceSig D) hFEq
  rcases hc1 with ⟨j1, rfl, ho1⟩ | ⟨i1, j1, rfl, ho1⟩ | ⟨u1, rfl, ho1⟩ | ⟨er1, rfl, ho1⟩ | ⟨i1, hi1, rfl, ho1⟩ <;>
  rcases hc2 with ⟨j2, rfl, ho2⟩ | ⟨i2, j2, rfl, ho2⟩ | ⟨u2, rfl, ho2⟩ | ⟨er2, rfl, ho2⟩ | ⟨i2, hi2, rfl, ho2⟩
  · have hj := core.hDDD_inj hFEq; subst hj
    have hMemJ : sk.dddEdgeNbrs[j1] ∈ sk.dddEdgeNbrs.toList := by
      have := List.getElem_mem (l := sk.dddEdgeNbrs.toList) (n := j1.val) (by simp [j1.isLt])
      simp [Array.getElem_toList] at this ⊢
    have ⟨_, _, _, hd01, hd12, hd02, _, _, _⟩ := P.hDDD_lt _ hMemJ
    rcases hx : sk.dddEdgeNbrs[j1] with ⟨d0, d1, d2, f12, f20, f01⟩
    rw [hx] at hd01 hd12 hd02 ho1 ho2; dsimp only at hd01 hd12 hd02 ho1 ho2
    rcases ho1 with rfl | rfl | rfl <;> rcases ho2 with rfl | rfl | rfl <;> first | rfl | omega
  · simp [hSigDDD, hSigSDD] at hSigEq
  · simp [hSigDDD, hSigDSS] at hSigEq
  · simp [hSigDDD, hSigEar] at hSigEq
  · simp [hSigDDD, hSigSSO i2 hi2] at hSigEq
  · simp [hSigSDD, hSigDDD] at hSigEq
  · have ⟨hi, hj⟩ := core.hSDD_inj i1 i2 j1 j2 hFEq; subst hi
    have hj' : j1 = j2 := Fin.ext hj; subst hj'
    have hMemS : (sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default ∈ (sk.sddEdgeNbrs.getD i1.val #[]).toList := by
      have hjL : j1.val < (sk.sddEdgeNbrs.getD i1.val #[]).size := j1.isLt
      have h1 : (sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default = (sk.sddEdgeNbrs.getD i1.val #[]).toList[j1.val]'(by simpa using hjL) := by
        simp only [Array.getD, dite_eq_left hjL, Array.getElem_toList]; rfl
      rw [h1]; exact List.getElem_mem _
    have ⟨_, _, hduv, _, _, _⟩ := P.hSDD_lt i1.val i1.isLt _ hMemS
    rcases hx : (sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default with ⟨du, dv, fd, fsv, fsu⟩
    rw [hx] at hduv ho1 ho2; dsimp only at hduv ho1 ho2
    have hK := i1.isLt
    rcases ho1 with rfl | rfl | rfl <;> rcases ho2 with rfl | rfl | rfl <;> first | rfl | omega
  · simp [hSigSDD, hSigDSS] at hSigEq
  · simp [hSigSDD, hSigEar] at hSigEq
  · simp [hSigSDD, hSigSSO i2 hi2] at hSigEq
  · simp [hSigDSS, hSigDDD] at hSigEq
  · simp [hSigDSS, hSigSDD] at hSigEq
  · have hu := core.hDSS_inj hFEq; subst hu
    have ⟨_, hne1, _, hne2⟩ := faceSig_of_dirE D (core.hDSS_dir u1)
    have hfuNe : sk.i2f.getD u1.val 0 ≠ sk.i2f.getD ((u1.val + 1) % sk.Kp) 0 := by
      intro heq; apply hne1; simp [heq]
    have hfuLt : sk.i2f.getD u1.val 0 < sk.K := by
      have huSz : u1.val < sk.i2f.size := P.hI2fSz.symm ▸ u1.isLt
      have hG : sk.i2f.getD u1.val 0 = sk.i2f[u1.val]'huSz := by simp [Array.getD, huSz]
      by_cases hc : sk.cSS = 1
      · obtain ⟨_, fm, _, _, _, _, _, hEq, _⟩ := P.hCSS1_ear hc
        have hm : sk.i2f.getD u1.val 0 ∈ (List.range sk.K).filter (· != fm) := by
          rw [← hEq, hG]; exact List.getElem_mem _
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      · have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
        obtain ⟨_, _, hEq⟩ := P.hCSS0 h0
        have hm : sk.i2f.getD u1.val 0 ∈ List.range sk.K := by
          rw [← hEq, hG]; exact List.getElem_mem _
        exact List.mem_range.mp hm
    have hfvLt : sk.i2f.getD ((u1.val + 1) % sk.Kp) 0 < sk.K := by
      have hKpP : 0 < sk.Kp := by have := u1.isLt; omega
      have huSz : (u1.val + 1) % sk.Kp < sk.i2f.size := P.hI2fSz.symm ▸ Nat.mod_lt _ hKpP
      have hG : sk.i2f.getD ((u1.val + 1) % sk.Kp) 0 = sk.i2f[(u1.val + 1) % sk.Kp]'huSz := by simp [Array.getD, huSz]
      by_cases hc : sk.cSS = 1
      · obtain ⟨_, fm, _, _, _, _, _, hEq, _⟩ := P.hCSS1_ear hc
        have hm : sk.i2f.getD ((u1.val + 1) % sk.Kp) 0 ∈ (List.range sk.K).filter (· != fm) := by
          rw [← hEq, hG]; exact List.getElem_mem _
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      · have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
        obtain ⟨_, _, hEq⟩ := P.hCSS0 h0
        have hm : sk.i2f.getD ((u1.val + 1) % sk.Kp) 0 ∈ List.range sk.K := by
          rw [← hEq, hG]; exact List.getElem_mem _
        exact List.mem_range.mp hm
    rcases ho1 with rfl | rfl | rfl <;> rcases ho2 with rfl | rfl | rfl <;> first | rfl | omega
  · simp [hSigDSS, hSigEar] at hSigEq
  · simp [hSigDSS, hSigSSO i2 hi2] at hSigEq
  · simp [hSigEar, hSigDDD] at hSigEq
  · simp [hSigEar, hSigSDD] at hSigEq
  · simp [hSigEar, hSigDSS] at hSigEq
  · have her := core.hEar_inj hFEq; subst her
    have hc1 : sk.cSS = 1 := by
      by_contra hn; have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
      have := (P.hCSS0 h0).1; have := er1.isLt; omega
    obtain ⟨rep, fm, hEL, hKp1, hRepLt, hFmEq, _, hI2fEq, _⟩ := P.hCSS1_ear hc1
    have hErV : sk.ears[er1] = (rep, fm) := by
      have hl : er1.val = 0 := by
        have : sk.ears.toList.length = 1 := by rw [hEL]; rfl
        have hlt := er1.isLt; simp only [Array.length_toList] at this; omega
      have hT : sk.ears.toList[er1.val]'(by simp [er1.isLt]) = (rep, fm) := by
        simp [hl, hEL]
      simp [Array.getElem_toList] at hT ⊢; exact hT
    have hKpP : 0 < sk.Kp := by omega
    have hfuLt : sk.i2f.getD rep 0 < sk.K := by
      have hSz : rep < sk.i2f.size := P.hI2fSz.symm ▸ hRepLt
      have hm : sk.i2f.getD rep 0 ∈ (List.range sk.K).filter (· != fm) := by
        rw [← hI2fEq, show sk.i2f.getD rep 0 = sk.i2f[rep]'hSz by simp [Array.getD, hSz]]; exact List.getElem_mem _
      exact List.mem_range.mp (List.mem_filter.mp hm).1
    have hfvLt : sk.i2f.getD ((rep + 1) % sk.Kp) 0 < sk.K := by
      have hSz : (rep + 1) % sk.Kp < sk.i2f.size := P.hI2fSz.symm ▸ Nat.mod_lt _ hKpP
      have hm : sk.i2f.getD ((rep + 1) % sk.Kp) 0 ∈ (List.range sk.K).filter (· != fm) := by
        rw [← hI2fEq, show sk.i2f.getD ((rep + 1) % sk.Kp) 0 = sk.i2f[(rep + 1) % sk.Kp]'hSz by simp [Array.getD, hSz]]; exact List.getElem_mem _
      exact List.mem_range.mp (List.mem_filter.mp hm).1
    have hfmLt : fm < sk.K := hFmEq ▸ Nat.mod_lt _ hKPos
    have ⟨_, hne1, hne2, hne3⟩ := faceSig_of_dirE D (core.hEar_dir er1)
    dsimp only at hne1 hne2 hne3
    have hErG : sk.ears.toList.get ⟨er1.val, by simp [er1.isLt]⟩ = (rep, fm) := by
      rw [← hErV]; exact Array.getElem_toList _
    rw [hErG] at hne1 hne2 hne3
    have h12 : sk.i2f.getD rep 0 ≠ fm := fun heq => hne1 (by simp [heq])
    have h23 : fm ≠ sk.i2f.getD ((rep + 1) % sk.Kp) 0 := fun heq => hne2 (by simp [heq])
    have h13 : sk.i2f.getD rep 0 ≠ sk.i2f.getD ((rep + 1) % sk.Kp) 0 := fun heq => hne3 (by simp [heq])
    simp only [hErV] at ho1 ho2
    rcases ho1 with rfl | rfl | rfl <;> rcases ho2 with rfl | rfl | rfl <;> first | rfl | omega
  · simp [hSigEar, hSigSSO i2 hi2] at hSigEq
  · simp [hSigSSO i1 hi1, hSigDDD] at hSigEq
  · simp [hSigSSO i1 hi1, hSigSDD] at hSigEq
  · simp [hSigSSO i1 hi1, hSigDSS] at hSigEq
  · simp [hSigSSO i1 hi1, hSigEar] at hSigEq
  · have hi := hSsoInj i1 i2 hi1 hi2 hFEq; subst hi; rw [ho1, ho2]

lemma triple_rot {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma prev_next_eq {K q : Nat} (hq : q < K) : ((q + 1) % K + K - 1) % K = q := by
  by_cases c : q + 1 < K
  · rw [Nat.mod_eq_of_lt c, show q + 1 + K - 1 = q + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  · rw [show q + 1 = K by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega

lemma cBOf_eq_after_zeros
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) (hK3 : 3 ≤ K)
    (shExec : Nat) (execWord : List Nat) (hWLen : execWord.length = K) (hWSum : 0 < execWord.sum)
    (hWord : ∀ t : Fin K, fanDegree D (cRing D hT ha0 hK shExec t) = execWord.getD t.val 0)
    {t : Nat} (ht : t < K) :
    ∃ d, d < K ∧ 0 < execWord.getD ((t + 1 + d) % K) 0 ∧
      cBOf D hT ha0 hK shExec ((t + d) % K) = cBOf D hT ha0 hK shExec t := by
  have hKPos : 0 < K := by omega
  obtain ⟨d, hdLt, hdPos, hZero⟩ := exists_pos_after_cyc hKPos execWord hWLen hWSum ((t + 1) % K)
  refine ⟨d, hdLt, by rwa [Nat.mod_add_mod] at hdPos, ?_⟩
  have hW : ∀ j, j ≤ d → cBOf D hT ha0 hK shExec ((t + j) % K) = cBOf D hT ha0 hK shExec t := by
    intro j hj; induction j with
    | zero => simp [Nat.mod_eq_of_lt ht]
    | succ j' ih =>
      set q := (t + j') % K
      have hqN : (q + 1) % K = (t + (j' + 1)) % K := by
        dsimp only [q]; rw [Nat.mod_add_mod, Nat.add_assoc]
      have hGJ0 : execWord.getD ((t + 1 + j') % K) 0 = 0 := by
        have hZ := hZero j' (by omega); rwa [Nat.mod_add_mod] at hZ
      have hIdx : (t + 1 + j') % K = (q + 1) % K := by rw [hqN]; congr 1; omega
      have hSt := (clean_outer_step D hT ha0 hClean hK shExec ⟨(q + 1) % K, Nat.mod_lt _ hKPos⟩).1
      dsimp only at hSt
      have hQ0 : fanDegree D (cRing D hT ha0 hK shExec ⟨(q + 1) % K, Nat.mod_lt _ hKPos⟩) = 0 := by
        rw [hWord ⟨(q + 1) % K, Nat.mod_lt _ hKPos⟩]; change execWord.getD ((q + 1) % K) 0 = 0
        rw [← hIdx]; exact hGJ0
      rw [hQ0, ownerStep_zero_eq] at hSt
      rw [prev_next_eq (Nat.mod_lt _ hKPos)] at hSt
      exact hqN ▸ hSt.symm.trans (ih (by omega))
  exact hW d le_rfl

set_option maxHeartbeats 2000000 in
/-- Unified outer-ring builder taking `SkelS3CoreAlign` and producing `S3OuterCore`
for ALL `d ∈ {2, 3, 4, 5}`, `cSS ∈ {0, 1}`, `modeId ∈ {0, 1, 4, 5}`, `isZMode ∈ {false, true}`. -/
noncomputable def buildS3OuterCore
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat) (isZMode : Bool)
    (execWord : List Nat) (path : Nat → Nat × Nat)
    (hWF : checkSkelS3WF sk = true)
    (hModeOk : (sk.cSS = 0 ∧ (modeId = 0 ∨ modeId = 1)) ∨ (sk.cSS = 1 ∧ (modeId = 4 ∨ modeId = 5)))
    (hModeNo4 : isZMode = false → modeId ≠ 4)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = sk.K) (sh : Nat)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (hWLen : execWord.length = sk.K) (hWSum : 0 < execWord.sum)
    (hPathMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax)
    (hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t))
    (hWord :
      let off := if sk.cSS == 1 then (mkSkelMetaS3 sk modeId).fu else 0
      ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK ((sh + off) % sk.K) t) = execWord.getD t.val 0) :
    let off := if sk.cSS == 1 then (mkSkelMetaS3 sk modeId).fu else 0
    S3OuterCore D sk modeId isZMode execWord path off := by
  intro off
  have P := skelS3WFProps_of_check hWF
  have hK3 : 3 ≤ sk.K := P.hK3
  have hKPos : 0 < sk.K := by omega
  let m : SkelMetaS3 := mkSkelMetaS3 sk modeId
  have hMMode : m.modeId = modeId := by
    dsimp only [m]; unfold mkSkelMetaS3; dsimp only; split_ifs <;> rfl
  let ring (t : Nat) : Nat := (off + t) % sk.K
  let shExec : Nat := (sh + off) % sk.K
  have hShExecRing (t : Nat) :
      cRing D hT ha0 hK shExec ⟨t % sk.K, Nat.mod_lt _ hKPos⟩ =
      cRing D hT ha0 hK sh ⟨ring t, Nat.mod_lt _ hKPos⟩ :=
    cRing_shift_eq D hT ha0 hK sh off t
  have hShExecRingLt (t : Nat) (ht : t < sk.K) :
      cRing D hT ha0 hK shExec ⟨t, ht⟩ =
      cRing D hT ha0 hK sh ⟨ring t, Nat.mod_lt _ hKPos⟩ := by
    have := hShExecRing t; simpa [Nat.mod_eq_of_lt ht] using this
  let sAt (idx : Nat) : Fin D.m := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩
  let zAt (k : Nat) : Fin D.m := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).val
  let gOf (t : Nat) : Nat := execWord.getD t 0
  have hGFan (t : Fin sk.K) : fanDegree D (cRing D hT ha0 hK shExec t) = gOf t.val := hWord t
  have hGLtB (t : Nat) (ht : t < sk.K) : gOf t < D.B := by
    rw [← hGFan ⟨t, ht⟩]; exact fanDeg_lt_B D hT ha0 hClean hK shExec ⟨t, ht⟩ (by omega)
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hPart := clean_bnd_partition D hT ha0 hClean hK shExec (by omega)
  have hPartSum : ((List.range sk.K).map gOf).sum = D.B := by
    have h1 : (∑ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK shExec t)) = D.B := hPart.1
    rw [← h1, show (∑ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK shExec t)) =
        ∑ t : Fin sk.K, gOf t.val from Finset.sum_congr rfl fun t _ => hGFan t]
    have h2 : (∑ t : Fin sk.K, gOf t.val) = ((List.finRange sk.K).map fun t : Fin sk.K => gOf t.val).sum := by
      simp [Fin.sum_univ_def]
    rw [h2, show (List.finRange sk.K).map (fun t : Fin sk.K => gOf t.val) = (List.range sk.K).map gOf by
      apply List.ext_getElem (by simp); intro i h1' h2'; simp]
  -- Unique `(t, r)` owning boundary edge `k: Fin D.B`.
  have hBndOwner (k : Fin D.B) := hPart.2 k
  let bndTagOf (k : Fin D.B) : Σ t : Fin sk.K, Fin (fanDegree D (cRing D hT ha0 hK shExec t)) :=
    (hBndOwner k).choose
  have hBndTagSpec (k : Fin D.B) :
      ownerStep D (bndTagOf k).2.val (cBOf D hT ha0 hK shExec (((bndTagOf k).1.val + sk.K - 1) % sk.K)) = k :=
    (hBndOwner k).choose_spec.1
  have hBndTagUniq (t : Fin sk.K) (r : Nat) (hr : r < gOf t.val) :
      let k := ownerStep D r (cBOf D hT ha0 hK shExec ((t.val + sk.K - 1) % sk.K))
      (bndTagOf k).1 = t ∧ (bndTagOf k).2.val = r := by
    intro k
    have hr' : r < fanDegree D (cRing D hT ha0 hK shExec t) := by rw [hGFan t]; exact hr
    have hU := (hBndOwner k).choose_spec.2 ⟨t, ⟨r, hr'⟩⟩ rfl
    exact ⟨congrArg (fun p => p.1) hU.symm, congrArg (fun p => p.2.val) hU.symm⟩
  -- Concrete boundary vertex role `bndRole: Fin D.B → V301`.
  let bndRole (k : Fin D.B) : V301 :=
    let tr := bndTagOf k
    if tr.2.val = 0 then
      let prev := (tr.1.val + sk.K - 1) % sk.K
      oRStep m (ring prev) (path prev) (path tr.1.val)
    else
      o3MidStep m (ring tr.1.val) (gOf tr.1.val) tr.2.val
  have hBndRole_cBOf (t : Nat) (ht : t < sk.K) :
      bndRole (cBOf D hT ha0 hK shExec t) = oRStep m (ring t) (path t) (path ((t + 1) % sk.K)) := by
    obtain ⟨d, _, hdPos, hEnd⟩ := cBOf_eq_after_zeros D hT ha0 hClean hK hK3 shExec execWord hWLen hWSum hWord ht
    set t' := (t + 1 + d) % sk.K
    have ht' : t' < sk.K := Nat.mod_lt _ hKPos
    have hPrevEq : (t' + sk.K - 1) % sk.K = (t + d) % sk.K := by
      have h1 : ((t + d) % sk.K + 1) % sk.K = t' := by
        dsimp only [t']; rw [Nat.mod_add_mod]; congr 1; omega
      have hP : (((t + d) % sk.K + 1) % sk.K + sk.K - 1) % sk.K = (t + d) % sk.K :=
        prev_next_eq (Nat.mod_lt _ hKPos)
      rw [h1] at hP; exact hP
    have hBEq : cBOf D hT ha0 hK shExec ((t' + sk.K - 1) % sk.K) = cBOf D hT ha0 hK shExec t := by
      rw [hPrevEq]; exact hEnd
    have hPos' : 0 < gOf t' := hdPos
    have hK0 : ownerStep D 0 (cBOf D hT ha0 hK shExec ((t' + sk.K - 1) % sk.K)) = cBOf D hT ha0 hK shExec t := by
      rw [ownerStep_zero_eq, hBEq]
    have ⟨ht1, hr1⟩ := hBndTagUniq ⟨t', ht'⟩ 0 hPos'
    rw [hK0] at ht1 hr1
    change (if (bndTagOf (cBOf D hT ha0 hK shExec t)).2.val = 0 then _ else _) = _
    rw [hr1, ite_eq_left rfl, ht1]
    dsimp only
    have hNxt : ((t' + sk.K - 1) % sk.K + 1) % sk.K = t' := by
      rw [Nat.mod_add_mod, show t' + sk.K - 1 + 1 = t' + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht']
    have hEq := oRStep_eq_of_cBOf_eq D hT ha0 hClean hK hK3 shExec off hWSum hWLen hWord hPathFst hPathNxt
      (Nat.mod_lt _ hKPos) ht hBEq
    rw [hNxt] at hEq
    exact hEq
  have hBndRole_oL (t : Nat) (ht : t < sk.K) (hg1 : gOf t = 1) :
      bndRole (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)) =
      oLStep m isZMode (ring ((t + sk.K - 1) % sk.K)) (path t) := by
    have hPrev : (t + sk.K - 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
    have hNxt : ((t + sk.K - 1) % sk.K + 1) % sk.K = t := by
      rw [Nat.mod_add_mod, show t + sk.K - 1 + 1 = t + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    rw [hBndRole_cBOf _ hPrev, hNxt]
    have hPN : path t ∈ nextStatesS3 isZMode m.modeId gMax (path ((t + sk.K - 1) % sk.K)) := by
      rw [hMMode]; have := hPathNxt ((t + sk.K - 1) % sk.K); rwa [hNxt] at this
    have hPF : (path t).1 = 1 := (hPathFst t ht).trans hg1
    exact (schema3_oL_eq_prev_oR (hMMode ▸ hModeNo4) (hMMode ▸ hPathMem _) hPN hPF).symm
  have hBndRole_o3 (t : Nat) (ht : t < sk.K) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < gOf t) :
      bndRole (ownerStep D r (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K))) =
      o3MidStep m (ring t) (gOf t) r := by
    have ⟨ht1, hrEq⟩ := hBndTagUniq ⟨t, ht⟩ r hr2
    change (if (bndTagOf _).2.val = 0 then _ else _) = _
    rw [hrEq, ite_eq_right (by omega : r ≠ 0), ht1]
  -- Concrete `siteId: Fin D.m → Option Nat` and `vRole: Fin D.m → V301`.
  let siteId (v : Fin D.m) : Option Nat :=
    if hD : ∃ j : Fin sk.d, (core.deepBij j).val = v then some (sk.K + hD.choose.val)
    else if hS : ∃ p : Fin sk.K, cRing D hT ha0 hK sh p = v then some hS.choose.val
    else none
  have hSiteId_z (k : Nat) : siteId (zAt k) = some (sk.K + k % sk.d) := by
    have hD : ∃ j : Fin sk.d, (core.deepBij j).val = zAt k := ⟨⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩, rfl⟩
    simp only [siteId, hD, ↓reduceDIte]
    have := core.deepBij.injective (Subtype.ext hD.choose_spec)
    rw [this]
  have hSiteId_s (idx : Nat) : siteId (sAt idx) = some (idx % sk.K) := by
    have hND : ¬∃ j : Fin sk.d, (core.deepBij j).val = sAt idx := by
      rintro ⟨j, hj⟩
      exact not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh _) (hj ▸ (core.deepBij j).property)
    have hS : ∃ p : Fin sk.K, cRing D hT ha0 hK sh p = sAt idx := ⟨⟨idx % sk.K, Nat.mod_lt _ hKPos⟩, rfl⟩
    simp only [siteId, hND, ↓reduceDIte, hS]
    rw [cRing_inj D hT ha0 hK sh hS.choose_spec]
  have hSiteId_b (b : Fin D.B) : siteId (D.boundary.owner b) = none := by
    have hND : ¬∃ j : Fin sk.d, (core.deepBij j).val = D.boundary.owner b := by
      rintro ⟨j, hj⟩
      exact not_mem_pair_of_disj (disjoint_boundary_deep D) (D.boundary.owner_boundary b) (hj ▸ (core.deepBij j).property)
    have hNS : ¬∃ p : Fin sk.K, cRing D hT ha0 hK sh p = D.boundary.owner b := by
      rintro ⟨p, hp⟩
      exact not_mem_pair_of_disj (disjoint_boundary_shell D) (D.boundary.owner_boundary b) (hp ▸ cRing_shell D hT ha0 hK sh p)
    simp only [siteId, hND, hNS, ↓reduceDIte]
  let vRole (v : Fin D.m) : V301 :=
    if hD : ∃ j : Fin sk.d, (core.deepBij j).val = v then m.dv.getD hD.choose.val default
    else if hS : ∃ t : Fin sk.K, cRing D hT ha0 hK shExec t = v then m.sv (ring hS.choose.val) (gOf hS.choose.val)
    else if hB : ∃ k : Fin D.B, D.boundary.owner k = v then bndRole hB.choose
    else default
  have hVRole_z (k : Nat) : vRole (zAt k) = m.dv.getD (k % sk.d) default := by
    have hD : ∃ j : Fin sk.d, (core.deepBij j).val = zAt k := ⟨⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩, rfl⟩
    simp only [vRole, hD, ↓reduceDIte]
    rw [core.deepBij.injective (Subtype.ext hD.choose_spec)]
  have hVRole_sExec (t : Nat) (ht : t < sk.K) :
      vRole (cRing D hT ha0 hK shExec ⟨t, ht⟩) = m.sv (ring t) (gOf t) := by
    have hND : ¬∃ j : Fin sk.d, (core.deepBij j).val = cRing D hT ha0 hK shExec ⟨t, ht⟩ := by
      rintro ⟨j, hj⟩
      exact not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK shExec _) (hj ▸ (core.deepBij j).property)
    have hS : ∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ := ⟨⟨t, ht⟩, rfl⟩
    simp only [vRole, hND, ↓reduceDIte, hS]
    rw [cRing_inj D hT ha0 hK shExec hS.choose_spec]
  have hVRole_b (b : Fin D.B) : vRole (D.boundary.owner b) = bndRole b := by
    have hND : ¬∃ j : Fin sk.d, (core.deepBij j).val = D.boundary.owner b := by
      rintro ⟨j, hj⟩
      exact not_mem_pair_of_disj (disjoint_boundary_deep D) (D.boundary.owner_boundary b) (hj ▸ (core.deepBij j).property)
    have hNS : ¬∃ t : Fin sk.K, cRing D hT ha0 hK shExec t = D.boundary.owner b := by
      rintro ⟨t, ht⟩
      exact not_mem_pair_of_disj (disjoint_boundary_shell D) (D.boundary.owner_boundary b) (ht ▸ cRing_shell D hT ha0 hK shExec t)
    have hB : ∃ k : Fin D.B, D.boundary.owner k = D.boundary.owner b := ⟨b, rfl⟩
    simp only [vRole, hND, hNS, ↓reduceDIte, hB]
    rw [D.boundary.owner_injective hB.choose_spec]
  -- Concrete `edgeFT: Fin D.m × Fin D.m → Nat × Nat × Int` with zero-pain `edgeFT_swap`.
  let sbFT (a b : Fin D.m) : Nat × Nat × Int :=
    if h1 : ∃ t : Fin sk.K, cRing D hT ha0 hK shExec t = a ∧ b = D.boundary.owner (cBOf D hT ha0 hK shExec t.val) then
      (5, if gOf h1.choose.val ≥ 1 then 4 else 5, 0)
    else if h2 : ∃ t : Fin sk.K, cRing D hT ha0 hK shExec t = a ∧
        b = D.boundary.owner (cBOf D hT ha0 hK shExec ((t.val + sk.K - 1) % sk.K)) then
      (if gOf h2.choose.val ≥ 1 then 4 else 5, 5, 0)
    else if ∃ (t : Fin sk.K) (r : Nat), cRing D hT ha0 hK shExec t = a ∧ 1 ≤ r ∧ r < gOf t.val ∧
        b = D.boundary.owner (ownerStep D r (cBOf D hT ha0 hK shExec ((t.val + sk.K - 1) % sk.K))) then
      (4, 4, 0)
    else (0, 0, 0)
  have hSbFT_cur (t : Nat) (ht : t < sk.K) :
      sbFT (cRing D hT ha0 hK shExec ⟨t, ht⟩) (D.boundary.owner (cBOf D hT ha0 hK shExec t)) =
      (5, if gOf t ≥ 1 then 4 else 5, 0) := by
    have h1 : ∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
        D.boundary.owner (cBOf D hT ha0 hK shExec t) = D.boundary.owner (cBOf D hT ha0 hK shExec t'.val) :=
      ⟨⟨t, ht⟩, rfl, rfl⟩
    simp only [sbFT, h1, ↓reduceDIte]
    have := cRing_inj D hT ha0 hK shExec h1.choose_spec.1; rw [this]
  have hSbFT_prev (t : Nat) (ht : t < sk.K) :
      sbFT (cRing D hT ha0 hK shExec ⟨t, ht⟩)
        (D.boundary.owner (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K))) =
      (if gOf t ≥ 1 then 4 else 5, 5, 0) := by
    by_cases hg0 : gOf t = 0
    · have hSame : cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K) = cBOf D hT ha0 hK shExec t := by
        have h := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
        rw [hGFan ⟨t, ht⟩, hg0, ownerStep_zero_eq] at h; exact h
      rw [hSame, hSbFT_cur t ht, hg0]; rfl
    · have hNot1 : ¬∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
          D.boundary.owner (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)) =
          D.boundary.owner (cBOf D hT ha0 hK shExec t'.val) := by
        rintro ⟨t', ht', hb⟩
        have hEq : t' = ⟨t, ht⟩ := cRing_inj D hT ha0 hK shExec ht'
        subst hEq
        have hB := D.boundary.owner_injective hb
        have hSt := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
        rw [hGFan ⟨t, ht⟩, ← hB] at hSt
        have hv := congrArg Fin.val hSt; rw [ownerStep_val] at hv
        have hgLt := hGLtB t ht
        set av := (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)).val
        have hav : av < D.B := Fin.isLt _
        by_cases c : av + gOf t < D.B
        · rw [Nat.mod_eq_of_lt c] at hv; omega
        · rw [show av + gOf t = (av + gOf t - D.B) + D.B by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : av + gOf t - D.B < D.B)] at hv; omega
      have h2 : ∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
          D.boundary.owner (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)) =
          D.boundary.owner (cBOf D hT ha0 hK shExec ((t'.val + sk.K - 1) % sk.K)) :=
        ⟨⟨t, ht⟩, rfl, rfl⟩
      simp only [sbFT, hNot1, ↓reduceDIte, h2]
      have := cRing_inj D hT ha0 hK shExec h2.choose_spec.1; rw [this]
  have hSbFT_mid (t : Nat) (ht : t < sk.K) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < gOf t) :
      sbFT (cRing D hT ha0 hK shExec ⟨t, ht⟩)
        (D.boundary.owner (ownerStep D r (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)))) = (4, 4, 0) := by
    have hgLt := hGLtB t ht
    set a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
    have hNeA : ownerStep D r a ≠ a := fun h => by
      have hv := congrArg Fin.val h; rw [ownerStep_val] at hv
      by_cases c : a.val + r < D.B
      · rw [Nat.mod_eq_of_lt c] at hv; omega
      · rw [show a.val + r = (a.val + r - D.B) + D.B by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a.val + r - D.B < D.B)] at hv; omega
    have hNeB : ownerStep D r a ≠ cBOf D hT ha0 hK shExec t := fun h => by
      have hSt := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
      rw [hGFan ⟨t, ht⟩, ← h] at hSt
      have hv := congrArg Fin.val hSt; rw [ownerStep_val, ownerStep_val] at hv
      have hMod : (a.val + gOf t) % D.B = (a.val + r) % D.B := hv
      have : (a.val + r + (gOf t - r)) % D.B = (a.val + r) % D.B := by rw [← hMod]; congr 1; omega
      set x := (a.val + r) % D.B
      have hx : x < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hMod2 : (x + (gOf t - r)) % D.B = x := by
        dsimp only [x]; rw [Nat.mod_add_mod]; exact this
      have hContra : False := by
        by_cases c : x + (gOf t - r) < D.B
        · rw [Nat.mod_eq_of_lt c] at hMod2; omega
        · rw [show x + (gOf t - r) = (x + (gOf t - r) - D.B) + D.B by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x + (gOf t - r) - D.B < D.B)] at hMod2; omega
      exact hContra
    have hNot1 : ¬∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
        D.boundary.owner (ownerStep D r a) = D.boundary.owner (cBOf D hT ha0 hK shExec t'.val) := by
      rintro ⟨t', ht', hb⟩
      have := cRing_inj D hT ha0 hK shExec ht'; subst this
      exact hNeB (D.boundary.owner_injective hb)
    have hNot2 : ¬∃ t' : Fin sk.K, cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
        D.boundary.owner (ownerStep D r a) = D.boundary.owner (cBOf D hT ha0 hK shExec ((t'.val + sk.K - 1) % sk.K)) := by
      rintro ⟨t', ht', hb⟩
      have := cRing_inj D hT ha0 hK shExec ht'; subst this
      exact hNeA (D.boundary.owner_injective hb)
    have h3 : ∃ (t' : Fin sk.K) (r' : Nat), cRing D hT ha0 hK shExec t' = cRing D hT ha0 hK shExec ⟨t, ht⟩ ∧
        1 ≤ r' ∧ r' < gOf t'.val ∧
        D.boundary.owner (ownerStep D r a) = D.boundary.owner (ownerStep D r' (cBOf D hT ha0 hK shExec ((t'.val + sk.K - 1) % sk.K))) :=
      ⟨⟨t, ht⟩, r, rfl, hr1, hr2, rfl⟩
    simp only [sbFT, hNot1, hNot2, h3, ↓reduceDIte, ↓reduceIte]
  let pool := skelS3Pool sk
  have hPoolUniq := pool_unique_of_real_faces D hT ha0 hWF hModeOk hK sh core
  let edgeFT (p : Fin D.m × Fin D.m) : Nat × Nat × Int :=
    match siteId p.1, siteId p.2 with
    | some u, some v => poolFT pool u v
    | none, none =>
      if ∃ k : Fin D.B, D.boundary.owner k = p.1 ∧ D.boundary.owner (D.boundary.next k) = p.2 then (4, 0, 0)
      else if ∃ k : Fin D.B, D.boundary.owner k = p.2 ∧ D.boundary.owner (D.boundary.next k) = p.1 then (0, 4, 0)
      else (0, 0, 0)
    | some _, none => sbFT p.1 p.2
    | none, some _ => let x := sbFT p.2 p.1; (x.2.1, x.1, -x.2.2)
  have hEdgeFT_swap : ∀ a b : Fin D.m,
      edgeFT (b, a) = ((edgeFT (a, b)).2.1, (edgeFT (a, b)).1, -(edgeFT (a, b)).2.2) := by
    intro a b
    unfold edgeFT
    cases siteId a <;> cases siteId b
    · by_cases h1 : ∃ k : Fin D.B, D.boundary.owner k = a ∧ D.boundary.owner (D.boundary.next k) = b
      · have hNot2 : ¬∃ k : Fin D.B, D.boundary.owner k = b ∧ D.boundary.owner (D.boundary.next k) = a := by
          rintro ⟨k2, hk2a, hk2b⟩; obtain ⟨k1, hk1a, hk1b⟩ := h1
          have e1 : k1 = D.boundary.next k2 := D.boundary.owner_injective (hk1a.trans hk2b.symm)
          have e2 : D.boundary.next k1 = k2 := D.boundary.owner_injective (hk1b.trans hk2a.symm)
          rw [e1] at e2; exact D.boundary.next_next_ne_self (by change 3 ≤ D.B; omega) k2 e2
        simp [h1, hNot2]
      · by_cases h2 : ∃ k : Fin D.B, D.boundary.owner k = b ∧ D.boundary.owner (D.boundary.next k) = a
        · simp [h1, h2]
        · simp [h1, h2]
    · simp
    · simp
    · exact poolFT_swap hWF hPoolUniq _ _
  let eSpec : SkelS3EdgeSpec D sk modeId := ⟨vRole, edgeFT, hEdgeFT_swap⟩
  have hEdgeFT_bb (k : Fin D.B) : eSpec.edgeFT (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = (4, 0, 0) := by
    dsimp only [eSpec, edgeFT]; rw [hSiteId_b, hSiteId_b]
    have h1 : ∃ k' : Fin D.B, D.boundary.owner k' = D.boundary.owner k ∧
        D.boundary.owner (D.boundary.next k') = D.boundary.owner (D.boundary.next k) := ⟨k, rfl, rfl⟩
    simp [h1]
  have hEdgeFT_sb (a b : Fin D.m) (id : Nat) (hIa : siteId a = some id) (hIb : siteId b = none) :
      eSpec.edgeFT (a, b) = sbFT a b := by dsimp only [eSpec, edgeFT]; rw [hIa, hIb]
  have hEdgeFT_bs (a b : Fin D.m) (id : Nat) (hIa : siteId a = none) (hIb : siteId b = some id) :
      eSpec.edgeFT (a, b) = let x := sbFT b a; (x.2.1, x.1, -x.2.2) := by
    dsimp only [eSpec, edgeFT]; rw [hIa, hIb]
  have hEdgeFT_pool {u v ftS ftO : Nat} {od : Int} (a b : Fin D.m)
      (hIa : siteId a = some u) (hIb : siteId b = some v) (hMem : (u, v, ftS, ftO, od) ∈ pool) :
      eSpec.edgeFT (a, b) = (ftS, ftO, od) := by
    dsimp only [eSpec, edgeFT]; rw [hIa, hIb]; dsimp only
    unfold poolFT
    rw [poolFind_eq_of_unique hMem hPoolUniq]
  -- Helper matching a face `f` directly from its exact positive directed edges `(v0,v1), (v1,v2), (v2,v0)`.
  let faceMatchPred (d : FaceEmitS3) (f : D.Face) : Prop :=
    ∃ v0 v1 v2 : Fin D.m,
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      eSpec.vRole v0 = d.v0 ∧ eSpec.vRole v1 = d.v1 ∧ eSpec.vRole v2 = d.v2 ∧
      (let p0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)
       let p1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)
       let p2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)
       ((eSpec.edgeFT p0 = (d.ft0S, d.ft0O, d.od0) ∧ eSpec.vRole p0.1 = d.e0u ∧ eSpec.vRole p0.2 = d.e0v) ∧
        (eSpec.edgeFT p1 = (d.ft1S, d.ft1O, d.od1) ∧ eSpec.vRole p1.1 = d.e1u ∧ eSpec.vRole p1.2 = d.e1v) ∧
        (eSpec.edgeFT p2 = (d.ft2S, d.ft2O, d.od2) ∧ eSpec.vRole p2.1 = d.e2u ∧ eSpec.vRole p2.2 = d.e2v)) ∧
       (d.ft0O = 0 → d.ft0S ≠ 0 ∧ d.od0 = 0) ∧
       (d.ft1O = 0 → d.ft1S ≠ 0 ∧ d.od1 = 0) ∧
       (d.ft2O = 0 → d.ft2S ≠ 0 ∧ d.od2 = 0) ∧
       d.ft0S ≠ 0 ∧ d.ft1S ≠ 0 ∧ d.ft2S ≠ 0)
  have hMkFaceMatch {f : D.Face} {v0 v1 v2 : Fin D.m}
      {ft0S ft0O ft1S ft1O ft2S ft2O : Nat} {od0 od1 od2 : Int}
      (hDir : dirE f = {(v0, v1), (v1, v2), (v2, v0)})
      (hE0 : eSpec.edgeFT (v1, v2) = (ft0S, ft0O, od0))
      (hE1 : eSpec.edgeFT (v2, v0) = (ft1S, ft1O, od1))
      (hE2 : eSpec.edgeFT (v0, v1) = (ft2S, ft2O, od2))
      (hZ0 : ft0O = 0 → ft0S ≠ 0 ∧ od0 = 0)
      (hZ1 : ft1O = 0 → ft1S ≠ 0 ∧ od1 = 0)
      (hZ2 : ft2O = 0 → ft2S ≠ 0 ∧ od2 = 0)
      (hS0 : ft0S ≠ 0) (hS1 : ft1S ≠ 0) (hS2 : ft2S ≠ 0) :
      faceMatchPred
        ⟨eSpec.vRole v0, eSpec.vRole v1, eSpec.vRole v2,
         ft0S, ft0O, eSpec.vRole v1, eSpec.vRole v2, od0,
         ft1S, ft1O, eSpec.vRole v2, eSpec.vRole v0, od1,
         ft2S, ft2O, eSpec.vRole v0, eSpec.vRole v1, od2⟩ f := by
    have ⟨hV, h01, h12, h02⟩ := faceSig_of_dirE D hDir
    have ⟨hm2, hm0, hm1⟩ := dirE_mem_of_eq D hDir
    refine ⟨v0, v1, v2, h01, h12, h02, by rw [hV]; simp, by rw [hV]; simp, by rw [hV]; simp,
      rfl, rfl, rfl, ?_⟩
    simp only [hm0, hm1, hm2, ↓reduceIte, and_true]
    exact ⟨⟨hE0, hE1, hE2⟩, hZ0, hZ1, hZ2, hS0, hS1, hS2⟩
  -- Build paired boundary list `emittedBndsPaired` and paired face list `emittedFacesPaired`.
  let bndEmitAt (t : Nat) : List (BndEmitS3 × Fin D.B) :=
    let p := ring t; let g := gOf t; let gn := gOf ((t + 1) % sk.K)
    let a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
    let b := cBOf D hT ha0 hK shExec t
    let sc := path t; let sn := path ((t + 1) % sk.K)
    let oR := oRStep m p sc sn
    let ni : List (BndEmitS3 × Fin D.B) :=
      if g ≥ 3 then (List.range (g - 2)).map fun q =>
        (⟨o3MidStep m p g (q + 1), o3MidStep m p g (q + 2)⟩, ownerStep D (q + 1) a)
      else []
    let bL : List (BndEmitS3 × Fin D.B) :=
      if g = 1 then [(⟨oLStep m isZMode ((p + sk.K - 1) % sk.K) sc, oR⟩, a)]
      else if g ≥ 2 then [(⟨o3MidStep m p g (g - 1), oR⟩, ownerStep D (g - 1) a)]
      else []
    let bR : List (BndEmitS3 × Fin D.B) :=
      if gn ≥ 2 then [(⟨oR, o3MidStep m ((p + 1) % sk.K) gn 1⟩, b)]
      else []
    ni ++ bL ++ bR
  let emittedBndsPaired : List (BndEmitS3 × Fin D.B) :=
    (List.range sk.K).flatMap bndEmitAt
  have hBndsFst : emittedBndsPaired.map Prod.fst =
      (List.range sk.K).flatMap fun t =>
        let p := ring t
        (nodeIntEmits m p (gOf t)).2 ++
        (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).2 := by
    simp only [emittedBndsPaired, List.map_flatMap]
    refine List.flatMap_congr fun t htR => ?_
    have ht : t < sk.K := List.mem_range.mp htR
    have hPNxt : (ring t + 1) % sk.K = ring ((t + 1) % sk.K) := by
      dsimp only [ring]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
    have hSc1 : (path t).1 = gOf t := hPathFst t ht
    have hSn1 : (path ((t + 1) % sk.K)).1 = gOf ((t + 1) % sk.K) := hPathFst _ (Nat.mod_lt _ hKPos)
    dsimp only [bndEmitAt, nodeIntEmits, transEmits]
    simp only [List.map_append, List.append_assoc]
    congr 1
    · by_cases h3 : gOf t ≥ 3
      · simp only [h3, ↓reduceIte, List.map_map, Function.comp_def, o3MidStep]
        apply List.map_congr_left; intro q hqR
        have hq : q < gOf t - 2 := List.mem_range.mp hqR
        simp [List.getD, List.getElem?_map, List.getElem?_range (show q < gOf t - 1 by omega),
          List.getElem?_range (show q + 1 < gOf t - 1 by omega)]
      · simp [h3]
    · congr 1
      · rcases hp : path t with ⟨gi, ti⟩; rw [hp] at hSc1; dsimp only at hSc1
        have hgi : gi = gOf t := hSc1
        by_cases h1 : gOf t = 1
        · have h1' : gi = 1 := hgi.trans h1
          simp only [h1, h1', ↓reduceIte, List.map_singleton]
          simp [oLStep, oRStep]
        · by_cases h2 : gOf t ≥ 2
          · have h1' : gi ≠ 1 := by omega
            have h2' : gi ≥ 2 := by omega
            have hB1 : (gi == 1) = false := beq_false_of_ne h1'
            simp only [h1, h2, h2', hB1, Bool.false_eq_true, ↓reduceIte, List.map_singleton]
            refine congrArg (fun x => [x]) (congrArg₂ BndEmitS3.mk ?_ ?_)
            · simp only [o3MidStep, hgi]
              have hF1 : ¬(gi - 1 - 1 < gi - 2) := by omega
              have hF2 : ¬(gOf t - 1 - 1 < gOf t - 2) := by omega
              simp only [hF2, ↓reduceIte,
                show (gOf t - 1 - 1 > 0) = (3 ≤ gOf t) from propext (by omega)]
            · unfold oRStep; simp only [hgi, Bool.false_eq_true, ↓reduceIte,
                show (gOf t == 0) = false from beq_false_of_ne (by omega), h2]
          · have h1' : gi ≠ 1 := by omega
            have h2' : ¬(gi ≥ 2) := by omega
            simp [h1, h2, h2', beq_false_of_ne h1']
      · rcases hpn : path ((t + 1) % sk.K) with ⟨gn, tn⟩; rw [hpn] at hSn1; dsimp only at hSn1
        have hgn : gn = gOf ((t + 1) % sk.K) := hSn1
        by_cases h2 : gOf ((t + 1) % sk.K) ≥ 2
        · have h2' : gn ≥ 2 := by omega
          have hne0 : gn ≠ 0 := by omega
          have hB0 : (gn == 0) = false := beq_false_of_ne hne0
          simp only [h2, h2', ↓reduceIte, List.map_singleton]
          refine congrArg (fun x => [x]) (congrArg₂ BndEmitS3.mk ?_ ?_)
          · unfold oRStep; dsimp only
            simp only [hgn, ↓reduceIte,
              show (gOf ((t + 1) % sk.K) ≥ 2) = True from propext (iff_true_intro h2)]
          · simp [o3MidStep, hgn, hPNxt, show gOf ((t + 1) % sk.K) ≥ 3 ↔ 0 < gOf ((t + 1) % sk.K) - 2 by omega]
        · have h2' : ¬(gn ≥ 2) := by omega
          simp [h2, h2']
  have hBndEmit_len : emittedBndsPaired.length = D.B := by
    refine Eq.trans ?_ hPartSum; unfold emittedBndsPaired
    rw [List.length_flatMap]
    have hEq : (List.range sk.K).map (fun t => (bndEmitAt t).length) =
        (List.range sk.K).map (fanStepCount gOf sk.K) := by
      apply List.map_congr_left; intro t _
      unfold bndEmitAt fanStepCount
      simp only [List.length_append]
      have h1 : ∀ {α : Type} (p : Nat) (f : Nat → α),
          (if gOf t ≥ 3 then (List.range p).map f else []).length =
          if gOf t ≥ 3 then p else 0 := fun _ _ => by split_ifs <;> simp
      have h2 : ∀ {α : Type} (a b : α),
          (if gOf t = 1 then [a] else if gOf t ≥ 2 then [b] else []).length =
          if gOf t ≥ 1 then 1 else 0 := fun _ _ => by split_ifs <;> first | rfl | omega
      have h3 : ∀ {α : Type} (a : α),
          (if gOf ((t + 1) % sk.K) ≥ 2 then [a] else []).length =
          if gOf ((t + 1) % sk.K) ≥ 2 then 1 else 0 := fun _ => by split_ifs <;> rfl
      rw [h1, h2, h3]
    rw [hEq, fanStepCount_sum_eq hKPos gOf]
  -- Shared boundary-edge list `bndKAt t` proving `Nodup` for BOTH `emittedBndsPaired` and `fanFaces`.
  let bndKAt (t : Nat) : List (Fin D.B) := (bndEmitAt t).map Prod.snd
  have hBndK_mem_tag : ∀ t < sk.K, ∀ k ∈ bndKAt t,
      ((bndTagOf k).1.val = t ∧ (gOf t = 1 ∧ (bndTagOf k).2.val = 0 ∨
                                  gOf t ≥ 2 ∧ 1 ≤ (bndTagOf k).2.val ∧ (bndTagOf k).2.val < gOf t)) ∨
      ((bndTagOf k).1.val = (t + 1) % sk.K ∧ gOf ((t + 1) % sk.K) ≥ 2 ∧ (bndTagOf k).2.val = 0) := by
    intro t ht k hk
    unfold bndKAt bndEmitAt at hk
    simp only [List.map_append, List.mem_append] at hk
    rcases hk with (h1 | h2) | h3
    · left
      by_cases hg3 : gOf t ≥ 3
      · simp only [hg3, ↓reduceIte, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at h1
        obtain ⟨q, hq, rfl⟩ := h1
        have hqLt : q + 1 < gOf t := by have := Nat.add_lt_add_right hq 1; omega
        obtain ⟨ht1, hr1⟩ := hBndTagUniq ⟨t, ht⟩ (q + 1) hqLt
        have h1v := congrArg Fin.val ht1; dsimp only at h1v
        exact ⟨h1v, Or.inr ⟨by omega, by rw [hr1]; omega, by rw [hr1]; exact hqLt⟩⟩
      · simp [hg3] at h1
    · left
      by_cases hg1 : gOf t = 1
      · simp only [hg1, ↓reduceIte, List.map_singleton, List.mem_singleton] at h2; subst h2
        have hK0 : cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K) =
            ownerStep D 0 (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)) := Eq.symm (ownerStep_zero_eq D _)
        obtain ⟨ht1, hr1⟩ := hBndTagUniq ⟨t, ht⟩ 0 (hg1 ▸ Nat.one_pos)
        rw [← hK0] at ht1 hr1
        exact ⟨congrArg Fin.val ht1, Or.inl ⟨hg1, hr1⟩⟩
      · by_cases hg2 : gOf t ≥ 2
        · simp only [hg1, hg2, ↓reduceIte, List.map_singleton, List.mem_singleton] at h2; subst h2
          have hSubLt : gOf t - 1 < gOf t := Nat.sub_lt (by omega) Nat.one_pos
          obtain ⟨ht1, hr1⟩ := hBndTagUniq ⟨t, ht⟩ (gOf t - 1) hSubLt
          have h1v := congrArg Fin.val ht1; dsimp only at h1v
          exact ⟨h1v, Or.inr ⟨hg2, by rw [hr1]; omega, by rw [hr1]; exact hSubLt⟩⟩
        · simp [hg1, hg2] at h2
    · right
      by_cases hgn : gOf ((t + 1) % sk.K) ≥ 2
      · simp only [hgn, ↓reduceIte, List.map_singleton, List.mem_singleton] at h3; subst h3
        have hPrev : ((t + 1) % sk.K + sk.K - 1) % sk.K = t := prev_next_eq ht
        have hK0 : cBOf D hT ha0 hK shExec t =
            ownerStep D 0 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)) := by
          rw [ownerStep_zero_eq, hPrev]
        obtain ⟨ht1, hr1⟩ := hBndTagUniq ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩ 0 (Nat.lt_of_lt_of_le (by decide) hgn)
        rw [← hK0] at ht1 hr1
        exact ⟨congrArg Fin.val ht1, hgn, hr1⟩
      · rw [ite_eq_right hgn] at h3; cases h3
  have hBnds_nodup : (emittedBndsPaired.map Prod.snd).Nodup := by
    rw [show emittedBndsPaired.map Prod.snd = (List.range sk.K).flatMap bndKAt by
      simp [emittedBndsPaired, bndKAt, List.map_flatMap]]
    rw [List.nodup_flatMap]
    refine ⟨fun t htR => ?_, ?_⟩
    · have ht : t < sk.K := List.mem_range.mp htR
      unfold bndKAt bndEmitAt; simp only [List.map_append]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · by_cases h3 : gOf t ≥ 3
        · simp only [h3, ↓reduceIte, List.map_map, Function.comp_def]
          refine List.nodup_range.map_on fun q1 hq1 q2 hq2 heq => ?_
          have hq1' : q1 < gOf t - 2 := List.mem_range.mp hq1
          have hq2' : q2 < gOf t - 2 := List.mem_range.mp hq2
          have ⟨_, r1⟩ := hBndTagUniq ⟨t, ht⟩ (q1 + 1) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hq1') (Nat.sub_lt (by omega) (by decide)))
          have ⟨_, r2⟩ := hBndTagUniq ⟨t, ht⟩ (q2 + 1) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hq2') (Nat.sub_lt (by omega) (by decide)))
          have hEq : q1 + 1 = q2 + 1 := r1.symm.trans (heq ▸ r2)
          omega
        · simp [h3]
      · split_ifs <;> simp
      · intro k hk1 k2 hk2 heq; subst heq
        by_cases h3 : gOf t ≥ 3
        · simp only [h3, ↓reduceIte, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hk1
          obtain ⟨q, hq, rfl⟩ := hk1
          have hqLt : q + 1 < gOf t := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hq) (Nat.sub_lt (by omega) (by decide))
          have ⟨_, r1⟩ := hBndTagUniq ⟨t, ht⟩ (q + 1) hqLt
          have hne1 : gOf t ≠ 1 := by omega
          have hge2 : gOf t ≥ 2 := by omega
          simp only [hne1, hge2, ↓reduceIte, List.map_singleton, List.mem_singleton] at hk2
          have ⟨_, r2⟩ := hBndTagUniq ⟨t, ht⟩ (gOf t - 1) (Nat.sub_lt (by omega) Nat.one_pos)
          have hEq : q + 1 = gOf t - 1 := r1.symm.trans (hk2 ▸ r2)
          omega
        · rw [ite_eq_right h3] at hk1; cases hk1
      · split_ifs <;> simp
      · intro k hk12 k3 hk3 heq; subst heq
        by_cases hgn : gOf ((t + 1) % sk.K) ≥ 2
        · simp only [hgn, ↓reduceIte, List.map_singleton, List.mem_singleton] at hk3
          have hPrev : ((t + 1) % sk.K + sk.K - 1) % sk.K = t := prev_next_eq ht
          have hK0 : k = ownerStep D 0 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)) := by
            rw [hk3, ownerStep_zero_eq, hPrev]
          have ⟨ht3, _⟩ := hBndTagUniq ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩ 0 (Nat.lt_of_lt_of_le (by decide) hgn)
          rw [← hK0] at ht3
          have ht1 : (bndTagOf k).1.val = t := by
            rcases List.mem_append.mp hk12 with h1 | h2
            · by_cases h3 : gOf t ≥ 3
              · simp only [h3, ↓reduceIte, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at h1
                obtain ⟨q, hq, rfl⟩ := h1
                exact congrArg Fin.val (hBndTagUniq ⟨t, ht⟩ (q + 1) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hq) (Nat.sub_lt (by omega) (by decide)))).1
              · rw [ite_eq_right h3] at h1; cases h1
            · by_cases hg1 : gOf t = 1
              · simp only [hg1, ↓reduceIte, List.map_singleton, List.mem_singleton] at h2; subst h2
                have := (hBndTagUniq ⟨t, ht⟩ 0 (hg1 ▸ Nat.one_pos)).1
                rw [ownerStep_zero_eq] at this; exact congrArg Fin.val this
              · by_cases hg2 : gOf t ≥ 2
                · simp only [hg1, hg2, ↓reduceIte, List.map_singleton, List.mem_singleton] at h2; subst h2
                  exact congrArg Fin.val (hBndTagUniq ⟨t, ht⟩ (gOf t - 1) (Nat.sub_lt (by omega) Nat.one_pos)).1
                · simp [hg1, hg2] at h2
          have ht3v : (bndTagOf k).1.val = (t + 1) % sk.K := congrArg Fin.val ht3
          rw [ht1] at ht3v
          by_cases c : t + 1 < sk.K
          · rw [Nat.mod_eq_of_lt c] at ht3v; omega
          · rw [show t + 1 = sk.K by omega, Nat.mod_self] at ht3v; omega
        · simp [hgn] at hk3
    · refine List.nodup_range.pairwise_of_forall_ne fun t1 ht1R t2 ht2R hne k hk1 hk2 => ?_
      have ht1 := List.mem_range.mp ht1R; have ht2 := List.mem_range.mp ht2R
      have c1 := hBndK_mem_tag t1 ht1 k hk1
      have c2 := hBndK_mem_tag t2 ht2 k hk2
      rcases c1 with ⟨a1, b1⟩ | ⟨a1, g1, r1⟩ <;> rcases c2 with ⟨a2, b2⟩ | ⟨a2, g2, r2⟩
      · omega
      · rw [a1] at a2; rw [a2] at b1; rcases b1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      · rw [a2] at a1; rw [a1] at b2; rcases b2 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      · rw [a1] at a2; apply hne
        have h1 := prev_next_eq ht1; rw [a2] at h1; exact h1.symm.trans (prev_next_eq ht2)
  let bndEquiv : Fin D.B ≃ Fin (emittedBndsPaired.map Prod.fst).length :=
    equivFinOfInjCard
      (fun j => (emittedBndsPaired[j.val]'(by simpa using j.isLt)).2)
      (fun j1 j2 heq => by
        have h1 : j1.val < (emittedBndsPaired.map Prod.snd).length := by simpa using j1.isLt
        have h2 : j2.val < (emittedBndsPaired.map Prod.snd).length := by simpa using j2.isLt
        have hFin : (⟨j1.val, h1⟩ : Fin (emittedBndsPaired.map Prod.snd).length) = ⟨j2.val, h2⟩ :=
          (List.nodup_iff_injective_getElem.mp hBnds_nodup) (by simpa using heq)
        exact Fin.ext (by simpa using congrArg Fin.val hFin))
      (by simp [hBndEmit_len])
  have hBndMatchAll : ∀ pr ∈ emittedBndsPaired,
      let ui := D.boundary.owner pr.2; let uj := D.boundary.owner (D.boundary.next pr.2)
      pr.1.oa = eSpec.vRole ui ∧ pr.1.ob = eSpec.vRole uj ∧ eSpec.edgeFT (ui, uj) = (4, 0, 0) := by
    intro pr hpr
    obtain ⟨t, htR, htP⟩ := List.mem_flatMap.mp hpr
    have ht : t < sk.K := List.mem_range.mp htR
    have hPPrev : (ring t + sk.K - 1) % sk.K = ring ((t + sk.K - 1) % sk.K) := by
      dsimp only [ring]
      rw [show (off + t) % sk.K + sk.K - 1 = (off + t) % sk.K + (sk.K - 1) by omega]
      rw [Nat.mod_add_mod, show off + t + (sk.K - 1) = off + (t + sk.K - 1) by omega, Nat.add_mod_mod]
    have hPNxt : (ring t + 1) % sk.K = ring ((t + 1) % sk.K) := by
      dsimp only [ring]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
    unfold bndEmitAt at htP
    simp only [List.mem_append] at htP
    rcases htP with (h1 | h2) | h3
    · by_cases hg3 : gOf t ≥ 3
      · simp only [hg3, ↓reduceIte, List.mem_map, List.mem_range] at h1
        obtain ⟨q, hq, rfl⟩ := h1
        refine ⟨?_, ?_, by rw [← owner_next_eq_step]; exact hEdgeFT_bb _⟩
        · change _ = vRole _; rw [hVRole_b, hBndRole_o3 t ht (q + 1) (by omega) (by omega)]
        · change _ = vRole _; rw [hVRole_b, owner_next_eq_step, hBndRole_o3 t ht (q + 2) (by omega) (by omega)]
      · simp [hg3] at h1
    · by_cases hg1 : gOf t = 1
      · simp only [hg1, ↓reduceIte, List.mem_singleton] at h2; subst h2
        have hNextB : D.boundary.next (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)) = cBOf D hT ha0 hK shExec t := by
          have h := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
          rw [hGFan ⟨t, ht⟩, hg1] at h
          rw [← owner_next_eq_step (r := 0) (D := D), ownerStep_zero_eq] at h
          exact h
        refine ⟨?_, ?_, hEdgeFT_bb _⟩
        · change _ = vRole _; rw [hVRole_b, hBndRole_oL t ht hg1, hPPrev]
        · change _ = vRole _; rw [hVRole_b, hNextB, hBndRole_cBOf t ht]
      · by_cases hg2 : gOf t ≥ 2
        · simp only [hg1, hg2, ↓reduceIte, List.mem_singleton] at h2; subst h2
          have hNextB : D.boundary.next (ownerStep D (gOf t - 1) (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K))) =
              cBOf D hT ha0 hK shExec t := by
            rw [owner_next_eq_step, show gOf t - 1 + 1 = gOf t by omega, ← hGFan ⟨t, ht⟩]
            exact (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
          refine ⟨?_, ?_, hEdgeFT_bb _⟩
          · change _ = vRole _; rw [hVRole_b, hBndRole_o3 t ht (gOf t - 1) (by omega) (by omega)]
          · change _ = vRole _; rw [hVRole_b, hNextB, hBndRole_cBOf t ht]
        · simp [hg1, hg2] at h2
    · by_cases hgn : gOf ((t + 1) % sk.K) ≥ 2
      · simp only [hgn, ↓reduceIte, List.mem_singleton] at h3; subst h3
        have hPrev : ((t + 1) % sk.K + sk.K - 1) % sk.K = t := prev_next_eq ht
        have hNextEq : D.boundary.next (cBOf D hT ha0 hK shExec t) =
            ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)) := by
          rw [hPrev, ← owner_next_eq_step (r := 0), ownerStep_zero_eq]
        refine ⟨?_, ?_, hEdgeFT_bb _⟩
        · change _ = vRole _; rw [hVRole_b, hBndRole_cBOf t ht]
        · change _ = vRole _
          have h1Lt : 1 < gOf ((t + 1) % sk.K) := Nat.lt_of_lt_of_le (by decide) hgn
          rw [hVRole_b, hNextEq, hBndRole_o3 ((t + 1) % sk.K) (Nat.mod_lt _ hKPos) 1 le_rfl h1Lt, hPNxt]
      · rw [ite_eq_right hgn] at h3; cases h3
  -- Build paired face list `emittedFacesPaired` across all 6 families (`ddd, sdd, dss, ear, sso, fan`).
  let szP := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
  let dddPaired : List (FaceEmitS3 × D.Face) :=
    (List.finRange sk.dddEdgeNbrs.size).map fun j =>
      let (d0, d1, d2, f12, f20, f01) := sk.dddEdgeNbrs[j]
      let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
      (⟨v0, v1, v2, 1, f12, v1, v2, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩, core.dddFace j)
  let sddPairedAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let vsi := m.sv p g
    (List.finRange (sk.sddEdgeNbrs.getD p #[]).size).map fun j =>
      let (du, dv, fd, fsv, fsu) := (sk.sddEdgeNbrs.getD p #[]).getD j.val default
      let vu := m.dv.getD du default; let vv := m.dv.getD dv default
      (⟨vsi, vu, vv, 3, fd, vu, vv, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩,
       core.sddFace ⟨p, Nat.mod_lt _ hKPos⟩ j)
  let nodeIntFaceAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let vsi := m.sv p g
    let a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
    if g ≥ 3 then (List.range (g - 2)).map fun q =>
      let oa := o3MidStep m p g (q + 1); let ob := o3MidStep m p g (q + 2)
      (⟨vsi, oa, ob, 4, 0, oa, ob, 0, 4, 4, ob, vsi, 0, 4, 4, vsi, oa, 0⟩,
       boundaryEdgeFace D (ownerStep D (q + 1) a))
    else []
  let fLAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let vsi := m.sv p g
    let a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
    let sc := path t; let sn := path ((t + 1) % sk.K)
    let oR := oRStep m p sc sn
    if g = 1 then
      let oL := oLStep m isZMode ((p + sk.K - 1) % sk.K) sc
      [(⟨vsi, oL, oR, 4, 0, oL, oR, 0, 4, 5, oR, vsi, 0, 4, 5, vsi, oL, 0⟩, boundaryEdgeFace D a)]
    else if g ≥ 2 then
      let o3l := o3MidStep m p g (g - 1)
      [(⟨vsi, o3l, oR, 4, 0, o3l, oR, 0, 4, 5, oR, vsi, 0, 4, 4, vsi, o3l, 0⟩,
        boundaryEdgeFace D (ownerStep D (g - 1) a))]
    else []
  let fRAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let gn := gOf ((t + 1) % sk.K)
    let vsn := m.sv ((p + 1) % sk.K) gn
    let b := cBOf D hT ha0 hK shExec t
    let sc := path t; let sn := path ((t + 1) % sk.K)
    let oR := oRStep m p sc sn
    if gn ≥ 2 then
      let o3f := o3MidStep m ((p + 1) % sk.K) gn 1
      [(⟨vsn, oR, o3f, 4, 0, oR, o3f, 0, 4, 4, o3f, vsn, 0, 4, 5, vsn, oR, 0⟩, boundaryEdgeFace D b)]
    else []
  let ssoAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let gn := gOf ((t + 1) % sk.K)
    let vsi := m.sv p g; let vsn := m.sv ((p + 1) % sk.K) gn
    let sc := path t; let sn := path ((t + 1) % sk.K)
    let oR := oRStep m p sc sn
    let ftIn := m.ssoInnerFt.getD p 2
    [(⟨vsi, oR, vsn, 5, if gn ≥ 1 then 4 else 5, oR, vsn, 0, 5, ftIn, vsn, vsi, 0,
       5, if g ≥ 1 then 4 else 5, vsi, oR, 0⟩,
      (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t % sk.K, Nat.mod_lt _ hKPos⟩).cast szP.symm))]
  let dssAt (t : Nat) : List (FaceEmitS3 × D.Face) :=
    let p := ring t; let g := gOf t; let gn := gOf ((t + 1) % sk.K)
    let vsi := m.sv p g; let vsn := m.sv ((p + 1) % sk.K) gn
    if m.isEar && (p == m.fu || p == m.fm) then []
    else match hG : m.dssAtFull.getD p none with
      | none => []
      | some u =>
        let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
        let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
        if hu : u < sk.Kp then
          [(⟨vsi, vsn, dvj, 2, if rs then 3 else 2, vsn, dvj, m.dssOdR.getD u 0,
             2, if ls then 3 else 2, dvj, vsi, m.dssOdL.getD u 0, 2, 5, vsi, vsn, 0⟩,
            core.dssFace ⟨u, hu⟩)]
        else []
  let ecPaired : List (FaceEmitS3 × D.Face) :=
    if hc : sk.cSS = 1 then
      let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
      let ls := sk.dssLeftIsSdd.getD m.rep false; let rs := sk.dssRightIsSdd.getD m.rep false
      let vsu := m.sv m.fu (gOf 0); let vsm := m.sv m.fm (gOf 1); let vsv := m.sv m.fv (gOf 2)
      let f0 : D.Face := if hr : m.rep < sk.Kp then core.dssFace ⟨m.rep, hr⟩ else core.earFace ⟨0, by
        obtain ⟨_, _, hEL, _⟩ := P.hCSS1_ear hc; rw [← Array.length_toList, hEL]; simp⟩
      let f1 : D.Face := core.earFace ⟨0, by
        obtain ⟨_, _, hEL, _⟩ := P.hCSS1_ear hc; rw [← Array.length_toList, hEL]; simp⟩
      [(⟨vsu, vsv, dj, 2, if rs then 3 else 2, vsv, dj, m.dssOdR.getD m.rep 0,
         2, if ls then 3 else 2, dj, vsu, m.dssOdL.getD m.rep 0, 2, 6, vsu, vsv, 0⟩, f0),
       (⟨vsu, vsm, vsv, 6, 5, vsm, vsv, 0, 6, 2, vsv, vsu, 0, 6, 5, vsu, vsm, 0⟩, f1)]
    else []
  let emittedFacesPaired : List (FaceEmitS3 × D.Face) :=
    dddPaired ++
    ((List.range sk.K).flatMap fun t => sddPairedAt t ++ nodeIntFaceAt t ++ (ssoAt t ++ fLAt t ++ fRAt t ++ dssAt t)) ++
    ecPaired
  have hMIsEar : m.isEar = (sk.cSS == 1) := by
    dsimp only [m]; unfold mkSkelMetaS3
    rcases hModeOk with ⟨h0, hm⟩ | ⟨h1, hm⟩
    · have : (modeId == 4 || modeId == 5) = false := by rcases hm with rfl | rfl <;> rfl
      simp [this, h0]
    · have : (modeId == 4 || modeId == 5) = true := by rcases hm with rfl | rfl <;> rfl
      simp [this, h1]
  have hDssAt_lt (p : Nat) (hp : p < sk.K) (u : Nat) (h : m.dssAtFull.getD p none = some u) : u < sk.Kp := by
    rcases hModeOk with ⟨h0, hm⟩ | ⟨h1, hm⟩
    · have hA := dssAtFull_cSS0_spec h0 hm hp
      rw [hA] at h; cases h; rw [(P.hCSS0 h0).2.1]; exact hp
    · have ⟨hAt, hFm, hEx, _, _⟩ := dssAtFull_ear_spec hWF h1 hm
      by_cases hf : p = m.fm
      · rw [hf, hFm] at h; cases h
      · obtain ⟨u', hu', _, hE⟩ := hEx p hp hf
        rw [hE] at h; cases h; exact hu'
  have hFacesFst : emittedFacesPaired.map Prod.fst =
      dddFaceEmits sk m ++
      ((List.range sk.K).flatMap fun t =>
        let p := ring t
        sddFaceEmits sk m p (gOf t) ++ (nodeIntEmits m p (gOf t)).1 ++
        (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).1) ++
      (if sk.cSS == 1 then earCoreEmits sk m (gOf 0) (gOf 1) (gOf 2) else []) := by
    simp only [emittedFacesPaired, List.map_append, List.map_flatMap]
    congr 1
    · congr 1
      · unfold dddPaired dddFaceEmits
        rw [List.map_map]; apply List.ext_getElem (by simp)
        intro j h1 h2; simp
      · refine List.flatMap_congr fun t htR => ?_
        have ht : t < sk.K := List.mem_range.mp htR
        have hSc1 : (path t).1 = gOf t := hPathFst t ht
        have hSn1 : (path ((t + 1) % sk.K)).1 = gOf ((t + 1) % sk.K) := hPathFst _ (Nat.mod_lt _ hKPos)
        have hPNxt : (ring t + 1) % sk.K = ring ((t + 1) % sk.K) := by
          dsimp only [ring]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
        have hPPrev : (ring t + sk.K - 1) % sk.K = ring ((t + sk.K - 1) % sk.K) := by
          dsimp only [ring]
          rw [show (off + t) % sk.K + sk.K - 1 = (off + t) % sk.K + (sk.K - 1) by omega]
          rw [Nat.mod_add_mod, show off + t + (sk.K - 1) = off + (t + sk.K - 1) by omega, Nat.add_mod_mod]
        congr 1
        · congr 1
          · unfold sddPairedAt sddFaceEmits
            rw [List.map_map]; apply List.ext_getElem (by simp); intro j h1 h2
            have hj : j < (sk.sddEdgeNbrs.getD (ring t) #[]).size := by simpa using h1
            simp only [List.getElem_map, List.getElem_finRange, Function.comp_def]
            have hEq : (sk.sddEdgeNbrs.getD (ring t) #[]).getD j default =
                (sk.sddEdgeNbrs.getD (ring t) #[]).toList[j]'(by simpa using hj) := by
              simp only [Array.getD, dite_eq_left hj, Array.getElem_toList]; rfl
            exact congrArg (fun (x : Nat × Nat × Nat × Nat × Nat) =>
              let (du, dv, fd, fsv, fsu) := x
              let vsi := m.sv (ring t) (gOf t)
              let vu := m.dv.getD du default; let vv := m.dv.getD dv default
              (⟨vsi, vu, vv, 3, fd, vu, vv, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩ : FaceEmitS3)) hEq
          · unfold nodeIntFaceAt nodeIntEmits
            by_cases h3 : gOf t ≥ 3
            · simp only [h3, ↓reduceIte, List.map_map, Function.comp_def, o3MidStep]
              apply List.map_congr_left; intro q hqR
              have hq : q < gOf t - 2 := List.mem_range.mp hqR
              simp [List.getD, List.getElem?_map, List.getElem?_range (show q < gOf t - 1 by omega),
                List.getElem?_range (show q + 1 < gOf t - 1 by omega)]
            · simp [h3]
        · dsimp only [transEmits, ssoAt, fLAt, fRAt, dssAt]
          simp only [List.map_singleton, List.cons_append, List.nil_append, List.append_assoc]
          congr 1
          · rcases hp : path t with ⟨gi, ti⟩; rcases hpn : path ((t + 1) % sk.K) with ⟨gn, tn⟩
            rw [hp] at hSc1; rw [hpn] at hSn1; dsimp only at hSc1 hSn1
            simp [oRStep, hSc1, hSn1, hPNxt]
          · congr 1
            · rcases hp : path t with ⟨gi, ti⟩; rw [hp] at hSc1; dsimp only at hSc1
              have hgi : gi = gOf t := hSc1
              by_cases h1 : gOf t = 1
              · have h1' : gi = 1 := hgi.trans h1
                simp only [h1, h1', ↓reduceIte, List.map_singleton]
                refine List.singleton_inj.mpr ?_
                simp only [oLStep, oRStep, hPPrev, hSn1, ↓reduceIte,
                  show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true]
              · by_cases h2 : gOf t ≥ 2
                · have h1' : gi ≠ 1 := by omega
                  have h2' : gi ≥ 2 := by omega
                  simp only [h1, h2, h2', beq_false_of_ne h1', Bool.false_eq_true, ↓reduceIte, List.map_singleton]
                  refine List.singleton_inj.mpr ?_
                  have hF1 : ¬(gi - 1 - 1 < gi - 2) := by omega
                  have hF2 : ¬(gOf t - 1 - 1 < gOf t - 2) := by omega
                  have hB0g : (gOf t == 0) = false := beq_false_of_ne (by omega)
                  simp only [oRStep, o3MidStep, hgi, h2, hF2, hSn1, hB0g,
                    Bool.false_eq_true, ↓reduceIte]
                  have h13 : (1 < gOf t - 1) ↔ (3 ≤ gOf t) := by omega
                  by_cases h0n : gOf ((t + 1) % sk.K) = 0
                  · simp [h0n, h13]
                  · simp [beq_false_of_ne h0n, h13]
                · have h1' : gi ≠ 1 := by omega
                  have h2' : ¬(gi ≥ 2) := by omega
                  simp [h1, h2, h2', beq_false_of_ne h1']
            · congr 1
              · rcases hpn : path ((t + 1) % sk.K) with ⟨gn, tn⟩; rw [hpn] at hSn1; dsimp only at hSn1
                have hgn : gn = gOf ((t + 1) % sk.K) := hSn1
                by_cases h2 : gOf ((t + 1) % sk.K) ≥ 2
                · have h2' : gn ≥ 2 := by omega
                  simp only [h2, h2', ↓reduceIte, List.map_singleton]
                  refine congrArg List.singleton ?_
                  have hB0n : (gOf ((t + 1) % sk.K) == 0) = false := beq_false_of_ne (by omega)
                  simp only [oRStep, o3MidStep, hgn, h2, hSc1, hB0n, ↓reduceIte,
                    Bool.false_eq_true]
                  have h23 : (2 < gOf ((t + 1) % sk.K)) ↔ (3 ≤ gOf ((t + 1) % sk.K)) := by omega
                  by_cases h0c : gOf t = 0
                  · simp [h0c, h23]
                  · simp [beq_false_of_ne h0c, h23]
                · have h2' : ¬(gn ≥ 2) := by omega
                  simp [h2, h2']
              · by_cases hE : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true
                · simp [hE]
                · simp only [hE, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i hG; rw [hG]; rfl
                  · rename_i u hG
                    have hu : u < sk.Kp := hDssAt_lt (ring t) (Nat.mod_lt _ hKPos) u hG
                    simp only [hu, ↓reduceDIte, List.map_singleton]
                    rw [hG]
                    refine congrArg (fun x => [x]) ?_
                    rw [hSc1, hSn1, hPNxt]
    · unfold ecPaired earCoreEmits
      by_cases hc : sk.cSS = 1
      · simp [hc]
      · simp [hc]
  -- Now prove `emittedFacesPaired.length = Fintype.card D.Face`, `(emittedFacesPaired.map Prod.snd).Nodup`,
  -- `∀ pr ∈ emittedFacesPaired, faceMatchPred pr.1 pr.2`, and `hIntVerts`.
  have hFaceCard : emittedFacesPaired.length = Fintype.card D.Face := by
    have hP := clean_face_partition D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean
    have hCent := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0)
    have hDCard : deepCount D = sk.d := by
      have := DeepSites_card D; rw [← this]
      have hB := Fintype.card_congr core.deepBij; simpa using hB.symm
    have hTotal : Fintype.card D.Face = (2 * sk.d + sk.K - 2) + sk.K + D.B := by
      have hU : (Finset.univ : Finset D.Face).card =
          (centralFaces D).card + (ssoFaces (cPatch D hT ha0)).card + (sooFacesClean D).card := by
        rw [← hP.2.2.2, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP.2.1, hP.2.2.1⟩),
            Finset.card_union_of_disjoint hP.1]
      rw [Finset.card_univ] at hU
      have hSsoC : (ssoFaces (cPatch D hT ha0)).card = sk.K := by
        rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces_card_eq]
        exact (by simp : _ = shellCount D).trans hK
      have hSooC : (sooFacesClean D).card = D.B :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.sooFacesClean_card_eq D hClean
      rw [hU, hSsoC, hSooC]; rw [hK, hDCard] at hCent; omega
    rw [hTotal]
    have hFanF_len : ((List.range sk.K).flatMap fun t => nodeIntFaceAt t ++ fLAt t ++ fRAt t).length = D.B := by
      rw [← hBndEmit_len]; unfold emittedBndsPaired; simp only [List.length_flatMap]
      congr 1; apply List.map_congr_left; intro t _
      unfold nodeIntFaceAt fLAt fRAt bndEmitAt; simp only [List.length_append]
      congr 1 <;> [congr 1 <;> (split_ifs <;> simp); (split_ifs <;> simp)]
    have hSdd_sum : ((List.range sk.K).map fun t => (sddPairedAt t).length).sum =
        (sk.sddEdgeNbrs.toList.map (·.size)).sum := by
      have hPerm : ((List.range sk.K).map ring).Perm (List.range sk.K) := by
        refine perm_range_of_nodup_lt (by simp) ?_ (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Nat.mod_lt _ hKPos)
        refine List.nodup_range.map_on fun t1 ht1 t2 ht2 heq => ?_
        have h1 := List.mem_range.mp ht1; have h2 := List.mem_range.mp ht2
        have hR := congrArg (fun x => (x + sk.K - off % sk.K) % sk.K) heq
        have hOff : off % sk.K < sk.K := Nat.mod_lt _ hKPos
        have hSimp (t : Nat) (ht : t < sk.K) : ((off + t) % sk.K + sk.K - off % sk.K) % sk.K = t := by
          rw [show (off + t) % sk.K = (off % sk.K + t) % sk.K by rw [Nat.mod_add_mod]]
          by_cases c : off % sk.K + t < sk.K
          · rw [Nat.mod_eq_of_lt c, show off % sk.K + t + sk.K - off % sk.K = t + sk.K by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · rw [show off % sk.K + t = (off % sk.K + t - sk.K) + sk.K by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : off % sk.K + t - sk.K < sk.K),
                show off % sk.K + t - sk.K + sk.K - off % sk.K = t by omega, Nat.mod_eq_of_lt ht]
        dsimp only [ring] at hR; rwa [hSimp t1 h1, hSimp t2 h2] at hR
      have hM := (hPerm.map fun p => (sk.sddEdgeNbrs.getD p #[]).size).sum_eq
      rw [List.map_map] at hM
      calc ((List.range sk.K).map fun t => (sddPairedAt t).length).sum
          = ((List.range sk.K).map fun t => (sk.sddEdgeNbrs.getD (ring t) #[]).size).sum := by
            congr 1; apply List.map_congr_left; intro t _; simp [sddPairedAt]
        _ = ((List.range sk.K).map fun p => (sk.sddEdgeNbrs.getD p #[]).size).sum := hM
        _ = (sk.sddEdgeNbrs.toList.map (·.size)).sum := by
            congr 1; apply List.ext_getElem (by simp [P.hSddSz]); intro i h1 h2
            have hiK : i < sk.K := by simpa using h1
            simp [Array.getD, P.hSddSz.symm ▸ hiK]
    have hDssEc_sum : ((List.range sk.K).map fun t => (dssAt t).length).sum + ecPaired.length =
        sk.Kp + sk.ears.size := by
      rcases hModeOk with ⟨h0, hm⟩ | ⟨h1, hm⟩
      · have hE0 : sk.ears.size = 0 := (P.hCSS0 h0).1
        have hKpE : sk.Kp = sk.K := (P.hCSS0 h0).2.1
        have hEC0 : ecPaired.length = 0 := by simp [ecPaired, h0]
        rw [hE0, hEC0, hKpE]; simp only [Nat.add_zero]
        have hAll1 : ∀ t ∈ List.range sk.K, (dssAt t).length = 1 := by
          intro t _
          have hp : ring t < sk.K := Nat.mod_lt _ hKPos
          have hA := dssAtFull_cSS0_spec h0 hm hp
          dsimp only [dssAt]
          rw [hMIsEar, h0]
          have hF : (false && (ring t == m.fu || ring t == m.fm)) = false := Bool.false_and _
          rw [show ((0 : Nat) == 1) = false from rfl, hF, ite_eq_right Bool.false_ne_true]
          generalize hG : m.dssAtFull.getD (ring t) none = o
          rw [hA] at hG; subst hG
          dsimp only
          rw [dite_eq_left (hKpE.symm ▸ hp)]; rfl
        rw [List.map_congr_left hAll1]; simp
      · obtain ⟨_, _, hEL, hKp1, hRepLt, _, _, _, _⟩ := P.hCSS1_ear h1
        have ⟨_, _, hEx, _, _, hFmE, _, _, _, hFuL, hFmL⟩ := dssAtFull_ear_spec hWF h1 hm
        have hESz : sk.ears.size = 1 := by rw [← Array.length_toList, hEL]; rfl
        have hECL : ecPaired.length = 2 := by simp [ecPaired, h1]
        have hPerm : ((List.range sk.K).map ring).Perm (List.range sk.K) := by
          refine perm_range_of_nodup_lt (by simp) ?_ (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Nat.mod_lt _ hKPos)
          refine List.nodup_range.map_on fun t1 ht1 t2 ht2 heq => ?_
          have h1' := List.mem_range.mp ht1; have h2' := List.mem_range.mp ht2
          have hR := congrArg (fun x => (x + sk.K - off % sk.K) % sk.K) heq
          have hOff : off % sk.K < sk.K := Nat.mod_lt _ hKPos
          have hSimp (t : Nat) (ht : t < sk.K) : ((off + t) % sk.K + sk.K - off % sk.K) % sk.K = t := by
            rw [show (off + t) % sk.K = (off % sk.K + t) % sk.K by rw [Nat.mod_add_mod]]
            by_cases c : off % sk.K + t < sk.K
            · rw [Nat.mod_eq_of_lt c, show off % sk.K + t + sk.K - off % sk.K = t + sk.K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt ht]
            · rw [show off % sk.K + t = (off % sk.K + t - sk.K) + sk.K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : off % sk.K + t - sk.K < sk.K),
                  show off % sk.K + t - sk.K + sk.K - off % sk.K = t by omega, Nat.mod_eq_of_lt ht]
          dsimp only [ring] at hR; rwa [hSimp t1 h1', hSimp t2 h2'] at hR
        let fn (p : Nat) : Nat := if p == m.fu || p == m.fm then 0 else 1
        have hEqL : ((List.range sk.K).map fun t => (dssAt t).length) = (List.range sk.K).map (fun t => fn (ring t)) := by
          apply List.map_congr_left; intro t _
          have hp : ring t < sk.K := Nat.mod_lt _ hKPos
          dsimp only [dssAt, fn]; rw [hMIsEar, h1, beq_self_eq_true, Bool.true_and]
          by_cases hf : ring t = m.fu ∨ ring t = m.fm
          · have hC : (ring t == m.fu || ring t == m.fm) = true := by rcases hf with h | h <;> simp [h]
            simp [hC]
          · push Not at hf
            have hC : (ring t == m.fu || ring t == m.fm) = false := by
              rw [beq_false_of_ne hf.1, beq_false_of_ne hf.2]; rfl
            obtain ⟨u, hu, _, hU⟩ := hEx (ring t) hp hf.2
            rw [ite_eq_right (by rw [hC]; decide), ite_eq_right (by rw [hC]; decide)]
            generalize m.dssAtFull.getD (ring t) none = o at hU ⊢
            subst hU; dsimp only; rw [dite_eq_left hu]; rfl
        have hSumFn : ((List.range sk.K).map fn).sum = sk.K - 2 := by
          have hFuNe : m.fu ≠ m.fm := by
            intro heq; rw [hFmE] at heq
            by_cases c : m.fu + 1 < sk.K
            · rw [Nat.mod_eq_of_lt c] at heq; omega
            · rw [show m.fu + 1 = sk.K by omega, Nat.mod_self] at heq; omega
          have h1s : ((List.range sk.K).map fun p => if p == m.fu || p == m.fm then 1 else 0).sum = 2 := by
            have hCnt : ∀ L : List Nat, (L.map fun p => if p == m.fu || p == m.fm then 1 else 0).sum =
                (L.filter (fun p => p == m.fu || p == m.fm)).length := by
              intro L; induction L with
              | nil => simp
              | cons a r ih =>
                by_cases h : (a == m.fu || a == m.fm) = true
                · rw [List.map_cons, List.sum_cons, ite_eq_left h, List.filter_cons, ite_eq_left h, List.length_cons, ih]; exact Nat.add_comm 1 _
                · have hf := Bool.eq_false_iff.mpr h
                  rw [List.map_cons, List.sum_cons, ite_eq_right (by rw [hf]; decide), List.filter_cons, ite_eq_right (by rw [hf]; decide), ih]; exact Nat.zero_add _
            rw [hCnt]
            have hPermF : ((List.range sk.K).filter (fun p => p == m.fu || p == m.fm)).Perm [m.fu, m.fm] := by
              have hND : ((List.range sk.K).filter (fun p => p == m.fu || p == m.fm)).Nodup :=
                List.nodup_range.filter _
              have hND2 : [m.fu, m.fm].Nodup := by simp [hFuNe]
              refine (List.perm_ext_iff_of_nodup hND hND2).mpr fun x => ?_
              simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · exact And.right
              · rintro (rfl | rfl)
                · exact ⟨hFuL, Or.inl rfl⟩
                · exact ⟨hFmL, Or.inr rfl⟩
            rw [hPermF.length_eq]; rfl
          have hTot : ((List.range sk.K).map fn).sum +
              ((List.range sk.K).map fun p => if p == m.fu || p == m.fm then 1 else 0).sum = sk.K := by
            have hA : ∀ L : List Nat, (L.map fn).sum + (L.map fun p => if p == m.fu || p == m.fm then 1 else 0).sum = L.length := by
              intro L; induction L with
              | nil => simp
              | cons a r ih =>
                by_cases h : (a == m.fu || a == m.fm) = true
                · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
                  dsimp only [fn]; rw [ite_eq_left h, ite_eq_left h]
                  rw [Nat.add_add_add_comm, ih]; omega
                · have hf := Bool.eq_false_iff.mpr h
                  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
                  dsimp only [fn]; rw [ite_eq_right (by rw [hf]; decide), ite_eq_right (by rw [hf]; decide)]
                  rw [Nat.add_add_add_comm, ih]; omega
            simpa using hA (List.range sk.K)
          omega
        have hM := (hPerm.map fn).sum_eq; rw [List.map_map] at hM
        change ((List.range sk.K).map (fn ∘ ring)).sum = _ at hM
        rw [hEqL]
        change ((List.range sk.K).map (fn ∘ ring)).sum + ecPaired.length = _
        rw [hM, hSumFn, hECL, hESz]; omega
    have hSplitLen : emittedFacesPaired.length =
        dddPaired.length + ((List.range sk.K).map fun t => (sddPairedAt t).length).sum +
        ((List.range sk.K).map fun t => (ssoAt t).length).sum +
        ((List.range sk.K).flatMap fun t => nodeIntFaceAt t ++ fLAt t ++ fRAt t).length +
        ((List.range sk.K).map fun t => (dssAt t).length).sum + ecPaired.length := by
      have hAdd (L : List Nat) (f1 f2 : Nat → Nat) :
          (L.map fun t => f1 t + f2 t).sum = (L.map f1).sum + (L.map f2).sum := by
        induction L with
        | nil => simp
        | cons a r ih => simp [ih]; omega
      simp only [emittedFacesPaired, List.length_append, List.length_flatMap]
      rw [show (List.range sk.K).map (fun t =>
            (sddPairedAt t).length + (nodeIntFaceAt t).length +
            ((ssoAt t).length + (fLAt t).length + (fRAt t).length + (dssAt t).length)) =
          (List.range sk.K).map (fun t => (sddPairedAt t).length +
            ((ssoAt t).length + (((nodeIntFaceAt t).length + (fLAt t).length + (fRAt t).length) + (dssAt t).length)))
          from List.map_congr_left fun _ _ => by omega]
      rw [hAdd, hAdd, hAdd]
      rw [show (List.range sk.K).map (fun t => (nodeIntFaceAt t).length + (fLAt t).length + (fRAt t).length) =
          (List.range sk.K).map (fun t => ((nodeIntFaceAt t).length + (fLAt t).length) + (fRAt t).length) from rfl]
      omega
    have hDddL : dddPaired.length = sk.dddEdgeNbrs.size := by simp [dddPaired]
    have hSsoL : ((List.range sk.K).map fun t => (ssoAt t).length).sum = sk.K := by
      have : ∀ L : List Nat, (L.map fun t => (ssoAt t).length).sum = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ih => simp [ssoAt]; omega
      simpa using this (List.range sk.K)
    have hEul := P.hEuler
    omega
  -- Exact site-classification helpers for `faceSig` and `faceMatchPred`.
  have hSD_s (i : Nat) : sAt i ∈ ShellSites D ∧ sAt i ∉ DeepSites D ∧ sAt i ∉ BoundarySites D :=
    have hs := cRing_shell D hT ha0 hK sh ⟨i % sk.K, Nat.mod_lt _ hKPos⟩
    ⟨hs, not_mem_pair_of_disj (disjoint_shell_deep D) hs, not_mem_pair_of_disj (disjoint_boundary_shell D).symm hs⟩
  have hSD_z (k : Nat) : zAt k ∉ ShellSites D ∧ zAt k ∈ DeepSites D ∧ zAt k ∉ BoundarySites D :=
    have hd := (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
    ⟨not_mem_pair_of_disj (disjoint_shell_deep D).symm hd, hd, not_mem_pair_of_disj (disjoint_boundary_deep D).symm hd⟩
  have hSD_b (b : Fin D.B) : D.boundary.owner b ∉ ShellSites D ∧ D.boundary.owner b ∉ DeepSites D ∧
      D.boundary.owner b ∈ BoundarySites D :=
    have hb := D.boundary.owner_boundary b
    ⟨not_mem_pair_of_disj (disjoint_boundary_shell D) hb, not_mem_pair_of_disj (disjoint_boundary_deep D) hb, hb⟩
  have hFanDir (t : Nat) (ht : t < sk.K) (r : Nat) (hr : r < gOf t) :
      let k := ownerStep D r (cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K))
      dirE (boundaryEdgeFace D k) =
        {(D.boundary.owner k, D.boundary.owner (D.boundary.next k)),
         (D.boundary.owner (D.boundary.next k), cRing D hT ha0 hK shExec ⟨t, ht⟩),
         (cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner k)} := by
    intro k
    have hSt := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).2.2 r (by rw [hGFan ⟨t, ht⟩]; exact hr)
    exact hSt
  have hBndFace_inj : Function.Injective (boundaryEdgeFace D) := by
    intro k1 k2 heq
    have hS1 := (clean_outer_step D hT ha0 hClean hK shExec (bndTagOf k1).1).2.2 (bndTagOf k1).2.val (bndTagOf k1).2.isLt
    have hS2 := (clean_outer_step D hT ha0 hClean hK shExec (bndTagOf k2).1).2.2 (bndTagOf k2).2.val (bndTagOf k2).2.isLt
    rw [hBndTagSpec k1] at hS1; rw [hBndTagSpec k2] at hS2; rw [heq] at hS1
    have hM := (dirE_mem_of_eq D hS1).1
    have hM2 : (D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)) ∈ dirE (boundaryEdgeFace D k2) := hM
    rw [hS2] at hM2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM2
    rcases hM2 with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
    · exact D.boundary.owner_injective ha
    · exact absurd (hb ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK shExec _))
    · exact absurd (ha ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK shExec _))
  have hSigFan (k : Fin D.B) : faceSig D (boundaryEdgeFace D k) = (0, 1, 2) := by
    have hS := (clean_outer_step D hT ha0 hClean hK shExec (bndTagOf k).1).2.2 (bndTagOf k).2.val (bndTagOf k).2.isLt
    rw [hBndTagSpec k] at hS
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D hS
    have hs := cRing_shell D hT ha0 hK shExec (bndTagOf k).1
    have hsD := not_mem_pair_of_disj (disjoint_shell_deep D) hs
    have hsB := not_mem_pair_of_disj (disjoint_boundary_shell D).symm hs
    rw [faceSig_of_three D h1 h2 h3 hV]; simp [hSD_b, hs, hsD, hsB]
  have hSsoDirExec (t : Nat) (ht : t < sk.K) :
      dirE ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t, ht⟩).cast szP.symm)) =
        {(cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩, cRing D hT ha0 hK shExec ⟨t, ht⟩),
         (cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (cBOf D hT ha0 hK shExec t)),
         (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩)} :=
    sso_dir_eq D hT ha0 hK shExec ⟨t, ht⟩
  have hSigSso (t : Nat) (ht : t < sk.K) :
      faceSig D ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t, ht⟩).cast szP.symm)) = (0, 2, 1) := by
    have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (hSsoDirExec t ht)
    have hs1 := cRing_shell D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩
    have hs2 := cRing_shell D hT ha0 hK shExec ⟨t, ht⟩
    rw [faceSig_of_three D h1 h2 h3 hV]
    simp [hSD_b, hs1, hs2, not_mem_pair_of_disj (disjoint_shell_deep D) hs1,
      not_mem_pair_of_disj (disjoint_shell_deep D) hs2,
      not_mem_pair_of_disj (disjoint_boundary_shell D).symm hs1,
      not_mem_pair_of_disj (disjoint_boundary_shell D).symm hs2]
  have hSsoInj (t1 t2 : Nat) (h1 : t1 < sk.K) (h2 : t2 < sk.K)
      (heq : (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t1, h1⟩).cast szP.symm) =
             (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t2, h2⟩).cast szP.symm)) : t1 = t2 := by
    have d1 := hSsoDirExec t1 h1; have d2 := hSsoDirExec t2 h2; rw [heq] at d1
    have hM := (dirE_mem_of_eq D d1).1
    have hM2 : (cRing D hT ha0 hK shExec ⟨(t1 + 1) % sk.K, Nat.mod_lt _ hKPos⟩, cRing D hT ha0 hK shExec ⟨t1, h1⟩) ∈
        dirE ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t2, h2⟩).cast szP.symm)) := hM
    rw [d2] at hM2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM2
    rcases hM2 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
    · exact cRing_inj_val D hT ha0 hK shExec h1 h2 hb
    · exact absurd (hb ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK shExec _))
    · exact absurd (ha ▸ D.boundary.owner_boundary _) (not_mem_pair_of_disj (disjoint_boundary_shell D).symm (cRing_shell D hT ha0 hK shExec _))
  have hSigOfList :
      (∀ f ∈ dddPaired.map Prod.snd, faceSig D f = (3, 0, 0)) ∧
      (∀ f ∈ ((List.range sk.K).flatMap sddPairedAt).map Prod.snd, faceSig D f = (2, 1, 0)) ∧
      (∀ f ∈ ((List.range sk.K).flatMap dssAt).map Prod.snd, faceSig D f = (1, 2, 0)) ∧
      (∀ f ∈ ((List.range sk.K).flatMap ssoAt).map Prod.snd, faceSig D f = (0, 2, 1)) ∧
      (∀ f ∈ ((List.range sk.K).flatMap fun t => nodeIntFaceAt t ++ fLAt t ++ fRAt t).map Prod.snd, faceSig D f = (0, 1, 2)) ∧
      (∀ f ∈ ecPaired.map Prod.snd, faceSig D f = (1, 2, 0) ∨ faceSig D f = (0, 3, 0)) := by
    have hIsDeep (x : Fin D.m) (hx : x ∈ DeepSites D) :
        (if x ∈ DeepSites D then 1 else 0) = 1 ∧ (if x ∈ ShellSites D then 1 else 0) = 0 ∧ (if x ∈ BoundarySites D then 1 else 0) = 0 :=
      ⟨ite_eq_left hx, ite_eq_right (not_mem_pair_of_disj (disjoint_shell_deep D).symm hx),
       ite_eq_right (not_mem_pair_of_disj (disjoint_boundary_deep D).symm hx)⟩
    have hIsShell (x : Fin D.m) (hx : x ∈ ShellSites D) :
        (if x ∈ DeepSites D then 1 else 0) = 0 ∧ (if x ∈ ShellSites D then 1 else 0) = 1 ∧ (if x ∈ BoundarySites D then 1 else 0) = 0 :=
      ⟨ite_eq_right (not_mem_pair_of_disj (disjoint_shell_deep D) hx), ite_eq_left hx,
       ite_eq_right (not_mem_pair_of_disj (disjoint_boundary_shell D).symm hx)⟩
    have hSigDDD (j : Fin sk.dddEdgeNbrs.size) : faceSig D (core.dddFace j) = (3, 0, 0) := by
      have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hDDD_dir j)
      rw [faceSig_of_three D h1 h2 h3 hV]
      have h0 := hIsDeep _ (core.deepBij ⟨sk.dddEdgeNbrs[j].1 % sk.d, Nat.mod_lt _ core.hdPos⟩).property
      have h1' := hIsDeep _ (core.deepBij ⟨sk.dddEdgeNbrs[j].2.1 % sk.d, Nat.mod_lt _ core.hdPos⟩).property
      have h2' := hIsDeep _ (core.deepBij ⟨sk.dddEdgeNbrs[j].2.2.1 % sk.d, Nat.mod_lt _ core.hdPos⟩).property
      have hGE : sk.dddEdgeNbrs.toList.get ⟨j.val, by simp⟩ = sk.dddEdgeNbrs[j] := by
        simp [Array.getElem_toList]
      simp only [hGE, h0.1, h0.2.1, h0.2.2, h1'.1, h1'.2.1, h1'.2.2, h2'.1, h2'.2.1, h2'.2.2]
    have hSigSDD (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
        faceSig D (core.sddFace i j) = (2, 1, 0) := by
      have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hSDD_dir i j)
      rw [faceSig_of_three D h1 h2 h3 hV]
      have hS := hIsShell _ (cRing_shell D hT ha0 hK sh i)
      have hDk (k : Nat) := hIsDeep _ (core.deepBij ⟨k % sk.d, Nat.mod_lt _ core.hdPos⟩).property
      simp only [hS.1, hS.2.1, hS.2.2, (hDk _).1, (hDk _).2.1, (hDk _).2.2]
    have hSigDSS (u : Fin sk.Kp) : faceSig D (core.dssFace u) = (1, 2, 0) := by
      have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hDSS_dir u)
      rw [faceSig_of_three D h1 h2 h3 hV]
      have hS1 := cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩
      have hS2 := cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩
      have hD := (core.deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).property
      simp only [hS1, hS2, hD,
        not_mem_pair_of_disj (disjoint_shell_deep D) hS1,
        not_mem_pair_of_disj (disjoint_shell_deep D) hS2,
        not_mem_pair_of_disj (disjoint_boundary_shell D).symm hS1,
        not_mem_pair_of_disj (disjoint_boundary_shell D).symm hS2,
        not_mem_pair_of_disj (disjoint_shell_deep D).symm hD,
        not_mem_pair_of_disj (disjoint_boundary_deep D).symm hD, ↓reduceIte]
    have hSigEar (e : Fin sk.ears.size) : faceSig D (core.earFace e) = (0, 3, 0) := by
      have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hEar_dir e)
      rw [faceSig_of_three D h1 h2 h3 hV]
      have hS1 := cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD (sk.ears.toList.get ⟨e.val, by simp⟩).1 0 % sk.K, Nat.mod_lt _ hKPos⟩
      have hS2 := cRing_shell D hT ha0 hK sh ⟨(sk.ears.toList.get ⟨e.val, by simp⟩).2 % sk.K, Nat.mod_lt _ hKPos⟩
      have hS3 := cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD (((sk.ears.toList.get ⟨e.val, by simp⟩).1 + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩
      simp only [hS1, hS2, hS3,
        not_mem_pair_of_disj (disjoint_shell_deep D) hS1,
        not_mem_pair_of_disj (disjoint_shell_deep D) hS2,
        not_mem_pair_of_disj (disjoint_shell_deep D) hS3,
        not_mem_pair_of_disj (disjoint_boundary_shell D).symm hS1,
        not_mem_pair_of_disj (disjoint_boundary_shell D).symm hS2,
        not_mem_pair_of_disj (disjoint_boundary_shell D).symm hS3, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      simp only [dddPaired, List.map_map, Function.comp_def, List.mem_map] at hf
      obtain ⟨j, _, rfl⟩ := hf; exact hSigDDD j
    · intro f hf
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hf
      obtain ⟨t, _, hf'⟩ := hf
      simp only [sddPairedAt, List.map_map, Function.comp_def, List.mem_map] at hf'
      obtain ⟨j, _, rfl⟩ := hf'; exact hSigSDD ⟨ring t, Nat.mod_lt _ hKPos⟩ j
    · intro f hf
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hf
      obtain ⟨t, _, hf'⟩ := hf; unfold dssAt at hf'
      by_cases hE : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true
      · rw [ite_eq_left hE] at hf'; cases hf'
      · rw [ite_eq_right hE] at hf'
        split at hf'
        · cases hf'
        · rename_i u hG
          by_cases hu : u < sk.Kp
          · simp only [hu, ↓reduceDIte, List.map_singleton, List.mem_singleton] at hf'
            subst hf'; exact hSigDSS ⟨u, hu⟩
          · simp [hu] at hf'
    · intro f hf; simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hf
      obtain ⟨t, ht, hf'⟩ := hf; simp only [ssoAt, List.map_singleton, List.mem_singleton] at hf'
      subst hf'; simp only [Nat.mod_eq_of_lt ht]; exact hSigSso t ht
    · intro f hf; simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hf
      obtain ⟨t, _, hf'⟩ := hf
      have hSub : ∀ x ∈ (nodeIntFaceAt t ++ fLAt t ++ fRAt t).map Prod.snd, ∃ k : Fin D.B, x = boundaryEdgeFace D k := by
        intro x hx; simp only [List.map_append, List.mem_append] at hx
        rcases hx with (h1 | h2) | h3
        · unfold nodeIntFaceAt at h1
          by_cases hg3 : gOf t ≥ 3
          · rw [ite_eq_left hg3] at h1
            simp only [List.map_map, Function.comp_def, List.mem_map] at h1
            obtain ⟨q, _, rfl⟩ := h1; exact ⟨_, rfl⟩
          · rw [ite_eq_right hg3] at h1; cases h1
        · unfold fLAt at h2
          by_cases hg1 : gOf t = 1
          · rw [ite_eq_left hg1] at h2; simp at h2; exact ⟨_, h2⟩
          · by_cases hg2 : gOf t ≥ 2
            · rw [ite_eq_right hg1, ite_eq_left hg2] at h2; simp at h2; exact ⟨_, h2⟩
            · rw [ite_eq_right hg1, ite_eq_right hg2] at h2; cases h2
        · unfold fRAt at h3
          by_cases hgn : gOf ((t + 1) % sk.K) ≥ 2
          · rw [ite_eq_left hgn] at h3; simp at h3; exact ⟨_, h3⟩
          · rw [ite_eq_right hgn] at h3; cases h3
      obtain ⟨k, rfl⟩ := hSub f hf'; exact hSigFan k
    · intro f hf; unfold ecPaired at hf
      by_cases hc : sk.cSS = 1
      · simp only [hc, ↓reduceDIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · by_cases hr : m.rep < sk.Kp
          · rw [dite_eq_left hr]; exact Or.inl (hSigDSS ⟨m.rep, hr⟩)
          · rw [dite_eq_right hr]; exact Or.inr (hSigEar _)
        · exact Or.inr (hSigEar _)
      · simp [hc] at hf
  have hRingInj : ∀ t1 t2, t1 < sk.K → t2 < sk.K → ring t1 = ring t2 → t1 = t2 := by
    intro t1 t2 h1 h2 heq
    have hR := congrArg (fun x => (x + sk.K - off % sk.K) % sk.K) heq
    have hOff : off % sk.K < sk.K := Nat.mod_lt _ hKPos
    have hSimp (t : Nat) (ht : t < sk.K) : ((off + t) % sk.K + sk.K - off % sk.K) % sk.K = t := by
      rw [show (off + t) % sk.K = (off % sk.K + t) % sk.K by rw [Nat.mod_add_mod]]
      by_cases c : off % sk.K + t < sk.K
      · rw [Nat.mod_eq_of_lt c, show off % sk.K + t + sk.K - off % sk.K = t + sk.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      · rw [show off % sk.K + t = (off % sk.K + t - sk.K) + sk.K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : off % sk.K + t - sk.K < sk.K),
            show off % sk.K + t - sk.K + sk.K - off % sk.K = t by omega, Nat.mod_eq_of_lt ht]
    dsimp only [ring] at hR; rwa [hSimp t1 h1, hSimp t2 h2] at hR
  have hDssAt_inj : ∀ p1 p2 u, p1 < sk.K → p2 < sk.K →
      m.dssAtFull.getD p1 none = some u → m.dssAtFull.getD p2 none = some u → p1 = p2 := by
    intro p1 p2 u h1 h2 e1 e2
    rcases hModeOk with ⟨h0, hm⟩ | ⟨h1', hm⟩
    · rw [dssAtFull_cSS0_spec h0 hm h1] at e1; rw [dssAtFull_cSS0_spec h0 hm h2] at e2
      injection e1 with u1; injection e2 with u2; exact u1.trans u2.symm
    · have ⟨_, hFm, hEx, _⟩ := dssAtFull_ear_spec hWF h1' hm
      have hn1 : p1 ≠ m.fm := fun he => by rw [he, hFm] at e1; cases e1
      have hn2 : p2 ≠ m.fm := fun he => by rw [he, hFm] at e2; cases e2
      obtain ⟨u1, _, hi1, hE1⟩ := hEx p1 h1 hn1
      obtain ⟨u2, _, hi2, hE2⟩ := hEx p2 h2 hn2
      rw [hE1] at e1; rw [hE2] at e2
      have : u1 = u2 := (Option.some.inj e1).trans (Option.some.inj e2).symm
      rw [← hi1, ← hi2, this]
  have hFaces_nodup : (emittedFacesPaired.map Prod.snd).Nodup := by
    let sddL := ((List.range sk.K).flatMap sddPairedAt).map Prod.snd
    let dssL := ((List.range sk.K).flatMap dssAt).map Prod.snd
    let ssoL := ((List.range sk.K).flatMap ssoAt).map Prod.snd
    let fanL := ((List.range sk.K).flatMap fun t => nodeIntFaceAt t ++ fLAt t ++ fRAt t).map Prod.snd
    let dddL := dddPaired.map Prod.snd
    let ec0L := (ecPaired.map Prod.snd).take 1
    let ec1L := (ecPaired.map Prod.snd).drop 1
    have hPerm : (emittedFacesPaired.map Prod.snd).Perm
        (dddL ++ sddL ++ (dssL ++ ec0L) ++ ec1L ++ ssoL ++ fanL) := by
      have hPerStep : ∀ L : List Nat,
          (L.flatMap fun t => sddPairedAt t ++ nodeIntFaceAt t ++ (ssoAt t ++ fLAt t ++ fRAt t ++ dssAt t)).Perm
          (L.flatMap sddPairedAt ++ L.flatMap dssAt ++ L.flatMap ssoAt ++
            L.flatMap (fun t => nodeIntFaceAt t ++ fLAt t ++ fRAt t)) := by
        intro L; induction L with
        | nil => simp
        | cons t rest ih =>
          simp only [List.flatMap_cons]
          have hMove : ∀ (a b c d e f : List (FaceEmitS3 × D.Face)),
              (a ++ b ++ (c ++ d ++ e ++ f)).Perm (a ++ f ++ c ++ (b ++ d ++ e)) := by
            intro a b c d e f
            refine List.perm_iff_count.mpr fun x => ?_
            simp [List.count_append]; omega
          have hS := hMove (sddPairedAt t) (nodeIntFaceAt t) (ssoAt t) (fLAt t) (fRAt t) (dssAt t)
          refine (hS.append ih).trans ?_
          refine List.perm_iff_count.mpr fun x => ?_
          simp [List.count_append]; omega
      have hFlat := (hPerStep (List.range sk.K)).map Prod.snd
      have hEC : ecPaired.map Prod.snd = ec0L ++ ec1L := (List.take_append_drop 1 _).symm
      have hAll : (emittedFacesPaired.map Prod.snd).Perm (dddL ++ sddL ++ dssL ++ ssoL ++ fanL ++ (ec0L ++ ec1L)) := by
        simp only [emittedFacesPaired, List.map_append]
        rw [hEC]
        have hMid := (hFlat.append_left dddL).append_right (ec0L ++ ec1L)
        refine hMid.trans ?_
        refine List.perm_iff_count.mpr fun x => ?_
        simp [dddL, sddL, dssL, ssoL, fanL, List.count_append, List.map_append]
      refine hAll.trans ?_
      refine List.perm_iff_count.mpr fun x => ?_
      simp [List.count_append]; omega
    rw [hPerm.nodup_iff]
    have hND_ddd : dddL.Nodup := by
      simp only [dddL, dddPaired, List.map_map, Function.comp_def]
      exact (List.nodup_finRange _).map core.hDDD_inj
    have hND_sdd : sddL.Nodup := by
      simp only [sddL, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun t _ => ?_, ?_⟩
      · simp only [sddPairedAt, List.map_map, Function.comp_def]
        exact (List.nodup_finRange _).map fun j1 j2 h =>
          Fin.ext (core.hSDD_inj ⟨ring t, Nat.mod_lt _ hKPos⟩ ⟨ring t, Nat.mod_lt _ hKPos⟩ j1 j2 h).2
      · refine List.nodup_range.pairwise_of_forall_ne fun t1 h1 t2 h2 hne f hf1 hf2 => ?_
        simp only [sddPairedAt, List.map_map, Function.comp_def, List.mem_map] at hf1 hf2
        obtain ⟨j1, _, rfl⟩ := hf1; obtain ⟨j2, _, hEq⟩ := hf2
        have hP := congrArg Fin.val (core.hSDD_inj ⟨ring t2, Nat.mod_lt _ hKPos⟩ ⟨ring t1, Nat.mod_lt _ hKPos⟩ j2 j1 hEq).1
        exact hne (hRingInj t1 t2 (List.mem_range.mp h1) (List.mem_range.mp h2) hP.symm)
    have hND_dss : dssL.Nodup := by
      simp only [dssL, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun t _ => ?_, ?_⟩
      · unfold dssAt
        by_cases hE : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true
        · rw [ite_eq_left hE]; simp
        · rw [ite_eq_right hE]
          cases m.dssAtFull.getD (ring t) none with
          | none => simp
          | some u => dsimp only; by_cases hu : u < sk.Kp <;> simp [hu]
      · refine List.nodup_range.pairwise_of_forall_ne fun t1 h1 t2 h2 hne f hf1 hf2 => ?_
        have hGet {t} (hf : f ∈ (dssAt t).map Prod.snd) :
            ∃ (u : Nat) (hu : u < sk.Kp), m.dssAtFull.getD (ring t) none = some u ∧ f = core.dssFace ⟨u, hu⟩ := by
          unfold dssAt at hf
          by_cases hE : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true
          · rw [ite_eq_left hE] at hf; cases hf
          · rw [ite_eq_right hE] at hf
            generalize hG : m.dssAtFull.getD (ring t) none = o at hf
            cases o with
            | none => simp at hf
            | some u =>
              by_cases hu : u < sk.Kp
              · simp only [hu, ↓reduceDIte, List.map_singleton, List.mem_singleton] at hf
                exact ⟨u, hu, rfl, hf⟩
              · simp [hu] at hf
        obtain ⟨u1, hu1, hG1, rfl⟩ := hGet hf1
        obtain ⟨u2, hu2, hG2, hEq⟩ := hGet hf2
        have hU := congrArg Fin.val (core.hDSS_inj hEq); dsimp only at hU; subst hU
        exact hne (hRingInj t1 t2 (List.mem_range.mp h1) (List.mem_range.mp h2)
          (hDssAt_inj _ _ u1 (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) hG1 hG2))
    have hND_ec0 : ec0L.Nodup := by
      unfold ec0L ecPaired; by_cases hc : sk.cSS = 1 <;> simp [hc]
    have hND_ec1 : ec1L.Nodup := by
      unfold ec1L ecPaired; by_cases hc : sk.cSS = 1 <;> simp [hc]
    have hDisj_dss_ec0 : ∀ f ∈ dssL, f ∉ ec0L := by
      intro f hf1 hf2
      unfold ec0L ecPaired at hf2
      by_cases hc : sk.cSS = 1
      · have hM45 : modeId = 4 ∨ modeId = 5 := by
          rcases hModeOk with ⟨h0, _⟩ | ⟨_, hm⟩
          · omega
          · exact hm
        have ⟨hAt, _, _, _, hFuEq, _, _, _, hRepM, hFuLt, _⟩ := dssAtFull_ear_spec hWF hc hM45
        simp only [hc, ↓reduceDIte, List.map_cons, List.map_nil, List.take_succ_cons,
          List.take_zero, List.mem_singleton] at hf2
        rw [dite_eq_left hRepM] at hf2
        subst hf2
        simp only [dssL, List.map_flatMap, List.mem_flatMap, List.mem_range] at hf1
        obtain ⟨t, _, hf'⟩ := hf1
        unfold dssAt at hf'
        simp only [hMIsEar, hc, beq_self_eq_true, Bool.true_and] at hf'
        by_cases hSkip : (ring t == m.fu || ring t == m.fm) = true
        · rw [ite_eq_left hSkip] at hf'; cases hf'
        · rw [ite_eq_right hSkip] at hf'
          generalize hG : m.dssAtFull.getD (ring t) none = o at hf'
          cases o with
          | none => simp at hf'
          | some u =>
            by_cases hu : u < sk.Kp
            · simp only [hu, ↓reduceDIte, List.map_singleton, List.mem_singleton] at hf'
              have hU := congrArg Fin.val (core.hDSS_inj hf'); dsimp only at hU; subst hU
              have hFu := hAt m.rep hRepM; rw [← hFuEq] at hFu
              have hEqR : ring t = m.fu := hDssAt_inj _ _ m.rep (Nat.mod_lt _ hKPos) hFuLt hG hFu
              exact absurd (by simp [hEqR] : (ring t == m.fu || ring t == m.fm) = true) hSkip
            · simp [hu] at hf'
      · simp [hc] at hf2
    have hND_sso : ssoL.Nodup := by
      simp only [ssoL, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun _ _ => by simp [ssoAt], List.nodup_range.pairwise_of_forall_ne fun t1 h1 t2 h2 hne f hf1 hf2 => ?_⟩
      have ht1 := List.mem_range.mp h1; have ht2 := List.mem_range.mp h2
      simp only [ssoAt, List.map_singleton, List.mem_singleton, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hf1 hf2
      exact hne (hSsoInj t1 t2 ht1 ht2 (hf1.symm.trans hf2))
    have hND_fan : fanL.Nodup := by
      have hEq : fanL = (emittedBndsPaired.map Prod.snd).map (boundaryEdgeFace D) := by
        simp only [fanL, emittedBndsPaired, List.map_flatMap]
        refine List.flatMap_congr fun t _ => ?_
        unfold nodeIntFaceAt fLAt fRAt bndEmitAt
        simp only [List.map_append]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
        · by_cases h3 : gOf t ≥ 3 <;> simp [h3, List.map_map, Function.comp_def]
        · by_cases h1' : gOf t = 1
          · simp [h1']
          · by_cases h2' : gOf t ≥ 2 <;> simp [h1', h2']
        · by_cases hn : gOf ((t + 1) % sk.K) ≥ 2 <;> simp [hn]
      rw [hEq]; exact hBnds_nodup.map hBndFace_inj
    have hIsDeep' (x : Fin D.m) (hx : x ∈ DeepSites D) :
        x ∈ DeepSites D ∧ x ∉ ShellSites D ∧ x ∉ BoundarySites D :=
      ⟨hx, not_mem_pair_of_disj (disjoint_shell_deep D).symm hx,
       not_mem_pair_of_disj (disjoint_boundary_deep D).symm hx⟩
    have hIsShell' (x : Fin D.m) (hx : x ∈ ShellSites D) :
        x ∉ DeepSites D ∧ x ∈ ShellSites D ∧ x ∉ BoundarySites D :=
      ⟨not_mem_pair_of_disj (disjoint_shell_deep D) hx, hx,
       not_mem_pair_of_disj (disjoint_boundary_shell D).symm hx⟩
    have hSigEc0 : ∀ f ∈ ec0L, faceSig D f = (1, 2, 0) := by
      intro f hf; unfold ec0L ecPaired at hf
      by_cases hc : sk.cSS = 1
      · have hM45 : modeId = 4 ∨ modeId = 5 := by
          rcases hModeOk with ⟨h0, _⟩ | ⟨_, hm⟩
          · omega
          · exact hm
        have hRepLt := (dssAtFull_ear_spec hWF hc hM45).2.2.2.2.2.2.2.2.1
        simp only [hc, ↓reduceDIte, List.map_cons, List.map_nil, List.take_succ_cons,
          List.take_zero, List.mem_singleton] at hf
        rw [dite_eq_left hRepLt] at hf
        subst hf
        have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hDSS_dir ⟨m.rep, hRepLt⟩)
        rw [faceSig_of_three D h1 h2 h3 hV]
        have hS1 := hIsShell' _ (cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD m.rep 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        have hS2 := hIsShell' _ (cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD ((m.rep + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        have hD := hIsDeep' _ (core.deepBij ⟨sk.dssDeep.getD m.rep 0 % sk.d, Nat.mod_lt _ core.hdPos⟩).property
        simp only [hS1.1, hS1.2.1, hS1.2.2, hS2.1, hS2.2.1, hS2.2.2, hD.1, hD.2.1, hD.2.2]; rfl
      · simp [hc] at hf
    have hSigEc1 : ∀ f ∈ ec1L, faceSig D f = (0, 3, 0) := by
      intro f hf; unfold ec1L ecPaired at hf
      by_cases hc : sk.cSS = 1
      · simp only [hc, ↓reduceDIte, List.map_cons, List.map_nil, List.drop_succ_cons,
          List.drop_zero, List.mem_singleton] at hf
        subst hf
        have hSz0 : 0 < sk.ears.size := by obtain ⟨_, _, hEL, _⟩ := P.hCSS1_ear hc; rw [← Array.length_toList, hEL]; simp
        have ⟨hV, h1, h2, h3⟩ := faceSig_of_dirE D (core.hEar_dir ⟨0, hSz0⟩)
        rw [faceSig_of_three D h1 h2 h3 hV]
        have hS1 := hIsShell' _ (cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD (sk.ears.toList.get ⟨0, by simp [hSz0]⟩).1 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        have hS2 := hIsShell' _ (cRing_shell D hT ha0 hK sh ⟨(sk.ears.toList.get ⟨0, by simp [hSz0]⟩).2 % sk.K, Nat.mod_lt _ hKPos⟩)
        have hS3 := hIsShell' _ (cRing_shell D hT ha0 hK sh ⟨sk.i2f.getD (((sk.ears.toList.get ⟨0, by simp [hSz0]⟩).1 + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        simp only [hS1.1, hS1.2.1, hS1.2.2, hS2.1, hS2.2.1, hS2.2.2, hS3.1, hS3.2.1, hS3.2.2]; rfl
      · simp [hc] at hf
    have hSigDE : ∀ f ∈ dssL ++ ec0L, faceSig D f = (1, 2, 0) := fun f hf => by
      rcases List.mem_append.mp hf with h | h; exact hSigOfList.2.2.1 f h; exact hSigEc0 f h
    have hDisjSig {L1 L2 : List D.Face} {s1 s2 : Nat × Nat × Nat} (hs : s1 ≠ s2)
        (h1 : ∀ f ∈ L1, faceSig D f = s1) (h2 : ∀ f ∈ L2, faceSig D f = s2) :
        ∀ f ∈ L1, ∀ g ∈ L2, f ≠ g := fun f hf1 g hf2 heq => hs ((h1 f hf1).symm.trans (heq ▸ h2 g hf2))
    have hND_de : (dssL ++ ec0L).Nodup := List.nodup_append.mpr ⟨hND_dss, hND_ec0, fun f hf g hg heq => hDisj_dss_ec0 f hf (heq ▸ hg)⟩
    have hND_12 : (dddL ++ sddL).Nodup :=
      List.nodup_append.mpr ⟨hND_ddd, hND_sdd, hDisjSig (by decide) hSigOfList.1 hSigOfList.2.1⟩
    have hND_123 : (dddL ++ sddL ++ (dssL ++ ec0L)).Nodup :=
      List.nodup_append.mpr ⟨hND_12, hND_de, fun f hf12 g hf3 heq => by
        rcases List.mem_append.mp hf12 with h1 | h2
        · exact hDisjSig (by decide) hSigOfList.1 hSigDE f h1 g hf3 heq
        · exact hDisjSig (by decide) hSigOfList.2.1 hSigDE f h2 g hf3 heq⟩
    have hND_1234 : (dddL ++ sddL ++ (dssL ++ ec0L) ++ ec1L).Nodup :=
      List.nodup_append.mpr ⟨hND_123, hND_ec1, fun f hf123 g hf4 heq => by
        rcases List.mem_append.mp hf123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hDisjSig (by decide) hSigOfList.1 hSigEc1 f h1 g hf4 heq
          · exact hDisjSig (by decide) hSigOfList.2.1 hSigEc1 f h2 g hf4 heq
        · exact hDisjSig (by decide) hSigDE hSigEc1 f h3 g hf4 heq⟩
    have hND_12345 : (dddL ++ sddL ++ (dssL ++ ec0L) ++ ec1L ++ ssoL).Nodup :=
      List.nodup_append.mpr ⟨hND_1234, hND_sso, fun f hf g hf5 heq => by
        rcases List.mem_append.mp hf with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hDisjSig (by decide) hSigOfList.1 hSigOfList.2.2.2.1 f h1 g hf5 heq
            · exact hDisjSig (by decide) hSigOfList.2.1 hSigOfList.2.2.2.1 f h2 g hf5 heq
          · exact hDisjSig (by decide) hSigDE hSigOfList.2.2.2.1 f h3 g hf5 heq
        · exact hDisjSig (by decide) hSigEc1 hSigOfList.2.2.2.1 f h4 g hf5 heq⟩
    exact List.nodup_append.mpr ⟨hND_12345, hND_fan, fun f hf g hf6 heq => by
      rcases List.mem_append.mp hf with h1234 | h5
      · rcases List.mem_append.mp h1234 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hDisjSig (by decide) hSigOfList.1 hSigOfList.2.2.2.2.1 f h1 g hf6 heq
            · exact hDisjSig (by decide) hSigOfList.2.1 hSigOfList.2.2.2.2.1 f h2 g hf6 heq
          · exact hDisjSig (by decide) hSigDE hSigOfList.2.2.2.2.1 f h3 g hf6 heq
        · exact hDisjSig (by decide) hSigEc1 hSigOfList.2.2.2.2.1 f h4 g hf6 heq
      · exact hDisjSig (by decide) hSigOfList.2.2.2.1 hSigOfList.2.2.2.2.1 f h5 g hf6 heq⟩
  have hFaceMatchAll : ∀ pr ∈ emittedFacesPaired, faceMatchPred pr.1 pr.2 := by
    have hVRole_sAt (idx : Nat) :
        let t := (idx + sk.K - off % sk.K) % sk.K
        vRole (sAt idx) = m.sv (ring t) (gOf t) := by
      intro t
      have ht : t < sk.K := Nat.mod_lt _ hKPos
      have hRT : ring t = idx % sk.K := by
        dsimp only [ring, t]; rw [Nat.add_mod_mod]
        have hO : off % sk.K < sk.K := Nat.mod_lt _ hKPos
        have hOLe : off % sk.K ≤ off := Nat.mod_le off sk.K
        have hD : off - off % sk.K = sk.K * (off / sk.K) := by have := Nat.div_add_mod off sk.K; omega
        rw [show off + (idx + sk.K - off % sk.K) = idx + (off - off % sk.K) + sk.K by omega,
            Nat.add_mod_right, hD, Nat.add_mul_mod_self_left]
      have hEq : sAt idx = cRing D hT ha0 hK shExec ⟨t, ht⟩ := by
        rw [hShExecRingLt t ht]; simp [sAt, hRT]
      rw [hEq, hVRole_sExec t ht]
    have hI2fLt : ∀ u < sk.Kp, sk.i2f.getD u 0 < sk.K := by
      intro u hu
      by_cases h1 : sk.cSS = 1
      · obtain ⟨_, fm, _, _, _, _, _, hEq, _⟩ := P.hCSS1_ear h1
        have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
        have hm : sk.i2f.getD u 0 ∈ (List.range sk.K).filter (· != fm) := by
          rw [← hEq, show sk.i2f.getD u 0 = sk.i2f[u]'hu' by simp [Array.getD, hu']]; exact List.getElem_mem _
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      · have h0 : sk.cSS = 0 := by have := P.hCSS1; omega
        obtain ⟨_, _, hEq⟩ := P.hCSS0 h0
        have hu' : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
        have hm : sk.i2f.getD u 0 ∈ List.range sk.K := by
          rw [← hEq, show sk.i2f.getD u 0 = sk.i2f[u]'hu' by simp [Array.getD, hu']]; exact List.getElem_mem _
        exact List.mem_range.mp hm
    have hP_to_t (p : Nat) (hp : p < sk.K) : ∃ t < sk.K, ring t = p := by
      refine ⟨(p + sk.K - off % sk.K) % sk.K, Nat.mod_lt _ hKPos, ?_⟩
      dsimp only [ring]; rw [Nat.add_mod_mod]
      have hO : off % sk.K < sk.K := Nat.mod_lt _ hKPos
      have hOLe : off % sk.K ≤ off := Nat.mod_le off sk.K
      have hD : off - off % sk.K = sk.K * (off / sk.K) := by have := Nat.div_add_mod off sk.K; omega
      rw [show off + (p + sk.K - off % sk.K) = p + (off - off % sk.K) + sk.K by omega,
          Nat.add_mod_right, hD, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    intro pr hpr
    rcases List.mem_append.mp hpr with hMain | hEC
    · rcases List.mem_append.mp hMain with hDDD | hLoop
      · -- `ddd` face
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hDDD
        have hMemDDD : sk.dddEdgeNbrs[j] ∈ sk.dddEdgeNbrs.toList := by
          rw [Array.mem_toList_iff]; exact Array.getElem_mem j.isLt
        have ⟨hd0, hd1, hd2, _, _, _, hf12, hf20, hf01⟩ := P.hDDD_lt _ hMemDDD
        rcases hE : sk.dddEdgeNbrs[j] with ⟨d0, d1, d2, f12, f20, f01⟩
        rw [hE] at hd0 hd1 hd2 hf12 hf20 hf01
        have hDir := core.hDDD_dir j; rw [hE] at hDir
        have hInPool (a b fO) (hm : (a, b, 1, fO, (0 : Int)) ∈ [(sk.K + d1, sk.K + d2, 1, f12, 0),
            (sk.K + d2, sk.K + d0, 1, f20, 0), (sk.K + d0, sk.K + d1, 1, f01, 0)]) :
            (a, b, 1, fO, (0 : Int)) ∈ pool :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hMemDDD, by rw [hE]; exact hm⟩))))
        have hSIdZ (d : Nat) (hd : d < sk.d) : siteId (zAt d) = some (sk.K + d) := by
          simpa [Nat.mod_eq_of_lt hd] using hSiteId_z d
        have hVRZ (d : Nat) (hd : d < sk.d) : eSpec.vRole (zAt d) = m.dv.getD d default := by
          change vRole (zAt d) = _; rw [hVRole_z d, Nat.mod_eq_of_lt hd]
        have hMk := hMkFaceMatch (f := core.dddFace j) (ft0S := 1) (ft1S := 1) (ft2S := 1)
          (ft0O := f12) (ft1O := f20) (ft2O := f01) (od0 := 0) (od1 := 0) (od2 := 0) hDir
          (hEdgeFT_pool _ _ (hSIdZ d1 hd1) (hSIdZ d2 hd2) (hInPool _ _ _ List.mem_cons_self))
          (hEdgeFT_pool _ _ (hSIdZ d2 hd2) (hSIdZ d0 hd0) (hInPool _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (hEdgeFT_pool _ _ (hSIdZ d0 hd0) (hSIdZ d1 hd1) (hInPool _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (fun h => by omega) (fun h => by omega) (fun h => by omega)
          (by decide) (by decide) (by decide)
        rw [hVRZ d0 hd0, hVRZ d1 hd1, hVRZ d2 hd2] at hMk
        exact hMk
      · obtain ⟨t, htR, htP⟩ := List.mem_flatMap.mp hLoop
        have ht : t < sk.K := List.mem_range.mp htR
        have hPPrev : (ring t + sk.K - 1) % sk.K = ring ((t + sk.K - 1) % sk.K) := by
          dsimp only [ring]
          rw [show (off + t) % sk.K + sk.K - 1 = (off + t) % sk.K + (sk.K - 1) by omega]
          rw [Nat.mod_add_mod, show off + t + (sk.K - 1) = off + (t + sk.K - 1) by omega, Nat.add_mod_mod]
        have hPNxt : (ring t + 1) % sk.K = ring ((t + 1) % sk.K) := by
          dsimp only [ring]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
        rcases List.mem_append.mp htP with hSddNi | hTr
        · rcases List.mem_append.mp hSddNi with hSdd | hNi
          · -- `sdd` face
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hSdd
            set p := ring t; have hp : p < sk.K := Nat.mod_lt _ hKPos
            have hjS : j.val < (sk.sddEdgeNbrs.getD p #[]).size := j.isLt
            have hMemSDD : (sk.sddEdgeNbrs.getD p #[]).getD j.val default ∈ (sk.sddEdgeNbrs.getD p #[]).toList := by
              simp only [Array.getD, dite_eq_left hjS]; exact List.getElem_mem _
            have ⟨hdu, hdv, _, hfd, hfsv, hfsu⟩ := P.hSDD_lt p hp _ hMemSDD
            rcases hE : (sk.sddEdgeNbrs.getD p #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
            rw [hE] at hdu hdv hfd hfsv hfsu
            have hDir := core.hSDD_dir ⟨p, hp⟩ j; rw [hE, ← hShExecRingLt t ht] at hDir
            have hInPool (a b fO) (hm : (a, b, 3, fO, (0 : Int)) ∈ [(sk.K + du, sk.K + dv, 3, fd, 0),
                (sk.K + dv, p, 3, fsv, 0), (p, sk.K + du, 3, fsu, 0)]) :
                (a, b, 3, fO, (0 : Int)) ∈ pool :=
              List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
                  List.mem_flatMap.mpr ⟨_, hMemSDD, by rw [hE]; exact hm⟩⟩))))
            have hSIdS : siteId (cRing D hT ha0 hK shExec ⟨t, ht⟩) = some p := by
              rw [hShExecRingLt t ht]; simpa [sAt, Nat.mod_eq_of_lt hp] using hSiteId_s p
            have hSIdZ (d : Nat) (hd : d < sk.d) : siteId (zAt d) = some (sk.K + d) := by
              simpa [Nat.mod_eq_of_lt hd] using hSiteId_z d
            have hVRZ (d : Nat) (hd : d < sk.d) : eSpec.vRole (zAt d) = m.dv.getD d default := by
              change vRole (zAt d) = _; rw [hVRole_z d, Nat.mod_eq_of_lt hd]
            have hVRS' : eSpec.vRole (cRing D hT ha0 hK shExec ⟨t, ht⟩) = m.sv p (gOf t) := hVRole_sExec t ht
            have hMk := hMkFaceMatch hDir
              (hEdgeFT_pool _ _ (hSIdZ du hdu) (hSIdZ dv hdv) (hInPool _ _ _ List.mem_cons_self))
              (hEdgeFT_pool _ _ (hSIdZ dv hdv) hSIdS (hInPool _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              (hEdgeFT_pool _ _ hSIdS (hSIdZ du hdu) (hInPool _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              (fun h => by omega) (fun h => by omega) (fun h => by omega)
              (by decide) (by decide) (by decide)
            rw [hVRS', hVRZ du hdu, hVRZ dv hdv] at hMk
            exact hMk
          · -- `nodeInt` face (`g ≥ 3`)
            unfold nodeIntFaceAt at hNi
            by_cases h3 : gOf t ≥ 3
            · simp only [h3, ↓reduceIte, List.mem_map, List.mem_range] at hNi
              obtain ⟨q, hq, rfl⟩ := hNi
              set a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
              have hDir0 := hFanDir t ht (q + 1) (by omega)
              have hDir : dirE (boundaryEdgeFace D (ownerStep D (q + 1) a)) =
                  {(cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (ownerStep D (q + 1) a)),
                   (D.boundary.owner (ownerStep D (q + 1) a), D.boundary.owner (D.boundary.next (ownerStep D (q + 1) a))),
                   (D.boundary.owner (D.boundary.next (ownerStep D (q + 1) a)), cRing D hT ha0 hK shExec ⟨t, ht⟩)} := by
                rw [hDir0]; exact (triple_rot _ _ _).symm
              have hSIdS : siteId (cRing D hT ha0 hK shExec ⟨t, ht⟩) = some (ring t) := by
                rw [hShExecRingLt t ht]
                simpa [sAt, ring, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] using hSiteId_s (ring t)
              have hE1 : eSpec.edgeFT (D.boundary.owner (ownerStep D (q + 2) a), cRing D hT ha0 hK shExec ⟨t, ht⟩) = (4, 4, 0) := by
                rw [hEdgeFT_bs _ _ _ (hSiteId_b _) hSIdS, hSbFT_mid t ht (q + 2) (by omega) (by omega)]; rfl
              have hE2 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (ownerStep D (q + 1) a)) = (4, 4, 0) := by
                rw [hEdgeFT_sb _ _ _ hSIdS (hSiteId_b _), hSbFT_mid t ht (q + 1) (by omega) (by omega)]
              have hMk := hMkFaceMatch (f := boundaryEdgeFace D (ownerStep D (q + 1) a)) (ft0S := 4) (ft0O := 0) (od0 := 0) (by rw [hDir, owner_next_eq_step])
                (by rw [← owner_next_eq_step (D := D) (r := q + 1)]; exact hEdgeFT_bb (ownerStep D (q + 1) a))
                hE1 hE2 (fun _ => ⟨by decide, rfl⟩) (fun h => by omega) (fun h => by omega)
                (by decide) (by decide) (by decide)
              have hVRS' : eSpec.vRole (cRing D hT ha0 hK shExec ⟨t, ht⟩) = m.sv (ring t) (gOf t) := hVRole_sExec t ht
              have hB1 : eSpec.vRole (D.boundary.owner (ownerStep D (q + 1) a)) = o3MidStep m (ring t) (gOf t) (q + 1) := by
                change vRole _ = _; rw [hVRole_b, hBndRole_o3 t ht (q + 1) (by omega) (by omega)]
              have hB2 : eSpec.vRole (D.boundary.owner (ownerStep D (q + 2) a)) = o3MidStep m (ring t) (gOf t) (q + 2) := by
                change vRole _ = _; rw [hVRole_b, hBndRole_o3 t ht (q + 2) (by omega) (by omega)]
              rw [hVRS', hB1, hB2] at hMk
              exact hMk
            · simp [h3] at hNi
        · simp only [List.mem_append] at hTr
          rcases hTr with ((hSso | hFL) | hFR) | hDss
          · -- `sso` face
            simp only [ssoAt, List.mem_singleton, Nat.mod_eq_of_lt ht] at hSso; subst hSso
            have hDir0 := hSsoDirExec t ht
            have hDir : dirE ((cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos shExec false ⟨t, ht⟩).cast szP.symm)) =
                {(cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (cBOf D hT ha0 hK shExec t)),
                 (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩),
                 (cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩, cRing D hT ha0 hK shExec ⟨t, ht⟩)} := by
              rw [hDir0]
              set sA := cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩
              set sB := cRing D hT ha0 hK shExec ⟨t, ht⟩
              set b0 := D.boundary.owner (cBOf D hT ha0 hK shExec t)
              exact triple_rot (sA, sB) (sB, b0) (b0, sA)
            have hSId1 : siteId (cRing D hT ha0 hK shExec ⟨t, ht⟩) = some (ring t) := by
              rw [hShExecRingLt t ht]
              have hMod : ring t % sk.K = ring t := Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)
              have h1 := hSiteId_s (ring t)
              change siteId (cRing D hT ha0 hK sh ⟨ring t % sk.K, Nat.mod_lt _ hKPos⟩) = some (ring t % sk.K) at h1
              exact (congrArg (fun x => siteId (cRing D hT ha0 hK sh x)) (Fin.ext hMod.symm)).trans (h1.trans (congrArg some hMod))
            have hSId2 : siteId (cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩) = some ((ring t + 1) % sk.K) := by
              rw [hShExecRingLt ((t + 1) % sk.K) (Nat.mod_lt _ hKPos)]
              have hMod : ring ((t + 1) % sk.K) % sk.K = ring ((t + 1) % sk.K) := Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)
              have h1 := hSiteId_s (ring ((t + 1) % sk.K))
              change siteId (cRing D hT ha0 hK sh ⟨ring ((t + 1) % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩) = some (ring ((t + 1) % sk.K) % sk.K) at h1
              exact (congrArg (fun x => siteId (cRing D hT ha0 hK sh x)) (Fin.ext hMod.symm)).trans
                (h1.trans (congrArg some (hMod.trans hPNxt.symm)))
            have hE0 : eSpec.edgeFT (D.boundary.owner (cBOf D hT ha0 hK shExec t),
                cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩) = (5, if gOf ((t + 1) % sk.K) ≥ 1 then 4 else 5, 0) := by
              rw [hEdgeFT_bs _ _ _ (hSiteId_b _) hSId2]
              have hPr := hSbFT_prev ((t + 1) % sk.K) (Nat.mod_lt _ hKPos)
              rw [prev_next_eq ht] at hPr; rw [hPr]; simp
            have hE1 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩,
                cRing D hT ha0 hK shExec ⟨t, ht⟩) = (5, m.ssoInnerFt.getD (ring t) 2, 0) := by
              apply hEdgeFT_pool _ _ hSId2 hSId1
              apply List.mem_append_right; rw [mem_shellCycleEs_iff]
              exact ⟨Nat.mod_lt _ hKPos, rfl, rfl, rfl, skelS3_ssoInnerFt_eq hWF hModeOk (Nat.mod_lt _ hKPos)⟩
            have hE2 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨t, ht⟩,
                D.boundary.owner (cBOf D hT ha0 hK shExec t)) = (5, if gOf t ≥ 1 then 4 else 5, 0) := by
              rw [hEdgeFT_sb _ _ _ hSId1 (hSiteId_b _), hSbFT_cur t ht]
            have hMk := hMkFaceMatch hDir hE0 hE1 hE2
              (fun _ => ⟨by decide, rfl⟩) (fun _ => ⟨by decide, rfl⟩) (fun _ => ⟨by decide, rfl⟩)
              (by decide) (by decide) (by decide)
            change faceMatchPred _ _ at hMk ⊢
            simp only [show eSpec.vRole = vRole from rfl, hVRole_sExec t ht,
              hVRole_sExec ((t + 1) % sk.K) (Nat.mod_lt _ hKPos), hVRole_b, hBndRole_cBOf t ht] at hMk
            rw [← hPNxt] at hMk
            exact hMk
          · -- `fL` face
            unfold fLAt at hFL
            set a := cBOf D hT ha0 hK shExec ((t + sk.K - 1) % sk.K)
            have hSIdS : siteId (cRing D hT ha0 hK shExec ⟨t, ht⟩) = some (ring t) := by
              rw [hShExecRingLt t ht]
              simpa [sAt, ring, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] using hSiteId_s (ring t)
            by_cases hg1 : gOf t = 1
            · simp only [hg1, ↓reduceIte, List.mem_singleton] at hFL; subst hFL
              have hNextB : D.boundary.next a = cBOf D hT ha0 hK shExec t := by
                have h := (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
                rw [hGFan ⟨t, ht⟩, hg1, ← owner_next_eq_step (r := 0), ownerStep_zero_eq] at h; exact h
              have hDir0 := hFanDir t ht 0 (by omega); dsimp only at hDir0; rw [ownerStep_zero_eq, hNextB] at hDir0
              have hDir : dirE (boundaryEdgeFace D a) =
                  {(cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner a),
                   (D.boundary.owner a, D.boundary.owner (cBOf D hT ha0 hK shExec t)),
                   (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨t, ht⟩)} := by
                rw [hDir0]; exact (triple_rot _ _ _).symm
              have hE1 : eSpec.edgeFT (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨t, ht⟩) = (4, 5, 0) := by
                rw [hEdgeFT_bs _ _ _ (hSiteId_b _) hSIdS, hSbFT_cur t ht, hg1]; rfl
              have hE2 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner a) = (4, 5, 0) := by
                rw [hEdgeFT_sb _ _ _ hSIdS (hSiteId_b _), hSbFT_prev t ht, hg1]; rfl
              have hMk := hMkFaceMatch hDir (hNextB ▸ hEdgeFT_bb a) hE1 hE2
                (fun _ => ⟨by decide, rfl⟩) (fun h => by omega) (fun h => by omega)
                (by decide) (by decide) (by decide)
              have hB1 : eSpec.vRole (D.boundary.owner a) = oLStep m isZMode (ring ((t + sk.K - 1) % sk.K)) (path t) := by
                change vRole _ = _; rw [hVRole_b, hBndRole_oL t ht hg1]
              have hB2 : eSpec.vRole (D.boundary.owner (cBOf D hT ha0 hK shExec t)) = oRStep m (ring t) (path t) (path ((t + 1) % sk.K)) := by
                change vRole _ = _; rw [hVRole_b, hBndRole_cBOf t ht]
              have hVR0 : eSpec.vRole (cRing D hT ha0 hK shExec ⟨t, ht⟩) = m.sv (ring t) 1 := by
                change vRole _ = _; rw [hVRole_sExec t ht, hg1]
              rw [hVR0, hB1, hB2] at hMk
              simpa [hPPrev] using hMk
            · by_cases hg2 : gOf t ≥ 2
              · simp only [hg1, hg2, ↓reduceIte, List.mem_singleton] at hFL; subst hFL
                have hNextB : D.boundary.next (ownerStep D (gOf t - 1) a) = cBOf D hT ha0 hK shExec t := by
                  rw [owner_next_eq_step, show gOf t - 1 + 1 = gOf t by omega, ← hGFan ⟨t, ht⟩]
                  exact (clean_outer_step D hT ha0 hClean hK shExec ⟨t, ht⟩).1
                have hDir0 := hFanDir t ht (gOf t - 1) (by omega); dsimp only at hDir0; rw [hNextB] at hDir0
                have hDir : dirE (boundaryEdgeFace D (ownerStep D (gOf t - 1) a)) =
                    {(cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (ownerStep D (gOf t - 1) a)),
                     (D.boundary.owner (ownerStep D (gOf t - 1) a), D.boundary.owner (cBOf D hT ha0 hK shExec t)),
                     (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨t, ht⟩)} := by
                  rw [hDir0]; exact (triple_rot _ _ _).symm
                have hE1 : eSpec.edgeFT (D.boundary.owner (cBOf D hT ha0 hK shExec t), cRing D hT ha0 hK shExec ⟨t, ht⟩) = (4, 5, 0) := by
                  rw [hEdgeFT_bs _ _ _ (hSiteId_b _) hSIdS, hSbFT_cur t ht]; simp [show gOf t ≥ 1 by omega]
                have hE2 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨t, ht⟩, D.boundary.owner (ownerStep D (gOf t - 1) a)) = (4, 4, 0) := by
                  rw [hEdgeFT_sb _ _ _ hSIdS (hSiteId_b _), hSbFT_mid t ht (gOf t - 1) (by omega) (by omega)]
                have hMk := hMkFaceMatch hDir (hNextB ▸ hEdgeFT_bb _) hE1 hE2
                  (fun _ => ⟨by decide, rfl⟩) (fun h => by omega) (fun h => by omega)
                  (by decide) (by decide) (by decide)
                have hB1 : eSpec.vRole (D.boundary.owner (ownerStep D (gOf t - 1) a)) = o3MidStep m (ring t) (gOf t) (gOf t - 1) := by
                  change vRole _ = _; rw [hVRole_b, hBndRole_o3 t ht (gOf t - 1) (by omega) (by omega)]
                have hB2 : eSpec.vRole (D.boundary.owner (cBOf D hT ha0 hK shExec t)) = oRStep m (ring t) (path t) (path ((t + 1) % sk.K)) := by
                  change vRole _ = _; rw [hVRole_b, hBndRole_cBOf t ht]
                dsimp only [eSpec] at hMk hB1 hB2
                rw [hVRole_sExec t ht, hB1, hB2] at hMk
                exact hMk
              · simp [hg1, hg2] at hFL
          · -- `fR` face (`gn ≥ 2`)
            unfold fRAt at hFR
            by_cases hgn : gOf ((t + 1) % sk.K) ≥ 2
            · simp only [hgn, ↓reduceIte, List.mem_singleton] at hFR; subst hFR
              have hPrev : ((t + 1) % sk.K + sk.K - 1) % sk.K = t := prev_next_eq ht
              have hNextB : D.boundary.next (cBOf D hT ha0 hK shExec t) =
                  ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)) := by
                rw [hPrev, ← owner_next_eq_step (r := 0), ownerStep_zero_eq]
              have hDir0 := hFanDir ((t + 1) % sk.K) (Nat.mod_lt _ hKPos) 0 (by omega)
              dsimp only at hDir0; rw [ownerStep_zero_eq, hPrev, hNextB] at hDir0
              have hDir : dirE (boundaryEdgeFace D (cBOf D hT ha0 hK shExec t)) =
                  {(cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩, D.boundary.owner (cBOf D hT ha0 hK shExec t)),
                   (D.boundary.owner (cBOf D hT ha0 hK shExec t), D.boundary.owner (ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)))),
                   (D.boundary.owner (ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K))), cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩)} := by
                rw [hDir0]; exact (triple_rot _ _ _).symm
              have hSId2 : siteId (cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩) = some ((ring t + 1) % sk.K) := by
                rw [hShExecRingLt _ (Nat.mod_lt _ hKPos)]
                have hRS : cRing D hT ha0 hK sh ⟨ring ((t + 1) % sk.K), Nat.mod_lt _ hKPos⟩ = sAt ((ring t + 1) % sk.K) := by
                  dsimp only [sAt]; congr 1; apply Fin.ext; dsimp only
                  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos), hPNxt]
                rw [hRS]
                simpa [sAt, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] using hSiteId_s ((ring t + 1) % sk.K)
              have hE1 : eSpec.edgeFT (D.boundary.owner (ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K))),
                  cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩) = (4, 4, 0) := by
                have h1Lt : 1 < gOf ((t + 1) % sk.K) := Nat.lt_of_lt_of_le (by decide) hgn
                rw [hEdgeFT_bs _ _ _ (hSiteId_b _) hSId2, hSbFT_mid _ (Nat.mod_lt _ hKPos) 1 le_rfl h1Lt]; rfl
              have hE2 : eSpec.edgeFT (cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩,
                  D.boundary.owner (cBOf D hT ha0 hK shExec t)) = (4, 5, 0) := by
                rw [hEdgeFT_sb _ _ _ hSId2 (hSiteId_b _)]
                have hPr := hSbFT_prev ((t + 1) % sk.K) (Nat.mod_lt _ hKPos)
                rw [hPrev] at hPr; rw [hPr]; simp [show gOf ((t + 1) % sk.K) ≥ 1 by omega]
              have hMk := hMkFaceMatch hDir (hNextB ▸ hEdgeFT_bb _) hE1 hE2
                (fun _ => ⟨by decide, rfl⟩) (fun h => by omega) (fun h => by omega)
                (by decide) (by decide) (by decide)
              have hB1 : eSpec.vRole (D.boundary.owner (cBOf D hT ha0 hK shExec t)) = oRStep m (ring t) (path t) (path ((t + 1) % sk.K)) := by
                change vRole _ = _; rw [hVRole_b, hBndRole_cBOf t ht]
              have hB2 : eSpec.vRole (D.boundary.owner (ownerStep D 1 (cBOf D hT ha0 hK shExec (((t + 1) % sk.K + sk.K - 1) % sk.K)))) =
                  o3MidStep m (ring ((t + 1) % sk.K)) (gOf ((t + 1) % sk.K)) 1 := by
                change vRole _ = _; rw [hVRole_b, hBndRole_o3 ((t + 1) % sk.K) (Nat.mod_lt _ hKPos) 1 le_rfl (by omega)]
              dsimp only [eSpec] at hMk hB1 hB2
              rw [hVRole_sExec _ (Nat.mod_lt _ hKPos), hB1, hB2] at hMk
              simpa [hPNxt] using hMk
            · simp [hgn] at hFR
          · -- `dss` face (non-ear)
            unfold dssAt at hDss
            by_cases hSkip : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true
            · simp [hSkip] at hDss
            · simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hDss
              generalize hG : m.dssAtFull.getD (ring t) none = o at hDss
              cases o with
              | none => simp at hDss
              | some u =>
                have hu : u < sk.Kp := hDssAt_lt (ring t) (Nat.mod_lt _ hKPos) u hG
                simp only [hu, ↓reduceDIte, List.mem_singleton] at hDss; subst hDss
                have hKpPos : 0 < sk.Kp := by omega
                have hI2fU : sk.i2f.getD u 0 = ring t := by
                  rcases hModeOk with ⟨h0, hm⟩ | ⟨h1', hm⟩
                  · rw [dssAtFull_cSS0_spec h0 hm (Nat.mod_lt _ hKPos)] at hG
                    injection hG with hEq; subst hEq
                    have ⟨_, hKpE, hIE⟩ := P.hCSS0 h0
                    have := congrArg (fun L => L.getD (ring t) 0) hIE
                    have hrL : ring t < sk.K := Nat.mod_lt _ hKPos
                    have hSzR : ring t < sk.i2f.size := P.hI2fSz.symm ▸ hKpE.symm ▸ hrL
                    simp [List.getD, hSzR, List.getElem?_range hrL] at this
                    dsimp only [Array.getD]; rw [dite_eq_left hSzR]; exact this
                  · have ⟨_, hFm, hEx, _⟩ := dssAtFull_ear_spec hWF h1' hm
                    have hne : ring t ≠ m.fm := fun he => by rw [he, hFm] at hG; cases hG
                    obtain ⟨u', _, hi', hE'⟩ := hEx (ring t) (Nat.mod_lt _ hKPos) hne
                    rw [hE'] at hG; have := Option.some.inj hG; subst this; exact hi'
                have hI2fV : sk.i2f.getD ((u + 1) % sk.Kp) 0 = (ring t + 1) % sk.K := by
                  rcases hModeOk with ⟨h0, _⟩ | ⟨h1', hm⟩
                  · have ⟨_, hKpE, hIE⟩ := P.hCSS0 h0
                    have hAt (idx : Nat) (h : idx < sk.K) : sk.i2f.getD idx 0 = idx := by
                      have := congrArg (fun L => L.getD idx 0) hIE
                      simpa [List.getD, Array.getD, P.hI2fSz.symm ▸ hKpE.symm ▸ h, List.getElem?_range h] using this
                    have huK : u < sk.K := hKpE ▸ hu
                    rw [hKpE, hAt ((u + 1) % sk.K) (Nat.mod_lt _ hKPos)]; rw [hAt u huK] at hI2fU; rw [hI2fU]
                  · have ⟨_, _, _, hStep, hRepFu, _, _, _, _, _, _⟩ := dssAtFull_ear_spec hWF h1' hm
                    have hURep : u ≠ m.rep := by
                      intro he; rw [he, ← hRepFu] at hI2fU
                      exact absurd (by simp [hMIsEar, h1', hI2fU.symm]; exact Or.inl rfl :
                        (m.isEar && (ring t == m.fu || ring t == m.fm)) = true) hSkip
                    rw [hStep u hu hURep, hI2fU]
                have hNoEar : ((sk.cSS == 1) && (sk.ears.any fun (r, _) => r == u)) = false := by
                  rcases hModeOk with ⟨h0, _⟩ | ⟨h1', hm⟩
                  · simp [h0]
                  · obtain ⟨rep, fm, hEL, _⟩ := P.hCSS1_ear h1'
                    have ⟨_, _, _, _, hRepFu, _, _, _, _, _, _⟩ := dssAtFull_ear_spec hWF h1' hm
                    have h0 : sk.ears[0]? = some (rep, fm) := by
                      have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
                      simpa [Array.getElem?_toList] using this
                    have hRepEq : m.rep = rep := by
                      dsimp [m]; unfold mkSkelMetaS3
                      have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hm with rfl | rfl <;> rfl
                      simp [hIsE, h0]
                    have hURep : u ≠ rep := fun he => by
                      have : ring t = m.fu := by rw [← hI2fU, he, ← hRepEq, ← hRepFu]
                      have : (m.isEar && (ring t == m.fu || ring t == m.fm)) = true := by
                        simp [hMIsEar, h1', this]
                      exact absurd this hSkip
                    rw [← Array.any_toList, hEL]; simp [h1', beq_false_of_ne (Ne.symm hURep)]
                have hDir := core.hDSS_dir ⟨u, hu⟩
                rw [hI2fU, hI2fV] at hDir
                have hSId1 : siteId (sAt (ring t)) = some (ring t) := by
                  have := hSiteId_s (ring t); rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] at this
                have hSId2 : siteId (sAt ((ring t + 1) % sk.K)) = some ((ring t + 1) % sk.K) := by
                  have := hSiteId_s ((ring t + 1) % sk.K); rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] at this
                have hdj := P.hDSS_lt u hu
                have hSIdZ : siteId (zAt (sk.dssDeep.getD u 0)) = some (sk.K + sk.dssDeep.getD u 0) := by
                  have := hSiteId_z (sk.dssDeep.getD u 0); rwa [Nat.mod_eq_of_lt hdj] at this
                have hVRZ : eSpec.vRole (zAt (sk.dssDeep.getD u 0)) = m.dv.getD (sk.dssDeep.getD u 0) default := by
                  have := hVRole_z (sk.dssDeep.getD u 0); rwa [Nat.mod_eq_of_lt hdj] at this
                have hOd := mkSkelMetaS3_dssOd_eq hWF hModeOk hu
                have hZpEq : (fun i => if (!sk.cSS == 1) = true then if sk.hShell.getD i 0 ≥ 4 then (1 : Int) else 0
                    else if sk.portType.getD i 0 ≥ 1 then 1 else 0) =
                  (fun i => if sk.cSS = 1 then if sk.portType.getD i 0 ≥ 1 then (1 : Int) else 0
                    else if sk.hShell.getD i 0 ≥ 4 then 1 else 0) := by
                  funext i; rcases hModeOk with ⟨h0, _⟩ | ⟨h1', _⟩
                  · simp [h0]
                  · simp [h1']
                have hInPool (a b fO od) (hm : (a, b, 2, fO, od) ∈
                    [(sk.i2f.getD ((u + 1) % sk.Kp) 0, sk.K + sk.dssDeep.getD u 0, 2,
                      if sk.dssRightIsSdd.getD u false then 3 else 2, m.dssOdR.getD u 0),
                     (sk.K + sk.dssDeep.getD u 0, sk.i2f.getD u 0, 2,
                      if sk.dssLeftIsSdd.getD u false then 3 else 2, m.dssOdL.getD u 0),
                     (sk.i2f.getD u 0, sk.i2f.getD ((u + 1) % sk.Kp) 0, 2, 5, 0)]) :
                    (a, b, 2, fO, od) ∈ pool := by
                  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
                  rw [List.mem_flatMap]; refine ⟨u, List.mem_range.mpr hu, ?_⟩
                  simp only [hNoEar, Bool.false_eq_true, ↓reduceIte]
                  rw [hOd.1, hOd.2] at hm
                  rcases hModeOk with ⟨h0, _⟩ | ⟨h1', _⟩
                  · simpa [h0] using hm
                  · simpa [h1'] using hm
                have hMk := hMkFaceMatch
                  (ft0S := 2) (ft0O := if sk.dssRightIsSdd.getD u false then 3 else 2) (od0 := m.dssOdR.getD u 0)
                  (ft1S := 2) (ft1O := if sk.dssLeftIsSdd.getD u false then 3 else 2) (od1 := m.dssOdL.getD u 0)
                  (ft2S := 2) (ft2O := 5) (od2 := 0) hDir
                  (hEdgeFT_pool _ _ hSId2 hSIdZ (by rw [← hI2fV]; exact hInPool _ _ _ _ List.mem_cons_self))
                  (hEdgeFT_pool _ _ hSIdZ hSId1 (by rw [← hI2fU]; exact hInPool _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  (hEdgeFT_pool _ _ hSId1 hSId2 (by rw [← hI2fV, ← hI2fU]; exact hInPool _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  (fun h => by cases hrs : sk.dssRightIsSdd.getD u false <;> simp [hrs] at h)
                  (fun h => by cases hls : sk.dssLeftIsSdd.getD u false <;> simp [hls] at h)
                  (fun h => by cases h)
                  (by decide) (by decide) (by decide)
                have hVR1 : eSpec.vRole (sAt (ring t)) = m.sv (ring t) (gOf t) := by
                  have hRS : sAt (ring t) = cRing D hT ha0 hK shExec ⟨t, ht⟩ := by
                    rw [hShExecRingLt t ht]; dsimp only [sAt]; congr 1
                    apply Fin.ext; exact Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)
                  rw [hRS]; exact hVRole_sExec t ht
                have hVR2 : eSpec.vRole (sAt ((ring t + 1) % sk.K)) = m.sv ((ring t + 1) % sk.K) (gOf ((t + 1) % sk.K)) := by
                  have hRS : sAt ((ring t + 1) % sk.K) = cRing D hT ha0 hK shExec ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩ := by
                    rw [hShExecRingLt _ (Nat.mod_lt _ hKPos)]; dsimp only [sAt]; congr 1
                    apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos), hPNxt]
                  have hT := hVRole_sExec ((t + 1) % sk.K) (Nat.mod_lt _ hKPos)
                  rw [hRS]; exact hT.trans (by rw [hPNxt])
                have hVRZ' : eSpec.vRole (zAt (sk.dssDeep.getD u 0)) = m.dv.getD (sk.dssDeep.getD u 0) default := hVRZ
                dsimp only [sAt, zAt] at hVR1 hVR2 hVRZ'
                rw [hVR1, hVR2, hVRZ'] at hMk
                exact hMk
    · -- `ecPaired` (`cSS = 1`)
      unfold ecPaired at hEC
      by_cases hc : sk.cSS = 1
      · have hM45 : modeId = 4 ∨ modeId = 5 := by
          rcases hModeOk with ⟨h0, _⟩ | ⟨_, hm⟩
          · omega
          · exact hm
        have hES := dssAtFull_ear_spec hWF hc hM45
        obtain ⟨hAt, hFm, _, _, hFuEq, hFmEq, hFvEq, hFvI, hRepLt, hFuLt, hFmLt⟩ := hES
        obtain ⟨rep, fm, hEL, hKp1, hRepLt', _, _, _, _⟩ := P.hCSS1_ear hc
        have hOffEq : off = m.fu := by dsimp only [off]; rw [hc]; rfl
        have hR0 : ring 0 = m.fu := by dsimp [ring]; rw [hOffEq, Nat.mod_eq_of_lt hFuLt]
        have hR1 : ring 1 = m.fm := by dsimp [ring]; rw [hOffEq, hFmEq]
        have hR2 : ring 2 = m.fv := by dsimp [ring]; rw [hOffEq, hFvEq]
        have hVRS (t : Nat) (ht : t < sk.K) : vRole (sAt (ring t)) = m.sv (ring t) (gOf t) := by
          have hRS : sAt (ring t) = cRing D hT ha0 hK shExec ⟨t, ht⟩ := by
            rw [hShExecRingLt t ht]; dsimp only [sAt]; congr 1
            apply Fin.ext; exact Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)
          rw [hRS]; exact hVRole_sExec t ht
        have hFvLt : m.fv < sk.K := hFvEq ▸ Nat.mod_lt _ hKPos
        simp only [hc, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hEC
        rcases hEC with rfl | rfl
        · -- `ec0`: `dssFace m.rep`
          have hDir := core.hDSS_dir ⟨m.rep, hRepLt⟩
          rw [← hFuEq, ← hFvI] at hDir
          have hSIdU : siteId (sAt m.fu) = some m.fu := by have := hSiteId_s m.fu; rwa [Nat.mod_eq_of_lt hFuLt] at this
          have hSIdV : siteId (sAt m.fv) = some m.fv := by have := hSiteId_s m.fv; rwa [Nat.mod_eq_of_lt hFvLt] at this
          have hdj := P.hDSS_lt m.rep hRepLt
          have hSIdZ : siteId (zAt (sk.dssDeep.getD m.rep 0)) = some (sk.K + sk.dssDeep.getD m.rep 0) := by
            have := hSiteId_z (sk.dssDeep.getD m.rep 0); rwa [Nat.mod_eq_of_lt hdj] at this
          have hVRZ : eSpec.vRole (zAt (sk.dssDeep.getD m.rep 0)) = m.dv.getD (sk.dssDeep.getD m.rep 0) default := by
            have := hVRole_z (sk.dssDeep.getD m.rep 0); rwa [Nat.mod_eq_of_lt hdj] at this
          have hOd := mkSkelMetaS3_dssOd_eq hWF hModeOk hRepLt
          have hZpEq : (fun i => if (!sk.cSS == 1) = true then if sk.hShell.getD i 0 ≥ 4 then (1 : Int) else 0
              else if sk.portType.getD i 0 ≥ 1 then 1 else 0) =
            (fun i => if sk.cSS = 1 then if sk.portType.getD i 0 ≥ 1 then (1 : Int) else 0
              else if sk.hShell.getD i 0 ≥ 4 then 1 else 0) := by
            funext i; simp [hc]
          have hEarHere : ((sk.cSS == 1) && (sk.ears.any fun (r, _) => r == m.rep)) = true := by
            rw [← Array.any_toList, hEL]
            have h0 : sk.ears[0]? = some (rep, fm) := by
              have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
              simpa [Array.getElem?_toList] using this
            have hRepEq : m.rep = rep := by
              dsimp [m]; unfold mkSkelMetaS3; have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hM45 with rfl | rfl <;> rfl
              simp [hIsE, h0]
            simp [hc, hRepEq]
          have hInPool (a b fS fO od) (hm : (a, b, fS, fO, od) ∈
              [(m.fv, sk.K + sk.dssDeep.getD m.rep 0, 2, if sk.dssRightIsSdd.getD m.rep false then 3 else 2, m.dssOdR.getD m.rep 0),
               (sk.K + sk.dssDeep.getD m.rep 0, m.fu, 2, if sk.dssLeftIsSdd.getD m.rep false then 3 else 2, m.dssOdL.getD m.rep 0),
               (m.fu, m.fv, 2, 6, 0)]) : (a, b, fS, fO, od) ∈ pool := by
            apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
            rw [List.mem_flatMap]; refine ⟨m.rep, List.mem_range.mpr hRepLt, ?_⟩
            simp only [hEarHere, ↓reduceIte]
            rw [hOd.1, hOd.2] at hm
            simp only [hc, m, show (!((1 : Nat) == 1)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            rw [hFuEq, hFvI] at hm
            exact hm
          have hMk := hMkFaceMatch hDir
            (hEdgeFT_pool _ _ hSIdV hSIdZ (hInPool _ _ _ _ _ List.mem_cons_self))
            (hEdgeFT_pool _ _ hSIdZ hSIdU (hInPool _ _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (hEdgeFT_pool _ _ hSIdU hSIdV (hInPool _ _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (fun h => by split_ifs at h) (fun h => by split_ifs at h) (fun h => by omega)
            (by decide) (by decide) (by decide)
          have hVRU : eSpec.vRole (sAt m.fu) = m.sv m.fu (gOf 0) := by rw [← hR0]; exact hVRS 0 (by omega)
          have hVRV : eSpec.vRole (sAt m.fv) = m.sv m.fv (gOf 2) := by rw [← hR2]; exact hVRS 2 (by omega)
          have hVRZ' : eSpec.vRole (zAt (sk.dssDeep.getD m.rep 0)) = m.dv.getD (sk.dssDeep.getD m.rep 0) default := hVRZ
          dsimp only [sAt, zAt] at hVRU hVRV hVRZ'
          rw [hVRU, hVRV, hVRZ'] at hMk
          rw [dite_eq_left hRepLt]
          exact hMk
        · -- `ec1`: `earFace 0`
          have hSz0 : 0 < sk.ears.size := by rw [← Array.length_toList, hEL]; simp
          have h0 : sk.ears[0]? = some (rep, fm) := by
            have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
            simpa [Array.getElem?_toList] using this
          have hRepEq : m.rep = rep := by
            dsimp [m]; unfold mkSkelMetaS3; have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hM45 with rfl | rfl <;> rfl
            simp [hIsE, h0]
          have hFmEq' : m.fm = fm := by
            dsimp [m]; unfold mkSkelMetaS3; have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hM45 with rfl | rfl <;> rfl
            simp [hIsE, h0]
          have hEar0 : sk.ears[(⟨0, hSz0⟩ : Fin sk.ears.size)] = (rep, fm) := by
            have := h0; rw [Array.getElem?_eq_getElem hSz0] at this; exact Option.some.inj this
          have hDir := core.hEar_dir ⟨0, hSz0⟩
          dsimp only at hDir
          rw [hEar0, ← hRepEq, ← hFmEq', ← hFuEq, ← hFvI] at hDir
          have hSIdU : siteId (sAt m.fu) = some m.fu := by have := hSiteId_s m.fu; rwa [Nat.mod_eq_of_lt hFuLt] at this
          have hSIdM : siteId (sAt m.fm) = some m.fm := by have := hSiteId_s m.fm; rwa [Nat.mod_eq_of_lt hFmLt] at this
          have hSIdV : siteId (sAt m.fv) = some m.fv := by have := hSiteId_s m.fv; rwa [Nat.mod_eq_of_lt hFvLt] at this
          have hInPool (a b fO) (hm : (a, b, 6, fO, (0 : Int)) ∈
              [(m.fm, m.fv, 6, 5, 0), (m.fv, m.fu, 6, 2, 0), (m.fu, m.fm, 6, 5, 0)]) :
              (a, b, 6, fO, (0 : Int)) ∈ pool :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨(rep, fm), by rw [hEL]; simp,
               by dsimp only; rw [← hRepEq, ← hFmEq', ← hFuEq, ← hFvI]; exact hm⟩))
          have hMk := hMkFaceMatch hDir
            (hEdgeFT_pool _ _ hSIdM hSIdV (hInPool _ _ _ List.mem_cons_self))
            (hEdgeFT_pool _ _ hSIdV hSIdU (hInPool _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (hEdgeFT_pool _ _ hSIdU hSIdM (hInPool _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (fun h => by omega) (fun h => by omega) (fun h => by omega)
            (by decide) (by decide) (by decide)
          have hVRU : eSpec.vRole (sAt m.fu) = m.sv m.fu (gOf 0) := by rw [← hR0]; exact hVRS 0 (by omega)
          have hVRM : eSpec.vRole (sAt m.fm) = m.sv m.fm (gOf 1) := by rw [← hR1]; exact hVRS 1 (by omega)
          have hVRV : eSpec.vRole (sAt m.fv) = m.sv m.fv (gOf 2) := by rw [← hR2]; exact hVRS 2 (by omega)
          dsimp only [sAt] at hVRU hVRM hVRV
          rw [hVRU, hVRM, hVRV] at hMk
          exact hMk
      · simp [hc] at hEC
  let faceEquiv : D.Face ≃ Fin (emittedFacesPaired.map Prod.fst).length :=
    equivFinOfInjCard
      (fun j => (emittedFacesPaired[j.val]'(by simpa using j.isLt)).2)
      (fun j1 j2 heq => by
        have h1 : j1.val < (emittedFacesPaired.map Prod.snd).length := by simpa using j1.isLt
        have h2 : j2.val < (emittedFacesPaired.map Prod.snd).length := by simpa using j2.isLt
        have hFin : (⟨j1.val, h1⟩ : Fin (emittedFacesPaired.map Prod.snd).length) = ⟨j2.val, h2⟩ :=
          (List.nodup_iff_injective_getElem.mp hFaces_nodup) (by simpa using heq)
        exact Fin.ext (by simpa using congrArg Fin.val hFin))
      (by simp [hFaceCard])
  have hIntVerts : ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map eSpec.vRole).Perm
      ((List.range sk.d).map (fun dj => m.dv.getD dj default) ++
       (List.range sk.K).map (fun t => m.sv (ring t) (gOf t))) := by
    let hD_list := ((List.finRange sk.d).map fun j => (core.deepBij j).val)
    let hS_list := ((List.finRange sk.K).map fun t => cRing D hT ha0 hK shExec t)
    have hND_D : hD_list.Nodup := (List.nodup_finRange _).map fun a b h => core.deepBij.injective (Subtype.ext h)
    have hND_S : hS_list.Nodup := (List.nodup_finRange _).map fun a b h => cRing_inj D hT ha0 hK shExec h
    have hDisj : ∀ v ∈ hD_list, ∀ w ∈ hS_list, v ≠ w := by
      intro v hv1 w hv2 heq; subst heq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv1
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hv2
      exact not_mem_pair_of_disj (disjoint_shell_deep D) (ht ▸ cRing_shell D hT ha0 hK shExec t) (core.deepBij j).property
    have hPermV : (Finset.univ.filter (· ∈ D.interiorSites)).toList.Perm (hD_list ++ hS_list) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.mpr ⟨hND_D, hND_S, hDisj⟩)).mpr fun v => ?_
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append]
      rw [← shell_union_deep_eq_interior D, Finset.mem_union]
      constructor
      · rintro (hs | hd)
        · right; obtain ⟨t, rfl⟩ := cRing_surj D hT ha0 hK shExec hs
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
        · left; exact List.mem_map.mpr ⟨core.deepBij.symm ⟨v, hd⟩, List.mem_finRange _, by simp⟩
      · rintro (hd | hs)
        · right; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd; exact (core.deepBij j).property
        · left; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs; exact cRing_shell D hT ha0 hK shExec t
    have hMap := hPermV.map eSpec.vRole
    rw [List.map_append] at hMap
    refine hMap.trans ?_
    have hMD : hD_list.map eSpec.vRole = (List.range sk.d).map (fun dj => m.dv.getD dj default) := by
      simp only [hD_list, List.map_map, Function.comp_def]
      apply List.ext_getElem (by simp); intro j h1 h2
      have hj : j < sk.d := by simpa using h1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hz := hVRole_z j; simpa [zAt, Nat.mod_eq_of_lt hj, eSpec] using hz
    have hMS : hS_list.map eSpec.vRole = (List.range sk.K).map (fun t => m.sv (ring t) (gOf t)) := by
      simp only [hS_list, List.map_map, Function.comp_def]
      apply List.ext_getElem (by simp); intro t h1 h2
      have ht : t < sk.K := by simpa using h1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact hVRole_sExec t ht
    rw [hMD, hMS]
  exact
    { eSpec := eSpec
      emittedFaces := emittedFacesPaired.map Prod.fst
      emittedBnds := emittedBndsPaired.map Prod.fst
      hFacesEq := by rw [hFacesFst]
      hBndsEq := by rw [hBndsFst]
      faceIdxOf := fun f => (faceEquiv f).val
      faceIdx_lt := fun f => (faceEquiv f).isLt
      faceIdx_perm := equivFin_perm_range faceEquiv
      face_match := fun f => by
        let j := faceEquiv f
        have hF : (emittedFacesPaired[j.val]'(by simpa using j.isLt)).2 = f :=
          faceEquiv.symm_apply_apply f
        have hE : (emittedFacesPaired.map Prod.fst)[j.val]'(j.isLt) =
            (emittedFacesPaired[j.val]'(by simpa using j.isLt)).1 := List.getElem_map ..
        change faceMatchPred _ f
        rw [hE, ← hF]; exact hFaceMatchAll _ (List.getElem_mem _)
      bndIdxOf := fun k => (bndEquiv k).val
      bndIdx_lt := fun k => (bndEquiv k).isLt
      bndIdx_perm := equivFin_perm_range bndEquiv
      bnd_match := fun k => by
        let j := bndEquiv k
        have hB : (emittedBndsPaired[j.val]'(by simpa using j.isLt)).2 = k :=
          bndEquiv.symm_apply_apply k
        have hE : (emittedBndsPaired.map Prod.fst)[j.val]'(j.isLt) =
            (emittedBndsPaired[j.val]'(by simpa using j.isLt)).1 := List.getElem_map ..
        rw [hE, ← hB]; exact hBndMatchAll _ (List.getElem_mem _)
      hIntVerts := hIntVerts }

/-- **Public Generic Engine-0 (`cSS = 0`) Outer-Ring Builder** for ALL `d ∈ {2, 3, 4, 5}`,
`modeId ∈ {0, 1}`, `isZMode ∈ {false, true}`, `mirror = false` (and via
`skelS3CoverAlign_mirror_of_reflect` for `mirror = true`). -/
noncomputable def skelS3CoverAlign_of_coreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat) (isZMode : Bool)
    (execWord : List Nat) (path : Nat → Nat × Nat)
    (hWF : checkSkelS3WF sk = true) (hCSS0 : sk.cSS = 0)
    (hMode : modeId = 0 ∨ modeId = 1)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = sk.K) (sh : Nat)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (hWLen : execWord.length = sk.K) (hWSum : 0 < execWord.sum)
    (hWLe : ∀ i < sk.K, execWord.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK sh t) = execWord.getD t.val 0)
    (hPathMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax)
    (hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)) :
    SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode execWord path false := by
  have P := skelS3WFProps_of_check hWF
  have hNo4 : isZMode = false → modeId ≠ 4 := by rintro _ h; rcases hMode with rfl | rfl <;> cases h
  have hW' :
      let off := if sk.cSS == 1 then (mkSkelMetaS3 sk modeId).fu else 0
      ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK ((sh + off) % sk.K) t) = execWord.getD t.val 0 := by
    intro off t; dsimp only [off]
    simp only [hCSS0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hR : cRing D hT ha0 hK (sh % sk.K) t = cRing D hT ha0 hK sh t := by
      unfold cRing; simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing, DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, Nat.mod_add_mod]
    rw [hR]; exact hWord t
  have out := buildS3OuterCore D hT ha0 sk modeId gMax isZMode execWord path hWF
    (Or.inl ⟨hCSS0, hMode⟩) hNo4 hClean hK sh core hWLen hWSum hPathMem hPathFst hPathNxt hW'
  have hOff0 : (if sk.cSS == 1 then (mkSkelMetaS3 sk modeId).fu else 0) = 0 := by simp [hCSS0]
  have hRingId : ∀ t < sk.K, (0 + t) % sk.K = t := fun t ht => by simp [Nat.mod_eq_of_lt ht]
  exact
    { hKPos := by have := P.hK3; omega
      hK3 := P.hK3
      hK := hK
      hWLen := hWLen
      hWLe := hWLe
      hPathMem := hPathMem
      hPathFst := hPathFst
      hPathNxt := hPathNxt
      hEarFmPos := fun h => by rw [hCSS0] at h; cases h
      hModeOk := Or.inl ⟨hCSS0, hMode⟩
      hClean := hClean
      eSpec := out.eSpec
      emittedFaces := out.emittedFaces
      emittedBnds := out.emittedBnds
      hFacesEq := by
        have hOut := out.hFacesEq
        simp only [hCSS0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.append_nil] at hOut ⊢
        refine hOut.trans ?_
        have hEq : (List.range sk.K).flatMap (fun t =>
            let p := (0 + t) % sk.K
            sddFaceEmits sk (mkSkelMetaS3 sk modeId) p (execWord.getD t 0) ++
            (nodeIntEmits (mkSkelMetaS3 sk modeId) p (execWord.getD t 0)).1 ++
            (transEmits sk (mkSkelMetaS3 sk modeId) isZMode p (path t) (path ((t + 1) % sk.K))).1) =
          (List.range sk.K).flatMap (fun t =>
            sddFaceEmits sk (mkSkelMetaS3 sk modeId) t (execWord.getD t 0) ++
            (nodeIntEmits (mkSkelMetaS3 sk modeId) t (execWord.getD t 0)).1 ++
            (transEmits sk (mkSkelMetaS3 sk modeId) isZMode t (path t) (path ((t + 1) % sk.K))).1) :=
          List.flatMap_congr fun t ht => by
            dsimp only; rw [hRingId t (List.mem_range.mp ht)]
        have hEq' : dddFaceEmits sk (mkSkelMetaS3 sk modeId) ++
            (List.range sk.K).flatMap (fun t =>
              sddFaceEmits sk (mkSkelMetaS3 sk modeId) ((0 + t) % sk.K) (execWord.getD t 0) ++
              (nodeIntEmits (mkSkelMetaS3 sk modeId) ((0 + t) % sk.K) (execWord.getD t 0)).1 ++
              (transEmits sk (mkSkelMetaS3 sk modeId) isZMode ((0 + t) % sk.K) (path t) (path ((t + 1) % sk.K))).1) =
            dddFaceEmits sk (mkSkelMetaS3 sk modeId) ++
            (List.range sk.K).flatMap (fun t =>
              sddFaceEmits sk (mkSkelMetaS3 sk modeId) t (execWord.getD t 0) ++
              (nodeIntEmits (mkSkelMetaS3 sk modeId) t (execWord.getD t 0)).1 ++
              (transEmits sk (mkSkelMetaS3 sk modeId) isZMode t (path t) (path ((t + 1) % sk.K))).1) :=
          congrArg (dddFaceEmits sk (mkSkelMetaS3 sk modeId) ++ ·) hEq
        rw [hEq']
      hBndsEq := by
        have hOut := out.hBndsEq
        simp only [hCSS0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        refine hOut.trans ?_
        have hEq : (List.range sk.K).flatMap (fun t =>
            let p := (0 + t) % sk.K
            (nodeIntEmits (mkSkelMetaS3 sk modeId) p (execWord.getD t 0)).2 ++
            (transEmits sk (mkSkelMetaS3 sk modeId) isZMode p (path t) (path ((t + 1) % sk.K))).2) =
          (List.range sk.K).flatMap (fun t =>
            (nodeIntEmits (mkSkelMetaS3 sk modeId) t (execWord.getD t 0)).2 ++
            (transEmits sk (mkSkelMetaS3 sk modeId) isZMode t (path t) (path ((t + 1) % sk.K))).2) :=
          List.flatMap_congr fun t ht => by
            dsimp only; rw [hRingId t (List.mem_range.mp ht)]
        rw [hEq]
      faceIdxOf := out.faceIdxOf
      faceIdx_lt := out.faceIdx_lt
      faceIdx_perm := out.faceIdx_perm
      face_match := fun f => by simpa using out.face_match f
      bndIdxOf := out.bndIdxOf
      bndIdx_lt := out.bndIdx_lt
      bndIdx_perm := out.bndIdx_perm
      bnd_match := fun k => by simpa using out.bnd_match k
      hIntVerts := by
        have hOut := out.hIntVerts
        simp only [hCSS0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        refine hOut.trans ?_
        have hEq : (List.range sk.K).map (fun t => (mkSkelMetaS3 sk modeId).sv ((0 + t) % sk.K) (execWord.getD t 0)) =
            (List.range sk.K).map (fun t => (mkSkelMetaS3 sk modeId).sv t (execWord.getD t 0)) :=
          List.map_congr_left fun t ht => by rw [hRingId t (List.mem_range.mp ht)]
        rw [hEq] }

/-- **Public Generic Engine-3 (`cSS = 1`) Outer-Ring Builder** for ALL `d ∈ {2, 3, 4, 5}`,
`modeId ∈ {4, 5}`, `isZMode = true`, `mirror = false` (and via
`skelS3CoverAlignE3_mirror_of_reflect` for `mirror = true`).
Automatically proves `hEarFmPos: 1 ≤ execWord.getD 1 0` from `hHShellFm: interiorNeighborCount D (cRing ... m.fm) = 2`. -/
noncomputable def skelS3CoverAlignE3_of_coreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat)
    (execWord : List Nat) (path : Nat → Nat × Nat)
    (hWF : checkSkelS3WF sk = true) (hCSS1 : sk.cSS = 1)
    (hMode : modeId = 4 ∨ modeId = 5)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = sk.K) (sh : Nat)
    (core : SkelS3CoreAlign D hT ha0 sk hK sh hWF)
    (hWLen : execWord.length = sk.K) (hWSum : 0 < execWord.sum)
    (hWLe : ∀ i < sk.K, execWord.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K,
      fanDegree D (cRing D hT ha0 hK ((sh + (mkSkelMetaS3 sk modeId).fu) % sk.K) t) = execWord.getD t.val 0)
    (hHShellFm : interiorNeighborCount D (cRing D hT ha0 hK sh
      ⟨(mkSkelMetaS3 sk modeId).fm, (dssAtFull_ear_spec hWF hCSS1 hMode).2.2.2.2.2.2.2.2.2.2⟩) = 2)
    (hPathMem : ∀ t, path t ∈ statesForModeS3 true modeId gMax)
    (hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId gMax (path t)) :
    SkelS3CoverAlignE3 D hT ha0 sk modeId gMax true execWord path false := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  have hEarSpec := dssAtFull_ear_spec hWF hCSS1 hMode
  have hEarFmPos : 1 ≤ execWord.getD 1 0 := by
    have h1Lt : 1 < sk.K := by have := P.hK3; omega
    have hR := cRing_shift_eq D hT ha0 hK sh (mkSkelMetaS3 sk modeId).fu 1
    simp only [Nat.mod_eq_of_lt h1Lt] at hR
    have hFm : ((mkSkelMetaS3 sk modeId).fu + 1) % sk.K = (mkSkelMetaS3 sk modeId).fm := hEarSpec.2.2.2.2.2.1.symm
    have hFmEq : cRing D hT ha0 hK ((sh + (mkSkelMetaS3 sk modeId).fu) % sk.K) ⟨1, h1Lt⟩ =
        cRing D hT ha0 hK sh ⟨(mkSkelMetaS3 sk modeId).fm, hEarSpec.2.2.2.2.2.2.2.2.2.2⟩ := by
      rw [hR]; congr 1; exact Fin.ext hFm
    rw [← hWord ⟨1, h1Lt⟩, hFmEq]
    exact earFm_fanDeg_pos_of_hShell2 D hT ha0 hClean hK sh _ hHShellFm
  have hW' :
      let off := if sk.cSS == 1 then (mkSkelMetaS3 sk modeId).fu else 0
      ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK ((sh + off) % sk.K) t) = execWord.getD t.val 0 := by
    intro off t; dsimp only [off]; simp only [hCSS1, beq_self_eq_true, ↓reduceIte]; exact hWord t
  have out := buildS3OuterCore D hT ha0 sk modeId gMax true execWord path hWF
    (Or.inr ⟨hCSS1, hMode⟩) (by intro h; cases h) hClean hK sh core hWLen hWSum hPathMem hPathFst hPathNxt hW'
  exact
    { hKPos := hKPos
      hK3 := P.hK3
      hK := hK
      hWLen := hWLen
      hWLe := hWLe
      hPathMem := hPathMem
      hPathFst := hPathFst
      hPathNxt := hPathNxt
      hEarFmPos := hEarFmPos
      hCSS1 := hCSS1
      hModeOk := hMode
      hClean := hClean
      eSpec := out.eSpec
      emittedFaces := out.emittedFaces
      emittedBnds := out.emittedBnds
      hFacesEq := by simpa [hCSS1] using out.hFacesEq
      hBndsEq := by simpa [hCSS1] using out.hBndsEq
      faceIdxOf := out.faceIdxOf
      faceIdx_lt := out.faceIdx_lt
      faceIdx_perm := out.faceIdx_perm
      face_match := fun f => by simpa using out.face_match f
      bndIdxOf := out.bndIdxOf
      bndIdx_lt := out.bndIdx_lt
      bndIdx_perm := out.bndIdx_perm
      bnd_match := fun k => by simpa using out.bnd_match k
      hIntVerts := by simpa [hCSS1] using out.hIntVerts }

/-! ## Section 3: Unconditional `d ∈ {2, 3}` Core-Align & Cover-Align Closure (`DPPart00..07`) -/

/-- Decidable core-shape checker for `d = 2, cSS = 0` skeletons (`P01 (2,23)`, `B=16, K=12, z`). -/
def checkD2Core (sk : SkelS3) : Bool :=
  let K := sk.K
  let hS := sk.hShell.toList
  let ps := (List.range K).filter (fun i => hS.getD i 0 == 4)
  match ps with
  | [p0, p1] =>
    (sk.d == 2) && (sk.cSS == 0) && (sk.Kp == K) && (sk.ears.size == 0) &&
    (sk.dddEdgeNbrs.size == 0) &&
    (hS.all fun h => h == 3 || h == 4) &&
    (sk.i2f.toList == List.range K) &&
    (sk.sddEdgeNbrs.toList.map (·.size) == (List.range K).map fun i => if i == p0 || i == p1 then 1 else 0) &&
    ((sk.sddEdgeNbrs.getD p0 #[]).toList == [(0, 1, 3, 2, 2)] &&
     (sk.sddEdgeNbrs.getD p1 #[]).toList == [(1, 0, 3, 2, 2)]) &&
    (sk.dssDeep.toList == (List.range K).map fun i => if p0 ≤ i && i < p1 then 0 else 1)
  | _ => false

/-- Decidable universal `P_3` core-shape checker for ALL `d = 3, cSS = 0, ddd = 0` skeletons
(`55`, `544`, and arbitrary `4444` port placements — all `141/141` bundle-sid pairs in `DPPart00..07`). -/
def checkD3F0General (sk : SkelS3) : Bool :=
  let K := sk.K
  let hS := sk.hShell.toList
  let sddFlat := (List.range K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (i, du, dv)
  (sk.d == 3) && (sk.cSS == 0) && (sk.Kp == K) && (sk.ears.size == 0) &&
  (sk.dddEdgeNbrs.size == 0) &&
  (sk.i2f.toList == List.range K) &&
  (hS.all fun h => h == 3 || h == 4 || h == 5) &&
  ((List.range K).all fun i => (sk.sddEdgeNbrs.getD i #[]).size == hS.getD i 0 - 3) &&
  (sddFlat.length == 4) &&
  ((List.range K).all fun i =>
    let row := (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (du, dv)
    let dPrev := sk.dssDeep.getD ((i + K - 1) % K) 0
    let dCur := sk.dssDeep.getD i 0
    match hS.getD i 0 with
    | 3 => (dPrev == dCur) && row.isEmpty
    | 4 => (dPrev != dCur) && (row == [(dCur, dPrev)])
    | 5 => (dPrev != dCur) && (dPrev != 1) && (dCur != 1) && (row == [(1, dPrev), (dCur, 1)])
    | _ => false) &&
  (let es := sddFlat.map fun (_, u, v) => (u, v)
   es.contains (0, 1) && es.contains (1, 0) && es.contains (1, 2) && es.contains (2, 1))

/-- Decidable `K_3` core-shape checker for ALL `d = 3, cSS = 0, ddd = 1` skeletons, reusing
`PartitionTree.FaceIso.checkD3F1CentralForm`. -/
def checkD3F1General (sk : SkelS3) : Bool :=
  let ddd := sk.dddEdgeNbrs.map fun (a, b, c, _, _, _) => (sk.K + a, sk.K + b, sk.K + c)
  let sdd := (List.range sk.K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (i, sk.K + du, sk.K + dv)
  let dss := (List.range sk.Kp).map fun u =>
    (sk.i2f.getD u 0, sk.i2f.getD ((u + 1) % sk.Kp) 0, sk.K + sk.dssDeep.getD u 0)
  (sk.d == 3) && (sk.cSS == 0) && (sk.Kp == sk.K) && (sk.ears.size == 0) &&
  (sk.dddEdgeNbrs.size == 1) && (sk.i2f.toList == List.range sk.K) &&
  ((List.range sk.K).all fun i => (sk.sddEdgeNbrs.getD i #[]).size ≤ 1) &&
  DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm sk.K sk.hShell.toList (ddd ++ sdd.toArray ++ dss.toArray)

/-- Decidable `K_3 + ear` core-shape checker for ALL `d = 3, cSS = 1` skeletons
(`P01 (6,62)` + `P07 (9,61)`, all `28/28` skeletons). -/
def checkD3CSS1Core (sk : SkelS3) : Bool :=
  match sk.ears.toList with
  | [(rep, fm)] =>
    let K := sk.K; let Kp := sk.Kp
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % Kp) 0
    let f2i := fun f => if f < fm then f else f - 1
    let hAdj := (List.range Kp).map fun u =>
      let f := sk.i2f.getD u 0
      let h := sk.hShell.getD f 0
      if f == fu || f == fv then h - 1 else h
    let dddC := sk.dddEdgeNbrs.map fun (a, b, c, _, _, _) => (Kp + a, Kp + b, Kp + c)
    let sddC := (List.range Kp).flatMap fun u =>
      let f := sk.i2f.getD u 0
      (sk.sddEdgeNbrs.getD f #[]).toList.map fun (du, dv, _, _, _) => (u, Kp + du, Kp + dv)
    let dssC := (List.range Kp).map fun u =>
      (u, (u + 1) % Kp, Kp + sk.dssDeep.getD u 0)
    (sk.d == 3) && (sk.cSS == 1) && (Kp + 1 == K) && (sk.dddEdgeNbrs.size == 1) &&
    (sk.hShell.getD fm 0 == 2) && (fm == (fu + 1) % K) && (fv == (fu + 2) % K) &&
    (sk.i2f.toList == (List.range K).filter (· != fm)) &&
    (hAdj.all fun h => h == 3 || h == 4) &&
    ((List.range K).all fun i => (sk.sddEdgeNbrs.getD i #[]).size ≤ 1) &&
    DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm Kp hAdj (dddC ++ sddC.toArray ++ dssC.toArray) &&
    ((List.range Kp).all fun u => f2i (sk.i2f.getD u 0) == u)
  | _ => false

/-- Unified `d ∈ {2, 3}` skeleton core-form predicate. -/
def checkD23CoreShape (sk : SkelS3) : Bool :=
  if sk.d == 2 then checkD2Core sk
  else if sk.d == 3 then
    if sk.cSS == 1 then checkD3CSS1Core sk
    else if sk.dddEdgeNbrs.size == 0 then checkD3F0General sk
    else checkD3F1General sk
  else false

def checkDPShardD23Core (sb : K2Map (Array Int) SkelS3)
    (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (_, pi) =>
    match PartitionTree.ptreePayloads[pi]?.bind (·.decode) with
    | none => false
    | some pt =>
      match decodePartitionTreeBundle pt with
      | none => false
      | some ptb =>
        let dom := ptb.dom
        if dom.d > 3 then true
        else
          match NativeKernel.VoronoiK3.validatePartitionTree dom ptb.nLeaves ptb.tree with
          | none => false
          | some obs =>
            obs.all fun ob =>
              match ob.kind with
              | .active _ =>
                ob.sids.all fun sid =>
                  match sb.find? #[Int.ofNat dom.K, Int.ofNat dom.d, Int.ofNat dom.cSS, Int.ofNat sid] with
                  | none => false
                  | some sk => checkD23CoreShape sk
              | _ => true

/-- Exhaustive check that all `29/29` `d ≤ 3` bundles (`224` bundle-sid pairs) across
`DPPart00..07` satisfy `checkD23CoreShape`. -/
def checkDPPartAllD23CoreOk : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    checkDPShardD23Core sb DPCheckHelper.dpPart00Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart01Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart02Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart03Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart04Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart05Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart06Pairs &&
    checkDPShardD23Core sb DPCheckHelper.dpPart07Pairs

theorem dpPart_all_d23_core_ok : checkDPPartAllD23CoreOk = true := by
  native_decide

/-- Helper: extract exact `d23` core shape theorem for any `(pi, sid)` in any `DPPart` shard. -/
theorem dpPart_d23_core_sound
    {sb : K2Map (Array Int) SkelS3} {pairs : List (Nat × Nat)}
    (hShard : checkDPShardD23Core sb pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    {pt : Array Int} (hPt : PartitionTree.ptreePayloads[pi]?.bind (·.decode) = some pt)
    {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    (hPtb : decodePartitionTreeBundle pt = some ptb)
    (hDLe3 : ptb.dom.d ≤ 3)
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs)
    {ob : NativeKernel.VoronoiK3.LeafObligation} (hOb : ob ∈ obs)
    {lid : Nat} (hKind : ob.kind = .active lid)
    {sid : Nat} (hSid : sid ∈ ob.sids)
    {sk : SkelS3}
    (hFind : sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
      Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk) :
    checkD23CoreShape sk = true := by
  have hB := List.all_eq_true.mp hShard (li, pi) hMem
  simp only [hPt, hPtb, show ¬(ptb.dom.d > 3) by omega, ↓reduceIte, hVal] at hB
  have hO := List.all_eq_true.mp hB ob hOb
  simp only [hKind] at hO
  have hS := List.all_eq_true.mp hO sid hSid
  simpa only [hFind] using hS

/-! ### Section 3B: Shared Deep-Ring Star Helpers + `d = 2` and `d = 3, f = 1` Core Alignment -/

lemma dir_of_two_verts_o (D : C30) (f : D.Face) {a b c : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f)) (hc : c ∈ f.val)
    (hca : c ≠ a) (hcb : c ≠ b) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  rcases hmem c hc with rfl | rfl | rfl <;>
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals try exact absurd ha.symm hca
  all_goals try exact absurd hb.symm hcb
  · dsimp only [directedEdges, t]; rw [← ha, ← hb]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · dsimp only [directedEdges, t]; rw [← ha, ← hb]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · dsimp only [directedEdges, t]; rw [← ha, ← hb]

lemma dir_of_val_pair_o (D : C30) (f : D.Face) {a b c : Fin D.m}
    (hval : f.val = {a, b, c}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} ∨
    directedEdges (positiveTriangle f) = {(a, c), (c, b), (b, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  have hta := hmem a (by rw [hval]; simp)
  have htb := hmem b (by rw [hval]; simp)
  have htc := hmem c (by rw [hval]; simp)
  rcases hta with ha | ha | ha <;> rcases htb with hb | hb | hb <;> rcases htc with hc | hc | hc
  all_goals try exact absurd (ha.trans hb.symm) hab
  all_goals try exact absurd (hb.trans hc.symm) hbc
  all_goals try exact absurd (hc.trans ha.symm) hca
  · left; dsimp only [directedEdges, t]; rw [ha, hb, hc]
  · right; dsimp only [directedEdges, t]; rw [ha, hb, hc]
  · right; dsimp only [directedEdges, t]; rw [ha, hb, hc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · left; dsimp only [directedEdges, t]; rw [ha, hb, hc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · left; dsimp only [directedEdges, t]; rw [ha, hb, hc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · right; dsimp only [directedEdges, t]; rw [ha, hb, hc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma face_val_of_dir_o {D : C30} {f : D.Face} {a b c : Fin D.m}
    (hd : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    f.val = {a, b, c} := by
  obtain ⟨_, _, ha, hb, hab, _, _, _⟩ :=
    directed_edge_owners D.normalizedCover f (a := a) (b := b) (by rw [hd]; simp)
  obtain ⟨_, _, _, hc, hbc, _, _, _⟩ :=
    directed_edge_owners D.normalizedCover f (a := b) (b := c) (by rw [hd]; simp)
  obtain ⟨_, _, _, _, hca, _, _, _⟩ :=
    directed_edge_owners D.normalizedCover f (a := c) (b := a) (by rw [hd]; simp)
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [f.card, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]

lemma vL_eq_vR_of_len0_o {D : C30} {s : Fin D.m} (sq : DeepRingStarData D s)
    (h0 : sq.ddsF.length = 0) : sq.vL = sq.vR := by
  have h1 : sq.ddsV.length = 1 := by rw [sq.hLen, h0]
  match hV : sq.ddsV with
  | [u] =>
    have hL := sq.ddsV_head; rw [hV] at hL
    have hR := sq.ddsV_last; rw [hV] at hR
    exact (Option.some.inj hL).symm.trans (Option.some.inj hR)
  | [] | _ :: _ :: _ => simp [hV] at h1

lemma ddsFaces_dir_chain_o (D : C30) {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) :
    ∀ r (hr : r < sq.ddsF.length),
      let u := sq.ddsV[r]'(by rw [sq.hLen]; omega)
      let v := sq.ddsV[r + 1]'(by rw [sq.hLen]; omega)
      u ≠ v ∧ directedEdges (positiveTriangle (sq.ddsF[r]'hr)) = {(s, v), (v, u), (u, s)} := by
  intro r; induction r with
  | zero =>
    intro hr
    set u := sq.ddsV[0]'(by rw [sq.hLen]; omega)
    set v := sq.ddsV[1]'(by rw [sq.hLen]; omega)
    have huEq : u = sq.vL := by
      have hH := sq.ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
      exact Option.some.inj hH
    have hsu : s ≠ u := fun e => not_mem_pair_of_disj (disjoint_shell_deep D) (e ▸ hs) (sq.ddsV_mem u (List.getElem_mem _))
    have hsv : s ≠ v := fun e => not_mem_pair_of_disj (disjoint_shell_deep D) (e ▸ hs) (sq.ddsV_mem v (List.getElem_mem _))
    have hfVal := sq.ddsF_verts 0 hr
    have huv : u ≠ v := fun e => by
      have hle : (sq.ddsF[0]'hr).val.card ≤ 2 := by
        rw [hfVal, show sq.ddsV[0 + 1]'(by rw [sq.hLen]; omega) = u from e.symm]
        exact (by congr 1; ext x; simp : ({s, u, u} : Finset _).card = ({s, u} : Finset _).card).trans_le Finset.card_le_two
      have := (sq.ddsF[0]'hr).card; omega
    have hInP : sq.vL ≠ sq.sPrev := fun e => by
      have hle : sq.fIn.val.card ≤ 2 := by
        rw [sq.fIn_val, e]
        exact (by congr 1; ext x; simp : ({sq.sPrev, sq.sPrev, s} : Finset _).card = ({sq.sPrev, s} : Finset _).card).trans_le Finset.card_le_two
      have := sq.fIn.card; omega
    have hdIn := dir_of_two_verts_o D sq.fIn sq.fIn_dir (by rw [sq.fIn_val]; simp) hInP
      (fun e => not_mem_pair_of_disj (disjoint_shell_deep D) (e.symm ▸ hs) sq.vL_mem)
    refine ⟨huv, ?_⟩
    rcases dir_of_val_pair_o D (sq.ddsF[0]'hr) hfVal hsu huv hsv.symm with h | h
    · exfalso
      have hEqF := directed_edge_unique D.normalizedCover (sq.ddsF[0]'hr) sq.fIn (s, u)
        (by rw [h]; simp [u]) (by rw [huEq, hdIn]; simp)
      have hC2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem hr))).2).2
      have hC1 := (Finset.mem_filter.mp sq.fIn_dss).2
      rw [hEqF] at hC2; omega
    · exact h
  | succ m ih =>
    intro hr
    have hm : m < sq.ddsF.length := by omega
    obtain ⟨_, hdPrev⟩ := ih hm
    set u := sq.ddsV[m + 1]'(by rw [sq.hLen]; omega)
    set v := sq.ddsV[m + 2]'(by rw [sq.hLen]; omega)
    have hsu : s ≠ u := fun e => not_mem_pair_of_disj (disjoint_shell_deep D) (e ▸ hs) (sq.ddsV_mem u (List.getElem_mem _))
    have hsv : s ≠ v := fun e => not_mem_pair_of_disj (disjoint_shell_deep D) (e ▸ hs) (sq.ddsV_mem v (List.getElem_mem _))
    have hfVal := sq.ddsF_verts (m + 1) hr
    have huv : u ≠ v := fun e => by
      have hle : (sq.ddsF[m + 1]'hr).val.card ≤ 2 := by
        rw [hfVal, show sq.ddsV[m + 1 + 1]'(by rw [sq.hLen]; omega) = u from e.symm]
        exact (by congr 1; ext x; simp : ({s, u, u} : Finset _).card = ({s, u} : Finset _).card).trans_le Finset.card_le_two
      have := (sq.ddsF[m + 1]'hr).card; omega
    refine ⟨huv, ?_⟩
    rcases dir_of_val_pair_o D (sq.ddsF[m + 1]'hr) hfVal hsu huv hsv.symm with h | h
    · exfalso
      have hEqF := directed_edge_unique D.normalizedCover (sq.ddsF[m + 1]'hr) (sq.ddsF[m]'hm) (s, u)
        (by rw [h]; simp [u]) (by rw [hdPrev]; simp)
      have hIdxEq := (List.nodup_iff_injective_getElem.mp sq.ddsF_nodup)
        (a₁ := ⟨m + 1, hr⟩) (a₂ := ⟨m, hm⟩) hEqF
      have : m + 1 = m := congrArg Fin.val hIdxEq; omega
    · exact h

lemma ddsFace_of_len1_o {D : C30} {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) (h1 : sq.ddsF.length = 1) :
    ∃ f ∈ ddsFaces D, sq.vL ≠ sq.vR ∧
      dirE f = {(s, sq.vR), (sq.vR, sq.vL), (sq.vL, s)} := by
  obtain ⟨hne, hd⟩ := ddsFaces_dir_chain_o D hs sq 0 (by omega)
  have h0 : sq.ddsV[0]'(by rw [sq.hLen]; omega) = sq.vL := by
    have hH := sq.ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
    exact Option.some.inj hH
  have hL : sq.ddsV[1]'(by rw [sq.hLen]; omega) = sq.vR := by
    have hG := sq.ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hG
    exact Option.some.inj (by simpa [sq.hLen, h1] using hG)
  have hMem : sq.ddsF[0]'(by omega) ∈ ddsFaces D :=
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem _))).2
  exact ⟨sq.ddsF[0]'(by omega), hMem, by simpa [h0, hL] using hne, by simpa [dirE, h0, hL] using hd⟩

lemma ddsFaces_of_len2_o {D : C30} {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) (h2 : sq.ddsF.length = 2) :
    ∃ (uMid : Fin D.m) (f0 f1 : D.Face),
      uMid ∈ DeepSites D ∧ f0 ∈ ddsFaces D ∧ f1 ∈ ddsFaces D ∧
      sq.vL ≠ uMid ∧ uMid ≠ sq.vR ∧
      dirE f0 = {(s, uMid), (uMid, sq.vL), (sq.vL, s)} ∧
      dirE f1 = {(s, sq.vR), (sq.vR, uMid), (uMid, s)} := by
  obtain ⟨hne0, hd0⟩ := ddsFaces_dir_chain_o D hs sq 0 (by omega)
  obtain ⟨hne1, hd1⟩ := ddsFaces_dir_chain_o D hs sq 1 (by omega)
  have h0 : sq.ddsV[0]'(by rw [sq.hLen]; omega) = sq.vL := by
    have hH := sq.ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hH
    exact Option.some.inj hH
  have hL : sq.ddsV[2]'(by rw [sq.hLen]; omega) = sq.vR := by
    have hG := sq.ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [sq.hLen]; omega)] at hG
    exact Option.some.inj (by simpa [sq.hLen, h2] using hG)
  set uMid := sq.ddsV[1]'(by rw [sq.hLen]; omega)
  have hf0M : sq.ddsF[0]'(by omega) ∈ ddsFaces D :=
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem _))).2
  have hf1M : sq.ddsF[1]'(by omega) ∈ ddsFaces D :=
    (Finset.mem_inter.mp ((sq.ddsF_iff _).mp (List.getElem_mem _))).2
  exact ⟨uMid, sq.ddsF[0]'(by omega), sq.ddsF[1]'(by omega), sq.ddsV_mem uMid (List.getElem_mem _),
    hf0M, hf1M, by simpa [h0] using hne0, by simpa [hL] using hne1,
    by simpa [dirE, h0] using hd0, by simpa [dirE, hL] using hd1⟩

lemma ring_run_const_o {D : C30} {C : SimpleCycle (deepRingEdges D)}
    {L : Nat} (hCLen : C.length = L) (_hLPos : 0 < L)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hVRL : ∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL)
    (s0 a len : Nat)
    (hMid : ∀ j, 0 < j → j < len →
      (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length = 0) :
    ∀ j ≤ len,
      (if j < len then
        (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR =
        (st ⟨(s0 + a % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR else True) ∧
      (if 0 < j then
        (st ⟨(s0 + (a + j) % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vL =
        (st ⟨(s0 + a % L) % C.length, Nat.mod_lt _ C.length_pos⟩).vR else True) := by
  intro j hjle; induction j with
  | zero => simp
  | succ m ih =>
    have ihm := ih (by omega)
    let iM : Fin C.length := ⟨(s0 + (a + m) % L) % C.length, Nat.mod_lt _ C.length_pos⟩
    have hRot : finRotate C.length iM =
        ⟨(s0 + (a + (m + 1)) % L) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
      apply Fin.ext; rw [finRotate_val]; dsimp only [iM]
      rw [hCLen]; simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      exact congrArg (· % L) (by omega)
    have hStep := hVRL iM; rw [hRot] at hStep
    have hLm := hStep.symm.trans (by simpa [show m < len by omega] using ihm.1)
    refine ⟨?_, by simpa using hLm⟩
    by_cases hml : m + 1 < len
    · simp only [hml, ↓reduceIte]
      exact (vL_eq_vR_of_len0_o _ (hMid (m + 1) (by omega) hml)).symm.trans hLm
    · simp [hml]

lemma hShell_getD_eq_degAt (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {C : SimpleCycle (deepRingEdges D)} (hCLen : C.length = K)
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)) (s0 : Nat)
    (hShRing : ∀ t : Fin K,
      shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) (t.cast hK.symm) =
      C.vertex ⟨(s0 + t.val) % C.length, Nat.mod_lt _ C.length_pos⟩)
    (hIntDeg : ∀ i : Fin C.length, interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length)
    (i : Nat) (hi : i < K) :
    3 + (st ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length =
    (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 := by
  have hKPos : 0 < K := by omega
  have hP := hShRing ⟨(sh + i) % K, Nat.mod_lt _ hKPos⟩
  have hCR : cRing D hT ha0 hK sh ⟨i, hi⟩ = C.vertex ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
    unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hP.trans (congrArg C.vertex (Fin.ext (by dsimp only; rw [hCLen, Nat.add_mod_mod]; congr 1; omega)))
  rw [← hIntDeg, ← hCR]
  have hSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
    unfold canonicalDihedralHShell DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell; simp
  rw [show (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 =
        (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 by
          simp [List.getD, Array.getD, hSz, hi]]
  rw [← DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.extractedHShell_rotatePatch_eq D hT ha0 hK sh]
  rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D _ (by omega : i < shellCount D) 0]
  congr 1
  have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨i, hi⟩
  unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
  exact hS.symm

lemma fOut_dir_eq_o {D : C30} {s : Fin D.m} (hs : s ∈ ShellSites D)
    (sq : DeepRingStarData D s) :
    dirE sq.fOut = {(s, sq.sNext), (sq.sNext, sq.vR), (sq.vR, s)} := by
  have hns : sq.vR ≠ s := fun e => not_mem_pair_of_disj (disjoint_shell_deep D) hs (e ▸ sq.vR_mem)
  have hnn : sq.vR ≠ sq.sNext := fun he => by
    have hc : sq.fOut.val.card ≤ 2 := by
      rw [sq.fOut_val, he]
      exact (by congr 1; ext x; simp [or_comm] : ({sq.sNext, s, sq.sNext} : Finset _).card = ({sq.sNext, s} : Finset _).card).trans_le Finset.card_le_two
    have := sq.fOut.card; omega
  exact dir_of_two_verts_o D sq.fOut sq.fOut_dir (by rw [sq.fOut_val]; simp) hns hnn

/-- Helper: `cRing` matches `C.vertex (idx i)` at shift `sh`. -/
lemma cRing_eq_C_vertex (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {C : SimpleCycle (deepRingEdges D)} (hCLen : C.length = K) (s0 : Nat)
    (hShRing : ∀ t : Fin K,
      shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) (t.cast hK.symm) =
      C.vertex ⟨(s0 + t.val) % C.length, Nat.mod_lt _ C.length_pos⟩)
    (i : Nat) (hi : i < K) :
    cRing D hT ha0 hK sh ⟨i, hi⟩ = C.vertex ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
  have hKPos : 0 < K := by omega
  have hP := hShRing ⟨(sh + i) % K, Nat.mod_lt _ hKPos⟩
  unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hP.trans (congrArg C.vertex (Fin.ext (by dsimp only; rw [hCLen, Nat.add_mod_mod]; congr 1; omega)))

/-- **Unconditional `d = 2, cSS = 0` Core Alignment** (`P01 (2,23)`, `B=16, K=12, z`, `sid ∈ {3, 4}`). -/
noncomputable def d2_coreAlign_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (hD2 : deepCount D = 2)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hD2C : checkD2Core sk = true)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList) :
    SkelS3CoreAlign D hT ha0 sk hK sh hWF := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  unfold checkD2Core at hD2C
  dsimp only at hD2C
  set hS := sk.hShell.toList
  generalize hPs : (List.range sk.K).filter (fun i => hS.getD i 0 == 4) = ps at hD2C
  let p0 : Nat := ps.getD 0 0
  let p1 : Nat := ps.getD 1 0
  have hPsEq : ps = [p0, p1] := by
    dsimp only [p0, p1]
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩
    · simp at hD2C
    · simp at hD2C
    · rfl
    · simp at hD2C
  rw [hPsEq] at hD2C
  simp only [Bool.and_eq_true, beq_iff_eq] at hD2C
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hSkD, hCSS0⟩, hKpE⟩, hEars0⟩, hDDD0⟩, hH34⟩, hI2f⟩, hSddSz⟩, ⟨hSdd0, hSdd1⟩⟩, hDssEq⟩ := hD2C
  have hPw : [p0, p1].Pairwise (· < ·) := by
    rw [← hPsEq, ← hPs]; exact (List.pairwise_lt_range (n := sk.K)).filter _
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
  have hp01 : p0 < p1 := hPw.1 p1 rfl
  have hMemPs (x : Nat) (hx : x ∈ [p0, p1]) : x < sk.K ∧ hS.getD x 0 = 4 := by
    have : x ∈ (List.range sk.K).filter (fun i => hS.getD i 0 == 4) := by rw [hPs, hPsEq]; exact hx
    simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
  have hp0Lt : p0 < sk.K := (hMemPs p0 (by simp)).1
  have hp1Lt : p1 < sk.K := (hMemPs p1 (by simp)).1
  have hS_4_iff (i : Nat) (hi : i < sk.K) : hS.getD i 0 = 4 ↔ i = p0 ∨ i = p1 := by
    constructor
    · intro h4
      have : i ∈ (List.range sk.K).filter (fun i => hS.getD i 0 == 4) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_iff_eq.mpr h4⟩
      rw [hPs, hPsEq] at this; simpa using this
    · rintro (rfl | rfl) <;> exact (hMemPs _ (by simp)).2
  have hS_34 (i : Nat) (hi : i < sk.K) : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 := by
    have hL : i < hS.length := by simp [hS, P.hHSz, hi]
    have h := List.all_eq_true.mp hH34 _ (List.getElem_mem hL)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    simpa [List.getD, hL] using h
  have hProp := deepRing_clean_props D hT ha0 hm30 hPureEmpty hClean hK
  let C := hProp.choose
  have hC := hProp.choose_spec
  have hCLen : C.length = sk.K := hC.choose
  let st := hC.choose_spec.choose
  let s0 := hC.choose_spec.choose_spec.choose
  obtain ⟨_, hNext, _, hCShell, hVRL, hShRing, hIntDeg, _, _, _⟩ := hC.choose_spec.choose_spec.choose_spec
  let idxC (i : Nat) : Fin C.length := ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hDdsLen (i : Nat) (hi : i < sk.K) :
      (st (idxC i)).ddsF.length = if i = p0 ∨ i = p1 then 1 else 0 := by
    have hd := hShell_getD_eq_degAt D hT ha0 hK sh hCLen st s0 hShRing hIntDeg i hi
    rw [hHShell] at hd
    change 3 + (st (idxC i)).ddsF.length = hS.getD i 0 at hd
    by_cases h4 : i = p0 ∨ i = p1
    · rw [ite_eq_left h4]; rw [(hS_4_iff i hi).mpr h4] at hd; omega
    · rw [ite_eq_right h4]; rw [(hS_34 i hi).resolve_right (fun h => h4 ((hS_4_iff i hi).mp h))] at hd; omega
  have hRun0 := ring_run_const_o hCLen hKPos hVRL (s0 + sh) p0 (p1 - p0) fun j h1 h2 => by
    have hlt : p0 + j < sk.K := by omega
    rw [show (⟨(s0 + sh + (p0 + j) % sk.K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idxC (p0 + j)
      from Fin.ext (by simp [idxC, Nat.mod_eq_of_lt hlt]), hDdsLen _ hlt]
    split_ifs <;> omega
  have hRun1 := ring_run_const_o hCLen hKPos hVRL (s0 + sh) p1 (p0 + sk.K - p1) fun j h1 h2 => by
    have hNe : (p1 + j) % sk.K ≠ p0 ∧ (p1 + j) % sk.K ≠ p1 := by
      by_cases c : p1 + j < sk.K
      · rw [Nat.mod_eq_of_lt c]; omega
      · rw [show p1 + j = (p1 + j - sk.K) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (⟨(s0 + sh + (p1 + j) % sk.K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idxC ((p1 + j) % sk.K)
      from Fin.ext (by simp [idxC]), hDdsLen _ (Nat.mod_lt _ hKPos)]
    split_ifs <;> omega
  have hF0ex := ddsFace_of_len1_o (hCShell (idxC p0)) (st (idxC p0)) (by rw [hDdsLen p0 hp0Lt]; simp)
  have hF1ex := ddsFace_of_len1_o (hCShell (idxC p1)) (st (idxC p1)) (by rw [hDdsLen p1 hp1Lt]; simp)
  let f0 := hF0ex.choose; let f1 := hF1ex.choose
  have hf0S := hF0ex.choose_spec; have hf1S := hF1ex.choose_spec
  let w0 := (st (idxC p0)).vR; let w1 := (st (idxC p1)).vR
  have hP1L : (st (idxC p1)).vL = w0 := by
    have h := (hRun0 (p1 - p0) le_rfl).2
    rw [ite_eq_left (by omega : 0 < p1 - p0)] at h
    exact (congrArg (fun x => (st x).vL) (Fin.ext (by simp [idxC, show p0 + (p1 - p0) = p1 by omega, Nat.mod_eq_of_lt hp1Lt]))).trans
      (h.trans (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, Nat.mod_eq_of_lt hp0Lt]))))
  have hP0L : (st (idxC p0)).vL = w1 := by
    have h := (hRun1 (p0 + sk.K - p1) le_rfl).2
    rw [ite_eq_left (by omega : 0 < p0 + sk.K - p1)] at h
    have hM : (p1 + (p0 + sk.K - p1)) % sk.K = p0 := by
      rw [show p1 + (p0 + sk.K - p1) = p0 + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp0Lt]
    exact (congrArg (fun x => (st x).vL) (Fin.ext (by simp [idxC, hM]))).trans
      (h.trans (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, Nat.mod_eq_of_lt hp1Lt]))))
  have hw01 : w0 ≠ w1 := by have := hf0S.2.1; rw [hP0L] at this; exact this.symm
  have hw0M : w0 ∈ DeepSites D := (st (idxC p0)).vR_mem
  have hw1M : w1 ∈ DeepSites D := (st (idxC p1)).vR_mem
  let deepMapFn : Fin sk.d → {v : Fin D.m // v ∈ DeepSites D} :=
    fun k => if k.val = 0 then ⟨w0, hw0M⟩ else ⟨w1, hw1M⟩
  have hDeepBij : Function.Bijective deepMapFn := by
    refine (Fintype.bijective_iff_injective_and_card deepMapFn).mpr ⟨?_, by simp [hSkD, DeepSites_card, hD2]⟩
    intro a b heq; have hval := congrArg Subtype.val heq
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [deepMapFn, ha, hb] at hval
    · exact Fin.ext (by omega)
    · exact absurd hval hw01
    · exact absurd hval.symm hw01
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := Equiv.ofBijective deepMapFn hDeepBij
  have hZ0 : (deepBij ⟨0 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w0 := by
    simp [deepBij, deepMapFn, hSkD]
  have hZ1 : (deepBij ⟨1 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w1 := by
    simp [deepBij, deepMapFn, hSkD]
  have hVRAt (i : Nat) (hi : i < sk.K) :
      (st (idxC i)).vR = if p0 ≤ i ∧ i < p1 then w0 else w1 := by
    by_cases c0 : p0 ≤ i ∧ i < p1
    · rw [ite_eq_left c0]
      have h := (hRun0 (i - p0) (by omega)).1
      rw [ite_eq_left (by omega : i - p0 < p1 - p0)] at h
      exact (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, show p0 + (i - p0) = i by omega, Nat.mod_eq_of_lt hi]))).trans
        (h.trans (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, Nat.mod_eq_of_lt hp0Lt]))))
    · rw [ite_eq_right c0]
      have hd_le : (i + sk.K - p1) % sk.K < p0 + sk.K - p1 := by
        by_cases c1 : p1 ≤ i
        · rw [show i + sk.K - p1 = (i - p1) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      set d := (i + sk.K - p1) % sk.K
      have h := (hRun1 d (le_of_lt hd_le)).1; rw [ite_eq_left hd_le] at h
      have hM : (p1 + d) % sk.K = i := by
        dsimp only [d]; rw [Nat.add_mod_mod]
        by_cases c1 : p1 ≤ i
        · rw [show p1 + (i + sk.K - p1) = i + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show p1 + (i + sk.K - p1) = i + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      exact (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, hM]))).trans
        (h.trans (congrArg (fun x => (st x).vR) (Fin.ext (by simp [idxC, Nat.mod_eq_of_lt hp1Lt]))))
  have hSddAt (i : Nat) (hi : i < sk.K) :
      (sk.sddEdgeNbrs.getD i #[]).size = if i = p0 ∨ i = p1 then 1 else 0 := by
    have := congrArg (fun L => L.getD i 0) hSddSz
    have hSzI : i < sk.sddEdgeNbrs.size := P.hSddSz.symm ▸ hi
    simp only [List.getD, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hSzI,
      Option.map_some, Option.getD_some, List.getElem?_range hi, Bool.or_eq_true, beq_iff_eq] at this
    simpa [Array.getD, hSzI] using this
  have hI2fAt (u : Nat) (hu : u < sk.Kp) : sk.i2f.getD u 0 = u := by
    have hU : u < sk.K := hKpE ▸ hu
    have hSzU : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
    have := congrArg (fun L => L.getD u 0) hI2f
    simp [List.getD, hSzU, List.getElem?_range hU] at this
    dsimp only [Array.getD]; rw [dite_eq_left hSzU]; exact this
  have hDssAt (u : Nat) (hu : u < sk.Kp) :
      sk.dssDeep.getD u 0 = if p0 ≤ u ∧ u < p1 then 0 else 1 := by
    have hU : u < sk.K := hKpE ▸ hu
    have hSzU : u < sk.dssDeep.size := P.hDssDSz.symm ▸ hu
    have := congrArg (fun L => L.getD u 0) hDssEq
    simp [List.getD, hSzU, List.getElem?_range hU] at this
    dsimp only [Array.getD]; rw [dite_eq_left hSzU]; exact this
  have hCR (i : Nat) (hi : i < sk.K) : cRing D hT ha0 hK sh ⟨i, hi⟩ = C.vertex (idxC i) :=
    cRing_eq_C_vertex D hT ha0 hK sh hCLen s0 hShRing i hi
  refine
    { hdPos := by omega
      deepBij := deepBij
      dddFace := fun j => Fin.elim0 (j.cast hDDD0)
      sddFace := fun i _ => if i.val = p0 then f0 else f1
      dssFace := fun u => (st (idxC u.val)).fOut
      earFace := fun e => Fin.elim0 (e.cast hEars0)
      hDDD_dir := fun j => Fin.elim0 (j.cast hDDD0)
      hDDD_inj := fun j => Fin.elim0 (j.cast hDDD0)
      hSDD_dir := fun i j => by
        have hGet0 : ∀ a, a = p0 → ∀ b, b = 0 → (sk.sddEdgeNbrs.getD a #[]).getD b default = (0, 1, 3, 2, 2) := by
          rintro a rfl b rfl; have := congrArg (fun L => L.getD 0 default) hSdd0
          rw [Array.getD_eq_getD_getElem?]; simpa [List.getD] using this
        have hGet1 : ∀ a, a = p1 → ∀ b, b = 0 → (sk.sddEdgeNbrs.getD a #[]).getD b default = (1, 0, 3, 2, 2) := by
          rintro a rfl b rfl; have := congrArg (fun L => L.getD 0 default) hSdd1
          rw [Array.getD_eq_getD_getElem?]; simpa [List.getD] using this
        have hj : j.val < if i.val = p0 ∨ i.val = p1 then 1 else 0 := Nat.lt_of_lt_of_eq j.isLt (hSddAt i.val i.isLt)
        by_cases h0 : i.val = p0
        · have hj0 : j.val = 0 := by split_ifs at hj <;> omega
          have hTup := hGet0 i.val h0 j.val hj0
          have hFn : (let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default;
              dirE (if i.val = p0 then f0 else f1) =
                {(cRing D hT ha0 hK sh i, (deepBij ⟨du % sk.d, Nat.mod_lt _ (by omega)⟩).val),
                 ((deepBij ⟨du % sk.d, Nat.mod_lt _ (by omega)⟩).val, (deepBij ⟨dv % sk.d, Nat.mod_lt _ (by omega)⟩).val),
                 ((deepBij ⟨dv % sk.d, Nat.mod_lt _ (by omega)⟩).val, cRing D hT ha0 hK sh i)}) := by
            rw [hTup]; dsimp only
            simp only [h0, ↓reduceIte, hZ0, hZ1]
            rw [show cRing D hT ha0 hK sh i = C.vertex (idxC p0) by rw [show i = ⟨p0, hp0Lt⟩ from Fin.ext h0]; exact hCR p0 hp0Lt]
            exact hf0S.2.2.trans (by rw [hP0L])
          exact hFn
        · have h1 : i.val = p1 := by split_ifs at hj <;> omega
          have hj0 : j.val = 0 := by split_ifs at hj <;> omega
          have hTup := hGet1 i.val h1 j.val hj0
          have hFn : (let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default;
              dirE (if i.val = p0 then f0 else f1) =
                {(cRing D hT ha0 hK sh i, (deepBij ⟨du % sk.d, Nat.mod_lt _ (by omega)⟩).val),
                 ((deepBij ⟨du % sk.d, Nat.mod_lt _ (by omega)⟩).val, (deepBij ⟨dv % sk.d, Nat.mod_lt _ (by omega)⟩).val),
                 ((deepBij ⟨dv % sk.d, Nat.mod_lt _ (by omega)⟩).val, cRing D hT ha0 hK sh i)}) := by
            rw [hTup]; dsimp only
            simp only [h0, ↓reduceIte, hZ0, hZ1]
            rw [show cRing D hT ha0 hK sh i = C.vertex (idxC p1) by rw [show i = ⟨p1, hp1Lt⟩ from Fin.ext h1]; exact hCR p1 hp1Lt]
            exact hf1S.2.2.trans (by rw [hP1L])
          exact hFn
      hSDD_inj := fun i1 i2 j1 j2 heq => by
        have hj1 : j1.val < if i1.val = p0 ∨ i1.val = p1 then 1 else 0 := Nat.lt_of_lt_of_eq j1.isLt (hSddAt i1.val i1.isLt)
        have hj2 : j2.val < if i2.val = p0 ∨ i2.val = p1 then 1 else 0 := Nat.lt_of_lt_of_eq j2.isLt (hSddAt i2.val i2.isLt)
        have hF01 : f0 ≠ f1 := fun h => by
          have hd0 : dirE f0 = {(C.vertex (idxC p0), w0), (w0, w1), (w1, C.vertex (idxC p0))} := hf0S.2.2.trans (by rw [hP0L])
          have hd1 : dirE f1 = {(C.vertex (idxC p1), w1), (w1, w0), (w0, C.vertex (idxC p1))} := hf1S.2.2.trans (by rw [hP1L])
          have hmem : (C.vertex (idxC p0), w0) ∈ dirE f1 := by rw [← h, hd0]; simp
          rw [hd1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
          · have hv := congrArg Fin.val (C.vertex_injective hA); dsimp [idxC] at hv; rw [hCLen] at hv
            have hEq' : p0 = p1 := by
              have hF (x : Nat) (hx : x < sk.K) :
                  ((s0 + sh + x) % sk.K + sk.K - (s0 + sh) % sk.K) % sk.K = x := by
                have hS : (s0 + sh) % sk.K < sk.K := Nat.mod_lt _ hKPos
                rw [show (s0 + sh + x) % sk.K = ((s0 + sh) % sk.K + x) % sk.K by rw [Nat.mod_add_mod]]
                by_cases c : (s0 + sh) % sk.K + x < sk.K
                · rw [Nat.mod_eq_of_lt c, show (s0 + sh) % sk.K + x + sk.K - (s0 + sh) % sk.K = x + sk.K by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
                · have hLt : (s0 + sh) % sk.K + x - sk.K < sk.K := by omega
                  rw [show (s0 + sh) % sk.K + x = ((s0 + sh) % sk.K + x - sk.K) + sk.K by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hLt,
                      show (s0 + sh) % sk.K + x - sk.K + sk.K - (s0 + sh) % sk.K = x by omega, Nat.mod_eq_of_lt hx]
              rw [← hF p0 hp0Lt, ← hF p1 hp1Lt, hv]
            omega
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hA ▸ hCShell _) hw1M
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hB.symm ▸ hCShell _) hw0M
        by_cases h1 : i1.val = p0 <;> by_cases h2 : i2.val = p0
        · refine ⟨Fin.ext (by omega), by split_ifs at hj1 hj2 <;> omega⟩
        · simp [h1, h2] at heq; exact absurd heq hF01
        · simp [h1, h2] at heq; exact absurd heq.symm hF01
        · have hi1 : i1.val = p1 := by split_ifs at hj1 <;> omega
          have hi2 : i2.val = p1 := by split_ifs at hj2 <;> omega
          refine ⟨Fin.ext (by omega), by split_ifs at hj1 hj2 <;> omega⟩
      hDSS_dir := fun u => by
        have hKpPos : 0 < sk.Kp := by omega
        have huK : u.val < sk.K := hKpE ▸ u.isLt
        have hu1 : (u.val + 1) % sk.Kp < sk.Kp := Nat.mod_lt _ hKpPos
        have hu1K : (u.val + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
        dsimp only
        rw [hI2fAt u.val u.isLt, hI2fAt ((u.val + 1) % sk.Kp) hu1]
        simp only [hKpE, hDssAt u.val u.isLt]
        have hF1 : (⟨u.val % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨u.val, huK⟩ := Fin.ext (Nat.mod_eq_of_lt huK)
        have hF2 : (⟨(u.val + 1) % sk.K % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨(u.val + 1) % sk.K, hu1K⟩ := Fin.ext (Nat.mod_eq_of_lt hu1K)
        rw [hF1, hF2, hCR u.val huK, hCR ((u.val + 1) % sk.K) hu1K]
        have hNextU : (st (idxC u.val)).sNext = C.vertex (idxC ((u.val + 1) % sk.K)) := by
          rw [← hNext (idxC u.val)]; congr 1; apply Fin.ext
          rw [finRotate_val]; dsimp [idxC]; rw [hCLen, Nat.mod_add_mod, Nat.add_mod_mod]
          exact congrArg (· % sk.K) (Nat.add_assoc _ _ _)
        have hZ : (deepBij ⟨(if p0 ≤ u.val ∧ u.val < p1 then 0 else 1) % sk.d, Nat.mod_lt _ (by omega)⟩).val =
            (st (idxC u.val)).vR := by
          rw [hVRAt u.val huK]; split_ifs
          · exact hZ0
          · exact hZ1
        rw [hZ, ← hNextU]; exact fOut_dir_eq_o (hCShell (idxC u.val)) (st (idxC u.val))
      hDSS_inj := fun u1 u2 heq => by
        dsimp only at heq
        have h1K : u1.val < sk.K := hKpE ▸ u1.isLt; have h2K : u2.val < sk.K := hKpE ▸ u2.isLt
        have hM : (C.vertex (idxC u1.val), (st (idxC u1.val)).sNext) ∈ dirE (st (idxC u2.val)).fOut := by
          rw [← heq]; simpa only [dirE] using (st (idxC u1.val)).fOut_dir
        rw [fOut_dir_eq_o (hCShell _) _] at hM
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
        rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
        · have hv := congrArg Fin.val (C.vertex_injective hA); dsimp [idxC] at hv; rw [hCLen] at hv
          have hF (x : Nat) (hx : x < sk.K) :
              ((s0 + sh + x) % sk.K + sk.K - (s0 + sh) % sk.K) % sk.K = x := by
            have hS : (s0 + sh) % sk.K < sk.K := Nat.mod_lt _ hKPos
            rw [show (s0 + sh + x) % sk.K = ((s0 + sh) % sk.K + x) % sk.K by rw [Nat.mod_add_mod]]
            by_cases c : (s0 + sh) % sk.K + x < sk.K
            · rw [Nat.mod_eq_of_lt c, show (s0 + sh) % sk.K + x + sk.K - (s0 + sh) % sk.K = x + sk.K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hx]
            · have hLt : (s0 + sh) % sk.K + x - sk.K < sk.K := by omega
              rw [show (s0 + sh) % sk.K + x = ((s0 + sh) % sk.K + x - sk.K) + sk.K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hLt,
                  show (s0 + sh) % sk.K + x - sk.K + sk.K - (s0 + sh) % sk.K = x by omega, Nat.mod_eq_of_lt hx]
          exact Fin.ext (by rw [← hF u1.val h1K, ← hF u2.val h2K, hv])
        · have hS : (st (idxC u1.val)).sNext = C.vertex (idxC ((u1.val + 1) % sk.K)) := by
            rw [← hNext]; congr 1; apply Fin.ext; rw [finRotate_val]; dsimp [idxC]
            rw [hCLen, Nat.mod_add_mod, Nat.add_mod_mod]
            exact congrArg (· % sk.K) (Nat.add_assoc _ _ _)
          exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hS ▸ hCShell _) (hB.symm ▸ (st (idxC u2.val)).vR_mem))
        · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell _) (hA ▸ (st (idxC u2.val)).vR_mem))
      hEar_dir := fun e => Fin.elim0 (e.cast hEars0)
      hEar_inj := fun e => Fin.elim0 (e.cast hEars0) }

/-! ### Section 3C: `d = 3, cSS = 0, f = 1` (`K_3`) Core Alignment (via `d3_f1_centralCore_realized_of_hShell`) -/

lemma dirE_eq_of_orient_nonneg_o (D : C30) (f : D.Face) {a b c : Fin D.m}
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hor : 0 ≤ DiskCovering.Geometry.Rod.orient (D.center a) (D.center b) (D.center c)) :
    dirE f = {(a, b), (b, c), (c, a)} := by
  have hval : f.val = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [f.card, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]
  rcases dir_of_val_pair_o D f hval hab hbc hca with h | h
  · exact h
  · exfalso
    have hpos := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.orient_pos_of_directedEdges_eq D f hca.symm h
    have hswap : DiskCovering.Geometry.Rod.orient (D.center a) (D.center c) (D.center b) =
        - DiskCovering.Geometry.Rod.orient (D.center a) (D.center b) (D.center c) := by
      unfold DiskCovering.Geometry.Rod.orient DiskCovering.Geometry.Basic.cross DiskCovering.Geometry.Basic.vsub; ring
    linarith

lemma list_sum_range_eq_finset_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]

lemma sum_sub3_eq_count4 {L : List Nat} (hAll : ∀ x ∈ L, x = 3 ∨ x = 4) :
    (L.map (· - 3)).sum = (L.filter (· == 4)).length := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    have hIH := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    rcases hAll x List.mem_cons_self with rfl | rfl
    · simp [hIH]
    · simp [hIH]; omega

noncomputable def d3_f1_coreAlign_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hF1 : checkD3F1General sk = true)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList) :
    SkelS3CoreAlign D hT ha0 sk hK sh hWF := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  unfold checkD3F1General at hF1
  simp only [Bool.and_eq_true, beq_iff_eq] at hF1
  obtain ⟨⟨⟨⟨⟨⟨⟨hSkD, hCSS0⟩, hKpE⟩, hEars0⟩, hDDD1Sz⟩, hI2f⟩, hSddLe1All⟩, hForm⟩ := hF1
  set dddA := sk.dddEdgeNbrs.map fun (a, b, c, _, _, _) => (sk.K + a, sk.K + b, sk.K + c)
  set sddL := (List.range sk.K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (i, sk.K + du, sk.K + dv)
  set dssA := (List.range sk.Kp).map fun u =>
    (sk.i2f.getD u 0, sk.i2f.getD ((u + 1) % sk.Kp) 0, sk.K + sk.dssDeep.getD u 0)
  set cFaces := dddA ++ sddL.toArray ++ dssA.toArray
  have hFormD : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm sk.K
      (canonicalDihedralHShell D hT ha0 hK sh false).toList cFaces = true := by
    rw [hHShell]; exact hForm
  have hDDD1 : (dddFaces D).card = 1 := by
    have hF' := hForm
    unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm at hF'
    simp only [Bool.and_eq_true, beq_iff_eq] at hF'
    obtain ⟨⟨⟨⟨hSLen, hH34⟩, hPs3⟩, _⟩, _⟩ := hF'
    obtain ⟨C, hCLen, st, s0, _, _, _, _, _, hShRing, hIntDeg, hSumDds, hEuler, _⟩ :=
      deepRing_clean_props D hT ha0 hm30 hPureEmpty hClean hK
    have hSumEq : (ddsFaces D).card = 3 := by
      rw [← hSumDds]
      have hFin : ∑ i : Fin C.length, (st i).ddsF.length =
          ∑ i ∈ Finset.range sk.K, (st ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length := by
        have hS : (s0 + sh) % sk.K < sk.K := Nat.mod_lt _ hKPos
        have hInv (x : Nat) (hx : x < sk.K) :
            (((s0 + sh + x) % sk.K) + sk.K - (s0 + sh) % sk.K) % sk.K = x := by
          rw [show (s0 + sh + x) % sk.K = ((s0 + sh) % sk.K + x) % sk.K by rw [Nat.mod_add_mod]]
          by_cases c : (s0 + sh) % sk.K + x < sk.K
          · rw [Nat.mod_eq_of_lt c, show (s0 + sh) % sk.K + x + sk.K - (s0 + sh) % sk.K = x + sk.K by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · have hLt : (s0 + sh) % sk.K + x - sk.K < sk.K := by omega
            rw [show (s0 + sh) % sk.K + x = ((s0 + sh) % sk.K + x - sk.K) + sk.K by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hLt,
                show (s0 + sh) % sk.K + x - sk.K + sk.K - (s0 + sh) % sk.K = x by omega, Nat.mod_eq_of_lt hx]
        have hFwd (x : Nat) (hx : x < sk.K) :
            (s0 + sh + (x + sk.K - (s0 + sh) % sk.K) % sk.K) % sk.K = x := by
          rw [Nat.add_mod_mod, show s0 + sh + (x + sk.K - (s0 + sh) % sk.K) =
              x + sk.K + sk.K * ((s0 + sh) / sk.K) by have := Nat.div_add_mod (s0 + sh) sk.K; omega,
              Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        refine Finset.sum_bij (fun i _ => (i.val + sk.K - (s0 + sh) % sk.K) % sk.K) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hKPos)
        · intro i1 _ i2 _ heq
          have h1 : i1.val < sk.K := hCLen ▸ i1.isLt
          have h2 : i2.val < sk.K := hCLen ▸ i2.isLt
          exact Fin.ext (by rw [← hFwd i1.val h1, ← hFwd i2.val h2, heq])
        · intro j hj
          have hjK := Finset.mem_range.mp hj
          refine ⟨⟨(s0 + sh + j) % C.length, Nat.mod_lt _ C.length_pos⟩, Finset.mem_univ _, ?_⟩
          simp only [hCLen]; exact hInv j hjK
        · intro i _; exact congrArg (fun x => (st x).ddsF.length) (Fin.ext (by simp only [hCLen]; exact (hFwd i.val (hCLen ▸ i.isLt)).symm))
      rw [hFin]
      have hEq1 : ∑ i ∈ Finset.range sk.K, (st ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length =
          (sk.hShell.toList.map (· - 3)).sum := by
        have hL : sk.hShell.toList.map (· - 3) = (List.range sk.K).map (fun i => sk.hShell.toList.getD i 0 - 3) :=
          List.ext_getElem (by simp [hSLen]) fun i h1 h2 => by
            have hiK : i < sk.K := by simpa using h2
            have hSzI : i < sk.hShell.size := by rw [← Array.length_toList, hSLen]; exact hiK
            simp [List.getD, hSzI]
        rw [hL, list_sum_range_eq_finset_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hd := hShell_getD_eq_degAt D hT ha0 hK sh hCLen st s0 hShRing hIntDeg i (Finset.mem_range.mp hi)
        rw [hHShell] at hd; omega
      rw [hEq1, sum_sub3_eq_count4 (fun x hx => by
        have := List.all_eq_true.mp hH34 x hx; simpa only [Bool.or_eq_true, beq_iff_eq] using this)]
      have hFilt : (sk.hShell.toList.filter (· == 4)).length =
          ((List.range sk.K).filter fun i => sk.hShell.toList.getD i 0 == 4).length := by
        have hM : sk.hShell.toList = (List.range sk.K).map (fun i => sk.hShell.toList.getD i 0) :=
          List.ext_getElem (by simp [hSLen]) fun i h1 h2 => by
            have hiK : i < sk.K := by simpa using h2
            have hSzI : i < sk.hShell.size := by rw [← Array.length_toList, hSLen]; exact hiK
            simp [List.getD, hSzI]
        conv_lhs => rw [hM, List.filter_map, List.length_map]
        rfl
      rw [hFilt, hPs3]
    omega
  have hCoreR := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.d3_f1_centralCore_realized_of_hShell
    D hT ha0 hm30 hPureEmpty hClean hD3 hDDD1 hK sh cFaces hFormD
  let deepMap := Classical.choose hCoreR.realized
  have hSpec := Classical.choose_spec hCoreR.realized
  let P0 := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  have hPeq : P0.size = sk.K := (centralPatch_size_eq_shellCount P0).trans hK
  let rot := (supIdx P0 ⟨P0.size - 1, by have := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.centralPatch_size_pos D hT P0; omega⟩).val
  let vK1 := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.k1VertexEquiv D P0 deepMap rot
  let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    (finCongr (show sk.d = deepCount D by omega)).trans deepMap
  have hM : D.m = D.B + sk.K + sk.d := by
    have := DiskCovering.N30.Lower.Geometry.GraphTopology.site_decomposition D; omega
  have hVS (i : Nat) (hi : i < sk.K) : vK1 ⟨D.B + i, by omega⟩ = cRing D hT ha0 hK sh ⟨i, hi⟩ := by
    have h1 := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.k1VertexEquiv_shell D P0 deepMap rot ⟨i, by omega⟩ (by omega)
    rw [h1]
    have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨i, hi⟩
    unfold DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing at hS
    unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
    simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
    exact hS
  have hVD (k : Nat) (hk : k < sk.d) : vK1 ⟨D.B + sk.K + k, by omega⟩ = (deepBij ⟨k, hk⟩).val := by
    have h1 := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.k1VertexEquiv_deep D P0 deepMap rot ⟨k, by omega⟩ (by omega)
    exact (congrArg vK1 (Fin.ext (by dsimp only; omega))).trans h1
  have hFaceOfTri (a b c : Nat) (hmem : (a, b, c) ∈ cFaces.toList)
      (ha : a < sk.K + sk.d) (hb : b < sk.K + sk.d) (hc : c < sk.K + sk.d)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
      ∃ df : D.Face,
        dirE df = {(vK1 ⟨D.B + a, by omega⟩, vK1 ⟨D.B + b, by omega⟩),
                   (vK1 ⟨D.B + b, by omega⟩, vK1 ⟨D.B + c, by omega⟩),
                   (vK1 ⟨D.B + c, by omega⟩, vK1 ⟨D.B + a, by omega⟩)} := by
    obtain ⟨df, hA, hB, hC, hOr⟩ := hSpec.1 (a, b, c) hmem (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have hAB : vK1 ⟨D.B + a, by omega⟩ ≠ vK1 ⟨D.B + b, by omega⟩ := fun e => hab (by have hE : D.B + a = D.B + b := congrArg Fin.val (vK1.injective e); omega)
    have hBC : vK1 ⟨D.B + b, by omega⟩ ≠ vK1 ⟨D.B + c, by omega⟩ := fun e => hbc (by have hE : D.B + b = D.B + c := congrArg Fin.val (vK1.injective e); omega)
    have hCA : vK1 ⟨D.B + c, by omega⟩ ≠ vK1 ⟨D.B + a, by omega⟩ := fun e => hca (by have hE : D.B + c = D.B + a := congrArg Fin.val (vK1.injective e); omega)
    exact ⟨df, dirE_eq_of_orient_nonneg_o D df hA hB hC hAB hBC hCA hOr⟩
  have hDDDEx (j : Fin sk.dddEdgeNbrs.size) :
      let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by omega)⟩).val
      ∃ df : D.Face, dirE df = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := by
    have hJMem : sk.dddEdgeNbrs[j] ∈ sk.dddEdgeNbrs.toList := by
      exact Array.getElem_mem_toList j.isLt
    obtain ⟨hd0, hd1, hd2, h01, h12, h02, _, _, _⟩ := P.hDDD_lt _ hJMem
    rcases hx : sk.dddEdgeNbrs[j] with ⟨d0, d1, d2, f12, f20, f01⟩
    rw [hx] at hd0 hd1 hd2 h01 h12 h02; dsimp only at hd0 hd1 hd2 h01 h12 h02 ⊢
    have hMemC : (sk.K + d0, sk.K + d1, sk.K + d2) ∈ cFaces.toList := by
      simp only [cFaces, dddA, Array.toList_append, List.mem_append]; left; left
      rw [Array.toList_map, List.mem_map]; exact ⟨_, hx ▸ hJMem, rfl⟩
    obtain ⟨df, hdir⟩ := hFaceOfTri (sk.K + d0) (sk.K + d1) (sk.K + d2) hMemC (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨df, ?_⟩
    simpa only [Nat.mod_eq_of_lt hd0, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2,
      ← Nat.add_assoc, hVD d0 hd0, hVD d1 hd1, hVD d2 hd2] using hdir
  have hSDDEx (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
      let s := cRing D hT ha0 hK sh i
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by omega)⟩).val
      ∃ df : D.Face, dirE df = {(s, z du), (z du, z dv), (z dv, s)} := by
    have hJMem : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default ∈ (sk.sddEdgeNbrs.getD i.val #[]).toList := by
      simp only [Array.getD, dite_eq_left j.isLt]; exact List.getElem_mem _
    obtain ⟨hdu, hdv, hduv, _, _, _⟩ := P.hSDD_lt i.val i.isLt _ hJMem
    rcases hx : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
    rw [hx] at hdu hdv hduv; dsimp only at hdu hdv hduv ⊢
    have hMemC : (i.val, sk.K + du, sk.K + dv) ∈ cFaces.toList := by
      simp only [cFaces, sddL, Array.toList_append, List.mem_append]; left; right
      rw [List.mem_flatMap]; refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
      rw [List.mem_map]; exact ⟨_, hx ▸ hJMem, rfl⟩
    obtain ⟨df, hdir⟩ := hFaceOfTri i.val (sk.K + du) (sk.K + dv) hMemC (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨df, ?_⟩
    have hA1 : vK1 ⟨D.B + (sk.K + du), by omega⟩ = (deepBij ⟨du, hdu⟩).val :=
      (congrArg vK1 (Fin.ext (by dsimp only; omega))).trans (hVD du hdu)
    have hA2 : vK1 ⟨D.B + (sk.K + dv), by omega⟩ = (deepBij ⟨dv, hdv⟩).val :=
      (congrArg vK1 (Fin.ext (by dsimp only; omega))).trans (hVD dv hdv)
    simpa only [Nat.mod_eq_of_lt hdu, Nat.mod_eq_of_lt hdv, hVS i.val i.isLt, hA1, hA2] using hdir
  have hI2fAt (u : Nat) (hu : u < sk.Kp) : sk.i2f.getD u 0 = u := by
    have hU : u < sk.K := hKpE ▸ hu; have hSz : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
    have := congrArg (fun L => L.getD u 0) hI2f
    simp [List.getD, hSz, List.getElem?_range hU] at this
    dsimp only [Array.getD]; rw [dite_eq_left hSz]; exact this
  have hDSSEx (u : Fin sk.Kp) :
      let sAt idx := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by omega)⟩).val
      ∃ df : D.Face, dirE df =
        {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)),
         (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)),
         (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))} := by
    have hKpPos : 0 < sk.Kp := by omega
    have huK : u.val < sk.K := hKpE ▸ u.isLt
    have hu1K : (u.val + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
    have hdj := P.hDSS_lt u.val u.isLt
    have hNe : u.val ≠ (u.val + 1) % sk.K := by
      have := P.hK3; by_cases c : u.val + 1 < sk.K
      · rw [Nat.mod_eq_of_lt c]; omega
      · rw [show u.val + 1 = sk.K by omega, Nat.mod_self]; omega
    have hMemC : (u.val, (u.val + 1) % sk.K, sk.K + sk.dssDeep.getD u.val 0) ∈ cFaces.toList := by
      simp only [cFaces, dssA, Array.toList_append, List.mem_append]; right
      rw [List.mem_map]; refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
      rw [hI2fAt u.val u.isLt, hI2fAt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)]
      exact congrArg (fun k => (u.val, (u.val + 1) % k, sk.K + sk.dssDeep.getD u.val 0)) hKpE
    obtain ⟨df, hdir⟩ := hFaceOfTri u.val ((u.val + 1) % sk.K) (sk.K + sk.dssDeep.getD u.val 0)
      hMemC (by omega) (by omega) (by omega) hNe (by omega) (by omega)
    refine ⟨df, ?_⟩
    have hAD : vK1 ⟨D.B + (sk.K + sk.dssDeep.getD u.val 0), by omega⟩ = (deepBij ⟨sk.dssDeep.getD u.val 0, hdj⟩).val :=
      (congrArg vK1 (Fin.ext (by dsimp only; omega))).trans (hVD _ hdj)
    have hRes : dirE df =
        {(cRing D hT ha0 hK sh ⟨u.val, huK⟩, cRing D hT ha0 hK sh ⟨(u.val + 1) % sk.K, hu1K⟩),
         (cRing D hT ha0 hK sh ⟨(u.val + 1) % sk.K, hu1K⟩, (deepBij ⟨sk.dssDeep.getD u.val 0, hdj⟩).val),
         ((deepBij ⟨sk.dssDeep.getD u.val 0, hdj⟩).val, cRing D hT ha0 hK sh ⟨u.val, huK⟩)} := by
      simpa only [hVS u.val huK, hVS ((u.val + 1) % sk.K) hu1K, hAD] using hdir
    dsimp only
    rw [hI2fAt u.val u.isLt, hI2fAt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)]
    simp only [hKpE, Nat.mod_eq_of_lt hdj]
    have hF1 : (⟨u.val % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨u.val, huK⟩ := Fin.ext (Nat.mod_eq_of_lt huK)
    have hF2 : (⟨(u.val + 1) % sk.K % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨(u.val + 1) % sk.K, hu1K⟩ := Fin.ext (Nat.mod_eq_of_lt hu1K)
    rw [hF1, hF2]; exact hRes
  exact
    { hdPos := by omega
      deepBij := deepBij
      dddFace := fun j => (hDDDEx j).choose
      sddFace := fun i j => (hSDDEx i j).choose
      dssFace := fun u => (hDSSEx u).choose
      earFace := fun e => Fin.elim0 (e.cast hEars0)
      hDDD_dir := fun j => (hDDDEx j).choose_spec
      hDDD_inj := fun j1 j2 _ => Fin.ext (by have := j1.isLt; have := j2.isLt; omega)
      hSDD_dir := fun i j => (hSDDEx i j).choose_spec
      hSDD_inj := fun i1 i2 j1 j2 heq => by
        have h1 := (hSDDEx i1 j1).choose_spec
        have h2 := (hSDDEx i2 j2).choose_spec
        dsimp only at heq
        change dirE (hSDDEx i1 j1).choose = _ at h1
        rw [heq] at h1
        have hM := (dirE_mem_of_eq D h1).2.2
        change _ ∈ dirE (hSDDEx i2 j2).choose at hM; rw [h2] at hM
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
        have hi : i1 = i2 := by
          rcases hM with ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩
          · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh i1) (by rw [hB]; exact (deepBij _).property))
          · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh i1) (by rw [hB]; exact (deepBij _).property))
          · exact cRing_inj D hT ha0 hK sh hB
        subst hi
        have hLe1 : (sk.sddEdgeNbrs.getD i1.val #[]).size ≤ 1 := by
          simpa using List.all_eq_true.mp hSddLe1All i1.val (List.mem_range.mpr i1.isLt)
        exact ⟨rfl, by have := j1.isLt; have := j2.isLt; omega⟩
      hDSS_dir := fun u => (hDSSEx u).choose_spec
      hDSS_inj := fun u1 u2 heq => by
        have h1 := (hDSSEx u1).choose_spec; have h2 := (hDSSEx u2).choose_spec
        dsimp only at heq
        change dirE (hDSSEx u1).choose = _ at h1
        rw [heq] at h1
        have hM := (dirE_mem_of_eq D h1).1
        change _ ∈ dirE (hDSSEx u2).choose at hM; rw [h2] at hM
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
        have hKpPos : 0 < sk.Kp := by omega
        rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
        · have hv := cRing_inj D hT ha0 hK sh hA
          have hEq' : sk.i2f.getD u1.val 0 % sk.K = sk.i2f.getD u2.val 0 % sk.K := congrArg Fin.val hv
          have hu1K : u1.val < sk.K := hKpE ▸ u1.isLt; have hu2K : u2.val < sk.K := hKpE ▸ u2.isLt
          rw [hI2fAt u1.val u1.isLt, hI2fAt u2.val u2.isLt, Nat.mod_eq_of_lt hu1K, Nat.mod_eq_of_lt hu2K] at hEq'
          exact Fin.ext hEq'
        · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh _) (hB ▸ (deepBij _).property))
        · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (cRing_shell D hT ha0 hK sh _) (hA ▸ (deepBij _).property))
      hEar_dir := fun e => Fin.elim0 (e.cast hEars0)
      hEar_inj := fun e => Fin.elim0 (e.cast hEars0) }

/-! ### Section 3D: Universal `d = 3, cSS = 0, f = 0` (`P_3`) Core Alignment (all `141/141` `55`/`544`/`4444`) -/

lemma face_of_adjacent_o (D : C30) {a b : Fin D.m} (hadj : VoronoiAdjacent D.center a b) :
    ∃ f : D.Face, a ∈ f.val ∧ b ∈ f.val := by
  obtain ⟨f, hfa, hfb⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  have hSub : (edgeOfAdjacent hadj).val ⊆ f.val := (touch_iff f (edgeOfAdjacent hadj)).mpr ⟨hfa, hfb⟩
  exact ⟨f, hSub (by simp [edgeOfAdjacent]), hSub (by simp [edgeOfAdjacent])⟩

/-- Decidable predicate identifying `BOTH_LONG` `4444` `P_3` skeletons where both `1`-arcs
have length `≥ 2` (so the `sh + p01` rotation realizes a twin cover unless `hDssMid` holds). -/
def isBothLong4444 (sk : SkelS3) : Bool :=
  let K := sk.K
  let hS := sk.hShell.toList
  let sddFlat := (List.range K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (i, du, dv)
  let findT (u v : Nat) := (sddFlat.find? fun x => x.2.1 == u && x.2.2 == v).elim 0 (·.1)
  let p01 := findT 1 0
  let p12 := findT 2 1
  let p21 := findT 1 2
  let p10 := findT 0 1
  (hS.getD p01 0 == 4) && (hS.getD p21 0 == 4) &&
  ((p01 + 1) % K != p12) && ((p21 + 1) % K != p10)

lemma list_find_mem_triple {l : List (Nat × Nat × Nat)} {u v : Nat}
    (hex : ∃ i, (i, u, v) ∈ l) :
    ((l.find? fun x => x.2.1 == u && x.2.2 == v).elim 0 (·.1), u, v) ∈ l := by
  induction l with
  | nil => obtain ⟨_, h⟩ := hex; cases h
  | cons hd tl ih =>
    by_cases hp : (hd.2.1 == u && hd.2.2 == v) = true
    · rw [List.find?_cons]; simp only [hp, Option.elim_some]
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rcases hd with ⟨i, a, b⟩; dsimp only at hp ⊢; rw [hp.1, hp.2]; exact List.mem_cons_self
    · have hex' : ∃ i, (i, u, v) ∈ tl := by
        obtain ⟨i, hi⟩ := hex
        rcases List.mem_cons.mp hi with rfl | htl
        · exfalso; apply hp; simp
        · exact ⟨i, htl⟩
      rw [List.find?_cons]; simp only [hp]
      exact List.mem_cons_of_mem _ (ih hex')

lemma d3f0_sdd_perm_unique {l : List (Nat × Nat × Nat)}
    (hLen : l.length = 4)
    (h01 : (0, 1) ∈ l.map fun x => x.2) (h10 : (1, 0) ∈ l.map fun x => x.2)
    (h12 : (1, 2) ∈ l.map fun x => x.2) (h21 : (2, 1) ∈ l.map fun x => x.2) :
    let findT (u v : Nat) := (l.find? fun x => x.2.1 == u && x.2.2 == v).elim 0 (·.1)
    (∀ i u v, (i, u, v) ∈ l →
      ((u, v) = (0, 1) ∨ (u, v) = (1, 0) ∨ (u, v) = (1, 2) ∨ (u, v) = (2, 1)) ∧ i = findT u v) ∧
    (findT 1 0, 1, 0) ∈ l ∧ (findT 2 1, 2, 1) ∈ l ∧
    (findT 1 2, 1, 2) ∈ l ∧ (findT 0 1, 0, 1) ∈ l := by
  intro findT
  let es := l.map fun x => x.2
  have hEsLen : es.length = 4 := by simp [es, hLen]
  have hSub : ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Nat × Nat)) ⊆ es.toFinset := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [List.mem_toFinset]
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hCard4 : ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Nat × Nat)).card = 4 := by decide
  have hLe : es.toFinset.card ≤ 4 := (List.toFinset_card_le es).trans hEsLen.le
  have hSetEq : es.toFinset = {(0, 1), (1, 0), (1, 2), (2, 1)} :=
    (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
  have hCardEq : es.toFinset.card = es.length := by rw [hSetEq, hCard4, hEsLen]
  have hNodup : es.Nodup := by
    rw [← List.dedup_eq_self]
    exact (List.dedup_sublist es).eq_of_length
      (by rw [← List.toFinset_card_of_nodup (List.nodup_dedup es), List.toFinset_dedup, hCardEq])
  have hEx (u v : Nat) (h : (u, v) ∈ es) : ∃ i, (i, u, v) ∈ l := by
    obtain ⟨⟨i, a, b⟩, hm, he⟩ := List.mem_map.mp h
    dsimp only at he; cases he; exact ⟨i, hm⟩
  have hM10 := list_find_mem_triple (hEx 1 0 h10)
  have hM21 := list_find_mem_triple (hEx 2 1 h21)
  have hM12 := list_find_mem_triple (hEx 1 2 h12)
  have hM01 := list_find_mem_triple (hEx 0 1 h01)
  refine ⟨?_, hM10, hM21, hM12, hM01⟩
  intro i u v hi
  have hUV : (u, v) ∈ es.toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun x => x.2) hi)
  rw [hSetEq] at hUV; simp only [Finset.mem_insert, Finset.mem_singleton] at hUV
  refine ⟨hUV, ?_⟩
  have hMfind : (findT u v, u, v) ∈ l := list_find_mem_triple ⟨i, hi⟩
  obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp hMfind
  have hkEq : k1 = k2 := by
    have hE1 : es[k1]'(by simp [es, hk1]) = (u, v) := by simp [es, h1]
    have hE2 : es[k2]'(by simp [es, hk2]) = (u, v) := by simp [es, h2]
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNodup) (a₁ := ⟨k1, by simp [es, hk1]⟩) (a₂ := ⟨k2, by simp [es, hk2]⟩) (hE1.trans hE2.symm))
  subst hkEq; exact congrArg Prod.fst (h1.symm.trans h2)

lemma d3f0_cyc_dist_order {K p01 p12 p21 p10 : Nat} {dAt : Nat → Nat}
    (hKPos : 0 < K) (hp01 : p01 < K) (hp12 : p12 < K) (hp21 : p21 < K) (hp10 : p10 < K)
    (hne01_21 : p01 ≠ p21) (hne01_10 : p01 ≠ p10) (hne12_21 : p12 ≠ p21) (hne12_10 : p12 ≠ p10)
    (hStepEq : ∀ i < K, i ≠ p01 → i ≠ p12 → i ≠ p21 → i ≠ p10 → dAt ((i + K - 1) % K) = dAt i)
    (_hdP01 : dAt ((p01 + K - 1) % K) = 0)
    (hdC01 : dAt p01 = if p01 = p12 then 2 else 1)
    (hdP12 : p01 ≠ p12 → dAt ((p12 + K - 1) % K) = 1 ∧ dAt p12 = 2)
    (hdP21 : dAt ((p21 + K - 1) % K) = 2 ∧ dAt p21 = if p21 = p10 then 0 else 1)
    (hdP10 : p21 ≠ p10 → dAt ((p10 + K - 1) % K) = 1 ∧ dAt p10 = 0) :
    let d12 := (p12 + K - p01) % K
    let d21 := (p21 + K - p01) % K
    let d10 := (p10 + K - p01) % K
    d12 < d21 ∧ d21 ≤ d10 ∧ d10 < K ∧
    (∀ j < K, dAt ((p01 + j) % K) =
      if j < d12 then 1 else if j < d21 then 2 else if j < d10 then 1 else 0) := by
  intro d12 d21 d10
  have hModAdd (x : Nat) (hx : x < K) : (p01 + (x + K - p01) % K) % K = x := by
    rw [Nat.add_mod_mod]
    by_cases c : p01 ≤ x
    · rw [show p01 + (x + K - p01) = x + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [show p01 + (x + K - p01) = x + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hInj (j1 j2 : Nat) (h1 : j1 < K) (h2 : j2 < K) :
      (p01 + j1) % K = (p01 + j2) % K → j1 = j2 := by
    intro heq
    have hF (x : Nat) (hx : x < K) : ((p01 + x) % K + K - p01) % K = x := by
      by_cases c : p01 + x < K
      · rw [Nat.mod_eq_of_lt c, show p01 + x + K - p01 = x + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · have hLt : p01 + x - K < K := by omega
        rw [show p01 + x = (p01 + x - K) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hLt, show p01 + x - K + K - p01 = x by omega, Nat.mod_eq_of_lt hx]
    rw [← hF j1 h1, ← hF j2 h2, heq]
  have hD12Lt : d12 < K := Nat.mod_lt _ hKPos
  have hD21Lt : d21 < K := Nat.mod_lt _ hKPos
  have hD10Lt : d10 < K := Nat.mod_lt _ hKPos
  have hE12 : (p01 + d12) % K = p12 := hModAdd p12 hp12
  have hE21 : (p01 + d21) % K = p21 := hModAdd p21 hp21
  have hE10 : (p01 + d10) % K = p10 := hModAdd p10 hp10
  have h0_21 : 0 < d21 := Nat.pos_of_ne_zero fun hz => hne01_21 (by simpa [hz, Nat.mod_eq_of_lt hp01] using hE21)
  have h0_10 : 0 < d10 := Nat.pos_of_ne_zero fun hz => hne01_10 (by simpa [hz, Nat.mod_eq_of_lt hp01] using hE10)
  have h12_ne_21 : d12 ≠ d21 := fun h => hne12_21 (hE12.symm.trans (by rw [h, hE21]))
  have h12_ne_10 : d12 ≠ d10 := fun h => hne12_10 (hE12.symm.trans (by rw [h, hE10]))
  have hPrevAt (j : Nat) : ((p01 + (j + 1)) % K + K - 1) % K = (p01 + j) % K := by
    by_cases c : (p01 + (j + 1)) % K = 0
    · have : (p01 + j) % K = K - 1 := by
        have h1 : ((p01 + j) % K + 1) % K = 0 := by rwa [Nat.mod_add_mod, Nat.add_assoc]
        have h2 : (p01 + j) % K < K := Nat.mod_lt _ hKPos
        by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [c, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega), this]
    · have h1 : (p01 + (j + 1)) % K < K := Nat.mod_lt _ hKPos
      rw [show (p01 + (j + 1)) % K + K - 1 = ((p01 + (j + 1)) % K - 1) + K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (p01 + j) % K < K := Nat.mod_lt _ hKPos
      have h3 : ((p01 + j) % K + 1) % K = (p01 + (j + 1)) % K := by rw [Nat.mod_add_mod, Nat.add_assoc]
      by_cases c2 : (p01 + j) % K + 1 < K
      · rw [Nat.mod_eq_of_lt c2] at h3; omega
      · rw [show (p01 + j) % K + 1 = K by omega, Nat.mod_self] at h3; exact absurd h3.symm c
  have hConst (a b : Nat) (hab : a ≤ b) (hbK : b < K)
      (hNo : ∀ j, a < j → j ≤ b → j ≠ 0 ∧ j ≠ d12 ∧ j ≠ d21 ∧ j ≠ d10) :
      dAt ((p01 + b) % K) = dAt ((p01 + a) % K) := by
    induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ m ih =>
      by_cases c : a = m + 1
      · subst c; rfl
      · have hN := hNo (m + 1) (by omega) le_rfl
        have hNe (x d : Nat) (hd : d < K) (he : (p01 + d) % K = x) (hnd : m + 1 ≠ d) : (p01 + (m + 1)) % K ≠ x :=
          fun h => hnd (hInj (m + 1) d hbK hd (h.trans he.symm))
        have hS := hStepEq ((p01 + (m + 1)) % K) (Nat.mod_lt _ hKPos)
          (hNe p01 0 hKPos (by simp [Nat.mod_eq_of_lt hp01]) hN.1)
          (hNe p12 d12 hD12Lt hE12 hN.2.1)
          (hNe p21 d21 hD21Lt hE21 hN.2.2.1)
          (hNe p10 d10 hD10Lt hE10 hN.2.2.2)
        rw [hPrevAt m] at hS
        exact hS.symm.trans (ih (by omega) (by omega) fun j h1 h2 => hNo j h1 (by omega))
  have hD12_lt_D21_and_D10 : d12 < d21 ∧ d12 < d10 := by
    by_cases h01eq : p01 = p12
    · have hZ : d12 = 0 := by dsimp [d12]; rw [h01eq, show p12 + K - p12 = K by omega, Nat.mod_self]
      omega
    · have h0_12 : 0 < d12 := Nat.pos_of_ne_zero fun hz =>
        h01eq (show p01 = p12 by simpa [hz, Nat.mod_eq_of_lt hp01] using hE12)
      have hVal0 : dAt ((p01 + 0) % K) = 1 := by simp [Nat.mod_eq_of_lt hp01, hdC01, h01eq]
      by_contra hNot
      have hMinLt : min d21 d10 < d12 := by omega
      have hC := hConst 0 (min d21 d10 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
      have hPrevM : dAt (((p01 + min d21 d10) % K + K - 1) % K) = 1 := by
        rw [show min d21 d10 = (min d21 d10 - 1) + 1 by omega, hPrevAt, hC, hVal0]
      by_cases hM21 : min d21 d10 = d21
      · rw [hM21, hE21, hdP21.1] at hPrevM; omega
      · have hM10 : min d21 d10 = d10 := by omega
        have hNe21_10 : p21 ≠ p10 := fun h => by
          have : d21 = d10 := by dsimp [d21, d10]; rw [h]
          omega
        have hVal10 : dAt ((p01 + d10) % K) = 0 := by rw [hE10]; exact (hdP10 hNe21_10).2
        have hNext := min d12 d21
        have hC2 := hConst d10 (min d12 d21 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
        have hPrevN : dAt (((p01 + min d12 d21) % K + K - 1) % K) = 0 := by
          rw [show min d12 d21 = (min d12 d21 - 1) + 1 by omega, hPrevAt, hC2, hVal10]
        by_cases hN12 : min d12 d21 = d12
        · rw [hN12, hE12, (hdP12 h01eq).1] at hPrevN; omega
        · have : min d12 d21 = d21 := by omega
          rw [this, hE21, hdP21.1] at hPrevN; omega
  have hD12_lt_D21 := hD12_lt_D21_and_D10.1
  have hD12_lt_D10 := hD12_lt_D21_and_D10.2
  have hD21_le_D10 : d21 ≤ d10 := by
    by_cases h21eq : p21 = p10
    · have : d21 = d10 := by dsimp [d21, d10]; rw [h21eq]
      omega
    · by_contra hGt
      have hLt : d12 < d10 ∧ d10 < d21 := by omega
      have hVal12 : dAt ((p01 + d12) % K) = 2 := by
        rw [hE12]; by_cases h01eq : p01 = p12
        · rw [← h01eq, hdC01, ite_eq_left h01eq]
        · exact (hdP12 h01eq).2
      have hC := hConst d12 (d10 - 1) (by omega) (by omega) (fun j h1 h2 => by omega)
      have hPrev10 : dAt ((p10 + K - 1) % K) = 2 := by
        rw [← hE10, show d10 = (d10 - 1) + 1 by omega, hPrevAt, hC, hVal12]
      rw [(hdP10 h21eq).1] at hPrev10; omega
  refine ⟨hD12_lt_D21, hD21_le_D10, hD10Lt, fun j hj => ?_⟩
  by_cases c1 : j < d12
  · rw [ite_eq_left c1]
    have h01ne : p01 ≠ p12 := fun h => by
      have : d12 = 0 := by dsimp [d12]; rw [h, show p12 + K - p12 = K by omega, Nat.mod_self]
      omega
    rw [hConst 0 j (by omega) hj (fun x h1 h2 => by omega)]
    simp [Nat.mod_eq_of_lt hp01, hdC01, h01ne]
  · rw [ite_eq_right c1]
    by_cases c2 : j < d21
    · rw [ite_eq_left c2]
      rw [hConst d12 j (by omega) hj (fun x h1 h2 => by omega), hE12]
      by_cases h01eq : p01 = p12
      · rw [← h01eq, hdC01, ite_eq_left h01eq]
      · exact (hdP12 h01eq).2
    · rw [ite_eq_right c2]
      by_cases c3 : j < d10
      · rw [ite_eq_left c3]
        have h21ne : p21 ≠ p10 := fun h => by
          have : d21 = d10 := by dsimp [d21, d10]; rw [h]
          omega
        rw [hConst d21 j (by omega) hj (fun x h1 h2 => by omega), hE21, hdP21.2, ite_eq_right h21ne]
      · rw [ite_eq_right c3]
        rw [hConst d10 j (by omega) hj (fun x h1 h2 => by omega), hE10]
        by_cases h21eq : p21 = p10
        · rw [← h21eq, hdP21.2, ite_eq_left h21eq]
        · exact (hdP10 h21eq).2

set_option maxHeartbeats 4000000 in
/-- **Universal `d = 3, cSS = 0, f = 0` (`P_3`) Core Alignment** covering all `141/141`
`d=3, cSS=0, ddd=0` bundle-sid pairs in `DPPart00..07` (`55=18`, `544=59`, `4444=64`).
**unconditional** on `55`, `544`, and short-arc `4444`; requires only the exact
necessary-and-sufficient `hDssMid` guard when `isBothLong4444 sk = true`. -/
noncomputable def d3_f0_coreAlign_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hF0 : checkD3F0General sk = true)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList)
    (hDssMid : isBothLong4444 sk = true →
      ∀ i : Fin sk.K, sk.dssDeep.getD i.val 0 = 1 →
        ∀ (f : D.Face) (z : Fin D.m), f ∈ dssFaces D → z ∈ DeepSites D →
          cRing D hT ha0 hK sh i ∈ f.val →
          cRing D hT ha0 hK sh ⟨(i.val + 1) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ ∈ f.val →
          z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D z = 2) :
    SkelS3CoreAlign D hT ha0 sk hK sh hWF := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  set hS := sk.hShell.toList
  set sddFlat := (List.range sk.K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (i, du, dv)
  have hF0' := hF0
  unfold checkD3F0General at hF0'
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hF0'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSkD, hCSS0⟩, hKpE⟩, hEars0⟩, hDDD0⟩, hI2f⟩, hH345All⟩, hRowSzAll⟩, hFlatLen⟩, hRowRuleAll⟩,
    ⟨⟨⟨hHas01, hHas10⟩, hHas12⟩, hHas21⟩⟩ := hF0'
  have hPermU := d3f0_sdd_perm_unique hFlatLen hHas01 hHas10 hHas12 hHas21
  let findT (u v : Nat) := (sddFlat.find? fun x => x.2.1 == u && x.2.2 == v).elim 0 (·.1)
  let p01 := findT 1 0
  let p12 := findT 2 1
  let p21 := findT 1 2
  let p10 := findT 0 1
  have hM10 : (p01, 1, 0) ∈ sddFlat := hPermU.2.1
  have hM21 : (p12, 2, 1) ∈ sddFlat := hPermU.2.2.1
  have hM12 : (p21, 1, 2) ∈ sddFlat := hPermU.2.2.2.1
  have hM01 : (p10, 0, 1) ∈ sddFlat := hPermU.2.2.2.2
  have hMemFlat (i u v : Nat) :
      (i, u, v) ∈ sddFlat ↔
        i < sk.K ∧ (u, v) ∈ (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (du, dv) := by
    simp only [sddFlat, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i', hi', ⟨a, b, c, d, e⟩, hm, he⟩
      cases he; exact ⟨hi', ⟨(a, b, c, d, e), hm, rfl⟩⟩
    · rintro ⟨hi, ⟨a, b, c, d, e⟩, hm, he⟩
      cases he; exact ⟨i, hi, (a, b, c, d, e), hm, rfl⟩
  have hp01Lt : p01 < sk.K := ((hMemFlat p01 1 0).mp hM10).1
  have hp12Lt : p12 < sk.K := ((hMemFlat p12 2 1).mp hM21).1
  have hp21Lt : p21 < sk.K := ((hMemFlat p21 1 2).mp hM12).1
  have hp10Lt : p10 < sk.K := ((hMemFlat p10 0 1).mp hM01).1
  have hRowIff (i : Nat) (hi : i < sk.K) (u v : Nat) :
      (u, v) ∈ (sk.sddEdgeNbrs.getD i #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) →
      ((u, v) = (0, 1) ∨ (u, v) = (1, 0) ∨ (u, v) = (1, 2) ∨ (u, v) = (2, 1)) ∧ i = findT u v :=
    fun h => (hPermU.1 i u v ((hMemFlat i u v).mpr ⟨hi, h⟩))
  have hH345 (i : Nat) (hi : i < sk.K) : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 ∨ hS.getD i 0 = 5 := by
    have hL : i < hS.length := by simp [hS, P.hHSz, hi]
    have h := List.all_eq_true.mp hH345All _ (List.getElem_mem hL)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have h' : hS.getD i 0 = 3 ∨ hS.getD i 0 = 4 ∨ hS.getD i 0 = 5 := by
      have hh : (hS[i]'hL = 3 ∨ hS[i]'hL = 4) ∨ hS[i]'hL = 5 := h
      rw [show hS.getD i 0 = hS[i]'hL by simp [List.getD, hL]]
      exact hh.elim (fun h12 => h12.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3))
    exact h'
  have hRowSz (i : Nat) (hi : i < sk.K) : (sk.sddEdgeNbrs.getD i #[]).size = hS.getD i 0 - 3 := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp hRowSzAll i (List.mem_range.mpr hi)
  have hRule (i : Nat) (hi : i < sk.K) :
      (let row := (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) => (du, dv)
       let dPrev := sk.dssDeep.getD ((i + sk.K - 1) % sk.K) 0
       let dCur := sk.dssDeep.getD i 0
       match hS.getD i 0 with
       | 3 => (dPrev == dCur) && row.isEmpty
       | 4 => (dPrev != dCur) && (row == [(dCur, dPrev)])
       | 5 => (dPrev != dCur) && (dPrev != 1) && (dCur != 1) && (row == [(1, dPrev), (dCur, 1)])
       | _ => false) = true :=
    List.all_eq_true.mp hRowRuleAll i (List.mem_range.mpr hi)
  -- Unpack per-vertex transition rules for `p01, p12, p21, p10` and `hS = 3` sites
  have hRow10 := ((hMemFlat p01 1 0).mp hM10).2
  have hRow21 := ((hMemFlat p12 2 1).mp hM21).2
  have hRow12 := ((hMemFlat p21 1 2).mp hM12).2
  have hRow01 := ((hMemFlat p10 0 1).mp hM01).2
  have hAt3 (i : Nat) (hi : i < sk.K) (h1 : i ≠ p01) (h2 : i ≠ p12) (h3 : i ≠ p21) (h4 : i ≠ p10) :
      hS.getD i 0 = 3 ∧ sk.dssDeep.getD ((i + sk.K - 1) % sk.K) 0 = sk.dssDeep.getD i 0 ∧
      (sk.sddEdgeNbrs.getD i #[]).size = 0 := by
    have hR := hRule i hi; dsimp only at hR
    rcases hH345 i hi with h3v | h4v | h5v
    · rw [h3v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      exact ⟨h3v, hR.1, by rw [hRowSz i hi, h3v]⟩
    · rw [h4v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hm : (sk.dssDeep.getD i 0, sk.dssDeep.getD ((i + sk.K - 1) % sk.K) 0) ∈
          (sk.sddEdgeNbrs.getD i #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by rw [hR.2]; simp
      obtain ⟨hUV, hiEq⟩ := hRowIff i hi _ _ hm
      rcases hUV with h | h | h | h <;> (
        simp only [Prod.mk.injEq] at h
        have hEq' := h.1 ▸ h.2 ▸ hiEq
        first | exact absurd hEq' h1 | exact absurd hEq' h2 | exact absurd hEq' h3 | exact absurd hEq' h4)
    · rw [h5v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hm : (1, sk.dssDeep.getD ((i + sk.K - 1) % sk.K) 0) ∈
          (sk.sddEdgeNbrs.getD i #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by rw [hR.2]; simp
      obtain ⟨hUV, hiEq⟩ := hRowIff i hi _ _ hm
      rcases hUV with h | h | h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · have hE := (Prod.mk.inj h).2; rw [hE] at hiEq; exact absurd hiEq h1
      · have hE := (Prod.mk.inj h).2; rw [hE] at hiEq; exact absurd hiEq h3
      · exact absurd (Prod.mk.inj h).1 (by decide)
  have hAtP01 :
      sk.dssDeep.getD ((p01 + sk.K - 1) % sk.K) 0 = 0 ∧
      sk.dssDeep.getD p01 0 = (if p01 = p12 then 2 else 1) ∧
      hS.getD p01 0 = (if p01 = p12 then 5 else 4) ∧
      ((sk.sddEdgeNbrs.getD p01 #[]).toList.map fun (du, dv, _, _, _) => (du, dv)) =
        (if p01 = p12 then [(1, 0), (2, 1)] else [(1, 0)]) ∧
      p01 ≠ p21 ∧ p01 ≠ p10 := by
    have hR := hRule p01 hp01Lt; dsimp only at hR
    rcases hH345 p01 hp01Lt with h3v | h4v | h5v
    · rw [h3v] at hR; simp only [Bool.and_eq_true, List.isEmpty_iff] at hR
      rw [hR.2] at hRow10; cases hRow10
    · rw [h4v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hEq1 : (1, 0) = (sk.dssDeep.getD p01 0, sk.dssDeep.getD ((p01 + sk.K - 1) % sk.K) 0) := by
        rw [hR.2] at hRow10; simpa using hRow10
      have ⟨hCur, hPrv⟩ := Prod.mk.inj hEq1
      have hNe12 : p01 ≠ p12 := fun he => by
        rw [← he, hR.2] at hRow21; simp only [List.mem_singleton, Prod.mk.injEq] at hRow21; rw [← hCur] at hRow21; exact absurd hRow21.1 (by decide)
      have hNe21 : p01 ≠ p21 := fun he => by
        rw [← he, hR.2] at hRow12; simp only [List.mem_singleton, Prod.mk.injEq] at hRow12; rw [← hPrv] at hRow12; exact absurd hRow12.2 (by decide)
      have hNe10 : p01 ≠ p10 := fun he => by
        rw [← he, hR.2] at hRow01; simp only [List.mem_singleton, Prod.mk.injEq] at hRow01; rw [← hCur] at hRow01; exact absurd hRow01.1 (by decide)
      exact ⟨hPrv.symm, by rw [ite_eq_right hNe12, hCur.symm], by rw [ite_eq_right hNe12, h4v],
        by rw [ite_eq_right hNe12, hR.2, ← hCur, ← hPrv], hNe21, hNe10⟩
    · rw [h5v] at hR; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hR
      rw [hR.2] at hRow10; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow10
      have hPrv : sk.dssDeep.getD ((p01 + sk.K - 1) % sk.K) 0 = 0 := by
        rcases hRow10 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.symm
        · exact absurd h.symm hR.1.2
      have hCur : sk.dssDeep.getD p01 0 = 2 := by
        have hM' : (sk.dssDeep.getD p01 0, 1) ∈ (sk.sddEdgeNbrs.getD p01 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by
          rw [hR.2]; simp
        obtain ⟨hUV, _⟩ := hRowIff p01 hp01Lt _ _ hM'
        rcases hUV with h | h | h | h
        · exact absurd (hPrv.trans (Prod.mk.inj h).1.symm) hR.1.1.1
        · exact absurd (Prod.mk.inj h).2 (by decide)
        · exact absurd (Prod.mk.inj h).2 (by decide)
        · exact (Prod.mk.inj h).1
      have hEq12 : p01 = p12 := by
        have hM' : (2, 1) ∈ (sk.sddEdgeNbrs.getD p01 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by
          rw [hR.2, hPrv, hCur]; simp
        exact (hRowIff p01 hp01Lt 2 1 hM').2
      have hNe21 : p01 ≠ p21 := fun he => by
        rw [← he, hR.2, hPrv, hCur] at hRow12; simp at hRow12
      have hNe10 : p01 ≠ p10 := fun he => by
        rw [← he, hR.2, hPrv, hCur] at hRow01; simp at hRow01
      exact ⟨hPrv, by rw [ite_eq_left hEq12, hCur], by rw [ite_eq_left hEq12, h5v],
        by rw [ite_eq_left hEq12, hR.2, hPrv, hCur], hNe21, hNe10⟩
  have hAtP12 (hNe : p01 ≠ p12) :
      sk.dssDeep.getD ((p12 + sk.K - 1) % sk.K) 0 = 1 ∧ sk.dssDeep.getD p12 0 = 2 ∧
      hS.getD p12 0 = 4 ∧
      ((sk.sddEdgeNbrs.getD p12 #[]).toList.map fun (du, dv, _, _, _) => (du, dv)) = [(2, 1)] ∧
      p12 ≠ p21 ∧ p12 ≠ p10 := by
    have hR := hRule p12 hp12Lt; dsimp only at hR
    rcases hH345 p12 hp12Lt with h3v | h4v | h5v
    · rw [h3v] at hR; simp only [Bool.and_eq_true, List.isEmpty_iff] at hR
      rw [hR.2] at hRow21; cases hRow21
    · rw [h4v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hEq1 : (2, 1) = (sk.dssDeep.getD p12 0, sk.dssDeep.getD ((p12 + sk.K - 1) % sk.K) 0) := by
        rw [hR.2] at hRow21; simpa using hRow21
      have ⟨hCur, hPrv⟩ := Prod.mk.inj hEq1
      have hNe21 : p12 ≠ p21 := fun he => by
        rw [← he, hR.2] at hRow12; simp only [List.mem_singleton, Prod.mk.injEq] at hRow12; rw [← hCur] at hRow12; exact absurd hRow12.1 (by decide)
      have hNe10 : p12 ≠ p10 := fun he => by
        rw [← he, hR.2] at hRow01; simp only [List.mem_singleton, Prod.mk.injEq] at hRow01; rw [← hCur] at hRow01; exact absurd hRow01.1 (by decide)
      exact ⟨hPrv.symm, hCur.symm, h4v, by rw [hR.2, ← hCur, ← hPrv], hNe21, hNe10⟩
    · rw [h5v] at hR; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hR
      rw [hR.2] at hRow21; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow21
      rcases hRow21 with ⟨h, _⟩ | ⟨hC, _⟩
      · exact absurd h (by decide)
      · have hM' : (1, sk.dssDeep.getD ((p12 + sk.K - 1) % sk.K) 0) ∈
            (sk.sddEdgeNbrs.getD p12 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by rw [hR.2]; simp
        obtain ⟨hUV, hpEq⟩ := hRowIff p12 hp12Lt _ _ hM'
        rcases hUV with h | h | h | h
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · have hPrv0 := (Prod.mk.inj h).2; rw [hPrv0] at hpEq; exact absurd hpEq.symm hNe
        · have hPrv2 := (Prod.mk.inj h).2; exact absurd (hPrv2.trans hC) hR.1.1.1
        · exact absurd (Prod.mk.inj h).1 (by decide)
  have hAtP21 :
      sk.dssDeep.getD ((p21 + sk.K - 1) % sk.K) 0 = 2 ∧
      sk.dssDeep.getD p21 0 = (if p21 = p10 then 0 else 1) ∧
      hS.getD p21 0 = (if p21 = p10 then 5 else 4) ∧
      ((sk.sddEdgeNbrs.getD p21 #[]).toList.map fun (du, dv, _, _, _) => (du, dv)) =
        (if p21 = p10 then [(1, 2), (0, 1)] else [(1, 2)]) := by
    have hR := hRule p21 hp21Lt; dsimp only at hR
    rcases hH345 p21 hp21Lt with h3v | h4v | h5v
    · rw [h3v] at hR; simp only [Bool.and_eq_true, List.isEmpty_iff] at hR
      rw [hR.2] at hRow12; cases hRow12
    · rw [h4v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hEq1 : (1, 2) = (sk.dssDeep.getD p21 0, sk.dssDeep.getD ((p21 + sk.K - 1) % sk.K) 0) := by
        rw [hR.2] at hRow12; simpa using hRow12
      have ⟨hCur, hPrv⟩ := Prod.mk.inj hEq1
      have hNe10 : p21 ≠ p10 := fun he => by
        rw [← he, hR.2] at hRow01; simp only [List.mem_singleton, Prod.mk.injEq] at hRow01; rw [← hCur] at hRow01; exact absurd hRow01.1 (by decide)
      exact ⟨hPrv.symm, by rw [ite_eq_right hNe10, hCur.symm], by rw [ite_eq_right hNe10, h4v],
        by rw [ite_eq_right hNe10, hR.2, ← hCur, ← hPrv]⟩
    · rw [h5v] at hR; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hR
      rw [hR.2] at hRow12; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow12
      have hPrv : sk.dssDeep.getD ((p21 + sk.K - 1) % sk.K) 0 = 2 := by
        rcases hRow12 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.symm
        · exact absurd h.symm hR.1.2
      have hCur : sk.dssDeep.getD p21 0 = 0 := by
        have hM' : (sk.dssDeep.getD p21 0, 1) ∈ (sk.sddEdgeNbrs.getD p21 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by
          rw [hR.2]; simp
        obtain ⟨hUV, _⟩ := hRowIff p21 hp21Lt _ _ hM'
        rcases hUV with h | h | h | h
        · exact (Prod.mk.inj h).1
        · exact absurd (Prod.mk.inj h).2 (by decide)
        · exact absurd (Prod.mk.inj h).2 (by decide)
        · exact absurd (hPrv.trans (Prod.mk.inj h).1.symm) hR.1.1.1
      have hEq10 : p21 = p10 := by
        have hM' : (0, 1) ∈ (sk.sddEdgeNbrs.getD p21 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by
          rw [hR.2, hPrv, hCur]; simp
        exact (hRowIff p21 hp21Lt 0 1 hM').2
      exact ⟨hPrv, by rw [ite_eq_left hEq10, hCur], by rw [ite_eq_left hEq10, h5v],
        by rw [ite_eq_left hEq10, hR.2, hPrv, hCur]⟩
  have hAtP10 (hNe : p21 ≠ p10) :
      sk.dssDeep.getD ((p10 + sk.K - 1) % sk.K) 0 = 1 ∧ sk.dssDeep.getD p10 0 = 0 ∧
      hS.getD p10 0 = 4 ∧
      ((sk.sddEdgeNbrs.getD p10 #[]).toList.map fun (du, dv, _, _, _) => (du, dv)) = [(0, 1)] := by
    have hR := hRule p10 hp10Lt; dsimp only at hR
    rcases hH345 p10 hp10Lt with h3v | h4v | h5v
    · rw [h3v] at hR; simp only [Bool.and_eq_true, List.isEmpty_iff] at hR
      rw [hR.2] at hRow01; cases hRow01
    · rw [h4v] at hR; simp only [Bool.and_eq_true, beq_iff_eq] at hR
      have hEq1 : (0, 1) = (sk.dssDeep.getD p10 0, sk.dssDeep.getD ((p10 + sk.K - 1) % sk.K) 0) := by
        rw [hR.2] at hRow01; simpa using hRow01
      have ⟨hCur, hPrv⟩ := Prod.mk.inj hEq1
      exact ⟨hPrv.symm, hCur.symm, h4v, by rw [hR.2, ← hCur, ← hPrv]⟩
    · rw [h5v] at hR; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hR
      rw [hR.2] at hRow01; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow01
      rcases hRow01 with ⟨h, _⟩ | ⟨hC, _⟩
      · exact absurd h (by decide)
      · have hM' : (1, sk.dssDeep.getD ((p10 + sk.K - 1) % sk.K) 0) ∈
            (sk.sddEdgeNbrs.getD p10 #[]).toList.map (fun (du, dv, _, _, _) => (du, dv)) := by rw [hR.2]; simp
        obtain ⟨hUV, hpEq⟩ := hRowIff p10 hp10Lt _ _ hM'
        rcases hUV with h | h | h | h
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · have hPrv0 := (Prod.mk.inj h).2; exact absurd (hPrv0.trans hC) hR.1.1.1
        · have hPrv2 := (Prod.mk.inj h).2; rw [hPrv2] at hpEq; exact absurd hpEq.symm hNe
        · exact absurd (Prod.mk.inj h).1 (by decide)
  have hNe12_21 : p12 ≠ p21 := by
    by_cases h01eq : p01 = p12
    · rw [← h01eq]; exact hAtP01.2.2.2.2.1
    · exact (hAtP12 h01eq).2.2.2.2.1
  have hNe12_10 : p12 ≠ p10 := by
    by_cases h01eq : p01 = p12
    · rw [← h01eq]; exact hAtP01.2.2.2.2.2
    · exact (hAtP12 h01eq).2.2.2.2.2
  have hOrd := d3f0_cyc_dist_order (dAt := fun i => sk.dssDeep.getD i 0)
    hKPos hp01Lt hp12Lt hp21Lt hp10Lt
    hAtP01.2.2.2.2.1 hAtP01.2.2.2.2.2 hNe12_21 hNe12_10
    (fun i hi h1 h2 h3 h4 => (hAt3 i hi h1 h2 h3 h4).2.1)
    hAtP01.1 hAtP01.2.1
    (fun hne => ⟨(hAtP12 hne).1, (hAtP12 hne).2.1⟩)
    ⟨hAtP21.1, hAtP21.2.1⟩
    (fun hne => ⟨(hAtP10 hne).1, (hAtP10 hne).2.1⟩)
  set d12 := (p12 + sk.K - p01) % sk.K
  set d21 := (p21 + sk.K - p01) % sk.K
  set d10 := (p10 + sk.K - p01) % sk.K
  obtain ⟨hD12_lt_D21, hD21_le_D10, hD10_lt_K, hDssForm⟩ := hOrd
  have hD12_eq0_iff : d12 = 0 ↔ p01 = p12 := by
    constructor
    · intro h0
      have hM : (p01 + d12) % sk.K = p12 := by
        dsimp [d12]; rw [Nat.add_mod_mod, show p01 + (p12 + sk.K - p01) = p12 + sk.K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp12Lt]
      simpa [h0, Nat.mod_eq_of_lt hp01Lt] using hM
    · intro he; dsimp [d12]; rw [he, show p12 + sk.K - p12 = sk.K by omega, Nat.mod_self]
  have hD21_eq_D10_iff : d21 = d10 ↔ p21 = p10 := by
    constructor
    · intro he
      have hM (x : Nat) (hx : x < sk.K) : (p01 + (x + sk.K - p01) % sk.K) % sk.K = x := by
        rw [Nat.add_mod_mod, show p01 + (x + sk.K - p01) = x + sk.K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [← hM p21 hp21Lt, ← hM p10 hp10Lt]; exact congrArg (fun d => (p01 + d) % sk.K) he
    · intro he; dsimp [d21, d10]; rw [he]
  -- Extract deep-ring cycle `C` and star data `st`
  have hProp := deepRing_clean_props D hT ha0 hm30 hPureEmpty hClean hK
  let C := hProp.choose
  have hC := hProp.choose_spec
  have hCLen : C.length = sk.K := hC.choose
  let st := hC.choose_spec.choose
  let s0 := hC.choose_spec.choose_spec.choose
  obtain ⟨hDSImg, hNext, hPrevC, hCShell, hVRL, hShRing, hIntDeg, hSumDds, hEuler, _⟩ := hC.choose_spec.choose_spec.choose_spec
  let idxC (i : Nat) : Fin C.length := ⟨(s0 + sh + i) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hModC (a : Nat) : a % C.length = a % sk.K := congrArg (a % ·) hCLen
  have hIdxMod (i : Nat) : idxC (i % sk.K) = idxC i := Fin.ext (by dsimp [idxC]; rw [hModC, Nat.add_mod_mod, ← hModC])
  have hIdxInv (x : Nat) (hx : x < sk.K) : ((s0 + sh + x) % sk.K + sk.K - (s0 + sh) % sk.K) % sk.K = x := by
    have hS : (s0 + sh) % sk.K < sk.K := Nat.mod_lt _ hKPos
    rw [show (s0 + sh + x) % sk.K = ((s0 + sh) % sk.K + x) % sk.K by rw [Nat.mod_add_mod]]
    by_cases c : (s0 + sh) % sk.K + x < sk.K
    · rw [Nat.mod_eq_of_lt c, show (s0 + sh) % sk.K + x + sk.K - (s0 + sh) % sk.K = x + sk.K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hLt : (s0 + sh) % sk.K + x - sk.K < sk.K := by omega
      rw [show (s0 + sh) % sk.K + x = ((s0 + sh) % sk.K + x - sk.K) + sk.K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hLt,
        show (s0 + sh) % sk.K + x - sk.K + sk.K - (s0 + sh) % sk.K = x by omega, Nat.mod_eq_of_lt hx]
  have hIdxFwd (x : Nat) (hx : x < sk.K) : (s0 + sh + (x + sk.K - (s0 + sh) % sk.K) % sk.K) % sk.K = x := by
    have hS : (s0 + sh) % sk.K < sk.K := Nat.mod_lt _ hKPos
    rw [Nat.add_mod_mod, show s0 + sh + (x + sk.K - (s0 + sh) % sk.K) =
        x + sk.K + sk.K * ((s0 + sh) / sk.K) by have := Nat.div_add_mod (s0 + sh) sk.K; omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hIdxInj (i1 i2 : Nat) (h1 : i1 < sk.K) (h2 : i2 < sk.K) : idxC i1 = idxC i2 → i1 = i2 := by
    intro he; have hv := congrArg Fin.val he; dsimp [idxC] at hv; rw [hModC, hModC] at hv
    rw [← hIdxInv i1 h1, ← hIdxInv i2 h2, hv]
  have hDdsLen (i : Nat) (hi : i < sk.K) : (st (idxC i)).ddsF.length = hS.getD i 0 - 3 := by
    have hd := hShell_getD_eq_degAt D hT ha0 hK sh hCLen st s0 hShRing hIntDeg i hi
    rw [hHShell] at hd; change 3 + (st (idxC i)).ddsF.length = hS.getD i 0 at hd; omega
  have hDdsLenZero (i : Nat) (hi : i < sk.K) (h1 : i ≠ p01) (h2 : i ≠ p12) (h3 : i ≠ p21) (h4 : i ≠ p10) :
      (st (idxC i)).ddsF.length = 0 := by rw [hDdsLen i hi, (hAt3 i hi h1 h2 h3 h4).1]
  have hDdsTotal : (ddsFaces D).card = 4 := by
    rw [← hSumDds]
    have hBij : ∑ i : Fin C.length, (st i).ddsF.length =
        ∑ i ∈ Finset.range sk.K, (st (idxC i)).ddsF.length := by
      refine Finset.sum_bij (fun i _ => (i.val + sk.K - (s0 + sh) % sk.K) % sk.K) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hKPos)
      · intro i1 _ i2 _ heq
        exact Fin.ext (by rw [← hIdxFwd i1.val (Nat.lt_of_lt_of_eq i1.isLt hCLen),
          ← hIdxFwd i2.val (Nat.lt_of_lt_of_eq i2.isLt hCLen), heq])
      · intro j hj; refine ⟨idxC j, Finset.mem_univ _, ?_⟩
        change ((s0 + sh + j) % C.length + sk.K - (s0 + sh) % sk.K) % sk.K = j
        rw [hModC]; exact hIdxInv j (Finset.mem_range.mp hj)
      · intro i _; exact congrArg (fun x => (st x).ddsF.length) (Fin.ext (by
          change i.val = (s0 + sh + (i.val + sk.K - (s0 + sh) % sk.K) % sk.K) % C.length
          rw [hModC]; exact (hIdxFwd i.val (Nat.lt_of_lt_of_eq i.isLt hCLen)).symm))
    rw [hBij]
    have hEqSum : ∑ i ∈ Finset.range sk.K, (st (idxC i)).ddsF.length =
        ((List.range sk.K).map fun i => (sk.sddEdgeNbrs.getD i #[]).size).sum := by
      rw [list_sum_range_eq_finset_sum]
      refine Finset.sum_congr rfl fun i hi => by rw [hDdsLen i (Finset.mem_range.mp hi), hRowSz i (Finset.mem_range.mp hi)]
    rw [hEqSum]
    have hFlatLenEq : sddFlat.length = ((List.range sk.K).map fun i => (sk.sddEdgeNbrs.getD i #[]).size).sum := by
      simp [sddFlat, List.length_flatMap]
    rw [← hFlatLenEq, hFlatLen]
  have hDDDEmpty : (dddFaces D).card = 0 := by omega
  -- Helper to extract the 1 or 2 `dds` faces at `p01/p12` and `p21/p10`
  have hArcRun (a len : Nat) (hMid : ∀ j, 0 < j → j < len →
      (p01 + (a + j)) % sk.K ≠ p01 ∧ (p01 + (a + j)) % sk.K ≠ p12 ∧
      (p01 + (a + j)) % sk.K ≠ p21 ∧ (p01 + (a + j)) % sk.K ≠ p10) :
      ∀ j ≤ len,
        (if j < len then
          (st (idxC ((p01 + (a + j)) % sk.K))).vR = (st (idxC ((p01 + a) % sk.K))).vR else True) ∧
        (if 0 < j then
          (st (idxC ((p01 + (a + j)) % sk.K))).vL = (st (idxC ((p01 + a) % sk.K))).vR else True) := by
    have hR := ring_run_const_o hCLen hKPos hVRL (s0 + sh) ((p01 + a) % sk.K) len fun j h1 h2 => by
      have hM : ((p01 + a) % sk.K + j) % sk.K = (p01 + (a + j)) % sk.K := by rw [Nat.mod_add_mod, Nat.add_assoc]
      have hId : (⟨(s0 + sh + ((p01 + a) % sk.K + j) % sk.K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) =
          idxC ((p01 + (a + j)) % sk.K) := Fin.ext (by
            change (s0 + sh + ((p01 + a) % sk.K + j) % sk.K) % C.length = (s0 + sh + (p01 + (a + j)) % sk.K) % C.length
            rw [hModC, hModC, Nat.add_mod_mod, Nat.add_mod_mod,
                Nat.add_mod (s0 + sh) ((p01 + a) % sk.K + j), Nat.add_mod ((p01 + a) % sk.K) j,
                Nat.mod_mod, ← Nat.add_mod (p01 + a) j, ← Nat.add_mod (s0 + sh), Nat.add_assoc p01 a j])
      rw [hId]; obtain ⟨ha, hb, hc, hd⟩ := hMid j h1 h2
      exact hDdsLenZero _ (Nat.mod_lt _ hKPos) ha hb hc hd
    intro j hj
    have hRj := hR j hj
    have hIdJ : (⟨(s0 + sh + ((p01 + a) % sk.K + j) % sk.K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) =
        idxC ((p01 + (a + j)) % sk.K) := Fin.ext (by
          change (s0 + sh + ((p01 + a) % sk.K + j) % sk.K) % C.length = (s0 + sh + (p01 + (a + j)) % sk.K) % C.length
          rw [hModC, hModC, Nat.add_mod_mod, Nat.add_mod_mod,
              Nat.add_mod (s0 + sh) ((p01 + a) % sk.K + j), Nat.add_mod ((p01 + a) % sk.K) j,
              Nat.mod_mod, ← Nat.add_mod (p01 + a) j, ← Nat.add_mod (s0 + sh), Nat.add_assoc p01 a j])
    have hId0 : (⟨(s0 + sh + (p01 + a) % sk.K % sk.K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) =
        idxC ((p01 + a) % sk.K) := Fin.ext (by dsimp [idxC]; rw [Nat.mod_mod])
    refine ⟨?_, ?_⟩
    · by_cases hjl : j < len
      · have h1 := hRj.1; rw [ite_eq_left hjl] at h1 ⊢
        exact (congrArg (fun x => (st x).vR) hIdJ.symm).trans (h1.trans (congrArg (fun x => (st x).vR) hId0))
      · simp [hjl]
    · by_cases hj0 : 0 < j
      · have h2 := hRj.2; rw [ite_eq_left hj0] at h2 ⊢
        exact (congrArg (fun x => (st x).vL) hIdJ.symm).trans (h2.trans (congrArg (fun x => (st x).vR) hId0))
      · simp [hj0]
  have hModOf (x d : Nat) (hx : x < sk.K) (hd : d = (x + sk.K - p01) % sk.K) : (p01 + d) % sk.K = x := by
    rw [hd, Nat.add_mod_mod, show p01 + (x + sk.K - p01) = x + sk.K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hModP01 (z : Nat) (hz : z < sk.K) : ((p01 + z) % sk.K + sk.K - p01) % sk.K = z := by
    by_cases c : p01 + z < sk.K
    · rw [Nat.mod_eq_of_lt c, show p01 + z + sk.K - p01 = z + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    · have hLt : p01 + z - sk.K < sk.K := by omega
      rw [show p01 + z = (p01 + z - sk.K) + sk.K by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hLt, show p01 + z - sk.K + sk.K - p01 = z by omega, Nat.mod_eq_of_lt hz]
  have hNoIn (a b j : Nat) (h1 : a < j) (h2 : j < b) (hbK : b ≤ sk.K)
      (hN : ∀ x ∈ ({0, d12, d21, d10} : Finset Nat), ¬ (a < x ∧ x < b)) :
      (p01 + j) % sk.K ≠ p01 ∧ (p01 + j) % sk.K ≠ p12 ∧
      (p01 + j) % sk.K ≠ p21 ∧ (p01 + j) % sk.K ≠ p10 := by
    have hInj' (y : Nat) (hy : y < sk.K) (hE : (p01 + y) % sk.K = (p01 + j) % sk.K) : y = j := by
      rw [← hModP01 y hy, ← hModP01 j (by omega), hE]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e; have := hInj' 0 hKPos (by simpa [Nat.mod_eq_of_lt hp01Lt] using e.symm); omega
    · intro e; have := hInj' d12 (Nat.mod_lt _ hKPos) ((hModOf p12 d12 hp12Lt rfl).trans e.symm)
      exact hN d12 (by simp) ⟨by omega, by omega⟩
    · intro e; have := hInj' d21 (Nat.mod_lt _ hKPos) ((hModOf p21 d21 hp21Lt rfl).trans e.symm)
      exact hN d21 (by simp) ⟨by omega, by omega⟩
    · intro e; have := hInj' d10 (Nat.mod_lt _ hKPos) ((hModOf p10 d10 hp10Lt rfl).trans e.symm)
      exact hN d10 (by simp) ⟨by omega, by omega⟩
  -- Arc `[p10, p01 + K)` gives `w0` and `(st (idxC p01)).vL = w0`
  have hRunW0 := hArcRun d10 (sk.K - d10) (fun j h1 h2 =>
    hNoIn d10 sk.K (d10 + j) (by omega) (by omega) le_rfl (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega))
  set w0 := (st (idxC p10)).vR
  have hP01L : (st (idxC p01)).vL = w0 := by
    have h := (hRunW0 (sk.K - d10) le_rfl).2
    rw [ite_eq_left (by omega : 0 < sk.K - d10)] at h
    have hEnd : (p01 + (d10 + (sk.K - d10))) % sk.K = p01 := by
      rw [show d10 + (sk.K - d10) = sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp01Lt]
    rw [hEnd, hModOf p10 d10 hp10Lt rfl] at h; exact h
  -- Arc `[p12, p21)` gives `w2` and `(st (idxC p21)).vL = w2`
  have hRunW2 := hArcRun d12 (d21 - d12) (fun j h1 h2 =>
    hNoIn d12 d21 (d12 + j) (by omega) (by omega) (by omega) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega))
  set w2 := (st (idxC p12)).vR
  have hP21L : (st (idxC p21)).vL = w2 := by
    have h := (hRunW2 (d21 - d12) le_rfl).2
    rw [ite_eq_left (by omega : 0 < d21 - d12)] at h
    rw [show d12 + (d21 - d12) = d21 by omega, hModOf p21 d21 hp21Lt rfl, hModOf p12 d12 hp12Lt rfl] at h; exact h
  -- Extract `f01, f12, w1` from `p01, p12`
  have hPair01 : ∃ (w1 : Fin D.m) (f01 f12 : D.Face),
      w1 ∈ DeepSites D ∧ f01 ∈ ddsFaces D ∧ f12 ∈ ddsFaces D ∧
      w1 ≠ w0 ∧ w2 ≠ w1 ∧
      dirE f01 = {(C.vertex (idxC p01), w1), (w1, w0), (w0, C.vertex (idxC p01))} ∧
      dirE f12 = {(C.vertex (idxC p12), w2), (w2, w1), (w1, C.vertex (idxC p12))} ∧
      (p01 ≠ p12 → w1 = (st (idxC p01)).vR ∧
        ∀ j < d12, (st (idxC ((p01 + j) % sk.K))).vR = w1) := by
    by_cases h01eq : p01 = p12
    · have hLen2 : (st (idxC p01)).ddsF.length = 2 := by rw [hDdsLen p01 hp01Lt, hAtP01.2.2.1, ite_eq_left h01eq]
      obtain ⟨uMid, f0, f1, huM, hf0M, hf1M, hne0, hne1, hd0, hd1⟩ :=
        ddsFaces_of_len2_o (hCShell (idxC p01)) (st (idxC p01)) hLen2
      have hV0 : (st (idxC p01)).vL = w0 := hP01L
      have hV2 : (st (idxC p01)).vR = w2 := congrArg (fun x => (st (idxC x)).vR) h01eq
      rw [hV0] at hne0 hd0; rw [hV2] at hne1 hd1
      exact ⟨uMid, f0, f1, huM, hf0M, hf1M, hne0.symm, hne1.symm,
        hd0, by rw [← h01eq]; exact hd1, fun h => absurd h01eq h⟩
    · have hL1_0 : (st (idxC p01)).ddsF.length = 1 := by rw [hDdsLen p01 hp01Lt, hAtP01.2.2.1, ite_eq_right h01eq]
      have hL1_1 : (st (idxC p12)).ddsF.length = 1 := by rw [hDdsLen p12 hp12Lt, (hAtP12 h01eq).2.2.1]
      obtain ⟨f0, hf0M, hne0, hd0⟩ := ddsFace_of_len1_o (hCShell (idxC p01)) (st (idxC p01)) hL1_0
      obtain ⟨f1, hf1M, hne1, hd1⟩ := ddsFace_of_len1_o (hCShell (idxC p12)) (st (idxC p12)) hL1_1
      have hRunW1 := hArcRun 0 d12 (fun j h1 h2 =>
        hNoIn 0 d12 (0 + j) (by omega) (by omega) (by omega) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega))
      have hP12L : (st (idxC p12)).vL = (st (idxC p01)).vR := by
        have hD12Pos : 0 < d12 := Nat.pos_of_ne_zero fun hz => h01eq (hD12_eq0_iff.mp hz)
        have h := (hRunW1 d12 le_rfl).2
        rw [ite_eq_left hD12Pos] at h
        have hL : idxC ((p01 + (0 + d12)) % sk.K) = idxC p12 :=
          congrArg idxC (by rw [Nat.zero_add]; exact hModOf p12 d12 hp12Lt rfl)
        have hR' : idxC ((p01 + 0) % sk.K) = idxC p01 := by rw [Nat.add_zero]; exact hIdxMod p01
        exact (congrArg (fun x => (st x).vL) hL.symm).trans (h.trans (congrArg (fun x => (st x).vR) hR'))
      refine ⟨(st (idxC p01)).vR, f0, f1, (st (idxC p01)).vR_mem, hf0M, hf1M,
        (hP01L ▸ hne0).symm, (hP12L ▸ hne1).symm, by rwa [hP01L] at hd0, by rwa [hP12L] at hd1,
        fun _ => ⟨rfl, fun j hj => ?_⟩⟩
      have h := (hRunW1 j (le_of_lt hj)).1; rw [ite_eq_left hj] at h
      have hL : idxC ((p01 + (0 + j)) % sk.K) = idxC ((p01 + j) % sk.K) := congrArg idxC (by rw [Nat.zero_add])
      have hR' : idxC ((p01 + 0) % sk.K) = idxC p01 := by rw [Nat.add_zero]; exact hIdxMod p01
      exact (congrArg (fun x => (st x).vR) hL.symm).trans (h.trans (congrArg (fun x => (st x).vR) hR'))
  -- Extract `f21, f10, w1'` from `p21, p10`
  have hPair21 : ∃ (w1' : Fin D.m) (f21 f10 : D.Face),
      w1' ∈ DeepSites D ∧ f21 ∈ ddsFaces D ∧ f10 ∈ ddsFaces D ∧
      w1' ≠ w2 ∧ w0 ≠ w1' ∧
      dirE f21 = {(C.vertex (idxC p21), w1'), (w1', w2), (w2, C.vertex (idxC p21))} ∧
      dirE f10 = {(C.vertex (idxC p10), w0), (w0, w1'), (w1', C.vertex (idxC p10))} ∧
      (p21 ≠ p10 → w1' = (st (idxC p21)).vR ∧
        ∀ j, d21 ≤ j → j < d10 → (st (idxC ((p01 + j) % sk.K))).vR = w1') := by
    by_cases h21eq : p21 = p10
    · have hLen2 : (st (idxC p21)).ddsF.length = 2 := by rw [hDdsLen p21 hp21Lt, hAtP21.2.2.1, ite_eq_left h21eq]
      obtain ⟨uMid, f0, f1, huM, hf0M, hf1M, hne0, hne1, hd0, hd1⟩ :=
        ddsFaces_of_len2_o (hCShell (idxC p21)) (st (idxC p21)) hLen2
      have hV0 : (st (idxC p21)).vL = w2 := hP21L
      have hV2 : (st (idxC p21)).vR = w0 := congrArg (fun x => (st (idxC x)).vR) h21eq
      rw [hV0] at hne0 hd0; rw [hV2] at hne1 hd1
      exact ⟨uMid, f0, f1, huM, hf0M, hf1M, hne0.symm, hne1.symm,
        hd0, by rw [← h21eq]; exact hd1, fun h => absurd h21eq h⟩
    · have hL1_0 : (st (idxC p21)).ddsF.length = 1 := by rw [hDdsLen p21 hp21Lt, hAtP21.2.2.1, ite_eq_right h21eq]
      have hL1_1 : (st (idxC p10)).ddsF.length = 1 := by rw [hDdsLen p10 hp10Lt, (hAtP10 h21eq).2.2.1]
      obtain ⟨f0, hf0M, hne0, hd0⟩ := ddsFace_of_len1_o (hCShell (idxC p21)) (st (idxC p21)) hL1_0
      obtain ⟨f1, hf1M, hne1, hd1⟩ := ddsFace_of_len1_o (hCShell (idxC p10)) (st (idxC p10)) hL1_1
      have hRunW1' := hArcRun d21 (d10 - d21) (fun j h1 h2 =>
        hNoIn d21 d10 (d21 + j) (by omega) (by omega) (by omega) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega))
      have hP10L : (st (idxC p10)).vL = (st (idxC p21)).vR := by
        have hPos : 0 < d10 - d21 := Nat.sub_pos_of_lt (lt_of_le_of_ne hD21_le_D10 (fun h => h21eq (hD21_eq_D10_iff.mp h)))
        have h := (hRunW1' (d10 - d21) le_rfl).2
        rw [ite_eq_left hPos, show d21 + (d10 - d21) = d10 by omega,
          hModOf p10 d10 hp10Lt rfl, hModOf p21 d21 hp21Lt rfl] at h; exact h
      refine ⟨(st (idxC p21)).vR, f0, f1, (st (idxC p21)).vR_mem, hf0M, hf1M,
        (hP21L ▸ hne0).symm, (hP10L ▸ hne1).symm, by rwa [hP21L] at hd0, by rwa [hP10L] at hd1,
        fun _ => ⟨rfl, fun j hj1 hj2 => ?_⟩⟩
      have h := (hRunW1' (j - d21) (by omega)).1; rw [ite_eq_left (by omega : j - d21 < d10 - d21)] at h
      rw [show d21 + (j - d21) = j by omega, hModOf p21 d21 hp21Lt rfl] at h; exact h
  have hw0M : w0 ∈ DeepSites D := (st (idxC p10)).vR_mem
  have hw2M : w2 ∈ DeepSites D := (st (idxC p12)).vR_mem
  -- Prove `w0 ≠ w2`, using `directed_edge_unique`, `interior_degree_ge_four`, or `hDssMid` (for `BOTH_LONG` `4444`).
  have hw02 : w0 ≠ w2 := by
    intro hEq02
    obtain ⟨w1, f01, f12, hw1M, hf01M, hf12M, hw10, hw21, hd01, hd12, hW1Arc⟩ := hPair01
    obtain ⟨w1', f21, f10, hw1'M, hf21M, hf10M, hw1'2, hw01', hd21, hd10, hW1'Arc⟩ := hPair21
    by_cases hw1eq : w1 = w1'
    · have hEdge1 : (w1, w0) ∈ dirE f01 := by rw [hd01]; simp
      have hEdge2 : (w1, w0) ∈ dirE f21 := by rw [hd21, hw1eq, hEq02]; simp
      have hFEq : f01 = f21 := directed_edge_unique D.normalizedCover f01 f21 (w1, w0) hEdge1 hEdge2
      have hM : (C.vertex (idxC p01), w1) ∈ dirE f21 := by rw [← hFEq, hd01]; simp
      rw [hd21] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
      rcases hM with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
      · exact hAtP01.2.2.2.2.1 (hIdxInj p01 p21 hp01Lt hp21Lt (C.vertex_injective hA))
      · exact not_mem_pair_of_disj (disjoint_shell_deep D) (by rw [← hA]; exact hCShell _) hw1'M
      · exact not_mem_pair_of_disj (disjoint_shell_deep D) (by rw [hB]; exact hCShell _) hw1M
    · -- `DeepSites D = {w0, w1, w1'}` and `ddsFaces D = {f01, f12, f21, f10}`.
      have hDeep3 : DeepSites D = {w0, w1, w1'} :=
        (Finset.eq_of_subset_of_card_le
          (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
          (by rw [DeepSites_card, hD3, Finset.card_insert_of_notMem (by simp [hw10.symm, hw01']),
                Finset.card_pair hw1eq])).symm
      have hDdsSet : ddsFaces D = {f01, f12, f21, f10} := by
        have hSub : ({f01, f12, f21, f10} : Finset D.Face) ⊆ ddsFaces D := fun f hf => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> assumption
        have hNe1 : f01 ≠ f12 := fun he => by
          have hM : (w1, w0) ∈ dirE f12 := by rw [← he, hd01]; simp
          rw [hd12] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
          · exact hw10 h.symm
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw0M
        have hNe2 : f01 ≠ f21 := fun he => by
          have hM : (w1, w0) ∈ dirE f21 := by rw [← he, hd01]; simp
          rw [hd21, hEq02] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (by rw [h]; exact hCShell _) hw1M
          · exact hw1eq h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (by rw [hEq02, h]; exact hCShell _) hw0M
        have hNe3 : f01 ≠ f10 := fun he => by
          have hM : (C.vertex (idxC p01), w1) ∈ dirE f10 := by rw [← he, hd01]; simp
          rw [hd10] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact hAtP01.2.2.2.2.2 (hIdxInj p01 p10 hp01Lt hp10Lt (C.vertex_injective h))
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hCShell _) hw0M
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
        have hNe4 : f12 ≠ f21 := fun he => by
          have hM : (C.vertex (idxC p12), w2) ∈ dirE f21 := by rw [← he, hd12]; simp
          rw [hd21] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact hNe12_21 (hIdxInj p12 p21 hp12Lt hp21Lt (C.vertex_injective h))
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hCShell _) hw1'M
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw2M
        have hNe5 : f12 ≠ f10 := fun he => by
          have hM : (w2, w1) ∈ dirE f10 := by rw [← he, hd12]; simp
          rw [hd10, hEq02] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw2M
          · exact hw1eq h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
        have hNe6 : f21 ≠ f10 := fun he => by
          have hM : (w1', w2) ∈ dirE f10 := by rw [← he, hd21]; simp
          rw [hd10] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1'M
          · exact hw1'2 h.symm
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw2M
        exact (Finset.eq_of_subset_of_card_le hSub (by
          rw [hDdsTotal, Finset.card_insert_of_notMem (by simp [hNe1, hNe2, hNe3]),
              Finset.card_insert_of_notMem (by simp [hNe4, hNe5]),
              Finset.card_pair hNe6])).symm
      have hNotAdj : ¬ VoronoiAdjacent D.center w1 w1' := fun hadj => by
        obtain ⟨f, h1f, h1'f⟩ := face_of_adjacent_o D hadj
        have hCardGe2 : 2 ≤ (f.val ∩ DeepSites D).card :=
          (Finset.card_pair hw1eq).symm.trans_le (Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
        have hLe3 : (f.val ∩ DeepSites D).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
        have hEq2 : (f.val ∩ DeepSites D).card = 2 := by
          by_contra hne2
          have h3 : f ∈ dddFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have := Finset.card_pos.mpr ⟨f, h3⟩; omega
        have hInDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq2⟩
        rw [hDdsSet] at hInDds; simp only [Finset.mem_insert, Finset.mem_singleton] at hInDds
        rcases hInDds with rfl | rfl | rfl | rfl
        · rw [face_val_of_dir_o hd01] at h1'f; simp at h1'f
          rcases h1'f with h | h | h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1'M
          · exact hw1eq h.symm
          · exact hw01' h.symm
        · rw [face_val_of_dir_o hd12, ← hEq02] at h1'f; simp at h1'f
          rcases h1'f with h | h | h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1'M
          · exact hw01' h.symm
          · exact hw1eq h.symm
        · rw [face_val_of_dir_o hd21, ← hEq02] at h1f; simp at h1f
          rcases h1f with h | h | h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
          · exact hw1eq h
          · exact hw10 h
        · rw [face_val_of_dir_o hd10] at h1f; simp at h1f
          rcases h1f with h | h | h
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
          · exact hw10 h
          · exact hw1eq h
      have hDeepDegLe1 (v u : Fin D.m) (hv : v ∈ DeepSites D) (hu : u ∈ DeepSites D)
          (hEqSet : DeepSites D = {w0, v, u}) (hNot : ¬ VoronoiAdjacent D.center v u) :
          deepDegree D v ≤ 1 := by
        have hSub : neighbors D.center v ∩ DeepSites D ⊆ {w0} := fun x hx => by
          obtain ⟨hxN, hxD⟩ := Finset.mem_inter.mp hx
          rw [hEqSet] at hxD; simp only [Finset.mem_insert, Finset.mem_singleton] at hxD ⊢
          rcases hxD with rfl | rfl | rfl
          · rfl
          · exact absurd rfl (mem_neighbors.mp hxN).1
          · exact absurd (mem_neighbors.mp hxN) hNot
        exact (Finset.card_le_card hSub).trans (by simp)
      have hShellDegBound (v : Fin D.m) (hv : v ∈ DeepSites D)
          (hS1 hS2 : Fin sk.K) (hNotMem : ∀ i : Fin sk.K, i ≠ hS1 → i ≠ hS2 →
            v ≠ (st (idxC i.val)).vR ∧ v ≠ (st (idxC i.val)).vL ∧ ∀ f ∈ (st (idxC i.val)).ddsF, v ∉ f.val) :
          shellNeighborDegree D v ≤ 2 := by
        have hSub : neighbors D.center v ∩ ShellSites D ⊆ {C.vertex (idxC hS1.val), C.vertex (idxC hS2.val)} := by
          intro s hs; obtain ⟨hsN, hsS⟩ := Finset.mem_inter.mp hs
          have hsDS : s ∈ deepShellSites D := by
            refine Finset.mem_filter.mpr ⟨hsS, v, hv, (mem_neighbors.mp hsN).symm⟩
          rw [← hDSImg] at hsDS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsDS
          let iVal := (j.val + sk.K - (s0 + sh) % sk.K) % sk.K
          have hiLt : iVal < sk.K := Nat.mod_lt _ hKPos
          have hjEq : idxC iVal = j := Fin.ext (by
            change (s0 + sh + (j.val + sk.K - (s0 + sh) % sk.K) % sk.K) % C.length = j.val
            rw [hModC]; exact hIdxFwd j.val (Nat.lt_of_lt_of_eq j.isLt hCLen))
          by_contra hNotPair
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotPair
          have hne1 : (⟨iVal, hiLt⟩ : Fin sk.K) ≠ hS1 := fun e => hNotPair.1 (by
            have hv : iVal = hS1.val := congrArg Fin.val e; rw [← hjEq, hv])
          have hne2 : (⟨iVal, hiLt⟩ : Fin sk.K) ≠ hS2 := fun e => hNotPair.2 (by
            have hv : iVal = hS2.val := congrArg Fin.val e; rw [← hjEq, hv])
          obtain ⟨hNoVR, hNoVL, hNoDds⟩ := hNotMem ⟨iVal, hiLt⟩ hne1 hne2
          obtain ⟨f, hsf, hvf⟩ := face_of_adjacent_o D (mem_neighbors.mp hsN).symm
          rw [← hjEq] at hsf
          have hGe1 : 1 ≤ (f.val ∩ DeepSites D).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvf, hv⟩⟩
          have hLe2 : (f.val ∩ DeepSites D).card ≤ 2 := by
            have hS' : f.val ∩ DeepSites D ⊆ f.val \ {C.vertex (idxC iVal)} := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hm =>
                not_mem_pair_of_disj (disjoint_shell_deep D) (Finset.mem_singleton.mp hm ▸ hCShell (idxC iVal)) (Finset.mem_inter.mp hx).2⟩
            have hc := Finset.card_le_card hS'
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hsf), f.card, Finset.card_singleton] at hc; omega
          by_cases h1 : (f.val ∩ DeepSites D).card = 1
          · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            have hMemInOrOut : f = (st (idxC iVal)).fIn ∨ f = (st (idxC iVal)).fOut := by
              have hCardS : (f.val \ DeepSites D).card = 2 := by
                have hc := congrArg Finset.card (Finset.sdiff_union_inter f.val (DeepSites D))
                rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), f.card, h1] at hc; omega
              have hSM : C.vertex (idxC iVal) ∈ f.val \ DeepSites D :=
                Finset.mem_sdiff.mpr ⟨hsf, not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell (idxC iVal))⟩
              have hCard1 : ((f.val \ DeepSites D).erase (C.vertex (idxC iVal))).card = 1 := by
                rw [Finset.card_erase_of_mem hSM, hCardS]
              obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hCard1
              have hwM := Finset.mem_erase.mp (hwEq ▸ Finset.mem_singleton_self w)
              have hws := hwM.1; have hwF := (Finset.mem_sdiff.mp hwM.2).1; have hwND := (Finset.mem_sdiff.mp hwM.2).2
              have hConn := deepGraphConnected_of_m30 D hT hm30
              have hsv : C.vertex (idxC iVal) ≠ v := fun e =>
                not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell (idxC iVal)) (e ▸ hv)
              have hvw : w ≠ v := fun e => hwND (e ▸ hv)
              have hFVal : f.val = {C.vertex (idxC iVal), w, v} :=
                (Finset.eq_of_subset_of_card_le (fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption)
                  (by rw [f.card, Finset.card_insert_of_notMem (by
                        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hws.symm, hsv⟩),
                        Finset.card_pair hvw])).symm
              rcases dir_of_val_pair_o D f hFVal hws.symm hvw hsv.symm with hdF | hdF
              · right
                have hE : (C.vertex (idxC iVal), w) ∈ DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges D :=
                  (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges_mem_iff D hConn _ _).mpr
                    ⟨f, hDss, not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell (idxC iVal)), hwND, by rw [hdF]; simp⟩
                have hOut : (C.vertex (idxC iVal), w) ∈ DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.outgoing
                    (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges D) (C.vertex (idxC iVal)) :=
                  Finset.mem_filter.mpr ⟨hE, rfl⟩
                rw [(st (idxC iVal)).out_eq, Finset.mem_singleton] at hOut
                have hwEqS : w = (st (idxC iVal)).sNext := congrArg Prod.snd hOut
                exact directed_edge_unique D.normalizedCover f (st (idxC iVal)).fOut (C.vertex (idxC iVal), (st (idxC iVal)).sNext)
                  (by rw [hdF, hwEqS]; simp) (st (idxC iVal)).fOut_dir
              · left
                have hE : (w, C.vertex (idxC iVal)) ∈ DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges D :=
                  (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges_mem_iff D hConn _ _).mpr
                    ⟨f, hDss, hwND, not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell (idxC iVal)), by rw [hdF]; simp⟩
                have hIn : (w, C.vertex (idxC iVal)) ∈ DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.incoming
                    (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.deepRingEdges D) (C.vertex (idxC iVal)) :=
                  Finset.mem_filter.mpr ⟨hE, rfl⟩
                rw [(st (idxC iVal)).in_eq, Finset.mem_singleton] at hIn
                have hwEqS : w = (st (idxC iVal)).sPrev := congrArg Prod.fst hIn
                exact directed_edge_unique D.normalizedCover f (st (idxC iVal)).fIn ((st (idxC iVal)).sPrev, C.vertex (idxC iVal))
                  (by rw [hdF, hwEqS]; simp) (st (idxC iVal)).fIn_dir
            rcases hMemInOrOut with rfl | rfl
            · rw [(st (idxC iVal)).fIn_val] at hvf; simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
              rcases hvf with h | h | h
              · exact hNoVL h
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ (hPrevC (idxC iVal) ▸ hCShell _)) hv
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hCShell (idxC iVal)) hv
            · rw [(st (idxC iVal)).fOut_val] at hvf; simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
              rcases hvf with h | h | h
              · exact hNoVR h
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hCShell (idxC iVal)) hv
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ (hNext (idxC iVal) ▸ hCShell _)) hv
          · have hDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            exact hNoDds f (((st (idxC iVal)).ddsF_iff f).mpr
              (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩, hDds⟩)) hvf
        exact (Finset.card_le_card hSub).trans Finset.card_le_two
      have hDD1 : deepDegree D w1 ≤ 1 := hDeepDegLe1 w1 w1' hw1M hw1'M hDeep3 hNotAdj
      have hDD1' : deepDegree D w1' ≤ 1 := hDeepDegLe1 w1' w1 hw1'M hw1M
        (by rw [hDeep3]; ext x; constructor <;> (intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
        (fun h => hNotAdj h.symm)
      -- Now close all 5 subcases.
      by_cases hCase1 : d12 = 0 ∨ d12 = 1
      · have hShLe : shellNeighborDegree D w1 ≤ 2 := hShellDegBound w1 hw1M ⟨p01, hp01Lt⟩ ⟨p12, hp12Lt⟩ fun i hi1 hi2 => by
          have hi1v : i.val ≠ p01 := fun h => hi1 (Fin.ext h)
          have hi2v : i.val ≠ p12 := fun h => hi2 (Fin.ext h)
          refine ⟨?_, ?_, fun f hf => ?_⟩
          · intro e
            let j := (i.val + sk.K - p01) % sk.K
            have hjLt : j < sk.K := Nat.mod_lt _ hKPos
            have hjEq : (p01 + j) % sk.K = i.val := hModOf i.val j i.isLt rfl
            rw [← hjEq] at e
            have hjNot01 : ¬ (j < d12) := by
              rcases hCase1 with h0 | h1
              · omega
              · intro hjLt1; have : j = 0 := by omega
                rw [this, Nat.add_zero, Nat.mod_eq_of_lt hp01Lt] at hjEq; exact hi1v hjEq.symm
            by_cases hj2 : j < d21
            · have := (hRunW2 (j - d12) (by omega)).1; rw [ite_eq_left (by omega : j - d12 < d21 - d12)] at this
              rw [show d12 + (j - d12) = j by omega, hModOf p12 d12 hp12Lt rfl] at this
              exact hw21 (this.symm.trans e.symm)
            · by_cases hj3 : j < d10
              · have h21ne : p21 ≠ p10 := fun h => by have := hD21_eq_D10_iff.mpr h; omega
                exact hw1eq (e.trans ((hW1'Arc h21ne).2 j (by omega) hj3))
              · have := (hRunW0 (j - d10) (by omega)).1; rw [ite_eq_left (by omega : j - d10 < sk.K - d10)] at this
                rw [show d10 + (j - d10) = j by omega, hModOf p10 d10 hp10Lt rfl] at this
                exact hw10 (e.trans this)
          · intro e
            have hPrev := hVRL ((finRotate C.length).symm (idxC i.val))
            rw [(finRotate C.length).apply_symm_apply] at hPrev
            have hPrevEq : (finRotate C.length).symm (idxC i.val) = idxC ((i.val + sk.K - 1) % sk.K) :=
              (finRotate C.length).injective (by
                rw [(finRotate C.length).apply_symm_apply]; apply Fin.ext
                rw [finRotate_val]; dsimp [idxC]
                rw [hModC, hModC, hModC]
                calc (s0 + sh + i.val) % sk.K
                    = (s0 + sh + (i.val + sk.K)) % sk.K := by
                        rw [Nat.add_mod (s0 + sh) (i.val + sk.K), Nat.add_mod_right, ← Nat.add_mod]
                  _ = (s0 + sh + (i.val + sk.K - 1 + 1)) % sk.K := by congr 1; omega
                  _ = (s0 + sh + ((i.val + sk.K - 1) % sk.K + 1)) % sk.K := by
                        rw [Nat.add_mod (s0 + sh), ← Nat.mod_add_mod (i.val + sk.K - 1) sk.K 1, ← Nat.add_mod]
                  _ = ((s0 + sh + (i.val + sk.K - 1) % sk.K) % sk.K + 1) % sk.K := by
                        rw [← Nat.add_assoc, ← Nat.mod_add_mod])
            have hPrev' : (st (idxC i.val)).vL = (st (idxC ((i.val + sk.K - 1) % sk.K))).vR := by
              rw [hPrevEq] at hPrev; exact hPrev.symm
            rw [hPrev'] at e
            let jp := ((i.val + sk.K - 1) % sk.K + sk.K - p01) % sk.K
            have hjpLt : jp < sk.K := Nat.mod_lt _ hKPos
            have hjpEq : (p01 + jp) % sk.K = (i.val + sk.K - 1) % sk.K := hModOf _ jp (Nat.mod_lt _ hKPos) rfl
            have hjpNot01 : ¬ (jp < d12) := by
              rcases hCase1 with h0 | h1
              · omega
              · intro hjLt1; have : jp = 0 := by omega
                rw [this, Nat.add_zero, Nat.mod_eq_of_lt hp01Lt] at hjpEq
                have hSucc : (p01 + 1) % sk.K = i.val := by
                  rw [hjpEq, Nat.mod_add_mod, show i.val + sk.K - 1 + 1 = i.val + sk.K by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                have hP12Eq : (p01 + 1) % sk.K = p12 := by
                  have := hModOf p12 d12 hp12Lt rfl; rwa [h1] at this
                exact hi2v (hSucc.symm.trans hP12Eq)
            rw [← hjpEq] at e
            by_cases hj2 : jp < d21
            · have := (hRunW2 (jp - d12) (by omega)).1; rw [ite_eq_left (by omega : jp - d12 < d21 - d12)] at this
              rw [show d12 + (jp - d12) = jp by omega, hModOf p12 d12 hp12Lt rfl] at this
              exact hw21 (this.symm.trans e.symm)
            · by_cases hj3 : jp < d10
              · have h21ne : p21 ≠ p10 := fun h => by have := hD21_eq_D10_iff.mpr h; omega
                exact hw1eq (e.trans ((hW1'Arc h21ne).2 jp (by omega) hj3))
              · have := (hRunW0 (jp - d10) (by omega)).1; rw [ite_eq_left (by omega : jp - d10 < sk.K - d10)] at this
                rw [show d10 + (jp - d10) = jp by omega, hModOf p10 d10 hp10Lt rfl] at this
                exact hw10 (e.trans this)
          · have hfDds : f ∈ ddsFaces D := (Finset.mem_inter.mp (((st (idxC i.val)).ddsF_iff f).mp hf)).2
            have hfS : C.vertex (idxC i.val) ∈ f.val := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st (idxC i.val)).ddsF_iff f).mp hf)).1).2
            rw [hDdsSet] at hfDds; simp only [Finset.mem_insert, Finset.mem_singleton] at hfDds
            have hOnlyS (sa : Fin D.m) (a b : Fin D.m) (hd : dirE f = {(sa, a), (a, b), (b, sa)})
                (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) : C.vertex (idxC i.val) = sa := by
              rw [face_val_of_dir_o hd] at hfS; simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
              rcases hfS with h | h | h
              · exact h
              · exact absurd (h ▸ hCShell _) (not_mem_pair_of_disj (disjoint_shell_deep D).symm ha)
              · exact absurd (h ▸ hCShell _) (not_mem_pair_of_disj (disjoint_shell_deep D).symm hb)
            rcases hfDds with rfl | rfl | rfl | rfl
            · exact absurd (hIdxInj i.val p01 i.isLt hp01Lt (C.vertex_injective (hOnlyS _ _ _ hd01 hw1M hw0M))) hi1v
            · exact absurd (hIdxInj i.val p12 i.isLt hp12Lt (C.vertex_injective (hOnlyS _ _ _ hd12 hw2M hw1M))) hi2v
            · rw [face_val_of_dir_o hd21, ← hEq02]; intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
              · exact hw1eq h
              · exact hw10 h
            · rw [face_val_of_dir_o hd10]; intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1M
              · exact hw10 h
              · exact hw1eq h
        have hGe4 := interior_degree_ge_four D (DeepSites_subset_interior D hw1M)
        have hSp := (deep_site_degree_split D hw1M).2
        unfold siteDegree at hSp; omega
      · by_cases hCase2 : d10 = d21 ∨ d10 = d21 + 1
        · have hShLe : shellNeighborDegree D w1' ≤ 2 := hShellDegBound w1' hw1'M ⟨p21, hp21Lt⟩ ⟨p10, hp10Lt⟩ fun i hi1 hi2 => by
            have hi1v : i.val ≠ p21 := fun h => hi1 (Fin.ext h)
            have hi2v : i.val ≠ p10 := fun h => hi2 (Fin.ext h)
            refine ⟨?_, ?_, fun f hf => ?_⟩
            · intro e
              let j := (i.val + sk.K - p01) % sk.K
              have hjLt : j < sk.K := Nat.mod_lt _ hKPos
              have hjEq : (p01 + j) % sk.K = i.val := hModOf i.val j i.isLt rfl
              rw [← hjEq] at e
              by_cases hj1 : j < d12
              · have h01ne : p01 ≠ p12 := fun h => by have := hD12_eq0_iff.mpr h; omega
                exact hw1eq (((hW1Arc h01ne).2 j hj1).symm.trans e.symm)
              · by_cases hj2 : j < d21
                · have := (hRunW2 (j - d12) (by omega)).1; rw [ite_eq_left (by omega : j - d12 < d21 - d12)] at this
                  rw [show d12 + (j - d12) = j by omega, hModOf p12 d12 hp12Lt rfl] at this
                  exact hw1'2 (e.trans this)
                · by_cases hj3 : j < d10
                  · rcases hCase2 with h0 | h1
                    · omega
                    · have : j = d21 := by omega
                      rw [this, hModOf p21 d21 hp21Lt rfl] at hjEq; exact hi1v hjEq.symm
                  · have := (hRunW0 (j - d10) (by omega)).1; rw [ite_eq_left (by omega : j - d10 < sk.K - d10)] at this
                    rw [show d10 + (j - d10) = j by omega, hModOf p10 d10 hp10Lt rfl] at this
                    exact hw01' (this.symm.trans e.symm)
            · intro e
              have hPrev := hVRL ((finRotate C.length).symm (idxC i.val))
              rw [(finRotate C.length).apply_symm_apply] at hPrev
              have hPrevEq : (finRotate C.length).symm (idxC i.val) = idxC ((i.val + sk.K - 1) % sk.K) :=
                (finRotate C.length).injective (by
                  rw [(finRotate C.length).apply_symm_apply]; apply Fin.ext
                  rw [finRotate_val]; dsimp [idxC]
                  rw [hModC, hModC, hModC]
                  calc (s0 + sh + i.val) % sk.K
                      = (s0 + sh + (i.val + sk.K)) % sk.K := by
                          rw [Nat.add_mod (s0 + sh) (i.val + sk.K), Nat.add_mod_right, ← Nat.add_mod]
                    _ = (s0 + sh + (i.val + sk.K - 1 + 1)) % sk.K := by congr 1; omega
                    _ = (s0 + sh + ((i.val + sk.K - 1) % sk.K + 1)) % sk.K := by
                          rw [Nat.add_mod (s0 + sh), ← Nat.mod_add_mod (i.val + sk.K - 1) sk.K 1, ← Nat.add_mod]
                    _ = ((s0 + sh + (i.val + sk.K - 1) % sk.K) % sk.K + 1) % sk.K := by
                          rw [← Nat.add_assoc, ← Nat.mod_add_mod])
              have hPrev' : (st (idxC i.val)).vL = (st (idxC ((i.val + sk.K - 1) % sk.K))).vR := by
                rw [hPrevEq] at hPrev; exact hPrev.symm
              rw [hPrev'] at e
              let jp := ((i.val + sk.K - 1) % sk.K + sk.K - p01) % sk.K
              have hjpLt : jp < sk.K := Nat.mod_lt _ hKPos
              have hjpEq : (p01 + jp) % sk.K = (i.val + sk.K - 1) % sk.K := hModOf _ jp (Nat.mod_lt _ hKPos) rfl
              rw [← hjpEq] at e
              by_cases hj1 : jp < d12
              · have h01ne : p01 ≠ p12 := fun h => by have := hD12_eq0_iff.mpr h; omega
                exact hw1eq (((hW1Arc h01ne).2 jp hj1).symm.trans e.symm)
              · by_cases hj2 : jp < d21
                · have := (hRunW2 (jp - d12) (by omega)).1; rw [ite_eq_left (by omega : jp - d12 < d21 - d12)] at this
                  rw [show d12 + (jp - d12) = jp by omega, hModOf p12 d12 hp12Lt rfl] at this
                  exact hw1'2 (e.trans this)
                · by_cases hj3 : jp < d10
                  · rcases hCase2 with h0 | h1
                    · omega
                    · have : jp = d21 := by omega
                      rw [this, hModOf p21 d21 hp21Lt rfl] at hjpEq
                      have hSucc : (p21 + 1) % sk.K = i.val := by
                        rw [hjpEq, Nat.mod_add_mod, show i.val + sk.K - 1 + 1 = i.val + sk.K by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                      have hP10Eq : (p21 + 1) % sk.K = p10 := by
                        rw [← hModOf p21 d21 hp21Lt rfl, Nat.mod_add_mod, Nat.add_assoc, ← h1, hModOf p10 d10 hp10Lt rfl]
                      exact hi2v (hSucc.symm.trans hP10Eq)
                  · have := (hRunW0 (jp - d10) (by omega)).1; rw [ite_eq_left (by omega : jp - d10 < sk.K - d10)] at this
                    rw [show d10 + (jp - d10) = jp by omega, hModOf p10 d10 hp10Lt rfl] at this
                    exact hw01' (this.symm.trans e.symm)
            · have hfDds : f ∈ ddsFaces D := (Finset.mem_inter.mp (((st (idxC i.val)).ddsF_iff f).mp hf)).2
              have hfS : C.vertex (idxC i.val) ∈ f.val := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st (idxC i.val)).ddsF_iff f).mp hf)).1).2
              rw [hDdsSet] at hfDds; simp only [Finset.mem_insert, Finset.mem_singleton] at hfDds
              have hOnlyS (sa : Fin D.m) (a b : Fin D.m) (hd : dirE f = {(sa, a), (a, b), (b, sa)})
                  (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) : C.vertex (idxC i.val) = sa := by
                rw [face_val_of_dir_o hd] at hfS; simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
                rcases hfS with h | h | h
                · exact h
                · exact absurd (h ▸ hCShell _) (not_mem_pair_of_disj (disjoint_shell_deep D).symm ha)
                · exact absurd (h ▸ hCShell _) (not_mem_pair_of_disj (disjoint_shell_deep D).symm hb)
              rcases hfDds with rfl | rfl | rfl | rfl
              · rw [face_val_of_dir_o hd01]; intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h | h
                · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1'M
                · exact hw1eq h.symm
                · exact hw01' h.symm
              · rw [face_val_of_dir_o hd12, ← hEq02]; intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h | h
                · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hCShell _) hw1'M
                · exact hw01' h.symm
                · exact hw1eq h.symm
              · exact absurd (hIdxInj i.val p21 i.isLt hp21Lt (C.vertex_injective (hOnlyS _ _ _ hd21 hw1'M hw2M))) hi1v
              · exact absurd (hIdxInj i.val p10 i.isLt hp10Lt (C.vertex_injective (hOnlyS _ _ _ hd10 hw0M hw1'M))) hi2v
          have hGe4 := interior_degree_ge_four D (DeepSites_subset_interior D hw1'M)
          have hSp := (deep_site_degree_split D hw1'M).2
          unfold siteDegree at hSp; omega
        · -- `BOTH_LONG` `4444`! Apply `hDssMid` at `i = p01`.
          have h01ne : p01 ≠ p12 := fun h => by have := hD12_eq0_iff.mpr h; omega
          have h21ne : p21 ≠ p10 := fun h => by have := hD21_eq_D10_iff.mpr h; omega
          have hBL : isBothLong4444 sk = true := by
            have h1 : hS.getD p01 0 = 4 := by rw [hAtP01.2.2.1, ite_eq_right h01ne]
            have h2 : hS.getD p21 0 = 4 := by rw [hAtP21.2.2.1, ite_eq_right h21ne]
            have h3 : (p01 + 1) % sk.K ≠ p12 := fun he => by
              have hEq : (p01 + 1) % sk.K = (p01 + d12) % sk.K := he.trans (hModOf p12 d12 hp12Lt rfl).symm
              have h1Eq : 1 = d12 := by
                have hA := hModP01 1 (by have := P.hK3; omega)
                have hB := hModP01 d12 (Nat.mod_lt _ hKPos)
                rw [hEq] at hA; exact hA.symm.trans hB
              omega
            have h4 : (p21 + 1) % sk.K ≠ p10 := fun he => by
              have hEq : (p01 + (d21 + 1)) % sk.K = (p01 + d10) % sk.K := by
                have hA1 : (p01 + (d21 + 1)) % sk.K = ((p01 + d21) % sk.K + 1) % sk.K := by
                  rw [Nat.mod_add_mod, Nat.add_assoc]
                rw [hA1, hModOf p21 d21 hp21Lt rfl, he, ← hModOf p10 d10 hp10Lt rfl]
              have hEqD : d21 + 1 = d10 := by
                have hA := hModP01 (d21 + 1) (by omega)
                have hB := hModP01 d10 hD10_lt_K
                rw [hEq] at hA; exact hA.symm.trans hB
              omega
            unfold isBothLong4444
            exact Bool.and_eq_true _ _ |>.mpr
              ⟨Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr
                ⟨beq_iff_eq.mpr h1, beq_iff_eq.mpr h2⟩, bne_iff_ne.mpr h3⟩, bne_iff_ne.mpr h4⟩
          have hW1EqVR : (st (idxC p01)).vR = w1 := ((hW1Arc h01ne).1).symm
          have hDss1 : sk.dssDeep.getD p01 0 = 1 := by rw [hAtP01.2.1, ite_eq_right h01ne]
          have hCR1 : cRing D hT ha0 hK sh ⟨p01, hp01Lt⟩ = C.vertex (idxC p01) :=
            cRing_eq_C_vertex D hT ha0 hK sh hCLen s0 hShRing p01 hp01Lt
          have hCR2 : cRing D hT ha0 hK sh ⟨(p01 + 1) % sk.K, Nat.mod_lt _ hKPos⟩ = (st (idxC p01)).sNext := by
            rw [cRing_eq_C_vertex D hT ha0 hK sh hCLen s0 hShRing _ (Nat.mod_lt _ hKPos), ← hNext (idxC p01)]
            congr 1; apply Fin.ext; rw [finRotate_val]; dsimp [idxC]
            rw [hModC, hModC, hModC, Nat.add_mod_mod, Nat.mod_add_mod]; congr 1
          have hDeg2 := hDssMid hBL ⟨p01, hp01Lt⟩ hDss1 (st (idxC p01)).fOut w1 (st (idxC p01)).fOut_dss hw1M
            (by rw [hCR1, (st (idxC p01)).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (by rw [hCR2, (st (idxC p01)).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            (by rw [← hW1EqVR, (st (idxC p01)).fOut_val]; exact Finset.mem_insert_self _ _)
          omega
  -- Now `w0, w1, w2` are pairwise distinct, `DeepSites D = {w0, w1, w2}`, hence `w1' = w1`.
  let w1 := hPair01.choose
  let f01 := hPair01.choose_spec.choose
  let f12 := hPair01.choose_spec.choose_spec.choose
  have hP01S := hPair01.choose_spec.choose_spec.choose_spec
  have hw1M : w1 ∈ DeepSites D := hP01S.1
  have hf01M : f01 ∈ ddsFaces D := hP01S.2.1
  have hf12M : f12 ∈ ddsFaces D := hP01S.2.2.1
  have hw10 : w1 ≠ w0 := hP01S.2.2.2.1
  have hw21 : w2 ≠ w1 := hP01S.2.2.2.2.1
  have hd01 := hP01S.2.2.2.2.2.1
  have hd12 := hP01S.2.2.2.2.2.2.1
  have hW1Arc := hP01S.2.2.2.2.2.2.2
  let w1' := hPair21.choose
  let f21 := hPair21.choose_spec.choose
  let f10 := hPair21.choose_spec.choose_spec.choose
  have hP21S := hPair21.choose_spec.choose_spec.choose_spec
  have hw1'M : w1' ∈ DeepSites D := hP21S.1
  have hf21M : f21 ∈ ddsFaces D := hP21S.2.1
  have hf10M : f10 ∈ ddsFaces D := hP21S.2.2.1
  have hw1'2 : w1' ≠ w2 := hP21S.2.2.2.1
  have hw01' : w0 ≠ w1' := hP21S.2.2.2.2.1
  have hd21 := hP21S.2.2.2.2.2.1
  have hd10 := hP21S.2.2.2.2.2.2.1
  have hW1'Arc := hP21S.2.2.2.2.2.2.2
  have hDeepEq : DeepSites D = {w0, w1, w2} :=
    (Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [DeepSites_card, hD3, Finset.card_insert_of_notMem (by simp [hw10.symm, hw02]),
            Finset.card_pair hw21.symm])).symm
  have hw1'Eq : w1' = w1 := by
    have hm : w1' ∈ DeepSites D := hw1'M; rw [hDeepEq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd h.symm hw01'
    · exact h
    · exact absurd h hw1'2
  have hd21' : dirE f21 = {(C.vertex (idxC p21), w1), (w1, w2), (w2, C.vertex (idxC p21))} := by
    change dirE f21 = {(C.vertex (idxC p21), w1'), (w1', w2), (w2, C.vertex (idxC p21))} at hd21
    rw [hw1'Eq] at hd21; exact hd21
  have hd10' : dirE f10 = {(C.vertex (idxC p10), w0), (w0, w1), (w1, C.vertex (idxC p10))} := by
    change dirE f10 = {(C.vertex (idxC p10), w0), (w0, w1'), (w1', C.vertex (idxC p10))} at hd10
    rw [hw1'Eq] at hd10; exact hd10
  have hW1'Arc' : p21 ≠ p10 → w1 = (st (idxC p21)).vR ∧
      ∀ j, d21 ≤ j → j < d10 → (st (idxC ((p01 + j) % sk.K))).vR = w1 := by
    intro hne; have h := hW1'Arc hne
    change w1' = _ ∧ ∀ j, d21 ≤ j → j < d10 → (st (idxC ((p01 + j) % sk.K))).vR = w1' at h
    rw [hw1'Eq] at h; exact h
  let deepMapFn : Fin sk.d → {v : Fin D.m // v ∈ DeepSites D} :=
    fun k => if k.val = 0 then ⟨w0, hw0M⟩ else if k.val = 1 then ⟨w1, hw1M⟩ else ⟨w2, hw2M⟩
  have hDeepBij : Function.Bijective deepMapFn := by
    refine (Fintype.bijective_iff_injective_and_card deepMapFn).mpr ⟨?_, by simp [hSkD, DeepSites_card, hD3]⟩
    intro a b heq; have hval := congrArg Subtype.val heq
    have := a.isLt; have := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
    by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;>
    simp [deepMapFn, ha0, ha1, hb0, hb1] at hval
    all_goals exact Fin.ext (by omega)
  let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := Equiv.ofBijective deepMapFn hDeepBij
  have hZ0 : (deepBij ⟨0 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w0 := by simp [deepBij, deepMapFn, hSkD]
  have hZ1 : (deepBij ⟨1 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w1 := by simp [deepBij, deepMapFn, hSkD]
  have hZ2 : (deepBij ⟨2 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w2 := by simp [deepBij, deepMapFn, hSkD]
  have hI2fAt (u : Nat) (hu : u < sk.Kp) : sk.i2f.getD u 0 = u := by
    have hU : u < sk.K := hKpE ▸ hu; have hSz : u < sk.i2f.size := P.hI2fSz.symm ▸ hu
    have := congrArg (fun L => L.getD u 0) hI2f
    simp [List.getD, hSz, List.getElem?_range hU] at this
    dsimp only [Array.getD]; rw [dite_eq_left hSz]; exact this
  have hCR (i : Nat) (hi : i < sk.K) : cRing D hT ha0 hK sh ⟨i, hi⟩ = C.vertex (idxC i) :=
    cRing_eq_C_vertex D hT ha0 hK sh hCLen s0 hShRing i hi
  let sddPick (i j : Nat) : D.Face :=
    if i = p01 then (if j = 0 then f01 else f12)
    else if i = p12 then f12
    else if i = p21 then (if j = 0 then f21 else f10)
    else f10
  have hPickSpec (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      let x := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
      (x.1, x.2.1) = (1, 0) ∧ sddPick i.val j.val = f01 ∧ i.val = p01 ∨
      (x.1, x.2.1) = (2, 1) ∧ sddPick i.val j.val = f12 ∧ i.val = p12 ∨
      (x.1, x.2.1) = (1, 2) ∧ sddPick i.val j.val = f21 ∧ i.val = p21 ∨
      (x.1, x.2.1) = (0, 1) ∧ sddPick i.val j.val = f10 ∧ i.val = p10 := by
    let rowOf (a : Nat) := (sk.sddEdgeNbrs.getD a #[]).toList.map fun (du, dv, _, _, _) => (du, dv)
    have hGetMap (k : Nat) (hk : k < (sk.sddEdgeNbrs.getD i.val #[]).size) :
        let x := (sk.sddEdgeNbrs.getD i.val #[]).getD k default
        (rowOf i.val).getD k (0, 0) = (x.1, x.2.1) := by
      simp only [rowOf, Array.getD, hk, ↓reduceDIte, List.getD, List.getElem?_map,
        Array.getElem?_toList, Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      rfl
    have hSzI := hRowSz i.val i.isLt
    by_cases c1 : i.val = p01
    · have hRm : rowOf i.val = if p01 = p12 then [(1, 0), (2, 1)] else [(1, 0)] := by
        rw [show rowOf i.val = rowOf p01 from congrArg rowOf c1]; exact hAtP01.2.2.2.1
      by_cases h01eq : p01 = p12
      · rw [ite_eq_left h01eq] at hRm
        have hj2 : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c1, hAtP01.2.2.1, ite_eq_left h01eq])
        by_cases hj0 : j.val = 0
        · left; refine ⟨?_, by simp [sddPick, c1, hj0], c1⟩
          have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
        · have hj1 : j.val = 1 := by omega
          right; left; refine ⟨?_, by simp [sddPick, c1, hj1], by omega⟩
          have hg := hGetMap j.val j.isLt; rw [hRm, hj1] at hg; rw [hj1, ← hg]; simp [List.getD]
      · rw [ite_eq_right h01eq] at hRm
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c1, hAtP01.2.2.1, ite_eq_right h01eq]))
        left; refine ⟨?_, by simp [sddPick, c1, hj0], c1⟩
        have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
    · by_cases c2 : i.val = p12
      · have h01ne : p01 ≠ p12 := fun h => c1 (c2.trans h.symm)
        have hRm : rowOf i.val = [(2, 1)] := by
          rw [show rowOf i.val = rowOf p12 from congrArg rowOf c2]; exact (hAtP12 h01ne).2.2.2.1
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c2, (hAtP12 h01ne).2.2.1]))
        right; left; refine ⟨?_, by simp [sddPick, ite_eq_right c1, ite_eq_left c2], c2⟩
        have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
      · by_cases c3 : i.val = p21
        · have hRm : rowOf i.val = if p21 = p10 then [(1, 2), (0, 1)] else [(1, 2)] := by
            rw [show rowOf i.val = rowOf p21 from congrArg rowOf c3]; exact hAtP21.2.2.2
          by_cases h21eq : p21 = p10
          · rw [ite_eq_left h21eq] at hRm
            have hj2 : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c3, hAtP21.2.2.1, ite_eq_left h21eq])
            by_cases hj0 : j.val = 0
            · right; right; left; refine ⟨?_, by simp [sddPick, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, hj0], c3⟩
              have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
            · have hj1 : j.val = 1 := by omega
              right; right; right; refine ⟨?_, by simp [sddPick, ite_eq_right c1, ite_eq_right c2, hj1], by omega⟩
              have hg := hGetMap j.val j.isLt; rw [hRm, hj1] at hg; rw [hj1, ← hg]; simp [List.getD]
          · rw [ite_eq_right h21eq] at hRm
            have hj0 : j.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c3, hAtP21.2.2.1, ite_eq_right h21eq]))
            right; right; left; refine ⟨?_, by simp [sddPick, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, hj0], c3⟩
            have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
        · by_cases c4 : i.val = p10
          · have h21ne : p21 ≠ p10 := fun h => c3 (c4.trans h.symm)
            have hRm : rowOf i.val = [(0, 1)] := by
              rw [show rowOf i.val = rowOf p10 from congrArg rowOf c4]; exact (hAtP10 h21ne).2.2.2
            have hj0 : j.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq j.isLt (by rw [hSzI, c4, (hAtP10 h21ne).2.2.1]))
            right; right; right; refine ⟨?_, by simp [sddPick, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3], c4⟩
            have hg := hGetMap j.val j.isLt; rw [hRm, hj0] at hg; rw [hj0, ← hg]; simp [List.getD]
          · exact absurd (Nat.lt_of_lt_of_eq j.isLt (hAt3 i.val i.isLt c1 c2 c3 c4).2.2) (Nat.not_lt_zero _)
  refine
    { hdPos := by omega
      deepBij := deepBij
      dddFace := fun j => Fin.elim0 (j.cast hDDD0)
      sddFace := fun i j => sddPick i.val j.val
      dssFace := fun u => (st (idxC u.val)).fOut
      earFace := fun e => Fin.elim0 (e.cast hEars0)
      hDDD_dir := fun j => Fin.elim0 (j.cast hDDD0)
      hDDD_inj := fun j => Fin.elim0 (j.cast hDDD0)
      hSDD_dir := fun i j => by
        have hP := hPickSpec i j
        rcases hx : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, _, _, _⟩
        rw [hx] at hP; dsimp only at hP ⊢
        rcases hP with ⟨huv, hf, hi⟩ | ⟨huv, hf, hi⟩ | ⟨huv, hf, hi⟩ | ⟨huv, hf, hi⟩
        · cases huv; rw [hf, hZ1, hZ0, show i = ⟨p01, hp01Lt⟩ from Fin.ext hi, hCR p01 hp01Lt]; exact hd01
        · cases huv; rw [hf, hZ2, hZ1, show i = ⟨p12, hp12Lt⟩ from Fin.ext hi, hCR p12 hp12Lt]; exact hd12
        · cases huv; rw [hf, hZ1, hZ2, show i = ⟨p21, hp21Lt⟩ from Fin.ext hi, hCR p21 hp21Lt]; exact hd21'
        · cases huv; rw [hf, hZ0, hZ1, show i = ⟨p10, hp10Lt⟩ from Fin.ext hi, hCR p10 hp10Lt]; exact hd10'
      hSDD_inj := fun i1 i2 j1 j2 heq => by
        have hP1 := hPickSpec i1 j1; have hP2 := hPickSpec i2 j2
        have hDirDisj (a b c d : Fin D.m) (sa sb : Fin D.m)
            (h1 : dirE (sddPick i1.val j1.val) = {(sa, a), (a, b), (b, sa)})
            (h2 : dirE (sddPick i2.val j2.val) = {(sb, c), (c, d), (d, sb)})
            (haD : a ∈ DeepSites D) (hbD : b ∈ DeepSites D) (hcD : c ∈ DeepSites D) (hdD : d ∈ DeepSites D)
            (hsB : sb ∈ ShellSites D) (hNe : (a, b) ≠ (c, d)) : False := by
          have hM : (a, b) ∈ dirE (sddPick i2.val j2.val) := by rw [← heq, h1]; simp
          rw [h2] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨h, _⟩ | ⟨hA, hB⟩ | ⟨_, h⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hsB) haD
          · exact hNe (Prod.ext hA hB)
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (h.symm ▸ hsB) hbD
        rcases hP1 with ⟨huv1, hf1, hi1⟩ | ⟨huv1, hf1, hi1⟩ | ⟨huv1, hf1, hi1⟩ | ⟨huv1, hf1, hi1⟩ <;>
        rcases hP2 with ⟨huv2, hf2, hi2⟩ | ⟨huv2, hf2, hi2⟩ | ⟨huv2, hf2, hi2⟩ | ⟨huv2, hf2, hi2⟩
        · have hiEq : i1 = i2 := Fin.ext (hi1.trans hi2.symm)
          subst hiEq; refine ⟨rfl, ?_⟩
          by_cases h01eq : p01 = p12
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP01.2.2.1, ite_eq_left h01eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP01.2.2.1, ite_eq_left h01eq])
            by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
            · omega
            · exfalso
              exact hDirDisj w1 w0 w2 w1 _ _ (by simp [sddPick, hi1, h1]; exact hd01) (by simp [sddPick, hi1, h2]; exact hd12) hw1M hw0M hw2M hw1M (hCShell _) (by simp [hw21.symm])
            · exfalso
              exact hDirDisj w2 w1 w1 w0 _ _ (by simp [sddPick, hi1, h1]; exact hd12) (by simp [sddPick, hi1, h2]; exact hd01) hw2M hw1M hw1M hw0M (hCShell _) (by simp [hw21])
            · omega
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP01.2.2.1, ite_eq_right h01eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP01.2.2.1, ite_eq_right h01eq])
            omega
        · exact False.elim (hDirDisj w1 w0 w2 w1 _ _ (by rw [hf1]; exact hd01) (by rw [hf2]; exact hd12) hw1M hw0M hw2M hw1M (hCShell _) (by simp [hw21.symm]))
        · exact False.elim (hDirDisj w1 w0 w1 w2 _ _ (by rw [hf1]; exact hd01) (by rw [hf2]; exact hd21') hw1M hw0M hw1M hw2M (hCShell _) (by simp [hw02]))
        · exact False.elim (hDirDisj w1 w0 w0 w1 _ _ (by rw [hf1]; exact hd01) (by rw [hf2]; exact hd10') hw1M hw0M hw0M hw1M (hCShell _) (by simp [hw10]))
        · exact False.elim (hDirDisj w2 w1 w1 w0 _ _ (by rw [hf1]; exact hd12) (by rw [hf2]; exact hd01) hw2M hw1M hw1M hw0M (hCShell _) (by simp [hw21]))
        · have hiEq : i1 = i2 := Fin.ext (hi1.trans hi2.symm)
          subst hiEq; refine ⟨rfl, ?_⟩
          by_cases h01eq : p01 = p12
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, ← h01eq, hAtP01.2.2.1, ite_eq_left h01eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, ← h01eq, hAtP01.2.2.1, ite_eq_left h01eq])
            by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
            · omega
            · exfalso
              exact hDirDisj w1 w0 w2 w1 _ _ (by simp [sddPick, hi1, ← h01eq, h1]; exact hd01) (by simp [sddPick, hi1, ← h01eq, h2]; exact hd12) hw1M hw0M hw2M hw1M (hCShell _) (by simp [hw21.symm])
            · exfalso
              exact hDirDisj w2 w1 w1 w0 _ _ (by simp [sddPick, hi1, ← h01eq, h1]; exact hd12) (by simp [sddPick, hi1, ← h01eq, h2]; exact hd01) hw2M hw1M hw1M hw0M (hCShell _) (by simp [hw21])
            · omega
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, (hAtP12 h01eq).2.2.1])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, (hAtP12 h01eq).2.2.1])
            omega
        · exact False.elim (hDirDisj w2 w1 w1 w2 _ _ (by rw [hf1]; exact hd12) (by rw [hf2]; exact hd21') hw2M hw1M hw1M hw2M (hCShell _) (by simp [hw21]))
        · exact False.elim (hDirDisj w2 w1 w0 w1 _ _ (by rw [hf1]; exact hd12) (by rw [hf2]; exact hd10') hw2M hw1M hw0M hw1M (hCShell _) (by simp [hw02.symm]))
        · exact False.elim (hDirDisj w1 w2 w1 w0 _ _ (by rw [hf1]; exact hd21') (by rw [hf2]; exact hd01) hw1M hw2M hw1M hw0M (hCShell _) (by simp [hw02.symm]))
        · exact False.elim (hDirDisj w1 w2 w2 w1 _ _ (by rw [hf1]; exact hd21') (by rw [hf2]; exact hd12) hw1M hw2M hw2M hw1M (hCShell _) (by simp [hw21.symm]))
        · have hiEq : i1 = i2 := Fin.ext (hi1.trans hi2.symm)
          subst hiEq; refine ⟨rfl, ?_⟩
          by_cases h21eq : p21 = p10
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP21.2.2.1, ite_eq_left h21eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP21.2.2.1, ite_eq_left h21eq])
            by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
            · omega
            · exfalso
              exact hDirDisj w1 w2 w0 w1 _ _ (by simp [sddPick, hi1, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h1]; exact hd21') (by simp [sddPick, hi1, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h2]; exact hd10') hw1M hw2M hw0M hw1M (hCShell _) (by simp [hw10])
            · exfalso
              exact hDirDisj w0 w1 w1 w2 _ _ (by simp [sddPick, hi1, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h1]; exact hd10') (by simp [sddPick, hi1, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h2]; exact hd21') hw0M hw1M hw1M hw2M (hCShell _) (by simp [hw10.symm])
            · omega
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP21.2.2.1, ite_eq_right h21eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, hAtP21.2.2.1, ite_eq_right h21eq])
            omega
        · exact False.elim (hDirDisj w1 w2 w0 w1 _ _ (by rw [hf1]; exact hd21') (by rw [hf2]; exact hd10') hw1M hw2M hw0M hw1M (hCShell _) (by simp [hw10]))
        · exact False.elim (hDirDisj w0 w1 w1 w0 _ _ (by rw [hf1]; exact hd10') (by rw [hf2]; exact hd01) hw0M hw1M hw1M hw0M (hCShell _) (by simp [hw10.symm]))
        · exact False.elim (hDirDisj w0 w1 w2 w1 _ _ (by rw [hf1]; exact hd10') (by rw [hf2]; exact hd12) hw0M hw1M hw2M hw1M (hCShell _) (by simp [hw02]))
        · exact False.elim (hDirDisj w0 w1 w1 w2 _ _ (by rw [hf1]; exact hd10') (by rw [hf2]; exact hd21') hw0M hw1M hw1M hw2M (hCShell _) (by simp [hw10.symm]))
        · have hiEq : i1 = i2 := Fin.ext (hi1.trans hi2.symm)
          subst hiEq; refine ⟨rfl, ?_⟩
          by_cases h21eq : p21 = p10
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, ← h21eq, hAtP21.2.2.1, ite_eq_left h21eq])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, ← h21eq, hAtP21.2.2.1, ite_eq_left h21eq])
            by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
            · omega
            · exfalso
              exact hDirDisj w1 w2 w0 w1 _ _ (by simp [sddPick, hi1, ← h21eq, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h1]; exact hd21') (by simp [sddPick, hi1, ← h21eq, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h2]; exact hd10') hw1M hw2M hw0M hw1M (hCShell _) (by simp [hw10])
            · exfalso
              exact hDirDisj w0 w1 w1 w2 _ _ (by simp [sddPick, hi1, ← h21eq, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h1]; exact hd10') (by simp [sddPick, hi1, ← h21eq, hAtP01.2.2.2.2.1.symm, hNe12_21.symm, h2]; exact hd21') hw0M hw1M hw1M hw2M (hCShell _) (by simp [hw10.symm])
            · omega
          · have hJ1 := Nat.lt_of_lt_of_eq j1.isLt (by rw [hRowSz i1.val i1.isLt, hi1, (hAtP10 h21eq).2.2.1])
            have hJ2 := Nat.lt_of_lt_of_eq j2.isLt (by rw [hRowSz i1.val i1.isLt, hi1, (hAtP10 h21eq).2.2.1])
            omega
      hDSS_dir := fun u => by
        have hKpPos : 0 < sk.Kp := by omega
        have huK : u.val < sk.K := hKpE ▸ u.isLt
        have hu1K : (u.val + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
        dsimp only
        rw [hI2fAt u.val u.isLt, hI2fAt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)]
        simp only [hKpE]
        have hF1 : (⟨u.val % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨u.val, huK⟩ := Fin.ext (Nat.mod_eq_of_lt huK)
        have hF2 : (⟨(u.val + 1) % sk.K % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = ⟨(u.val + 1) % sk.K, hu1K⟩ := Fin.ext (Nat.mod_eq_of_lt hu1K)
        rw [hF1, hF2, hCR u.val huK, hCR ((u.val + 1) % sk.K) hu1K]
        have hNextU : (st (idxC u.val)).sNext = C.vertex (idxC ((u.val + 1) % sk.K)) := by
          rw [← hNext (idxC u.val)]; congr 1; apply Fin.ext
          rw [finRotate_val]; dsimp [idxC]; rw [hModC, hModC, hModC, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
        let j := (u.val + sk.K - p01) % sk.K
        have hjLt : j < sk.K := Nat.mod_lt _ hKPos
        have hjEq : (p01 + j) % sk.K = u.val := hModOf u.val j huK rfl
        have hZ : (deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by omega)⟩).val = (st (idxC u.val)).vR := by
          rw [← hjEq, hDssForm j hjLt]
          by_cases c1 : j < d12
          · rw [ite_eq_left c1, hZ1]
            have h01ne : p01 ≠ p12 := fun h => by have := hD12_eq0_iff.mpr h; omega
            exact ((hW1Arc h01ne).2 j c1).symm
          · rw [ite_eq_right c1]
            by_cases c2 : j < d21
            · rw [ite_eq_left c2, hZ2]
              have := (hRunW2 (j - d12) (by omega)).1; rw [ite_eq_left (by omega : j - d12 < d21 - d12)] at this
              rw [show d12 + (j - d12) = j by omega, hModOf p12 d12 hp12Lt rfl] at this; exact this.symm
            · rw [ite_eq_right c2]
              by_cases c3 : j < d10
              · rw [ite_eq_left c3, hZ1]
                have h21ne : p21 ≠ p10 := fun h => by have := hD21_eq_D10_iff.mpr h; omega
                exact ((hW1'Arc' h21ne).2 j (by omega) c3).symm
              · rw [ite_eq_right c3, hZ0]
                have := (hRunW0 (j - d10) (by omega)).1; rw [ite_eq_left (by omega : j - d10 < sk.K - d10)] at this
                rw [show d10 + (j - d10) = j by omega, hModOf p10 d10 hp10Lt rfl] at this; exact this.symm
        rw [hZ, ← hNextU]; exact fOut_dir_eq_o (hCShell (idxC u.val)) (st (idxC u.val))
      hDSS_inj := fun u1 u2 heq => by
        dsimp only at heq
        have h1K : u1.val < sk.K := hKpE ▸ u1.isLt; have h2K : u2.val < sk.K := hKpE ▸ u2.isLt
        have hM : (C.vertex (idxC u1.val), (st (idxC u1.val)).sNext) ∈ dirE (st (idxC u2.val)).fOut := by
          rw [← heq]; simpa only [dirE] using (st (idxC u1.val)).fOut_dir
        rw [fOut_dir_eq_o (hCShell _) _] at hM
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
        rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
        · exact Fin.ext (hIdxInj u1.val u2.val h1K h2K (C.vertex_injective hA))
        · have hS : (st (idxC u1.val)).sNext = C.vertex (idxC ((u1.val + 1) % sk.K)) := by
            rw [← hNext]; congr 1; apply Fin.ext; rw [finRotate_val]; dsimp [idxC]
            rw [hModC, hModC, hModC, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
          exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hS ▸ hCShell _) (hB.symm ▸ (st (idxC u2.val)).vR_mem))
        · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell _) (hA ▸ (st (idxC u2.val)).vR_mem))
      hEar_dir := fun e => Fin.elim0 (e.cast hEars0)
      hEar_inj := fun e => Fin.elim0 (e.cast hEars0) }

/-! ### Section 3E: Universal `d = 3, cSS = 1` (`K_3 + ear`) Core Alignment (`P01 (6,62)`, `P07 (9,61)`) -/

lemma dirSet_cyc_o {α : Type*} [DecidableEq α] (a b c : α) :
    ({(b, c), (c, a), (a, b)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} ∧
    ({(c, a), (a, b), (b, c)} : Finset (α × α)) = {(a, b), (b, c), (c, a)} :=
  ⟨by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
   by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

lemma dss_mem_central_o (D : C30) (f : D.Face) (hf : f ∈ dssFaces D) :
    f ∈ centralFaces D := by
  have h1 := (Finset.mem_filter.mp hf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
  by_cases hzv : z = v
  · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
  · have hSub := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
      (mem_neighbors.mpr (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
    rwa [shell_union_deep_eq_interior D] at hSub

lemma dds_mem_central_o (D : C30) (f : D.Face) (hf : f ∈ ddsFaces D) :
    f ∈ centralFaces D := by
  have h2 := (Finset.mem_filter.mp hf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
  by_cases hzv : z = v
  · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
  · have hSub := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1
      (mem_neighbors.mpr (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv))
    rwa [shell_union_deep_eq_interior D] at hSub

lemma ddd_mem_central_o (D : C30) (f : D.Face) (hf : f ∈ dddFaces D) :
    f ∈ centralFaces D :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((mem_dddFaces_iff D f).mp hf).trans (DeepSites_subset_interior D)⟩

lemma centralFaces_card_partition_o (D : C30) :
    (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
  have hEq : centralFaces D = (sssFaces D ∪ dssFaces D) ∪ (ddsFaces D ∪ dddFaces D) := by
    ext f
    simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf
      have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
      interval_cases (f.val ∩ DeepSites D).card
      · exact Or.inl (Or.inl ⟨hf, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((⟨hf, _⟩ | hc) | (hc | hc))
      · exact hf
      · exact dss_mem_central_o D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · exact dds_mem_central_o D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · exact ddd_mem_central_o D f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hDisj (a b : ℕ) (hab : a ≠ b) (S1 S2 : Finset D.Face)
      (h1 : ∀ f ∈ S1, (f.val ∩ DeepSites D).card = a)
      (h2 : ∀ f ∈ S2, (f.val ∩ DeepSites D).card = b) : Disjoint S1 S2 :=
    Finset.disjoint_left.mpr fun f hf1 hf2 => hab ((h1 f hf1).symm.trans (h2 f hf2))
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
  · ring
  · exact hDisj 2 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun f hf => (Finset.mem_filter.mp hf).2)
  · exact hDisj 0 1 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun f hf => (Finset.mem_filter.mp hf).2)
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hDisj 0 2 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2),
         hDisj 0 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hDisj 1 2 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2),
         hDisj 1 3 (by decide) _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
           (fun f hf => (Finset.mem_filter.mp hf).2)⟩⟩

lemma mem_central_or_sso_of_two_shell_o (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hCleanOOO : oooBoundaryEdges D = ∅)
    {f : D.Face} {s w : Fin D.m} (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
    (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) :
    f ∈ centralFaces D ∨
      f ∈ ssoFaces (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) := by
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) P hCleanOOO
  have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
    rw [hPart.2.2.2]; exact Finset.mem_univ f
  rcases Finset.mem_union.mp hfMem with h12 | h3
  · exact Finset.mem_union.mp h12
  · exfalso
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
    have hApexSh : boundaryEdgeApex D k ∈ ShellSites D := by
      rcases boundaryEdgeApex_mem_boundary_or_shell D k with hb | hsh
      · exfalso
        have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
        rw [hCleanOOO] at hk; exact Finset.notMem_empty k hk
      · exact hsh
    rw [boundaryEdgeFace_val D k] at hsf hwf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsf hwf
    have hNotB (x : Fin D.m) (hx : x ∈ ShellSites D) : ∀ b : Fin D.B, x ≠ D.boundary.owner b :=
      fun b heq => Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (heq ▸ D.boundary.owner_boundary b) hx
    have hsA : s = boundaryEdgeApex D k := by
      rcases hsf with h | h | h
      · exact (hNotB s hs k h).elim
      · exact (hNotB s hs _ h).elim
      · exact h
    have hwA : w = boundaryEdgeApex D k := by
      rcases hwf with h | h | h
      · exact (hNotB w hw k h).elim
      · exact (hNotB w hw _ h).elim
      · exact h
    exact hne (hsA.trans hwA.symm)

lemma fOut_injective_of_star_o (D : C30) {C : SimpleCycle (deepRingEdges D)}
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) :
    Function.Injective (fun i : Fin C.length => (st i).fOut) := by
  intro i j hij; dsimp only at hij
  have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
      {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
    have h1 := (st i).fOut_val; rw [← hNext i] at h1
    have h2 := (st j).fOut_val; rw [← hNext j] at h2
    rw [← h1, ← h2, hij]
  have hEdgeI := (st i).fOut_dir; rw [← hNext i, hij] at hEdgeI
  have hEdgeJ := fOut_dir_eq_o (hS j) (st j); rw [← hNext j] at hEdgeJ
  have hM : (C.vertex i, C.vertex (finRotate C.length i)) ∈ dirE (st j).fOut := by
    simpa only [dirE] using hEdgeI
  rw [hEdgeJ] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
  rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
  · exact C.vertex_injective hA
  · exact (not_mem_pair_of_disj (disjoint_shell_deep D) (hB ▸ hS _) (st j).vR_mem).elim
  · exact (not_mem_pair_of_disj (disjoint_shell_deep D) (hA ▸ hS _) (st j).vR_mem).elim

lemma deepRing_base_props_o (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) :
    ∃ (C : SimpleCycle (deepRingEdges D)) (_ : ∀ i : Fin C.length, C.vertex i ∈ deepShellSites D)
      (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)),
      Finset.univ.image C.vertex = deepShellSites D ∧
      C.length = (deepShellSites D).card ∧
      4 ≤ C.length ∧
      (∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) ∧
      (∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev) ∧
      (∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL) ∧
      Function.Injective (fun i : Fin C.length => (st i).fOut) ∧
      (∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF) ∧
      (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card ∧
      (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) :=
    Classical.choice (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hCLen : C.length = (deepShellSites D).card := by
    have := congrArg Finset.card hCov.1
    rw [Finset.card_image_of_injective _ C.vertex_injective, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D := by
    rw [← hCov.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm
    exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hE : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ deepRingEdges D := by
      have h := C.edge_mem ((finRotate C.length).symm i)
      rwa [(finRotate C.length).apply_symm_apply i] at h
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.incoming (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm
    exact congrArg Prod.fst hm
  have hFOutEq (i : Fin C.length) : (st i).fOut = (st (finRotate C.length i)).fIn := by
    have h1 : (C.vertex i, C.vertex (finRotate C.length i)) ∈
        directedEdges (positiveTriangle (st i).fOut) := by rw [hNext i]; exact (st i).fOut_dir
    have h2 : (C.vertex i, C.vertex (finRotate C.length i)) ∈
        directedEdges (positiveTriangle (st (finRotate C.length i)).fIn) := by
      have hP := hPrev (finRotate C.length i)
      rw [(finRotate C.length).symm_apply_apply i] at hP
      rw [hP]; exact (st (finRotate C.length i)).fIn_dir
    exact directed_edge_unique D.normalizedCover _ _ _ h1 h2
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hSet : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i)
      rw [(finRotate C.length).symm_apply_apply i] at hP; rw [← hP] at h2
      rw [← h1, ← h2, hFOutEq i]
    have hRmem : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i,
        C.vertex (finRotate C.length i)} : Finset (Fin D.m)) := by rw [← hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
    rcases hRmem with hEq | h1 | h2
    · exact hEq
    · exact (not_mem_pair_of_disj (disjoint_shell_deep D) (h1.symm ▸ hS i) (st i).vR_mem).elim
    · exact (not_mem_pair_of_disj (disjoint_shell_deep D) (h2.symm ▸ hS (finRotate C.length i)) (st i).vR_mem).elim
  have hFOutInj := fOut_injective_of_star_o D hS hNext
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := by
    intro f hf
    have hCard := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have hC := congrArg Finset.card (Finset.sdiff_union_inter f.val (DeepSites D))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), f.card, hCard] at hC; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsMem : s ∈ f.val \ DeepSites D := by rw [hsEq]; simp
    have hsF := (Finset.mem_sdiff.mp hsMem).1
    have hsND := (Finset.mem_sdiff.mp hsMem).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [hCard]; omega)
    have hzs : z ≠ s := fun h => hsND (h ▸ (Finset.mem_inter.mp hz).2)
    have hadj := adjacent_of_face D f hzs (Finset.mem_inter.mp hz).1 hsF
    have hsI := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
    have hsDS : s ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hsI).resolve_right hsND, z, (Finset.mem_inter.mp hz).2, hadj.symm⟩
    rw [← hCov.1] at hsDS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsDS
    refine ⟨i, ((st i).ddsF_iff f).mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsF⟩, hf⟩), ?_⟩
    intro j hj
    have hInc := Finset.mem_inter.mp (((st j).ddsF_iff f).mp hj)
    have hMemS : C.vertex j ∈ f.val \ DeepSites D :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hInc.1).2, Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    rw [hsEq, Finset.mem_singleton] at hMemS
    exact C.vertex_injective hMemS
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    have hCardEq (i : Fin C.length) : (st i).ddsF.length = (st i).ddsF.toFinset.card :=
      (List.toFinset_card_of_nodup (st i).ddsF_nodup).symm
    simp_rw [hCardEq]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length)) : Set (Fin C.length))
        (fun i => (st i).ddsF.toFinset) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun f hfi hfj => by
        obtain ⟨k, _, hkU⟩ := hDdsUniq f (Finset.mem_inter.mp (((st i).ddsF_iff f).mp (List.mem_toFinset.mp hfi))).2
        exact hij ((hkU i (List.mem_toFinset.mp hfi)).trans (hkU j (List.mem_toFinset.mp hfj)).symm)
    have hUn : Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) = ddsFaces D := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨i, hf⟩ => (Finset.mem_inter.mp (((st i).ddsF_iff f).mp hf)).2,
             fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩⟩
    rw [← Finset.card_biUnion hDisj, hUn]
  have hEulerD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1
  exact ⟨C, hDS, st, hCov.1, hCLen, hCov.2, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩

lemma idx_rot_eq_o (s0 L n r : Nat) (hn : n = L) :
    ((s0 + r % L) % n + 1) % n = (s0 + (r + 1) % L) % n := by
  subst hn
  calc ((s0 + r % n) % n + 1) % n
      = (s0 + r % n + 1) % n := Nat.mod_add_mod _ _ _
    _ = (s0 + (r % n + 1)) % n := by rw [Nat.add_assoc]
    _ = (s0 + (r + 1)) % n := by rw [Nat.add_mod s0 (r % n + 1), Nat.mod_add_mod r n 1, ← Nat.add_mod]
    _ = (s0 + (r + 1) % n) % n := by rw [Nat.add_mod_mod]

lemma sameCycTriB_imp {a b c x y z : Nat}
    (h : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.sameCycTriB (a, b, c) (x, y, z) = true) :
    (a = x ∧ b = y ∧ c = z) ∨ (b = x ∧ c = y ∧ a = z) ∨ (c = x ∧ a = y ∧ b = z) := by
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.sameCycTriB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Companion `hHShellFm = 2` lemma for Engine-3 (`skelS3CoverAlignE3_of_coreAlign`) on any
`d = 3, cSS = 1` skeleton. -/
theorem d3_cSS1_earFm_hShell2
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hC1 : checkD3CSS1Core sk = true)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList)
    (modeId : Nat) (hMode : modeId = 4 ∨ modeId = 5) :
    let _P := skelS3WFProps_of_check hWF
    let hCSS1 : sk.cSS = 1 := by
      unfold checkD3CSS1Core at hC1
      cases hE : sk.ears.toList with
      | nil => simp [hE] at hC1
      | cons p tl => cases tl with
        | cons _ _ => simp [hE] at hC1
        | nil => simp only [hE, Bool.and_eq_true, beq_iff_eq] at hC1; exact hC1.1.1.1.1.1.1.1.1.1.1.2
    interiorNeighborCount D (cRing D hT ha0 hK sh
      ⟨(mkSkelMetaS3 sk modeId).fm, (dssAtFull_ear_spec hWF hCSS1 hMode).2.2.2.2.2.2.2.2.2.2⟩) = 2 := by
  intro P hCSS1
  obtain ⟨rep, fm, hEL, _, _, _, _, _, hFmDeg2⟩ := P.hCSS1_ear hCSS1
  have hIsE : (modeId == 4 || modeId == 5) = true := by rcases hMode with rfl | rfl <;> rfl
  have hFmEq : (mkSkelMetaS3 sk modeId).fm = fm := by
    unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
    have h0 : sk.ears[0]? = some (rep, fm) := by
      have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
      simpa [Array.getElem?_toList] using this
    simp [h0]
  have hFmLt : fm < sk.K := by
    have := (dssAtFull_ear_spec hWF hCSS1 hMode).2.2.2.2.2.2.2.2.2.2
    rwa [hFmEq] at this
  have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = sk.K := by
    unfold canonicalDihedralHShell DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell; simp
  have hGetL : sk.hShell.toList.getD fm 0 = sk.hShell.getD fm 0 := by
    simp [List.getD, Array.getD, P.hHSz, hFmLt]
  have hGetD : (canonicalDihedralHShell D hT ha0 hK sh false).getD fm 0 =
      (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD fm 0 := by
    simp [List.getD, Array.getD, hHSz, hFmLt]
  have hIntEq : interiorNeighborCount D (cRing D hT ha0 hK sh ⟨fm, hFmLt⟩) = sk.hShell.getD fm 0 := by
    rw [← hGetL, ← hHShell, ← hGetD, ← DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.extractedHShell_rotatePatch_eq D hT ha0 hK sh,
      DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D _ (by omega : fm < shellCount D) 0]
    congr 1
    have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨fm, hFmLt⟩
    unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
    exact hS.symm
  rw [show (⟨(mkSkelMetaS3 sk modeId).fm, _⟩ : Fin sk.K) = ⟨fm, hFmLt⟩ from Fin.ext hFmEq, hIntEq, hFmDeg2]

set_option maxHeartbeats 2400000 in
/-- **Unconditional `d = 3, cSS = 1` (`K_3 + ear`) Core Alignment** covering all `28/28`
`cSS = 1` skeletons in `P01 (6,62)` and `P07 (9,61)`. -/
noncomputable def d3_cSS1_coreAlign_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hC1 : checkD3CSS1Core sk = true)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList) :
    SkelS3CoreAlign D hT ha0 sk hK sh hWF := by
  have P := skelS3WFProps_of_check hWF
  have hKPos : 0 < sk.K := by have := P.hK3; omega
  have hC1' := hC1
  unfold checkD3CSS1Core at hC1'
  cases hEars : sk.ears.toList with
  | nil => rw [hEars] at hC1'; cases hC1'
  | cons p tl =>
    cases tl with
    | cons _ _ => rw [hEars] at hC1'; cases hC1'
    | nil =>
      rcases p with ⟨rep, fm⟩
      rw [hEars] at hC1'; dsimp only at hC1'
      simp only [Bool.and_eq_true, beq_iff_eq] at hC1'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSkD, hCSS1⟩, hKp1⟩, hDDD1⟩, hFmDeg⟩, hFmEq⟩, hFvEq⟩, hI2fEq⟩, hAdj34⟩, hSddLe1All⟩, hForm⟩, hF2iAll⟩ := hC1'
      set K := sk.K; set Kp := sk.Kp
      set fu := sk.i2f.getD rep 0
      set fv := sk.i2f.getD ((rep + 1) % Kp) 0
      set f2i := fun f => if f < fm then f else f - 1
      set hAdj := (List.range Kp).map fun u =>
        let f := sk.i2f.getD u 0
        let h := sk.hShell.getD f 0
        if f == fu || f == fv then h - 1 else h
      set dddC := sk.dddEdgeNbrs.map fun (a, b, c, _, _, _) => (Kp + a, Kp + b, Kp + c)
      set sddC := (List.range Kp).flatMap fun u =>
        let f := sk.i2f.getD u 0
        (sk.sddEdgeNbrs.getD f #[]).toList.map fun (du, dv, _, _, _) => (u, Kp + du, Kp + dv)
      set dssC := (List.range Kp).map fun u =>
        (u, (u + 1) % Kp, Kp + sk.dssDeep.getD u 0)
      set cFaces := dddC ++ sddC.toArray ++ dssC.toArray
      have hEarsSz : sk.ears.size = 1 := by
        have := congrArg List.length hEars; simpa using this
      have hRepLt : rep < Kp := by
        obtain ⟨rep', fm', hEars', _, hRepLt', _, _, _, _⟩ := P.hCSS1_ear hCSS1
        have hPF : rep' = rep ∧ fm' = fm := by rw [hEars] at hEars'; simpa using hEars'.symm
        exact hPF.1 ▸ hRepLt'
      have hFmLt : fm < K := by rw [hFmEq]; exact Nat.mod_lt _ hKPos
      have hSddSum : (sk.sddEdgeNbrs.toList.map (·.size)).sum = 3 := by
        have := P.hEuler; rw [hDDD1, hEarsSz, hSkD] at this; omega
      have hSddLe1 (i : Nat) (hi : i < K) : (sk.sddEdgeNbrs.getD i #[]).size ≤ 1 := by
        simpa using List.all_eq_true.mp hSddLe1All i (List.mem_range.mpr hi)
      have hPure1 : (pureShellSites D).card = 1 := by
        have := pureShell_pocket_conservation_of_cover D hT hm30; omega
      let hPureEx := Finset.card_eq_one.mp hPure1
      let sEar := hPureEx.choose
      have hPureEq : pureShellSites D = {sEar} := hPureEx.choose_spec
      have hEarMemP : sEar ∈ pureShellSites D := by rw [hPureEq]; simp
      have hEarShell : sEar ∈ ShellSites D := (Finset.mem_filter.mp hEarMemP).1
      have hEarNoDeep : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v :=
        (Finset.mem_filter.mp hEarMemP).2
      have hBaseEx := deepRing_base_props_o D hT hm30
      let C := hBaseEx.choose
      have hDS := hBaseEx.choose_spec.choose
      let st := hBaseEx.choose_spec.choose_spec.choose
      obtain ⟨hImgDS, hCLenDS, hGe4, hNext, hPrev, hVRL, hFOutInj, _, hSumDds, hEulerD⟩ :=
        hBaseEx.choose_spec.choose_spec.choose_spec
      have hDSSdiff : deepShellSites D = (ShellSites D).erase sEar := by
        ext s; simp only [Finset.mem_erase]
        constructor
        · intro hs; refine ⟨fun h => ?_, (Finset.mem_filter.mp hs).1⟩
          subst h; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; exact hEarNoDeep z hz ha
        · rintro ⟨hne, hsS⟩; by_contra hN
          have hP : s ∈ pureShellSites D :=
            Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩
          rw [hPureEq, Finset.mem_singleton] at hP; exact hne hP
      have hCLen : C.length = Kp := by
        rw [hCLenDS, hDSSdiff, Finset.card_erase_of_mem hEarShell, ShellSites_card, hK]; omega
      have hCNotEar (i : Fin C.length) : C.vertex i ≠ sEar := by
        have hd : C.vertex i ∈ (ShellSites D).erase sEar := by rw [← hDSSdiff]; exact hDS i
        exact (Finset.mem_erase.mp hd).1
      have hKpGe4 : 4 ≤ Kp := hCLen ▸ hGe4
      have hKGe5 : 5 ≤ K := by omega
      have hKpPos : 0 < Kp := by omega
      have hCShell (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
      let P0 := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
      let PR := rotatePatch P0 sh
      have hShRot (idxP : Fin P0.size) :
          ∃ idxR : Fin PR.size, PR.vertex idxR = P0.vertex idxP ∧
            PR.vertex (finRotate PR.size idxR) = P0.vertex (finRotate P0.size idxP) := by
        refine ⟨(rotFin P0.size sh).symm idxP, ?_, ?_⟩
        · change P0.vertex (rotFin P0.size sh ((rotFin P0.size sh).symm idxP)) = P0.vertex idxP
          simp only [Equiv.apply_symm_apply]
        · change P0.vertex (rotFin P0.size sh (finRotate P0.size ((rotFin P0.size sh).symm idxP))) =
            P0.vertex (finRotate P0.size idxP)
          rw [rotFin_finRotate, Equiv.apply_symm_apply]
      have hSzP : PR.size = K := (centralPatch_size_eq_shellCount PR).trans hK
      have hCC := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P0
      have hPart := centralFaces_card_partition_o D
      have hDssGe : Kp ≤ (dssFaces D).card := by
        have hc := Finset.card_le_card (show Finset.univ.image (fun i : Fin C.length => (st i).fOut) ⊆ dssFaces D from
          fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
        rwa [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
      have hEarIdx : ∃ tEar : Fin K, PR.vertex (tEar.cast hSzP.symm) = sEar := by
        have hEarP : sEar ∈ Finset.univ.image PR.vertex := by
          rw [PR.vertex_image]; exact Finset.mem_inter.mpr ⟨ShellSites_subset_interior D hEarShell, hEarShell⟩
        obtain ⟨idxP, _, hEq⟩ := Finset.mem_image.mp hEarP
        exact ⟨idxP.cast hSzP, (congrArg PR.vertex (Fin.ext rfl)).trans hEq⟩
      let tEar := hEarIdx.choose
      have htEar : PR.vertex (tEar.cast hSzP.symm) = sEar := hEarIdx.choose_spec
      let fEar := PR.insideFace (tEar.cast hSzP.symm)
      have hInEarF : fEar ∈ sssFaces D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, PR.inside_subset _⟩, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
        have hEarF : sEar ∈ fEar.val := by
          obtain ⟨_, _, hv, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (PR.inside_edge (tEar.cast hSzP.symm))
          rwa [htEar] at hv
        exact hEarNoDeep z hzD (adjacent_of_face D _
          (fun h => not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hEarShell) hzD) hEarF hzF)
      have hSssEq1 : (sssFaces D).card = 1 :=
        le_antisymm (by omega) (Finset.card_pos.mpr ⟨fEar, hInEarF⟩)
      have hSssEq : sssFaces D = {fEar} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hInEarF)
          (by rw [hSssEq1, Finset.card_singleton])).symm
      have hDssEqKp : (dssFaces D).card = Kp := by omega
      have hDssImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D :=
        Finset.eq_of_subset_of_card_le
          (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
          (by rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen, hDssEqKp])
      let tPrev : Fin K := ⟨(tEar.val + K - 1) % K, Nat.mod_lt _ hKPos⟩
      let tNext : Fin K := ⟨(tEar.val + 1) % K, Nat.mod_lt _ hKPos⟩
      let vP := PR.vertex (tPrev.cast hSzP.symm)
      let vN := PR.vertex (tNext.cast hSzP.symm)
      have hRotP : finRotate PR.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm := by
        apply Fin.ext; rw [finRotate_val]; dsimp [tPrev]; rw [hSzP]
        rw [Nat.mod_add_mod, show tEar.val + K - 1 + 1 = tEar.val + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt tEar.isLt]
      have hRotN : finRotate PR.size (tEar.cast hSzP.symm) = tNext.cast hSzP.symm := by
        apply Fin.ext; rw [finRotate_val]; dsimp [tNext]; simp [hSzP]
      have hF2 : PR.insideFace (tPrev.cast hSzP.symm) = fEar := by
        have hS2 : sEar ∈ (PR.insideFace (tPrev.cast hSzP.symm)).val := by
          obtain ⟨_, _, _, hw, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (PR.inside_edge (tPrev.cast hSzP.symm))
          rw [hRotP] at hw; exact htEar ▸ hw
        have hD0 : ((PR.insideFace (tPrev.cast hSzP.symm)).val ∩ DeepSites D).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D _
            (fun h => not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2)
            hS2 (Finset.mem_inter.mp hz).1)
        have hIn : PR.insideFace (tPrev.cast hSzP.symm) ∈ sssFaces D :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, PR.inside_subset _⟩, hD0⟩
        rw [hSssEq, Finset.mem_singleton] at hIn; exact hIn
      have hEarDir : dirE fEar = {(vP, sEar), (sEar, vN), (vN, vP)} := by
        have h1 : (sEar, vN) ∈ directedEdges (positiveTriangle fEar) := by
          have := PR.inside_edge (tEar.cast hSzP.symm); rwa [htEar, hRotN] at this
        have h2 : (vP, sEar) ∈ directedEdges (positiveTriangle fEar) := by
          have := PR.inside_edge (tPrev.cast hSzP.symm); rwa [hF2, hRotP, htEar] at this
        obtain ⟨_, _, hvP, _, hPE, _⟩ := directed_edge_owners D.normalizedCover fEar h2
        have hNP : vP ≠ vN := fun heq => by
          have hi := congrArg Fin.val (PR.vertex.injective heq); dsimp [tPrev, tNext] at hi
          have := tEar.isLt
          by_cases c1 : tEar.val = 0
          · rw [c1, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hi; omega
          · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi
            by_cases c2 : tEar.val + 1 < K
            · rw [Nat.mod_eq_of_lt c2] at hi; omega
            · rw [show tEar.val + 1 = K by omega, Nat.mod_self] at hi; omega
        have hEq := dir_of_two_verts_o D fEar h1 hvP hPE hNP
        exact hEq.trans (dirSet_cyc_o vP sEar vN).1
      have hEarVal : fEar.val = {vP, sEar, vN} := face_val_of_dir_o hEarDir
      have hVP_S : vP ∈ ShellSites D := (Finset.mem_inter.mp (PR.vertex_mem (tPrev.cast hSzP.symm))).2
      have hVN_S : vN ∈ ShellSites D := (Finset.mem_inter.mp (PR.vertex_mem (tNext.cast hSzP.symm))).2
      have hPE : vP ≠ sEar := by
        have hm : (vP, sEar) ∈ directedEdges (positiveTriangle fEar) := by change (vP, sEar) ∈ dirE fEar; rw [hEarDir]; simp
        obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover fEar hm
        exact h
      have hNE : vN ≠ sEar := by
        have hm : (sEar, vN) ∈ directedEdges (positiveTriangle fEar) := by change (sEar, vN) ∈ dirE fEar; rw [hEarDir]; simp
        obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover fEar hm
        exact h.symm
      have hPN : vP ≠ vN := by
        have hm : (vN, vP) ∈ directedEdges (positiveTriangle fEar) := by change (vN, vP) ∈ dirE fEar; rw [hEarDir]; simp
        obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover fEar hm
        exact h.symm
      have hDegEar : interiorNeighborCount D sEar = 2 := by
        have hRev : neighbors D.center sEar ∩ D.interiorSites ⊆ {vP, vN} := fun w hw => by
          obtain ⟨hwN, hwI⟩ := Finset.mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
          have hwS : w ∈ ShellSites D := by
            rw [← shell_union_deep_eq_interior D] at hwI
            exact (Finset.mem_union.mp hwI).resolve_right fun hwD => hEarNoDeep w hwD hadj
          obtain ⟨f, hfE, hfW⟩ := face_of_adjacent_o D hadj
          rcases mem_central_or_sso_of_two_shell_o D hT ha0 hClean hEarShell hwS hadj.1 hfE hfW with hfC | hfSSO
          · have hD0 : (f.val ∩ DeepSites D).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
              exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D f
                (fun h => not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2) hfE (Finset.mem_inter.mp hz).1)
            have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
            rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfW
            simp only [Finset.mem_insert, Finset.mem_singleton] at hfW ⊢
            exact hfW.elim Or.inl (fun h => h.elim (fun he => (hadj.1 he.symm).elim) Or.inr)
          · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
            have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
            rw [hOv] at hfE hfW
            obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hfE hfW
            simp only [Finset.mem_insert, Finset.mem_singleton] at hfE hfW ⊢
            rcases hfE with h1 | h1 | hB
            · rcases hfW with h2 | h2 | hB2
              · exact (hadj.1 (h1.trans h2.symm)).elim
              · have hi := PR.vertex.injective (h1.symm.trans htEar.symm); rw [hi, hRotN] at h2; exact Or.inr h2
              · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
            · rcases hfW with h2 | h2 | hB2
              · have hi : idxR = tPrev.cast hSzP.symm :=
                  (finRotate PR.size).injective ((PR.vertex.injective (h1.symm.trans htEar.symm)).trans hRotP.symm)
                rw [hi] at h2; exact Or.inl h2
              · exact (hadj.1 (h1.trans h2.symm)).elim
              · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
            · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
        have hSub : ({vP, vN} : Finset _) ⊆ neighbors D.center sEar ∩ D.interiorSites := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hPE.symm
              (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)), ShellSites_subset_interior D hVP_S⟩
          · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hNE.symm
              (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)), ShellSites_subset_interior D hVN_S⟩
        unfold interiorNeighborCount
        rw [Finset.eq_of_subset_of_card_le hRev (Finset.card_le_card hSub), Finset.card_pair hPN]
      have hVP_DS : vP ∈ deepShellSites D := by rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨hPE, hVP_S⟩
      have hVN_DS : vN ∈ deepShellSites D := by rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨hNE, hVN_S⟩
      have hVP_Ex : ∃ i : Fin C.length, C.vertex i = vP := by
        have hm := Finset.mem_image.mp (hImgDS ▸ hVP_DS); exact let ⟨i, _, hi⟩ := hm; ⟨i, hi⟩
      have hVN_Ex : ∃ i : Fin C.length, C.vertex i = vN := by
        have hm := Finset.mem_image.mp (hImgDS ▸ hVN_DS); exact let ⟨i, _, hi⟩ := hm; ⟨i, hi⟩
      let iEar := hVP_Ex.choose; have hiEar : C.vertex iEar = vP := hVP_Ex.choose_spec
      let iNxt := hVN_Ex.choose; have hiNxt : C.vertex iNxt = vN := hVN_Ex.choose_spec
      have hRimMatch (t : Fin K) (h1 : t ≠ tPrev) (h2 : t ≠ tEar) :
          ∃ j : Fin C.length, PR.vertex (t.cast hSzP.symm) = C.vertex j ∧
            PR.vertex (finRotate PR.size (t.cast hSzP.symm)) = C.vertex (finRotate C.length j) := by
        let f := PR.insideFace (t.cast hSzP.symm)
        have hfNotEar : f ≠ fEar := fun e => by
          have hsF : sEar ∈ f.val := by rw [e, hEarVal]; simp
          have hEd := PR.inside_edge (t.cast hSzP.symm); change _ ∈ dirE f at hEd
          rw [e, hEarDir] at hEd
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hEd
          rcases hEd with ⟨_, hB⟩ | ⟨hA, _⟩ | ⟨hA, hB⟩
          · exact h1 (Fin.ext (congrArg (fun x : Fin PR.size => x.val)
              ((finRotate PR.size).injective ((PR.vertex.injective (hB.trans htEar.symm)).trans hRotP.symm))))
          · exact h2 (Fin.ext (congrArg (fun x : Fin PR.size => x.val) (PR.vertex.injective (hA.trans htEar.symm))))
          · have hi := PR.vertex.injective hA; have hj := PR.vertex.injective hB; rw [hi] at hj
            have hv := congrArg Fin.val hj; rw [finRotate_val] at hv
            change ((tEar.val + 1) % K + 1) % PR.size = (tEar.val + K - 1) % K at hv
            rw [hSzP, Nat.mod_add_mod, Nat.add_assoc] at hv; have := tEar.isLt
            by_cases c1 : tEar.val = 0
            · rw [c1, show 0 + (1 + 1) = 2 by omega, Nat.mod_eq_of_lt (by omega : 2 < K),
                show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
            · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv
              by_cases c2 : tEar.val + 2 < K
              · rw [show tEar.val + (1 + 1) = tEar.val + 2 by omega, Nat.mod_eq_of_lt c2] at hv; omega
              · rw [show tEar.val + (1 + 1) = (tEar.val + 2 - K) + K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : tEar.val + 2 - K < K)] at hv; omega
        have hfDss : f ∈ dssFaces D := by
          have hC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, PR.inside_subset _⟩
          have hNot0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
            hfNotEar (Finset.mem_singleton.mp (hSssEq ▸ Finset.mem_filter.mpr ⟨hC, h0⟩))
          obtain ⟨_, _, hv, hw, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover f (PR.inside_edge (t.cast hSzP.symm))
          have hvS := (Finset.mem_inter.mp (PR.vertex_mem (t.cast hSzP.symm))).2
          have hwS := (Finset.mem_inter.mp (PR.vertex_mem (finRotate PR.size (t.cast hSzP.symm)))).2
          have hle1 : (f.val ∩ DeepSites D).card ≤ 1 := by
            have hSub : f.val ∩ DeepSites D ⊆ f.val \ {PR.vertex (t.cast hSzP.symm), PR.vertex (finRotate PR.size (t.cast hSzP.symm))} :=
              fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact not_mem_pair_of_disj (disjoint_shell_deep D) hvS (Finset.mem_inter.mp hz).2
                · exact not_mem_pair_of_disj (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
            have hc := Finset.card_le_card hSub
            rw [Finset.card_sdiff_of_subset (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
              f.card, Finset.card_pair hne] at hc; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← hDssImg] at hfDss; obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hfDss
        have hV := (st j).fOut_val; rw [← hNext j, hjEq] at hV
        obtain ⟨_, _, hv, hw, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover f (PR.inside_edge (t.cast hSzP.symm))
        have hvS := (Finset.mem_inter.mp (PR.vertex_mem (t.cast hSzP.symm))).2
        have hwS := (Finset.mem_inter.mp (PR.vertex_mem (finRotate PR.size (t.cast hSzP.symm)))).2
        have hvE : PR.vertex (t.cast hSzP.symm) = C.vertex j ∨ PR.vertex (t.cast hSzP.symm) = C.vertex (finRotate C.length j) := by
          have hm := hV ▸ hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim (fun hD => (not_mem_pair_of_disj (disjoint_shell_deep D) hvS (hD ▸ (st j).vR_mem)).elim) id
        have hwE : PR.vertex (finRotate PR.size (t.cast hSzP.symm)) = C.vertex j ∨
            PR.vertex (finRotate PR.size (t.cast hSzP.symm)) = C.vertex (finRotate C.length j) := by
          have hm := hV ▸ hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim (fun hD => (not_mem_pair_of_disj (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim) id
        rcases hvE with hv1 | hv2 <;> rcases hwE with hw1 | hw2
        · exact absurd (hv1.trans hw1.symm) hne
        · exact ⟨j, hv1, hw2⟩
        · exfalso
          have h1 := PR.inside_edge (t.cast hSzP.symm)
          have hjEq' : (st j).fOut = f := hjEq
          rw [hv2, hw1, show PR.insideFace (t.cast hSzP.symm) = (st j).fOut from hjEq'.symm] at h1
          have h2 := (st j).fOut_dir; rw [← hNext j] at h2
          exact positive_no_reverse D.normalizedCover _ h2 h1
        · exact absurd (hv2.trans hw2.symm) hne
      have hIEarNext : iNxt = finRotate C.length iEar := by
        have hEdgeF : (vN, vP) ∈ directedEdges (positiveTriangle fEar) := by change (vN, vP) ∈ dirE fEar; rw [hEarDir]; simp
        obtain ⟨_, _, hvN_e, hvP_e, hNP_e, _⟩ := directed_edge_owners D.normalizedCover fEar hEdgeF
        obtain ⟨g, hgNeEar, hvNg, hvPg⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_edge_second_face_of_mem D
          (ShellSites_subset_interior D hVN_S) fEar hvN_e hvP_e hNP_e
        have hgC : g ∈ centralFaces D := by
          rcases mem_central_or_sso_of_two_shell_o D hT ha0 hClean hVP_S hVN_S hPN hvPg hvNg with hc | hsso
          · exact hc
          · exfalso
            obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hsso
            have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
            rw [hOv] at hvPg hvNg
            obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hvPg hvNg
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvPg hvNg
            rcases hvPg with h1 | h1 | hB
            · rcases hvNg with h2 | h2 | hB2
              · exact absurd (h1.trans h2.symm) hPN
              · have hi1 := PR.vertex.injective h1.symm; have hi2 := PR.vertex.injective h2.symm
                rw [hi1, hRotP] at hi2
                exact hNE (by have hEq := congrArg PR.vertex hi2; rw [htEar] at hEq; exact hEq.symm)
              · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S).elim
            · rcases hvNg with h2 | h2 | hB2
              · have hi1 := PR.vertex.injective h1.symm; have hi2 := PR.vertex.injective h2.symm
                rw [hi2] at hi1; have hv := congrArg Fin.val hi1; rw [finRotate_val] at hv
                change ((tEar.val + 1) % K + 1) % PR.size = (tEar.val + K - 1) % K at hv
                rw [hSzP, Nat.mod_add_mod, Nat.add_assoc] at hv; have := tEar.isLt
                by_cases c1 : tEar.val = 0
                · rw [c1, show 0 + (1 + 1) = 2 by omega, Nat.mod_eq_of_lt (by omega : 2 < K),
                    show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv
                  by_cases c2 : tEar.val + 2 < K
                  · rw [show tEar.val + (1 + 1) = tEar.val + 2 by omega, Nat.mod_eq_of_lt c2] at hv; omega
                  · rw [show tEar.val + (1 + 1) = (tEar.val + 2 - K) + K by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : tEar.val + 2 - K < K)] at hv; omega
              · exact absurd (h1.trans h2.symm) hPN
              · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S).elim
            · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S).elim
        have hgNot0 : (g.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
          hgNeEar (Finset.mem_singleton.mp (hSssEq ▸ Finset.mem_filter.mpr ⟨hgC, h0⟩))
        have hgLe1 : (g.val ∩ DeepSites D).card ≤ 1 := by
          have hSubF : g.val ∩ DeepSites D ⊆ g.val \ {vP, vN} := fun z hz =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) hVP_S (Finset.mem_inter.mp hz).2
              · exact not_mem_pair_of_disj (disjoint_shell_deep D) hVN_S (Finset.mem_inter.mp hz).2⟩
          have hc := Finset.card_le_card hSubF
          rw [Finset.card_sdiff_of_subset (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
            g.card, Finset.card_pair hPN] at hc; omega
        have hgDss : g ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← hDssImg] at hgDss; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hgDss
        have hdJ : dirE (st j).fOut = {(C.vertex j, C.vertex (finRotate C.length j)),
            (C.vertex (finRotate C.length j), (st j).vR), ((st j).vR, C.vertex j)} := by
          rw [hNext j]; exact fOut_dir_eq_o (hCShell j) (st j)
        have hValJ := face_val_of_dir_o hdJ; rw [hValJ] at hvPg hvNg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvPg hvNg
        rcases hvPg with hP1 | hP2 | hP3
        · rcases hvNg with hN1 | hN2 | hN3
          · exact absurd (hP1.trans hN1.symm) hPN
          · have hj : j = iEar := C.vertex_injective (hP1.symm.trans hiEar.symm)
            rw [hj] at hN2; exact C.vertex_injective (hiNxt.trans hN2)
          · exact (not_mem_pair_of_disj (disjoint_shell_deep D) hVN_S (hN3 ▸ (st j).vR_mem)).elim
        · rcases hvNg with hN1 | hN2 | hN3
          · exfalso
            have hEdgeG : (vN, vP) ∈ directedEdges (positiveTriangle (st j).fOut) := by
              change (vN, vP) ∈ dirE (st j).fOut; rw [hdJ, hN1, hP2]; exact Finset.mem_insert_self _ _
            exact hgNeEar (directed_edge_unique D.normalizedCover _ _ _ hEdgeG hEdgeF)
          · exact absurd (hP2.trans hN2.symm) hPN
          · exact (not_mem_pair_of_disj (disjoint_shell_deep D) hVN_S (hN3 ▸ (st j).vR_mem)).elim
        · exact (not_mem_pair_of_disj (disjoint_shell_deep D) hVP_S (hP3 ▸ (st j).vR_mem)).elim
      have hIntDegC (i : Fin C.length) :
          interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length +
            (if i = iEar ∨ i = finRotate C.length iEar then 1 else 0) := by
        have hSplit : interiorNeighborCount D (C.vertex i) =
            shellNeighborDegree D (C.vertex i) + deepDegree D (C.vertex i) := by
          unfold interiorNeighborCount shellNeighborDegree deepDegree
          have hU : neighbors D.center (C.vertex i) ∩ D.interiorSites =
              (neighbors D.center (C.vertex i) ∩ ShellSites D) ∪ (neighbors D.center (C.vertex i) ∩ DeepSites D) := by
            rw [← Finset.inter_union_distrib_left, shell_union_deep_eq_interior D]
          rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D)))]
        let base : Finset (Fin D.m) := {(st i).sPrev, (st i).sNext}
        let exp : Finset (Fin D.m) := if i = iEar ∨ i = finRotate C.length iEar then insert sEar base else base
        have hPNc : (st i).sPrev ≠ (st i).sNext := by
          rw [← hPrev i, ← hNext i]; intro heq
          have hv := congrArg Fin.val (congrArg (finRotate C.length) (C.vertex_injective heq))
          rw [(finRotate C.length).apply_symm_apply, finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
          have hiLt : i.val < Kp := hCLen ▸ i.isLt
          have hv' : i.val = (i.val + 2) % Kp := by
            rw [← hCLen]; exact hv.trans (congrArg (· % C.length) (Nat.add_assoc i.val 1 1))
          by_cases c1 : i.val + 2 < Kp
          · rw [Nat.mod_eq_of_lt c1] at hv'; omega
          · rw [show i.val + 2 = (i.val + 2 - Kp) + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv'; omega
        have hEarNotBase : sEar ∉ base := fun hm => by
          simp only [base, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h
          · exact hCNotEar ((finRotate C.length).symm i) ((hPrev i).trans h.symm)
          · exact hCNotEar (finRotate C.length i) ((hNext i).trans h.symm)
        have hSub : exp ⊆ neighbors D.center (C.vertex i) ∩ ShellSites D := fun w hw => by
          have hPair (x : Fin D.m) (hx : x ∈ base) : x ∈ neighbors D.center (C.vertex i) ∩ ShellSites D := by
            simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
            · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
              rw [← hPrev i] at h1 hne ⊢
              exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hCShell _⟩
            · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
              rw [← hNext i] at h2 hne ⊢
              exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hCShell _⟩
          by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
          · simp only [exp, hIs, ↓reduceIte, Finset.mem_insert] at hw
            exact hw.elim (fun h => h ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar
              (hCNotEar i)
              (by rw [hEarVal]; rcases hIs with h1 | h2
                  · rw [h1, hiEar]; simp
                  · rw [h2, ← hIEarNext, hiNxt]; simp)
              (by rw [hEarVal]; simp)), hEarShell⟩) (hPair w)
          · simp only [exp, hIs, ↓reduceIte] at hw; exact hPair w hw
        have hRev : neighbors D.center (C.vertex i) ∩ ShellSites D ⊆ exp := fun w hw => by
          obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
          by_cases hwEar : w = sEar
          · subst hwEar; obtain ⟨f, hfS, hfE⟩ := face_of_adjacent_o D hadj
            have hD0 : (f.val ∩ DeepSites D).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
              exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D f
                (fun h => not_mem_pair_of_disj (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2) hfE (Finset.mem_inter.mp hz).1)
            have hIs : i = iEar ∨ i = finRotate C.length iEar := by
              rcases mem_central_or_sso_of_two_shell_o D hT ha0 hClean (hCShell i) hEarShell hadj.1 hfS hfE with hfC | hfSSO
              · have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
                rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfS
                simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
                rcases hfS with h | h | h
                · exact Or.inl (C.vertex_injective (h.trans hiEar.symm))
                · exact absurd h (hCNotEar i)
                · exact Or.inr (C.vertex_injective (h.trans (by rw [← hIEarNext, hiNxt])))
              · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
                have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
                rw [hOv] at hfS hfE; obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hfS hfE
                simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfE
                rcases hfE with hE | hE | hB
                · rcases hfS with hS' | hS' | hB2
                  · exact absurd (hS'.trans hE.symm) hadj.1
                  · have hi := PR.vertex.injective (hE.symm.trans htEar.symm); rw [hi, hRotN] at hS'
                    exact Or.inr (C.vertex_injective (hS'.trans (by rw [← hIEarNext, hiNxt])))
                  · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hCShell i)).elim
                · rcases hfS with hS' | hS' | hB2
                  · have hi := (finRotate PR.size).injective ((PR.vertex.injective (hE.symm.trans htEar.symm)).trans hRotP.symm)
                    rw [hi] at hS'; exact Or.inl (C.vertex_injective (hS'.trans hiEar.symm))
                  · exact absurd (hS'.trans hE.symm) hadj.1
                  · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hCShell i)).elim
                · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
            dsimp only [exp]; rw [ite_eq_left hIs]; exact Finset.mem_insert_self _ _
          · obtain ⟨f, hfS, hfW⟩ := face_of_adjacent_o D hadj
            have hBase : w ∈ base := by
              rcases mem_central_or_sso_of_two_shell_o D hT ha0 hClean (hCShell i) hwS hadj.1 hfS hfW with hfC | hfSSO
              · have hle1 : (f.val ∩ DeepSites D).card ≤ 1 := by
                  have hSubF : f.val ∩ DeepSites D ⊆ f.val \ {C.vertex i, w} := fun z hz =>
                    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      rcases hm with rfl | rfl
                      · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell i) (Finset.mem_inter.mp hz).2
                      · exact not_mem_pair_of_disj (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
                  have hc := Finset.card_le_card hSubF
                  rw [Finset.card_sdiff_of_subset (fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
                    f.card, Finset.card_pair hadj.1] at hc; omega
                by_cases h0 : (f.val ∩ DeepSites D).card = 0
                · have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
                  rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfS hfW
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
                  have hNeEar : C.vertex i ≠ sEar := hCNotEar i
                  rcases hfS with h1 | h1 | h1
                  · rcases hfW with h2 | h2 | h2
                    · exact absurd (h1.trans h2.symm) hadj.1
                    · exact absurd h2 hwEar
                    · have := C.vertex_injective (h1.trans hiEar.symm); subst this
                      rw [h2]; dsimp [base]; rw [← hNext iEar, ← hIEarNext, hiNxt]; simp
                  · exact absurd h1 hNeEar
                  · rcases hfW with h2 | h2 | h2
                    · have := C.vertex_injective (h1.trans (hiNxt.symm.trans (congrArg C.vertex hIEarNext))); subst this
                      rw [h2]; dsimp [base]; rw [← hPrev _, Equiv.symm_apply_apply, hiEar]; simp
                    · exact absurd h2 hwEar
                    · exact absurd (h1.trans h2.symm) hadj.1
                · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                  rw [← hDssImg] at hDss; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hDss
                  have hV := (st j).fOut_val; rw [← hNext j] at hV; rw [hV] at hfS hfW
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
                  rcases hfS with hD | h1 | h1
                  · exact (not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell i) (hD ▸ (st j).vR_mem)).elim
                  · rcases hfW with hD | h2 | h2
                    · exact (not_mem_pair_of_disj (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
                    · exact absurd (h1.trans h2.symm) hadj.1
                    · have hiJ := C.vertex_injective h1; dsimp only [base]; rw [hiJ, ← hNext j, h2]; simp
                  · rcases hfW with hD | h2 | h2
                    · exact (not_mem_pair_of_disj (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
                    · have hiJ := C.vertex_injective h1
                      have hP := hPrev (finRotate C.length j); rw [(finRotate C.length).symm_apply_apply] at hP
                      dsimp only [base]; rw [hiJ, ← hP, h2]; simp
                    · exact absurd (h1.trans h2.symm) hadj.1
              · obtain ⟨idxP, _, rfl⟩ := Finset.mem_image.mp hfSSO
                have hOv := P0.outside_vertices idxP; have hSupB := P0.support_outer idxP
                rw [hOv] at hfS hfW; obtain ⟨idxR, hR1, hR2⟩ := hShRot idxP; rw [← hR1, ← hR2] at hfS hfW
                simp only [Finset.mem_insert, Finset.mem_singleton] at hfS hfW
                rcases hfS with h1 | h1 | hB
                · rcases hfW with h2 | h2 | hB2
                  · exact absurd (h1.trans h2.symm) hadj.1
                  · let tR : Fin K := idxR.cast hSzP
                    obtain ⟨j, hj1, hj2⟩ := hRimMatch tR
                      (fun e => hwEar (by
                        have hi : idxR = tPrev.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                        rw [hi, hRotP] at h2; exact h2.trans htEar))
                      (fun e => by
                        have hi : idxR = tEar.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                        rw [hi] at h1; exact hCNotEar i (h1.trans htEar))
                    have hiJ := C.vertex_injective (h1.trans hj1)
                    dsimp only [base]; rw [hiJ]
                    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((h2.trans hj2).trans (hNext j)))
                  · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
                · rcases hfW with h2 | h2 | hB2
                  · let tR : Fin K := idxR.cast hSzP
                    obtain ⟨j, hj1, hj2⟩ := hRimMatch tR
                      (fun e => by
                        have hi : idxR = tPrev.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                        rw [hi, hRotP] at h1; exact hCNotEar i (h1.trans htEar))
                      (fun e => hwEar (by
                        have hi : idxR = tEar.cast hSzP.symm := Fin.ext (congrArg (fun x : Fin K => x.val) e)
                        rw [hi] at h2; exact h2.trans htEar))
                    have hiJ := C.vertex_injective (h1.trans hj2)
                    have hP := hPrev (finRotate C.length j); rw [(finRotate C.length).symm_apply_apply] at hP
                    dsimp only [base]; rw [hiJ]
                    exact Finset.mem_insert.mpr (Or.inl ((h2.trans hj1).trans hP))
                  · exact absurd (h1.trans h2.symm) hadj.1
                  · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
                · exact (not_mem_pair_of_disj (disjoint_boundary_shell D) (hB ▸ hSupB) (hCShell i)).elim
            by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
            · dsimp only [exp]; rw [ite_eq_left hIs]; exact Finset.mem_insert_of_mem hBase
            · dsimp only [exp]; rw [ite_eq_right hIs]; exact hBase
        have hEq := Finset.eq_of_subset_of_card_le hRev (Finset.card_le_card hSub)
        rw [hSplit]; unfold shellNeighborDegree
        have hBaseCard : base.card = 2 := Finset.card_pair hPNc
        have hCardExp : exp.card = 2 + if i = iEar ∨ i = finRotate C.length iEar then 1 else 0 := by
          by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
          · rw [ite_eq_left hIs]; dsimp [exp]; rw [ite_eq_left hIs, Finset.card_insert_of_notMem hEarNotBase, hBaseCard]
          · rw [ite_eq_right hIs]; dsimp [exp]; rw [ite_eq_right hIs, hBaseCard]
        rw [hEq, hCardExp]; change (2 + _) + deepDegree D (C.vertex i) = _
        rw [← (st i).ddsLen_eq]; omega
      -- Match `PR.vertex` to `sk.hShell` and prove `tEar.val = fm`.
      have hDegAtP (i : Nat) (hi : i < K) :
          interiorNeighborCount D (PR.vertex ⟨i, by omega⟩) = sk.hShell.getD i 0 := by
        have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).size = K := by
          unfold canonicalDihedralHShell DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell; simp
        have hG1 : sk.hShell.getD i 0 = sk.hShell.toList.getD i 0 := by
          have hiSz : i < sk.hShell.size := by rw [P.hHSz]; exact hi
          simp only [List.getD, Array.getD, Array.getElem?_toList, hiSz, ↓reduceDIte,
            Array.getElem?_eq_getElem hiSz, Option.getD_some]; rfl
        have hG2 : (canonicalDihedralHShell D hT ha0 hK sh false).toList.getD i 0 =
            (canonicalDihedralHShell D hT ha0 hK sh false).getD i 0 := by simp [List.getD, Array.getD, hHSz, hi]
        rw [hG1, ← hHShell, hG2, ← DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.extractedHShell_rotatePatch_eq D hT ha0 hK sh,
          DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell_getD D (shellRing PR) (by rw [hK]; exact hi : i < shellCount D) 0]
        exact congrArg (fun x => interiorNeighborCount D (PR.vertex x)) (Fin.ext rfl)
      have hEtEar : tEar.val = fm := by
        have h2 : sk.hShell.getD tEar.val 0 = 2 := by
          rw [← hDegAtP tEar.val tEar.isLt, show PR.vertex ⟨tEar.val, by omega⟩ = sEar from htEar, hDegEar]
        by_contra hne
        have hMem : tEar.val ∈ (List.range K).filter (· != fm) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr tEar.isLt, bne_iff_ne.mpr hne⟩
        rw [← hI2fEq] at hMem
        obtain ⟨u, huL, huEq⟩ := List.mem_iff_getElem.mp hMem
        have huKp : u < Kp := by change u < sk.Kp; rw [← P.hI2fSz]; simpa using huL
        have huGet : sk.i2f.getD u 0 = tEar.val := by
          have hSz : u < sk.i2f.size := P.hI2fSz.symm ▸ huKp
          simp only [Array.getD, hSz, ↓reduceDIte]; simpa using huEq
        have hAdjGe3 : hAdj.getD u 0 = 3 ∨ hAdj.getD u 0 = 4 := by
          have h := List.all_eq_true.mp hAdj34 (hAdj.getD u 0) (by
            have hL : u < hAdj.length := by simp [hAdj, huKp]
            rw [List.getD_eq_getElem _ _ hL]; exact List.getElem_mem hL)
          simpa only [Bool.or_eq_true, beq_iff_eq] using h
        have hAtU : hAdj.getD u 0 =
            if tEar.val == fu || tEar.val == fv then sk.hShell.getD tEar.val 0 - 1 else sk.hShell.getD tEar.val 0 := by
          have hL : u < hAdj.length := by simp [hAdj, huKp]
          rw [List.getD_eq_getElem _ _ hL]
          dsimp only [hAdj]; simp only [List.getElem_map, List.getElem_range, huGet]
        rw [hAtU, h2] at hAdjGe3; split_ifs at hAdjGe3 <;> omega
      -- Identify `keep = sk.i2f.toList` with `(List.range K).erase fm`.
      set keep := (List.range K).filter (· != fm)
      have hKeepEqErase : keep = (List.range K).erase fm := by
        have hNodup : ∀ (l : List Nat), l.Nodup → l.filter (· != fm) = l.erase fm := fun l hnd => by
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            rw [List.nodup_cons] at hnd
            by_cases h : hd = fm
            · subst h; rw [List.filter_cons_of_neg (by simp), List.erase_cons_head]
              exact List.filter_eq_self.mpr fun x hx => by simp [show x ≠ hd from fun he => hnd.1 (he ▸ hx)]
            · rw [List.filter_cons_of_pos (by simp [h]), List.erase_cons_tail (by simp [h]), ih hnd.2]
        exact hNodup (List.range K) List.nodup_range
      have hKeepLen : keep.length = Kp := by
        rw [hKeepEqErase, List.length_erase_of_mem (List.mem_range.mpr hFmLt), List.length_range]; omega
      have hKeepGet (r : Nat) (hr : r < Kp) : keep.getD r 0 = if r < fm then r else r + 1 := by
        have hL : r < keep.length := by omega
        rw [List.getD_eq_getElem _ _ hL]
        have hRange : List.range K = List.range fm ++ (fm :: (List.range (K - fm - 1)).map (· + (fm + 1))) := by
          have h1 : K = fm + (1 + (K - fm - 1)) := by omega
          conv_lhs => rw [h1, List.range_add]
          rw [List.range_add, List.range_one]
          simp [List.map_map, Function.comp_def, show ∀ x, fm + (1 + x) = x + (fm + 1) by omega]
        have hEraseEq : (List.range K).erase fm = List.range fm ++ (List.range (K - fm - 1)).map (· + (fm + 1)) := by
          rw [hRange, List.erase_append_right _ (by simp [List.mem_range]), List.erase_cons_head]
        have hL' : r < (List.range fm ++ (List.range (K - fm - 1)).map (· + (fm + 1))).length := by
          rw [← hEraseEq, ← hKeepEqErase]; exact hL
        have hEqG : keep[r]'hL = (List.range fm ++ (List.range (K - fm - 1)).map (· + (fm + 1)))[r]'hL' := by
          simp [hKeepEqErase, hEraseEq]
        rw [hEqG]
        by_cases hre : r < fm
        · rw [ite_eq_left hre, List.getElem_append_left (by simp [hre])]; simp
        · rw [ite_eq_right hre, List.getElem_append_right (by simp; omega)]; simp; omega
      have hI2fAt (r : Nat) (hr : r < Kp) : sk.i2f.getD r 0 = keep.getD r 0 := by
        have hSz : r < sk.i2f.size := P.hI2fSz.symm ▸ hr
        have hL : r < keep.length := by omega
        have := congrArg (fun L => L.getD r 0) hI2fEq
        simp [List.getD, hSz] at this
        rw [List.getD_eq_getElem _ _ hL]
        dsimp only [Array.getD]; rw [dite_eq_left hSz]; simpa [List.getD, hL] using this
      have hKeepLt (r : Nat) (hr : r < Kp) : keep.getD r 0 < K ∧ keep.getD r 0 ≠ fm := by
        rw [hKeepGet r hr]; split_ifs <;> omega
      have hFuEq : fu = tPrev.val := by
        dsimp [tPrev]; rw [hEtEar]
        by_cases h0 : fu = 0
        · rw [hFmEq, h0, show (0 + 1) % K = 1 from Nat.mod_eq_of_lt (by omega),
              show 1 + K - 1 = K by omega, Nat.mod_self]
        · have hfuLt : fu < K := by
            have := (hKeepLt rep hRepLt).1; rwa [← hI2fAt rep hRepLt] at this
          rw [hFmEq]
          by_cases h1 : fu + 1 < K
          · rw [Nat.mod_eq_of_lt h1, show fu + 1 + K - 1 = fu + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hfuLt]
          · rw [show fu + 1 = K by omega, Nat.mod_self, show 0 + K - 1 = K - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]; omega
      have hFvEq' : fv = tNext.val := by
        dsimp [tNext]; rw [hEtEar, hFvEq, hFmEq, Nat.mod_add_mod]
      -- Match `keep[0..Kp-1]` to `C`.
      have hK0DS : PR.vertex ⟨keep.getD 0 0, by have := (hKeepLt 0 hKpPos).1; omega⟩ ∈ deepShellSites D := by
        rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨fun he =>
          (hKeepLt 0 hKpPos).2 ((congrArg Fin.val (PR.vertex.injective (he.trans htEar.symm))).trans hEtEar),
          (Finset.mem_inter.mp (PR.vertex_mem _)).2⟩
      have hK0Ex : ∃ i : Fin C.length, C.vertex i = PR.vertex ⟨keep.getD 0 0, by have := (hKeepLt 0 hKpPos).1; omega⟩ := by
        have hM : PR.vertex ⟨keep.getD 0 0, by have := (hKeepLt 0 hKpPos).1; omega⟩ ∈ Finset.univ.image C.vertex := by
          rw [hImgDS]; exact hK0DS
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hM
        exact ⟨i, hi⟩
      let i0Fin := hK0Ex.choose; have hi0Eq : C.vertex i0Fin = PR.vertex ⟨keep.getD 0 0, by have := (hKeepLt 0 hKpPos).1; omega⟩ := hK0Ex.choose_spec
      let s0 := i0Fin.val
      let idx (r : Nat) : Fin C.length := ⟨(s0 + r % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩
      have hIdxRot (r : Nat) : finRotate C.length (idx r) = idx ((r + 1) % Kp) :=
        Fin.ext (by
          rw [finRotate_val]; dsimp only [idx]
          rw [Nat.mod_mod]
          exact idx_rot_eq_o s0 Kp C.length r hCLen)
      have hIdxInj (r1 r2 : Nat) (h1 : r1 < Kp) (h2 : r2 < Kp) (he : idx r1 = idx r2) : r1 = r2 := by
        have hv := congrArg Fin.val he; dsimp only [idx] at hv; rw [hCLen, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        have hInv (x : Nat) (hx : x < Kp) : ((s0 + x) % Kp + Kp - s0 % Kp) % Kp = x := by
          have hs : s0 % Kp < Kp := Nat.mod_lt _ hKpPos
          rw [show (s0 + x) % Kp = (s0 % Kp + x) % Kp by rw [Nat.add_mod s0 x, Nat.add_mod (s0 % Kp) x, Nat.mod_mod]]
          by_cases c : s0 % Kp + x < Kp
          · rw [Nat.mod_eq_of_lt c, show s0 % Kp + x + Kp - s0 % Kp = x + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · have hLt2 : s0 % Kp + x - Kp < Kp := by omega
            rw [show s0 % Kp + x = (s0 % Kp + x - Kp) + Kp by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hLt2, show s0 % Kp + x - Kp + Kp - s0 % Kp = x by omega, Nat.mod_eq_of_lt hx]
        rw [← hInv r1 h1, ← hInv r2 h2, hv]
      have hPVtxKeep (r : Nat) (hr : r < Kp) :
          PR.vertex ⟨keep.getD r 0, by have := (hKeepLt r hr).1; omega⟩ = C.vertex (idx r) := by
        induction r with
        | zero =>
          have h0 : idx 0 = i0Fin := Fin.ext (by dsimp [idx, s0]; exact Nat.mod_eq_of_lt i0Fin.isLt)
          rw [h0]; exact hi0Eq.symm
        | succ m ih =>
          have hm : m < Kp := by omega
          have ihm := ih hm
          have hKm := hKeepGet m hm; have hKm1 := hKeepGet (m + 1) hr
          have hStep : C.vertex (idx (m + 1)) = PR.vertex ⟨keep.getD (m + 1) 0, by have := (hKeepLt (m + 1) hr).1; omega⟩ := by
            rw [show idx (m + 1) = finRotate C.length (idx m) by rw [hIdxRot m, Nat.mod_eq_of_lt hr]]
            by_cases hPrevCase : keep.getD m 0 = tPrev.val
            · have hEm : C.vertex (idx m) = vP := by rw [← ihm]; exact congrArg PR.vertex (Fin.ext (by dsimp; omega))
              rw [C.vertex_injective (hEm.trans hiEar.symm), ← hIEarNext, hiNxt]
              have hNextVal : keep.getD (m + 1) 0 = tNext.val := by
                dsimp [tPrev, tNext] at hPrevCase ⊢; rw [hEtEar] at hPrevCase ⊢
                rw [hKm] at hPrevCase; rw [hKm1]
                by_cases h1 : m < fm
                · rw [ite_eq_left h1] at hPrevCase
                  rw [show fm + K - 1 = (fm - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hPrevCase
                  rw [ite_eq_right (by omega), show m + 1 = fm by omega, Nat.mod_eq_of_lt (by omega)]
                · rw [ite_eq_right h1] at hPrevCase
                  have he0 : fm = 0 := by
                    by_contra hne0
                    rw [show fm + K - 1 = (fm - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hPrevCase
                    omega
                  rw [he0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hPrevCase; omega
              exact congrArg PR.vertex (Fin.ext (by dsimp; omega))
            · obtain ⟨j, hj1, hj2⟩ := hRimMatch ⟨keep.getD m 0, (hKeepLt m hm).1⟩
                (fun e' => hPrevCase (congrArg Fin.val e'))
                (fun e' => (hKeepLt m hm).2 ((congrArg Fin.val e').trans hEtEar))
              have hEqJ : j = idx m := C.vertex_injective (hj1.symm.trans ((congrArg PR.vertex (Fin.ext rfl)).trans ihm))
              rw [← hEqJ, ← hj2]
              have hRotV : (finRotate PR.size ((⟨keep.getD m 0, (hKeepLt m hm).1⟩ : Fin K).cast hSzP.symm)).val =
                  keep.getD (m + 1) 0 := by
                rw [finRotate_val]; dsimp; rw [hSzP]
                dsimp [tPrev] at hPrevCase; rw [hEtEar] at hPrevCase
                rw [hKm] at hPrevCase ⊢; rw [hKm1]
                by_cases h1 : m < fm
                · rw [ite_eq_left h1] at hPrevCase ⊢
                  have hm1Lt : m + 1 < fm := by
                    by_contra hge; apply hPrevCase
                    rw [show fm + K - 1 = (fm - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                  rw [ite_eq_left hm1Lt, Nat.mod_eq_of_lt (by omega)]
                · rw [ite_eq_right h1] at hPrevCase ⊢; rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
              exact congrArg PR.vertex (Fin.ext hRotV)
          exact hStep.symm
      have hCRKeep (r : Nat) (hr : r < Kp) :
          cRing D hT ha0 hK sh ⟨sk.i2f.getD r 0 % K, Nat.mod_lt _ hKPos⟩ = C.vertex (idx r) := by
        have hKlt := (hKeepLt r hr).1
        have hFinEq : (⟨sk.i2f.getD r 0 % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨keep.getD r 0, hKlt⟩ :=
          Fin.ext (by dsimp only; rw [hI2fAt r hr, Nat.mod_eq_of_lt hKlt])
        rw [hFinEq]
        have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨keep.getD r 0, hKlt⟩
        have hEqL : cRing D hT ha0 hK sh ⟨keep.getD r 0, hKlt⟩ = PR.vertex ⟨keep.getD r 0, by omega⟩ := by
          unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
          exact hS.symm
        exact hEqL.trans (hPVtxKeep r hr)
      have hCRFm : cRing D hT ha0 hK sh ⟨fm % K, Nat.mod_lt _ hKPos⟩ = sEar := by
        have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨fm, hFmLt⟩
        have hEqL : cRing D hT ha0 hK sh ⟨fm, hFmLt⟩ = PR.vertex ⟨fm, by omega⟩ := by
          unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
          exact hS.symm
        rw [show (⟨fm % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨fm, hFmLt⟩ from Fin.ext (Nat.mod_eq_of_lt hFmLt), hEqL]
        exact (congrArg PR.vertex (Fin.ext hEtEar.symm)).trans htEar
      have hDegAt' (r : Nat) (hr : r < Kp) : 3 + (st (idx r)).ddsF.length = hAdj.getD r 0 := by
        have hI := hIntDegC (idx r)
        have hD := hDegAtP (keep.getD r 0) (hKeepLt r hr).1
        rw [hPVtxKeep r hr] at hD
        have hAt : hAdj.getD r 0 =
            if keep.getD r 0 == fu || keep.getD r 0 == fv
            then sk.hShell.getD (keep.getD r 0) 0 - 1 else sk.hShell.getD (keep.getD r 0) 0 := by
          have hL : r < hAdj.length := by simp [hAdj, hr]
          rw [List.getD_eq_getElem _ _ hL]; dsimp only [hAdj]
          simp only [List.getElem_map, List.getElem_range, hI2fAt r hr]
        have hIsEar : (idx r = iEar ∨ idx r = finRotate C.length iEar) ↔
            (keep.getD r 0 == fu || keep.getD r 0 == fv) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; rw [hFuEq, hFvEq']
          have hKlt := (hKeepLt r hr).1
          constructor
          · rintro (h | h)
            · left; exact congrArg Fin.val (PR.vertex.injective (a₂ := tPrev.cast hSzP.symm) ((hPVtxKeep r hr).trans (by rw [h, hiEar])))
            · right; exact congrArg Fin.val (PR.vertex.injective (a₂ := tNext.cast hSzP.symm) ((hPVtxKeep r hr).trans (by rw [h, ← hIEarNext, hiNxt])))
          · rintro (h | h)
            · left; exact C.vertex_injective ((hPVtxKeep r hr).symm.trans ((congrArg PR.vertex (a₁ := ⟨keep.getD r 0, by omega⟩) (a₂ := tPrev.cast hSzP.symm) (Fin.ext (by dsimp only [Fin.cast]; exact h))).trans hiEar.symm))
            · right; exact C.vertex_injective ((hPVtxKeep r hr).symm.trans ((congrArg PR.vertex (a₁ := ⟨keep.getD r 0, by omega⟩) (a₂ := tNext.cast hSzP.symm) (Fin.ext (by dsimp only [Fin.cast]; exact h))).trans (hiNxt.symm.trans (congrArg C.vertex hIEarNext))))
        rw [hAt]; by_cases hC : idx r = iEar ∨ idx r = finRotate C.length iEar
        · rw [ite_eq_left hC] at hI; rw [ite_eq_left (hIsEar.mp hC)]; omega
        · rw [ite_eq_right hC] at hI; rw [ite_eq_right (fun ht => hC (hIsEar.mpr ht))]; omega
      -- Unpack `checkD3F1CentralForm Kp hAdj cFaces = true`.
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm at hForm
      generalize hps : (List.range Kp).filter (fun i => hAdj.getD i 0 == 4) = ps at hForm
      simp only [Bool.and_eq_true, beq_iff_eq] at hForm
      obtain ⟨⟨⟨⟨hAdjLen, hAdj34'⟩, hPsLen⟩, hCFsz⟩, hMatch⟩ := hForm
      match ps with
      | [p0, p1, p2] =>
        simp only [Bool.and_eq_true] at hMatch
        obtain ⟨hAllExp, _⟩ := hMatch
        have hPw : [p0, p1, p2].Pairwise (· < ·) := by rw [← hps]; exact (List.pairwise_lt_range (n := Kp)).filter _
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
        have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
        have hp12 : p1 < p2 := hPw.2.1 p2 rfl
        have hMemPs (x : Nat) (hx : x ∈ [p0, p1, p2]) : x < Kp ∧ hAdj.getD x 0 = 4 := by
          have : x ∈ (List.range Kp).filter (fun i => hAdj.getD i 0 == 4) := by rw [hps]; exact hx
          simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
        have hp0Lt := (hMemPs p0 (by simp)).1; have hp1Lt := (hMemPs p1 (by simp)).1; have hp2Lt := (hMemPs p2 (by simp)).1
        have hDdsLen (r : Nat) (hr : r < Kp) :
            (st (idx r)).ddsF.length = if r = p0 ∨ r = p1 ∨ r = p2 then 1 else 0 := by
          have hd := hDegAt' r hr
          by_cases h4 : r = p0 ∨ r = p1 ∨ r = p2
          · rw [ite_eq_left h4]; have := (hMemPs r (by simpa using h4)).2; omega
          · rw [ite_eq_right h4]
            have hne4 : hAdj.getD r 0 ≠ 4 := fun h => h4 (by
              have : r ∈ (List.range Kp).filter (fun i => hAdj.getD i 0 == 4) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hr, beq_iff_eq.mpr h⟩
              rw [hps] at this; simpa using this)
            have h34 : hAdj.getD r 0 = 3 ∨ hAdj.getD r 0 = 4 := by
              have h := List.all_eq_true.mp hAdj34' (hAdj.getD r 0) (by
                have hL : r < hAdj.length := by omega
                rw [List.getD_eq_getElem _ _ hL]; exact List.getElem_mem hL)
              simpa only [Bool.or_eq_true, beq_iff_eq] using h
            have := h34.resolve_right hne4; omega
        -- Run `ring_run_const_o` on the 3 arcs of `C`.
        have hRun0 := ring_run_const_o hCLen hKpPos hVRL s0 p0 (p1 - p0) fun j h1 h2 => by
          have hEqI : (⟨(s0 + (p0 + j) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p0 + j) := rfl
          rw [hEqI]
          have := hDdsLen (p0 + j) (by omega); rw [ite_eq_right (by omega)] at this; exact this
        have hRun1 := ring_run_const_o hCLen hKpPos hVRL s0 p1 (p2 - p1) fun j h1 h2 => by
          have hEqI : (⟨(s0 + (p1 + j) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx (p1 + j) := rfl
          rw [hEqI]
          have := hDdsLen (p1 + j) (by omega); rw [ite_eq_right (by omega)] at this; exact this
        have hRun2 := ring_run_const_o hCLen hKpPos hVRL s0 p2 (p0 + Kp - p2) fun j h1 h2 => by
          have hNot4 : ¬ ((p2 + j) % Kp = p0 ∨ (p2 + j) % Kp = p1 ∨ (p2 + j) % Kp = p2) := by
            by_cases c : p2 + j < Kp
            · rw [Nat.mod_eq_of_lt c]; omega
            · rw [show p2 + j = (p2 + j - Kp) + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          have hEqI : (⟨(s0 + (p2 + j) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx ((p2 + j) % Kp) :=
            Fin.ext (by dsimp only [idx]; rw [Nat.mod_mod])
          rw [hEqI]
          have := hDdsLen ((p2 + j) % Kp) (Nat.mod_lt _ hKpPos); rw [ite_eq_right hNot4] at this; exact this
        set w0 := (st (idx p0)).vR; set w1 := (st (idx p1)).vR; set w2 := (st (idx p2)).vR
        have hw0M : w0 ∈ DeepSites D := (st (idx p0)).vR_mem
        have hw1M : w1 ∈ DeepSites D := (st (idx p1)).vR_mem
        have hw2M : w2 ∈ DeepSites D := (st (idx p2)).vR_mem
        have hP1L : (st (idx p1)).vL = w0 := by
          have h := (hRun0 (p1 - p0) le_rfl).2
          rw [ite_eq_left (by omega : 0 < p1 - p0)] at h
          have hI1 : (⟨(s0 + (p0 + (p1 - p0)) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p1 :=
            Fin.ext (by dsimp only [idx]; rw [show p0 + (p1 - p0) = p1 by omega])
          rw [hI1] at h; exact h
        have hP2L : (st (idx p2)).vL = w1 := by
          have h := (hRun1 (p2 - p1) le_rfl).2
          rw [ite_eq_left (by omega : 0 < p2 - p1)] at h
          have hI2 : (⟨(s0 + (p1 + (p2 - p1)) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p2 :=
            Fin.ext (by dsimp only [idx]; rw [show p1 + (p2 - p1) = p2 by omega])
          rw [hI2] at h; exact h
        have hP0L : (st (idx p0)).vL = w2 := by
          have h := (hRun2 (p0 + Kp - p2) le_rfl).2
          rw [ite_eq_left (by omega : 0 < p0 + Kp - p2)] at h
          rw [show (⟨(s0 + (p2 + (p0 + Kp - p2)) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx p0 from
                Fin.ext (by dsimp only [idx]; rw [show p2 + (p0 + Kp - p2) = p0 + Kp by omega, Nat.add_mod_right])] at h
          exact h
        have hF0Ex := ddsFace_of_len1_o (hCShell (idx p0)) (st (idx p0)) (by rw [hDdsLen p0 hp0Lt]; simp)
        have hF1Ex := ddsFace_of_len1_o (hCShell (idx p1)) (st (idx p1)) (by rw [hDdsLen p1 hp1Lt]; simp)
        have hF2Ex := ddsFace_of_len1_o (hCShell (idx p2)) (st (idx p2)) (by rw [hDdsLen p2 hp2Lt]; simp)
        let f0 := hF0Ex.choose; obtain ⟨hf0M, hw20', hd0'⟩ := hF0Ex.choose_spec
        let f1 := hF1Ex.choose; obtain ⟨hf1M, hw01', hd1'⟩ := hF1Ex.choose_spec
        let f2 := hF2Ex.choose; obtain ⟨hf2M, hw12', hd2'⟩ := hF2Ex.choose_spec
        have hw20 : w2 ≠ w0 := by rw [← hP0L]; exact hw20'
        have hd0 : dirE f0 = {(C.vertex (idx p0), w0), (w0, w2), (w2, C.vertex (idx p0))} := by rw [← hP0L]; exact hd0'
        have hw01 : w0 ≠ w1 := by rw [← hP1L]; exact hw01'
        have hd1 : dirE f1 = {(C.vertex (idx p1), w1), (w1, w0), (w0, C.vertex (idx p1))} := by rw [← hP1L]; exact hd1'
        have hw12 : w1 ≠ w2 := by rw [← hP2L]; exact hw12'
        have hd2 : dirE f2 = {(C.vertex (idx p2), w2), (w2, w1), (w1, C.vertex (idx p2))} := by rw [← hP2L]; exact hd2'
        have hDds3 : (ddsFaces D).card = 3 := by
          rw [← hSumDds]
          have hS : (∑ i : Fin C.length, (st i).ddsF.length) = ∑ r : Fin Kp, (st (idx r.val)).ddsF.length := by
            let e : Fin Kp ≃ Fin C.length := Equiv.ofBijective (fun r => idx r.val)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun a b h => Fin.ext (hIdxInj a.val b.val a.isLt b.isLt h), by simp [hCLen]⟩)
            exact (Equiv.sum_comp e (fun i => (st i).ddsF.length)).symm
          rw [hS, show ∑ r : Fin Kp, (st (idx r.val)).ddsF.length =
              ∑ r : Fin Kp, (if r.val = p0 ∨ r.val = p1 ∨ r.val = p2 then 1 else 0) from
                Finset.sum_congr rfl fun r _ => hDdsLen r.val r.isLt]
          have hSub : ({⟨p0, hp0Lt⟩, ⟨p1, hp1Lt⟩, ⟨p2, hp2Lt⟩} : Finset (Fin Kp)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hSub (fun r _ hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hr; simp [hr])]
          rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
              Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff]; omega),
              Finset.sum_singleton]; simp
        have hDDDCard1 : (dddFaces D).card = 1 := by omega
        have hDDDEx := Finset.card_eq_one.mp hDDDCard1
        let fDDD := hDDDEx.choose
        have hfDDD_eq : dddFaces D = {fDDD} := hDDDEx.choose_spec
        have hfDDD_mem : fDDD ∈ dddFaces D := by rw [hfDDD_eq]; simp
        have hDeep3 : DeepSites D = {w0, w1, w2} :=
          (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by rw [DeepSites_card, hD3, Finset.card_insert_of_notMem (by simp [hw01, hw20.symm]), Finset.card_pair hw12])).symm
        have hDDDVal : fDDD.val = {w0, w1, w2} :=
          Finset.eq_of_subset_of_card_le
            (hDeep3 ▸ (mem_dddFaces_iff D fDDD).mp hfDDD_mem)
            (by rw [fDDD.card, Finset.card_insert_of_notMem (by simp [hw01, hw20.symm]), Finset.card_pair hw12])
        have hDDDDir : dirE fDDD = {(w0, w1), (w1, w2), (w2, w0)} := by
          rcases dir_of_val_pair_o D fDDD hDDDVal hw01 hw12 hw20 with h | h
          · exact h
          · exfalso
            have hE1 : (w0, w2) ∈ directedEdges (positiveTriangle fDDD) := by rw [h]; simp
            have hE2 : (w0, w2) ∈ directedEdges (positiveTriangle f0) := by change (w0, w2) ∈ dirE f0; rw [hd0]; simp
            have hEq := directed_edge_unique D.normalizedCover fDDD f0 (w0, w2) hE1 hE2
            have hC1' := (Finset.mem_filter.mp hfDDD_mem).2; have hC2' := (Finset.mem_filter.mp hf0M).2
            rw [hEq] at hC1'; exact absurd (hC1'.symm.trans hC2') (by decide)
        let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} :=
          Equiv.ofBijective
            (fun k => match k.val with
              | 0 => ⟨w0, hw0M⟩ | 1 => ⟨w1, hw1M⟩ | _ => ⟨w2, hw2M⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
              have hval := congrArg Subtype.val hab
              have ha : a.val < 3 := hSkD ▸ a.isLt
              have hb : b.val < 3 := hSkD ▸ b.isLt
              rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with h1 | h1 | h1 <;>
              rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2) with h2 | h2 | h2 <;>
              simp [h1, h2] at hval
              all_goals exact Fin.ext (by omega),
              by rw [Fintype.card_fin, Fintype.card_coe, DeepSites_card, hD3]; exact hSkD⟩)
        have hZ0 : (deepBij ⟨0 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w0 := by
          simp [deepBij, Nat.mod_eq_of_lt (by omega : 0 < sk.d)]
        have hZ1 : (deepBij ⟨1 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w1 := by
          simp [deepBij, Nat.mod_eq_of_lt (by omega : 1 < sk.d)]
        have hZ2 : (deepBij ⟨2 % sk.d, Nat.mod_lt _ (by omega)⟩).val = w2 := by
          simp [deepBij, Nat.mod_eq_of_lt (by omega : 2 < sk.d)]
        -- Match `expDDD`, `expDDS`, `expDSS` via `sameCycTriB`.
        let expDDD : Nat × Nat × Nat := (Kp + 0, Kp + 1, Kp + 2)
        let expDDS : List (Nat × Nat × Nat) :=
          [(p0, Kp + 0, Kp + 2), (p1, Kp + 1, Kp + 0), (p2, Kp + 2, Kp + 1)]
        let expDSS : List (Nat × Nat × Nat) :=
          (List.range Kp).map fun i => (i, (i + 1) % Kp,
            if p0 ≤ i && i < p1 then Kp + 0 else if p1 ≤ i && i < p2 then Kp + 1 else Kp + 2)
        have hInCF (ef : Nat × Nat × Nat) (hef : ef = expDDD ∨ ef ∈ expDDS ∨ ef ∈ expDSS) :
            ∃ cf ∈ cFaces.toList, DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.sameCycTriB ef cf = true := by
          have hMem : ef ∈ expDDD :: (expDDS ++ expDSS) := by
            rcases hef with rfl | h | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
          dsimp only [expDDD, expDDS, expDSS] at hMem
          simp only [Bool.and_eq_true] at hMem
          exact List.any_eq_true.mp (List.all_eq_true.mp hAllExp ef hMem)
        have hSddAtMatch (pk da db : Nat) (hpkLt : pk < Kp) (hMemE : (pk, Kp + da, Kp + db) ∈ expDDS) :
            (sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).size = 1 ∧
            ((sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).getD 0 default).1 = da ∧
            ((sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).getD 0 default).2.1 = db := by
          obtain ⟨cf, hcfM, hSame⟩ := hInCF _ (Or.inr (Or.inl hMemE))
          have hcfSplit : cf ∈ dddC.toList ∨ cf ∈ sddC ∨ cf ∈ dssC := by
            simp only [cFaces, Array.toList_append, List.mem_append] at hcfM
            rcases hcfM with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by simpa using h2))
            · exact Or.inr (Or.inr (by simpa using h3))
          rcases hcfSplit with hD | hS | hDs
          · exfalso; simp only [dddC, Array.toList_map, List.mem_map] at hD
            obtain ⟨t, _, rfl⟩ := hD
            rcases sameCycTriB_imp hSame with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ <;> omega
          · simp only [sddC, List.mem_flatMap, List.mem_range, List.mem_map] at hS
            obtain ⟨u, huLt, tup, htupM, rfl⟩ := hS
            rcases tup with ⟨du, dv, fd, fsv, fsu⟩
            have hEqT : u = pk ∧ du = da ∧ dv = db := by
              rcases sameCycTriB_imp hSame with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
              · exact ⟨h1.symm, Nat.add_left_cancel h2.symm, Nat.add_left_cancel h3.symm⟩
              · omega
              · omega
            obtain ⟨huEq, hduEq, hdvEq⟩ := hEqT
            rw [huEq, hduEq, hdvEq] at htupM
            have hILt : sk.i2f.getD pk 0 < K := by rw [hI2fAt pk hpkLt]; exact (hKeepLt pk hpkLt).1
            have hLe := hSddLe1 _ hILt
            obtain ⟨j, hjL, hjEq⟩ := List.mem_iff_getElem.mp htupM
            have hSz1 : (sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).size = 1 := by
              have hPos : 0 < (sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).size := by simpa using Nat.zero_lt_of_lt hjL
              omega
            have hj0 : j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq (by simpa using hjL) hSz1)
            have h0 : (sk.sddEdgeNbrs.getD (sk.i2f.getD pk 0) #[]).getD 0 default = (da, db, fd, fsv, fsu) := by
              subst hj0
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < _), Option.getD_some]
              exact hjEq
            exact ⟨hSz1, by rw [h0], by rw [h0]⟩
          · exfalso; simp only [dssC, List.mem_map, List.mem_range] at hDs
            obtain ⟨u, huLt, rfl⟩ := hDs
            have h1Lt : (u + 1) % Kp < Kp := Nat.mod_lt _ hKpPos
            rcases sameCycTriB_imp hSame with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ <;> omega
        have ⟨hSzP0, hP0a, hP0b⟩ := hSddAtMatch p0 0 2 hp0Lt (by simp [expDDS])
        have ⟨hSzP1, hP1a, hP1b⟩ := hSddAtMatch p1 1 0 hp1Lt (by simp [expDDS])
        have ⟨hSzP2, hP2a, hP2b⟩ := hSddAtMatch p2 2 1 hp2Lt (by simp [expDDS])
        have hI2fInj (r1 r2 : Nat) (h1 : r1 < Kp) (h2 : r2 < Kp) (he : sk.i2f.getD r1 0 = sk.i2f.getD r2 0) : r1 = r2 := by
          rw [hI2fAt r1 h1, hI2fAt r2 h2, hKeepGet r1 h1, hKeepGet r2 h2] at he
          split_ifs at he <;> omega
        have hSddZero (i : Nat) (hi : i < K)
            (hn0 : i ≠ sk.i2f.getD p0 0) (hn1 : i ≠ sk.i2f.getD p1 0) (hn2 : i ≠ sk.i2f.getD p2 0) :
            (sk.sddEdgeNbrs.getD i #[]).size = 0 := by
          by_contra hNZ
          have hPos : 1 ≤ (sk.sddEdgeNbrs.getD i #[]).size := by omega
          have hi0Lt : sk.i2f.getD p0 0 < K := by rw [hI2fAt p0 hp0Lt]; exact (hKeepLt p0 hp0Lt).1
          have hi1Lt : sk.i2f.getD p1 0 < K := by rw [hI2fAt p1 hp1Lt]; exact (hKeepLt p1 hp1Lt).1
          have hi2Lt : sk.i2f.getD p2 0 < K := by rw [hI2fAt p2 hp2Lt]; exact (hKeepLt p2 hp2Lt).1
          have hSumEq : (sk.sddEdgeNbrs.toList.map (·.size)).sum =
              ∑ x : Fin K, (sk.sddEdgeNbrs.getD x.val #[]).size := by
            have hList : sk.sddEdgeNbrs.toList.map (·.size) =
                (List.range K).map fun x => (sk.sddEdgeNbrs.getD x #[]).size := by
              apply List.ext_getElem
              · simp [P.hSddSz, K]
              · intro k hk1 hk2
                have hk : k < sk.sddEdgeNbrs.size := by simpa using hk1
                simp [Array.getD, hk]
            rw [hList, list_sum_range_eq_finset_sum]
            exact (Fin.sum_univ_eq_sum_range (fun x => (sk.sddEdgeNbrs.getD x #[]).size) K).symm
          have h4Sub : ({⟨sk.i2f.getD p0 0, hi0Lt⟩, ⟨sk.i2f.getD p1 0, hi1Lt⟩,
              ⟨sk.i2f.getD p2 0, hi2Lt⟩, ⟨i, hi⟩} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          have hGe4' : 4 ≤ ∑ x : Fin K, (sk.sddEdgeNbrs.getD x.val #[]).size := by
            calc 4 = (1 + 1 + 1 + 1) := rfl
              _ ≤ (sk.sddEdgeNbrs.getD (sk.i2f.getD p0 0) #[]).size +
                  (sk.sddEdgeNbrs.getD (sk.i2f.getD p1 0) #[]).size +
                  (sk.sddEdgeNbrs.getD (sk.i2f.getD p2 0) #[]).size +
                  (sk.sddEdgeNbrs.getD i #[]).size := by omega
              _ = ∑ x ∈ ({⟨sk.i2f.getD p0 0, hi0Lt⟩, ⟨sk.i2f.getD p1 0, hi1Lt⟩,
                  ⟨sk.i2f.getD p2 0, hi2Lt⟩, ⟨i, hi⟩} : Finset (Fin K)),
                    (sk.sddEdgeNbrs.getD x.val #[]).size := by
                  have h01 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p1 0 := fun h => by have := hI2fInj p0 p1 hp0Lt hp1Lt h; omega
                  have h02 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p0 p2 hp0Lt hp2Lt h; omega
                  have h12 : sk.i2f.getD p1 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p1 p2 hp1Lt hp2Lt h; omega
                  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rintro (h | h | h) <;> first | exact h01 h | exact h02 h | exact hn0 h.symm),
                      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rintro (h | h) <;> first | exact h12 h | exact hn1 h.symm),
                      Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff]; exact fun h => hn2 h.symm),
                      Finset.sum_singleton]; ring
              _ ≤ ∑ x : Fin K, (sk.sddEdgeNbrs.getD x.val #[]).size := Finset.sum_le_sum_of_subset h4Sub
          omega
        have hDssAt (r : Nat) (hr : r < Kp) :
            sk.dssDeep.getD r 0 = if p0 ≤ r && r < p1 then 0 else if p1 ≤ r && r < p2 then 1 else 2 := by
          let z := if p0 ≤ r && r < p1 then 0 else if p1 ≤ r && r < p2 then 1 else 2
          obtain ⟨cf, hcfM, hSame⟩ := hInCF (r, (r + 1) % Kp, Kp + z) (Or.inr (Or.inr (by
            rw [List.mem_map]; refine ⟨r, List.mem_range.mpr hr, ?_⟩
            by_cases h1 : (p0 ≤ r && r < p1) = true <;> by_cases h2 : (p1 ≤ r && r < p2) = true <;>
              simp [z, h1, h2])))
          have hcfSplit : cf ∈ dddC.toList ∨ cf ∈ sddC ∨ cf ∈ dssC := by
            simp only [cFaces, Array.toList_append, List.mem_append] at hcfM
            rcases hcfM with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by simpa using h2))
            · exact Or.inr (Or.inr (by simpa using h3))
          rcases hcfSplit with hD | hS | hDs
          · exfalso; simp only [dddC, Array.toList_map, List.mem_map] at hD
            obtain ⟨t, _, rfl⟩ := hD
            rcases sameCycTriB_imp hSame with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ <;> omega
          · exfalso; simp only [sddC, List.mem_flatMap, List.mem_range, List.mem_map] at hS
            obtain ⟨u, _, tup, _, rfl⟩ := hS; rcases tup with ⟨du, dv, _, _, _⟩
            have h1Lt : (r + 1) % Kp < Kp := Nat.mod_lt _ hKpPos
            rcases sameCycTriB_imp hSame with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ <;> omega
          · simp only [dssC, List.mem_map, List.mem_range] at hDs
            obtain ⟨u, huLt, rfl⟩ := hDs
            have h1Lt : (r + 1) % Kp < Kp := Nat.mod_lt _ hKpPos
            have h2Lt : (u + 1) % Kp < Kp := Nat.mod_lt _ hKpPos
            rcases sameCycTriB_imp hSame with ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
            · subst h1; omega
            · omega
            · omega
        have hDDD0 : dirE fDDD =
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[0]'(by omega)
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by omega)⟩).val
            {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := by
          obtain ⟨cf, hcfM, hSame⟩ := hInCF expDDD (Or.inl rfl)
          have hcfSplit : cf ∈ dddC.toList ∨ cf ∈ sddC ∨ cf ∈ dssC := by
            simp only [cFaces, Array.toList_append, List.mem_append] at hcfM
            rcases hcfM with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by simpa using h2))
            · exact Or.inr (Or.inr (by simpa using h3))
          rcases hcfSplit with hD | hS | hDs
          · have h0 : dddC.toList = [dddC[0]'(by simp [dddC, hDDD1])] :=
              List.ext_getElem (by simp [dddC, hDDD1]) fun k hk1 _ => by
                have hk0 : k = 0 := by simp [dddC, hDDD1] at hk1; omega
                subst hk0; rfl
            rw [h0, List.mem_singleton] at hD; subst hD
            rcases hT0 : sk.dddEdgeNbrs[0]'(by omega) with ⟨a, b, c, f12, f20, f01⟩
            have hC0 : dddC[0]'(by simp [dddC, hDDD1]) = (Kp + a, Kp + b, Kp + c) := by
              simp [dddC, hT0]
            rw [hC0] at hSame
            rcases sameCycTriB_imp hSame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · have ha : a = 0 := (Nat.add_left_cancel h1).symm
              have hb : b = 1 := (Nat.add_left_cancel h2).symm
              have hc : c = 2 := (Nat.add_left_cancel h3).symm
              subst ha hb hc; dsimp only; rw [hZ0, hZ1, hZ2]; exact hDDDDir
            · have ha : a = 1 := (Nat.add_left_cancel h1).symm
              have hb : b = 2 := (Nat.add_left_cancel h2).symm
              have hc : c = 0 := (Nat.add_left_cancel h3).symm
              subst ha hb hc; dsimp only; rw [hZ0, hZ1, hZ2]; exact hDDDDir.trans (dirSet_cyc_o w0 w1 w2).1.symm
            · have ha : a = 2 := (Nat.add_left_cancel h1).symm
              have hb : b = 0 := (Nat.add_left_cancel h2).symm
              have hc : c = 1 := (Nat.add_left_cancel h3).symm
              subst ha hb hc; dsimp only; rw [hZ0, hZ1, hZ2]; exact hDDDDir.trans (dirSet_cyc_o w0 w1 w2).2.symm
          · exfalso; simp only [sddC, List.mem_flatMap, List.mem_range, List.mem_map] at hS
            obtain ⟨u, huLt, tup, _, rfl⟩ := hS; rcases tup with ⟨du, dv, _, _, _⟩
            rcases sameCycTriB_imp hSame with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ <;> omega
          · exfalso; simp only [dssC, List.mem_map, List.mem_range] at hDs
            obtain ⟨u, huLt, rfl⟩ := hDs
            rcases sameCycTriB_imp hSame with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ <;> omega
        let sddPick (i : Nat) : D.Face :=
          if i = sk.i2f.getD p0 0 then f0 else if i = sk.i2f.getD p1 0 then f1 else f2
        have hF01 : f0 ≠ f1 := fun h => by
          have hM : (w0, w2) ∈ dirE f1 := by rw [← h, hd0]; simp
          rw [hd1] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hA.symm ▸ hCShell _) hw0M
          · exact hw01 hA
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hB.symm ▸ hCShell _) hw2M
        have hF02 : f0 ≠ f2 := fun h => by
          have hM : (w0, w2) ∈ dirE f2 := by rw [← h, hd0]; simp
          rw [hd2] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hA.symm ▸ hCShell _) hw0M
          · exact hw12 hB.symm
          · exact hw01 hA
        have hF12 : f1 ≠ f2 := fun h => by
          have hM : (w1, w0) ∈ dirE f2 := by rw [← h, hd1]; simp
          rw [hd2] at hM; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
          rcases hM with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hA.symm ▸ hCShell _) hw1M
          · exact hw12 hA
          · exact not_mem_pair_of_disj (disjoint_shell_deep D) (hB.symm ▸ hCShell _) hw0M
        exact
          { hdPos := by omega
            deepBij := deepBij
            dddFace := fun _ => fDDD
            sddFace := fun i _ => sddPick i.val
            dssFace := fun u => (st (idx u.val)).fOut
            earFace := fun _ => fEar
            hDDD_dir := fun j => by
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
              subst hj0; exact hDDD0
            hDDD_inj := fun j1 j2 _ => Fin.ext (by have := j1.isLt; have := j2.isLt; omega)
            hSDD_dir := fun i j => by
              have hRowPair (r : Nat) (hr : r < Kp) (a b : Nat) (hSzR : (sk.sddEdgeNbrs.getD (sk.i2f.getD r 0) #[]).size = 1)
                  (ha : ((sk.sddEdgeNbrs.getD (sk.i2f.getD r 0) #[]).getD 0 default).1 = a)
                  (hb : ((sk.sddEdgeNbrs.getD (sk.i2f.getD r 0) #[]).getD 0 default).2.1 = b)
                  (hi : i.val = sk.i2f.getD r 0) :
                  let x := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
                  x.1 = a ∧ x.2.1 = b ∧ cRing D hT ha0 hK sh i = C.vertex (idx r) := by
                have hj0 : j.val = 0 := by have := Nat.lt_of_lt_of_eq j.isLt (by rw [hi, hSzR]); omega
                have hX : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default =
                    (sk.sddEdgeNbrs.getD (sk.i2f.getD r 0) #[]).getD 0 default := by
                  rw [hj0]; exact congrArg (fun a => a.getD 0 default) (congrArg (fun x => sk.sddEdgeNbrs.getD x #[]) hi)
                have hCR : cRing D hT ha0 hK sh i = C.vertex (idx r) := by
                  have hF : i = ⟨sk.i2f.getD r 0 % K, Nat.mod_lt _ hKPos⟩ :=
                    Fin.ext (by dsimp only; rw [hi, Nat.mod_eq_of_lt (by rw [hI2fAt r hr]; exact (hKeepLt r hr).1)])
                  rw [hF]; exact hCRKeep r hr
                exact ⟨by rw [hX, ha], by rw [hX, hb], hCR⟩
              have h01 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p1 0 := fun h => by have := hI2fInj p0 p1 hp0Lt hp1Lt h; omega
              have h02 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p0 p2 hp0Lt hp2Lt h; omega
              have h12 : sk.i2f.getD p1 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p1 p2 hp1Lt hp2Lt h; omega
              dsimp only
              by_cases c0 : i.val = sk.i2f.getD p0 0
              · obtain ⟨h1, h2, hCR⟩ := hRowPair p0 hp0Lt 0 2 hSzP0 hP0a hP0b c0
                rw [h1, h2, hCR]; dsimp only [sddPick]; rw [ite_eq_left c0, hZ0, hZ2]; exact hd0
              · by_cases c1 : i.val = sk.i2f.getD p1 0
                · obtain ⟨h1, h2, hCR⟩ := hRowPair p1 hp1Lt 1 0 hSzP1 hP1a hP1b c1
                  rw [h1, h2, hCR]; dsimp only [sddPick]; rw [ite_eq_right c0, ite_eq_left c1, hZ1, hZ0]; exact hd1
                · by_cases c2 : i.val = sk.i2f.getD p2 0
                  · obtain ⟨h1, h2, hCR⟩ := hRowPair p2 hp2Lt 2 1 hSzP2 hP2a hP2b c2
                    rw [h1, h2, hCR]; dsimp only [sddPick]; rw [ite_eq_right c0, ite_eq_right c1, hZ2, hZ1]; exact hd2
                  · exact absurd (Nat.lt_of_lt_of_eq j.isLt (hSddZero i.val i.isLt c0 c1 c2)) (Nat.not_lt_zero _)
            hSDD_inj := fun i1 i2 j1 j2 heq => by
              have hMem3 (i : Fin K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
                  (i.val = sk.i2f.getD p0 0 ∨ i.val = sk.i2f.getD p1 0 ∨ i.val = sk.i2f.getD p2 0) ∧ j.val = 0 := by
                by_contra hB; push Not at hB
                by_cases c0 : i.val = sk.i2f.getD p0 0
                · have := Nat.lt_of_lt_of_eq j.isLt (by rw [c0, hSzP0]); have := hB (Or.inl c0); omega
                · by_cases c1 : i.val = sk.i2f.getD p1 0
                  · have := Nat.lt_of_lt_of_eq j.isLt (by rw [c1, hSzP1]); have := hB (Or.inr (Or.inl c1)); omega
                  · by_cases c2 : i.val = sk.i2f.getD p2 0
                    · have := Nat.lt_of_lt_of_eq j.isLt (by rw [c2, hSzP2]); have := hB (Or.inr (Or.inr c2)); omega
                    · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt (hSddZero i.val i.isLt c0 c1 c2))
              obtain ⟨h1M, hj1⟩ := hMem3 i1 j1; obtain ⟨h2M, hj2⟩ := hMem3 i2 j2
              have h01 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p1 0 := fun h => by have := hI2fInj p0 p1 hp0Lt hp1Lt h; omega
              have h02 : sk.i2f.getD p0 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p0 p2 hp0Lt hp2Lt h; omega
              have h12 : sk.i2f.getD p1 0 ≠ sk.i2f.getD p2 0 := fun h => by have := hI2fInj p1 p2 hp1Lt hp2Lt h; omega
              refine ⟨Fin.ext ?_, by omega⟩
              dsimp only [sddPick] at heq
              rcases h1M with a | a | a <;> rcases h2M with b | b | b
              · rw [a, b]
              · rw [ite_eq_left a, ite_eq_right (b.trans_ne h01.symm), ite_eq_left b] at heq; exact absurd heq hF01
              · rw [ite_eq_left a, ite_eq_right (b.trans_ne h02.symm), ite_eq_right (b.trans_ne h12.symm)] at heq; exact absurd heq hF02
              · rw [ite_eq_right (a.trans_ne h01.symm), ite_eq_left a, ite_eq_left b] at heq; exact absurd heq.symm hF01
              · rw [a, b]
              · rw [ite_eq_right (a.trans_ne h01.symm), ite_eq_left a, ite_eq_right (b.trans_ne h02.symm), ite_eq_right (b.trans_ne h12.symm)] at heq; exact absurd heq hF12
              · rw [ite_eq_right (a.trans_ne h02.symm), ite_eq_right (a.trans_ne h12.symm), ite_eq_left b] at heq; exact absurd heq.symm hF02
              · rw [ite_eq_right (a.trans_ne h02.symm), ite_eq_right (a.trans_ne h12.symm), ite_eq_right (b.trans_ne h01.symm), ite_eq_left b] at heq; exact absurd heq.symm hF12
              · rw [a, b]
            hDSS_dir := fun u => by
              dsimp only
              rw [hCRKeep u.val u.isLt, hCRKeep ((u.val + 1) % Kp) (Nat.mod_lt _ hKpPos)]
              have hNextU : (st (idx u.val)).sNext = C.vertex (idx ((u.val + 1) % Kp)) := by
                rw [← hNext (idx u.val), hIdxRot u.val]
              have hZ : (deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by omega)⟩).val =
                  (st (idx u.val)).vR := by
                rw [hDssAt u.val u.isLt]
                by_cases c1 : (p0 ≤ u.val && u.val < p1) = true
                · rw [ite_eq_left c1, hZ0]
                  have hb := Bool.and_eq_true _ _ |>.mp c1
                  have h0 := decide_eq_true_eq.mp hb.1; have h1 := decide_eq_true_eq.mp hb.2
                  have hR := (hRun0 (u.val - p0) (by omega)).1; rw [ite_eq_left (by omega)] at hR
                  have hIU : (⟨(s0 + (p0 + (u.val - p0)) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx u.val :=
                    Fin.ext (by dsimp only [idx]; rw [show p0 + (u.val - p0) = u.val by omega])
                  rw [hIU] at hR; exact hR.symm
                · rw [ite_eq_right c1]
                  by_cases c2 : (p1 ≤ u.val && u.val < p2) = true
                  · rw [ite_eq_left c2, hZ1]
                    have hb := Bool.and_eq_true _ _ |>.mp c2
                    have h0 := decide_eq_true_eq.mp hb.1; have h1 := decide_eq_true_eq.mp hb.2
                    have hR := (hRun1 (u.val - p1) (by omega)).1; rw [ite_eq_left (by omega)] at hR
                    have hIU : (⟨(s0 + (p1 + (u.val - p1)) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx u.val :=
                      Fin.ext (by dsimp only [idx]; rw [show p1 + (u.val - p1) = u.val by omega])
                    rw [hIU] at hR; exact hR.symm
                  · rw [ite_eq_right c2, hZ2]
                    have hNot1 : ¬(p0 ≤ u.val ∧ u.val < p1) := fun h => c1 (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩)
                    have hNot2 : ¬(p1 ≤ u.val ∧ u.val < p2) := fun h => c2 (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩)
                    let j := (u.val + Kp - p2) % Kp
                    have hjLt : j < p0 + Kp - p2 := by
                      by_cases hge : p2 ≤ u.val
                      · have : j = u.val - p2 := by
                          dsimp [j]; rw [show u.val + Kp - p2 = (u.val - p2) + Kp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        omega
                      · have : j = u.val + Kp - p2 := by dsimp [j]; exact Nat.mod_eq_of_lt (by omega)
                        omega
                    have hEqJ : (p2 + j) % Kp = u.val := by
                      dsimp [j]; rw [Nat.add_mod_mod, show p2 + (u.val + Kp - p2) = u.val + Kp by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
                    have hR := (hRun2 j (by omega)).1; rw [ite_eq_left hjLt] at hR
                    have hIU : (⟨(s0 + (p2 + j) % Kp) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) = idx u.val :=
                      Fin.ext (by dsimp only [idx]; rw [hEqJ, Nat.mod_eq_of_lt u.isLt])
                    rw [hIU] at hR; exact hR.symm
              rw [hZ, ← hNextU]; exact fOut_dir_eq_o (hCShell (idx u.val)) (st (idx u.val))
            hDSS_inj := fun u1 u2 heq => by
              dsimp only at heq
              have hM : (C.vertex (idx u1.val), (st (idx u1.val)).sNext) ∈ dirE (st (idx u2.val)).fOut := by
                rw [← heq]; simpa only [dirE] using (st (idx u1.val)).fOut_dir
              rw [fOut_dir_eq_o (hCShell _) _] at hM
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
              rcases hM with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
              · exact Fin.ext (hIdxInj u1.val u2.val u1.isLt u2.isLt (C.vertex_injective hA))
              · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hNext _ ▸ hCShell _) (hB.symm ▸ (st (idx u2.val)).vR_mem))
              · exact False.elim (not_mem_pair_of_disj (disjoint_shell_deep D) (hCShell _) (hA ▸ (st (idx u2.val)).vR_mem))
            hEar_dir := fun e => by
              have he0 : e = (⟨0, by omega⟩ : Fin sk.ears.size) := Fin.ext (by have := e.isLt; omega)
              subst he0
              have hE0 : sk.ears[(⟨0, by omega⟩ : Fin sk.ears.size)] = (rep, fm) := by
                have h := congrArg (fun L => L[0]?) hEars
                simp only [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : 0 < sk.ears.size)] at h
                exact Option.some.inj (by simpa using h)
              change match sk.ears[(⟨0, by omega⟩ : Fin sk.ears.size)] with | (rep, fm) => _ = _
              rw [hE0]; dsimp only
              have hE0L : sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩ = (rep, fm) := by simp [hEars]
              have hVP_eq : cRing D hT ha0 hK sh ⟨sk.i2f.getD rep 0 % K, Nat.mod_lt _ hKPos⟩ = vP := by
                have hfuLt : fu < K := by have := (hKeepLt rep hRepLt).1; rwa [← hI2fAt rep hRepLt] at this
                have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨fu, hfuLt⟩
                have hEqL : cRing D hT ha0 hK sh ⟨fu, hfuLt⟩ = PR.vertex ⟨fu, by omega⟩ := by
                  unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
                  exact hS.symm
                rw [show (⟨sk.i2f.getD rep 0 % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨fu, hfuLt⟩ from
                  Fin.ext (Nat.mod_eq_of_lt hfuLt), hEqL]
                exact congrArg PR.vertex (Fin.ext hFuEq)
              have hVN_eq : cRing D hT ha0 hK sh ⟨sk.i2f.getD ((rep + 1) % Kp) 0 % K, Nat.mod_lt _ hKPos⟩ = vN := by
                have hfvLt : fv < K := by have := (hKeepLt ((rep + 1) % Kp) (Nat.mod_lt _ hKpPos)).1; rwa [← hI2fAt _ (Nat.mod_lt _ hKpPos)] at this
                have hS := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨fv, hfvLt⟩
                have hEqL : cRing D hT ha0 hK sh ⟨fv, hfvLt⟩ = PR.vertex ⟨fv, by omega⟩ := by
                  unfold cRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx at hS ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
                  exact hS.symm
                rw [show (⟨sk.i2f.getD ((rep + 1) % Kp) 0 % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨fv, hfvLt⟩ from
                  Fin.ext (Nat.mod_eq_of_lt hfvLt), hEqL]
                exact congrArg PR.vertex (Fin.ext hFvEq')
              change dirE fEar =
                {(cRing D hT ha0 hK sh ⟨sk.i2f.getD (sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).1 0 % K, Nat.mod_lt _ hKPos⟩,
                  cRing D hT ha0 hK sh ⟨(sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).2 % K, Nat.mod_lt _ hKPos⟩),
                 (cRing D hT ha0 hK sh ⟨(sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).2 % K, Nat.mod_lt _ hKPos⟩,
                  cRing D hT ha0 hK sh ⟨sk.i2f.getD (((sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).1 + 1) % Kp) 0 % K, Nat.mod_lt _ hKPos⟩),
                 (cRing D hT ha0 hK sh ⟨sk.i2f.getD (((sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).1 + 1) % Kp) 0 % K, Nat.mod_lt _ hKPos⟩,
                  cRing D hT ha0 hK sh ⟨sk.i2f.getD (sk.ears.toList.get ⟨0, by rw [hEars]; simp⟩).1 0 % K, Nat.mod_lt _ hKPos⟩)}
              simp only [hE0L]
              rw [hVP_eq, hCRFm, hVN_eq]; exact hEarDir
            hEar_inj := fun e1 e2 _ => Fin.ext (by have := e1.isLt; have := e2.isLt; omega) }
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hPsLen

/-! ### Section 3F: Public `d ∈ {2, 3}` Cover-Align Theorems & Unified Dispatcher (`DPPart00..07`) -/

theorem optReflect_residualTarget (mirror : Bool) (D : C30) (hT : ResidualTarget D) :
    ResidualTarget (optReflectCover mirror D) := by
  cases mirror
  · exact hT
  · exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT

theorem optReflect_attachedLeafCount (mirror : Bool) (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) : attachedLeafCount (optReflectCover mirror D) = 0 := by
  cases mirror
  · exact ha0
  · exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0

theorem optReflect_shellCount (mirror : Bool) (D : C30) {K : Nat} (hK : shellCount D = K) :
    shellCount (optReflectCover mirror D) = K := by
  cases mirror
  · exact hK
  · exact (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK

lemma rotateWordLeft_sum_eq (k : Nat) (word : List Nat) :
    (rotateWordLeft k word).sum = word.sum := by
  unfold rotateWordLeft
  by_cases h0 : word.length = 0
  · rw [h0]; cases word with
    | nil => rfl
    | cons _ _ => simp at h0
  · have hPos : 0 < word.length := by omega
    rw [list_sum_range_eq_finset_sum, ← Fin.sum_univ_eq_sum_range]
    let e : Fin word.length ≃ Fin word.length :=
      { toFun := fun t => ⟨(k + t.val) % word.length, Nat.mod_lt _ hPos⟩
        invFun := fun t => ⟨(t.val + word.length - k % word.length) % word.length, Nat.mod_lt _ hPos⟩
        left_inv := fun t => Fin.ext (by
          dsimp only; have hk := Nat.mod_lt k hPos
          rw [show (k + t.val) % word.length = (k % word.length + t.val) % word.length by
            rw [Nat.add_mod k t.val, Nat.add_mod (k % word.length) t.val, Nat.mod_mod]]
          by_cases c : k % word.length + t.val < word.length
          · rw [Nat.mod_eq_of_lt c, show k % word.length + t.val + word.length - k % word.length = t.val + word.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          · have hLt2 : k % word.length + t.val - word.length < word.length := by omega
            rw [show k % word.length + t.val = (k % word.length + t.val - word.length) + word.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hLt2,
                show k % word.length + t.val - word.length + word.length - k % word.length = t.val by omega,
                Nat.mod_eq_of_lt t.isLt])
        right_inv := fun t => Fin.ext (by
          dsimp only; have hk := Nat.mod_lt k hPos
          rw [Nat.add_mod_mod, show k + (t.val + word.length - k % word.length) =
                (k - k % word.length) + t.val + word.length by have := Nat.mod_le k word.length; omega,
              Nat.add_mod_right, show k - k % word.length = word.length * (k / word.length) by have := Nat.div_add_mod k word.length; omega,
              show word.length * (k / word.length) + t.val = t.val + word.length * (k / word.length) by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]) }
    have hEq := Equiv.sum_comp e (fun i : Fin word.length => word.getD i.val 0)
    change ∑ x : Fin word.length, word.getD ((k + x.val) % word.length) 0 = _
    rw [show (∑ x : Fin word.length, word.getD ((k + x.val) % word.length) 0) =
          ∑ i : Fin word.length, word.getD i.val 0 from hEq]
    have hL : word = (List.range word.length).map (fun i => word.getD i 0) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp [List.getD, hi1]
    conv_rhs => rw [hL]
    rw [list_sum_range_eq_finset_sum, ← Fin.sum_univ_eq_sum_range]

/-- Exact `mirror = false` Engine-0 cover alignment for ALL `d ∈ {2, 3}`, `cSS = 0` skeletons
satisfying `checkD23CoreShape sk = true` (`55`, `544`, `4444`, `d=3 f=1`, and `d=2`). -/
noncomputable def skelS3CoverAlign_d23_false
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (sk : SkelS3) (modeId gMax : Nat) (isZMode : Bool)
    (word : List Nat) (path : Nat → Nat × Nat)
    (hWF : checkSkelS3WF sk = true) (hCSS0 : sk.cSS = 0)
    (hShape : checkD23CoreShape sk = true)
    (hD : deepCount D = sk.d)
    (hMode : modeId = 0 ∨ modeId = 1)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList)
    (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < sk.K, word.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K, fanDegree D (cRing D hT ha0 hK sh t) = word.getD t.val 0)
    (hPathMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax)
    (hPathFst : ∀ t < sk.K, (path t).1 = word.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t))
    (hDssMid : sk.d = 3 → isBothLong4444 sk = true →
      ∀ i : Fin sk.K, sk.dssDeep.getD i.val 0 = 1 →
        ∀ (f : D.Face) (z : Fin D.m), f ∈ dssFaces D → z ∈ DeepSites D →
          cRing D hT ha0 hK sh i ∈ f.val →
          cRing D hT ha0 hK sh ⟨(i.val + 1) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ ∈ f.val →
          z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D z = 2) :
    SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode word path false := by
  have core : SkelS3CoreAlign D hT ha0 sk hK sh hWF := by
    unfold checkD23CoreShape at hShape
    by_cases hd2 : sk.d = 2
    · simp only [hd2, beq_self_eq_true, ↓reduceIte] at hShape
      exact d2_coreAlign_of_hShell D hT ha0 hm30 hPureEmpty hClean (by rw [hD, hd2]) sk hWF hShape hK sh hHShell
    · by_cases hd3 : sk.d = 3
      · simp only [hd3, show ((3 : Nat) == 2) = false from rfl, beq_self_eq_true,
          hCSS0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hShape
        by_cases hddd0 : sk.dddEdgeNbrs.size = 0
        · simp only [hddd0, beq_self_eq_true, ↓reduceIte] at hShape
          exact d3_f0_coreAlign_of_hShell D hT ha0 hm30 hPureEmpty hClean (by rw [hD, hd3]) sk hWF hShape hK sh hHShell (hDssMid hd3)
        · simp only [beq_false_of_ne hddd0, Bool.false_eq_true, ↓reduceIte] at hShape
          exact d3_f1_coreAlign_of_hShell D hT ha0 hm30 hPureEmpty hClean (by rw [hD, hd3]) sk hWF hShape hK sh hHShell
      · simp only [beq_false_of_ne hd2, beq_false_of_ne hd3, Bool.false_eq_true, ↓reduceIte] at hShape
  exact skelS3CoverAlign_of_coreAlign D hT ha0 sk modeId gMax isZMode word path
    hWF hCSS0 hMode hClean hK sh core hWLen hWSum hWLe hWord hPathMem hPathFst hPathNxt

/-- Exact `mirror = false` Engine-3 cover alignment for ALL `d = 3, cSS = 1` skeletons
satisfying `checkD3CSS1Core sk = true` (`P01 (6,62)` + `P07 (9,61)`). -/
noncomputable def skelS3CoverAlignE3_d3_false
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat)
    (execWord : List Nat) (path : Nat → Nat × Nat)
    (hWF : checkSkelS3WF sk = true) (hCSS1 : sk.cSS = 1)
    (hC1 : checkD3CSS1Core sk = true)
    (hMode : modeId = 4 ∨ modeId = 5)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell D hT ha0 hK sh false).toList = sk.hShell.toList)
    (hWLen : execWord.length = sk.K) (hWSum : 0 < execWord.sum)
    (hWLe : ∀ i < sk.K, execWord.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K,
      fanDegree D (cRing D hT ha0 hK ((sh + (mkSkelMetaS3 sk modeId).fu) % sk.K) t) = execWord.getD t.val 0)
    (hPathMem : ∀ t, path t ∈ statesForModeS3 true modeId gMax)
    (hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0)
    (hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId gMax (path t)) :
    SkelS3CoverAlignE3 D hT ha0 sk modeId gMax true execWord path false :=
  skelS3CoverAlignE3_of_coreAlign D hT ha0 sk modeId gMax execWord path
    hWF hCSS1 hMode hClean hK sh
    (d3_cSS1_coreAlign_of_hShell D hT ha0 hm30 hClean hD3 hc1 hc2 sk hWF hC1 hK sh hHShell)
    hWLen hWSum hWLe hWord
    (d3_cSS1_earFm_hShell2 D hT ha0 sk hWF hC1 hK sh hHShell modeId hMode)
    hPathMem hPathFst hPathNxt

/-- **Unified `d ∈ {2, 3}` Cover-Align Dispatcher** (both `mirror = false` and `mirror = true`
via `optReflectCover`, both `cSS = 0` Engine-0 and `cSS = 1` Engine-3), consuming
`checkD23CoreShape sk = true` straight from `dpPart_d23_core_sound` + `dpPart_all_d23_core_ok`. -/
noncomputable def k3TreeSchema3Align_d23_of_matching
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (sk : SkelS3) (mirror : Bool)
    (hWF : checkSkelS3WF sk = true) (hShape : checkD23CoreShape sk = true)
    (hD : deepCount D = sk.d)
    (hK : shellCount D = sk.K) (sh : Nat)
    (hHShell : (canonicalDihedralHShell (optReflectCover mirror D)
      (optReflect_residualTarget mirror D hT)
      (optReflect_attachedLeafCount mirror D hT ha0)
      (optReflect_shellCount mirror D hK) sh false).toList = sk.hShell.toList)
    (word : List Nat) (gMax : Nat)
    (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < sk.K, word.getD i 0 ≤ gMax) :
    (sk.cSS = 0 →
      pureShellSites D = ∅ →
      (∀ t : Fin sk.K,
        fanDegree (optReflectCover mirror D) (cRing (optReflectCover mirror D)
          (optReflect_residualTarget mirror D hT)
          (optReflect_attachedLeafCount mirror D hT ha0)
          (optReflect_shellCount mirror D hK) sh t) = word.getD t.val 0) →
      (sk.d = 3 → isBothLong4444 sk = true →
        ∀ i : Fin sk.K, sk.dssDeep.getD i.val 0 = 1 →
          ∀ (f : (optReflectCover mirror D).Face) (z : Fin (optReflectCover mirror D).m),
            f ∈ dssFaces (optReflectCover mirror D) → z ∈ DeepSites (optReflectCover mirror D) →
            cRing (optReflectCover mirror D) (optReflect_residualTarget mirror D hT)
              (optReflect_attachedLeafCount mirror D hT ha0) (optReflect_shellCount mirror D hK) sh i ∈ f.val →
            cRing (optReflectCover mirror D) (optReflect_residualTarget mirror D hT)
              (optReflect_attachedLeafCount mirror D hT ha0) (optReflect_shellCount mirror D hK) sh
              ⟨(i.val + 1) % sk.K, Nat.mod_lt _ ((optReflect_shellCount mirror D hK) ▸
                shellCount_pos_of_residual (optReflectCover mirror D) (optReflect_residualTarget mirror D hT))⟩ ∈ f.val →
            z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree (optReflectCover mirror D) z = 2) →
      ∀ (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat),
        (modeId = 0 ∨ modeId = 1) →
        (∀ t, path t ∈ statesForModeS3 isZMode modeId gMax) →
        (∀ t < sk.K, (path t).1 = word.getD t 0) →
        (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)) →
        SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode word path mirror) ×
    (sk.cSS = 1 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      ∀ (modeId : Nat) (path : Nat → Nat × Nat),
        (modeId = 4 ∨ modeId = 5) →
        let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
        (∀ t : Fin sk.K,
          fanDegree (optReflectCover mirror D) (cRing (optReflectCover mirror D)
            (optReflect_residualTarget mirror D hT)
            (optReflect_attachedLeafCount mirror D hT ha0)
            (optReflect_shellCount mirror D hK)
            ((sh + (mkSkelMetaS3 sk modeId).fu) % sk.K) t) = execWord.getD t.val 0) →
        (∀ t, path t ∈ statesForModeS3 true modeId gMax) →
        (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
        (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId gMax (path t)) →
        SkelS3CoverAlignE3 D hT ha0 sk modeId gMax true execWord path mirror) := by
  refine ⟨fun hCSS0 hPure hWord hDssMid modeId isZMode path hMode hPM hPF hPN => ?_,
          fun hCSS1 hc1 hc2 modeId path hMode hWord hPM hPF hPN => ?_⟩
  · cases mirror with
    | false =>
      exact skelS3CoverAlign_d23_false D hT ha0 hm30 hPure hClean sk modeId gMax isZMode
        word path hWF hCSS0 hShape hD hMode hK sh hHShell hWLen hWSum hWLe hWord hPM hPF hPN hDssMid
    | true =>
      exact skelS3CoverAlign_mirror_of_reflect D hT ha0
        (skelS3CoverAlign_d23_false (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D)
          (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT)
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0)
          hm30
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_pureShellSites D).trans hPure)
          ((DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.reflectCover_oooBoundaryEdges_empty_iff D hT.1).mpr hClean)
          sk modeId gMax isZMode word path hWF hCSS0 hShape
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_deepCount D).trans hD)
          hMode ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK)
          sh hHShell hWLen hWSum hWLe hWord hPM hPF hPN hDssMid)
  · have hD3_C1 : sk.d = 3 ∧ checkD3CSS1Core sk = true := by
      unfold checkD23CoreShape at hShape
      by_cases hd2 : sk.d = 2
      · simp only [hd2, beq_self_eq_true, ↓reduceIte] at hShape
        unfold checkD2Core at hShape; dsimp only at hShape
        cases hps : (List.range sk.K).filter (fun i => sk.hShell.toList.getD i 0 == 4) with
        | nil => rw [hps] at hShape; cases hShape
        | cons a tl => cases tl with
          | nil => rw [hps] at hShape; cases hShape
          | cons b tl2 => cases tl2 with
            | cons _ _ => rw [hps] at hShape; cases hShape
            | nil => rw [hps] at hShape; simp only [Bool.and_eq_true, beq_iff_eq] at hShape; omega
      · by_cases hd3 : sk.d = 3
        · simp only [hd3, show ((3 : Nat) == 2) = false from rfl, beq_self_eq_true,
            hCSS1, ↓reduceIte] at hShape
          exact ⟨hd3, hShape⟩
        · simp only [beq_false_of_ne hd2, beq_false_of_ne hd3, Bool.false_eq_true, ↓reduceIte] at hShape
    have hEWLen : (rotateWordLeft (mkSkelMetaS3 sk modeId).fu word).length = sk.K := by
      rw [rotateWordLeft_length, hWLen]
    have hEWSum : 0 < (rotateWordLeft (mkSkelMetaS3 sk modeId).fu word).sum := by
      rw [rotateWordLeft_sum_eq]; exact hWSum
    have hEWLe : ∀ i < sk.K, (rotateWordLeft (mkSkelMetaS3 sk modeId).fu word).getD i 0 ≤ gMax := by
      intro i hi
      rw [rotateWordLeft_getD _ _ (by omega : i < word.length)]
      exact hWLe _ (by rw [← hWLen]; exact Nat.mod_lt _ (by omega))
    cases mirror with
    | false =>
      exact skelS3CoverAlignE3_d3_false D hT ha0 hm30 hClean (by rw [hD, hD3_C1.1]) hc1 hc2
        sk modeId gMax _ path hWF hCSS1 hD3_C1.2 hMode hK sh hHShell hEWLen hEWSum hEWLe hWord hPM hPF hPN
    | true =>
      exact skelS3CoverAlignE3_mirror_of_reflect D hT ha0
        (skelS3CoverAlignE3_d3_false (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover D)
          (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_residualTarget D hT)
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_attachedLeafCount D hT.1).trans ha0)
          hm30
          ((DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign.reflectCover_oooBoundaryEdges_empty_iff D hT.1).mpr hClean)
          (by rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_deepCount, hD, hD3_C1.1])
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_singlePocketCount D).trans hc1)
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_doublePocketCount D).trans hc2)
          sk modeId gMax _ path hWF hCSS1 hD3_C1.2 hMode
          ((DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_shellCount D).trans hK)
          sh hHShell hEWLen hEWSum hEWLe hWord hPM hPF hPN)

/-- Class 1 (`Engine-0`): `(d=2, cSS=0, B=16, K=12, z)` (`P01 (2,23)`, `sid ∈ {3, 4}`). -/
noncomputable def k3TreeSchema3Align_d2_B16_K12_z
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (sk : SkelS3) (mirror : Bool) (hWF : checkSkelS3WF sk = true) (hShape : checkD23CoreShape sk = true)
    (_hB : D.B = 16) (hK : shellCount D = sk.K) (_hKEq : sk.K = 12) (hDEq : sk.d = 2) (hCSS0 : sk.cSS = 0)
    (hD : deepCount D = 2) (sh : Nat)
    (hHShell : (canonicalDihedralHShell (optReflectCover mirror D)
      (optReflect_residualTarget mirror D hT)
      (optReflect_attachedLeafCount mirror D hT ha0)
      (optReflect_shellCount mirror D hK) sh false).toList = sk.hShell.toList)
    (word : List Nat) (gMax : Nat) (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < sk.K, word.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K,
      fanDegree (optReflectCover mirror D) (cRing (optReflectCover mirror D)
        (optReflect_residualTarget mirror D hT)
        (optReflect_attachedLeafCount mirror D hT ha0)
        (optReflect_shellCount mirror D hK) sh t) = word.getD t.val 0)
    (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat) (hMode : modeId = 0 ∨ modeId = 1)
    (hPM : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax)
    (hPF : ∀ t < sk.K, (path t).1 = word.getD t 0)
    (hPN : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)) :
    SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode word path mirror :=
  (k3TreeSchema3Align_d23_of_matching D hT ha0 hm30 hClean sk mirror hWF hShape
    (by rw [hD, hDEq]) hK sh hHShell word gMax hWLen hWSum hWLe).1
    hCSS0 hPureEmpty hWord (fun hd3 => by omega)
    modeId isZMode path hMode hPM hPF hPN

/-- Class 2/3/4 (`Engine-0`): `(d=3, cSS=0, B=16/17/18, K=11/10/9, bh/{bh,z})`. -/
noncomputable def k3TreeSchema3Align_d3_cSS0_of_matching
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPureEmpty : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (sk : SkelS3) (mirror : Bool) (hWF : checkSkelS3WF sk = true) (hShape : checkD23CoreShape sk = true)
    (hK : shellCount D = sk.K) (hDEq : sk.d = 3) (hCSS0 : sk.cSS = 0)
    (hD : deepCount D = 3) (sh : Nat)
    (hHShell : (canonicalDihedralHShell (optReflectCover mirror D)
      (optReflect_residualTarget mirror D hT)
      (optReflect_attachedLeafCount mirror D hT ha0)
      (optReflect_shellCount mirror D hK) sh false).toList = sk.hShell.toList)
    (word : List Nat) (gMax : Nat) (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < sk.K, word.getD i 0 ≤ gMax)
    (hWord : ∀ t : Fin sk.K,
      fanDegree (optReflectCover mirror D) (cRing (optReflectCover mirror D)
        (optReflect_residualTarget mirror D hT)
        (optReflect_attachedLeafCount mirror D hT ha0)
        (optReflect_shellCount mirror D hK) sh t) = word.getD t.val 0)
    (hDssMid : isBothLong4444 sk = true →
      ∀ i : Fin sk.K, sk.dssDeep.getD i.val 0 = 1 →
        ∀ (f : (optReflectCover mirror D).Face) (z : Fin (optReflectCover mirror D).m),
          f ∈ dssFaces (optReflectCover mirror D) → z ∈ DeepSites (optReflectCover mirror D) →
          cRing (optReflectCover mirror D) (optReflect_residualTarget mirror D hT)
            (optReflect_attachedLeafCount mirror D hT ha0) (optReflect_shellCount mirror D hK) sh i ∈ f.val →
          cRing (optReflectCover mirror D) (optReflect_residualTarget mirror D hT)
            (optReflect_attachedLeafCount mirror D hT ha0) (optReflect_shellCount mirror D hK) sh
            ⟨(i.val + 1) % sk.K, Nat.mod_lt _ ((optReflect_shellCount mirror D hK) ▸
              shellCount_pos_of_residual (optReflectCover mirror D) (optReflect_residualTarget mirror D hT))⟩ ∈ f.val →
          z ∈ f.val → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree (optReflectCover mirror D) z = 2)
    (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat) (hMode : modeId = 0 ∨ modeId = 1)
    (hPM : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax)
    (hPF : ∀ t < sk.K, (path t).1 = word.getD t 0)
    (hPN : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)) :
    SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode word path mirror :=
  (k3TreeSchema3Align_d23_of_matching D hT ha0 hm30 hClean sk mirror hWF hShape
    (by rw [hD, hDEq]) hK sh hHShell word gMax hWLen hWSum hWLe).1
    hCSS0 hPureEmpty hWord (fun _ => hDssMid) modeId isZMode path hMode hPM hPF hPN

/-- Class 5 (`Engine-3`): `(d=3, cSS=1, B=18, K=9, all)` (`P01 (6,62)` + `P07 (9,61)`). -/
noncomputable def k3TreeSchema3AlignE3_d3_cSS1_B18_K9_all
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hClean : oooBoundaryEdges D = ∅)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (sk : SkelS3) (mirror : Bool) (hWF : checkSkelS3WF sk = true) (hShape : checkD23CoreShape sk = true)
    (hK : shellCount D = sk.K) (hDEq : sk.d = 3) (hCSS1 : sk.cSS = 1)
    (hD : deepCount D = 3) (sh : Nat)
    (hHShell : (canonicalDihedralHShell (optReflectCover mirror D)
      (optReflect_residualTarget mirror D hT)
      (optReflect_attachedLeafCount mirror D hT ha0)
      (optReflect_shellCount mirror D hK) sh false).toList = sk.hShell.toList)
    (word : List Nat) (gMax : Nat) (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < sk.K, word.getD i 0 ≤ gMax)
    (modeId : Nat) (path : Nat → Nat × Nat) (hMode : modeId = 4 ∨ modeId = 5)
    (hWord : let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
      ∀ t : Fin sk.K,
        fanDegree (optReflectCover mirror D) (cRing (optReflectCover mirror D)
          (optReflect_residualTarget mirror D hT)
          (optReflect_attachedLeafCount mirror D hT ha0)
          (optReflect_shellCount mirror D hK)
          ((sh + (mkSkelMetaS3 sk modeId).fu) % sk.K) t) = execWord.getD t.val 0)
    (hPM : ∀ t, path t ∈ statesForModeS3 true modeId gMax)
    (hPF : ∀ t < sk.K, (path t).1 = (rotateWordLeft (mkSkelMetaS3 sk modeId).fu word).getD t 0)
    (hPN : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId gMax (path t)) :
    SkelS3CoverAlignE3 D hT ha0 sk modeId gMax true
      (rotateWordLeft (mkSkelMetaS3 sk modeId).fu word) path mirror :=
  (k3TreeSchema3Align_d23_of_matching D hT ha0 hm30 hClean sk mirror hWF hShape
    (by rw [hD, hDEq]) hK sh hHShell word gMax hWLen hWSum hWLe).2
    hCSS1 hc1 hc2 modeId path hMode hWord hPM hPF hPN

end

end DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeOuter
