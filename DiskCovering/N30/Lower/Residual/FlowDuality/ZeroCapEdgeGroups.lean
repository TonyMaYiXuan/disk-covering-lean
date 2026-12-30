module

public import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
import Mathlib.Tactic
meta import DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
meta import DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder

@[expose] public section

/-!
Closure layer for all `3` remaining `hE1G` edge groups across all `159` `a = 0, e1 + e2 > 0`
K4 slices:

1. **Exact corpus audit (`Section 1`)**:
   - `exact_a0_e1e2_edge_counts_ok` (`native_decide`): verifies
     `(total, B≤18 & gMax≥gReqByB, B=19 & gMax=4, gMax=2, allowS1=1 & s1g<gReq, s1g=3, s1g=2, allowS1=0) = (159, 139, 16, 4, 78, 76, 2, 12)`.
   - `all_20_a0_e1e2_exact_audit_ok` (`native_decide`): classifies every `a = 0, e1 + e2 > 0`
     slice across all `20/20` K4 shards (`139` at `B ≤ 18` with `e2 = 0 ∨ (B = 18 ∧ e1 = 0 ∧ e2 = 1)`,
     `16` at `B = 19, e2 = 0, e1 ∈ {1, 2}, gMax = 4, n = 30`, `4` at `gMax = 2, n = 30, d = 2, e1 = 1, e2 = 0`
     with `fd ∈ {147, 149, 188, 202}`), and confirms every `allowS1 = 1, s1gMax < gReqByB B` slice
     has `n = 30 ∧ (s1gMax = 3 ∨ (gMax = 2 ∧ s1gMax = 2))`.
   - `all_20_a0_e1e2_allowS1_zero_boxes_ok` (`native_decide`): confirms every `a = 0, e1 + e2 > 0,
     allowS1 = 0` `.k4Slice` box among all `311` expanded boxes pins `box.c1.hi = 0`.
   - `all_20_a0_e1e2_gMax2_boxes_ok` (`native_decide`): confirms `fd[147]` has `c1 = [0, 0], gCore = [0, 2]`
     and `fd[188, 202]` have `gCore = [0, 2], gTip = [1, 2]` (all with `c2 = [1, 1]`).
2. **Generalized `short_sep` exclusion for excised `ordinary + singleEar` caps (`Section 2`)**:
   - `short_sep_cap_excluded_of_telescope`: abstracts the cap-area bound of
     `Frontend.Realization.short_sep_single_cap_excluded_on_cover` to any `L`-edge boundary arc
     with an `L`-face telescoping cap (`checkShortSepSingleCaps_ok`).
   - `excised_arc_sector_face_telescope`: proves the exact `L`-face telescoping identity for any
     contiguous sub-arc of `ordinary` (`stepLen = 1`, `1` face) and `singleEar` (`stepLen = 2`,
     `2` faces) blocks in a `cert.a = 0, cert.e2 = 0` excised complex `E`.
3. **Unified fan-degree bounds closing `B = 19`, `e2 = 1`, and `s1gMax = 3` (`Section 3`)**:
   - `a0_fanBnds_len_le_max_three_fanDegree`: for ALL `m = 30, a = 0, 17 ≤ D.B`, and
     `(cert.e2 = 0 ∨ D.B ≤ 18)`, EVERY surviving shell vertex satisfies
     `fan.fanBnds.length ≤ max 3 (fanDegree D (P.vertex idx))` (using `angle_dlen4` for
     `D.B - L ≤ 12` and `short_sep` rows `(13, 35)` / `(14, 34)` for `(B = 18, L = 5)`,
     `(B = 19, L = 5)`, and `(B = 19, L = 6)`).
   - `a0_fanBnds_len_le_gReqByB_all_B`: unconditionally closes all `16/16` `B = 19, gMax = 4`
     slices (and all `139/139` `B ≤ 18, gMax ≥ gReqByB B` slices).
   - `a0_tip_fanBnds_le_s1gMax_of_boxGTip`: unconditionally closes `tipSig.g ≤ min env.p.gMax env.p.s1gMax`
     for all `77/79` `allowS1 = 1, s1gMax = 3` slices whenever `box.gTip.hi ≤ min env.p.gMax env.p.s1gMax`
     (automatically discharged across all `311/311` boxes by `FlowDuality.ZeroCapRemainder.box_gCore_gTip_reg0_of_mem`!).
4. **Master unification (`Section 4`)**:
   - `a0_all_159_e1e2_hE1G_closed`: discharges `hE1G` for all `155/159` non-`gMax=2` slices
     with no extra assumptions beyond `hBoxGTip` (already a hypothesis of
     `k4A0BundleOk_hBoxCutoffs_closed`), and on the `4/159` `gMax = 2` slices `fd[147, 149, 188, 202]`
     isolates the exact `hEffLe2: ∀ s ∈ ShellSites D, physicalEffFan ... s ≤ 2` condition
     (matching `TwoDeep.Dispatch:1964` / `FlowDuality.BoxAdapter:2608`, since their `gThrPrice = 3`
     partners `fd[165, 174]` own the `∃ s, 3 ≤ physicalEffFan ... s` branch).
   - `k4A0BundleOk_hBoxCutoffs_e1e2_closed`: direct plug-in into
     `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed` discharging `hE1G`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices directedEdges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath (following_edges)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (boundary_face_directed)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget Q0_gt_four upperRadius_pos upperRadius_lt_one upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (deepCount face_count_euler adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order
   lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real S_ne_zero_real)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH hasDerivAt_threeEdgeH)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerPrev ownerStep chainPolarSpan alphaMax_Q0_eq
   scaledFootprintHalfAngle_mem sqDist_div_U_sq_eq_chordSq
   scaled_consecutive_owner_sqDist_lt scaled_two_step_sqDist_lt
   scaled_voronoiAdjacent_sqDist_lt)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (boundaryPrev_eq_ownerPrev)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafCount singlePocketSites doublePocketCount
   boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one boundaryShift_add
   boundaryShift_eq_iff boundaryPrev_next boundaryNext_prev
   boundaryEdgeFace boundaryEdgeFace_val boundaryEdgeFace_unique
   boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeApex boundaryEdgeApex_spec shellBoundaryEdges
   seven_le_boundary disjoint_boundary_shell isRawOOOEars rawOOOEars_face_val)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox IntInterval RegimeSet WitnessKernel MultiDeepCellSpec gReqByB
   extractDomainPoint maxTipFanDegree multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (K4SliceBoxSpec CellSubBoxSpec MultiDeepPartitionEntry actualMultiDeepPartitionSpecs)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (physicalEffFan)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring (d2OuterBoundaryRegime_of_quadCap_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CorridorDecomp K4CorridorStep K4PocketAndFanGuards isLeafBlock isQuadBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex K4ExcisionBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected survivingPureShell excisedInteriorSites excisedInteriorSites_inter_shell
   blockLeafParent blockBackingFace blockBackingApex blockBackingFace_spec
   excised_outer_fan_structure extractExcisedPatchData
   K4No00Guard K4ExcisedWellFormed ExcisedCoreBlockCover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle materializeK4SliceCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (onlineDeepVKeyOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (noP3_survivingPureShell_of_m30 canonicalizeCorridorDecomp canonicalizeCorridorDecomp_sameCert_gThr
   checkK4Slice_no00_false)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv m30Iv alpha30Iv asin2MIv m30Iv_contains alpha30Iv_contains
   ownerFnIv checkShortSepSingleCaps checkShortSepSingleCaps_ok)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (ownerFnIv_sound ellMValDerIv_sound ellMFn ellMDeriv ellMFn_tangent_le
   radial_descent_ellM heron_two_edge_cap_bound threeEdgeH_convexOn
   threeEdgeH_le_scaledSectorArea convex_tangent_le
   scaledFaceArea_div_U_sq_lt_A0 asin2MIv_contains chainPolarSpan_angle_identity
   chainPolarSpan_add_compl angle_dlen4_two_edge_cap_excluded
   unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (k4BunPayloads decodeFdBundlePair)
open DiskCovering.N30.Lower.Residual.FlowDuality.BoxAdapter
  (a0_e1_fanBnds_len_eq_physicalEffFan a0_canon_fan_length_bridge k4A0BundleOk_hBoxCutoffs_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapRemainder
  (a0_fanBnds_len_le_gReqByB_of_B_le_18)
open scoped BigOperators

/-! ## Section 1: Exact Shard & Box Audit of All `159` `a = 0, e1 + e2 > 0` Slices -/

/-- Counts `(total, B≤18 & gMax≥gReqByB, B=19 & gMax=4, gMax=2, allowS1=1 & s1g<gReq, s1g=3, s1g=2, allowS1=0)`
across all `20/20` K4 shards for `a = 0, e1 + e2 > 0`. -/
def countA0E1E2Edges : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0, 0, 0, 0, 0)) fun acc pi =>
    (List.range (k4BunPayloads pi).size).foldl (init := acc) fun acc bi =>
      match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc)
          fun (t, c18, c19, c2, sLt, s3, s2, s0) si =>
            let sl := bun.slices.getD si default
            if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) then
              let c18' := if decide (sl.B ≤ 18) && decide (gReqByB sl.B ≤ sl.gMax) then c18 + 1 else c18
              let c19' := if sl.B == 19 && sl.gMax == 4 then c19 + 1 else c19
              let c2' := if sl.gMax == 2 then c2 + 1 else c2
              let sLt' := if sl.allowS1 == 1 && decide (sl.s1gMax < gReqByB sl.B) then sLt + 1 else sLt
              let s3' := if sl.allowS1 == 1 && decide (sl.s1gMax < gReqByB sl.B) && sl.s1gMax == 3 then s3 + 1 else s3
              let s2' := if sl.allowS1 == 1 && decide (sl.s1gMax < gReqByB sl.B) && sl.s1gMax == 2 then s2 + 1 else s2
              let s0' := if sl.allowS1 == 0 then s0 + 1 else s0
              (t + 1, c18', c19', c2', sLt', s3', s2', s0')
            else (t, c18, c19, c2, sLt, s3, s2, s0)

def checkA0E1E2EdgeCounts : Bool :=
  countA0E1E2Edges == (159, 139, 16, 4, 78, 76, 2, 12)

theorem exact_a0_e1e2_edge_counts_ok :
    checkA0E1E2EdgeCounts = true := by
  native_decide

/-- Complete decidable classification of every `a = 0, e1 + e2 > 0` slice across all `20/20`
K4 shards into the three edge groups plus exact `allowS1` / `s1gMax` invariants. -/
def checkShardA0E1E2ExactAudit (pi : Fin 20) : Bool :=
  allIdx (k4BunPayloads pi).size fun bi =>
    match (k4BunPayloads pi)[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        let sl := bun.slices.getD si default
        if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) then
          (bun.nTarget == 30 || bun.nTarget == 29) && bun.kind != 103 &&
          (sl.allowS1 == 0 || sl.allowS1 == 1) &&
          (sl.e2 == 0 || (bun.nTarget == 30 && sl.B == 18 && sl.e1 == 0 && sl.e2 == 1 &&
            sl.gMax == 4 && sl.s1gMax == 3)) &&
          ((decide (sl.B ≤ 18) && decide (gReqByB sl.B ≤ sl.gMax)) ||
           (bun.nTarget == 30 && sl.B == 19 && sl.e2 == 0 && (sl.e1 == 1 || sl.e1 == 2) &&
             sl.gMax == 4) ||
           (bun.nTarget == 30 && sl.d == 2 && sl.e1 == 1 && sl.e2 == 0 && sl.gMax == 2 &&
             (sl.allowS1 == 0 || sl.s1gMax == 2) && si == 0 &&
             ((pi.val == 13 && bi == 13) || (pi.val == 5 && bi == 12) ||
              (pi.val == 6 && bi == 19) || (pi.val == 6 && bi == 21)))) &&
          (!(sl.allowS1 == 1 && decide (sl.s1gMax < gReqByB sl.B)) ||
            (bun.nTarget == 30 &&
              (sl.s1gMax == 3 ||
               (sl.gMax == 2 && sl.s1gMax == 2 && si == 0 &&
                 ((pi.val == 6 && bi == 19) || (pi.val == 6 && bi == 21))))))
        else true

theorem all_20_a0_e1e2_exact_audit_ok :
    (List.finRange 20).all checkShardA0E1E2ExactAudit = true := by
  native_decide

/-- Extracts the exact structural invariants for ANY `a = 0, e1 + e2 > 0` slice across all `20/20`
K4 shards from `all_20_a0_e1e2_exact_audit_ok`. -/
theorem a0_e1e2_audit_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    (ha0 : (bun.slices.getD si default).a = 0)
    (he : 0 < (bun.slices.getD si default).e1 ∨ 0 < (bun.slices.getD si default).e2) :
    let sl := bun.slices.getD si default
    bun.kind ≠ 103 ∧
    (sl.allowS1 = 0 ∨ sl.allowS1 = 1) ∧
    (sl.e2 = 0 ∨ (sl.e1 = 0 ∧ sl.B ≤ 18)) ∧
    ((sl.B ≤ 18 ∧ gReqByB sl.B ≤ sl.gMax) ∨
     (sl.B = 19 ∧ sl.e2 = 0 ∧ sl.gMax = 4) ∨
     (sl.gMax = 2 ∧ sl.d = 2 ∧ sl.e1 = 1 ∧ sl.e2 = 0 ∧ (sl.allowS1 = 0 ∨ sl.s1gMax = 2))) ∧
    (sl.allowS1 = 1 → sl.s1gMax < gReqByB sl.B →
      sl.s1gMax = 3 ∨ (sl.gMax = 2 ∧ sl.s1gMax = 2 ∧ sl.gMax < gReqByB sl.B)) := by
  have hP := List.all_eq_true.mp all_20_a0_e1e2_exact_audit_ok pi (List.mem_finRange pi)
  have hBi := (allIdx_iff _ _).mp hP bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  have hSl := (allIdx_iff _ _).mp hBi si hsi
  have heB : (decide (0 < (bun.slices.getD si default).e1) ||
      decide (0 < (bun.slices.getD si default).e2)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact he
  simp only [ha0, beq_self_eq_true, heB, Bool.and_self, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hSl
  refine ⟨hSl.1.1.1.1.2, hSl.1.1.1.2, ?_, ?_, ?_⟩
  · rcases hSl.1.1.2 with h0 | ⟨⟨⟨⟨⟨_, h18⟩, he10⟩, _⟩, _⟩, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨he10, h18.le⟩
  · rcases hSl.1.2 with (⟨h18, hg⟩ | ⟨⟨⟨⟨_, h19⟩, he2⟩, _⟩, hg4⟩) | ⟨⟨⟨⟨⟨⟨⟨_, hd2⟩, he1⟩, he2⟩, hg2⟩, hallow⟩, _⟩, _⟩
    · exact Or.inl ⟨h18, hg⟩
    · exact Or.inr (Or.inl ⟨h19, he2, hg4⟩)
    · exact Or.inr (Or.inr ⟨hg2, hd2, he1, he2, hallow⟩)
  · intro hs1 hlt
    rcases hSl.2 with hnot | ⟨_, h3 | ⟨⟨⟨hg2, hs2⟩, _⟩, _⟩⟩
    · exfalso
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnot
      rcases hnot with h | h
      · exact h hs1
      · exact h hlt
    · exact Or.inl h3
    · exact Or.inr ⟨hg2, hs2, by omega⟩

/-- Verifies across all `311` expanded `.k4Slice` boxes in `actualMultiDeepPartitionSpecs` that
every `a = 0, e1 + e2 > 0, allowS1 = 0` box pins `box.c1.hi = 0`. -/
def checkAllA0E1E2AllowS1ZeroBoxes : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s =>
        match decodeFdBundlePair s.bundleIdx with
        | none => false
        | some (_, _, _, _, bun, _) =>
          let sl := bun.slices.getD s.sliceIdx default
          if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) && sl.allowS1 == 0 then
            ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).all fun (bx, w) =>
              if w == WitnessKernel.k4Flow then bx.c1.hi == 0 else true
          else true

theorem all_20_a0_e1e2_allowS1_zero_boxes_ok :
    checkAllA0E1E2AllowS1ZeroBoxes = true := by
  native_decide

/-- Verifies the exact box invariants for the `3` boxed `gMax = 2` slices `fd[147, 188, 202]`:
`c2 = [1, 1]`, `gCore = [0, 2]`, `fd[147]` has `c1 = [0, 0]`, and `fd[188, 202]` have `gTip = [1, 2]`. -/
def checkAllA0E1E2GMax2Boxes : Bool :=
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).all fun (spec, ent) =>
    ent.items.all fun it =>
      match it with
      | .multi _ => true
      | .k4Slice s =>
        match decodeFdBundlePair s.bundleIdx with
        | none => false
        | some (_, _, _, _, bun, _) =>
          let sl := bun.slices.getD s.sliceIdx default
          if sl.a == 0 && (decide (0 < sl.e1) || decide (0 < sl.e2)) && sl.gMax == 2 then
            ((CellSubBoxSpec.k4Slice s).toSubBoxes spec).all fun (bx, w) =>
              if w == WitnessKernel.k4Flow then
                bx.c2.lo == 1 && bx.c2.hi == 1 && bx.gCore.lo == 0 && bx.gCore.hi == 2 &&
                (if s.bundleIdx == 147 then bx.c1.lo == 0 && bx.c1.hi == 0
                 else bx.gTip.lo == 1 && bx.gTip.hi == 2)
              else true
          else true

theorem all_20_a0_e1e2_gMax2_boxes_ok :
    checkAllA0E1E2GMax2Boxes = true := by
  native_decide

open scoped Classical

/-! ## Section 2: Generalized `short_sep` Exclusion for Excised `ordinary + singleEar` Caps -/

private theorem scaleNat_contains_e1 (n : ℕ) {a : FixedIv} {x : ℝ} (ha : a.Contains x) :
    (FixedIv.scaleInt (n : Int) a).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) ha

private theorem fixedIv_lt_of_hi_lt_lo_e1 {a b : FixedIv} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hlt : a.hi < b.lo) : x < y := by
  have hdiv : (a.hi : ℝ) / (S : ℝ) < (b.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  exact lt_of_le_of_lt ha.2 (hdiv.trans_le hb.1)

private theorem threeEdgeH_tangent_at_gap_e1 {dlV cVal : ℝ}
    (hdl_pos : 0 < dlV) (hdl_lt : dlV < 2 * Real.arcsin upperRadius)
    (hc_le : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
      (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)))
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (j : Fin D.B) :
    threeEdgeH upperRadius dlV -
      ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
        (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV +
      cVal * scaledPolarGap D j ≤ scaledSectorArea D j / upperRadius ^ 2 := by
  have hd_pos := (lemma_B4_ccw_order D hU).2.2.1 j
  have hd_le : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
    have hb3 := (lemma_B3_scaled D hU j).2
    have h1 := (scaledFootprintHalfAngle_mem D hU j).2
    have h2 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next j)).2
    rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
  have hsin : Real.sin (dlV / 2) < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [hdl_pos, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (by linarith only [hdl_lt] : dlV / 2 < Real.arcsin upperRadius)
    rwa [Real.sin_arcsin (by linarith only [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
  have hnn : 0 ≤ Real.sin (dlV / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hdl_pos])
    (by linarith only [hdl_lt, Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
  have htan := convex_tangent_le threeEdgeH_convexOn ⟨hdl_pos, hdl_lt⟩
    (hasDerivAt_threeEdgeH upperRadius_pos.ne' (by nlinarith only [hsin, hnn]))
    ⟨hd_pos.le, hd_le⟩
  have hsec := threeEdgeH_le_scaledSectorArea D hU j
  have hmc := mul_le_mul_of_nonneg_right hc_le hd_pos.le
  linarith only [htan, hsec, hmc]

private theorem ownerStep_eq_boundaryShift_e1 (D : RadialStrictVoronoiCover 30 radius)
    (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
  induction t with
  | zero => simp [ownerStep, boundaryShift_zero]
  | succ m ih =>
    have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
      (Function.iterate_succ_apply' D.boundary.next m x).symm
    rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]

/-- Abstract `short_sep` cap exclusion on `D`: identical to the analytic cap bound in
`Frontend.Realization.short_sep_single_cap_excluded_on_cover`, parameterized by ANY `L`-face
set `fanF` whose sector-minus-face sum telescopes to `cross(p_0, p_L)/2 - orient(s', p_0, p_L)/2`. -/
theorem short_sep_cap_excluded_of_telescope (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {L n fRem : ℕ}
    (hL1 : 1 ≤ L) (hLB : L < D.B) (hn_eq : n = D.B - L) (hf_le : D.faces.card - L ≤ fRem)
    (ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a))
    (hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)))
    (hshort : chainPolarSpan D L a < 2 * Real.arcsin (2 / M0))
    (fanF : Finset D.Face) (hfanF_card : fanF.card = L)
    (htel : (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a)) -
        (∑ f ∈ fanF, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2)
    {tauN gN gD : Int}
    (hRow : (n, fRem, tauN, gN, gD) ∈
      ([(12, 38, 1169837685, 1, 2), (13, 35, 1146511781, 7, 10),
        (14, 34, 1128410974, 3, 20), (15, 33, 1113647128, 1, 5)] : List (Nat × Nat × Int × Int × Int))) :
    False := by
  have hchk := checkShortSepSingleCaps_ok
  unfold checkShortSepSingleCaps at hchk
  have hrowOk := List.all_eq_true.mp hchk (n, fRem, tauN, gN, gD) hRow
  clear hchk
  dsimp only at hrowOk
  set cutIv := FixedIv.ofFrac 71 125
  set twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  set m2 := FixedIv.sq m30Iv
  set sinCut := FixedIv.sin cutIv
  set tauIv := FixedIv.ofFrac tauN 1000000000
  set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
  generalize hown : ownerFnIv q30Iv dlIv = ownRes at hrowOk
  cases ownRes with
  | none => simp only at hrowOk; cases hrowOk
  | some q4 =>
    rcases q4 with ⟨_, _, hvIv, hpIv⟩
    generalize hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv tauIv = ellRes at hrowOk
    cases ellRes with
    | none => simp only at hrowOk; cases hrowOk
    | some evp =>
      rcases evp with ⟨evIv, epIv⟩
      dsimp only at hrowOk
      set cLo := min hpIv.lo epIv.lo
      by_cases hbad : (cLo ≤ 0 || tauIv.lo ≤ cutIv.hi || twoAsin2M.lo ≤ tauIv.hi) = true
      · rw [ite_eq_left hbad] at hrowOk; cases hrowOk
      rw [ite_eq_right hbad] at hrowOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrowOk
      have hparams : 12 ≤ n ∧ 0 < gN ∧ 0 < gD := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
        rcases hRow with ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ |
          ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ <;> decide
      let fanE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin L => ownerStep D j.val a)
      let remE : Finset (Fin D.B) := Finset.univ \ fanE
      have hinj_e : Set.InjOn (fun j : Fin L => ownerStep D j.val a)
          ((Finset.univ : Finset (Fin L)) : Set (Fin L)) := fun i _ j _ h => by
        dsimp only at h; rw [ownerStep_eq_boundaryShift_e1, ownerStep_eq_boundaryShift_e1] at h
        exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
      have hfanE_card : fanE.card = L := by
        unfold fanE; rw [Finset.card_image_of_injOn hinj_e]; simp
      have hremE_card : remE.card = n := by
        unfold remE
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hfanE_card]; omega
      have hF_rem_le : (Finset.univ \ fanF : Finset D.Face).card ≤ fRem := by
        have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hfanF_card]
        omega
      have hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
          (cross (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
          orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2) / upperRadius ^ 2 ≤
          (fRem : ℝ) * A0 := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ fanF) ∪ fanF := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hsec_fan : (∑ j ∈ fanE, scaledSectorArea D j) =
            ∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a) := by
          unfold fanE; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have hdiff_eq : (∑ j ∈ remE, scaledSectorArea D j) +
            (cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
            orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2) =
            ∑ f ∈ Finset.univ \ fanF, scaledFaceArea D f := by
          have hB5 := lemma_B5_area_telescoping D
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hsec_fan] at hB5
          rw [hpartF, Finset.sum_union disjoint_sdiff_self_left] at hB5
          linarith only [hB5, htel]
        rw [← add_div, hdiff_eq, Finset.sum_div]
        calc
          _ ≤ ∑ _ ∈ Finset.univ \ fanF, A0 :=
            Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
          _ = ((Finset.univ \ fanF : Finset D.Face).card : ℝ) * A0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (fRem : ℝ) * A0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hF_rem_le) A0_pos.le
      set dCap := chainPolarSpan D L a
      have hdCap_pos : 0 < dCap := by
        unfold dCap chainPolarSpan
        exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - dCap := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em' _
        have hfan_sum : (∑ j ∈ fanE, scaledPolarGap D j) = dCap := by
          unfold fanE dCap chainPolarSpan; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hfan_sum] at h2pi; linarith
      set p0 := scaledCenter D (D.boundary.owner a)
      set pG := scaledCenter D (D.boundary.owner (ownerStep D L a))
      set r1 := scaledNormRadius D (D.boundary.owner a)
      set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D L a))
      have hr1 := lemma_B1_radial_band D hT.1 a
      have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D L a)
      have hid := chainPolarSpan_angle_identity D hT.1 a (r := L) (by omega)
      have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
        have h1 := asin2MIv_contains.2
        have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
        have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        linarith [Real.pi_gt_three]
      have hang_eq : angle p0 pG = dCap := by
        have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
      have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin dCap := by
        rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]
        field_simp [upperRadius_pos.ne']; ring
      have hheron := heron_two_edge_cap_bound upperRadius_pos
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
      have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) =
          ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 := by
        have h := sqDist_div_U_sq_eq_chordSq p0 pG
        rw [hang_eq, chordSq_eq_cos] at h
        have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by
          ring
        rw [h4, h]; dsimp only [r1, r2, p0, pG, scaledNormRadius]; ring
      have hz_lt4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 < 4 := by
        have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
        rw [← hz_eq, div_lt_iff₀ hu4]
        linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
      have hcap_ge_raw : (1 / 2) * r1 * r2 * Real.sin dCap -
          Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
            (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤
          (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
        rw [sub_div, hcr_eq, ← hz_eq]
        have habs := le_abs_self (orient (scaledCenter D s) p0 pG)
        have hdiv : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 ≤
            |orient (scaledCenter D s) p0 pG| / (2 * upperRadius ^ 2) := by
          have : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 =
              orient (scaledCenter D s) p0 pG / (2 * upperRadius ^ 2) := by ring
          rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
        linarith [hheron]
      by_cases hd_ge : (71 / 125 : ℝ) ≤ dCap
      · have hell_ge := (radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hz_lt4).trans hcap_ge_raw
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        set tauV : ℝ := (tauN : ℝ) / 1000000000
        set dlV : ℝ := (2 * Real.pi - tauV) / (n : ℝ)
        have htauC : tauIv.Contains tauV := FixedIv.ofFrac_contains (by decide)
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
            (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
          simpa only [Int.cast_natCast] using h
        have htau_ge : (71 / 125 : ℝ) < tauV := by
          have h1 := (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)).2
          have hlt : (cutIv.hi : ℝ) / (S : ℝ) < (tauIv.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.1.2) S_pos_real
          exact lt_of_le_of_lt h1 (hlt.trans_le htauC.1)
        have htau_lt : tauV < 2 * Real.arcsin (2 / M0) := by
          have h1 : (tauIv.hi : ℝ) / (S : ℝ) < (twoAsin2M.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.2) S_pos_real
          have h2 : twoAsin2M.Contains (2 * Real.arcsin (2 / M0)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains
          exact lt_of_le_of_lt htauC.2 (h1.trans_le h2.1)
        have hdl_pos : 0 < dlV := by
          dsimp only [dlV]
          exact div_pos (by linarith [htau_lt, h2a2M_lt_pi]) (by exact_mod_cast (show 0 < n by omega))
        have hdl_lt : dlV < 2 * Real.arcsin upperRadius := by
          have htau_gt11 : (111 / 100 : ℝ) < tauV := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
            dsimp only [tauV]
            rcases hRow with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ |
              ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ <;> norm_num
          have h2a := alpha30Iv_contains.1
          have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
          have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hparams.1
          have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
          dsimp only [dlV]; rw [div_lt_iff₀ (by linarith)]; nlinarith
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell htauC
        clear hown hell
        set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
        have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have h1 : (cLo : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo epIv.lo)) S_pos_real.le
          have hring : (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
              (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) := by ring
          rw [hring]; exact h1.trans hhpC.1
        have hc_le_ep : cVal ≤ ellMDeriv tauV :=
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpIv.lo epIv.lo)) S_pos_real.le).trans hepC.1
        have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            cVal * (2 * Real.pi - dCap) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          rw [← hrem_sum, Finset.mul_sum, Finset.sum_div]
          have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV -
              ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) =
              ∑ _ ∈ remE, (threeEdgeH upperRadius dlV -
                ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                  (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) := by
            rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          rw [hconst, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap_e1 hdl_pos hdl_lt hc_le_hp D hT.1 j
        have hcap_tan := ellMFn_tangent_le ⟨htau_ge, htau_lt⟩ ⟨hd_ge, hshort⟩
        have hcap_lb : ellMFn tauV - ellMDeriv tauV * tauV + cVal * dCap ≤ ellMFn dCap := by
          have hmc := mul_le_mul_of_nonneg_right hc_le_ep hdCap_pos.le
          linarith only [hcap_tan, hmc]
        have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            (ellMFn tauV - ellMDeriv tauV * tauV) + 2 * Real.pi * cVal ≤ (fRem : ℝ) * A0 := by
          have hpi_eq : cVal * (2 * Real.pi - dCap) + cVal * dCap = 2 * Real.pi * cVal := by ring
          linarith only [hgeom_cap, hrem_lb, hell_ge, hcap_lb, hpi_eq]
        have hhpC' : hpIv.Contains ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) := by
          rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
            (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
          exact hhpC
        have hscN := scaleNat_contains_e1 n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
        have hlowC := FixedIv.add_contains
          (FixedIv.add_contains hscN (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC htauC)))
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo))
        have hgapC := FixedIv.sub_contains hlowC (scaleNat_contains_e1 fRem a0Iv_contains)
        have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
          FixedIv.ofFrac_contains hparams.2.2.ne'
        have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
          div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
        have hstrict := fixedIv_lt_of_hi_lt_lo_e1 hgC hgapC hrowOk.1
        linarith only [htot_le, hg_pos, hstrict]
      · push Not at hd_ge
        have hlowOk := hrowOk.2
        clear hown hell hbad hrowOk
        by_cases h1213 : n = 12 ∨ n = 13
        · have hb : (n == 12 || n == 13) = true := by rcases h1213 with rfl | rfl <;> decide
          rw [hb] at hlowOk
          simp only [↓reduceIte, decide_eq_true_eq] at hlowOk
          have hsubC : (FixedIv.sub (FixedIv.sub FixedIv.twoPi
              (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).Contains
              (2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125) := by
            have h2n : (FixedIv.scaleInt (2 * n : Int) alpha30Iv).Contains
                ((2 * n : ℝ) * Real.arcsin upperRadius) := by
              have h := FixedIv.scaleInt_contains (2 * n : Int) alpha30Iv_contains
              simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
            exact FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains h2n)
              (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))
          have hgt0 : 0 < 2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125 :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hlowOk) S_pos_real) hsubC.1
          have hrem_le : 2 * Real.pi - dCap ≤ (n : ℝ) * (2 * Real.arcsin upperRadius) := by
            rw [← hrem_sum]
            calc _ ≤ ∑ _ ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                  have hb3 := (lemma_B3_scaled D hT.1 j).2
                  have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
                  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
                  rw [alphaMax_Q0_eq] at h1 h2; linarith
              _ = (n : ℝ) * (2 * Real.arcsin upperRadius) := by
                rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          linarith
        · have hb : (n == 12 || n == 13) = false := by
            have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
            have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
          rw [hb] at hlowOk
          simp only [Bool.false_eq_true, ↓reduceIte] at hlowOk
          set dLowIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi cutIv) (n : Int)
          cases hownL : ownerFnIv q30Iv dLowIv with
          | none => rw [hownL] at hlowOk; cases hlowOk
          | some q4L =>
            rcases q4L with ⟨_, _, hLowIv, hpLowIv⟩
            rw [hownL] at hlowOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlowOk
            have hn14 : 14 ≤ n := by
              have := hparams.1
              have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
              have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
              omega
            set dLow : ℝ := (2 * Real.pi - 71 / 125) / (n : ℝ)
            have hcutC : cutIv.Contains (71 / 125 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)
            have hdLowC : dLowIv.Contains dLow := by
              have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
                (FixedIv.sub_contains FixedIv.twoPi_contains hcutC)
              simpa only [Int.cast_natCast] using h
            have hdLow_pos : 0 < dLow := by
              dsimp only [dLow]
              exact div_pos (by linarith only [Real.pi_gt_three]) (by exact_mod_cast (show 0 < n by omega))
            have hdLow_lt : dLow < 2 * Real.arcsin upperRadius := by
              have h2a := alpha30Iv_contains.1
              have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
              have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
              push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
              have hn14R : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
              have hpi : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
              dsimp only [dLow]; rw [div_lt_iff₀ (by linarith only [hn14R])]
              nlinarith only [h2a, hdiv, hn14R, hpi]
            obtain ⟨_, _, hhLC, hhpLC, _⟩ := ownerFnIv_sound hownL hdLowC
            clear hownL
            have hhpLC' : hpLowIv.Contains ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) := by
              rw [show (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) =
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (radialLogDeriv upperRadius (dLow / 2) * Real.sin dLow + Real.cos dLow) by ring]
              exact hhpLC
            have hhp_gt_halfM2 : (1 / 2) * M0 ^ 2 <
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) := by
              have hm2H : (FixedIv.divPosInt m2 2).Contains ((1 / 2) * M0 ^ 2) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.sq_contains m30Iv_contains)
                convert h using 1; norm_num; ring
              have hsubC := FixedIv.sub_contains hhpLC' hm2H
              have hpos : (0 : ℝ) < ((FixedIv.sub hpLowIv (FixedIv.divPosInt m2 2)).lo : ℝ) / (S : ℝ) :=
                div_pos (Int.cast_pos.mpr hlowOk.1) S_pos_real
              linarith only [hsubC.1, hpos]
            have hrem_tan : (n : ℝ) * threeEdgeH upperRadius dLow +
                ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) * (71 / 125 - dCap) ≤
                (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
              set sL := (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))
              have h1 : (∑ j ∈ remE, (threeEdgeH upperRadius dLow - sL * dLow + sL * scaledPolarGap D j)) ≤
                  (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
                rw [Finset.sum_div]
                exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap_e1 hdLow_pos hdLow_lt le_rfl D hT.1 j
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                hremE_card, ← Finset.mul_sum, hrem_sum] at h1
              have hnd : (n : ℝ) * dLow = 2 * Real.pi - 71 / 125 := by
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
                dsimp only [dLow]; field_simp [hn0]
              have hlin : (n : ℝ) * threeEdgeH upperRadius dLow - (n : ℝ) * (sL * dLow) +
                  sL * (2 * Real.pi - dCap) =
                  (n : ℝ) * threeEdgeH upperRadius dLow + sL * (71 / 125 - dCap) := by
                linear_combination -sL * hnd
              linarith only [h1, hlin]
            have hcap_low : (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 - (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
              have hrt_le2 : Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
                  (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤ 2 := by
                apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
                nlinarith only [sq_nonneg ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) - 2)]
              have hsin_diff : Real.sin (71 / 125) - Real.sin dCap ≤ 71 / 125 - dCap := by
                have h := Real.abs_sin_sub_sin_le (71 / 125) dCap
                have h1 := (abs_le.mp h).2
                rw [abs_of_nonneg (by linarith only [hd_ge])] at h1; exact h1
              have hM2_le : M0 ^ 2 ≤ r1 * r2 := by
                rw [_root_.sq]
                exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith only [Q0_gt_four])
                  (by unfold M0 at *; linarith only [Q0_gt_four, hr1.1])
              have hsin_nn : 0 ≤ Real.sin dCap := Real.sin_nonneg_of_nonneg_of_le_pi hdCap_pos.le
                (by linarith only [hd_ge, Real.pi_gt_three])
              have h1 : (1 / 2) * M0 ^ 2 * Real.sin dCap ≤ (1 / 2) * r1 * r2 * Real.sin dCap := by
                have := mul_le_mul_of_nonneg_right
                  (by linarith only [hM2_le] : (1 / 2) * M0 ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
                linarith only [this]
              have h2 : (1 / 2) * M0 ^ 2 * (Real.sin (71 / 125) - Real.sin dCap) ≤
                  (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_left hsin_diff (by positivity)
              linarith only [hcap_ge_raw, hrt_le2, h1, h2]
            have hgn_le : (n : ℝ) * threeEdgeH upperRadius dLow +
                (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 ≤ (fRem : ℝ) * A0 := by
              have hpos_diff : 0 < 71 / 125 - dCap := by linarith only [hd_ge]
              have hslope_gain : (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                  ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                    (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) *
                    (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_right hhp_gt_halfM2.le hpos_diff.le
              linarith only [hgeom_cap, hrem_tan, hcap_low, hslope_gain]
            have hsinCutC : sinCut.Contains (Real.sin (71 / 125)) := FixedIv.sin_contains hcutC
            have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
            have hmSinC : (FixedIv.divPosInt (FixedIv.mul m2 sinCut) 2).Contains
                ((1 / 2) * M0 ^ 2 * Real.sin (71 / 125)) := by
              have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) hsinCutC)
              convert h using 1; norm_num; ring
            have hgnC := FixedIv.sub_contains
              (FixedIv.add_contains (scaleNat_contains_e1 n hhLC) hmSinC) h2C
            have hgLowC := FixedIv.sub_contains hgnC (scaleNat_contains_e1 fRem a0Iv_contains)
            have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
              FixedIv.ofFrac_contains hparams.2.2.ne'
            have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
              div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
            have hstrict := fixedIv_lt_of_hi_lt_lo_e1 hgC hgLowC hlowOk.2
            linarith only [hgn_le, hg_pos, hstrict]

private theorem excisedComplex_startIdx_inj_e1 {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Function.Injective fun b : Fin B0 => (E.blocks b).startIdx := by
  intro b1 b2 heq
  dsimp only at heq
  by_contra hne
  have h1 : (E.blocks b1).startIdx ∈ (E.blocks b1).excisedBndEdges := by
    cases E.blocks b1 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  have h2 : (E.blocks b2).startIdx ∈ (E.blocks b2).excisedBndEdges := by
    cases E.blocks b2 <;> simp [K4ExcisionBlock.startIdx, K4ExcisionBlock.excisedBndEdges]
  rw [← heq] at h2
  exact Finset.disjoint_left.mp (E.bnd_disjoint (Finset.mem_univ b1) (Finset.mem_univ b2) hne) h1 h2

theorem all_nonLeaf_of_a0_e1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (ha0 : cert.a = 0) :
    ∀ b : Fin cert.B0, isLeafBlock (E.blocks b) = false := fun b => by
  cases h : isLeafBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
    rw [hWF.leaf_count, ha0] at hp; omega

private theorem all_nonQuad_of_e2_zero {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (he2 : cert.e2 = 0) :
    ∀ b : Fin cert.B0, isQuadBlock (E.blocks b) = false := fun b => by
  cases h : isQuadBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
    rw [hWF.quad2_count, he2] at hp; omega

private theorem all_nonSingleEar_of_e1_zero {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hWF : K4ExcisedWellFormed D cert E) (he1 : cert.e1 = 0) :
    ∀ b : Fin cert.B0, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) = false := fun b => by
  cases h : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks b) with
  | false => rfl
  | true =>
    have hp : 0 < (Finset.univ.filter fun i : Fin cert.B0 =>
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock (E.blocks i) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
    rw [hWF.ear1_count, he1] at hp; omega

private theorem cross_sub_orient_eq {s p q : ℝ × ℝ} :
    cross p q - orient s p q = cross s q - cross s p := by
  unfold orient DiskCovering.Geometry.Basic.vsub
  simp only [cross]; ring

/-- Exact `L`-face telescoping identity for ANY contiguous sub-arc `blkAt 0 .. blkAt (g - 1)`
of `ordinary` (`stepLen = 1`, `1` face) and `singleEar` (`stepLen = 2`, `2` faces) blocks
sharing apex `s` in a `cert.a = 0, cert.e2 = 0` excised complex `E`. -/
theorem excised_arc_sector_face_telescope
    (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hWF : K4ExcisedWellFormed D cert E) (ha0 : cert.a = 0) (he2 : cert.e2 = 0)
    {s : Fin D.m} (hsSh : s ∈ ShellSites D)
    (bStart : Fin cert.B0) {g : ℕ}
    (hApex : ∀ t : Nat, t < g →
      blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf ((finRotate cert.B0)^[t] bStart)
        (all_nonLeaf_of_a0_e1 hWF ha0 _) = s)
    (hL_lt : ((List.range g).map fun u => (E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum < D.B) :
    let a := (E.blocks bStart).startIdx
    let L := ((List.range g).map fun u => (E.blocks ((finRotate cert.B0)^[u] bStart)).stepLen).sum
    ∃ fanF : Finset D.Face,
      fanF.card = L ∧
      (∑ j : Fin L, scaledSectorArea D (ownerStep D j.val a)) -
        (∑ f ∈ fanF, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 := by
  intro a L
  have hAllNL := all_nonLeaf_of_a0_e1 hWF ha0
  have hAllNQ := all_nonQuad_of_e2_zero hWF he2
  let blkAt (t : Nat) : Fin cert.B0 := (finRotate cert.B0)^[t] bStart
  let arcLen (t : Nat) : Nat := ((List.range t).map fun u => (E.blocks (blkAt u)).stepLen).sum
  have harc_succ (t : Nat) : arcLen (t + 1) = arcLen t + (E.blocks (blkAt t)).stepLen := by
    simp [arcLen, List.range_succ]
  have harc_mono {t1 t2 : Nat} (hle : t1 ≤ t2) : arcLen t1 ≤ arcLen t2 := by
    have hd : ∀ d : Nat, arcLen t1 ≤ arcLen (t1 + d) := fun d => by
      induction d with
      | zero => simp
      | succ d ih => rw [show t1 + (d + 1) = (t1 + d) + 1 by omega, harc_succ]; omega
    simpa [show t1 + (t2 - t1) = t2 by omega] using hd (t2 - t1)
  have hEndPos (t : Nat) : ownerStep D (arcLen t) a = (E.blocks (blkAt t)).startIdx := by
    induction t with
    | zero => simp [arcLen, blkAt, ownerStep, a]
    | succ t ih =>
      rw [harc_succ]
      change D.boundary.next^[arcLen t + (E.blocks (blkAt t)).stepLen] a = _
      change D.boundary.next^[arcLen t] a = _ at ih
      rw [Nat.add_comm (arcLen t), Function.iterate_add_apply, ih]
      change ownerStep D (E.blocks (blkAt t)).stepLen (E.blocks (blkAt t)).startIdx = _
      rw [E.chained (blkAt t)]; congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
  have hblk_cases (b : Fin cert.B0) :
      (E.blocks b = .ordinary (E.blocks b).startIdx) ∨
      (∃ kEar hEar, E.blocks b = .singleEar kEar hEar) := by
    have hNL := hAllNL b; have hNQ := hAllNQ b
    cases hb : E.blocks b with
    | ordinary k => exact Or.inl (by simp [K4ExcisionBlock.startIdx])
    | singleEar kEar hEar => exact Or.inr ⟨kEar, hEar, rfl⟩
    | forwardQuad _ _ => simp [isQuadBlock, hb] at hNQ
    | backwardQuad _ _ => simp [isQuadBlock, hb] at hNQ
    | leaf4 _ _ => simp [isLeafBlock, hb] at hNL
    | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => simp [isLeafBlock, hb] at hNL
  let blkFaces (b : Fin cert.B0) : Finset D.Face :=
    insert (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b))
      (E.blocks b).excisedFaces
  have hnotB : s ∉ BoundarySites D :=
    Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hsSh
  have hbf_card (b : Fin cert.B0) : (blkFaces b).card = (E.blocks b).stepLen := by
    have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
    have hnotMem : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉
        (E.blocks b).excisedFaces := fun hm =>
      (Finset.mem_sdiff.mp hsp.1).2
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hm⟩)
    rw [show blkFaces b = insert _ _ from rfl, Finset.card_insert_of_notMem hnotMem]
    rcases hblk_cases b with hord | ⟨kEar, hEar, hsng⟩
    · rw [hord]; simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen]
    · rw [hsng]; simp [K4ExcisionBlock.excisedFaces, K4ExcisionBlock.stepLen]
  have hblk_inj : Set.InjOn (fun t : Fin g => blkAt t.val)
      ((Finset.univ : Finset (Fin g)) : Set (Fin g)) := by
    intro i _ j _ hij
    dsimp only at hij
    have hstep : ownerStep D (arcLen i.val) a = ownerStep D (arcLen j.val) a := by
      rw [hEndPos i.val, hEndPos j.val, hij]
    rw [ownerStep_eq_boundaryShift_e1, ownerStep_eq_boundaryShift_e1] at hstep
    have heq := (boundaryShift_eq_iff D a
      (lt_of_le_of_lt (harc_mono (Nat.le_of_lt i.isLt)) hL_lt)
      (lt_of_le_of_lt (harc_mono (Nat.le_of_lt j.isLt)) hL_lt)).mp hstep
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpos : ∀ b : Fin cert.B0, 1 ≤ (E.blocks b).stepLen := fun b => by
      cases E.blocks b <;> simp [K4ExcisionBlock.stepLen]
    rcases hlt_or with h | h
    · have h1 := harc_mono (show i.val + 1 ≤ j.val by omega)
      have h2 := harc_succ i.val; have h3 := hpos (blkAt i.val); omega
    · have h1 := harc_mono (show j.val + 1 ≤ i.val by omega)
      have h2 := harc_succ j.val; have h3 := hpos (blkAt j.val); omega
  have hback_inj : ∀ i j : Fin g,
      blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) (hAllNL _) =
      blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) (hAllNL _) → i = j := by
    intro i j heq
    have hspI := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) (hAllNL _)
    have hspJ := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) (hAllNL _)
    have hde : (D.boundary.owner (E.blocks (blkAt i.val)).startIdx,
        D.boundary.owner (E.blocks (finRotate cert.B0 (blkAt i.val))).startIdx) ∈
        directedEdges (positiveTriangle
          (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) (hAllNL _))) := by
      rw [← heq, hspI.2.2.2]; exact Finset.mem_insert_self _ _
    rw [hspJ.2.2.2, hApex j.val j.isLt] at hde
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hde
    rcases hde with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hblk_inj (Finset.mem_univ i) (Finset.mem_univ j)
        (excisedComplex_startIdx_inj_e1 E (D.owner_injective h1))
    · exact (hnotB (h2 ▸ D.boundary.owner_boundary _)).elim
    · exact (hnotB (h1 ▸ D.boundary.owner_boundary _)).elim
  have hdisj_bf : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
      (fun t => blkFaces (blkAt t.val)) := by
    intro i _ j _ hij
    change Disjoint (blkFaces (blkAt i.val)) (blkFaces (blkAt j.val))
    rw [Finset.disjoint_left]
    intro f hfi hfj
    dsimp only [blkFaces] at hfi hfj
    rcases Finset.mem_insert.mp hfi with rfl | hfi'
    · rcases Finset.mem_insert.mp hfj with heq | hfj'
      · exact hij (hback_inj i j heq)
      · exact (Finset.mem_sdiff.mp
          (blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt i.val) (hAllNL _)).1).2
          (Finset.mem_biUnion.mpr ⟨blkAt j.val, Finset.mem_univ _, hfj'⟩)
    · rcases Finset.mem_insert.mp hfj with heq | hfj'
      · exact (Finset.mem_sdiff.mp
          (blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt j.val) (hAllNL _)).1).2
          (heq ▸ Finset.mem_biUnion.mpr ⟨blkAt i.val, Finset.mem_univ _, hfi'⟩)
      · exact Finset.disjoint_left.mp
          (E.faces_disjoint (Finset.mem_univ (blkAt i.val)) (Finset.mem_univ (blkAt j.val))
            (fun h => hij (hblk_inj (Finset.mem_univ i) (Finset.mem_univ j) h)))
          hfi' hfj'
  let fanF : Finset D.Face := (Finset.univ : Finset (Fin g)).biUnion fun t => blkFaces (blkAt t.val)
  have hfanF_card : fanF.card = L := by
    rw [Finset.card_biUnion hdisj_bf]
    simp_rw [hbf_card]
    have hsum_range : ∀ (m : Nat),
        (∑ t : Fin m, (E.blocks (blkAt t.val)).stepLen) =
        ((List.range m).map fun u => (E.blocks (blkAt u)).stepLen).sum := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
        simp only [Fin.val_castSucc, Fin.val_last, List.map_singleton, List.sum_singleton, ih]
    exact hsum_range g
  -- Per-block telescoping identity:
  have hblk_tel (t : Fin g) :
      (∑ j : Fin (E.blocks (blkAt t.val)).stepLen,
        scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a)) -
      (∑ f ∈ blkFaces (blkAt t.val), scaledFaceArea D f) =
      (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a))) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))) / 2 := by
    set b := blkAt t.val
    have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
    have hback_area : scaledFaceArea D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)) =
        (cross (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))
               (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a))) +
         cross (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a)))
               (scaledCenter D s) +
         cross (scaledCenter D s)
               (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))) / 2 := by
      have hs0 : (E.blocks b).startIdx = ownerStep D (arcLen t.val) a := (hEndPos t.val).symm
      have hs1 : (E.blocks (finRotate cert.B0 b)).startIdx = ownerStep D (arcLen (t.val + 1)) a := by
        have hrot : finRotate cert.B0 b = blkAt (t.val + 1) := by
          dsimp only [b, blkAt]; exact (Function.iterate_succ_apply' _ _ _).symm
        rw [hrot]; exact (hEndPos (t.val + 1)).symm
      have hde := hsp.2.2.2; rw [hs0, hs1, hApex t.val t.isLt] at hde
      unfold scaledFaceArea; rw [hde]
      have hne1 : D.boundary.owner (ownerStep D (arcLen t.val) a) ≠ s :=
        fun h => hnotB (h ▸ D.boundary.owner_boundary _)
      have hne2 : D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a) ≠ s :=
        fun h => hnotB (h ▸ D.boundary.owner_boundary _)
      rw [Finset.sum_insert (by simp [Prod.mk.injEq, hne1, hne2]),
        Finset.sum_pair (by simp [Prod.mk.injEq, hne2, hne1.symm])]
      dsimp only; ring
    have hnotMem : blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉
        (E.blocks b).excisedFaces := fun hm =>
      (Finset.mem_sdiff.mp hsp.1).2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hm⟩)
    rcases hblk_cases b with hord | ⟨kEar, hEar, hsng⟩
    · have hst1 : (E.blocks b).stepLen = 1 := by rw [hord]; rfl
      have hsum_sec : (∑ j : Fin (E.blocks b).stepLen,
          scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a)) =
          scaledSectorArea D (ownerStep D (arcLen t.val) a) := by
        rw [hst1, Fin.sum_univ_one]; simp
      have hsum_face : (∑ f ∈ blkFaces b, scaledFaceArea D f) =
          scaledFaceArea D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)) := by
        dsimp only [blkFaces]; rw [Finset.sum_insert hnotMem, hord]
        simp [K4ExcisionBlock.excisedFaces]
      have hnext : D.boundary.next (ownerStep D (arcLen t.val) a) =
          ownerStep D (arcLen (t.val + 1)) a := by
        rw [harc_succ, hst1]
        exact (Function.iterate_succ_apply' D.boundary.next (arcLen t.val) a).symm
      rw [hsum_sec, hsum_face, scaledSectorArea_eq_half_cross, hnext, hback_area]
      dsimp only [cross]; ring
    · have hst2 : (E.blocks b).stepLen = 2 := by rw [hsng]; rfl
      have hsum_sec : (∑ j : Fin (E.blocks b).stepLen,
          scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a)) =
          scaledSectorArea D (ownerStep D (arcLen t.val) a) +
          scaledSectorArea D (ownerStep D (arcLen t.val + 1) a) := by
        rw [hst2, Fin.sum_univ_two]; simp
      have hsum_face : (∑ f ∈ blkFaces b, scaledFaceArea D f) =
          scaledFaceArea D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)) +
          scaledFaceArea D (boundaryEdgeFace D kEar) := by
        dsimp only [blkFaces]; rw [Finset.sum_insert hnotMem, hsng]
        simp [K4ExcisionBlock.excisedFaces]
      have h0eq : ownerStep D (arcLen t.val) a = ownerPrev D kEar := by
        rw [hEndPos t.val, hsng, K4ExcisionBlock.startIdx]
      have h1eq : ownerStep D (arcLen t.val + 1) a = kEar := by
        have h : ownerStep D (arcLen t.val + 1) a = D.boundary.next (ownerStep D (arcLen t.val) a) :=
          Function.iterate_succ_apply' D.boundary.next (arcLen t.val) a
        rw [h, h0eq]; exact DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D kEar
      have h2eq : ownerStep D (arcLen (t.val + 1)) a = D.boundary.next kEar := by
        rw [harc_succ, hst2, show arcLen t.val + 2 = (arcLen t.val + 1) + 1 by omega]
        have h : ownerStep D ((arcLen t.val + 1) + 1) a =
            D.boundary.next (ownerStep D (arcLen t.val + 1) a) :=
          Function.iterate_succ_apply' D.boundary.next (arcLen t.val + 1) a
        rw [h, h1eq]
      have hEar_area : scaledFaceArea D (boundaryEdgeFace D kEar) =
          (cross (scaledCenter D (D.boundary.owner (ownerPrev D kEar)))
                 (scaledCenter D (D.boundary.owner kEar)) +
           cross (scaledCenter D (D.boundary.owner kEar))
                 (scaledCenter D (D.boundary.owner (D.boundary.next kEar))) +
           cross (scaledCenter D (D.boundary.owner (D.boundary.next kEar)))
                 (scaledCenter D (D.boundary.owner (ownerPrev D kEar)))) / 2 := by
        set fE := boundaryEdgeFace D kEar
        have hfPrev : fE = boundaryEdgeFace D (ownerPrev D kEar) := by
          rw [← boundaryPrev_eq_ownerPrev D kEar]; exact hEar.symm
        have hdir : (D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar) ∈
            directedEdges (positiveTriangle fE) := by
          have hr : D.boundary.owner kEar ∈ fE.val := by
            have := boundaryEdgeFace_mem_right D (ownerPrev D kEar)
            rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev] at this
            exact hfPrev ▸ this
          have hl : D.boundary.owner (ownerPrev D kEar) ∈ fE.val :=
            hfPrev ▸ boundaryEdgeFace_mem_left D (ownerPrev D kEar)
          have h := boundary_face_directed D.boundary D.normalizedCover D.rho_half
            (ownerPrev D kEar) fE hl
            (by rwa [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev])
          rwa [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev] at h
        have hfv : fE.val = {D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar,
            D.boundary.owner (D.boundary.next kEar)} := by
          have h := rawOOOEars_face_val D hEar
          rwa [boundaryPrev_eq_ownerPrev D kEar] at h
        have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
        have hne_pk : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner kEar := fun h => by
          have hk := D.owner_injective h
          have h1 : boundaryShift D (ownerPrev D kEar) 0 = boundaryShift D (ownerPrev D kEar) 1 := by
            rw [boundaryShift_zero, boundaryShift_one,
              DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev, hk]
          exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
            (by show 1 < D.boundary.count; omega)).mp h1) (by decide)
        have hne_pn : D.boundary.owner (ownerPrev D kEar) ≠ D.boundary.owner (D.boundary.next kEar) := fun h => by
          have hk := D.owner_injective h
          have h1 : boundaryShift D (ownerPrev D kEar) 0 = boundaryShift D (ownerPrev D kEar) 2 := by
            rw [boundaryShift_zero, show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add,
              boundaryShift_one, boundaryShift_one,
              DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev, hk]
          exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
            (by show 2 < D.boundary.count; omega)).mp h1) (by decide)
        have hne_kn : D.boundary.owner kEar ≠ D.boundary.owner (D.boundary.next kEar) := fun h => by
          have hk := D.owner_injective h
          have h1 : boundaryShift D kEar 0 = boundaryShift D kEar 1 := by
            rw [boundaryShift_zero, boundaryShift_one]; exact hk
          exact absurd ((boundaryShift_eq_iff D _ (by show 0 < D.boundary.count; omega)
            (by show 1 < D.boundary.count; omega)).mp h1) (by decide)
        have htri := positiveTriangle_valid D.normalizedCover fE
        have htv : (positiveTriangle fE).vertices =
            {D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar,
             D.boundary.owner (D.boundary.next kEar)} :=
          (positiveTriangle_vertices fE).trans hfv
        have hfollow := following_edges htri hdir
          (by rw [htv]; simp) hne_pn.symm hne_kn.symm
        have hde : directedEdges (positiveTriangle fE) =
            {(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
             (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
             (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} := by
          have hsub : ({(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
              (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
              (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} :
              Finset (Fin D.m × Fin D.m)) ⊆ directedEdges (positiveTriangle fE) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact hdir
            · exact hfollow.1
            · exact hfollow.2
          have hcard3 : ({(D.boundary.owner (ownerPrev D kEar), D.boundary.owner kEar),
              (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)),
              (D.boundary.owner (D.boundary.next kEar), D.boundary.owner (ownerPrev D kEar))} :
              Finset (Fin D.m × Fin D.m)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, hne_pk, hne_pn, hne_kn]),
              Finset.card_insert_of_notMem (by simp [Prod.mk.injEq, hne_kn]),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by
            have hle : (directedEdges (positiveTriangle fE)).card ≤ 3 := by
              unfold directedEdges
              exact (Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
            omega)).symm
        unfold scaledFaceArea; rw [hde]
        rw [Finset.sum_insert (by simp [Prod.mk.injEq, hne_pk, hne_pn, hne_kn]),
          Finset.sum_pair (by simp [Prod.mk.injEq, hne_kn])]
        dsimp only; ring
      rw [hsum_sec, hsum_face, scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
        hback_area, hEar_area, h0eq, h1eq, h2eq,
        DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev]
      dsimp only [cross]; ring
  -- Split `∑ j: Fin L` into the `g` contiguous blocks and telescope.
  have hsec_split (m : Nat) :
      (∑ j : Fin (arcLen m), scaledSectorArea D (ownerStep D j.val a)) =
      ∑ t : Fin m, ∑ j : Fin (E.blocks (blkAt t.val)).stepLen,
        scaledSectorArea D (ownerStep D (arcLen t.val + j.val) a) := by
    induction m with
    | zero =>
      change (∑ j : Fin 0, _) = ∑ t : Fin 0, _; simp
    | succ m ih =>
      have hcast : ∀ (p q : Nat) (h : p = q),
          (∑ j : Fin p, scaledSectorArea D (ownerStep D j.val a)) =
          ∑ j : Fin q, scaledSectorArea D (ownerStep D j.val a) := by
        intro p q h; subst h; rfl
      rw [hcast (arcLen (m + 1)) (arcLen m + (E.blocks (blkAt m)).stepLen) (harc_succ m),
        Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      rw [ih, Fin.sum_univ_castSucc]; rfl
  have hface_split : (∑ f ∈ fanF, scaledFaceArea D f) =
      ∑ t : Fin g, ∑ f ∈ blkFaces (blkAt t.val), scaledFaceArea D f :=
    Finset.sum_biUnion hdisj_bf
  have hteles : ∀ (m : Nat),
      (∑ t : Fin m,
        (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t.val + 1)) a))) -
         cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen t.val) a)))) / 2) =
      (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (arcLen m) a))) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner a))) / 2 := by
    intro m; induction m with
    | zero => simp [arcLen, ownerStep]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  refine ⟨fanF, hfanF_card, ?_⟩
  rw [hsec_split g, hface_split, ← Finset.sum_sub_distrib]
  simp_rw [hblk_tel]
  rw [hteles g]
  have hsub := cross_sub_orient_eq
    (s := scaledCenter D s)
    (p := scaledCenter D (D.boundary.owner a))
    (q := scaledCenter D (D.boundary.owner (ownerStep D L a)))
  change (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D L a))) -
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner a))) / 2 =
    cross (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
    orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2
  rw [← sub_div, hsub]

/-! ## Section 3: Unified Fan-Degree Bounds (`B = 19`, `e2 = 1`, and `s1gMax = 3`) -/

/-- **Unified `a = 0` Fan-Length Bound on `D.B ∈ {17, 18, 19}`**:
for ANY `m = 30, a = 0` cover with `17 ≤ D.B` and `(cert.e2 = 0 ∨ D.B ≤ 18)`,
EVERY surviving shell vertex `P.vertex idx` satisfies
`fan.fanBnds.length ≤ max 3 (fanDegree D (P.vertex idx))`.
- All-ordinary fan: `fan.fanBnds.length ≤ fanDegree D s`.
- Fan with ≥ 1 non-ordinary block and length ≥ 4:
  - `cert.e2 = 1` (`D.B ≤ 18`): `L ≥ 6 ⇒ D.B - L ≤ 12` (`angle_dlen4_two_edge_cap_excluded`).
  - `cert.e2 = 0`: `L ≥ 5`, so either `D.B - L ≤ 12` (`angle_dlen4`), or
    `(B = 18, L = 5)` / `(B = 19, L = 6)` (`short_sep` row `(13, 35)`), or
    `(B = 19, L = 5)` (`short_sep` row `(14, 34)`). -/
theorem a0_fanBnds_len_le_max_three_fanDegree
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hConn : DeepGraphConnected D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (hE2OrB18 : cert.e2 = 0 ∨ (cert.e1 = 0 ∧ D.B ≤ 18)) (hB17 : 17 ≤ D.B)
    (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    fan.fanBnds.length ≤ max 3 (fanDegree D (P.vertex idx)) := by
  intro P fan
  set s := P.vertex idx
  have hAllNL := all_nonLeaf_of_a0_e1 hWF ha0
  have hB_in := hT.2.2.2.2 hm30
  have hB_cases : D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega
  have hStepLe3 (b : Fin cert.B0) : (E.blocks b).stepLen ≤ 3 := by
    cases E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  have hStepGe1 (b : Fin cert.B0) : 1 ≤ (E.blocks b).stepLen := by
    cases E.blocks b <;> simp [K4ExcisionBlock.stepLen]
  by_cases hallOrd : ∀ b ∈ fan.fanBnds, E.blocks b = .ordinary (E.blocks b).startIdx
  · have hSub : fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx) ⊆ shellBoundaryEdges D s := by
      intro k hk; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      have hb' := List.mem_toFinset.mp hb
      have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b)
      have hnext : (E.blocks (finRotate cert.B0 b)).startIdx = D.boundary.next (E.blocks b).startIdx := by
        have hc := E.chained b; rw [hallOrd b hb'] at hc; exact hc.symm
      have hEqF := boundaryEdgeFace_unique D (E.blocks b).startIdx
        (by rw [hsp.2.2.1]; simp) (by rw [hsp.2.2.1, hnext]; simp)
      have hval := hsp.2.2.1
      rw [hEqF, boundaryEdgeFace_val D (E.blocks b).startIdx, hnext] at hval
      have hnotB : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∉
          BoundarySites D :=
        Finset.disjoint_left.mp (disjoint_boundary_shell D).symm (Finset.mem_sdiff.mp hsp.2.1).1
      have hm : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) ∈
          ({D.boundary.owner (E.blocks b).startIdx,
            D.boundary.owner (D.boundary.next (E.blocks b).startIdx),
            boundaryEdgeApex D (E.blocks b).startIdx} : Finset (Fin D.m)) := by rw [hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hapEq : blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf b (hAllNL b) =
          boundaryEdgeApex D (E.blocks b).startIdx := by
        rcases hm with h | h | h
        · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact (hnotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact h
      rcases (fan.mem_bnds_iff b).mp hb' with ⟨_, hap⟩ | hpar
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hapEq.symm.trans hap⟩
      · exfalso; have hNL := hAllNL b
        cases hblk : E.blocks b <;>
          simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
    have hLe : fan.fanBnds.length ≤ fanDegree D s := by
      calc fan.fanBnds.length = fan.fanBnds.toFinset.card :=
            (List.toFinset_card_of_nodup fan.bnds_nodup).symm
        _ = (fan.fanBnds.toFinset.image (fun b => (E.blocks b).startIdx)).card :=
            (Finset.card_image_of_injective _ (excisedComplex_startIdx_inj_e1 E)).symm
        _ ≤ (shellBoundaryEdges D s).card := Finset.card_le_card hSub
        _ = fanDegree D s := rfl
    exact hLe.trans (le_max_right _ _)
  by_contra hgt; push Not at hgt
  have hlen4 : 4 ≤ fan.fanBnds.length := by omega
  push Not at hallOrd
  obtain ⟨bEar, hbEarMem, hbEarNO⟩ := hallOrd
  have hbEarGe2 : 2 ≤ (E.blocks bEar).stepLen := by
    have hNL := hAllNL bEar
    cases hb : E.blocks bEar <;>
      simp [isLeafBlock, K4ExcisionBlock.startIdx, K4ExcisionBlock.stepLen, hb] at hNL hbEarNO ⊢
  rw [fan.bnds_eq_arc] at hbEarMem
  obtain ⟨rEar0, _, hrEarEq⟩ := List.mem_map.mp hbEarMem
  let mLen := fan.fanBnds.length
  let g := 4
  let r0 := min rEar0.val (mLen - g)
  let bStart := (finRotate cert.B0)^[r0]
    (DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.supBlkIdx E hWF.leaf4Cm4_wf P ((finRotate P.size).symm idx))
  let blkAt (t : Nat) : Fin cert.B0 := (finRotate cert.B0)^[t] bStart
  let arcLen (t : Nat) : Nat := ((List.range t).map fun u => (E.blocks (blkAt u)).stepLen).sum
  have hblk_in (t : Nat) (ht : t < g) : blkAt t ∈ fan.fanBnds := by
    rw [fan.bnds_eq_arc]
    refine List.mem_map.mpr ⟨⟨r0 + t, by omega⟩, List.mem_finRange _, ?_⟩
    dsimp only [blkAt, bStart]; rw [← Function.iterate_add_apply, Nat.add_comm]
  have hidxEar : rEar0.val - r0 < g := by omega
  have hblkEar : blkAt (rEar0.val - r0) = bEar := by
    dsimp only [blkAt, bStart]
    rw [← Function.iterate_add_apply, show (rEar0.val - r0) + r0 = rEar0.val by omega]
    exact hrEarEq
  have hL_ge_add (k : Nat) (hk : k ≤ (E.blocks bEar).stepLen) : g - 1 + k ≤ arcLen g := by
    have hrest_all : ∀ l' : List Nat, (∀ u ∈ l', 1 ≤ (E.blocks (blkAt u)).stepLen) →
        l'.length ≤ (l'.map fun u => (E.blocks (blkAt u)).stepLen).sum := by
      intro l'; induction l' with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro h1'; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hy1 : 1 ≤ (E.blocks (blkAt y)).stepLen := h1' y List.mem_cons_self
        have hy2 := ihy (fun z hz => h1' z (List.mem_cons_of_mem y hz)); omega
    have hsum_ge : ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, 1 ≤ (E.blocks (blkAt u)).stepLen) →
        (rEar0.val - r0) ∈ l →
        l.length - 1 + k ≤ (l.map fun u => (E.blocks (blkAt u)).stepLen).sum := by
      intro l; induction l with
      | nil => intro _ _ hm; cases hm
      | cons x xs ih =>
        intro hnd h1 hm; simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases List.mem_cons.mp hm with rfl | hxs
        · have hrest := hrest_all xs (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
          have hk' : k ≤ (E.blocks (blkAt (rEar0.val - r0))).stepLen := by rw [hblkEar]; exact hk
          omega
        · have hih := ih (List.nodup_cons.mp hnd).2 (fun z hz => h1 z (List.mem_cons_of_mem x hz)) hxs
          have hx1 : 1 ≤ (E.blocks (blkAt x)).stepLen := h1 x List.mem_cons_self
          have hxs_pos : 1 ≤ xs.length := List.length_pos_iff_exists_mem.mpr ⟨_, hxs⟩
          omega
    have h0 := hsum_ge (List.range g) List.nodup_range (fun u _ => hStepGe1 _)
      (List.mem_range.mpr hidxEar)
    simp only [List.length_range] at h0; exact h0
  have hL_ge5 : 5 ≤ arcLen g := hL_ge_add 2 hbEarGe2
  have hL_le12 : arcLen g ≤ 12 := by
    have : ∀ (l : List Nat), (l.map fun u => (E.blocks (blkAt u)).stepLen).sum ≤ 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hStepLe3 (blkAt x); omega
    have h := this (List.range g); simp only [List.length_range] at h; omega
  have hL_lt_B : arcLen g < D.B := by omega
  have hEndPos (t : Nat) : ownerStep D (arcLen t) (E.blocks bStart).startIdx =
      (E.blocks (blkAt t)).startIdx := by
    induction t with
    | zero => simp [arcLen, blkAt, ownerStep]
    | succ t ih =>
      have harc : arcLen (t + 1) = arcLen t + (E.blocks (blkAt t)).stepLen := by
        simp [arcLen, List.range_succ]
      rw [harc]
      change D.boundary.next^[arcLen t + (E.blocks (blkAt t)).stepLen] (E.blocks bStart).startIdx = _
      change D.boundary.next^[arcLen t] (E.blocks bStart).startIdx = _ at ih
      rw [Nat.add_comm (arcLen t), Function.iterate_add_apply, ih]
      change ownerStep D (E.blocks (blkAt t)).stepLen (E.blocks (blkAt t)).startIdx = _
      rw [E.chained (blkAt t)]; congr 2; dsimp only [blkAt]; rw [Function.iterate_succ_apply']
  have hApexAt (t : Nat) (ht : t < g) :
      blockBackingApex E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t) (hAllNL _) = s := by
    rcases (fan.mem_bnds_iff (blkAt t)).mp (hblk_in t ht) with ⟨_, hap⟩ | hpar
    · exact hap
    · exfalso; have hNL := hAllNL (blkAt t)
      cases hblk : E.blocks (blkAt t) <;> simp [blockLeafParent, isLeafBlock, hblk] at hpar hNL
  have hsSh : s ∈ ShellSites D := by
    have hm : s ∈ excisedInteriorSites E ∩
        DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := P.vertex_mem idx
    rw [excisedInteriorSites_inter_shell E] at hm
    exact (Finset.mem_sdiff.mp hm).1
  have hAdjStart (t : Nat) (ht : t ≤ g) :
      VoronoiAdjacent D.center s (D.boundary.owner (E.blocks (blkAt t)).startIdx) := by
    by_cases hlt : t < g
    · have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t) (hAllNL _)
      have hap := hApexAt t hlt
      have hne : s ≠ D.boundary.owner (E.blocks (blkAt t)).startIdx := fun h =>
        Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h ▸ hsSh)
      exact adjacent_of_face D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt t) (hAllNL _))
        hne (by rw [hsp.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hap]; exact Finset.mem_singleton_self _)))
        (by rw [hsp.2.2.1]; exact Finset.mem_insert_self _ _)
    · have htEq : t = g := by omega
      have hsp := blockBackingFace_spec E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt (g - 1)) (hAllNL _)
      have hap := hApexAt (g - 1) (by omega)
      have hrot : finRotate cert.B0 (blkAt (g - 1)) = blkAt t := by
        dsimp only [blkAt]
        have h1 : (finRotate cert.B0)^[(g - 1) + 1] bStart =
            finRotate cert.B0 ((finRotate cert.B0)^[g - 1] bStart) :=
          Function.iterate_succ_apply' _ _ _
        rw [← h1, show (g - 1) + 1 = t by omega]
      have hne : s ≠ D.boundary.owner (E.blocks (blkAt t)).startIdx := fun h =>
        Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h ▸ hsSh)
      exact adjacent_of_face D (blockBackingFace E hWF.no_surviving_ooo hWF.leaf4Cm4_wf (blkAt (g - 1)) (hAllNL _))
        hne (by rw [hsp.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hap]; exact Finset.mem_singleton_self _)))
        (by rw [hsp.2.2.1, hrot]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1gap_lt : ∀ k : Fin D.B, scaledPolarGap D k < 6 / 10 := by
    intro k
    have hri := (lemma_B1_radial_band D hT.1 k).1
    have hrj := (lemma_B1_radial_band D hT.1 (D.boundary.next k)).1
    have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    have hdist := scaled_consecutive_owner_sqDist_lt D hT.1 k
    set p := scaledCenter D (D.boundary.owner k)
    set q := scaledCenter D (D.boundary.owner (D.boundary.next k))
    have hsq_eq : sqDist p q / upperRadius ^ 2 =
        (scaledNormRadius D (D.boundary.owner k) - scaledNormRadius D (D.boundary.owner (D.boundary.next k))) ^ 2 +
        4 * scaledNormRadius D (D.boundary.owner k) * scaledNormRadius D (D.boundary.owner (D.boundary.next k)) *
          Real.sin (angle p q / 2) ^ 2 := by
      rw [sqDist_div_U_sq_eq_chordSq]; unfold chordSq; rfl
    have hlt4 : sqDist p q / upperRadius ^ 2 < 4 := by
      rw [div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
    have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner k) *
        scaledNormRadius D (D.boundary.owner (D.boundary.next k)) := by
      rw [_root_.sq]; exact mul_lt_mul hri hrj.le hM0_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1])
        (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
    have hsin_lt : Real.sin (angle p q / 2) < 1 / M0 := by
      rw [lt_div_iff₀ hM0_pos]
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 4 := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 * M0 ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner k) *
            scaledNormRadius D (D.boundary.owner (D.boundary.next k)))) (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt4
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner k) -
          scaledNormRadius D (D.boundary.owner (D.boundary.next k)))]
      nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have hgap_eq : scaledPolarGap D k = angle p q := by
      have hid := chainPolarSpan_angle_identity D hT.1 k (r := 1) (by have := seven_le_boundary D; omega)
      have hspan1 : chainPolarSpan D 1 k = scaledPolarGap D k := by simp [chainPolarSpan, ownerStep]
      rw [hspan1] at hid
      have hB4 := lemma_B4_ccw_order D hT.1
      have hle_pi : scaledPolarGap D k ≤ Real.pi := by
        by_contra hgt'; push Not at hgt'
        have hcr_pos : 0 < cross p q := hB4.2.1 k
        have hsin_np : Real.sin (scaledPolarGap D k) ≤ 0 := by
          have hnn : 0 ≤ Real.sin (scaledPolarGap D k - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hid.2.1])
          rw [Real.sin_sub_pi] at hnn; linarith
        have hlen_nn : 0 ≤ length p * length q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hcr_eq : cross p q = length p * length q * Real.sin (scaledPolarGap D k) := hid.2.2.2.1
        nlinarith
      have hEqA := hid.2.2.2.2
      change angle p q = min (scaledPolarGap D k) (2 * Real.pi - scaledPolarGap D k) at hEqA
      rw [hEqA, min_eq_left (by linarith)]
    have hM0_gt : (35 : ℝ) / 10 < M0 := by
      unfold M0; rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac]; norm_num
    have hsin_lt2 : Real.sin (angle p q / 2) < 2 / 7 :=
      hsin_lt.trans ((div_lt_div_of_pos_left (by norm_num) (by norm_num) hM0_gt).trans_eq (by norm_num))
    rw [hgap_eq]
    by_contra hge; push Not at hge
    have hs1 : Real.sin (3 / 10 : ℝ) ≤ Real.sin (angle p q / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [(angle_mem_Icc p q).2]) (by linarith)
    have hsin3 : (2 / 7 : ℝ) < Real.sin (3 / 10 : ℝ) := by
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 10 by norm_num)]
    linarith
  have h2a2M_lt : 2 * Real.arcsin (2 / M0) < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
    linarith
  have hspan_add : ∀ (a1 a2 : Nat) (x : Fin D.B),
      chainPolarSpan D (a1 + a2) x =
      chainPolarSpan D a1 x + chainPolarSpan D a2 (ownerStep D a1 x) := by
    intro a1 a2 x; unfold chainPolarSpan; rw [Fin.sum_univ_add]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_; congr 1
    show D.boundary.next^[a1 + t.val] x = D.boundary.next^[t.val] (D.boundary.next^[a1] x)
    rw [Nat.add_comm a1 t.val, Function.iterate_add_apply]
  have hspan_le_steps : ∀ (r : Nat) (a0 : Fin D.B), chainPolarSpan D r a0 ≤ (r : ℝ) * (6 / 10) := by
    intro r; induction r with
    | zero => intro a0; simp [chainPolarSpan]
    | succ r ih =>
      intro a0
      rw [show r + 1 = 1 + r by omega, hspan_add,
        show chainPolarSpan D 1 a0 = scaledPolarGap D a0 by simp [chainPolarSpan, ownerStep]]
      have h1 := h1gap_lt a0; have h2 := ih (ownerStep D 1 a0); push_cast; linarith
  have hpair_ang : ∀ {i j : Fin D.B},
      VoronoiAdjacent D.center s (D.boundary.owner i) →
      VoronoiAdjacent D.center s (D.boundary.owner j) →
      angle (scaledCenter D (D.boundary.owner i)) (scaledCenter D (D.boundary.owner j)) <
        2 * Real.arcsin (2 / M0) := by
    intro i j hi hj
    have hri := (lemma_B1_radial_band D hT.1 i).1
    have hrj := (lemma_B1_radial_band D hT.1 j).1
    have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    have hdist := scaled_two_step_sqDist_lt D hT.1 hi.symm hj
    set p := scaledCenter D (D.boundary.owner i)
    set q := scaledCenter D (D.boundary.owner j)
    have hsq_eq : sqDist p q / upperRadius ^ 2 =
        (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j)) ^ 2 +
        4 * scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j) *
          Real.sin (angle p q / 2) ^ 2 := by
      rw [sqDist_div_U_sq_eq_chordSq]; unfold chordSq; rfl
    have hlt16 : sqDist p q / upperRadius ^ 2 < 16 := by
      rw [div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
    have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner i) *
        scaledNormRadius D (D.boundary.owner j) := by
      rw [_root_.sq]; exact mul_lt_mul hri hrj.le hM0_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1])
        (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
    have hsin_lt : Real.sin (angle p q / 2) < 2 / M0 := by
      rw [lt_div_iff₀ hM0_pos]
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 16 := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 * M0 ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner i) *
            scaledNormRadius D (D.boundary.owner j))) (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt16
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner i) -
          scaledNormRadius D (D.boundary.owner j))]
      nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have h2M : 2 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]
    have has := Real.arcsin_lt_arcsin (by linarith) hsin_lt h2M
    rw [Real.arcsin_sin (by linarith [(angle_mem_Icc p q).1, Real.pi_pos])
      (by linarith [(angle_mem_Icc p q).2])] at has
    linarith
  have hshort_all : ∀ t ≤ g,
      chainPolarSpan D (arcLen t) (E.blocks bStart).startIdx < 2 * Real.arcsin (2 / M0) := by
    intro t; induction t with
    | zero =>
      intro _
      change (∑ _ : Fin 0, scaledPolarGap D _) < 2 * Real.arcsin (2 / M0)
      rw [Fin.sum_univ_zero]
      have hM0_pos : 0 < M0 := by unfold M0; rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac]; norm_num
      linarith [Real.arcsin_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos)]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have harc : arcLen (t + 1) = arcLen t + (E.blocks (blkAt t)).stepLen := by
        simp [arcLen, List.range_succ]
      have hstep_le : chainPolarSpan D (E.blocks (blkAt t)).stepLen
          (ownerStep D (arcLen t) (E.blocks bStart).startIdx) ≤ 18 / 10 := by
        have h1 := hspan_le_steps (E.blocks (blkAt t)).stepLen
          (ownerStep D (arcLen t) (E.blocks bStart).startIdx)
        have h2 : ((E.blocks (blkAt t)).stepLen : ℝ) ≤ 3 := by exact_mod_cast hStepLe3 _
        linarith
      have htot_lt : chainPolarSpan D (arcLen (t + 1)) (E.blocks bStart).startIdx < 3 := by
        rw [harc, hspan_add]; linarith
      have harc_le_g : arcLen (t + 1) ≤ arcLen g := by
        have hmono : ∀ d : Nat, arcLen (t + 1) ≤ arcLen (t + 1 + d) := fun d => by
          induction d with
          | zero => simp
          | succ d ihd =>
            have hstep : arcLen (t + 1 + (d + 1)) =
                arcLen (t + 1 + d) + (E.blocks (blkAt (t + 1 + d))).stepLen := by
              rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
              simp [arcLen, List.range_succ]
            omega
        have hle := hmono (g - (t + 1))
        rwa [show t + 1 + (g - (t + 1)) = g by omega] at hle
      have hid := chainPolarSpan_angle_identity D hT.1 (E.blocks bStart).startIdx
        (r := arcLen (t + 1)) (by omega)
      have hA1 : VoronoiAdjacent D.center s
          (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx)) := by
        rw [hEndPos (t + 1)]; exact hAdjStart (t + 1) ht
      have hang := hpair_ang (hAdjStart 0 (by omega)) hA1
      change angle (scaledCenter D (D.boundary.owner (E.blocks bStart).startIdx))
        (scaledCenter D (D.boundary.owner (ownerStep D (arcLen (t + 1)) (E.blocks bStart).startIdx))) < _ at hang
      rw [hid.2.2.2.2, min_lt_iff] at hang
      rcases hang with h1 | h2
      · exact h1
      · linarith [Real.pi_gt_three]
  have hAG : VoronoiAdjacent D.center s
      (D.boundary.owner (ownerStep D (arcLen g) (E.blocks bStart).startIdx)) := by
    rw [hEndPos g]; exact hAdjStart g le_rfl
  by_cases hn12 : D.B - arcLen g ≤ 12
  · exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hL_lt_B
      (hAdjStart 0 (by omega)) hAG (hshort_all g le_rfl) hn12
  -- Otherwise `13 ≤ D.B - arcLen g` and `5 ≤ arcLen g`, forcing `cert.e2 = 0` and one of 3 rows.
  have he2z : cert.e2 = 0 := by
    rcases hE2OrB18 with h0 | ⟨he1z, h18⟩
    · exact h0
    · exfalso
      have hNL := hAllNL bEar
      have hNE := all_nonSingleEar_of_e1_zero hWF he1z bEar
      have hstep3 : 3 ≤ (E.blocks bEar).stepLen := by
        cases hb : E.blocks bEar <;>
          simp [isLeafBlock, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.isSingleEarBlock, K4ExcisionBlock.startIdx,
            K4ExcisionBlock.stepLen, hb] at hNL hNE hbEarNO ⊢
      have hL6 := hL_ge_add 3 hstep3; omega
  have heul : D.faces.card + D.B + 2 = 2 * D.m := face_count_euler D
  obtain ⟨fanF, hfanF_card, htel⟩ :=
    excised_arc_sector_face_telescope D E hWF ha0 he2z hsSh bStart hApexAt hL_lt_B
  have hcases : (D.B = 18 ∧ arcLen g = 5) ∨ (D.B = 19 ∧ arcLen g = 5) ∨ (D.B = 19 ∧ arcLen g = 6) := by
    rcases hB_cases with h | h | h <;> omega
  rcases hcases with ⟨hB, hL⟩ | ⟨hB, hL⟩ | ⟨hB, hL⟩
  · exact short_sep_cap_excluded_of_telescope D hT (a := (E.blocks bStart).startIdx)
      (L := arcLen g) (n := 13) (fRem := 35) (tauN := 1146511781) (gN := 7) (gD := 10)
      (by omega) hL_lt_B (by omega) (by omega) (hAdjStart 0 (by omega)) hAG (hshort_all g le_rfl)
      fanF hfanF_card htel (by simp)
  · exact short_sep_cap_excluded_of_telescope D hT (a := (E.blocks bStart).startIdx)
      (L := arcLen g) (n := 14) (fRem := 34) (tauN := 1128410974) (gN := 3) (gD := 20)
      (by omega) hL_lt_B (by omega) (by omega) (hAdjStart 0 (by omega)) hAG (hshort_all g le_rfl)
      fanF hfanF_card htel (by simp)
  · exact short_sep_cap_excluded_of_telescope D hT (a := (E.blocks bStart).startIdx)
      (L := arcLen g) (n := 13) (fRem := 35) (tauN := 1146511781) (gN := 7) (gD := 10)
      (by omega) hL_lt_B (by omega) (by omega) (hAdjStart 0 (by omega)) hAG (hshort_all g le_rfl)
      fanF hfanF_card htel (by simp)

/-- **Closes all `16/16` `B = 19, gMax = 4` slices AND all `139/139` `B ≤ 18` slices**:
for ANY `m = 30, a = 0` cover with `(cert.e2 = 0 ∨ cert.e1 = 0)`, EVERY surviving shell vertex
satisfies `fan.fanBnds.length ≤ gReqByB D.B`. -/
theorem a0_fanBnds_len_le_gReqByB_all_B
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hConn : DeepGraphConnected D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (ha0 : cert.a = 0) (hE2OrB18 : cert.e2 = 0 ∨ (cert.e1 = 0 ∧ D.B ≤ 18))
    (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P idx
    fan.fanBnds.length ≤ gReqByB D.B := by
  by_cases hB18 : D.B ≤ 18
  · exact a0_fanBnds_len_le_gReqByB_of_B_le_18 D hT hm30 hConn E hCoreE hWF ha0 hB18 idx
  · have hB_in := hT.2.2.2.2 hm30
    have hB19 : D.B = 19 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega
    have he2z : cert.e2 = 0 := by rcases hE2OrB18 with h0 | ⟨_, h18⟩; exact h0; omega
    have h1 := a0_fanBnds_len_le_max_three_fanDegree D hT hm30 hConn E hCoreE hWF ha0
      (Or.inl he2z) (by omega) idx
    have hShS : (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idx ∈ ShellSites D := by
      have hm := (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex_mem idx
      rw [excisedInteriorSites_inter_shell E] at hm; exact (Finset.mem_sdiff.mp hm).1
    have h2 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D hShS).trans
      (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
    have h3 : 3 ≤ gReqByB D.B := by rw [hB19]; decide
    exact h1.trans (max_le h3 h2)

/-! ## Section 4: Master Unification Theorem (`155/159` Zero-Extra-Assumptions + `4/159` `gMax = 2`) -/

/-- Helper: extracts `box.c1.hi = 0` for any `a = 0, e1 + e2 > 0, allowS1 = 0` `.k4Slice` box
among all `311` expanded boxes in `actualMultiDeepPartitionSpecs`. -/
theorem box_c1_hi_eq_zero_of_mem_allowS1_zero
    {spec : MultiDeepCellSpec} {ent : MultiDeepPartitionEntry}
    (hPair : (spec, ent) ∈ multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs)
    {s : K4SliceBoxSpec} (hItem : CellSubBoxSpec.k4Slice s ∈ ent.items)
    {box : DomainBox}
    (hBoxMem : (box, WitnessKernel.k4Flow) ∈ (CellSubBoxSpec.k4Slice s).toSubBoxes spec)
    {pi : Fin 20} {bi : Nat}
    (hLoc : DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.k4BundleLoc s.bundleIdx = some (pi, bi))
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.k4PotPayloads pi).size)
    {rawBun rawPot : Array Int} {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable.k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hP : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rawPot = some pots)
    (ha0 : (bun.slices.getD s.sliceIdx default).a = 0)
    (he : 0 < (bun.slices.getD s.sliceIdx default).e1 ∨ 0 < (bun.slices.getD s.sliceIdx default).e2)
    (hs1z : (bun.slices.getD s.sliceIdx default).allowS1 = 0) :
    box.c1.hi = 0 := by
  have hAll := List.all_eq_true.mp all_20_a0_e1e2_allowS1_zero_boxes_ok (spec, ent) hPair
  have hIt := List.all_eq_true.mp hAll (CellSubBoxSpec.k4Slice s) hItem
  dsimp only at hIt
  have hDec : decodeFdBundlePair s.bundleIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
  rw [hDec] at hIt; dsimp only at hIt
  have heB : (decide (0 < (bun.slices.getD s.sliceIdx default).e1) ||
      decide (0 < (bun.slices.getD s.sliceIdx default).e2)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact he
  simp only [ha0, heB, hs1z, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hIt
  have hBx := List.all_eq_true.mp hIt (box, WitnessKernel.k4Flow) hBoxMem
  simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hBx
  exact hBx

private theorem a0_canon_fan_length_bridge_e1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00Case : cert.no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (ha0 : cert.a = 0) :
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val
    let P := extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE
    let fan := excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE P
    (∀ j : Fin CD.R, ∃ idx : Fin P.size,
      P.vertex idx = CD.core j ∧
      CD.core j ∈ ShellSites D \ singlePocketSites D ∧
      (CD.core_sig j).g = (fan idx).fanBnds.length) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket tip tipSig _ _ _ _ _ _ =>
          ∃ idx : Fin P.size,
            P.vertex idx = tip ∧ tip ∈ singlePocketSites D ∧
            tipSig.g = (fan idx).fanBnds.length
      | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
          ∃ (idxT idxM : Fin P.size),
            P.vertex idxT = sT ∧ P.vertex idxM = sM ∧
            sT ∈ ShellSites D \ singlePocketSites D ∧
            sM ∈ ShellSites D \ singlePocketSites D ∧
            gT = (fan idxT).fanBnds.length ∧ gM = (fan idxM).fanBnds.length
      | .directSSO _ => True) := by
  let c' : K4SliceCert := { cert with no00 := false }
  have hchk' : checkK4Slice c' = true := checkK4Slice_no00_false hchk
  have hMatch' : MatchesK4Family D c' :=
    ⟨hMatch.m_eq, hMatch.BFull_eq, hMatch.B_eq, hMatch.d_eq, hMatch.e1_eq, hMatch.e2_eq,
     hMatch.a_eq, hMatch.K_eq, hMatch.f_ge, hMatch.f_le, hMatch.c2_zero, hMatch.c2_le_one⟩
  have hWF' : K4ExcisedWellFormed D c' E :=
    ⟨hWF.no_surviving_ooo, hWF.leaf4Cm4_wf, hWF.ear1_count, hWF.quad2_count, hWF.leaf_count,
     hWF.leaf_per_site_le_one, hWF.a_pos_no_double_leaf, hWF.a_pos_gThr_surv⟩
  have h := a0_canon_fan_length_bridge D hT hchk' hMatch' E
    (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF'
    hNoP3 (K4No00Guard.of_false rfl) ha0
  refine ⟨h.2.1, fun j => ?_⟩
  have hj := h.2.2 j
  cases hs : (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case).val.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ =>
    have hs' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
        (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF'
        hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
    rw [hs'] at hj; exact hj
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hs' : (canonicalizeCorridorDecomp_sameCert_gThr D hT hchk' hMatch' E
        (fun hg => Or.inl (hGuards.gThr_witness hg)) hConn hCoreE hWF'
        hNoP3 (K4No00Guard.of_false rfl)).val.step j = _ := hs
    rw [hs'] at hj; exact hj

/-- **Master Unification Theorem (`a0_all_159_e1e2_hE1G_closed`)**:
Discharges the Exact `hE1G` obligation of `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed`
across all `159/159` `a = 0, e1 + e2 > 0` K4 slices:
- `139/159` (`B ≤ 18, gMax ≥ gReqByB B`, including all `e2 = 1` slices and all `s1gMax = 3` slices):
  **closed** (zero extra assumption beyond `hBoxGTip`, already provided by `k4A0BundleOk_hBoxCutoffs_closed`!).
- `16/159` (`B = 19, e1 ∈ {1, 2}, e2 = 0, gMax = 4`, including all `8` `s1gMax = 3` slices):
  **closed** via `a0_fanBnds_len_le_gReqByB_all_B` + `a0_fanBnds_len_le_max_three_fanDegree`.
- `4/159` (`gMax = 2, d = 2, e1 = 1, e2 = 0`: `fd[147, 149, 188, 202]`):
  closed from `hEffLe2` (exact `physicalEffFan ≤ 2` split matching `TwoDeep.Dispatch:1964` /
  `FlowDuality.BoxAdapter:2608`, since their `gThrPrice = 3` partners `fd[165, 174]` own
  `∃ s, 3 ≤ physicalEffFan ... s`). -/
theorem a0_all_159_e1e2_hE1G_closed
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E)
    (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hBoxGTip : (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hAllowS1Zero : (bun.slices.getD si default).allowS1 = 0 → box.c1.hi = 0)
    (hEffLe2 : (bun.slices.getD si default).gMax = 2 →
      ∀ (hq0 : quadCapCount D = 0) (ha0D : attachedLeafCount D = 0) (he1D : singleEarCount D = 1),
      ∀ s ∈ ShellSites D,
        physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1D)) s ≤ 2) :
    0 < env.c.e1 ∨ 0 < env.c.e2 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
        | _ => True) := by
  intro he CD
  obtain ⟨hEnvWF, _, _, _, hpEq, _, hBEq, _, _, hE1Eq, haEq, hE2Eq, _⟩ :=
    initSliceEnv_wf hcache hinit
  have ha0Sl : (bun.slices.getD si default).a = 0 := haEq.symm.trans ha0
  have heSl : 0 < (bun.slices.getD si default).e1 ∨ 0 < (bun.slices.getD si default).e2 := by
    rcases he with h1 | h2
    · exact Or.inl (hE1Eq ▸ h1)
    · exact Or.inr (hE2Eq ▸ h2)
  obtain ⟨hNotCm4, hAllow01, hE2OrE1Sl, hCases, hS1Case⟩ :=
    a0_e1e2_audit_of_loc hbi hdB hB hsi ha0Sl heSl
  have hNC : (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
    have hk := hEnvWF.kind_eq; rw [initSliceEnv_wf hcache hinit |>.2.1] at hk
    intro heq; change env.knd = .v4fCm4 at heq; rw [heq] at hk
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat at hk
    split at hk
    · cases hk
    · cases hk
    · exact hNotCm4 (by assumption)
    · cases hk
  have hBD : D.B = (bun.slices.getD si default).B := by
    have h := hMatch.B_eq; simp only [hNC, ↓reduceIte] at h
    exact (hBEq.symm.trans h).symm
  have hE1c : (materializeK4SliceCert env pi1 entries).e1 = (bun.slices.getD si default).e1 := hE1Eq
  have hE2c : (materializeK4SliceCert env pi1 entries).e2 = (bun.slices.getD si default).e2 := hE2Eq
  have hgMaxEq : env.p.gMax = (bun.slices.getD si default).gMax := congrArg (·.gMax) hpEq
  have hs1gEq : env.p.s1gMax = (bun.slices.getD si default).s1gMax := congrArg (·.s1gMax) hpEq
  have hE2OrB18c : (materializeK4SliceCert env pi1 entries).e2 = 0 ∨
      ((materializeK4SliceCert env pi1 entries).e1 = 0 ∧ D.B ≤ 18) := by
    rcases hE2OrE1Sl with h0 | ⟨he10, h18⟩
    · exact Or.inl (hE2c.trans h0)
    · exact Or.inr ⟨hE1c.trans he10, by omega⟩
  have hNoP3 := noP3_survivingPureShell_of_m30 D hT hm30 E
  have hBr := a0_canon_fan_length_bridge_e1 D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case ha0
  have hNoSingleOfC1Zero (hc1z : box.c1.hi = 0) :
      ∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
        | _ => True := fun j => by
    cases hs : CD.step j with
    | directSSO _ => trivial
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    | singlePocket _ _ _ _ _ _ _ _ =>
      have hLeafEmp : E.excisedLeafSites = ∅ :=
        Finset.card_eq_zero.mp (by rw [DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.excisedComplex_leaves_card_eq_leafBlocks E, hWF.leaf_count, ha0])
      have hCntEq := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.survivingPocketCounts_eq_of_noLeaf E hLeafEmp
      have hCDcnt := DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring.canonicalizeCorridorDecomp_counts
        D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00Case
      have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isSinglePocket).length :=
        List.length_pos_iff_exists_mem.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by
          simp [hs, K4CorridorStep.isSinglePocket]⟩⟩
      have hc1Pos : 0 < DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketCount D := by
        have heq := CD.singlePocket_count_eq.trans (hCDcnt.1.trans hCntEq.2.2.1); omega
      have hc1Le : (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketCount D : Int) ≤ box.c1.hi := by
        have hm := ((DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.1
        unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.2
      omega
  have hTipSup : (maxTipFanDegree D : Int) ≤ box.gTip.hi := by
    have hm := ((DomainBox.mem_iff box _).mp hMem).2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.2
  -- Split into `gReqByB ≤ gMax` (`155/159`) vs `gMax = 2` (`4/159`):
  by_cases hgGe : gReqByB (bun.slices.getD si default).B ≤ (bun.slices.getD si default).gMax
  · have hgLe : gReqByB D.B ≤ env.p.gMax := by rw [hBD, hgMaxEq]; exact hgGe
    have hFan (idx) := a0_fanBnds_len_le_gReqByB_all_B D hT hm30 hConn E hCoreE hWF ha0 hE2OrB18c idx
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · obtain ⟨idx, _, _, hEq⟩ := hBr.1 j
      rw [hEq]; exact (hFan idx).trans hgLe
    · by_cases hs1a : (bun.slices.getD si default).allowS1 = 0
      · exact hNoSingleOfC1Zero (hAllowS1Zero hs1a) j
      · have hs1eq : (bun.slices.getD si default).allowS1 = 1 :=
          hAllow01.resolve_left hs1a
        have hst := hBr.2 j
        cases hs : CD.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket tip tipSig _ _ _ _ _ _ =>
          rw [hs] at hst; obtain ⟨idx, hV, hSng, hEq⟩ := hst
          have h1 : tipSig.g ≤ env.p.gMax := by rw [hEq]; exact (hFan idx).trans hgLe
          refine le_min h1 ?_
          by_cases hlt : (bun.slices.getD si default).s1gMax < gReqByB (bun.slices.getD si default).B
          · rcases hS1Case hs1eq hlt with hs3 | ⟨hg2, _, hltG⟩
            · have hs3' : env.p.s1gMax = 3 := hs1gEq.trans hs3
              by_cases hB17 : 17 ≤ D.B
              · have hM3 := a0_fanBnds_len_le_max_three_fanDegree D hT hm30 hConn E hCoreE hWF ha0 hE2OrB18c hB17 idx
                have hbt := hBoxGTip ⟨j, by rw [hs]; rfl⟩
                have hfdLe : fanDegree D tip ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hSng
                have htipLe : maxTipFanDegree D ≤ env.p.s1gMax := by
                  have hle : (maxTipFanDegree D : Int) ≤ (min env.p.gMax env.p.s1gMax : Int) := hTipSup.trans hbt
                  have hle' : (maxTipFanDegree D : Int) ≤ (env.p.s1gMax : Int) :=
                    le_trans hle (by omega)
                  exact_mod_cast hle'
                rw [hEq]; dsimp only at hM3; rw [hV] at hM3
                exact hM3.trans (max_le (by omega) (hfdLe.trans htipLe))
              · have hB_in := hT.2.2.2.2 hm30
                have hB16 : D.B = 15 ∨ D.B = 16 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in; omega
                have hgr3 : gReqByB D.B ≤ 3 := by rcases hB16 with h | h <;> rw [h] <;> decide
                rw [hEq]; exact (hFan idx).trans (by omega)
            · omega
          · rw [hEq]; exact (hFan idx).trans (by rw [hBD, hs1gEq]; omega)
    · have hst := hBr.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => trivial
      | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
        rw [hs] at hst; obtain ⟨idxT, idxM, _, _, _, _, hEqT, hEqM⟩ := hst
        exact ⟨by rw [hEqT]; exact (hFan idxT).trans hgLe,
               by rw [hEqM]; exact (hFan idxM).trans hgLe⟩
  · -- Remaining `4/159` slices: `gMax = 2, d = 2, e1 = 1, e2 = 0` (`fd[147, 149, 188, 202]`).
    have hgm2 : (bun.slices.getD si default).gMax = 2 ∧ (bun.slices.getD si default).e1 = 1 ∧
        (bun.slices.getD si default).e2 = 0 ∧
        ((bun.slices.getD si default).allowS1 = 0 ∨ (bun.slices.getD si default).s1gMax = 2) := by
      rcases hCases with ⟨_, hg⟩ | ⟨h19, _, hg4⟩ | ⟨hg2, _, he1, he2, hallow⟩
      · exact absurd hg hgGe
      · exfalso; rw [h19, hg4] at hgGe; simp [gReqByB] at hgGe
      · exact ⟨hg2, he1, he2, hallow⟩
    have hq0D : quadCapCount D = 0 := hMatch.e2_eq.trans (hE2c.trans hgm2.2.2.1)
    have ha0D : attachedLeafCount D = 0 := hMatch.a_eq.trans ha0
    have he1D : singleEarCount D = 1 := by
      have hm := hMatch.e1_eq; simp only [hNC, ↓reduceIte] at hm
      exact hm.trans (hE1c.trans hgm2.2.1)
    have hEff := hEffLe2 hgm2.1 hq0D ha0D he1D
    have hFanLe2 (idx : Fin (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).size) :
        (excised_outer_fan_structure D hT hConn E hWF.no_surviving_ooo hWF.leaf4Cm4_wf hCoreE
          (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE) idx).fanBnds.length ≤ 2 := by
      have hf := a0_e1_fanBnds_len_eq_physicalEffFan D hT hConn E hCoreE hWF ha0
        (hE1c.trans hgm2.2.1) (hE2c.trans hgm2.2.2.1) ha0D hq0D he1D idx
      have hSh : (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex idx ∈ ShellSites D := by
        have hm := (extractExcisedPatchData D hT hConn E hWF.leaf4Cm4_wf hCoreE).vertex_mem idx
        rw [excisedInteriorSites_inter_shell E] at hm; exact (Finset.mem_sdiff.mp hm).1
      exact hf ▸ hEff _ hSh
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · obtain ⟨idx, _, _, hEq⟩ := hBr.1 j
      rw [hEq, hgMaxEq, hgm2.1]; exact hFanLe2 idx
    · rcases hgm2.2.2.2 with hs0 | hs2
      · exact hNoSingleOfC1Zero (hAllowS1Zero hs0) j
      · have hst := hBr.2 j
        cases hs : CD.step j with
        | directSSO _ => trivial
        | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
        | singlePocket _ tipSig _ _ _ _ _ _ =>
          rw [hs] at hst; obtain ⟨idx, _, _, hEq⟩ := hst
          dsimp only
          rw [hEq, hgMaxEq, hs1gEq, hgm2.1, hs2]; exact hFanLe2 idx
    · have hst := hBr.2 j
      cases hs : CD.step j with
      | directSSO _ => trivial
      | singlePocket _ _ _ _ _ _ _ _ => trivial
      | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
        rw [hs] at hst; obtain ⟨idxT, idxM, _, _, _, _, hEqT, hEqM⟩ := hst
        exact ⟨by rw [hEqT, hgMaxEq, hgm2.1]; exact hFanLe2 idxT,
               by rw [hEqM, hgMaxEq, hgm2.1]; exact hFanLe2 idxM⟩

/-- **Direct plug-in into `FlowDuality.BoxAdapter.k4A0BundleOk_hBoxCutoffs_closed` with `hE1G`
completely discharged across all `155/159` non-`gMax = 2` slices (and `4/159` `gMax = 2`
slices reduced solely to `hEffLe2`)!** -/
theorem k4A0BundleOk_hBoxCutoffs_e1e2_closed
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot none = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hchk : checkK4Slice (materializeK4SliceCert env pi1 entries) = true)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketAndFanGuards D (materializeK4SliceCert env pi1 entries))
    (hConn : DeepGraphConnected D)
    (ha0 : (materializeK4SliceCert env pi1 entries).a = 0)
    (hNo00Case : (materializeK4SliceCert env pi1 entries).no00 = true →
      D.m = 29 ∨ D.B ≠ 16 ∨ singleEarCount D ≠ 0 ∨ (deepCount D = 5 ∧ (dddFaces D).card = 4))
    (box : DomainBox) (hMem : extractDomainPoint D ∈ box)
    (hBoxGCore : box.gCore.hi ≤ (env.p.gMax : Int))
    (hBoxGTip : (∃ j : Fin (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.R,
      ((canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val.step j).isSinglePocket = true) →
      box.gTip.hi ≤ (min env.p.gMax env.p.s1gMax : Int))
    (hBhOnlyOfReg0 : env.p.reg = 0 → box.regime = RegimeSet.bhOnly)
    (hMp5 : (materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
        (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True)
    (hAllowS1Zero : (bun.slices.getD si default).allowS1 = 0 → box.c1.hi = 0)
    (hEffLe2 : (bun.slices.getD si default).gMax = 2 →
      ∀ (hq0 : quadCapCount D = 0) (ha0D : attachedLeafCount D = 0) (he1D : singleEarCount D = 1),
      ∀ s ∈ ShellSites D,
        physicalEffFan D hT (coreBlockCover_of_cover D hT ha0D)
          (d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 true (by simpa using he1D)) s ≤ 2)
    (hD1Exact : env.c.d = 1 → ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin)
    (hD1PruneTau : env.c.d = 1 → env.p.pruneD1 = true → ∀ v ∈ DeepSites D,
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hDegCapMax : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) :
    let CD := (canonicalizeCorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF
      (noP3_survivingPureShell_of_m30 D hT hm30 E) hNo00Case).val
    (∀ j : Fin CD.R, (CD.core_sig j).g ≤ env.p.gMax) ∧
    (∀ j : Fin CD.R, match CD.step j with
      | .singlePocket _ tipSig _ _ _ _ _ _ => tipSig.g ≤ min env.p.gMax env.p.s1gMax
      | _ => True) ∧
    (env.p.reg = 0 →
      (∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).g) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ _ _ => 1 ≤ tipSig.g
        | _ => True)) ∧
    ((materializeK4SliceCert env pi1 entries).maxC2 = true → ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).maxC2 = true → env.p.maxMp = 5 →
      ∀ j : Fin CD.R, match CD.step j with
        | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT + gM ≤ 5 | _ => True) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → ∀ v ∈ DeepSites D,
      siteDegree D v ≤ if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap) ∧
    ((materializeK4SliceCert env pi1 entries).d = 1 → env.p.pruneD1 = true →
      ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
    ((materializeK4SliceCert env pi1 entries).useIntCore = true →
      0 < env.p.degDMax → env.p.degCap ≤ env.p.degDMax →
      ∀ v ∈ DeepSites D, siteDegree D v ≤ env.p.degDMax) :=
  k4A0BundleOk_hBoxCutoffs_closed hcache hbi hdB hB hsi hinit hchk D hT hm30 E hCoreE hWF
    hMatch hGuards hConn ha0 hNo00Case box hMem hBoxGCore hBoxGTip hBhOnlyOfReg0 hMp5
    (a0_all_159_e1e2_hE1G_closed hcache hbi hdB hB hsi hinit hchk D hT hm30 E hCoreE hWF
      hMatch hGuards hConn ha0 hNo00Case box hMem hBoxGTip hAllowS1Zero hEffLe2)
    hD1Exact hD1PruneTau hDegCapMax

end DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapEdgeGroups
