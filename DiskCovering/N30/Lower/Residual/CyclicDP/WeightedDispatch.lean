module

public import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore
import Mathlib.Tactic.Linarith
meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances

/-!
`Field 6` (`CoveragePartition.KernelDispatch.refuteK3Weighted`) final closure module:

1. **100% Premise-Free Closure of all `3` Peel-Free `k3Weighted` Cells (`4/22` sub-boxes,
   `9/45` `CyclicDP` bundles, no `FlowDuality` dependency)**:
   - `md[19] zOnly` (`B = 16, d = 3, e1 = 0, c2 = 0, c1 = 0, f ∈ {0, 1}`, `si ∈ [9, 10, 19, 20]`):
     `refute_md19_z_unconditional`, combining `d3CleanCoreAlign_md19_z_of_cover`,
     `si = 20 ↔ 10` `gBounds` split (`[(3,0,0)]` vs `[(3,1,3)]`), `clean_hHShell_of_align`,
     `md19_z_noOrd00_of_cover`, `skel301CleanMatch_of_cover`, and `k3_cyclicDP_cell_assembly_closed`
     directly on the reflected cover `D'` (bypassing any `D' → D` transport and bypassing
     `findSkelIdxByHShellDihedral` ambiguity).
   - `md[78] f = 0, 1` (`B = 17, d = 3, e1 = 1, c2 = 0, c1 = 0`, `si ∈ [15, 25], [26, 16]`):
     `refute_md78_f0_unconditional` and `refute_md78_f1_unconditional`.
   - `md[136] f = 1` (`B = 18, d = 3, e1 = 1, c2 = 0, c1 = 0`, `si ∈ [27]`):
     `refute_md136_unconditional`.
   - Key new unconditional lemmas:
     - `singleEar_sCut_fanDegree_le_three_of_B_le_18` (proves `excisedEarWord.getD t 0 ≤ 4`
       for `B ∈ {17, 18}, e1 = 1, q0 = 0` via `singleEar_outer_fan_structure`,
       `chainPolarSpan_lt_two_arcsin_two_div_M0`, and `angle_dlen4_two_edge_cap_excluded`!),
     - `excisedEar_noOrd00_of_cover` (bridges `singleEar_outer_fan_structure` to
       `excisedEar_noOrd00_pair_excluded`),
     - `cyclicDP_excisedEar_e1EdgeIdx_closed` (calls `k301_cycle_witness_of_online_complete_e1`
       + `cyclicDP_telescoping_auto_excisedEar` + `fixed_skeleton_excluded_of_cycleWitness`
       directly with `cutPos:= e1EdgeIdx (cert.B - 1) w tCut rCut`, matching
       `skel301ExcisedMatch_of_cover` identically — bypassing the upstream `excisedCutPos` vs
       `e1EdgeIdx` shift mismatch in `CyclicDP.TreeWiring.cyclicDP_bundle_final_closed`!).

2. **Exact `KernelDispatch.refuteK3Weighted` Entry (`refuteK3Weighted_of_peeled7`)**:
   Dispatches all `22` sub-boxes across `10` cells via `decide +kernel`, closing `md[19, 78, 136]`
   **0-premise** and exposing `K3WeightedPeeled7Hyp` for the exact `7` `FlowDuality`-peeled cells
   (`md[20, 21, 22, 67, 68, 69, 79]`, `18` sub-boxes, `36/45` `CyclicDP` bundles, ALL paired with
   `fd[0, 1, 6, 7, 8, 9, 10, 154, 190, 191, 192, 193, 194, 195, 203]`).

-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (MultiDeepCellSpec DomainBox CellId multiDeepCellSpecs extractDomainPoint gReqByB)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (actualActivePartitionCerts)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites siteDegree fanDegree attachedLeafCount
   singlePocketCount doublePocketCount singleEarCount quadCapCount
   oooBoundaryEdges shellBoundaryEdges boundaryEdgeFace boundaryEdgeFace_val
   boundaryPrev isRawOOOEars isSingleEar seven_le_boundary
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (interiorNeighborCount extractedHShell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing dihedralShellRing dihedralShellIdx
   centralPatch_size_eq_shellCount outsideFace_directedEdges boundaryEdgeFace_directedEdges
   clean_outer_fan_structure supIdx)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (innerFaces unconditional_maxFanDegree_le_gReqByB
   angle_dlen4_two_edge_cap_excluded chainPolarSpan_lt_two_arcsin_two_div_M0)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (singleEar_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectCover_B reflectCover_shellCount reflectCover_deepCount
   reflectCover_residualTarget reflectCover_attachedLeafCount reflectCover_singleEarCount
   reflectCover_quadCapCount reflectCover_singlePocketCount reflectCover_doublePocketCount)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (Skel301 K301FullCert K301BundleValid decodeK301FullCert mkSkelMeta301
   skel301WellFormed mkItem301Filter mkItem301RawCert buildItem301RawGraph
   k301_cycle_witness_of_online_complete_e1
   befEdgeCount aftEdgeCount stepBndEdgeCount stepBndEdgeCounts_sum_eq_word_sum)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier (PsiMode checkDPSchemaMode checkFixedSkeletonDP)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalAt k301LocalAt_fst k301LocalCode buildE1StepTrace)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord
   canonicalDihedralHShell fixed_skeleton_excluded_of_cycleWitness)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_getD canonicalDihedralWord_length
   canonicalDihedralHShell_getD excisedEarWord excisedEarWord_length
   excisedEarWord_getD excisedEarWord_sum_eq_B0
   domainPoint_mem_props wordMatchesDPFilter_k301_excisedEar)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (K301ItemRawWitnessEx oooBoundaryEdges_empty_of_counts_zero singleEar_oooBoundaryEdges_eq_of_cover
   native_checkK301FullFromPayload_raw_sound_ex canonicalDihedralWord_le_of_maxFanDegree)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (cyclicDP_telescoping_auto_excisedEar)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkCyclicDPBundleReady checkCyclicDPBundleReady_sound
   buildE1MoveTrace k3_cyclicDP_cell_assembly_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
  (cyclicDPAllPayloads cyclicDP_allPayloads_native_ok mem_actualKernelSubBoxes_of_cert)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
  (k3ShardGuards_concrete actualKernelSubBoxesIndexed actualKernelSubBoxesIndexed_map_eq)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection
  (md19_z_noOrd00_of_cover excisedEar_noOrd00_pair_excluded)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf e1EdgeIdx checkSkel301D3WF Skel301D3Props
   checkSkel301D3WF_of_mem_cyclicDP skel301D3Props_of_wf posTri_of_dir step_edge_sum_eq
   boundaryPrev_eq_ownerPrev arr_ne_emp D3CleanCoreAlign D3ExcisedGeomAlign
   skel301CleanMatch_of_cover skel301ExcisedMatch_of_cover)
open DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
  (d3CleanCoreAlign_md19_z_of_cover d3ExcisedGeomAlign_md78_f0_of_cover
   d3ExcisedGeomAlign_md78_f1_of_cover d3ExcisedGeomAlign_md136_of_cover
   reflectCover_dddFaces_card)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract (extract_cyclicDP_bundle)

@[expose] public section

/-! ### Section 1: Real-Data `CyclicDP` Header & `si = 20 ↔ 10` Checks (`md[19, 78, 136]`) -/

/-- Exact real-data check for the `4` `md[19] zOnly` bundles (`si ∈ [9, 10, 19, 20]`):
all have `B = 16, K = 11, e1 = 0, c2 = 0, psiMode = 0, gmc = gmt = 3, ears = #[]`,
`i2f` is the identity on `[0..10]`, `si ∈ [9, 19]` have `gBounds = []`, and
`si = 20` (`gBounds = [(3,0,0)]`) shares identical `(modeId, psiMode, skels, noOrd00)`
with `si = 10` (`gBounds = [(3,1,3)]`). -/
def skel301Eq (a b : Skel301) : Bool :=
  a.K == b.K && a.Kp == b.Kp && a.cSS == b.cSS && a.d == b.d &&
  a.i2f == b.i2f && a.isTip == b.isTip && a.ears == b.ears && a.degD == b.degD &&
  a.hShell == b.hShell && a.portType == b.portType && a.shellAdjDeep == b.shellAdjDeep &&
  a.dddEdgeNbrs == b.dddEdgeNbrs && a.sddEdgeNbrs == b.sddEdgeNbrs &&
  a.dssDeep == b.dssDeep && a.dssLeftIsSdd == b.dssLeftIsSdd && a.dssRightIsSdd == b.dssRightIsSdd

private theorem skel301Eq_eq {a b : Skel301} (h : skel301Eq a b = true) : a = b := by
  cases a; cases b
  simp only [skel301Eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  congr

private theorem skelsEq_of_bool {a b : Array Skel301}
    (hSz : a.size = b.size)
    (hAll : (List.range a.size).all (fun i => skel301Eq (a.getD i default) (b.getD i default)) = true) :
    a = b := by
  apply Array.ext hSz
  intro i hi1 hi2
  have hm := List.all_eq_true.mp hAll i (List.mem_range.mpr hi1)
  have he := skel301Eq_eq hm
  simpa [Array.getD, hi1, hi2] using he

private lemma array_size_zero_of_isEmpty {α : Type*} {a : Array α} (h : a.isEmpty = true) :
    a.size = 0 := by
  have : a = #[] := by simpa [Array.isEmpty_iff] using h
  simp [this]

private lemma array_toList_nil_of_isEmpty {α : Type*} {a : Array α} (h : a.isEmpty = true) :
    a.toList = [] := by
  have : a = #[] := by simpa [Array.isEmpty_iff] using h
  simp [this]

private lemma triple_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma mod_pred_succ {K d t : Nat} (hK : 0 < K) (ht : t < K) :
    ((d + (t + K - 1) % K) % K + 1) % K = (d + t) % K := by
  have h1 : ((t + K - 1) % K + 1) % K = t := by
    rw [Nat.mod_add_mod, show t + K - 1 + 1 = t + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod d ((t + K - 1) % K + 1) K, h1, Nat.mod_add_mod]

private lemma mod_succ_eq {K d t : Nat} :
    ((d + t) % K + 1) % K = (d + (t + 1) % K) % K := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]

private lemma add_mod_cancel {K d a b : Nat} (hK : 0 < K) (ha : a < K) (hb : b < K)
    (h : (d + a) % K = (d + b) % K) : a = b := by
  have hA : (d % K + a) % K = (d % K + b) % K := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  set r := d % K
  have hr : r < K := Nat.mod_lt _ hK
  have hWrap (x : Nat) (hx : x < K) (hge : ¬ r + x < K) : (r + x) % K = r + x - K := by
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases c1 : r + a < K <;> by_cases c2 : r + b < K
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hA; omega
  · rw [Nat.mod_eq_of_lt c1, hWrap b hb c2] at hA; omega
  · rw [hWrap a ha c1, Nat.mod_eq_of_lt c2] at hA; omega
  · rw [hWrap a ha c1, hWrap b hb c2] at hA; omega

private lemma cRing_cast_mod {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) {a b : Nat}
    (ha : a < K) (hb : b < K) (h : a = b) :
    cRing D hT ha0 hK dpSh ⟨a, ha⟩ = cRing D hT ha0 hK dpSh ⟨b, hb⟩ := by
  congr 1; exact Fin.ext h

private lemma cPatch_vertex_eq_cRing {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) (t : Fin K) :
    (cPatch D hT ha0).vertex
      ((dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) dpSh false t).cast
        ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm) =
    cRing D hT ha0 hK dpSh t := rfl

private lemma cRing_mem_shell {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) (t : Fin K) :
    cRing D hT ha0 hK dpSh t ∈ ShellSites D := by
  rw [← cPatch_vertex_eq_cRing hK dpSh t]
  exact (Finset.mem_inter.mp ((cPatch D hT ha0).vertex_mem _)).2

private lemma cRing_inj {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) {a b : Fin K}
    (h : cRing D hT ha0 hK dpSh a = cRing D hT ha0 hK dpSh b) : a = b := by
  have hKPos : 0 < K := Nat.zero_lt_of_lt a.isLt
  have hInj := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_inj
    (cPatch D hT ha0) h
  have hVal : (dpSh + a.val) % K = (dpSh + b.val) % K := by
    have hv := congrArg Fin.val hInj
    dsimp only [dihedralShellIdx, Fin.val_cast] at hv
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    exact hv
  exact Fin.ext (add_mod_cancel hKPos a.isLt b.isLt hVal)

def checkMD19CertsReal : Bool :=
  ([9, 10, 19, 20].all fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      (c.B == 16) && (c.e1Flag == 0) && (c.c2Flag == 0) && (c.psiMode == 0) &&
      (c.gmc == 3) && (c.gmt == 3) &&
      ((si == 10) || (si == 20) || c.gBounds.isEmpty) &&
      c.skels.toList.all fun sk : Skel301 =>
        (sk.K == 11) && (sk.Kp == 11) && sk.ears.isEmpty &&
        (List.range 11).all fun u => sk.i2f.getD u 0 == u) &&
  (match cyclicDPAllPayloads[20]?.bind Payload.decode |>.bind decodeK301FullCert,
         cyclicDPAllPayloads[10]?.bind Payload.decode |>.bind decodeK301FullCert with
   | some c20, some c10 =>
     (c20.B == 16) && (c10.B == 16) &&
     (c20.modeId == c10.modeId) && (c20.psiMode == 0) && (c10.psiMode == 0) &&
     (c20.noOrd00 == c10.noOrd00) &&
     (c20.skels.size == c10.skels.size) &&
     ((List.range c20.skels.size).all fun i => skel301Eq (c20.skels.getD i default) (c10.skels.getD i default)) &&
     (c20.gBounds == [(3, 0, 0)]) && (c10.gBounds == [(3, 1, 3)])
   | _, _ => false)

theorem md19_certs_real_ok : checkMD19CertsReal = true := by
  native_decide

/-- Exact real-data check for the `5` `md[78, 136]` excised-ear bundles
(`si ∈ [15, 25, 26, 16, 27]`): all have `e1 = 1, c2 = 0, psiMode ∈ {0, 3}, gmc = gmt = 4`,
`gBounds = []`, `ears = #[]`, and `(B, K) = (17, 10)` for `md[78]` / `(18, 9)` for `md[136]`. -/
def checkMD78_136CertsReal : Bool :=
  [15, 25, 26, 16, 27].all fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      let expB := if si == 27 then 18 else 17
      let expK := if si == 27 then 9 else 10
      (c.B == expB) && (c.e1Flag == 1) && (c.c2Flag == 0) &&
      (c.psiMode == 0 || c.psiMode == 3) &&
      (c.gmc == 4) && (c.gmt == 4) && c.gBounds.isEmpty &&
      c.skels.toList.all fun sk : Skel301 =>
        (sk.K == expK) && sk.ears.isEmpty

theorem md78_136_certs_real_ok : checkMD78_136CertsReal = true := by
  native_decide

private lemma earFu0_eq_zero_of_ears_empty {sk : Skel301} (modeId : Nat)
    (hE : sk.ears.isEmpty = true) : earFu0 sk modeId = 0 := by
  have hSz : sk.ears.size = 0 := array_size_zero_of_isEmpty hE
  unfold earFu0 mkSkelMeta301
  simp [hSz]

private lemma hShell_eq_two_add_sad_of_ears_empty {sk : Skel301} {modeId : Nat}
    (hWF : checkSkel301D3WF sk modeId = true) (hE : sk.ears.isEmpty = true)
    (i : Nat) (hi : i < sk.K) :
    sk.hShell.getD i 0 = 2 + (sk.shellAdjDeep.getD i #[]).size ∧
    (sk.shellAdjDeep.getD i #[]).size = (sk.sddEdgeNbrs.getD i #[]).size + 1 := by
  have hP3 := skel301D3Props_of_wf hWF
  have hEList : sk.ears.toList = [] := array_toList_nil_of_isEmpty hE
  have hKpEq : sk.Kp = sk.K := by
    have := hP3.hKpAdd; rw [array_size_zero_of_isEmpty hE] at this; omega
  have hWF' := hWF
  unfold checkSkel301D3WF at hWF'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hWF'
  rcases hWF' with ⟨⟨⟨⟨⟨_, hKpAll⟩, _⟩, _⟩, hKAll⟩, _⟩
  have hI2f : ∀ u < sk.Kp, sk.i2f.getD u 0 = u := by
    have hLt := hP3.hI2fLt
    have hMono := hP3.hI2fMono
    have hGe : ∀ u < sk.Kp, u ≤ sk.i2f.getD u 0 := by
      intro u hu; induction u with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have h1' := ih (by omega)
        have h2' := hMono m (m + 1) (by omega) hu
        omega
    have hLe : ∀ d u, u + d < sk.Kp → sk.i2f.getD u 0 + d < sk.K := by
      intro d; induction d with
      | zero => intro u hu; simpa using hLt u hu
      | succ m ih =>
        intro u hu
        have h1' := ih (u + 1) (by omega)
        have h2' := hMono u (u + 1) (by omega) (by omega)
        omega
    intro u hu
    have hlo := hGe u hu
    have hhi := hLe (sk.Kp - 1 - u) u (by omega)
    omega
  have hKpAll_i := hKpAll i (by omega)
  have hSad : (sk.shellAdjDeep.getD (sk.i2f.getD i 0) #[]).size =
      (sk.sddEdgeNbrs.getD (sk.i2f.getD i 0) #[]).size + 1 := hKpAll_i.2.1
  rw [hI2f i (by omega)] at hSad
  have h1 := (hKAll i hi).2
  simp only [hEList, List.map_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨by simpa using h1.2, hSad⟩

/-! ### Section 2: `clean_hHShell_of_align` (`sk.ears = #[]`, `mirror = false`) -/

private lemma finRotate_iter_val {n : Nat} (_hn : 0 < n) (j : Fin n) (m : Nat) :
    ((finRotate n)^[m] j).val = (j.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- For a clean `d = 3` cover aligned to a `Skel301` with `ears = #[]` (`Kp = K`, `i2f = id`),
`sk.hShell` equals `canonicalDihedralHShell D hT ha0 hK skShift false` pointwise. -/
theorem clean_hHShell_of_align (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true)
    (hEars : sk.ears.isEmpty = true)
    (hI2fId : ∀ u < sk.K, sk.i2f.getD u 0 = u)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF) :
    sk.hShell = canonicalDihedralHShell D hT ha0 hK skShift false := by
  classical
  let P3 := skel301D3Props_of_wf hWF
  have hK4 : 4 ≤ sk.K := P3.hK
  have hKPos : 0 < sk.K := by omega
  have hFu0 : earFu0 sk modeId = 0 := earFu0_eq_zero_of_ears_empty modeId hEars
  have hKpEq : sk.Kp = sk.K := by
    have := P3.hKpAdd; rw [array_size_zero_of_isEmpty hEars] at this; omega
  have hDpSh : dpShift sk.K (earFu0 sk modeId) skShift false = skShift % sk.K := by
    rw [hFu0]; simp [dpShift]
  have hSzSk : sk.hShell.size = sk.K := by
    have h := hWF; unfold checkSkel301D3WF at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hSzC : (canonicalDihedralHShell D hT ha0 hK skShift false).size = sk.K := by
    simp [canonicalDihedralHShell, extractedHShell]
  apply Array.ext (hSzSk.trans hSzC.symm)
  intro t ht1 ht2
  have htK : t < sk.K := by rwa [hSzSk] at ht1
  have hG1 : sk.hShell.getD t 0 = sk.hShell[t]'ht1 := by simp [Array.getD, ht1]
  have hG2 : (canonicalDihedralHShell D hT ha0 hK skShift false).getD t 0 =
      (canonicalDihedralHShell D hT ha0 hK skShift false)[t]'ht2 := by simp [Array.getD, ht2]
  rw [← hG1, ← hG2, canonicalDihedralHShell_getD D hT ha0 hK skShift false htK]
  have hHS := hShell_eq_two_add_sad_of_ears_empty hWF hEars t htK
  rw [hHS.1, hHS.2]
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  let P := cPatch D hT ha0
  have hSzP : P.size = sk.K := (centralPatch_size_eq_shellCount P).trans hK
  let sAt (idx : Nat) : Fin D.m := cRing D hT ha0 hK dpSh ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩
  let s : Fin D.m := sAt t
  have hRingEq : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing
      D hT ha0 hK skShift false ⟨t, htK⟩ = s := by
    dsimp [s, sAt, cRing, dpSh, DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing]
    rw [hDpSh]
    simp only [dihedralShellRing, dihedralShellIdx, Bool.false_eq_true, ↓reduceIte,
      Nat.mod_add_mod, Nat.mod_eq_of_lt htK]
  rw [hRingEq]
  let i : Fin P.size := (dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) dpSh false
    ⟨t, htK⟩).cast hSzP.symm
  have hVi : P.vertex i = s := by
    dsimp [s, sAt, cRing, i]
    congr 1; apply Fin.ext
    dsimp only [dihedralShellIdx, Fin.val_cast]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt htK]
  have hSInt := (Finset.mem_inter.mp (P.vertex_mem i)).1
  rw [hVi] at hSInt
  have hSSh : s ∈ ShellSites D := by
    rw [← hVi]; exact (Finset.mem_inter.mp (P.vertex_mem i)).2
  have hSNb := (mem_interiorSites_iff D s).mp hSInt
  have hFan := clean_outer_fan_structure D hT (canonicalCoreCover D hT ha0) P hClean i
  rw [hVi] at hFan
  set g := fanDegree D s
  set r := (sk.sddEdgeNbrs.getD t #[]).size
  have hDegEq : siteDegree D s = interiorNeighborCount D s + g + 1 := hFan.2.2.2
  suffices hDegVal : siteDegree D s = g + r + 4 by omega
  let deg := siteDegree D s
  obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hSNb (k := deg) rfl
  have hdeg4 : 4 ≤ deg := interior_degree_ge_four D hSInt
  have hdegPos : 0 < deg := by omega
  have hv_inj : Function.Injective v := fun x y hxy =>
    F.injective (by rw [(hcyc x).2, (hcyc y).2, hxy])
  have hstep_dir (j : Fin deg) :
      dirE (F j).val = {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val),
        ((v (finRotate deg j)).val, s)} := by
    unfold dirE
    rw [(hcyc j).2, step_edges D.normalizedCover hSNb (v j), (hcyc j).1]
  have hNextOfDir (j : Fin deg) (f : D.Face) (x y : Fin D.m)
      (hD : dirE f = {(s, x), (x, y), (y, s)}) (hVx : (v j).val = x) :
      (v (finRotate deg j)).val = y := by
    have hSX : (s, x) ∈ dirE f := by rw [hD]; simp
    have hF1 : (s, x) ∈ dirE (F j).val := by rw [hstep_dir j, hVx]; simp
    have hFeq : (F j).val = f := directed_edge_unique D.normalizedCover (F j).val f (s, x) hF1 hSX
    have hYS : (y, s) ∈ dirE (F j).val := by rw [hFeq, hD]; simp
    rw [hstep_dir j] at hYS
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hYS
    rcases hYS with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ((v j).property.1 h2).elim
    · exact ((v (finRotate deg j)).property.1 h2).elim
    · exact h1.symm
  -- Identify `j0` with `v j0 = sPrev` and `v (j0 + 1) = owner a`.
  let sPrev := sAt ((t + sk.K - 1) % sk.K)
  let sNext := sAt ((t + 1) % sk.K)
  let a := supIdx P ((finRotate P.size).symm i)
  let b := supIdx P i
  let iPrev := (finRotate P.size).symm i
  have hiPrevRot : finRotate P.size iPrev = i := (finRotate P.size).apply_symm_apply i
  have hViPrev : P.vertex iPrev = sPrev := by
    dsimp [sPrev, sAt, cRing, iPrev, i]
    congr 1; apply (finRotate P.size).injective
    rw [hiPrevRot]; apply Fin.ext; rw [finRotate_val]
    dsimp only [dihedralShellIdx, Fin.val_cast]
    simp only [Bool.false_eq_true, ↓reduceIte, hSzP, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)]
    exact (mod_pred_succ hKPos htK).symm
  have hViNext : P.vertex (finRotate P.size i) = sNext := by
    dsimp [sNext, sAt, cRing, i]; congr 1; apply Fin.ext
    rw [finRotate_val]; dsimp only [dihedralShellIdx, Fin.val_cast]
    simp only [Bool.false_eq_true, ↓reduceIte, hSzP,
      Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)]
    exact mod_succ_eq
  have hsInPrev : s ∈ (P.outsideFace iPrev).val := by
    rw [P.outside_vertices iPrev, hiPrevRot, hVi]; simp
  let j0 : Fin deg := F.symm ⟨P.outsideFace iPrev, hsInPrev⟩
  have hFj0 : (F j0).val = P.outsideFace iPrev :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hsInPrev⟩)
  have hPrevDir : dirE (P.outsideFace iPrev) =
      {(s, sPrev), (sPrev, D.boundary.owner a), (D.boundary.owner a, s)} := by
    unfold dirE
    have h := outsideFace_directedEdges P iPrev
    rw [hiPrevRot, hVi, hViPrev] at h
    have hOwn : P.support iPrev = D.boundary.owner a := by
      change P.support iPrev = D.boundary.owner (supIdx P iPrev)
      exact (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev).symm
    rw [hOwn] at h; exact h
  have hVj0 : (v j0).val = sPrev ∧ (v (finRotate deg j0)).val = D.boundary.owner a := by
    have hD := hstep_dir j0; rw [hFj0, hPrevDir] at hD
    have hm1 : (s, sPrev) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} : Finset _) := by
      rw [← hD]; simp
    have hm2 : (D.boundary.owner a, s) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} : Finset _) := by
      rw [← hD]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
    refine ⟨?_, ?_⟩
    · rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j0).property.1 h1).elim
      · exact ((v (finRotate deg j0)).property.1 h1).elim
    · rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (hSNb (h1.symm ▸ D.boundary.owner_boundary a)).elim
      · exact ((v (finRotate deg j0)).property.1 h2).elim
      · exact h1.symm
  -- Walk `g` boundary faces from `j0 + 1` to `j0 + 1 + g`.
  have hWalkBnd : ∀ m ≤ g, (v ((finRotate deg)^[m + 1] j0)).val = D.boundary.owner (ownerStep D m a) := by
    intro m hm; induction m with
    | zero =>
      simpa [ownerStep] using hVj0.2
    | succ k ih =>
      have hk := ih (by omega)
      have hDir : dirE (boundaryEdgeFace D (ownerStep D k a)) =
          {(s, D.boundary.owner (ownerStep D k a)),
           (D.boundary.owner (ownerStep D k a), D.boundary.owner (ownerStep D (k + 1) a)),
           (D.boundary.owner (ownerStep D (k + 1) a), s)} := by
        unfold dirE
        have h := boundaryEdgeFace_directedEdges D (ownerStep D k a)
        have hAp := hFan.2.1 k (by omega)
        have hN : D.boundary.next (ownerStep D k a) = ownerStep D (k + 1) a :=
          (Function.iterate_succ_apply' D.boundary.next k a).symm
        rw [hAp, hN] at h; exact h.trans (triple_rot2 _ _ _)
      have hStep := hNextOfDir ((finRotate deg)^[k + 1] j0) _ _ _ hDir hk
      simpa only [← Function.iterate_succ_apply'] using hStep
  -- Step across `outsideFace i` to `sNext`.
  have hCurDir : dirE (P.outsideFace i) =
      {(s, D.boundary.owner b), (D.boundary.owner b, sNext), (sNext, s)} := by
    unfold dirE
    have h := outsideFace_directedEdges P i
    have hOwn : P.support i = D.boundary.owner b := by
      simpa [b] using (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P i).symm
    rw [hVi, hViNext, hOwn] at h; exact h.trans (triple_rot _ _ _)
  have hVg1 : (v ((finRotate deg)^[g + 1] j0)).val = D.boundary.owner b := by
    rw [hWalkBnd g le_rfl]; exact congrArg D.boundary.owner hFan.1
  have hVg2 : (v ((finRotate deg)^[g + 2] j0)).val = sNext := by
    simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hCurDir hVg1
  -- Walk `dssFace t`, `sddFace t (r-1)..0`, `dssFace (t-1)` back to `sPrev`.
  let z (k : Nat) : Fin D.m := (align.deepBij ⟨k % sk.d, Nat.mod_lt _ (by rw [P3.hd]; decide)⟩).val
  have hZDeep (k : Nat) : z k ∈ DeepSites D := (align.deepBij _).property
  have hSAtMod (idx : Nat) :
      cRing D hT ha0 hK (dpShift sk.K 0 skShift false) ⟨(idx + sk.K - 0 % sk.K) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ = sAt idx := by
    dsimp [sAt, dpSh]; rw [hFu0]; congr 1; apply Fin.ext; simp
  have hDssT : dirE (align.dssFace ⟨t, by omega⟩) =
      {(s, sNext), (sNext, z (sk.dssDeep.getD t 0)), (z (sk.dssDeep.getD t 0), s)} := by
    have h := align.hDSS_dir (⟨t, by omega⟩ : Fin sk.Kp)
    have hNMod : (t + 1) % sk.Kp = (t + 1) % sk.K := congrArg ((t + 1) % ·) hKpEq
    dsimp only at h
    rw [hFu0, hNMod, hI2fId t htK, hI2fId ((t + 1) % sk.K) (Nat.mod_lt _ hKPos)] at h
    simp only [hSAtMod] at h
    rw [show sAt t = s from rfl, show sAt ((t + 1) % sk.K) = sNext from rfl] at h
    exact h
  have hDssPrev : dirE (align.dssFace ⟨(t + sk.K - 1) % sk.K, by have := Nat.mod_lt (t + sk.K - 1) hKPos; omega⟩) =
      {(s, z (sk.dssDeep.getD ((t + sk.K - 1) % sk.K) 0)),
       (z (sk.dssDeep.getD ((t + sk.K - 1) % sk.K) 0), sPrev),
       (sPrev, s)} := by
    have h := align.hDSS_dir (⟨(t + sk.K - 1) % sk.K, by have := Nat.mod_lt (t + sk.K - 1) hKPos; omega⟩ : Fin sk.Kp)
    dsimp only at h
    have hPNext : ((t + sk.K - 1) % sk.K + 1) % sk.Kp = t := by
      rw [hKpEq, Nat.mod_add_mod, show t + sk.K - 1 + 1 = t + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt htK]
    rw [hFu0, hPNext, hI2fId ((t + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos), hI2fId t htK] at h
    simp only [hSAtMod] at h
    rw [show sAt t = s from rfl, show sAt ((t + sk.K - 1) % sk.K) = sPrev from rfl] at h
    exact h.trans (triple_rot _ _ _)
  have hVg3 : (v ((finRotate deg)^[g + 3] j0)).val = z (sk.dssDeep.getD t 0) := by
    simpa only [← Function.iterate_succ_apply'] using hNextOfDir _ _ _ _ hDssT hVg2
  have hWalkSdd : ∀ m ≤ r,
      ∃ dm : Nat, (v ((finRotate deg)^[g + 3 + m] j0)).val = z dm ∧
        (if m = 0 then dm = sk.dssDeep.getD t 0
         else dm = ((sk.sddEdgeNbrs.getD t #[]).getD (r - m) default).2.1) := by
    intro m hm; induction m with
    | zero => exact ⟨sk.dssDeep.getD t 0, hVg3, rfl⟩
    | succ k ih =>
      obtain ⟨dk, hVk, hDk⟩ := ih (by omega)
      have hidx : r - (k + 1) < r := by omega
      have hSdd := align.hSDD_dir ⟨t, htK⟩ ⟨r - (k + 1), hidx⟩
      dsimp only at hSdd
      rw [hFu0] at hSdd
      have hSAtT := hSAtMod t
      change dirE (align.sddFace ⟨t, htK⟩ ⟨r - (k + 1), hidx⟩) = _ at hSdd
      have hSdd' : dirE (align.sddFace ⟨t, htK⟩ ⟨r - (k + 1), hidx⟩) =
          let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD t #[]).getD (r - (k + 1)) default
          {(s, z du), (z du, z dv), (z dv, s)} := by
        simpa only [hSAtT] using hSdd
      have hItem := P3.hSddItem t (by omega) (r - (k + 1)) (by rwa [hI2fId t (by omega)])
      rw [hI2fId t (by omega)] at hItem
      have hDuEq : ((sk.sddEdgeNbrs.getD t #[]).getD (r - (k + 1)) default).1 = dk := by
        cases k with
        | zero =>
          have hEnds := P3.hSddEnds t (by omega) (by rw [hI2fId t (by omega)]; exact (DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.arr_ne_emp _).mpr (by omega))
          rw [hI2fId t (by omega)] at hEnds
          simp only [↓reduceIte] at hDk
          rw [Nat.zero_add, hDk]; exact hEnds.2
        | succ k' =>
          have hPrev := hItem.2.2.2.2.1 (by omega)
          have hIdxEq : r - (k' + 1 + 1) + 1 = r - (k' + 1) := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hDk
          rw [hIdxEq] at hPrev; exact hPrev.trans hDk.symm
      rcases hP : (sk.sddEdgeNbrs.getD t #[]).getD (r - (k + 1)) default with ⟨du, dv, _, _, _⟩
      rw [hP] at hSdd' hDuEq; dsimp only at hSdd' hDuEq
      have hStep := hNextOfDir _ _ _ _ hSdd' (hDuEq ▸ hVk)
      refine ⟨dv, ?_, by simp⟩
      have hIdx : g + 3 + (k + 1) = (g + 3 + k).succ := by omega
      rw [hIdx, Function.iterate_succ_apply']; exact hStep
  obtain ⟨dLast, hVLast, hDLast⟩ := hWalkSdd r le_rfl
  have hdLastEq : dLast = sk.dssDeep.getD ((t + sk.K - 1) % sk.K) 0 := by
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hDLast
      have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD t 0) #[]).isEmpty = true := by
        rw [hI2fId t (by omega)]
        exact Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero hr0)
      have hE := P3.hSddEmpty t (by omega) hEmp
      rw [hKpEq] at hE; exact hDLast.trans hE.symm
    · simp only [hr0, ↓reduceIte, Nat.sub_self] at hDLast
      have hEnds := P3.hSddEnds t (by omega) (by rw [hI2fId t (by omega)]; exact (DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.arr_ne_emp _).mpr (by omega))
      rw [hI2fId t (by omega), hKpEq] at hEnds
      exact hDLast.trans hEnds.1
  have hVEnd : (v ((finRotate deg)^[g + r + 4] j0)).val = sPrev := by
    have hStep := hNextOfDir _ _ _ _ hDssPrev (hdLastEq ▸ hVLast)
    have hEq : g + 3 + r + 1 = g + r + 4 := by omega
    rw [← hEq]; simpa only [← Function.iterate_succ_apply'] using hStep
  have hNotPrev : ∀ m, 1 ≤ m → m < g + r + 4 → (v ((finRotate deg)^[m] j0)).val ≠ sPrev := by
    intro m hm1 hm2
    have hSPSh : sPrev ∈ ShellSites D := by dsimp [sPrev, sAt, cRing]; exact (Finset.mem_inter.mp (P.vertex_mem _)).2
    by_cases hBnd : m ≤ g + 1
    · have hB := hWalkBnd (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hB; rw [hB]
      exact fun he => Finset.disjoint_left.mp (disjoint_boundary_shell D) (he ▸ D.boundary.owner_boundary _) hSPSh
    · by_cases hSN : m = g + 2
      · rw [hSN, hVg2]; intro he
        have hA : (t + 1) % sk.K = (t + sk.K - 1) % sk.K := by
          simpa only [Nat.mod_mod] using congrArg Fin.val (cRing_inj hK dpSh he)
        by_cases c : t + 1 < sk.K
        · rw [Nat.mod_eq_of_lt c] at hA
          by_cases c0 : t = 0
          · subst c0; simp only [Nat.zero_add] at hA; rw [Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)] at hA; omega
          · rw [show t + sk.K - 1 = (t - 1) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hA; omega
        · have htLast : t + 1 = sk.K := by omega
          rw [htLast, Nat.mod_self, show t + sk.K - 1 = (t - 1) + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hA; omega
      · obtain ⟨dm, hDm, _⟩ := hWalkSdd (m - (g + 3)) (by omega)
        rw [show g + 3 + (m - (g + 3)) = m by omega] at hDm; rw [hDm]
        exact fun he => Finset.disjoint_left.mp (disjoint_shell_deep D) hSPSh (he ▸ hZDeep dm)
  have hModEq : (j0.val + (g + r + 4)) % deg = j0.val := by
    have hFin : (finRotate deg)^[g + r + 4] j0 = j0 := hv_inj (Subtype.ext (hVEnd.trans hVj0.1.symm))
    have := congrArg Fin.val hFin; rwa [finRotate_iter_val hdegPos] at this
  have hGe : g + r + 4 ≤ deg := by
    by_contra hlt; push Not at hlt
    exact hNotPrev deg (by omega) hlt (by
      have hFin : (finRotate deg)^[deg] j0 = j0 := Fin.ext (by rw [finRotate_iter_val hdegPos, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt])
      rw [hFin, hVj0.1])
  have hLe : deg ≤ g + r + 4 := by
    have hMod0 : (g + r + 4) % deg = 0 := by
      have hq : (j0.val + (g + r + 4) % deg) % deg = j0.val := by
        simpa [Nat.add_mod_mod] using hModEq
      have hJ := j0.isLt
      have hR := Nat.mod_lt (g + r + 4) hdegPos
      by_cases c : j0.val + (g + r + 4) % deg < deg
      · rw [Nat.mod_eq_of_lt c] at hq; omega
      · rw [show j0.val + (g + r + 4) % deg = (j0.val + (g + r + 4) % deg - deg) + deg by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hq; omega
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hMod0)
  exact le_antisymm hLe hGe

/-! ### Section 3: Unconditional `B ≤ 18, e1 = 1, q0 = 0` `hCoreLe` & `hNoOrd00` (`md[78, 136]`) -/

/-- For any `m = 30, B ≤ 18, e1 = 1, q0 = 0` cover, the single-ear cut vertex satisfies
`fanDegree D sCut ≤ 3`, so its excised effective fan degree `fanDegree D sCut + 1 ≤ 4`. -/
theorem singleEar_sCut_fanDegree_le_three_of_B_le_18 (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB18 : D.B ≤ 18)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) :
    let P := cPatch D hT ha0
    let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P
      (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)
    fanDegree D cd.sCut ≤ 3 := by
  intro P cd
  by_contra hGt; push Not at hGt
  have hMax := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
  have hGR : gReqByB D.B ≤ 4 := by unfold gReqByB; split_ifs <;> omega
  have hSCutLe : fanDegree D cd.sCut ≤ 4 :=
    (Finset.le_sup (f := fanDegree D) cd.sCut_shell).trans (hMax.trans hGR)
  have hEq4 : fanDegree D cd.sCut = 4 := by omega
  obtain ⟨iCut, hiCut, _⟩ :=
    DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.exists_unique_rimIdx P cd.sCut_shell
  have hFan := singleEar_outer_fan_structure D P cd iCut
  rw [hiCut] at hFan
  obtain ⟨_, _, hStep6, _, _⟩ := hFan.2.2 rfl
  simp only [hEq4, ↓reduceIte] at hStep6
  set a := supIdx P ((finRotate P.size).symm iCut)
  set b := supIdx P iCut
  have h7 := seven_le_boundary D
  have haAdj : VoronoiAdjacent D.center cd.sCut (D.boundary.owner a) := by
    let iPrev := (finRotate P.size).symm iCut
    have hOwn : P.support iPrev = D.boundary.owner a := by
      change P.support iPrev = D.boundary.owner (supIdx P iPrev)
      exact (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev).symm
    have hMem1 : cd.sCut ∈ (P.outsideFace iPrev).val := by
      rw [P.outside_vertices iPrev, (finRotate P.size).apply_symm_apply iCut, hiCut]; simp
    have hMem2 : D.boundary.owner a ∈ (P.outsideFace iPrev).val := by
      rw [P.outside_vertices iPrev, hOwn]; simp
    exact adjacent_of_face D _ (fun he => (mem_interiorSites_iff D cd.sCut).mp (ShellSites_subset_interior D cd.sCut_shell) (he ▸ D.boundary.owner_boundary a)) hMem1 hMem2
  have hbAdj : VoronoiAdjacent D.center cd.sCut (D.boundary.owner (ownerStep D 6 a)) := by
    rw [hStep6]
    have hOwn : P.support iCut = D.boundary.owner b := by
      simpa [b] using (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iCut).symm
    have hMem1 : cd.sCut ∈ (P.outsideFace iCut).val := by rw [P.outside_vertices iCut, hiCut]; simp
    have hMem2 : D.boundary.owner b ∈ (P.outsideFace iCut).val := by rw [P.outside_vertices iCut, hOwn]; simp
    exact adjacent_of_face D _ (fun he => (mem_interiorSites_iff D cd.sCut).mp (ShellSites_subset_interior D cd.sCut_shell) (he ▸ D.boundary.owner_boundary b)) hMem1 hMem2
  have hShort := chainPolarSpan_lt_two_arcsin_two_div_M0 D hT (L := 6) (by decide) (by decide) haAdj hbAdj
  exact angle_dlen4_two_edge_cap_excluded D hT (L := 6) (by decide) (by omega) haAdj hbAdj hShort (by omega)

/-- Every entry of `excisedEarWord` is `≤ 4` for `m = 30, B ≤ 18, e1 = 1, q0 = 0`
whenever `tCut` corresponds to `cd.sCut`. -/
theorem excisedEarWord_le_four_of_B_le_18 (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB18 : D.B ≤ 18)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    {K : Nat} (hK : shellCount D = K) (dpSh : Nat) {tCut : Nat} (htCut : tCut < K)
    (hSCut : cRing D hT ha0 hK dpSh ⟨tCut, htCut⟩ =
      (extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0)
        (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)).sCut) :
    ∀ t < K,
      (excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh false) tCut).getD t 0 ≤ 4 := by
  intro t ht
  have hLen : (canonicalDihedralWord D hT ha0 hK dpSh false).length = K :=
    canonicalDihedralWord_length D hT ha0 hK dpSh false
  rw [excisedEarWord_getD (by omega), canonicalDihedralWord_getD D hT ha0 hK dpSh false ht]
  by_cases hc : t = tCut
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
    change fanDegree D (cRing D hT ha0 hK dpSh ⟨t, ht⟩) + 1 ≤ 4
    rw [hSCut]
    have hLe3 := singleEar_sCut_fanDegree_le_three_of_B_le_18 D hT ha0 hm30 hB18 he1 hq0
    omega
  · simp only [beq_false_of_ne hc]
    have hMax := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
    have hGR : gReqByB D.B ≤ 4 := by unfold gReqByB; split_ifs <;> omega
    have hSh : dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin K => shellRing (cPatch D hT ha0) (s.cast hK.symm)) dpSh false ⟨t, ht⟩ ∈ ShellSites D :=
      (Finset.mem_inter.mp ((cPatch D hT ha0).vertex_mem _)).2
    exact (Finset.le_sup (f := fanDegree D) hSh).trans (hMax.trans hGR)

/-- Unconditional `hNoOrd00` for `m = 30, e1 = 1, q0 = 0` (`md[78, 136]`):
any `00` pair on `excisedEarWord` with `hShell = 3` forces two adjacent non-`sCut`
degree-`4` shell sites whose incident faces all lie in `innerFaces D`, contradicting
`excisedEar_noOrd00_pair_excluded`. -/
theorem excisedEar_noOrd00_of_cover (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true)
    (hEars : sk.ears.isEmpty = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D hT ha0 sk modeId hK skShift hWF
      kEar hEar word tCut rCut cutPos)
    (hWordEq : ∀ t (ht : t < sk.K),
      word.getD t 0 =
        fanDegree D (cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ⟨t, ht⟩) +
          if t = tCut then 1 else 0) :
    ¬ ∃ t < sk.K,
      word.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk modeId + t) % sk.K) 0 = 3 ∧
      word.getD ((t + 1) % sk.K) 0 = 0 ∧
      sk.hShell.getD ((earFu0 sk modeId + (t + 1) % sk.K) % sk.K) 0 = 3 := by
  classical
  rintro ⟨t, ht, hw1, hh1, hw2, hh2⟩
  let P3 := skel301D3Props_of_wf hWF
  have hK4 : 4 ≤ sk.K := P3.hK
  have hKPos : 0 < sk.K := by omega
  have hFu0 : earFu0 sk modeId = 0 := earFu0_eq_zero_of_ears_empty modeId hEars
  rw [hFu0, Nat.zero_add, Nat.mod_eq_of_lt ht] at hh1
  rw [hFu0, Nat.zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] at hh2
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  let P := cPatch D hT ha0
  let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P
    (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)
  have hProp (q : Nat) (hq : q < sk.K) (hwq : word.getD q 0 = 0) (hhq : sk.hShell.getD q 0 = 3) :
      let u := cRing D hT ha0 hK dpSh ⟨q, hq⟩
      u ∈ ShellSites D ∧ (neighbors D.center u).card = 4 ∧
      (∀ f : D.Face, u ∈ f.val → f ∈ innerFaces D) := by
    intro u
    have hW := hWordEq q hq; rw [hwq] at hW
    have hNeCut : q ≠ tCut := by
      intro hc; simp only [hc, ↓reduceIte] at hW; omega
    have hFan0 : fanDegree D u = 0 := by
      simp only [hNeCut, ↓reduceIte, Nat.add_zero] at hW
      exact hW.symm
    have hSzP : P.size = sk.K := (centralPatch_size_eq_shellCount P).trans hK
    let iq : Fin P.size := (dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) dpSh false ⟨q, hq⟩).cast hSzP.symm
    have hViq : P.vertex iq = u := cPatch_vertex_eq_cRing hK dpSh ⟨q, hq⟩
    have huSh : u ∈ ShellSites D := cRing_mem_shell hK dpSh ⟨q, hq⟩
    have hF := singleEar_outer_fan_structure D P cd iq
    rw [hViq] at hF
    have hHS := hShell_eq_two_add_sad_of_ears_empty hWF hEars q hq
    have _ : (sk.sddEdgeNbrs.getD q #[]).size = 0 := by omega
    have huNeCut : u ≠ cd.sCut := by
      intro hEq
      have hTcutLt : tCut < sk.K := align.hTcutLt
      have hTC := align.hFanDir ⟨tCut, hTcutLt⟩ rCut align.hRcutLt
      have hDirBack := hTC.2.2; simp only [true_and, Nat.lt_irrefl, ↓reduceIte] at hDirBack
      have hPrevEq := hTC.1 ⟨rfl, rfl⟩
      simp only [true_and, Nat.lt_irrefl, ↓reduceIte] at hPrevEq
      rw [hPrevEq] at hDirBack
      have hInCut : cRing D hT ha0 hK dpSh ⟨tCut, hTcutLt⟩ ∈ align.chordFace.val := by
        have hM := (Finset.ext_iff.mp hDirBack _).mpr (Finset.mem_insert_self _ _)
        unfold dirE at hM
        obtain ⟨_, _, h1, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover align.chordFace hM
        exact h1
      have hKe : cd.kEar = kEar := by
        have h1 := cd.ooo_eq; rw [align.hOOO] at h1
        have hm : kEar ∈ ({boundaryPrev D cd.kEar, cd.kEar} : Finset _) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        refine hm.elim (fun h => (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D hEar ?_).elim) (·.symm)
        have hnp : D.boundary.next (boundaryPrev D cd.kEar) = cd.kEar :=
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D cd.kEar
        rw [h, hnp]; exact cd.isSingle.1
      have hFBackEq : align.chordFace = cd.fBack := by
        have hM1 : (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ∈ dirE align.chordFace := by
          rw [hDirBack]; simp
        have h2 : ownerStep D 2 (ownerPrev D kEar) = D.boundary.next kEar := by
          rw [show (2 : Nat) = 1 + 1 by rfl, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_add]
          have hnp : D.boundary.next (ownerPrev D kEar) = kEar := by
            rw [← boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kEar
          have s1 : ownerStep D 1 (ownerPrev D kEar) = kEar := Fin.ext (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val]; exact congrArg Fin.val hnp)
          rw [s1]; exact Fin.ext (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val]; rfl)
        rw [h2] at hM1
        have hM2 : (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (D.boundary.next kEar)) ∈ dirE cd.fBack := by
          unfold dirE; rw [cd.fBack_dir, cd.kPrev_eq, cd.kNext_eq, hKe]; simp
        exact directed_edge_unique D.normalizedCover align.chordFace cd.fBack _ hM1 hM2
      rw [hFBackEq, cd.fBack_val] at hInCut
      simp only [Finset.mem_insert, Finset.mem_singleton] at hInCut
      have hShT : cRing D hT ha0 hK dpSh ⟨tCut, hTcutLt⟩ ∈ ShellSites D :=
        cRing_mem_shell hK dpSh ⟨tCut, hTcutLt⟩
      have hSctEq : cRing D hT ha0 hK dpSh ⟨tCut, hTcutLt⟩ = cd.sCut := by
        rcases hInCut with h | h | h
        · exact absurd (h ▸ D.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hShT)
        · exact absurd (h ▸ D.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hShT)
        · exact h
      exact hNeCut (congrArg Fin.val (cRing_inj hK dpSh (hEq.trans hSctEq.symm)))
    have hSiteDeg : siteDegree D u = interiorNeighborCount D u + 1 := by
      have := hF.1; simp only [huNeCut, ↓reduceIte, hFan0, Nat.add_zero] at this; exact this
    have hBndCard : (neighbors D.center u ∩ BoundarySites D).card = 1 := by
      have hU : neighbors D.center u = (neighbors D.center u ∩ D.interiorSites) ∪ (neighbors D.center u ∩ BoundarySites D) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => if hb : x ∈ BoundarySites D then Or.inr ⟨hx, hb⟩ else Or.inl ⟨hx, (mem_interiorSites_iff D x).mpr hb⟩, fun h => h.elim (·.1) (·.1)⟩
      have hDisj : Disjoint (neighbors D.center u ∩ D.interiorSites) (neighbors D.center u ∩ BoundarySites D) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_interiorSites_iff D x).mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hCard : (neighbors D.center u).card = interiorNeighborCount D u + (neighbors D.center u ∩ BoundarySites D).card := by
        change (neighbors D.center u).card = (neighbors D.center u ∩ D.interiorSites).card + (neighbors D.center u ∩ BoundarySites D).card
        conv_lhs => rw [hU]
        exact Finset.card_union_of_disjoint hDisj
      change (neighbors D.center u).card = interiorNeighborCount D u + 1 at hSiteDeg; omega
    have hIn : ∀ f : D.Face, u ∈ f.val → f ∈ innerFaces D := fun f hf => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hSub : f.val ∩ BoundarySites D ⊆ neighbors D.center u ∩ BoundarySites D := fun x hx =>
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D f
          (fun he => Finset.disjoint_left.mp (disjoint_boundary_shell D) (he ▸ (Finset.mem_inter.mp hx).2) huSh)
          hf (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
      exact (Finset.card_le_card hSub).trans hBndCard.le
    -- Prove `interiorNeighborCount D u = 3` (since `siteDegree D u ≥ 4`, and by `hFan` + `align` `hSdd0 = 0`).
    have hDeg4 : (neighbors D.center u).card = 4 := by
      have hGe4 : 4 ≤ (neighbors D.center u).card := interior_degree_ge_four D (ShellSites_subset_interior D huSh)
      have hDegLe4 : (neighbors D.center u).card ≤ 4 := by
        have hI2fId : ∀ k < sk.K, sk.i2f.getD k 0 = k := by
          have hLt := P3.hI2fLt; have hMono := P3.hI2fMono
          have hKpEq : sk.Kp = sk.K := by
            have := P3.hKpAdd; rw [array_size_zero_of_isEmpty hEars] at this; omega
          have hGe : ∀ k < sk.Kp, k ≤ sk.i2f.getD k 0 := fun k hk => by
            induction k with | zero => exact Nat.zero_le _ | succ m ih => have := ih (by omega); have := hMono m (m+1) (by omega) hk; omega
          have hLe : ∀ d k, k + d < sk.Kp → sk.i2f.getD k 0 + d < sk.K := fun d => by
            induction d with
            | zero => intro k hk; simpa using hLt k hk
            | succ m ih => intro k hk; have := ih (k+1) (by omega); have := hMono k (k+1) (by omega) (by omega); omega
          intro k hk; have := hGe k (by omega); have := hLe (sk.Kp - 1 - k) k (by omega); omega
        have hKpEq : sk.Kp = sk.K := by
          have := P3.hKpAdd; rw [array_size_zero_of_isEmpty hEars] at this; omega
        have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD q 0) #[]).isEmpty = true := by
          rw [hI2fId q hq]; exact Array.isEmpty_iff.mpr (by
            have h0 : (sk.sddEdgeNbrs.getD q #[]).size = 0 := by omega
            exact Array.eq_empty_of_size_eq_zero h0)
        have hZEq := P3.hSddEmpty q (by omega) hEmp; rw [hKpEq] at hZEq
        have hUNb := (mem_interiorSites_iff D u).mp (ShellSites_subset_interior D huSh)
        let degU := siteDegree D u
        obtain ⟨vU, FU, hcycU⟩ := exists_cycle D.normalizedCover hUNb (k := degU) rfl
        have hstepU (j : Fin degU) : dirE (FU j).val = {(u, (vU j).val), ((vU j).val, (vU (finRotate degU j)).val), ((vU (finRotate degU j)).val, u)} := by
          unfold dirE; rw [(hcycU j).2, step_edges D.normalizedCover hUNb (vU j), (hcycU j).1]
        have hNxtU (j : Fin degU) (f : D.Face) (x y : Fin D.m) (hD : dirE f = {(u, x), (x, y), (y, u)}) (hVx : (vU j).val = x) :
            (vU (finRotate degU j)).val = y := by
          have hF1 : (u, x) ∈ dirE (FU j).val := by rw [hstepU j, hVx]; simp
          have hF2 : (u, x) ∈ dirE f := by rw [hD]; simp
          have hFeq : (FU j).val = f := directed_edge_unique D.normalizedCover (FU j).val f (u, x) hF1 hF2
          have hYS : (y, u) ∈ dirE (FU j).val := by rw [hFeq, hD]; simp
          rw [hstepU j] at hYS; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hYS
          rcases hYS with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ((vU j).property.1 h2).elim
          · exact ((vU (finRotate degU j)).property.1 h2).elim
          · exact h1.symm
        let uPrev := cRing D hT ha0 hK dpSh ⟨(q + sk.K - 1) % sk.K, Nat.mod_lt _ hKPos⟩
        let uNext := cRing D hT ha0 hK dpSh ⟨(q + 1) % sk.K, Nat.mod_lt _ hKPos⟩
        let aQ := supIdx P ((finRotate P.size).symm iq)
        let bQ := supIdx P iq
        have hAB : aQ = bQ := by
          have h1 := (hF.2.1 huNeCut).1
          simp only [huNeCut, ↓reduceIte, hFan0, Nat.add_zero, ownerStep] at h1; exact h1
        have hSAtMod (idx : Nat) : cRing D hT ha0 hK (dpShift sk.K 0 skShift false) ⟨(idx + sk.K - 0 % sk.K) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ = cRing D hT ha0 hK dpSh ⟨idx % sk.K, Nat.mod_lt _ hKPos⟩ := by
          dsimp [dpSh]; rw [hFu0]; congr 1; apply Fin.ext; simp
        let zQ : Fin D.m := (align.deepBij ⟨sk.dssDeep.getD q 0 % sk.d, Nat.mod_lt _ (by rw [P3.hd]; decide)⟩).val
        have hPrevF : P.vertex ((finRotate P.size).symm iq) = uPrev := by
          dsimp [uPrev, cRing, iq]; congr 1; apply (finRotate P.size).injective
          rw [(finRotate P.size).apply_symm_apply]; apply Fin.ext; rw [finRotate_val]
          dsimp only [dihedralShellIdx, Fin.val_cast]
          simp only [Bool.false_eq_true, ↓reduceIte, hSzP]
          exact (mod_pred_succ hKPos hq).symm
        have hNextF : P.vertex (finRotate P.size iq) = uNext := by
          dsimp [uNext, cRing, iq]; congr 1; apply Fin.ext; rw [finRotate_val]
          dsimp only [dihedralShellIdx, Fin.val_cast]
          simp only [Bool.false_eq_true, ↓reduceIte, hSzP]
          exact mod_succ_eq
        have hsInPrevQ : u ∈ (P.outsideFace ((finRotate P.size).symm iq)).val := by
          rw [P.outside_vertices, (finRotate P.size).apply_symm_apply, hViq]; simp
        let j0Q : Fin degU := FU.symm ⟨P.outsideFace ((finRotate P.size).symm iq), hsInPrevQ⟩
        have hFj0Q : (FU j0Q).val = P.outsideFace ((finRotate P.size).symm iq) :=
          congrArg Subtype.val (FU.apply_symm_apply ⟨P.outsideFace ((finRotate P.size).symm iq), hsInPrevQ⟩)
        have hPDirQ : dirE (P.outsideFace ((finRotate P.size).symm iq)) =
            {(u, uPrev), (uPrev, D.boundary.owner aQ), (D.boundary.owner aQ, u)} := by
          unfold dirE
          have h := outsideFace_directedEdges P ((finRotate P.size).symm iq)
          have hOwn : P.support ((finRotate P.size).symm iq) = D.boundary.owner aQ := by
            simpa [aQ] using (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P ((finRotate P.size).symm iq)).symm
          rw [(finRotate P.size).apply_symm_apply, hViq, hPrevF, hOwn] at h
          exact h
        have hV0Q : (vU j0Q).val = uPrev ∧ (vU (finRotate degU j0Q)).val = D.boundary.owner aQ := by
          have hD := hstepU j0Q; rw [hFj0Q, hPDirQ] at hD
          have hm1 : (u, uPrev) ∈ ({(u, (vU j0Q).val), ((vU j0Q).val, (vU (finRotate degU j0Q)).val), ((vU (finRotate degU j0Q)).val, u)} : Finset _) := by rw [← hD]; simp
          have hm2 : (D.boundary.owner aQ, u) ∈ ({(u, (vU j0Q).val), ((vU j0Q).val, (vU (finRotate degU j0Q)).val), ((vU (finRotate degU j0Q)).val, u)} : Finset _) := by rw [← hD]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
          refine ⟨?_, ?_⟩
          · rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h.symm
            · exact ((vU j0Q).property.1 h1).elim
            · exact ((vU (finRotate degU j0Q)).property.1 h1).elim
          · rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (hUNb (h1.symm ▸ D.boundary.owner_boundary aQ)).elim
            · exact ((vU (finRotate degU j0Q)).property.1 h2).elim
            · exact h1.symm
        have hCDirQ : dirE (P.outsideFace iq) = {(u, D.boundary.owner aQ), (D.boundary.owner aQ, uNext), (uNext, u)} := by
          unfold dirE
          have h := outsideFace_directedEdges P iq
          have hOwn : P.support iq = D.boundary.owner aQ := by
            rw [hAB]; simpa [bQ] using (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iq).symm
          rw [hViq, hNextF, hOwn] at h; exact h.trans (triple_rot _ _ _)
        have hDss1 : dirE (align.dssFace ⟨q, by omega⟩) = {(u, uNext), (uNext, zQ), (zQ, u)} := by
          have h := align.hDSS_dir (⟨q, by omega⟩ : Fin sk.Kp)
          have hNMod : (q + 1) % sk.Kp = (q + 1) % sk.K := congrArg ((q + 1) % ·) hKpEq
          dsimp only at h
          rw [hFu0, hNMod, hI2fId q hq, hI2fId ((q + 1) % sk.K) (Nat.mod_lt _ hKPos)] at h
          simp only [hSAtMod] at h
          rw [show cRing D hT ha0 hK dpSh ⟨q % sk.K, _⟩ = u from cRing_cast_mod hK dpSh _ hq (Nat.mod_eq_of_lt hq)] at h
          rw [show cRing D hT ha0 hK dpSh ⟨(q + 1) % sk.K % sk.K, _⟩ = uNext from cRing_cast_mod hK dpSh _ (Nat.mod_lt _ hKPos) (Nat.mod_mod _ _)] at h
          exact h
        have hDss2 : dirE (align.dssFace ⟨(q + sk.K - 1) % sk.K, by have := Nat.mod_lt (q + sk.K - 1) hKPos; omega⟩) = {(u, zQ), (zQ, uPrev), (uPrev, u)} := by
          have h := align.hDSS_dir (⟨(q + sk.K - 1) % sk.K, by have := Nat.mod_lt (q + sk.K - 1) hKPos; omega⟩ : Fin sk.Kp)
          dsimp only at h
          have hPN : ((q + sk.K - 1) % sk.K + 1) % sk.Kp = q := by
            rw [hKpEq, Nat.mod_add_mod, show q + sk.K - 1 + 1 = q + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
          rw [hFu0, hPN, hI2fId ((q + sk.K - 1) % sk.K) (Nat.mod_lt _ hKPos), hI2fId q hq, hZEq] at h
          simp only [hSAtMod] at h
          rw [show cRing D hT ha0 hK dpSh ⟨q % sk.K, _⟩ = u from cRing_cast_mod hK dpSh _ hq (Nat.mod_eq_of_lt hq)] at h
          rw [show cRing D hT ha0 hK dpSh ⟨(q + sk.K - 1) % sk.K % sk.K, _⟩ = uPrev from cRing_cast_mod hK dpSh _ (Nat.mod_lt _ hKPos) (Nat.mod_mod _ _)] at h
          exact h.trans (triple_rot _ _ _)
        have hV2Q : (vU ((finRotate degU)^[2] j0Q)).val = uNext :=
          hNxtU _ _ _ _ hCDirQ hV0Q.2
        have hV3Q : (vU ((finRotate degU)^[3] j0Q)).val = zQ :=
          hNxtU _ _ _ _ hDss1 hV2Q
        have hV4Q : (vU ((finRotate degU)^[4] j0Q)).val = uPrev :=
          hNxtU _ _ _ _ hDss2 hV3Q
        have hInjU : Function.Injective vU := fun x y hxy => FU.injective (by rw [(hcycU x).2, (hcycU y).2, hxy])
        have hFin4 : (finRotate degU)^[4] j0Q = j0Q := hInjU (Subtype.ext (hV4Q.trans hV0Q.1.symm))
        have hM4 : (j0Q.val + 4) % degU = j0Q.val := by
          have := congrArg Fin.val hFin4; rwa [finRotate_iter_val (by omega : 0 < degU)] at this
        have hDegLe4' : degU ≤ 4 := by
          by_contra hgt; push Not at hgt
          have hJ := j0Q.isLt
          by_cases c : j0Q.val + 4 < degU
          · rw [Nat.mod_eq_of_lt c] at hM4; omega
          · rw [show j0Q.val + 4 = (j0Q.val + 4 - degU) + degU by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hM4; omega
        exact hDegLe4'
      exact le_antisymm hDegLe4 hGe4
    exact ⟨huSh, hDeg4, hIn⟩
  have h1 := hProp t ht hw1 hh1
  have h2 := hProp ((t + 1) % sk.K) (Nat.mod_lt _ hKPos) hw2 hh2
  let u := cRing D hT ha0 hK dpSh ⟨t, ht⟩
  let v := cRing D hT ha0 hK dpSh ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩
  have hAdj : VoronoiAdjacent D.center u v := by
    let it : Fin (cPatch D hT ha0).size := (dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) dpSh false ⟨t, ht⟩).cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm
    have hNext : finRotate (cPatch D hT ha0).size it = (dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) dpSh false ⟨(t + 1) % sk.K, Nat.mod_lt _ hKPos⟩).cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm := by
      apply Fin.ext; rw [finRotate_val]; dsimp only [it, dihedralShellIdx, Fin.val_cast]
      simp only [Bool.false_eq_true, ↓reduceIte,
        (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK]
      exact mod_succ_eq
    obtain ⟨_, _, ha1, ha2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (hNext ▸ (cPatch D hT ha0).inside_edge it)
    exact adjacent_of_face D _ hne ha1 ha2
  exact excisedEar_noOrd00_pair_excluded D hT hm30 he1 hq0 h1.1 h2.1 hAdj h1.2.1 h2.2.1 h1.2.2 h2.2.2

/-- Direct `excisedEar` closure parameterized by `cutPos:= e1EdgeIdx (cert.B - 1) word tCut rCut`
(matching `PartitionTree.CoverIso.skel301ExcisedMatch_of_cover` identically, bypassing the upstream
`excisedCutPos` shift in `CyclicDP.TreeWiring.cyclicDP_bundle_final_closed`). -/
theorem cyclicDP_excisedEar_e1EdgeIdx_closed
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (_he1 : singleEarCount D = 1) (_hq0 : quadCapCount D = 0)
    (idx : Nat) (hIdx : idx < cyclicDPAllPayloads.size)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[idx]'hIdx).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hE1Eq1 : cert.e1Flag = 1) (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hB : D.B = cert.B)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (skShift : Nat)
    (hWF : checkSkel301D3WF (cert.skels.getD skIdx default) cert.modeId = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D hT ha0 (cert.skels.getD skIdx default)
      cert.modeId hK skShift hWF kEar hEar word tCut rCut cutPos)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K, word.getD t 0 ≤ cert.gmc)
    (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt)
    (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let i := (earFu0 sk cert.modeId + t) % sk.K
      ∀ lo hi, cert.gBounds.find? (fun (j, _, _) => j == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi)
    (hNoOrd00 : cert.noOrd00 ≠ 0 →
      let sk := cert.skels.getD skIdx default
      ¬ ∃ t < sk.K,
        word.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
        word.getD ((t + 1) % sk.K) 0 = 0 ∧
        sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3) :
    False := by
  have hSound := DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
  have hNative := extract_cyclicDP_bundle cyclicDP_allPayloads_native_ok idx hIdx rfl
  obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
    native_checkK301FullFromPayload_raw_sound_ex hSound hNative
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hReady := k3ShardGuards_concrete.cyclicDP_ready_at idx hIdx rfl hDec hCert
  have hWfSk := (checkCyclicDPBundleReady_sound hReady hSkLt).1
  let c1 : K301FullCert := { cert with e1Flag := 1 }
  have hc1 : c1 = cert := by cases cert; dsimp only at hE1Eq1; simp [c1, hE1Eq1]
  have hValid1 : K301BundleValid c1 := hc1.symm ▸ hValid
  have hWfSk1 : skel301WellFormed c1 (c1.skels.getD skIdx default) = true := hc1.symm ▸ hWfSk
  have hRawEx1 : ∀ {si : Nat}, si < c1.skels.size →
      ∃ (i : Fin c1.items.size),
        c1.items[i].skIdx = si ∧
        c1.items[i].mid < c1.mothers.size ∧
        Nonempty (K301ItemRawWitnessEx c1 (c1.skels.getD si default)
          (c1.mothers.getD c1.items[i].mid default) c1.items[i]) := by
    have hCast : ∀ (a b : K301FullCert), a = b →
        (∀ {si : Nat}, si < b.skels.size →
          ∃ (i : Fin b.items.size), b.items[i].skIdx = si ∧ b.items[i].mid < b.mothers.size ∧
            Nonempty (K301ItemRawWitnessEx b (b.skels.getD si default)
              (b.mothers.getD b.items[i].mid default) b.items[i])) →
        (∀ {si : Nat}, si < a.skels.size →
          ∃ (i : Fin a.items.size), a.items[i].skIdx = si ∧ a.items[i].mid < a.mothers.size ∧
            Nonempty (K301ItemRawWitnessEx a (a.skels.getD si default)
              (a.mothers.getD a.items[i].mid default) a.items[i])) := by
      intro a b h; subst h; exact id
    intro si hsi
    exact hCast c1 cert hc1 (fun h => hRawEx h) hsi
  obtain ⟨i, _, _, ⟨rw1⟩⟩ := hRawEx1 hSkLt
  set sk := c1.skels.getD skIdx default
  set mt := c1.mothers.getD c1.items[i].mid default
  set it := c1.items[i]
  set res := buildItem301RawGraph c1 sk rw1.raw.tb
  set rawCert := mkItem301RawCert c1 sk mt it res.1 res.2.1 rw1.raw.faceBounds rw1.raw.bndBounds
  have hChkRaw : checkFixedSkeletonDP rawCert = true := rw1.raw.hCheckRaw hWfSk1
  have hSchema : checkDPSchemaMode rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
  have hRawK : rawCert.K = sk.K := rfl
  have hRawFilt : rawCert.filter = mkItem301Filter c1 sk := rfl
  have hE1Ne1 : c1.e1Flag ≠ 0 := by change (1 : Nat) ≠ 0; decide
  have h7 := seven_le_boundary D
  let B0 := D.B - 1
  have hB03 : 3 ≤ B0 := by omega
  have hWLen : word.length = sk.K := align.hWLen
  have hWSum : word.sum = B0 := align.hWSum
  have hCutLt : cutPos < B0 := by rw [align.hCutEq]; exact Nat.mod_lt _ (by omega)
  have hFilt := wordMatchesDPFilter_k301_excisedEar hValid1 hE1Ne1
    hWLen (by rw [← hB]; exact hWSum) hCoreLe hTipBounds hGBounds hNoOrd00
  let stepCnt := (List.range sk.K).map fun t => stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % sk.K) 0)
  have hSecLen : stepCnt.length = sk.K := by simp [stepCnt]
  have hSecSum : stepCnt.sum = B0 := by
    rw [step_edge_sum_eq (by have := (skel301D3Props_of_wf hWF).hK; omega) word hWLen, hWSum]
  have hStepCnt : ∀ t < sk.K, stepCnt.getD t 0 =
      befEdgeCount (k301LocalAt word t).1 + aftEdgeCount (k301LocalAt word ((t + 1) % sk.K)).1 :=
    fun t ht => by simp [stepCnt, List.getD, ht, k301LocalAt_fst, stepBndEdgeCount]
  let tr := buildE1MoveTrace sk.K c1.psiMode B0 cutPos word hB03 hCutLt hPsi
    stepCnt hSecLen hSecSum hStepCnt
  let match301 := skel301ExcisedMatch_of_cover D hT ha0 sk c1.modeId c1.psiMode hPsi
    hK skShift hWF kEar hEar word tCut rCut cutPos align
  obtain ⟨termSpec, hComp, hTel⟩ := cyclicDP_telescoping_auto_excisedEar D hT ha0
    hValid1 hE1Ne1 hWfSk1 hK hEar hWLen (by omega)
    ⟨B0, cutPos, stepCnt, rfl⟩ tr rw1 hFilt match301
  have hE1True : rawCert.filter.e1Flag = true := by
    simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hE1Ne1]
  let dpSh := dpShift sk.K (earFu0 sk c1.modeId) skShift false
  let w := k301_cycle_witness_of_online_complete_e1 D rawCert hFilterK hK3
    hE1True dpSh false word hWLen (by omega) B0 cutPos
    hB03 hCutLt stepCnt (by simpa [hRawK] using hSecLen) hSecSum
    (fun t ht => by
      have ht' : t < sk.K := hRawK ▸ ht
      simp [stepCnt, List.getD, List.getElem?_map, List.getElem?_range ht', hRawK])
    k301LocalCode termSpec hComp (by rw [hRawFilt]; exact hFilt)
  refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
  have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
  subst hj0; exact hTel

/-! ### Section 4: `100%` Premise-Free Closure of `md[19]` `zOnly`, `md[78]`, and `md[136]` -/

private def cast_d3CleanCoreAlign {D hT ha0} {sk1 sk2 : Skel301} {m1 m2 : Nat}
    {hK1 : shellCount D = sk1.K} {hK2 : shellCount D = sk2.K} {skShift : Nat}
    {hWF1 : checkSkel301D3WF sk1 m1 = true} {hWF2 : checkSkel301D3WF sk2 m2 = true}
    (hSk : sk1 = sk2) (hM : m1 = m2)
    (al : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D hT ha0 sk1 m1 hK1 skShift hWF1) :
    DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D hT ha0 sk2 m2 hK2 skShift hWF2 := by
  subst hSk; subst hM; exact al

private def cast_d3ExcisedGeomAlign {D hT ha0} {sk1 sk2 : Skel301} {m1 m2 : Nat}
    {hK1 : shellCount D = sk1.K} {hK2 : shellCount D = sk2.K} {skShift : Nat}
    {hWF1 : checkSkel301D3WF sk1 m1 = true} {hWF2 : checkSkel301D3WF sk2 m2 = true}
    {kEar hEar word tCut rCut cutPos}
    (hSk : sk1 = sk2) (hM : m1 = m2)
    (al : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D hT ha0 sk1 m1 hK1 skShift hWF1 kEar hEar word tCut rCut cutPos) :
    DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D hT ha0 sk2 m2 hK2 skShift hWF2 kEar hEar word tCut rCut cutPos := by
  subst hSk; subst hM; exact al

/-- **`100%` Premise-Free `md[19]` `zOnly` Closure** (`B = 16, d = 3, e1 = 0, c2 = 0, c1 = 0`). -/
theorem refute_md19_z_unconditional (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hK11 : shellCount D = 11) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) : False := by
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF, ⟨align⟩⟩ :=
    d3CleanCoreAlign_md19_z_of_cover D hT ha0 hm30 hB16 hK11 hd3 hc1 hc2 he1 hq0
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hm30' : D'.m = 30 := by cases mir <;> exact hm30
  have hB16' : D'.B = 16 := by cases mir <;> [exact hB16; exact (reflectCover_B D).trans hB16]
  have hK' : shellCount D' = 11 := by cases mir <;> [exact hK11; exact (reflectCover_shellCount D).trans hK11]
  have hc1' : singlePocketCount D' = 0 := by cases mir <;> [exact hc1; exact (reflectCover_singlePocketCount D).trans hc1]
  have hc2' : doublePocketCount D' = 0 := by cases mir <;> [exact hc2; exact (reflectCover_doublePocketCount D).trans hc2]
  have he1' : singleEarCount D' = 0 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hClean' : oooBoundaryEdges D' = ∅ := oooBoundaryEdges_empty_of_counts_zero D' hT' he1' hq0'
  have hMax3 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.maxFanDegree D' ≤ 3 := by
    have h := (unconditional_maxFanDegree_le_gReqByB D' hT' hm30').1
    simpa [hB16', gReqByB] using h
  -- Unpack `md19_certs_real_ok` for `si ∈ [9, 10, 19, 20]`.
  have hAll := (Bool.and_eq_true _ _).mp md19_certs_real_ok
  have hInfo (s : Nat) (hs : s ∈ [9, 10, 19, 20]) (hSL : s < cyclicDPAllPayloads.size)
      {d : Array Int} (hd : (cyclicDPAllPayloads[s]'hSL).decode = some d)
      {c : K301FullCert} (hc : decodeK301FullCert d = some c) := by
    have hm := List.all_eq_true.mp hAll.1 s hs
    rw [Array.getElem?_eq_getElem hSL, Option.bind_some, hd, Option.bind_some, hc] at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hm
    exact hm
  have hInfoSi := hInfo si hSiMem hSiLt hDec hCert
  rcases hInfoSi with ⟨⟨⟨⟨⟨⟨⟨hSiB, hSiE1⟩, hSiC2⟩, hSiPsi⟩, hSiGmc⟩, hSiGmt⟩, hSiGb⟩, hSiSk⟩
  have hSkMem := hSiSk _ (Array.getElem_mem_toList hSkLt)
  have hEars : (cert.skels[skIdx]'hSkLt).ears.isEmpty = true := hSkMem.1.2
  have hI2fId : ∀ u < (cert.skels[skIdx]'hSkLt).K, (cert.skels[skIdx]'hSkLt).i2f.getD u 0 = u :=
    fun u hu => hSkMem.2 u (by rw [hSkMem.1.1.1] at hu; exact hu)
  have hCloseWith (siF : Nat) (hSiFLt : siF < cyclicDPAllPayloads.size)
      (dataF : Array Int) (hDecF : (cyclicDPAllPayloads[siF]'hSiFLt).decode = some dataF)
      (certF : K301FullCert) (hCertF : decodeK301FullCert dataF = some certF)
      (hEqB : certF.B = 16) (hEqE1 : certF.e1Flag = 0) (hEqC2 : certF.c2Flag = 0)
      (hEqPsi : certF.psiMode = 0) (_hEqGmc : certF.gmc = 3) (hEqGmt : certF.gmt = 3)
      (hEqMode : certF.modeId = cert.modeId) (hEqSkels : certF.skels = cert.skels)
      (hGB : ∀ (i lo hi : Nat), (i, lo, hi) ∈ certF.gBounds →
        lo ≤ (canonicalDihedralWord D' hT' ha0' (hK'.trans hKK) skShift false).getD i 0 ∧
        (canonicalDihedralWord D' hT' ha0' (hK'.trans hKK) skShift false).getD i 0 ≤ hi) : False := by
    have hSkLtF : skIdx < certF.skels.size := by rwa [hEqSkels]
    have hSkEq : cert.skels[skIdx]'hSkLt = certF.skels.getD skIdx default := by
      simp [Array.getD, hEqSkels, hSkLt]
    have hKF : shellCount D' = (certF.skels.getD skIdx default).K := by rw [← hSkEq]; exact hK'.trans hKK
    have hWFF : checkSkel301D3WF (certF.skels.getD skIdx default) certF.modeId = true := by
      rw [← hSkEq, hEqMode]; exact hWF
    have alignF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3CleanCoreAlign D' hT' ha0' (certF.skels.getD skIdx default)
        certF.modeId hKF skShift hWFF :=
      cast_d3CleanCoreAlign hSkEq hEqMode.symm align
    have hEarsF : (certF.skels.getD skIdx default).ears.isEmpty = true := by rw [← hSkEq]; exact hEars
    have hI2fF : ∀ u < (certF.skels.getD skIdx default).K, (certF.skels.getD skIdx default).i2f.getD u 0 = u := by
      rw [← hSkEq]; exact hI2fId
    have hHShell := clean_hHShell_of_align D' hT' ha0' hClean' (certF.skels.getD skIdx default)
      certF.modeId hKF skShift hWFF hEarsF hI2fF alignF
    have hReady := k3ShardGuards_concrete.cyclicDP_ready_at siF hSiFLt rfl hDecF hCertF
    have hEarTips := (checkCyclicDPBundleReady_sound hReady hSkLtF).2
    have hGmtAll : ∀ fm ∈ (mkSkelMeta301 (certF.skels.getD skIdx default) certF.modeId).earFm,
        (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD fm 0 ≤ certF.gmt := by
      intro fm _; rw [hEqGmt]
      exact canonicalDihedralWord_le_of_maxFanDegree D' hT' ha0' hKF skShift false hMax3 fm
    have hGB' : ∀ (i lo hi : Nat), (i, lo, hi) ∈ certF.gBounds →
        lo ≤ (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 ∧
        (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 ≤ hi := by
      rw [DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord_cast D' hT' ha0' hKF (hK'.trans hKK) skShift false]
      exact hGB
    have hNo00 : certF.noOrd00 ≠ 0 →
        ¬ ∃ i < (certF.skels.getD skIdx default).K,
          (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD i 0 = 0 ∧
          (certF.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
          (canonicalDihedralWord D' hT' ha0' hKF skShift false).getD
            ((i + 1) % (certF.skels.getD skIdx default).K) 0 = 0 ∧
          (certF.skels.getD skIdx default).hShell.getD
            ((i + 1) % (certF.skels.getD skIdx default).K) 0 = 3 := fun _ =>
      md19_z_noOrd00_of_cover D' hT' ha0' hm30' hB16' hc1' hc2' he1' hq0' hKF skShift false _ hHShell
    have hMatch0 := skel301CleanMatch_of_cover D' hT' ha0' hClean' (certF.skels.getD skIdx default)
      certF.modeId hKF skShift hWFF alignF
    have hMatch : DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.Skel301CleanMatch
        D' hT' ha0' (certF.skels.getD skIdx default) certF.modeId certF.psiMode hKF skShift false := by
      rw [hEqPsi]; exact hMatch0
    exact k3_cyclicDP_cell_assembly_closed DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound D' hT' ha0'
      cyclicDP_allPayloads_native_ok siF hSiFLt rfl hDecF hCertF hReady hSkLtF
      (.cleanOrd he1' hq0' hEqE1 hEqC2 (hB16'.trans hEqB.symm) hKF skShift false
        hHShell hEarTips (hMax3.trans (by omega)) hGmtAll hGB' hNo00 hMatch)
  have hPair := hAll.2
  have hClose1020 (h1020 : si = 10 ∨ si = 20) : False := by
    have h20Lt : 20 < cyclicDPAllPayloads.size := by decide
    have h10Lt : 10 < cyclicDPAllPayloads.size := by decide
    rw [Array.getElem?_eq_getElem h20Lt, Array.getElem?_eq_getElem h10Lt] at hPair
    simp only [Option.bind_some] at hPair
    cases hd20 : (cyclicDPAllPayloads[20]'h20Lt).decode with
    | none => rw [hd20] at hPair; cases hPair
    | some d20 =>
      rw [hd20] at hPair; simp only [Option.bind_some] at hPair
      cases hc20 : decodeK301FullCert d20 with
      | none => rw [hc20] at hPair; cases hPair
      | some c20 =>
        rw [hc20] at hPair
        cases hd10 : (cyclicDPAllPayloads[10]'h10Lt).decode with
        | none => rw [hd10] at hPair; cases hPair
        | some d10 =>
          rw [hd10] at hPair; simp only [Option.bind_some] at hPair
          cases hc10 : decodeK301FullCert d10 with
          | none => rw [hc10] at hPair; cases hPair
          | some c10 =>
            rw [hc10] at hPair
            simp only [Bool.and_eq_true, beq_iff_eq] at hPair
            rcases hPair with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20Bp, h10Bp⟩, hMdEq⟩, h20Pp⟩, h10Pp⟩, _⟩, hSkSz⟩, hSkAll⟩, hGb20⟩, hGb10⟩
            have hSkEq2010 : c20.skels = c10.skels :=
              skelsEq_of_bool hSkSz hSkAll
            have hEq2010 : c20.modeId = cert.modeId ∧ c20.skels = cert.skels ∧
                c10.modeId = cert.modeId ∧ c10.skels = cert.skels := by
              rcases h1020 with rfl | rfl
              · rcases Option.some.inj (hDec.symm.trans hd10) with rfl
                rcases Option.some.inj (hCert.symm.trans hc10) with rfl
                exact ⟨hMdEq, hSkEq2010, rfl, rfl⟩
              · rcases Option.some.inj (hDec.symm.trans hd20) with rfl
                rcases Option.some.inj (hCert.symm.trans hc20) with rfl
                exact ⟨rfl, rfl, hMdEq.symm, hSkEq2010.symm⟩
            have hI20 := hInfo 20 (by decide) h20Lt hd20 hc20
            have hI10 := hInfo 10 (by decide) h10Lt hd10 hc10
            rcases hI20 with ⟨⟨⟨⟨⟨⟨⟨_, h20E1⟩, h20C2⟩, _⟩, h20Gmc⟩, h20Gmt⟩, _⟩, _⟩
            rcases hI10 with ⟨⟨⟨⟨⟨⟨⟨_, h10E1⟩, h10C2⟩, _⟩, h10Gmc⟩, h10Gmt⟩, _⟩, _⟩
            by_cases hG0 : (canonicalDihedralWord D' hT' ha0' (hK'.trans hKK) skShift false).getD 3 0 = 0
            · exact hCloseWith 20 h20Lt d20 hd20 c20 hc20
                h20Bp h20E1 h20C2 h20Pp h20Gmc h20Gmt hEq2010.1 hEq2010.2.1 fun i lo hi hm => by
                  rw [hGb20] at hm; simp only [List.mem_singleton, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl, rfl⟩; omega
            · have hLe3 := canonicalDihedralWord_le_of_maxFanDegree
                D' hT' ha0' (hK'.trans hKK) skShift false hMax3 3
              exact hCloseWith 10 h10Lt d10 hd10 c10 hc10
                h10Bp h10E1 h10C2 h10Pp h10Gmc h10Gmt hEq2010.2.2.1 hEq2010.2.2.2 fun i lo hi hm => by
                  rw [hGb10] at hm; simp only [List.mem_singleton, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl, rfl⟩; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem
  rcases hSiMem with rfl | rfl | rfl | rfl
  · have hEmp : cert.gBounds = [] := by
      have := hSiGb; simp at this; exact this
    exact hCloseWith 9 hSiLt data hDec cert hCert
      hSiB hSiE1 hSiC2 hSiPsi hSiGmc hSiGmt rfl rfl (by rw [hEmp]; simp)
  · exact hClose1020 (Or.inl rfl)
  · have hEmp : cert.gBounds = [] := by
      have := hSiGb; simp at this; exact this
    exact hCloseWith 19 hSiLt data hDec cert hCert
      hSiB hSiE1 hSiC2 hSiPsi hSiGmc hSiGmt rfl rfl (by rw [hEmp]; simp)
  · exact hClose1020 (Or.inr rfl)

private theorem close_excised_md78_136
    (D' : C30) (hT' : ResidualTarget D') (ha0' : attachedLeafCount D' = 0)
    (hm30' : D'.m = 30) (he1' : singleEarCount D' = 1) (hq0' : quadCapCount D' = 0)
    (hB18' : D'.B ≤ 18)
    (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size) (hSiMem : si ∈ [15, 25, 26, 16, 27])
    (data : Array Int) (hDec : (cyclicDPAllPayloads[si]'hSiLt).decode = some data)
    (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
    (hB : D'.B = cert.B)
    (skIdx : Nat) (hSkLt : skIdx < cert.skels.size) (skShift : Nat)
    (hK : shellCount D' = (cert.skels[skIdx]'hSkLt).K)
    (hWF : checkSkel301D3WF (cert.skels[skIdx]'hSkLt) cert.modeId = true)
    (kEar : Fin D'.B) (hEar : isRawOOOEars D' kEar) (word : List Nat) (tCut rCut cutPos : Nat)
    (align : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D' hT' ha0' (cert.skels[skIdx]'hSkLt)
      cert.modeId hK skShift hWF kEar hEar word tCut rCut cutPos) : False := by
  classical
  have hAll := List.all_eq_true.mp md78_136_certs_real_ok si hSiMem
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some, hDec, Option.bind_some, hCert] at hAll
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hAll
  rcases hAll with ⟨⟨⟨⟨⟨⟨⟨_, hE1Eq1⟩, _⟩, hPsi⟩, hGmc4⟩, _⟩, hGbEmp0⟩, hSkAll⟩
  have hGbEmp : cert.gBounds = [] := by simpa using hGbEmp0
  have hSkEq : cert.skels[skIdx]'hSkLt = cert.skels.getD skIdx default := by simp [Array.getD, hSkLt]
  have hEars : (cert.skels.getD skIdx default).ears.isEmpty = true := by
    rw [← hSkEq]; exact (hSkAll _ (Array.getElem_mem_toList hSkLt)).2
  have hKF : shellCount D' = (cert.skels.getD skIdx default).K := by rw [← hSkEq]; exact hK
  have hWFF : checkSkel301D3WF (cert.skels.getD skIdx default) cert.modeId = true := by rw [← hSkEq]; exact hWF
  have alignF : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.D3ExcisedGeomAlign D' hT' ha0' (cert.skels.getD skIdx default)
      cert.modeId hKF skShift hWFF kEar hEar word tCut rCut cutPos :=
    cast_d3ExcisedGeomAlign hSkEq rfl align
  -- Prove `word.getD t 0 = fanDegree (cRing t) + if t = tCut then 1 else 0` via `alignF.hFanDir` + `singleEar_outer_fan_structure`.
  let P := cPatch D' hT' ha0'
  have hSzP : P.size = (cert.skels.getD skIdx default).K := (centralPatch_size_eq_shellCount P).trans hKF
  let cd := extractSingleEarCutData D' hT' (canonicalCoreCover D' hT' ha0') P
    (singleEar_oooBoundaryEdges_eq_of_cover D' hT' he1' hq0')
  let dpSh := dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId) skShift false
  have hKe : cd.kEar = kEar := by
    have h1 := cd.ooo_eq; rw [alignF.hOOO] at h1
    have hm : kEar ∈ ({boundaryPrev D' cd.kEar, cd.kEar} : Finset _) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine hm.elim (fun h => (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D' hEar ?_).elim) (·.symm)
    have hnp : D'.boundary.next (boundaryPrev D' cd.kEar) = cd.kEar :=
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' cd.kEar
    rw [h, hnp]; exact cd.isSingle.1
  have hFBackEq : alignF.chordFace = cd.fBack := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; simp only [true_and, Nat.lt_irrefl, ↓reduceIte] at hDirBack
    have hPrevEq := hTC.1 ⟨rfl, rfl⟩
    simp only [true_and, Nat.lt_irrefl, ↓reduceIte] at hPrevEq
    rw [hPrevEq] at hDirBack
    have hM1 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (ownerStep D' 2 (ownerPrev D' kEar))) ∈ dirE alignF.chordFace := by
      rw [hDirBack]; simp
    have h2 : ownerStep D' 2 (ownerPrev D' kEar) = D'.boundary.next kEar := by
      rw [show (2 : Nat) = 1 + 1 by rfl, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_add]
      have hnp : D'.boundary.next (ownerPrev D' kEar) = kEar := by
        rw [← boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' kEar
      have s1 : ownerStep D' 1 (ownerPrev D' kEar) = kEar := Fin.ext (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val]; exact congrArg Fin.val hnp)
      rw [s1]; exact Fin.ext (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val]; rfl)
    rw [h2] at hM1
    have hM2 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (D'.boundary.next kEar)) ∈ dirE cd.fBack := by
      unfold dirE; rw [cd.fBack_dir, cd.kPrev_eq, cd.kNext_eq, hKe]; simp
    exact directed_edge_unique D'.normalizedCover alignF.chordFace cd.fBack _ hM1 hM2
  have hSCutEq : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ = cd.sCut := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; simp only [true_and, Nat.lt_irrefl, ↓reduceIte] at hDirBack
    have hIn : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ ∈ alignF.chordFace.val := by
      have hM := (Finset.ext_iff.mp hDirBack _).mpr (Finset.mem_insert_self _ _)
      unfold dirE at hM
      obtain ⟨_, _, h1, _, _, _, _, _⟩ := directed_edge_owners D'.normalizedCover alignF.chordFace hM
      exact h1
    rw [hFBackEq, cd.fBack_val] at hIn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
    have hShT : cRing D' hT' ha0' hKF dpSh ⟨tCut, alignF.hTcutLt⟩ ∈ ShellSites D' :=
      cRing_mem_shell hKF dpSh ⟨tCut, alignF.hTcutLt⟩
    rcases hIn with h | h | h
    · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb hShT)
    · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb hShT)
    · exact h
  have hWordEq : ∀ t (ht : t < (cert.skels.getD skIdx default).K),
      word.getD t 0 = fanDegree D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) + if t = tCut then 1 else 0 := by
    intro t ht
    have hCard : fanDegree D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) + (if t = tCut then 1 else 0) = word.getD t 0 := by
      have hImg : shellBoundaryEdges D' (cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩) =
          ((Finset.univ : Finset (Fin (word.getD t 0))).filter (fun r => ¬(t = tCut ∧ r.val = rCut))).image
            (fun r => ownerStep D' (if t = tCut ∧ rCut < r.val then r.val + 1 else r.val)
              (cBOf D' hT' ha0' hKF dpSh ((t + (cert.skels.getD skIdx default).K - 1) % (cert.skels.getD skIdx default).K))) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hk
          have hap := (Finset.mem_filter.mp hk).2
          have hNotOOO : k ∉ oooBoundaryEdges D' := fun hm =>
            Finset.disjoint_left.mp (disjoint_boundary_shell D') (Finset.mem_filter.mp hm).2 (hap ▸ cRing_mem_shell hKF dpSh ⟨t, ht⟩)
          rw [alignF.hOOO, Finset.mem_insert, Finset.mem_singleton, not_or] at hNotOOO
          have hkMem : k ∈ ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) := by
            rw [Finset.mem_erase, Finset.mem_erase]
            rw [boundaryPrev_eq_ownerPrev] at hNotOOO
            exact ⟨hNotOOO.1, hNotOOO.2, Finset.mem_univ _⟩
          obtain ⟨⟨tq, rq⟩, ⟨hnc, heq⟩, _⟩ := alignF.hSurvBndUniq k hkMem
          have hD := (alignF.hFanDir tq rq.val rq.isLt).2.2
          rw [ite_eq_right hnc] at hD
          have hApQ : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D' k = cRing D' hT' ha0' hKF dpSh tq := by
            rw [← heq]
            have hM := (Finset.ext_iff.mp hD _).mpr (Finset.mem_insert_self _ _)
            unfold dirE at hM
            obtain ⟨_, _, hMemA, _, _, _, _, _⟩ := directed_edge_owners D'.normalizedCover _ hM
            rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
            rcases hMemA with h | h | h
            · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb (cRing_mem_shell hKF dpSh tq))
            · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb (cRing_mem_shell hKF dpSh tq))
            · exact h.symm
          have htEq : tq = ⟨t, ht⟩ := cRing_inj hKF dpSh (hApQ.symm.trans hap)
          subst htEq; exact ⟨rq, hnc, heq⟩
        · rintro ⟨r, hnc, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hD := (alignF.hFanDir ⟨t, ht⟩ r.val r.isLt).2.2; rw [ite_eq_right hnc] at hD
          have hM := (Finset.ext_iff.mp hD _).mpr (Finset.mem_insert_self _ _)
          unfold dirE at hM
          obtain ⟨_, _, hMemA, _, _, _, _, _⟩ := directed_edge_owners D'.normalizedCover _ hM
          rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
          rcases hMemA with h | h | h
          · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb (cRing_mem_shell hKF dpSh ⟨t, ht⟩))
          · exact absurd (h ▸ D'.boundary.owner_boundary _) (fun hb => Finset.disjoint_left.mp (disjoint_boundary_shell D') hb (cRing_mem_shell hKF dpSh ⟨t, ht⟩))
          · exact h.symm
      rw [fanDegree, hImg, Finset.card_image_of_injOn (fun r1 hr1 r2 hr2 heq => by
        have hnc1 := (Finset.mem_filter.mp hr1).2
        have hnc2 := (Finset.mem_filter.mp hr2).2
        have hNe := (alignF.hFanDir ⟨t, ht⟩ r1.val r1.isLt).2.1 hnc1
        have hkMem : ownerStep D' (if t = tCut ∧ rCut < r1.val then r1.val + 1 else r1.val)
            (cBOf D' hT' ha0' hKF dpSh ((t + (cert.skels.getD skIdx default).K - 1) % (cert.skels.getD skIdx default).K)) ∈
            ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) := by
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨hNe.2, hNe.1, Finset.mem_univ _⟩
        obtain ⟨_, _, hUniq⟩ := alignF.hSurvBndUniq _ hkMem
        have hEq := (hUniq ⟨⟨t, ht⟩, r1⟩ ⟨hnc1, rfl⟩).trans (hUniq ⟨⟨t, ht⟩, r2⟩ ⟨hnc2, heq.symm⟩).symm
        exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)]
      by_cases hc : t = tCut
      · rw [ite_eq_left hc]
        have hRlt : rCut < word.getD t 0 := hc.symm ▸ alignF.hRcutLt
        have hFE : (Finset.univ : Finset (Fin (word.getD t 0))).filter (fun r => ¬(t = tCut ∧ r.val = rCut)) =
            Finset.univ.erase ⟨rCut, hRlt⟩ := by
          ext r; simp [hc, Fin.ext_iff]
        rw [hFE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · rw [ite_eq_right hc, Nat.add_zero]
        have hFE : (Finset.univ : Finset (Fin (word.getD t 0))).filter (fun r => ¬(t = tCut ∧ r.val = rCut)) = Finset.univ := by
          ext r; simp [hc]
        rw [hFE, Finset.card_univ, Fintype.card_fin]
    exact hCard.symm
  have hCoreLe : ∀ t < (cert.skels.getD skIdx default).K, word.getD t 0 ≤ cert.gmc := by
    intro t ht; rw [hGmc4, hWordEq t ht]
    by_cases hc : t = tCut
    · subst hc; simp only [↓reduceIte]; rw [hSCutEq]
      have hLe3 := singleEar_sCut_fanDegree_le_three_of_B_le_18 D' hT' ha0' hm30' hB18' he1' hq0'
      change fanDegree D' cd.sCut ≤ 3 at hLe3
      omega
    · simp only [hc, ↓reduceIte, Nat.add_zero]
      have hMax := (unconditional_maxFanDegree_le_gReqByB D' hT' hm30').1
      have hGR : gReqByB D'.B ≤ 4 := by unfold gReqByB; split_ifs <;> omega
      have hSh : cRing D' hT' ha0' hKF dpSh ⟨t, ht⟩ ∈ ShellSites D' :=
        cRing_mem_shell hKF dpSh ⟨t, ht⟩
      exact (Finset.le_sup (f := fanDegree D') hSh).trans (hMax.trans hGR)
  have hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt := by
    intro t _ _ _ _ hC
    have hEmp : (cert.skels.getD skIdx default).ears = #[] :=
      Array.isEmpty_iff.mp hEars
    have hEarNil : (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm = [] := by
      unfold mkSkelMeta301; dsimp only; rw [hEmp]; simp
    rw [hEarNil] at hC; cases hC
  have hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
      let sk := cert.skels.getD skIdx default
      let i := (earFu0 sk cert.modeId + t) % sk.K
      ∀ lo hi, cert.gBounds.find? (fun (j, _, _) => j == i) = some (i, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi := by
    intro t _ _ _ _ _ hF; rw [hGbEmp] at hF; cases hF
  have hNoOrd00 := fun (_ : cert.noOrd00 ≠ 0) => excisedEar_noOrd00_of_cover D' hT' ha0' hm30' he1' hq0'
    (cert.skels.getD skIdx default) cert.modeId hKF skShift hWFF hEars kEar hEar word tCut rCut cutPos alignF hWordEq
  exact cyclicDP_excisedEar_e1EdgeIdx_closed D' hT' ha0' he1' hq0' si hSiLt hDec hCert
    hE1Eq1 hPsi hB hSkLt hKF skShift hWFF kEar hEar word tCut rCut cutPos alignF
    hCoreLe hTipBounds hGBounds hNoOrd00

/-- **`100%` Premise-Free `md[78]` `f = 0` Closure** (`B = 17, d = 3, e1 = 1, c2 = 0, c1 = 0, f = 0`). -/
theorem refute_md78_f0_unconditional (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (hF0 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 0) : False := by
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF,
    kEar, hEar, word, tCut, rCut, cutPos, ⟨align⟩⟩ :=
    d3ExcisedGeomAlign_md78_f0_of_cover D hT ha0 hm30 hB17 hK10 hd3 hc1 hc2 he1 hq0 hF0
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hm30' : D'.m = 30 := by cases mir <;> exact hm30
  have hB17' : D'.B = 17 := by cases mir <;> [exact hB17; exact (reflectCover_B D).trans hB17]
  have he1' : singleEarCount D' = 1 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hK' : shellCount D' = 10 := by cases mir <;> [exact hK10; exact (reflectCover_shellCount D).trans hK10]
  have hInfo := List.all_eq_true.mp md78_136_certs_real_ok si (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem ⊢; tauto)
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some, hDec, Option.bind_some, hCert] at hInfo
  simp only [Bool.and_eq_true, beq_iff_eq] at hInfo
  have hNe27 : si ≠ 27 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem; omega
  have hCB : cert.B = 17 := by simpa [hNe27] using hInfo.1.1.1.1.1.1.1
  exact close_excised_md78_136 D' hT' ha0' hm30' he1' hq0' (by omega) si hSiLt
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem ⊢; tauto)
    data hDec cert hCert (hB17'.trans hCB.symm) skIdx hSkLt skShift (hK'.trans hKK) hWF
    kEar hEar word tCut rCut cutPos align

/-- **`100%` Premise-Free `md[78]` `f = 1` Closure** (`B = 17, d = 3, e1 = 1, c2 = 0, c1 = 0, f = 1`). -/
theorem refute_md78_f1_unconditional (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1) : False := by
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF,
    kEar, hEar, word, tCut, rCut, cutPos, ⟨align⟩⟩ :=
    d3ExcisedGeomAlign_md78_f1_of_cover D hT ha0 hm30 hB17 hK10 hd3 hc1 hc2 he1 hq0 hF1
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hm30' : D'.m = 30 := by cases mir <;> exact hm30
  have hB17' : D'.B = 17 := by cases mir <;> [exact hB17; exact (reflectCover_B D).trans hB17]
  have he1' : singleEarCount D' = 1 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hK' : shellCount D' = 10 := by cases mir <;> [exact hK10; exact (reflectCover_shellCount D).trans hK10]
  have hInfo := List.all_eq_true.mp md78_136_certs_real_ok si (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem ⊢; tauto)
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some, hDec, Option.bind_some, hCert] at hInfo
  simp only [Bool.and_eq_true, beq_iff_eq] at hInfo
  have hNe27 : si ≠ 27 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem; omega
  have hCB : cert.B = 17 := by simpa [hNe27] using hInfo.1.1.1.1.1.1.1
  exact close_excised_md78_136 D' hT' ha0' hm30' he1' hq0' (by omega) si hSiLt
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hSiMem ⊢; tauto)
    data hDec cert hCert (hB17'.trans hCB.symm) skIdx hSkLt skShift (hK'.trans hKK) hWF
    kEar hEar word tCut rCut cutPos align

/-- **`100%` Premise-Free `md[136]` `f = 1` Closure** (`B = 18, d = 3, e1 = 1, c2 = 0, c1 = 0, f = 1`). -/
theorem refute_md136_unconditional (D : C30) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hK9 : shellCount D = 9) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1) : False := by
  obtain ⟨mir, si, hSiLt, data, hDec, cert, hCert, skIdx, hSkLt, skShift, hSiMem, hKK, hWF,
    kEar, hEar, word, tCut, rCut, cutPos, ⟨align⟩⟩ :=
    d3ExcisedGeomAlign_md136_of_cover D hT ha0 hm30 hB18 hK9 hd3 hc1 hc2 he1 hq0 hF1
  let D' : C30 := if mir then reflectCover D else D
  have hT' : ResidualTarget D' := by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT]
  have ha0' : attachedLeafCount D' = 0 := by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0]
  have hm30' : D'.m = 30 := by cases mir <;> exact hm30
  have hB18' : D'.B = 18 := by cases mir <;> [exact hB18; exact (reflectCover_B D).trans hB18]
  have he1' : singleEarCount D' = 1 := by cases mir <;> [exact he1; exact (reflectCover_singleEarCount D hT.1).trans he1]
  have hq0' : quadCapCount D' = 0 := by cases mir <;> [exact hq0; exact (reflectCover_quadCapCount D hT.1).trans hq0]
  have hK' : shellCount D' = 9 := by cases mir <;> [exact hK9; exact (reflectCover_shellCount D).trans hK9]
  have hEq27 : si = 27 := List.mem_singleton.mp hSiMem
  subst hEq27
  have hInfo := List.all_eq_true.mp md78_136_certs_real_ok 27 (by decide)
  rw [Array.getElem?_eq_getElem hSiLt, Option.bind_some, hDec, Option.bind_some, hCert] at hInfo
  simp only [Bool.and_eq_true, beq_iff_eq] at hInfo
  have hCB : cert.B = 18 := by simpa using hInfo.1.1.1.1.1.1.1
  exact close_excised_md78_136 D' hT' ha0' hm30' he1' hq0' (by omega) 27 hSiLt (by decide)
    data hDec cert hCert (hB18'.trans hCB.symm) skIdx hSkLt skShift (hK'.trans hKK) hWF
    kEar hEar word tCut rCut cutPos align

/-! ### Section 5: Exact `KernelDispatch.refuteK3Weighted` Entry & Explicit `7`-Cell Peel Boundary -/

/-- Check exact `(cellIdx, spec, box)` classification for all `22` `k3Weighted` sub-boxes
(`4` peel-free sub-boxes in `md[19, 78, 136]` + `18` `FlowDuality`-peeled sub-boxes in
`md[20, 21, 22, 67, 68, 69, 79]`), verifying exact `box` point coordinates for the
`4` peel-free sub-boxes directly via `decide +kernel`. -/
def checkK3WeightedSubBoxClassification : Bool :=
  (actualKernelSubBoxesIndexed .k3Weighted).all fun (i, _, box) =>
    let baseOk (B K d e1 e2 a c1 c2 : Int) : Bool :=
      (box.m.lo == 30 && box.m.hi == 30) &&
      (box.B.lo == B && box.B.hi == B) &&
      (box.K.lo == K && box.K.hi == K) &&
      (box.d.lo == d && box.d.hi == d) &&
      (box.e1.lo == e1 && box.e1.hi == e1) &&
      (box.e2.lo == e2 && box.e2.hi == e2) &&
      (box.a.lo == a && box.a.hi == a) &&
      (box.c1.lo == c1 && box.c1.hi == c1) &&
      (box.c2.lo == c2 && box.c2.hi == c2)
    (i == 19 && baseOk 16 11 3 0 0 0 0 0) ||
    (i == 78 && baseOk 17 10 3 1 0 0 0 0 &&
      ((box.f.lo == 0 && box.f.hi == 0) || (box.f.lo == 1 && box.f.hi == 1))) ||
    (i == 136 && baseOk 18 9 3 1 0 0 0 0 && box.f.lo == 1 && box.f.hi == 1) ||
    [20, 21, 22, 67, 68, 69, 79].contains i

theorem k3Weighted_subBox_classification_ok : checkK3WeightedSubBoxClassification = true := by
  decide +kernel

/-- Exact residual hypothesis for the `7` `FlowDuality`-peeled `k3Weighted` cells
(`18` sub-boxes, `36/45` `CyclicDP` bundles), each paired with its K4 `FlowDuality` peel:
- `md[20]` (`c1 = 1, c2 = 0, e1 = 0`): `fd[6], fd[0]`
- `md[21]` (`c1 = 2, c2 = 0, e1 = 0`): `fd[8], fd[9], fd[203]`
- `md[22]` (`c1 = 0, c2 = 1, e1 = 0`): `fd[190], fd[191]`
- `md[67]` (`c1 = 1, c2 = 0, e1 = 0`): `fd[7], fd[1], fd[195]`
- `md[68]` (`c1 = 2, c2 = 0, e1 = 0`): `fd[10], fd[154]`
- `md[69]` (`c1 = 0, c2 = 1, e1 = 0`): `fd[192], fd[193]`
- `md[79]` (`c1 = 1, c2 = 0, e1 = 1`): `fd[194]`

(In addition, `d3_c1_zero_extract_sig` covers only `c1 = 0`, so `md[20, 21, 67, 68, 79]` need
`c1 ∈ {1, 2}` `D3CleanCoreAlign` extraction and `md[22, 69]` need `c2 = 1`
`(sdd, dss, ddd)` catalog matching into `d3CapGeomAlign_of_match`.) -/
structure K3WeightedPeeled7Hyp : Prop where
  refute_peeled7 :
    ∀ (D : C30), ResidualTarget D →
      ∀ (i : Nat) (spec : MultiDeepCellSpec) (box : DomainBox),
        i ∈ [20, 21, 22, 67, 68, 69, 79] →
        (i, spec, box) ∈ actualKernelSubBoxesIndexed .k3Weighted →
        extractDomainPoint D ∈ box → False

/-- Exact `CoveragePartition.KernelDispatch.refuteK3Weighted` handler closing `md[19]` `zOnly`,
`md[78]` (`f = 0, 1`), and `md[136]` (`f = 1`) **`100%` premise-free** (`4/22` sub-boxes,
`9/45` `CyclicDP` bundles), parameterized ONLY over `K3WeightedPeeled7Hyp`. -/
theorem refuteK3Weighted_of_peeled7 (hP7 : K3WeightedPeeled7Hyp) :
    ∀ (D : C30), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Weighted) ∈ cert.subBoxes) → False := by
  intro D hT spec _ box hInBox hEx
  have hMem := mem_actualKernelSubBoxes_of_cert hEx
  rw [← actualKernelSubBoxesIndexed_map_eq .k3Weighted, List.mem_map] at hMem
  obtain ⟨⟨i, spec', box'⟩, hIdxMem, hEqPair⟩ := hMem
  have hEqSpec : spec' = spec := congrArg Prod.fst hEqPair
  have hEqBox : box' = box := congrArg Prod.snd hEqPair
  subst spec'; subst box'
  have hCls := List.all_eq_true.mp k3Weighted_subBox_classification_ok (i, spec, box) hIdxMem
  have hP := domainPoint_mem_props hInBox
  have hFBox : box.f.lo ≤ ((DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card : Int) ∧
      ((DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card : Int) ≤ box.f.hi := by
    have hDddEq : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces D =
        DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D := by
      ext f; simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces,
        DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hC3 : f.val.card = 3 := D.face_card f
      constructor
      · intro hSub; rw [Finset.inter_eq_left.mpr hSub, hC3]
      · intro hI3; exact Finset.inter_eq_left.mp
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
    have hM := hInBox
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hM
    rw [← hDddEq]
    simpa [extractDomainPoint, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff,
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount] using hM.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hCls
  rcases hCls with ((h19 | h78) | h136) | h7
  · rcases h19 with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨hm, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hc1⟩, hc2⟩⟩
    exact refute_md19_z_unconditional D hT
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · rcases h78 with ⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨hm, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hc1⟩, hc2⟩⟩, hF0 | hF1⟩
    · exact refute_md78_f0_unconditional D hT
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact refute_md78_f1_unconditional D hT
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases h136 with ⟨⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨hm, hB⟩, hK⟩, hd⟩, he1⟩, he2⟩, ha⟩, hc1⟩, hc2⟩⟩, hfLo⟩, hfHi⟩
    exact refute_md136_unconditional D hT
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hP7.refute_peeled7 D hT i spec box h7 hIdxMem hInBox

end

end DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch
